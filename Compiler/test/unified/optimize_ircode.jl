# This file is a part of Julia. License is MIT: https://julialang.org/license

# `optimize_ircode`: the optimizer for a package that has an `IRCode`.

using Test
include("../setup_Compiler.jl")
include("passlib.jl")
using .Compiler: IRCode, InliningState, optimize_ircode
using Base.Meta: isexpr

"The inferred code of `f` as an `IRCode` in SSA form, which nothing has optimized, and its `OptimizationState`."
function inferred_ircode(on::Bool, @nospecialize(f), @nospecialize(types))
    interp = nativeinterpreter(on)
    frame = Compiler.typeinf_frame(interp, calledinstance(f, types), false)
    opt = Compiler.OptimizationState(frame, interp)
    return Compiler.run_ircode_passes(opt.src, opt, "CC: SLOT2REG"), opt
end

@noinline kept(x) = Base.inferencebarrier(x)
struct Pair2; a::Int; b::Int; end
total(p::Pair2) = p.a + p.b
global counter::Int = 3
function works(x::Int, n::Int)
    s = 0
    r = Ref(x)
    for i in 1:n
        s += total(Pair2(i, r[]))
        r[] += 1
    end
    unused = (s, x)
    try
        s = div(s, kept(x)::Int)
    catch e
        s = e isa DivideError ? -1 : 2
    end
    return s + counter
end
const ALLARGS = [(x, n) for x in -1:3 for n in 0:3]

function calls(ir::IRCode)
    names = Any[]
    for i in 1:length(ir.stmts)
        x = ir.stmts[i][:stmt]
        if isexpr(x, :invoke)
            push!(names, Compiler.get_ci_mi(x.args[1]).def.name)
        elseif isexpr(x, :call) || isexpr(x, :new)
            f = isexpr(x, :new) ? :new : Compiler.singleton_type(Compiler.argextype(x.args[1], ir))
            f isa Core.Builtin && !(f isa Core.IntrinsicFunction) || push!(names, f)
            f in (getfield, Core.setfield!, getglobal) && push!(names, f)
        end
    end
    return names
end
runs(ir::IRCode, args...) = (ir = copy(ir); ir.argtypes[1] = Tuple{}; Core.OpaqueClosure(ir)(args...))

@testset "optimized, with the passes on $(on ? "UnifiedIR" : "IRCode")" for on in (true, false)
    # Anew each time: the passes on `IRCode` use up what the calls in it hold (`OptimizationParams.preserve_local_sources`).
    start() = first(inferred_ircode(on, works, (Int, Int)))
    old = start()
    @test :new in calls(old) || total in calls(old) # there is something to do
    refused = @atomic Compiler.UNIFIED_REFUSED.n
    ways = Pair[
        "state" => () -> ((ir, opt) = inferred_ircode(on, works, (Int, Int)); optimize_ircode(ir, opt)),
        "inlining" => () -> optimize_ircode(start(), InliningState(nativeinterpreter(on))),
        "interpreter" => () -> optimize_ircode(start(), nativeinterpreter(on)),
        "inbounds" => () -> optimize_ircode(start(), nativeinterpreter(on); propagate_inbounds=true)]
    @testset "$name" for (name, way) in ways
        ir = way()
        Compiler.verify_ir(ir)
        Compiler.verify_linetable(ir.debuginfo, length(ir.stmts), true)
        left = calls(ir)
        @test !(:new in left) && !(total in left) && !(getfield in left) && !(Core.setfield! in left)
        @test :kept in left
        # Only the `OptimizationState` can say in which worlds the global has its type.
        @test any(==(getglobal), left) || name == "state" || any(x -> x isa GlobalRef, ir.stmts.stmt)
        @test all(args -> runs(ir, args...) === works(args...), ALLARGS)
    end
    @testset "without inlining" begin
        ir = optimize_ircode(start(), nativeinterpreter(on); inline=false)
        Compiler.verify_ir(ir)
        @test total in calls(ir) || :total in calls(ir)
        @test all(args -> runs(ir, args...) === works(args...), ALLARGS)
    end
    @test (@atomic Compiler.UNIFIED_REFUSED.n) == refused
end

@testset "which passes run" begin
    ir = first(inferred_ircode(true, works, (Int, Int)))
    # the count of blocks tells them apart: only the passes on `UnifiedIR` join a chain of blocks
    results = map(on -> sprint(show, optimize_ircode(copy(ir), nativeinterpreter(on))), (true, false))
    @test results[1] != results[2]
    @test results[1] == sprint(show, Compiler.export_ircode(Compiler.optimize_regions(Compiler.compact!(copy(ir)), InliningState(nativeinterpreter(true)), nothing, false, true)))
end

@testset "the caller's statements" begin
    # new nodes that wait, and a call that inference has not seen: it stays
    ir = first(inferred_ircode(true, identity, (Int,)))
    last = Core.SSAValue(length(ir.stmts))
    x = Compiler.insert_node!(ir, last, Compiler.NewInstruction(Expr(:call, kept, Core.Argument(2)), Any))
    ir[last][:stmt] = Core.ReturnNode(x)
    new = optimize_ircode(ir, nativeinterpreter(true))
    @test count(x -> isexpr(x, :call), new.stmts.stmt) == 1
    @test runs(new, 5) === 5
end

@testset "a body that is refused" begin
    code = Any[Core.EnterNode(4), nothing, Core.GotoNode(4), Core.ReturnNode(Core.Argument(2))]
    ir, opt = inferred_ircode(true, identity, (Int,))
    ci = opt.src
    ci.code, ci.ssavaluetypes, ci.ssaflags, ci.debuginfo = code, Any[Any for _ in 1:4], zeros(UInt32, 4), Core.DebugInfo(:none)
    ir = Compiler.inflate_ir(ci, opt.linfo)
    n = @atomic Compiler.UNIFIED_REFUSED.n
    new = optimize_ircode(ir, nativeinterpreter(true))
    @test (@atomicswap Compiler.UNIFIED_REFUSED.n = n) == n + 1
    @test new.stmts.stmt[end] == Core.ReturnNode(Core.Argument(2))
end
