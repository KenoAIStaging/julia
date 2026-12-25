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

"The `IRCode` with these statements and one argument of type `T`."
function handmade_ircode(code::Vector{Any}, types::Vector{Any}, @nospecialize(T))
    ir, opt = inferred_ircode(true, identity, (T,))
    n, ci = length(code), opt.src
    ci.code, ci.ssavaluetypes, ci.ssaflags, ci.debuginfo = code, types, zeros(UInt32, n), Core.DebugInfo(:none)
    return Compiler.inflate_ir(ci, opt.linfo)
end

@testset "a block that ends with a call that throws" begin
    # Mooncake makes that: only the `cfg` says that control does not go on from the third block to the last
    code = Any[Core.GotoIfNot(Core.Argument(2), 4), Expr(:call, kept, 1), Core.GotoNode(5),
        Expr(:call, error, "no"), Core.ReturnNode(Core.SSAValue(2))]
    ir = handmade_ircode(code, Any[Any, Any, Any, Union{}, Any], Bool)
    Compiler.kill_edge!(ir, 3, 4)
    Compiler.verify_ir(ir)
    n = @atomic Compiler.UNIFIED_REFUSED.n
    new = optimize_ircode(ir, nativeinterpreter(true))
    @test (@atomic Compiler.UNIFIED_REFUSED.n) == n
    Compiler.verify_ir(new)
    @test runs(new, true) === 1
    @test_throws ErrorException("no") runs(new, false)
end

@testset "a body that is refused" begin
    code = Any[Core.EnterNode(4), nothing, Core.GotoNode(4), Core.ReturnNode(Core.Argument(2))]
    ir = handmade_ircode(code, Any[Any for _ in 1:4], Int)
    n = @atomic Compiler.UNIFIED_REFUSED.n
    new = optimize_ircode(ir, nativeinterpreter(true))
    @test (@atomicswap Compiler.UNIFIED_REFUSED.n = n) == n + 1
    @test new.stmts.stmt[end] == Core.ReturnNode(Core.Argument(2))
end

@inline checked_get(v, i) = (@boundscheck checkbounds(v, i); @inbounds v[i])
Base.@propagate_inbounds next_get(v, i) = checked_get(v, i) + 1

reads_counter(x::Int) = x + counter

@testset "what the caller asks for and gets, $(on ? "UnifiedIR" : "IRCode")" for on in (true, false)
    @testset "edges" begin
        inlining = InliningState(nativeinterpreter(on))
        optimize_ircode(first(inferred_ircode(on, works, (Int, Int))), inlining)
        @test any(e -> e isa Core.CodeInstance && Compiler.get_ci_mi(e).def.name === :total, inlining.edges)
    end
    @testset "worlds" begin
        ir, opt = inferred_ircode(on, works, (Int, Int))
        world = Compiler.get_inference_world(opt.inlining.interp)
        ir = Compiler.compact!(ir)
        ir = IRCode(ir.stmts, ir.cfg, ir.debuginfo, ir.argtypes, ir.meta, ir.sptypes, Compiler.WorldRange(world, world))
        opt.src.min_world, opt.src.max_world = UInt(1), typemax(UInt)
        new = optimize_ircode(ir, opt)
        @test new.valid_worlds == Compiler.WorldRange(world, world) == Compiler.world_range(opt.src)
    end
    @testset "globals" begin
        partitions(ir) = count(x -> x isa Core.BindingPartition, ir.stmts.stmt)
        ir, opt = inferred_ircode(on, reads_counter, (Int,))
        @test partitions(optimize_ircode(ir, opt)) > 0
        @test partitions(optimize_ircode(first(inferred_ircode(on, reads_counter, (Int,))), nativeinterpreter(on))) == 0
    end
    @testset "propagate_inbounds" begin
        always(ir) = count(x -> isexpr(x, :boundscheck) && x.args == Any[true], ir.stmts.stmt)
        for how in (nativeinterpreter, on -> InliningState(nativeinterpreter(on))), propagate_inbounds in (true, false)
            ir = first(inferred_ircode(on, next_get, (Vector{Int}, Int)))
            @test (always(optimize_ircode(ir, how(on); propagate_inbounds)) == 0) == propagate_inbounds
        end
    end
end
