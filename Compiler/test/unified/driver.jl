# This file is a part of Julia. License is MIT: https://julialang.org/license

# The passes on `UnifiedIR` and those of today one behind the other, and where to stop.

include("passlib.jl")

const NFINALIZED = Ref(0)
@noinline addfinalized(x) = NFINALIZED[] += x
@noinline Base.@assume_effects :nothrow note(x) = (@nospecialize; nothing)
mutable struct Finalized
    x::Int
    Finalized(x::Int) = finalizer(o -> addfinalized(o.x), new(x))
end
"The finalizer can run where the object dies: it is dead on one side of the branch, and used on the other."
function finalizes(n::Int)
    for i in -n:n
        o = Finalized(i)
        if i == n
            note(o.x)
        elseif i > 0
            note((o.x, i))
        end
    end
end

mutable struct Buffer
    const ptr::Ptr{Nothing}
end
const NFREED = Threads.Atomic{Int}(0)
"The object is preserved, so only escape analysis finds where it dies. Before that, the `Ref` that holds it has to go."
function freed(n::Int)
    held = Ref(finalizer(Buffer(Libc.malloc(n))) do o
        Base.@assume_effects :notaskstate :nothrow
        Threads.atomic_add!(NFREED, 1)
        Libc.free(o.ptr)
    end)
    o = held[]
    GC.@preserve o begin
        ptr = o.ptr
        Base.@assume_effects :nothrow @noinline println(devnull, ptr)
    end
    return nothing
end

"The tuple is made on one way only, and after inlining nobody needs it."
function unusedtuple(b::Bool)
    a = afloat()
    a = b ? (a, 2.0) : a
    dispatched(a)
end
@noinline afloat() = rand(Float64)
@noinline needed(a::Float64) = ccall(:jl_, Cvoid, (Any,), a)
dispatched(a::Float64) = needed(a)
dispatched(a::Tuple) = nothing

@testset "finalizers" begin
    # How often is there a call of the finalizer, and one that registers it?
    function calls(ir)
        n = [0, 0]
        for i in 1:nrows(ir.body)
            kind(ir.body, i) === K_INVOKE && (n[1] += auxvalue(ir.body, i).def.def.name === :addfinalized)
            kind(ir.body, i) === K_CALL && (n[2] += Compiler.singleton_type(Compiler.argextype(operand(ir.body, i, 1), ir)) === Core.finalizer)
        end
        return n
    end
    @test calls(import_ircode(today(calledinstance(finalizes, (Int,))))) == [1, 0]
    @test calls(optimized(finalizes, (Int,))) == [1, 0]
    @test calls(withpasses(() -> optimized(finalizes, (Int,)); TODAYPARTS...)) == [1, 0]
    @test calls(withpasses(() -> optimized(finalizes, (Int,)); TODAYPARTS..., sroa=:none)) == [0, 1]
    # by the driver itself
    opt = inferred(calledinstance(freed, (Int,)))
    @test calls(Compiler.unified_passes(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt)) == [0, 0]
end

@testset "where to stop" begin
    code(on, until) = sprint(show, Compiler.typeinf_ircode(nativeinterpreter(on), calledinstance(finalizes, (Int,)), until)[1])
    names = Compiler.ALL_PASS_NAMES
    new, old = map(on -> [code(on, n) for n in 1:length(names)], (true, false))
    @test new == [code(true, name) for name in names]
    # before the import, and `slot2reg`, which has no counterpart
    @test new[1:2] == old[1:2]
    # after the import, after inlining, SROA alone, and the end
    @test allunique(new[[1, 2, 3, 4, 6, 7]])
    @test new[5] == new[4]
    @test new[8] == new[9] == new[7] == code(true, nothing)
    @test_throws ErrorException code(true, "CC: NOSUCHPASS")
    @test_throws ErrorException code(true, length(names) + 1)
end

"The `typeassert` holds, and its value is used."
asserted(x::Int) = (y = note(x); Core.typeassert(x, Int) + 1)

@testset "dead code of today without its SROA" begin
    for sroa in (:none, :today)
        ir = withpasses(() -> optimized(asserted, (Int,)); sroa, dead=:today)
        @test isempty(verify(ir)) && interpret(ir, Any[asserted, 4]).value === 5
    end
end

@testset "a body that is refused goes the old way" begin
    mi = calledinstance(finalizes, (Int,))
    opt = inferred(mi)
    n = @atomic Compiler.UNIFIED_REFUSED.n
    # A jump into a handler, which no lowering makes. `switch.jl` has the same from the start of the optimizer on.
    code() = Any[Core.EnterNode(4), nothing, Core.GotoNode(4), Core.ReturnNode(Core.Argument(2))]
    ir = Compiler.convert_to_ircode!(opt.src, opt)
    resize!(ir.stmts, 4)
    ir = Compiler.IRCode(Compiler.InstructionStream(code(), Any[Any for _ in 1:4], Compiler.CallInfo[Compiler.NoCallInfo() for _ in 1:4], zeros(Int32, 12), zeros(UInt32, 4)),
        Compiler.compute_basic_blocks(code()), ir.debuginfo, ir.argtypes, ir.meta, ir.sptypes, ir.valid_worlds)
    @test Compiler.run_unified_passes(ir, opt.src, opt, 9) === nothing
    @test (@atomicswap Compiler.UNIFIED_REFUSED.n = n) == n + 1
end

@testset "unordered: again until nothing changes" begin
    # `if` names a row that comes later, and that is a constant only after this pass over it.
    text = """
        func(%f, %x::Int) unordered {
          if %b unordered {
            %n = call string(%x)::String
            exit (%n)
          } else unordered {
            exit ("")
          }
          out %o::String
          %b = call Core.typeassert(true, Bool)::Bool
          return %o
        }"""
    ir = parse_ir(text)
    @test count(i -> kind(ir.body, i) === K_IF, 1:nrows(ir.body)) == 1
    once = Compiler.simplifyonce(ir, passstate(), true)
    @test count(i -> kind(once.body, i) === K_IF, 1:nrows(once.body)) == 1
    all = Compiler.simplify(ir, passstate())
    @test isempty(verify(all))
    @test count(i -> kind(all.body, i) === K_IF, 1:nrows(all.body)) == 0
    @test nrows(all.body) == 4
end
