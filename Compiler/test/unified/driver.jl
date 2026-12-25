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

struct Fields
    a::Int
    b::Int
end
@noinline maybefields(i)::Union{Nothing,Fields} = i > 100 ? nothing : Fields(i, 1)
"Only a `Fields` leaves the loop."
@inline leavesloop(i) = (while true; m = maybefields(i); if m === nothing; i -= 200; else; return m.a; end; end)
"The passes find out that `c` holds `true`. Then one source of the join is left, and that alone says less than the join."
@inline function onesource(i)
    m = maybefields(i)
    c = Ref(true)
    if c[]
        m isa Fields || return 0
        note(1)
    else
        m = Fields(i, 2)
        note(2)
    end
    return m.a
end
fromloop(i) = leavesloop(i) + 1
fromsource(i) = onesource(i) + 1
@testset "a type that only a join says is not lost" begin
    getfield_(ir, x) = Meta.isexpr(x, :call) && Compiler.singleton_type(Compiler.argextype(x.args[1], ir)) === getfield
    # with a cache of its own: what this session has stored for these functions can come from the passes on `IRCode`, which lose the type
    interp = Compiler.NativeInterpreter(; inf_params=Compiler.InferenceParams(; cache_owner=:joins), opt_params=Compiler.OptimizationParams(; unified=true))
    for f in (leavesloop, onesource, fromloop, fromsource)
        # in the code that is stored, and that others inline
        ir, T = only(Base.code_ircode(f, (Int,); interp))
        reads = Any[x for x in ir.stmts.stmt if getfield_(ir, x)]
        @test length(reads) == 1 && T === Int
        @test all(x -> Compiler.widenconst(Compiler.argextype(x.args[2], ir)) === Fields, reads)
        ir, _ = only(Base.code_ircode(f, (Int,); interp=nativeinterpreter(true))) # only what is in the cache of the session can run
        ir.argtypes[1] = Tuple{}
        @test f(150) == Core.OpaqueClosure(ir)(150)
    end
    @test leavesloop(150) == -50 && fromloop(3) == 4 && onesource(150) == 0 && fromsource(3) == 4
end

@testset "where to stop, inference on regions=$inference" for inference in (false, true)
    function code(on, until)
        interp = Compiler.NativeInterpreter(; inf_params=Compiler.InferenceParams(; unified=inference), opt_params=Compiler.OptimizationParams(; unified=on))
        return sprint(show, Compiler.typeinf_ircode(interp, calledinstance(finalizes, (Int,)), until)[1])
    end
    names, others = map(on -> Compiler.pass_names(nativeinterpreter(on)), (true, false))
    @test names == ["CC: IMPORT", "CC: INLINING", "CC: SROA", "CC: ADCE"]
    @test length(others) == 9 && !(names[1] in others)
    # Each pass changes this body, and the last one is where all of them end.
    new = [code(true, n) for n in 1:length(names)]
    @test allunique(new) && new[end] == code(true, nothing)
    @test new == [code(true, name) for name in names]
    # The names of the passes on `IRCode` are known too.
    @test map(name -> findfirst(==(code(true, name)), new), others) == [1, 1, 1, 2, 2, 3, 4, 4, 4]
    for on in (true, false), until in ("CC: NOSUCHPASS", 0, length(on ? names : others) + 1)
        @test_throws ErrorException code(on, until)
    end
    @test_throws ErrorException code(false, "CC: IMPORT")
end

@testset "`code_ircode` of `UnifiedIR`" begin
    show_(x) = sprint(show, MIME("text/plain"), x)
    for on in (true, false)
        interp = nativeinterpreter(on)
        code(until; kwargs...) = only(Base.code_ircode(finalizes, (Int,); interp, optimize_until=until, kwargs...))
        for until in Any[1, 2, 3, 4, "CC: SROA", nothing]
            ir, rt = code(until; unified=true)
            @test isa(ir, UnifiedIR.IR) && isempty(verify(ir)) && startswith(show_(ir), "func(")
            @test rt === code(nothing).second
            stage = isa(until, String) ? 3 : something(until, 4)
            on && @test sprint(show, Compiler.export_ircode(ir)) == sprint(show, code(stage).first)
        end
        @test_throws ErrorException code("CC: NOSUCHPASS"; unified=true)
    end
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
    opt.src.code, opt.src.ssavaluetypes, opt.src.ssaflags = code(), Any[Any for _ in 1:4], zeros(UInt32, 4)
    opt = Compiler.OptimizationState(opt.linfo, opt.src, NativeInterpreter())
    before = copy(opt.src.code)
    @test Compiler.run_unified_passes(opt.src, opt, 4) === nothing
    @test Compiler.run_unified_passes(opt.src, opt, 4, true) === nothing
    @test opt.src.code == before
    @test (@atomicswap Compiler.UNIFIED_REFUSED.n = n) == n + 2
end

# In the handler of a `try` there is another one, whose body drops the exception of that handler before it ends. No lowering
# makes that, and only the import does not take it. (Inference of today does not take a jump into a handler either.)
const IDENTITY = Base.uncompressed_ir(which(identity, (Any,)))
function dropsouter_code(world::UInt, source, self, x)
    src = copy(IDENTITY)
    x = Core.SlotNumber(2)
    call = Expr(:call, GlobalRef(Base, :sqrt), x) # it can throw, or nobody would need the handler
    src.code = Any[Core.EnterNode(5), call, Expr(:leave, Core.SSAValue(1)), Core.GotoNode(10),
        Core.EnterNode(11), Expr(:pop_exception, Core.SSAValue(1)), Core.GotoNode(8), call, Expr(:leave, Core.SSAValue(5)),
        Core.ReturnNode(x), Core.ReturnNode(x)]
    src.ssavaluetypes, src.ssaflags, src.debuginfo = 11, zeros(UInt32, 11), Core.DebugInfo(:none)
    return src
end
@eval dropsouter(x) = ($(Expr(:meta, :generated, dropsouter_code)); $(Expr(:meta, :generated_only)))

@testset "`code_ircode` of a body that is refused" begin
    interp = nativeinterpreter(true)
    n = @atomic Compiler.UNIFIED_REFUSED.n
    @test only(Base.code_ircode(dropsouter, (Int,); interp, unified=true)) == (only(methods(dropsouter)) => Any)
    @test only(Base.code_ircode(dropsouter, (Int,); interp)).second === Int
    @test (@atomicswap Compiler.UNIFIED_REFUSED.n = n) == n + 2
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
