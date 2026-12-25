# This file is a part of Julia. License is MIT: https://julialang.org/license

# The optimizer with `OptimizationParams(; unified)` on and off, whatever the default is: both have
# to give code that does what the function does.

using Test
include("../newinterp.jl")
include("../irutils.jl")

# With a cache for each setting, so that callees are optimized with it too
@newinterp Unified
@newinterp NotUnified
unified(on::Bool) = (on ? Unified : NotUnified)(; opt_params=Compiler.OptimizationParams(; unified=on))
# Code that calls something can run only if the callees come from the native cache
native(on::Bool) = Compiler.NativeInterpreter(Base.get_world_counter(); opt_params=Compiler.OptimizationParams(; unified=on))

specialization(@nospecialize(f), types) = Compiler.specialize_method(Base._which(Base.signature_type(f, types)))
optimized(interp, @nospecialize(f), types, until=nothing) =
    Compiler.typeinf_ircode(interp, specialization(f, types), until)[1]::Compiler.IRCode
effects(interp, @nospecialize(f), types) =
    Compiler.typeinf_frame(interp, specialization(f, types), true).result.ipo_effects

mutable struct Counter
    n::Int
end
const LOG = Any[]
@noinline note(@nospecialize x) = (push!(LOG, x); nothing)
@noinline positive(x::Int) = x > 0 ? x : throw(DomainError(x))
"What a call returns or throws, and what it noted on the way."
function outcome(f, args...)
    empty!(LOG)
    result = try
        Base.invokelatest(f, args...)
    catch e
        typeof(e)
    end
    return result, copy(LOG)
end

const FUNCTIONS = Any[
    function straight(a, b)
        c = a + b
        c = c * c
        c - a
    end,
    function branches(a, b)
        x = a > b ? a : b
        if x > 3 && isodd(a) || b == 0
            x += 1
        elseif x == 2
            return -x
        end
        x
    end,
    function euclid(a, b)
        while b != 0
            a, b = b, rem(a, b)
        end
        a
    end,
    function nested(a, b)
        s = 0
        for i in 1:a, j in i:b
            j == 3 && continue
            s > 50 && break
            s += i * j
        end
        s
    end,
    function twoheaders(a, b)
        n = 0
        isodd(a) && @goto y
        @label x
        n += 1; note(:x)
        n > b && return n
        @label y
        n += 2; note(:y)
        n > 2b && return -n
        @goto x
    end,
    function changestype(a, b)
        x = a
        for i in 1:b
            x = x isa Int ? string(x) : length(x) + i
        end
        x
    end,
    function maybeundefined(a, b)
        a > 1 && (x = b)
        b > 1 && note(@isdefined(x))
        x + 1
    end,
    function catches(a, b)
        x = 0
        try
            x = a
            positive(b)
            x = b
        catch e
            note(e isa DomainError)
            x -= 1
        end
        x
    end,
    function finallys(a, b)
        x = a
        try
            try
                positive(a) == 3 && return x
                x = 10
            finally
                note(x)
                x += b
            end
            positive(b)
        catch
            return -x
        end
        x
    end,
    function retries(a, b)
        n = 0
        while true
            n += 1
            try
                n > a && return n
                positive(b - n)
                continue
            catch
                n > 5 && break
            else
                note(n)
            end
            note(:again)
        end
        -n
    end,
    function writes(a, b)
        c = Counter(a)
        try
            c.n = b
            positive(b)
            c.n += 1
        catch
            note(c.n)
        end
        c.n
    end,
    function undefinedincatch(a, b)
        local x
        try
            a > 1 && (x = a)
            positive(b)
        catch
            return @isdefined(x) ? x : -1
        end
        0
    end,
    function closes(a, b)
        f = x -> x + a
        s = f(b)
        for i in 1:2
            s += f(i)
        end
        map(f, (s, b))
    end,
    function boxes(a, b)
        s = 0
        foreach(x -> s += x, a:b)
        s
    end,
    function splats(a, rest...)
        length(rest) + sum((a, rest...))
    end,
    function preserves(a, b)
        r = Ref(a)
        GC.@preserve r begin
            b > 1 && unsafe_store!(Ptr{Int}(pointer_from_objref(r)), b)
            r[]
        end
    end,
    function inbounds(a, b)
        v = [a, b]
        s = 0
        @inbounds for i in eachindex(v)
            s += v[i]
        end
        s + v[b]
    end,
]
"The code of `f` with its variables, inferred on regions: today's passes on `IRCode` have to make the same of it as of what they get else."
function withvariables(@nospecialize(f), types)
    interp = Compiler.NativeInterpreter(Base.get_world_counter(); inf_params=Compiler.InferenceParams(; unified=true),
        opt_params=Compiler.OptimizationParams(; unified=false))
    frame = Compiler.typeinf_frame(interp, specialization(f, types), false, #=variables=#true)
    @test frame.regions !== nothing && length(frame.src.slotnames) == length(Base.uncompressed_ir(frame.linfo.def).slotnames)
    opt = Compiler.OptimizationState(frame, interp)
    opt.inferred = nothing # or the passes start from that body
    return Compiler.run_passes_ipo_safe(opt.src, opt)::Compiler.IRCode
end
const ARGS = [(a, b) for a in -1:4 for b in -1:4]

refused() = @atomic Compiler.UNIFIED_REFUSED.n

@testset "$f" for f in FUNCTIONS
    types = (Int, Int)
    before = refused()
    old, new = optimized(native(false), f, types), optimized(native(true), f, types)
    Compiler.verify_ir(old)
    Compiler.verify_ir(new)
    Compiler.verify_ir(optimized(unified(true), f, types))
    @test effects(unified(false), f, types) == effects(unified(true), f, types)
    @test refused() == before # or both would be the same code
    read = withvariables(f, types)
    Compiler.verify_ir(read)
    fold, fnew, fread = map((old, new, read)) do ir
        ir.argtypes[1] = Tuple{} # the captures; none of the functions has any
        Core.OpaqueClosure(ir; isva=which(f, types).isva)
    end
    for args in ARGS
        expected = outcome(f, args...)
        @test isequal(outcome(fold, args...), expected)
        @test isequal(outcome(fnew, args...), expected)
        @test isequal(outcome(fread, args...), expected)
    end
end

# Above, the result of `f` in this build is what is expected. If the build itself is wrong, that shows only here.
@testset "a handler sees what the body wrote" begin
    writes = FUNCTIONS[findfirst(f -> nameof(f) === :writes, FUNCTIONS)]
    @test outcome(writes, 1, -5) == (-5, Any[-5])
    @test outcome(writes, 1, 5) == (6, [])
    function reads(x)
        r = Ref("a")
        try
            r[] = "b"
            positive(x)
            r[] = "c"
        catch
            return r[]
        end
        return r[]
    end
    @test reads(-1) == "b" && reads(1) == "c"
end

@testset "`optimize_until`" begin
    f = FUNCTIONS[findfirst(f -> nameof(f) === :catches, FUNCTIONS)]
    code(on, until) = string(optimized(native(on), f, (Int, Int), until))
    @test code(true, "CC: IMPORT") == code(true, 1) == code(true, "CC: COMPACT_1") != code(false, "CC: COMPACT_1")
    @test code(true, "CC: INLINING") == code(true, 2) != code(true, 1)
    @test code(true, "CC: ADCE") == code(true, 4) != code(true, 2)
end

# An interpreter with passes of its own: what they make is what is stored.
@newinterp OwnPasses
function Compiler.run_passes_ipo_safe(ci::Core.CodeInfo, sv::Compiler.OptimizationState{OwnPasses},
                                      optimize_until::Union{Nothing,Int,String}=nothing)
    ir = @invoke Compiler.run_passes_ipo_safe(ci::Core.CodeInfo, sv::Compiler.OptimizationState,
                                              optimize_until::Union{Nothing,Int,String})
    ir.stmts[length(ir.stmts)][:stmt] = ReturnNode(42)
    return ir
end
@testset "a method of `run_passes_ipo_safe`, unified=$on" for on in (false, true)
    interp = OwnPasses(; opt_params=Compiler.OptimizationParams(; unified=on))
    @test only(code_typed(x -> x, (Int,); interp))[1].code == Any[ReturnNode(42)]
end

# A method with the signature that packages know, where `vtypes` has no type
@newinterp OwnFinalizer
Compiler.abstract_finalizer(::OwnFinalizer, ::Vector{Any}, vtypes, ::Compiler.AbsIntState) =
    Compiler.Future(Compiler.CallMeta(Nothing, DomainError, Compiler.EFFECTS_THROWS, Compiler.NoCallInfo()))
@testset "a method of `abstract_finalizer`, unified=$on" for on in (false, true)
    interp = OwnFinalizer(; inf_params=Compiler.InferenceParams(; unified=on))
    @test Base.infer_exception_type(r -> Core.finalizer(note, r), (Counter,); interp) === DomainError
end

"The optimizer's input for the only method of `f`, with the statements `code` in place of its own."
function inferred_code(on::Bool, @nospecialize(f), types, code::Vector{Any})
    interp = unified(on)
    mi = specialization(f, types)
    src = Base.uncompressed_ir(mi.def)
    src.code = code
    src.ssavaluetypes = length(code)
    src.ssaflags = zeros(UInt32, length(code))
    src.debuginfo = Core.DebugInfo(:none)
    frame = Compiler.InferenceState(Compiler.InferenceResult(mi), src, :no, interp)
    Compiler.typeinf(interp, frame)
    return Compiler.OptimizationState(frame, interp)
end
optimized_code(opt::Compiler.OptimizationState) = Compiler.run_passes_ipo_safe(opt.src, opt)
optimized_code(on::Bool, @nospecialize(f), types, code::Vector{Any}) = optimized_code(inferred_code(on, f, types, code))

global counter::Int = 0
@inline addone(x::Int) = x + 1

@testset "a body that is refused" begin
    # There is something to do for each pass: a callee to inline, a tuple for SROA, and a global whose type is resolved
    # last. Then comes a `try` in a handler, whose body drops the exception of that handler before it ends. No lowering
    # makes that, and only the import does not take it.
    global_(name) = GlobalRef(@__MODULE__, name)
    code() = Any[Expr(:call, global_(:note), Argument(2)), Expr(:call, global_(:addone), Argument(2)),
        Expr(:call, GlobalRef(Core, :tuple), SSAValue(2), 1), Expr(:call, GlobalRef(Core, :getfield), SSAValue(3), 1),
        global_(:counter), Expr(:call, global_(:note), SSAValue(5)),
        EnterNode(11), Expr(:call, global_(:positive), Argument(2)), Expr(:leave, SSAValue(7)), GotoNode(16),
        EnterNode(17), Expr(:pop_exception, SSAValue(7)), GotoNode(14), Expr(:call, global_(:note), 1), Expr(:leave, SSAValue(11)),
        ReturnNode(SSAValue(4)), ReturnNode(SSAValue(4))]
    n = refused()
    old = optimized_code(false, identity, (Int,), code())
    @test refused() == n
    new = optimized_code(true, identity, (Int,), code())
    @test (@atomicswap Compiler.UNIFIED_REFUSED.n = n) == n + 1
    @test string(new) == string(old)
    # Stopping early, it goes the other way too, as far as that is the same.
    stopped = map((1 => "CC: COMPACT_1", 2 => "CC: COMPACT_2", 3 => "CC: SROA")) do (stage, name)
        input() = (opt = inferred_code(true, identity, (Int,), code()); (opt.src, opt))
        ir = string(Compiler.run_passes_ipo_safe(input()..., stage))
        @test ir == string(Compiler.run_ircode_passes(input()..., name))
        ir
    end
    @test (@atomicswap Compiler.UNIFIED_REFUSED.n = n) == n + 3
    @test allunique([stopped..., string(new)]) # or it would not show where it stopped
end

# The value is only known when the read of the field is gone. Then the branch must not get it as if it were code.
mutable struct Holder
    x::Any
end
const TRUE = true
@testset "a condition that turns out to be $(repr(x))" for x in Any[:TRUE, GlobalRef(@__MODULE__, :TRUE), Core.SSAValue(1), Core.Argument(1), :(1 == 1), QuoteNode(true), 1]
    f = @eval () -> Holder($(QuoteNode(x))).x ? 1 : 2
    g = @eval () -> (Holder($(QuoteNode(x))).x ? nothing : nothing; 1) # both ways do the same
    for h in (f, g)
        ir = optimized(native(true), h, ())
        Compiler.verify_ir(ir)
        @test !any(stmt -> Base.isexpr(stmt, :new), ir.stmts.stmt)
        ir.argtypes[1] = Tuple{}
        @test outcome(Core.OpaqueClosure(ir)) == (TypeError, [])
    end
end
