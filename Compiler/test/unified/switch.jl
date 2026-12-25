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
    fold, fnew = map((old, new)) do ir
        ir.argtypes[1] = Tuple{} # the captures; none of the functions has any
        Core.OpaqueClosure(ir; isva=which(f, types).isva)
    end
    for args in ARGS
        expected = outcome(f, args...)
        @test isequal(outcome(fold, args...), expected)
        @test isequal(outcome(fnew, args...), expected)
    end
end

@testset "`optimize_until`" begin
    f = FUNCTIONS[findfirst(f -> nameof(f) === :catches, FUNCTIONS)]
    code(on, until) = string(optimized(native(on), f, (Int, Int), until))
    @test code(true, "CC: IMPORT") == code(true, 1) == code(true, "CC: COMPACT_1") != code(false, "CC: COMPACT_1")
    @test code(true, "CC: INLINING") == code(true, 2) != code(true, 1)
    @test code(true, "CC: ADCE") == code(true, 4) != code(true, 2)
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

@testset "a body that is refused" begin
    # a `try` without a body, which no lowering makes
    code() = Any[Expr(:call, GlobalRef(@__MODULE__, :note), Argument(2)), EnterNode(3), ReturnNode(Argument(2))]
    n = refused()
    old = optimized_code(false, identity, (Int,), code())
    @test refused() == n
    new = optimized_code(true, identity, (Int,), code())
    @test (@atomicswap Compiler.UNIFIED_REFUSED.n = n) == n + 1
    @test string(new) == string(old)
    # Stopping early, it goes the other way too, as far as that is the same.
    opt = inferred_code(true, identity, (Int,), code())
    for (stage, name) in (1 => "CC: COMPACT_1", 2 => "CC: COMPACT_2", 3 => "CC: SROA")
        @test string(Compiler.run_passes_ipo_safe(copy(opt.src), opt, stage)) == string(Compiler.run_ircode_passes(copy(opt.src), opt, name))
    end
    @test (@atomicswap Compiler.UNIFIED_REFUSED.n = n) == n + 3
end
