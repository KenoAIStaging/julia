# This file is a part of Julia. License is MIT: https://julialang.org/license

# Is what inference says true? See inferlib.jl. Both engines have to pass, the one that works on `UnifiedIR` as soon as it is written.

include("setup.jl")
include("interpreter.jl")
include("inferlib.jl")
include("inferprograms.jl")

"Does `InferenceParams(; unified=true)` infer anything on `UnifiedIR`?"
function iswritten()
    try
        s = Session(; unified=true, record=(m -> true))
        infer(s, identity, (Int,))
        return haskey(s.counts, :frames_regions)
    catch e
        e isa ErrorException && endswith(e.msg, "is not written") || rethrow()
        return false
    end
end
const ENGINES = iswritten() ? (false, true) : (false,)

kindsof(faults) = sort!(unique!(Symbol[x.kind for x in faults]))

@testset "named programs, unified=$unified" for unified in ENGINES
    @testset "$(c.name)" for c in CASES
        s = Session(; unified, watch=isprogram, fixpoint=unified)
        faults = check!(s, c.defs; bodies=true)
        known = unified ? c.shared : c.master
        isempty(faults) || issubset(kindsof(faults), known) || foreach(println, faults)
        # the engine is wrong where the program says so, and that is what the test must find
        @test kindsof(faults) == known
        @test get(s.counts, :values, 0) > 0
        unified && @test s.counts[:frames_regions] > 0
    end
end

@testset "random programs, unified=$unified" for unified in ENGINES
    s = Session(; unified, watch=isprogram, fixpoint=unified, limit=60_000)
    for seed in 1:60
        faults = filter(x -> unified || !(x.kind in (:row_nothrow, :inferred_code)), check!(s, randomdefs(seed); bodies=seed % 4 == 0)) # master-items/44
        isempty(faults) || (println("seed ", seed); foreach(println, faults))
        @test isempty(faults)
    end
    @test s.counts[:values] > 100_000
    @test s.counts[:throws] > 100
    @test s.counts[:consistent] > 100
end

@testset "dense random programs, unified=$unified" for unified in ENGINES
    s = Session(; unified, watch=isprogram, fixpoint=unified, limit=20_000)
    for seed in 1:60
        faults = filter(x -> unified || x.kind !== :row_nothrow, check!(s, densedefs(seed); inputs=DENSE_INPUTS, signatures=DENSE_SIGNATURES)) # master-items/44
        isempty(faults) || (println("dense seed ", seed); foreach(println, faults))
        @test isempty(faults)
    end
    @test s.counts[:values] > 100_000
end

@testset "effects of loops, unified=$unified" for unified in ENGINES
    m = load(TERMINATES)
    s = Session(; unified)
    Base.invokelatest() do
        ends(f) = Compiler.is_terminates(infer(s, f, (Int, Any, Any)).result.ipo_effects)
        @test ends(m.f1)
        @test ends(m.f2)
        @test !ends(m.f3)
    end
end

@testset "the caught exception is not consistent, unified=$unified" for unified in ENGINES
    m = load(only(c for c in CASES if c.name === :exception_not_consistent).defs)
    s = Session(; unified)
    Base.invokelatest() do
        @test !Compiler.is_consistent(infer(s, m.f1, (Int, Any, Any)).result.ipo_effects)
    end
end

# A mutable object in the code taints the effects where it is put into a variable, also if only a handler could read that.
@testset "a mutable constant, unified=$unified" for unified in ENGINES
    m = load(Any[:(function f1(n::Int); x = 1; try; x = $(Ref(1)); n == 1 && throw(n); catch; return x === 1; end; true; end),
        :(function f2(n::Int); x = $(Ref(1)); try; n == 1 && throw(n); x = 2; n == 2 && throw(n); catch; return x === 2; end; true; end),
        :(function f3(n::Int); x = n > 1 ? $(Ref(1)) : n; return x === n; end),
        :(function f4(n::Int); x = 1; try; x = 3; n == 1 && throw(n); catch; return x === 1; end; true; end)])
    s = Session(; unified)
    Base.invokelatest() do
        untainted(f) = Compiler.is_inaccessiblememonly(infer(s, f, (Int,)).result.ipo_effects)
        @test !untainted(m.f1) && !untainted(m.f2) && !untainted(m.f3)
        @test untainted(m.f4) # it is the object that does it
    end
end

@testset "results become invalid, unified=$unified" for unified in ENGINES
    @testset "$(change[1])" for change in CHANGES, optimize in (true, false)
        @test survives(change; unified, optimize) == (change[1] === :not_related)
    end
end

# What a call in a cycle was found to do is only what is known of the callee by then. Here `iterate` seems to return `nothing`
# when the splat is first inferred, so that it calls `taken()`.
module Cycles
    struct Itr; n::Int; end
    @noinline taken() = Base.inferencebarrier(0)
    @noinline taken(x) = throw(x)
    splat(itr) = taken(itr...)
    function Base.iterate(itr::Itr, state::Int=0)
        itr.n == 0 && return nothing
        x = splat(Itr(itr.n - 1))
        return state == 0 ? (x, 1) : nothing
    end
    main(itr) = splat(itr)
end
@testset "a splat in a cycle with `iterate`" begin
    interp = Compiler.NativeInterpreter(; inf_params=InferenceParams(; unified=true, cache_owner=:cycles))
    @test !Compiler.is_nothrow(Base.infer_effects(Cycles.main, (Cycles.Itr,); interp))
end

# The flags of a call are those of the last visit, and not of all together: with the type that `t` has in the first round, `set!`
# writes only to its argument. Only a compiler that clears all of them (`IR_FLAGS_FOR_EFFECTS`) gets this right.
@testset "the flags of a call that is visited again" begin
    m = load(Any[:(mutable struct Holder; t::DataType; end), :(const NEXT = Holder(Float64)), :(const WRITTEN = Ref(0)),
        :(@noinline function set!(x, @nospecialize(t::DataType)); x[] = 1; t === Int || (WRITTEN[] += 1); nothing; end),
        :(function f1(n::Int); t = Int; for i in 1:n; set!(Ref(0), t); t = NEXT.t; end; end)])
    Base.invokelatest() do
        s = Session(; unified=true, record=isprogram, fixpoint=true)
        foreach(_ -> infer(s, m.f1, (Int,)), 1:2)
        @test s.counts[:fixpoints] > 0
        @test isempty(s.faults) broken=!isdefined(Compiler, :IR_FLAGS_FOR_EFFECTS)
    end
end

# Each check has to see what is wrong. What inference has said is changed here, and then the program runs.
@testset "the checks can fail" begin
    defs = Any[define(:f1, looks(:(x = maythrow(n) + 1; look(1, x); u isa Int && return x; throws(ArgumentError("z")))))]
    changed(t::Typing; kws...) = Typing((get(kws, f, getfield(t, f)) for f in fieldnames(Typing))...)
    function faultswith(change)
        s = Session(; watch=isprogram)
        m = load(defs)
        Base.invokelatest() do
            infer(s, m.f1, (Int, Any, Any))
            ts = only(values(s.typings))
            ts[1] = change(ts[1])
            for x in ((1, 1, 1), (3, 1, 1), (1, "a", 1))
                run!(s, m.f1, x...)
            end
        end
        return kindsof(s.faults)
    end
    total = Compiler.EFFECTS_TOTAL
    @test faultswith(identity) == []
    @test faultswith(t -> changed(t; result=String)) == [:result]
    @test faultswith(t -> changed(t; result=Core.Const(5))) == [:result]
    @test faultswith(t -> changed(t; exct=DomainError)) == [:exception]
    @test faultswith(t -> changed(t; types=Any[T === Int ? String : T for T in t.types])) == [:value]
    @test faultswith(t -> changed(t; types=Any[T === Int ? Union{} : T for T in t.types])) == [:value]
    @test faultswith(t -> changed(t; types=Any[Compiler.NOT_FOUND for _ in t.types])) == [:unreached]
    @test faultswith(t -> changed(t; flags=t.flags .| Compiler.IR_FLAG_NOTHROW)) == [:row_nothrow]
    @test faultswith(t -> changed(t; flags=t.flags .| Compiler.IR_FLAG_EFFECT_FREE)) == [:row_effects]
    @test faultswith(t -> changed(t; effects=Compiler.Effects(t.effects; nothrow=true))) == [:nothrow]
    @test faultswith(t -> changed(t; effects=Compiler.Effects(t.effects; effect_free=Compiler.ALWAYS_TRUE))) == [:effect_free]
end

# An assignment that may not have happened, and nothing else that throws: whoever takes the type of `ϒ (#undef)` for that of a call loses the rest.
@testset "code for others" begin
    m = load(Any[define(:f1, quote
        r = 0
        for i in 1:3
            local y
            try
                i == 2 && (y = i)
                maythrow(n)
            catch
            end
            @isdefined(y) && (r += 100y)
            y = 7
        end
        return r
    end)])
    Base.invokelatest() do
        s = Session(; unified=true)
        frame = infer(s, m.f1, (Int, Any, Any))
        @test any(x -> x isa Core.UpsilonNode && !isdefined(x, :val), frame.src.code)
        @test isempty(misread(frame.src))
        run(ir) = [(empty!(EVENTS); interpret(Compiler.import_ircode(ir), Any[m.f1, n, 1, 1]; foreign=FOREIGN).value) for n in 0:4]
        good = through_ircode(frame, interpreter(s))
        @test run(good) == run(through_ircode(frame, interpreter(s); coverage=true)) == [m.f1(n, 1, 1) for n in 0:4]
        # control: with the type that says that it throws
        for (k, x) in enumerate(frame.src.code)
            x isa Core.UpsilonNode && !isdefined(x, :val) && (frame.src.ssavaluetypes[k] = Union{})
        end
        @test !isempty(misread(frame.src))
        if Compiler.is_asserts() # then `convert_to_ircode!` itself notices it
            @test_throws AssertionError through_ircode(frame, interpreter(s))
        else
            @test length(through_ircode(frame, interpreter(s)).stmts) < length(good.stmts)
        end
    end
end

# Each callee is new when its caller is inferred, and in the cache when the checker visits the caller once more. The cache keeps less of an exception.
@testset "a callee throws a constant, unified=$unified" for unified in ENGINES
    s = Session(; unified, watch=isprogram, fixpoint=true)
    callee(name) = :(@noinline $name(n) = n === 3 ? throw(ArgumentError("c")) : n)
    @test isempty(check!(s, Any[callee(:c1), define(:f1, :(c1(n)))]))
    @test isempty(check!(s, Any[callee(:c2), define(:f1, :(try; c2(n); catch; end; 0))]))
    @test isempty(check!(s, Any[callee(:c3), define(:f1, looks(:(try; c3(n); catch e; look(1, e); return e; end; 0)))]))
    @test s.counts[:fixpoints] >= 3 && s.counts[:throws] >= 3
    # what is said about the call itself stays exact, and is checked
    @test any(ts -> any(t -> t.exct isa Core.Const, ts), values(s.typings))
end

# What the checker itself got wrong once.
@testset "which results hold for a call" begin
    m = load(Any[:(g(a, b) = a ? b : 0), :(function f1(n::Int, u, v); g(u isa Int, u); end), # `a` is a condition about `b` in there
        :(const BODIES = Ref(0)), :(@generated h(x) = BODIES[] += 1), # another body for each instance
        :(f3(x::Vector{T}, y) where {T} = (T, y)), :(struct Pair_; a; b; end), :(f4(n::Int, u, v) = (x = n; for i in 1:60; x = Pair_(x, x); end; x)), :(f5(n::Int, u, v) = u),
        :(f2(n::Int, u, v) = u isa Vector{<:Union{Int,String}}), # there is a `Vector{T}` before its `T` is bound
        :(f6(x::Union{Nothing,T}, y) where {T} = @isdefined(T) ? T : y)])
    Base.invokelatest() do
        s = Session(; unified=true, watch=isprogram, fixpoint=true)
        foreach(f -> infer(s, f, (Int, Any, Any)), (m.f1, m.f2, m.f4, m.f5))
        typings = only(ts for (k, ts) in s.typings if k.name === :g)
        @test any(t -> any(T -> T isa Compiler.Conditional, t.argtypes), typings)
        run!(s, m.f1, 1, 2, 3)
        run!(s, m.f1, 1, "a", 3)
        run!(s, m.g, true, "a") # the relation does not hold here
        checkbodies!(s, m.f3, (Vector, Any), Any[([1], 2)])
        @test s.counts[:body_not_specialized] == 1
        @test run!(s, m.f6, nothing, 2).value === 2 # `T` has no value
        @test run!(s, m.f6, 1, 2).value === Int
        @test run!(s, m.f2, 1, [1], 3).value === true
        x = m.f4(1, 1, 1)
        run!(s, m.f5, 1, x, 3)
        @test s.counts[:too_large] > 0
        @test isempty(s.faults)
        s = Session(; watch=isprogram)
        @test infer(s, m.h, (Any,)).result.result isa Core.Const
        run!(s, m.h, 1)
        @test m.BODIES[] == 2
        @test isempty(s.faults)
    end
end

@testset "what a type admits" begin
    P = Core.PartialStruct
    lattice = Compiler.fallback_lattice
    of(v) = k -> some(v)
    @test admits(1, Core.Const(1), nosubject) && !admits(2, Core.Const(1), nosubject)
    T = Compiler.tuple_tfunc(lattice, Any[Int, Core.Const("a")])
    @test admits((1, "a"), T, nosubject) && !admits((1, "b"), T, nosubject) && !admits(("a", "a"), T, nosubject)
    C = Compiler.Conditional(2, 0, Int, String)
    @test admits(true, C, of(1)) && !admits(true, C, of("a")) && admits(false, C, of("a")) && !admits(false, C, of(1)) && !admits(1, C, of(1))
    @test !admits(false, Compiler.Conditional(2, 0, Int, Union{}), nosubject)
    A = Compiler.MustAlias(2, 0, Kit.P, 1, Union{Int,Nothing,String})
    @test admits(1, A, of(Kit.P(1, 2))) && !admits(3, A, of(Kit.P(1, 2))) && !admits(1.5, A, nosubject)
    @test !admits(1, Union{}, nosubject)
end
