# This file is a part of Julia. License is MIT: https://julialang.org/license

# Is what inference says true? See inferlib.jl. Both engines have to pass: the one on lowered code, and the one on `UnifiedIR`.

include("setup.jl")
include("interpreter.jl")
include("inferlib.jl")
include("inferprograms.jl")

const ENGINES = (false, true) # `unified` of `InferenceParams`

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
        faults = filter(x -> unified || !(x.kind in (:row_nothrow, :inferred_code)), check!(s, randomdefs(seed); bodies=seed % 4 == 0)) # `stale_nothrow` in inferprograms.jl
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
        faults = filter(x -> unified || x.kind !== :row_nothrow, check!(s, densedefs(seed); inputs=DENSE_INPUTS, signatures=DENSE_SIGNATURES)) # `stale_nothrow` in inferprograms.jl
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

# The value of a call that recurs matters if a variable gets it, also if nobody reads that: otherwise it would be `Any`, and what follows be reached.
@testset "a variable that nobody reads, unified=$unified" for unified in ENGINES
    m = load(Any[:(struct W{T}; x::T; end), :(f1(x) = (y = f1(W(x)); x)), :(f2(x, c) = (c && return 1; y = f1(W(x)); "a"))])
    s = Session(; unified)
    Base.invokelatest() do
        @test infer(s, m.f1, (Int,)).result.result === Union{}
        @test Compiler.widenconst(infer(s, m.f2, (Int, Bool)).result.result) === Int
    end
end

# The call would be deleted if its loop ended.
@testset "loops that never end, unified=$unified" for unified in ENGINES
    m = load(ENDLESS)
    s = Session(; unified)
    Base.invokelatest() do
        @testset "f$i" for i in 1:length(ENDLESS)
            @test !Compiler.is_terminates(infer(s, getglobal(m, Symbol(:f, i)), (Bool,)).result.ipo_effects)
        end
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

# What a handler sees of a variable: no value from a way that is never taken, and what was known of the value where the variable got it. Two things are
# still wider than with today's inference: what is known only where the body throws (`f9`), and a call in an inner `try` that never throws (`f10`).
@testset "types in a handler" begin
    m = load(Any[:(f1(n::Int, x::Nothing) = (v = 1; try; if x isa Nothing; v = "s"; end; maythrow(n); catch; return v; end; "")), # the other arm brings 1
        :(f2(n::Int, x) = (v = 1; try; for i in 1:3; v = "s"; end; maythrow(n); catch; return v; end; "")),
        :(f3(n::Int, x) = (x isa Int || return 0; v = x; try; v = maythrow(n); v = v + 1; catch; return v; end; 0)),
        :(f4(n::Int, x) = (x isa Int || return 0; try; x = maythrow(n); x = x + 1; catch; return x; end; 0)),
        :(f5(n::Int, x::Nothing) = (v = 1; try; try; if x isa Nothing; v = "s"; end; finally; maythrow(n); end; catch; return v; end; "")),
        :(f6(n::Int, x) = (v = 1; try; x isa Int && (v = "s"); maythrow(n); catch; return v; end; "")), # both ways are taken
        :(f7(n::Int, x::Nothing) = (v = 1; try; x isa Int && @goto(done); n == 3 && @goto(done); v = "s"; @label(done); maythrow(n); catch; return v; end; "")), # the first of two that bring 1 is not
        :(f8(n::Int, x) = (v = "s"; y = 1; try; while n > 0; if y isa Int; v = y; maythrow(n); end; y += 1; n -= 1; end; catch; return v; end; 0)), # more than 1 is known only in the second round
        :(f9(n::Int, x) = (try; if x isa Int; x = maythrow(n)::Int; end; catch; return x; end; 0)),
        :(f10(n::Int, x) = (v = 1; try; try; same(v); v = "s"; maythrow(n); catch; maythrow(n); end; catch; return v; end; "")), :(@noinline same(x) = x)])
    Base.invokelatest() do
        for (f, x, T) in ((m.f1, nothing, String), (m.f2, 1, String), (m.f3, 1, Int), (m.f4, 1, Int), (m.f5, nothing, String), (m.f6, 1, Union{Int,String}),
                (m.f7, nothing, Union{Int,String}), (m.f8, 1, Int), (m.f9, 1, Int), (m.f10, 1, String))
            for unified in ENGINES
                s = Session(; unified, watch=isprogram, fixpoint=unified)
                @test Compiler.widenconst(infer(s, f, (Int, x === nothing ? Nothing : Any)).result.result) === T broken=(unified && (f === m.f9 || f === m.f10))
                foreach(n -> run!(s, f, n, x), 1:8) # 3 and 8 throw
                f === m.f6 && foreach(n -> run!(s, f, n, "a"), 1:4)
                @test isempty(s.faults)
            end
        end
    end
end

# What a `Bool` says about an argument does not depend on the order in which the `return`s are visited.
@testset "conditions in results, unified=$unified" for unified in ENGINES
    m = load(Any[:(@noinline p(n) = Base.inferencebarrier(n == 1)::Bool),
        :(f1(n::Int, u, v) = u isa Expr && p(1) && (p(3) || p(n))),
        :(f2(n::Int, u, v) = u isa Expr && (u.args[1] isa Symbol || f2(n, u.args[1], v)) && (u.args[2] isa QuoteNode || u.args[2] isa Int)),
        :(f3(n::Int, u, v) = u isa Expr && p(1) && (p(3) ? v isa Int : v isa String)), # two arguments: the first one is taken
        :(g1(n::Int, u, v) = f1(n, u, v) ? u : nothing),
        :(g2(n::Int, u, v) = f2(n, u, v) ? u : nothing)])
    s = Session(; unified, watch=isprogram, fixpoint=unified)
    Base.invokelatest() do
        for f in (m.f1, m.f2)
            result = infer(s, f, (Int, Any, Any)).result.result
            @test result isa Core.InterConditional && result.slot == 3 && result.thentype === Expr && result.elsetype === Any
        end
        @test Compiler.widenconst(infer(s, m.g1, (Int, Any, Any)).result.result) === Union{Nothing,Expr}
        @test Compiler.widenconst(infer(s, m.g2, (Int, Any, Any)).result.result) === Union{Nothing,Expr}
        for n in 1:4, u in (1, Expr(:a), Expr(:a, :b, 1), Expr(:a, 2, 3), Expr(:a, :b, "c")), v in (1, "a")
            foreach(f -> run!(s, f, n, u, v), length(Meta.isexpr(u, :a) ? u.args : [1, 2]) == 2 ? (m.f1, m.f2, m.f3, m.g1, m.g2) : (m.f1, m.f3, m.g1))
        end
        @test isempty(s.faults)
    end
end

# `||` puts the first `return` behind everything else in the rows. If it was visited last, the broadcast would be inferred with `Union{}` for
# the type of `f1` before, and a type of its result never goes away.
@testset "a recursion that ends behind `||`, unified=$unified" for unified in ENGINES
    m = load(Any[:(function f1(n::Int, b::Bool); (n == 0 || b) && return 1; n == 3 && return f1(2, b); xs = f1.([n - 1], b); return length(xs); end)])
    s = Session(; unified, watch=isprogram, fixpoint=unified)
    Base.invokelatest() do
        @test Compiler.widenconst(infer(s, m.f1, (Int, Bool)).result.result) === Int
        types = last(only(ts for (k, ts) in s.typings if k.name === :f1)).types
        @test Vector{Int} in types && !any(T -> T isa Union && Vector{Union{}} <: T, types)
        foreach(n -> run!(s, m.f1, n, false), 0:4)
        @test isempty(s.faults)
    end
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
