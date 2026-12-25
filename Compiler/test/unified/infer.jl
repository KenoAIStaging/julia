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

@testset "results become invalid, unified=$unified" for unified in ENGINES
    @testset "$(change[1])" for change in CHANGES, optimize in (true, false)
        @test survives(change; unified, optimize) == (change[1] === :not_related)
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
        @test length(through_ircode(frame, interpreter(s)).stmts) < length(good.stmts)
    end
end

@testset "what a type admits" begin
    P = Core.PartialStruct
    lattice = Compiler.fallback_lattice
    of(v) = k -> Some(v)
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
