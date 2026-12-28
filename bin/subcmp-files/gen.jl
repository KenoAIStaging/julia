# gen.jl KIND SEED N OUT: random queries (both directions). ga gb gc: small unions (from the reviews of the small-union patch); circ, deep1 to deep4: variables that depend on each other (from the stack overflow)
using Random
include("codec.jl"); const KIND, SEED0, NQ, OUTF = ARGS[1], parse(Int, ARGS[2]), parse(Int, ARGS[3]), ARGS[4]; const GEN = joinpath(@__DIR__, "gen")
ev(s) = Core.eval(Main, Meta.parse(s))
if KIND in ("ga", "gb", "gc")
    include(joinpath(GEN, Dict("ga" => "g3.jl", "gb" => "g4.jl", "gc" => "g5.jl")[KIND]))
    np(i) = KIND == "gc" ? pair5(SEED0 * 10_000_000 + i) : pair(SEED0 * 10_000_000 + i)
elseif KIND == "circ"
    s = replace(read(joinpath(GEN, "circ.jl"), String), r"^const SEED.*$"m => "const r = Xoshiro(SEED0)"); include_string(Main, first(split(s, "\nsub(@nospecialize")))
    np(i) = begin Random.seed!(r, hash((SEED0, i))); a = left(); b = right(); (ev(a), ev(b)) end
else
    const G = parse(Int, KIND[end:end]); s = replace(read(joinpath(GEN, "deep.jl"), String), r"^const SEED.*$"m => "const r = Xoshiro(hash((SEED0,$G)))", r"^const lim =.*$"m => "")
    include_string(Main, first(split(s, "\ninclude(\"codegen4.jl\")"))); include(joinpath(GEN, "deep4.jl"))
    np(i) = begin Random.seed!(r, hash((SEED0, G, i))); CNT[] = 0; a, b = (gen1, gen2, gen3, gen4)[G](); (ev(a), ev(b)) end
end
function go()
    open(OUTF, "w") do io
        for i in 1:NQ
            P = try np(i) catch; continue end; X, Y = P; (X isa Type && Y isa Type && X !== Union{} && Y !== Any && X !== Y) || continue
            a, b = try Codec.code(X), Codec.code(Y) catch; continue end; (length(a) > 1500 || length(b) > 1500) && continue
            println(io, "s\t", a, "\t", b); println(io, "s\t", b, "\t", a)
        end
    end
end
Base.invokelatest(go)
