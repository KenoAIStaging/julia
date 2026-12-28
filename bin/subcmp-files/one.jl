# one.jl DIR FILE NUMBER [v]: one query in its own process: answer and µs; with v also the types
include("pre.jl"); prelude(ARGS[2]); l = readlines("$(ARGS[1])/$(ARGS[2])")[parse(Int, ARGS[3])]; k, a, b = split(l, '\t'); X = Codec.dec(a); sub(Tuple{Int}, Tuple{Any})
if k == "f"; t = @elapsed begin U = Union{Main.Tag, X}; r = string(sub(X, U), sub(U, Union{X, Main.Tag, Missing}), sub(U, X)) end; Y = ""
else Y = Codec.dec(b); t = @elapsed r = Base.invokelatest(sub, X, Y); end
println(r, " ", round(1e6t; digits = 1)); length(ARGS) > 3 && println(short(X), "\n   <: ", short(Y))
