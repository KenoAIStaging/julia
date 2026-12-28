# kind.jl PAIRS FROM OUT LIMIT: is a method that the lookup misses (see isect.jl) found if the types are simplified as plain master does it?
# Master replaces a variable that occurs once by its upper bound, also in the lower bound of another variable, like `A` in `where {A, B>:A}`.
# That is wrong, and fix/subtype-chained-lower-bound removes it, but it hides that the intersection of the unchanged types is empty (on master, too).
let s = read(joinpath(@__DIR__, "isect.jl"), String); i = findfirst("const PAIRS", s)[1]; j = findfirst("nv(x) =", s)[1]; k = findfirst("alarm(n) =", s)[1]
    include_string(Main, s[1:i-1] * s[j:k-1]); end
function occ(@nospecialize(t), v, inv, va, c)
    t === v && return !(inv || (va && !isconcretetype(v.ub))) && ((c[] += 1) <= 1 || isconcretetype(v.ub))
    t isa Union && return occ(t.a, v, inv, va, c) && occ(t.b, v, inv, va, c)
    t isa UnionAll && return t.var === v || (occ(t.var.lb, v, inv, va, c) && occ(t.var.ub, v, inv, va, c) && occ(t.body, v, inv, va, c))
    t isa Core.TypeofVararg && return (!isdefined(t, :T) || occ(t.T, v, inv, true, c)) && (!isdefined(t, :N) || occ(t.N, v, true, va, c))
    t isa Core.TypeEq && return occ(t.T, v, true, va, c)
    t isa DataType || return true
    tup = t.name === Tuple.name; all(p -> occ(p, v, inv || !tup, va, c), t.parameters)
end
function simplify(@nospecialize t)
    t isa UnionAll || return t
    b = simplify(t.body); u = b === t.body ? t : UnionAll(t.var, b)
    occ(b, t.var, false, false, Ref(0)) || return u
    try u{t.var.ub} catch; u end
end
io = open(ARGS[3], "a")
for (i, l) in enumerate(eachline(ARGS[1]))
    i < parse(Int, ARGS[2]) && continue
    X, Y = map(ev, split(l, '\t')[1:2]); print(io, i, "\t"); flush(io); ccall(:alarm, Cuint, (Cuint,), parse(Int, ARGS[4])); r = 0
    for (n, P, Q) in ((1, X, Y), (2, Y, X))   # 1: lookup of X, 2: lookup of Y, 3: both
        occursin('1', lookup(4i + 2n, P, Q)) || (occursin('1', lookup(4i + 2n + 1, simplify(P), simplify(Q))) && (r += n))
    end
    ccall(:alarm, Cuint, (Cuint,), 0); println(io, r, "\t0"); flush(io)
end
println(io, "end"); close(io)
