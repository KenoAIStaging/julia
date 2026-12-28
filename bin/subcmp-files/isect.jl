# isect.jl PAIRS FROM OUT LIMIT [WITNESSES]: for each pair of types X, Y: typeintersect and method lookup, both ways.
# With WITNESSES (from the outputs of a first run): for each of these closed types whether it is below X, below Y, and in the four results
abstract type Animal{T} end
struct Dog <: Animal{Dog} end
struct Bx{T}; x::T; end
const PAIRS, FROM, OUT, LIMIT = ARGS[1], parse(Int, ARGS[2]), ARGS[3], parse(Int, ARGS[4])
const POOL = Any[Int, Any, Union{}, Dog, Vector{Union{}}, Vector{Int}, Animal{Dog}, Union{Int,Dog}, Tuple{}, Vector{Vector{Union{}}}, Real, Bx{Dog}, Ref{Any}]
const POOLV = Any[0, 1, 2, :q, Int, Any, Union{}, String, Tuple{}, Tuple{Int}, Real, Val{1}, NTuple{2,Int}]
nv(x) = x isa UnionAll ? 1 + nv(x.body) : 0
below(@nospecialize(a), @nospecialize(b)) = try a <: b catch; false end
# Take an instance of each argument type with a `where`, such as `Vector{Real}` for `Vector{<:Real}`: only types that a value can have matter.
# So it doesn't count if the intersection lacks `Vector{Tuple{V,Int}} where V<:Int`, but not `Vector{Tuple{Int,Int}}`.
inst(@nospecialize t) = t isa UnionAll ? inst(t{t.var.ub}) : t
function plain(@nospecialize W)
    W isa DataType && W.name === Tuple.name || return W
    try Tuple{(p isa Core.TypeofVararg ? p : inst(p) for p in W.parameters)...} catch; nothing end
end
function witnesses(X, Y, seed, pool)
    n = nv(X); n == 0 && return (W = plain(X); W isa Type && below(W, X) && below(W, Y) ? Any[W] : Any[])
    out = Any[]; k = length(pool)
    for i in 0:(n <= 2 ? k^n : 170)-1
        idx = n <= 2 ? digits(i, base=k, pad=n) : [Int(hash((seed,i,j)) % k) for j in 1:n]
        W = try Core.apply_type(X, (pool[j+1] for j in idx)...) catch; continue end
        W = plain(W); W isa Type && below(W, X) && below(W, Y) && push!(out, W)
    end
    out
end
sh(t) = replace(string(t), r"var\"#?(\w+)#\d+\"" => s"\1")
ev(s) = Core.eval(Main, Meta.parse(s))
I(@nospecialize(a), @nospecialize(b)) = try typeintersect(a, b) catch e; typeof(e) end
# which of `f(::Y)` and `f(::Any)` apply to an argument of type `X`, and whether they cover it (c)
function lookup(k, @nospecialize(X), @nospecialize(Y))
    f = Symbol(:f, k); Core.eval(Main, :($f(::$Y) = 1; $f(::Any) = 2)); F = Base.invokelatest(getglobal, Main, f)
    ms = try Base.invokelatest(Base._methods_by_ftype, Tuple{typeof(F),X}, -1, Base.get_world_counter()) catch e; return string(nameof(typeof(e))) end
    ms isa Vector || return "?"; join(((Base.unwrap_unionall(m.method.sig).parameters[2] === Any && Y !== Any ? "2" : "1") * (m.fully_covers ? "c" : "") for m in ms))
end
alarm(n) = ccall(:alarm, Cuint, (Cuint,), n)
function go()
    io = open(OUT, "a"); W = length(ARGS) > 4 ? Dict((t = split(l, '\t'); t[1] => t[2:end]) for l in eachline(ARGS[5])) : nothing
    for (i, l) in enumerate(eachline(PAIRS))
        i < FROM && continue
        X, Y = try map(ev, split(l, '\t')) catch; continue end; X isa Type && Y isa Type || continue
        print(io, i, "\t"); flush(io); alarm(LIMIT); t = time_ns(); so = false
        P = I(X, Y); Q = I(Y, X); dt = (time_ns() - t) ÷ 1000; A = lookup(2i, X, Y); B = lookup(2i+1, Y, X); dl = (time_ns() - t) ÷ 1000 - dt
        ws = String[]
        if W === nothing
            for (p, q, s) in ((X, Y, 1), (Y, X, 2)), pool in (POOL, POOLV), w in witnesses(p, q, s, pool); s = sh(w); s in ws || length(s) > 400 || push!(ws, s); end
        else
            for s in unique(get(W, string(i), String[])); w = try ev(s) catch; continue end; w isa Type || continue
                push!(ws, string(s, "|", join(Int.((below(w, X), below(w, Y), below(w, P), below(w, Q)))))); end
        end
        alarm(0); println(io, join((sh(P), sh(Q), string(below(X, Y), below(Y, X)), A, B, dt, dl, ws...), "\t")); flush(io)
    end
    println(io, "end"); close(io)
end
go()
