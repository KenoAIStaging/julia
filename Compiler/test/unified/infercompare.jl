# This file is a part of Julia. License is MIT: https://julialang.org/license

# What two sessions of inferlib.jl say about the same code: return type, exception type, effects, edges and the types of statements.
# The first is the yardstick, which is today's engine.
#
#     c = Comparison(Session(; record=(m -> true)), Session(; unified=true, record=(m -> true)))
#     compare!(c, mi)        # infers it with both, and compares every frame that both have finished on the way
#     c.table                # how many are the same, better, worse, ...
#     c.found                # what is not the same

const COLUMNS = (:result, :exception, :effects, :rows, :edges)
struct Finding
    what::Symbol      # one of `COLUMNS`
    how::Symbol       # :worse, :better, :incomparable, :lost, :gained
    detail::String    # which effect, or the statement
    mi::MethodInstance
    first::Any
    second::Any
end
mutable struct Comparison
    const a::Session
    const b::Session
    const table::Dict{Tuple{Symbol,Symbol},Int}
    const found::Vector{Finding}
    const seen::Base.IdSet{MethodInstance}
    const lattice::Any
    const limit::Int       # of findings of a kind
end
Comparison(a::Session, b::Session; limit::Int=100_000) =
    Comparison(a, b, Dict{Tuple{Symbol,Symbol},Int}(), Finding[], Base.IdSet{MethodInstance}(), Compiler.ipo_lattice(interpreter(a)), limit)

function find!(c::Comparison, what::Symbol, how::Symbol, mi, @nospecialize(x), @nospecialize(y), detail::String="")
    n = c.table[(what, how)] = get(c.table, (what, how), 0) + 1
    how === :same || n > c.limit || push!(c.found, Finding(what, how, detail, mi, x, y))
    return nothing
end

"How type `y` compares with `x`, without what they say about arguments and variables."
function compared(lattice, @nospecialize(x), @nospecialize(y))
    x, y = plain(x), plain(y)
    x === y && return :same
    le = Compiler.:⊑(lattice, y, x)
    ge = Compiler.:⊑(lattice, x, y)
    return le && ge ? :same : le ? :better : ge ? :worse : repr(x) == repr(y) ? :same : :incomparable # `TypeVar`s are new each time
end
plain(@nospecialize x) = Compiler.widenslotwrapper(ignorelimited(x))
says(@nospecialize x) = (x = ignorelimited(x); x isa Union{Compiler.AnyConditional,Compiler.AnyMustAlias})

function compare!(c::Comparison, mi::MethodInstance)
    for s in (c.a, c.b)
        empty!(s.typings)
        s.limit = typemax(Int)
        infer(s, mi)
    end
    for (m, as) in c.a.typings
        bs = get(c.b.typings, m, nothing)
        bs === nothing && continue
        for a in as
            a.isconst && continue
            # with constant propagation more depends on which frame was first
            k = findfirst(b -> b.mi === a.mi && !b.isconst, bs)
            k === nothing || a.mi in c.seen || compare!(c, a, bs[k])
            push!(c.seen, a.mi)
        end
    end
    return nothing
end

function compare!(c::Comparison, a::Typing, b::Typing)
    mi = a.mi
    if a.isfinal != b.isfinal
        find!(c, :result, b.isfinal ? :better : :worse, mi, a.isfinal, b.isfinal, "limited accuracy")
        return nothing
    end
    how = compared(c.lattice, a.result, b.result)
    how === :same && says(a.result) != says(b.result) && (how = says(a.result) ? :lost : :gained)
    find!(c, :result, how, mi, a.result, b.result)
    find!(c, :exception, compared(c.lattice, a.exct, b.exct), mi, a.exct, b.exct)
    same = true
    for name in fieldnames(Compiler.Effects)
        x, y = getfield(a.effects, name), getfield(b.effects, name)
        x === y && continue
        same = false
        rank(v) = v isa Bool ? v : v === Compiler.ALWAYS_TRUE ? 2 : v === Compiler.ALWAYS_FALSE ? 0 : 1
        find!(c, :effects, rank(y) > rank(x) ? :better : rank(y) < rank(x) ? :worse : :incomparable, mi, a.effects, b.effects, string(name))
    end
    same && find!(c, :effects, :same, mi, nothing, nothing)
    dead = comparerows!(c, a, b)
    x, y = edgeset(a.edges), edgeset(b.edges)
    less, more = setdiff(x, y), setdiff(y, x)
    # an edge can go with a call that is never reached, or whose arguments are known better
    isempty(less) || find!(c, :edges, dead ? :better : :worse, mi, collect(less), collect(more), "$(length(less)) less")
    isempty(less) && !isempty(more) && find!(c, :edges, :more, mi, nothing, collect(more), "$(length(more)) more")
    isempty(less) && isempty(more) && find!(c, :edges, :same, mi, nothing, nothing)
    return nothing
end
const INEQUALITY = only(methods(Core.:(!==)))

"""
All that has to lead to a new result if it changes, whoever found it: which callee has a `CodeInstance`, and which one a
proof of its own that only this session knows, depends on the order of the work.
"""
function edgeset(edges::Vector{Any})
    out, proofs, todo = Set{Any}(), Base.IdSet{Any}(), Any[edges]
    while !isempty(todo)
        for e in pop!(todo)
            if e isa Compiler.LocalInferenceProof
                e in proofs || (push!(proofs, e); push!(todo, e.edges))
            elseif e isa Core.CodeInstance
                mi = Compiler.get_ci_mi(e)
                # inference has no edge to this method where it knows the outcome of the `===` in it
                mi.def === INEQUALITY && continue
                mi in out || (push!(out, mi); isdefined(e, :edges) && push!(todo, e.edges))
            elseif e isa MethodInstance
                e.def === INEQUALITY || push!(out, e)
            elseif e isa Core.Binding
                push!(out, e)
            end
        end
    end
    return out
end

"The types of the statements that have a value. Is there any that only `b` knows better?"
function comparerows!(c::Comparison, a::Typing, b::Typing)
    src = Compiler.retrieve_code_info(a.mi, Base.get_world_counter())
    src === nothing && return false
    ir = b.regions !== nothing ? b.regions.source.ir : a.regions !== nothing ? a.regions.source.ir : nothing
    if ir === nothing # two sessions of today's engine
        pairs = [(pc, a.types[pc], b.types[pc], false) for pc in eachindex(a.types) if src.code[pc] isa Expr && src.code[pc].head in (:call, :new, :foreigncall, :(=))]
    else
        p = Program(ir, src, nothing)
        unused(i) = b.regions !== nothing && isempty(b.regions.source.uses[i]) && !b.regions.source.assigned[i]
        pick(t, i) = t.regions === nothing ? t.types[p.main[i]] : t.types[i]
        pairs = [(p.main[i], pick(a, i), pick(b, i), unused(i)) for i in eachindex(p.main) if p.main[i] != 0]
    end
    better = false
    for (pc, x, y, unused) in pairs
        if x === Compiler.NOT_FOUND || y === Compiler.NOT_FOUND
            how = x === y ? :same : y === Compiler.NOT_FOUND ? :better : :worse
        else
            how = compared(c.lattice, x, y)
        end
        better |= how === :better
        # The type of a call whose result nobody uses is not asked for. A variable that nobody reads is a use.
        how === :worse && unused && y === Any && (how = :unused)
        how === :same ? find!(c, :rows, how, a.mi, nothing, nothing) : find!(c, :rows, how, a.mi, x, y, "statement $pc: $(short(src.code[pc]))")
    end
    return better
end

function report(io::IO, c::Comparison; examples::Int=5)
    println(io, "method instances: ", length(c.seen))
    for what in COLUMNS
        println(io, rpad(what, 10), join(("$how=$n" for ((w, how), n) in sort!(collect(c.table)) if w === what), "  "))
    end
    for what in COLUMNS, how in (:worse, :incomparable, :lost, :better)
        xs = sort!(filter(f -> f.what === what && f.how === how, c.found); by=f -> length(string(f.mi)))
        for f in first(xs, examples)
            println(io, what, " ", how, " ", f.detail, "\n   ", first(string(f.mi), 250), "\n      first  ", short(f.first), "\n      second ", short(f.second))
        end
    end
end
