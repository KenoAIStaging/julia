# This file is a part of Julia. License is MIT: https://julialang.org/license

# From a body with unordered regions to one without. No part of `Compiler` needs this, so it lives
# in the tests; it is written to be copied.

"A row waits for itself. `rows` are the rows of one such circle, each uses the next."
struct CycleError <: Exception
    rows::Vector{Int}
end
Base.showerror(io::IO, e::CycleError) = print(io, "rows that wait for each other: ", join(("%$i" for i in e.rows), ", "))

# Something that is written in one piece, under conditions.
struct Piece
    row::Int                          # what it is made of
    kind::Symbol                      # :row, :operation, :arm (a region with an order), :choice, :name
    operands::Vector{Operand}         # of a :choice the condition and two values, of a :name the value
    path::Vector{Tuple{Operand,Bool}} # the conditions, the outer ones first
    needs::Vector{Int}                # values that have to be there
    gives::Vector{Int}
end
"An `if` that holds the pieces which one condition decides on."
struct Choice
    condition::Operand
    arms::NTuple{2,Vector{Union{Piece,Choice}}}
    choices::Vector{Piece}
    leaving::Vector{Tuple{Int,Int}}   # values that are used outside of it, and the arm that makes them
end

mutable struct Scheduler
    const old::IR
    const new::Builder
    const offset::Int                 # of the literals
    const values::Vector{Operand}     # what stands for each value of the old body; more than its rows, see `newvalue!`
    const types::Vector{Any}
    const regions::Dict{Int,Int}
    const clock::Any
    const ischoice::Any
    const rng::Any
end

"""
    schedule(ir; clock=nothing, ischoice=d -> false, rng=nothing) -> IR

Give the rows of all unordered regions of `ir` an order in which each value is there before it is used, so
that the result can be exported. Throws a `CycleError` if there is none.

**This is not part of `Compiler`. A package that works with unordered regions copies this file, and changes
it as it likes**; it uses nothing but the interface of `UnifiedIR`.

- Everything that is used counts, also in arms that are not taken, and an ordered operation waits for
  all that is used in it. So call `schedule` before the passes too: it finds the circles that the author of the
  program should hear about, and dead code may remove them.
- What is delayed must not look like a use. Before, turn `delay(x, init)` into two rows: `v = load(slot, init)`
  and `save(slot, x, v)`, whose operand `v` makes it the later one.
- An `if` with unordered arms is taken apart where its rows cannot stay together, for example if an arm uses a
  result of the same `if` that does not depend on this use. Neighbours with the same condition share one `if`.
- `clock(ir, i)` gives the conditions of a row in an unordered region, if they stand in an extra column: pairs
  of an operand and a `Bool`, the outer ones first. The result has no extra columns.
- `ischoice(d)`: is an `ext` row with the descriptor `d` and the operands `c, x, y` the value `x` if `c`, else
  `y`? The other one need not be there. All other `ext` rows are copied.
- `rng`: draw one of the possible orders, for tests. Otherwise pieces with the same conditions stay together if
  they can. The time is proportional to the number of rows times the number of those that could be next.
"""
function schedule(ir::IR; clock=nothing, ischoice=d -> false, rng=nothing)
    empty = emptycopy(ir)
    empty.columns = Column[]
    new = Builder(empty)
    n = nrows(ir.body)
    s = Scheduler(ir, new, appendliterals!(new, ir.body), fill(NOVALUE, n), Any[rowtype(ir, i) for i in 1:n],
        Dict(1 => 1), clock, ischoice, rng)
    copyregion!(s, 1)
    return finish!(new)
end

newvalue!(s::Scheduler, @nospecialize(type)) = (push!(s.values, NOVALUE); push!(s.types, type); length(s.values))
newoperand(s::Scheduler, x::Operand) = isrow(x) ? s.values[rowof(x)] : moved(x, s.offset)

##########################
# rows that have a place #
##########################

function copyregion!(s::Scheduler, r::Int)
    b = s.old.body
    foreach(i -> copyrow!(s, i), params(b, r))
    if isunordered(b, r)
        writepieces!(s, inorder!(s, pieces(s, r)), r) ? emit!(s.new, K_UNREACHABLE) : copyrow!(s, terminator(b, r))
    else
        for i in rows(b, r)
            isbinder(kind(b, i)) || kind(b, i) === K_NOP || copyrow!(s, i)
        end
    end
    return
end

"Append row `i`, with its regions and `out` rows if it is an operation."
function copyrow!(s::Scheduler, i::Int)
    ir, b, new = s.old, s.old.body, s.new
    k, a = kind(b, i), aux(b, i)
    a = k === K_CONTINUE ? s.regions[a] : auxkind(k) === AUX_ROW ? rowof(s.values[a]) : auxkind(k) === AUX_LITERAL ? a + s.offset : a
    isoperation(k) || (j = row!(new, k, a, rowtype(ir, i), rowflag(ir, i), rowinfo(ir, i), location(b, i)))
    rs = regions(b, i)
    isoperation(k) && ((j, news) = operation!(new, k, length(rs), a, rowflag(ir, i), location(b, i)))
    s.values[i] = rowval(j)
    foreach(x -> operand!(new, newoperand(s, x)), operands(b, i))
    isoperation(k) || return
    foreach((r, q) -> s.regions[r] = q, rs, news)
    for (r, q) in zip(rs, news)
        open!(new, q)
        copyregion!(s, r)
        close!(new)
    end
    foreach(o -> copyrow!(s, o), outs(b, i))
end

##########
# pieces #
##########

function pieces(s::Scheduler, r::Int)
    ps = Piece[]
    addpieces!(s, ps, r, Tuple{Operand,Bool}[])
    return ps
end
function addpieces!(s::Scheduler, ps::Vector{Piece}, r::Int, outer::Vector{Tuple{Operand,Bool}})
    ir, b = s.old, s.old.body
    need(xs, path) = Int[rowof(x) for x in Iterators.flatten((xs, map(first, path))) if isrow(x)]
    add(row, kind, xs, path, gives, needs=need(xs, path)) = push!(ps, Piece(row, kind, collect(Operand, xs), path, needs, gives))
    clockuses(i) = s.clock === nothing ? () : need((), collect(Tuple{Operand,Bool}, s.clock(ir, i)))
    outside(is, path) = append!(need((), path), Int[d for i in is for d in Iterators.flatten((uses(b, i), clockuses(i))) if !(d in is)])
    for i in rows(b, r)
        k = kind(b, i)
        (isbinder(k) || isterminator(k) || k === K_NOP) && continue
        path = s.clock === nothing ? outer : [outer; collect(Tuple{Operand,Bool}, s.clock(ir, i))]
        if k === K_BLOCK && isunordered(b, regions(b, i)[1])
            q = regions(b, i)[1]
            addpieces!(s, ps, q, path)
            foreach((o, x) -> add(o, :name, (x,), path, [o]), outs(b, i), operands(b, terminator(b, q)))
        elseif k === K_IF
            c = operand(b, i, 1)
            given = map(regions(b, i), (true, false)) do q, wanted
                inner = [path; (c, wanted)]
                if isunordered(b, q)
                    addpieces!(s, ps, q, inner)
                    return collect(Operand, operands(b, terminator(b, q)))
                end
                # an arm with an order can have several exits: it becomes a `block`
                new = Int[newvalue!(s, rowtype(ir, o)) for o in outs(b, i)]
                add(q, :arm, (), inner, new, outside(regionrows(b, q), inner))
                return map(rowval, new)
            end
            for (n, o) in enumerate(outs(b, i))
                # an arm that is never left has no values
                add(o, :choice, (c, (get(g, n, UNDEF) for g in given)...), path, [o])
            end
        elseif isoperation(k)
            add(i, :operation, (), path, collect(Int, outs(b, i)), outside(extent(b, i), path))
        elseif k === K_EXT && s.ischoice(auxvalue(b, i))
            add(i, :choice, operands(b, i), path, [i])
        else
            add(i, :row, operands(b, i), path, [i])
        end
    end
    return
end

"The pieces in an order that works."
function inorder!(s::Scheduler, ps::Vector{Piece})
    maker = Dict(v => n for (n, p) in enumerate(ps) for v in p.gives)
    waiting = zeros(Int, length(ps))
    users = [Int[] for _ in ps]
    for (n, p) in enumerate(ps), v in p.needs
        haskey(maker, v) || continue # it comes from outside
        push!(users[maker[v]], n)
        waiting[n] += 1
    end
    ready = findall(iszero, waiting)
    order = Piece[]
    path = Tuple{Operand,Bool}[]
    while !isempty(ready)
        # nothing runs after what is never left, so that comes last
        candidates = filter(k -> !isstuck(s, ps[ready[k]]), eachindex(ready))
        isempty(candidates) && append!(candidates, eachindex(ready))
        near(k) = common(ps[ready[k]].path, path) - length(ps[ready[k]].path) / 1000
        k = s.rng === nothing ? argmax(near, candidates) : rand(s.rng, candidates)
        n = popat!(ready, k)
        push!(order, ps[n])
        path = ps[n].path
        for u in users[n]
            (waiting[u] -= 1) == 0 && push!(ready, u)
        end
    end
    length(order) == length(ps) && return order
    # every piece that is left waits for another one of them
    n = findfirst(>(0), waiting)
    seen = Int[]
    while !(n in seen)
        push!(seen, n)
        n = first(maker[v] for v in ps[n].needs if haskey(maker, v) && waiting[maker[v]] > 0)
    end
    throw(CycleError([ps[k].kind === :arm ? owner(s.old.body, ps[k].row) : ps[k].row for k in seen[findfirst(==(n), seen):end]]))
end
"Is this an operation without an exit?"
function isstuck(s::Scheduler, p::Piece)
    b = s.old.body
    p.kind === :operation || p.kind === :arm || return false
    X, is = p.kind === :arm ? (owner(b, p.row), regionrows(b, p.row)) : (p.row, extent(b, p.row))
    return !any(e -> kind(b, e) === K_EXIT && target(b, e) == X, is)
end
"How many conditions do they have in common, from the outside?"
function common(p, q)
    n = 0
    while n < min(length(p), length(q)) && p[n+1] === q[n+1]
        n += 1
    end
    return n
end

################
# writing them #
################

"Put a piece behind the others, into the last `if` where that has the right condition."
function place!(items::Vector{Union{Piece,Choice}}, p::Piece, depth::Int=1)
    inside = depth <= length(p.path)
    inside || p.kind === :choice || return push!(items, p)
    condition = inside ? p.path[depth][1] : p.operands[1]
    c = isempty(items) ? nothing : items[end]
    if !(c isa Choice && c.condition === condition && !any(q -> any(in(p.needs), q.gives), c.choices))
        c = Choice(condition, (Union{Piece,Choice}[], Union{Piece,Choice}[]), Piece[], Tuple{Int,Int}[])
        push!(items, c)
    end
    inside ? place!(c.arms[p.path[depth][2] ? 1 : 2], p, depth + 1) : push!(c.choices, p)
    return
end

# These return whether nothing can run behind what they wrote.
function writepieces!(s::Scheduler, ps::Vector{Piece}, r::Int)
    items = Union{Piece,Choice}[]
    foreach(p -> place!(items, p), ps)
    # A value that is used outside of the `if`s in which it is made has to be handed out of them.
    made = Dict{Int,Vector{Tuple{Choice,Int}}}()
    walk(f, xs, around) = for x in xs
        x isa Piece && (f(x, around, around); continue)
        foreach(k -> walk(f, x.arms[k], [around; (x, k)]), 1:2)
        foreach(p -> f(p, [around; (x, 0)], around), x.choices)
    end
    walk((p, _, around) -> foreach(v -> made[v] = around, p.gives), items, Tuple{Choice,Int}[])
    leave!(v, around) = for (c, k) in get(made, v, ())
        any(x -> x[1] === c, around) || (v, k) in c.leaving || push!(c.leaving, (v, k))
    end
    walk((p, around, _) -> foreach(v -> leave!(v, around), p.needs), items, Tuple{Choice,Int}[])
    foreach(v -> leave!(v, ()), uses(s.old.body, terminator(s.old.body, r)))
    return any(x -> write!(s, x), items)
end

function write!(s::Scheduler, p::Piece)
    if p.kind === :name
        if p.operands[1] === UNDEF # no row but an `exit` may name that
            j, news = operation!(s.new, K_BLOCK, 1)
            open!(s.new, news[1])
            emit!(s.new, K_EXIT, UNDEF; aux=j)
            close!(s.new)
            s.values[p.row] = emit!(s.new, K_OUT; type=s.types[p.row])
        else
            s.values[p.row] = newoperand(s, p.operands[1])
        end
    elseif p.kind === :arm
        X = owner(s.old.body, p.row)
        j, news = operation!(s.new, K_BLOCK, 1, 0, UInt32(0), location(s.old.body, X))
        s.values[X] = rowval(j) # for the exits
        s.regions[p.row] = news[1]
        open!(s.new, news[1])
        copyregion!(s, p.row)
        close!(s.new)
        foreach(v -> s.values[v] = emit!(s.new, K_OUT; type=s.types[v]), p.gives)
    else
        copyrow!(s, p.row)
    end
    return isstuck(s, p)
end
function write!(s::Scheduler, c::Choice)
    j, news = operation!(s.new, K_IF, 2)
    operand!(s.new, newoperand(s, c.condition))
    nstuck = 0
    for k in 1:2
        open!(s.new, news[k])
        if any(x -> write!(s, x), c.arms[k])
            emit!(s.new, K_UNREACHABLE)
            nstuck += 1
        else
            xs = Operand[newoperand(s, p.operands[k+1]) for p in c.choices]
            append!(xs, (arm == k ? s.values[v] : UNDEF for (v, arm) in c.leaving))
            emit!(s.new, K_EXIT, xs...; aux=j)
        end
        close!(s.new)
    end
    nstuck == 2 && return true
    for v in Iterators.flatten((map(p -> p.row, c.choices), map(first, c.leaving)))
        s.values[v] = emit!(s.new, K_OUT; type=s.types[v])
    end
    return false
end
