# This file is a part of Julia. License is MIT: https://julialang.org/license

# Did a pass keep the order of a program with unordered regions? The judge knows the rules for the
# order of effects in doc/src/devdocs/unifiedir.md and no pass: it compares two runs, whose
# `Record`s say for each row that orders (rules 1 and 2) what it waited for.
#
#     before = run(mark!(ir), inputs)          # `inputs()`: a tuple of arguments for each tick
#     after = run(pass(copy(ir)), inputs)
#     lost(before, after)                      # nothing, or what is wrong
#
# A row is known by its location, which passes keep; `mark!` sets it. What the judge asks of `after`:
#
# - the same results, and the same effects as often; no effect that waited for a row that threw;
# - a row waits for every ordering row that it waited for before, if that is still needed (rules 3, 4);
# - rows of one ordered operation still run as one step (rule 5).

"Make the number of each row its location."
function mark!(ir::IR)
    stmts = ir.body.stmts
    for (i, s) in enumerate(stmts)
        stmts[i] = Stmt(s.kind, s.region, s.offset, s.noperands, s.aux, (Int32(i), Int32(0), Int32(0)))
    end
    return ir
end

struct Run
    ir::IR
    outcomes::Vector{Outcome} # one for each tick; the last one may have thrown
    record::Record
end
"""
Run a program for one tick after the other, as long as none throws. `inputs()` gives one tuple of arguments
for each, and puts the memory that the program uses in its first state.
"""
function run(ir::IR, inputs; kw...)
    record, delays = Record(), Dict{Int,Any}()
    outcomes = Outcome[]
    for xs in inputs()
        push!(outcomes, interpret(ir, collect(Any, xs); delays, record, kw...))
        outcomes[end].kind === :returned || break
    end
    return Run(ir, outcomes, record)
end

"What orders in a run, by (tick, location, which time)."
struct Order
    numbers::Dict{NTuple{3,Int},Int}
    names::Vector{NTuple{3,Int}}
    waits::Vector{BitSet}  # of each access, for all that comes before it by the rules
    counts::BitVector      # does it order, and do effects or results need it?
end
"""
`dead`: do reads count whose value nobody needs? `also`: names that count in any case. An object that was known
outside can be private after a dead row is gone; who waited for a write of it still does.
"""
function Order(r::Run; dead::Bool, also=())
    xs = r.record.accesses
    numbers, names, seen = Dict{NTuple{3,Int},Int}(), NTuple{3,Int}[], Dict{Tuple{Int,Int},Int}()
    for (n, x) in enumerate(xs)
        loc = Int(location(r.ir.body, x.row)[1])
        k = seen[(x.tick, loc)] = get(seen, (x.tick, loc), 0) + 1
        push!(names, (x.tick, loc, k))
        numbers[names[n]] = n
    end
    private = areprivate(r)
    counts = .!private .& (dead ? trues(length(xs)) : needed(r, private))
    for name in also
        haskey(numbers, name) && (counts[numbers[name]] = true)
    end
    return Order(numbers, names, closure(xs, counts), counts)
end
"Which accesses are only to objects that nobody else sees? They keep their order among each other, but order nothing else."
areprivate(r::Run) =
    map(x -> x.kind !== :throw && !isempty(x.memory) && all(p -> get(r.record.private, p[1], false), x.memory), r.record.accesses)
"All but the reads whose value nobody needs. Those that `skip` marks order nothing, so what only they use is not needed."
function needed(r::Run, skip=falses(length(r.record.accesses)); start=r.record.returned)
    xs = r.record.accesses
    all = copy(start)
    foreach(n -> xs[n].kind === :read || skip[n] || union!(all, xs[n].uses), eachindex(xs))
    more = filter!(>(0), collect(all)) # and what a read depends on that is needed itself
    while !isempty(more)
        n = pop!(more)
        skip[n] && continue
        for d in xs[n].uses
            d < 0 || d in all || (push!(all, d); push!(more, d))
        end
    end
    return BitVector(xs[n].kind !== :read || n in all for n in eachindex(xs))
end
function closure(xs::Vector{Access}, counts::BitVector)
    keep = BitSet(findall(counts))
    waits = BitSet[intersect!(BitSet(abs(d) for d in Iterators.flatten((x.uses, x.before))), keep) for x in xs]
    # a step starts when there is what all of it needs; the inner ones have higher numbers
    steps = Dict{Int,Vector{Int}}()
    for n in keep, s in xs[n].steps
        push!(get!(Vector{Int}, steps, s), n)
    end
    for s in sort!(collect(keys(steps)); rev=true)
        needs = setdiff!(union(BitSet(), (waits[n] for n in steps[s])...), steps[s])
        foreach(n -> union!(waits[n], needs), steps[s])
    end
    for n in eachindex(xs) # they are numbered in the order in which they ran
        for d in collect(waits[n])
            union!(waits[n], waits[d])
        end
    end
    return waits
end

"May the result depend on the order that the interpreter chose?"
function isopen(r::Run)
    r.record.open && return true
    xs = r.record.accesses
    # A read that nobody needs decides nothing, and an order through it need not last (rule 4). One that decided that
    # something does not run counts: with another value it may run.
    counts = needed(r; start=union(r.record.returned, r.record.decided))
    private = areprivate(r)
    among = closure(xs, counts)
    # what a step needs only for such an object, the others in it need not wait for
    others = closure(xs, counts .& .!private)
    memory = IdDict{Any,Vector{Tuple{Int,Int}}}()
    for (n, x) in enumerate(xs), (object, field) in x.memory
        counts[n] || continue
        waits = private[n] ? among[n] : others[n]
        before = get!(Vector{Tuple{Int,Int}}, memory, object)
        for (k, f) in before
            x.tick == xs[k].tick && (f == field || f == 0 || field == 0) && !(x.kind === xs[k].kind === :read) &&
                !(k in waits) && return true
        end
        push!(before, (n, field))
    end
    return false
end

"""
    lost(before::Run, after::Run)

What the program of `after` does that that of `before` may not do, or `nothing`. Ask `isopen(before)` first.
"""
function lost(x::Run, y::Run)
    X = Order(x; dead=false)
    Y = Order(y; dead=true, also=X.names[X.counts])
    xs, ys = x.record.accesses, y.record.accesses
    length(x.outcomes) == length(y.outcomes) || return "ends in tick $(length(y.outcomes)), not $(length(x.outcomes)): $(y.outcomes[end])"
    for (t, (a, b)) in enumerate(zip(x.outcomes, y.outcomes))
        a.kind === b.kind || return "tick $t: $(a.kind) $(repr(a.value)), and then $(b.kind) $(repr(b.value))"
        a.kind === :returned && !samevalue(a.value, b.value) && return "tick $t returns $(repr(a.value)), and then $(repr(b.value))"
    end
    threw = x.outcomes[end].kind === :threw ? length(x.outcomes) : 0
    maybe = Set((t, Int(location(x.ir.body, i)[1])) for (t, i) in x.record.maybe)
    say((t, loc, k)) = "row $loc" * (k == 1 ? "" : ", time $k,") * " in tick $t"
    for (n, name) in enumerate(Y.names)
        Y.counts[n] && ys[n].kind !== :read && !haskey(X.numbers, name) || continue
        # beside a row that threw, one may run that this run did not get to
        name[1:2] in maybe && continue
        return name[1] == threw ? "$(say(name)) no longer waits for a row that threw" : "$(say(name)) runs, and did not before"
    end
    for (n, name) in enumerate(X.names)
        X.counts[n] || continue
        k = get(Y.numbers, name, nothing)
        k === nothing && return "$(say(name)) does not run any more"
        a, b = xs[n], ys[k]
        a.kind === b.kind && samevalue(a.value, b.value) || return "$(say(name)): $(a.kind) $(a.value), and then $(b.kind) $(b.value)"
        a.atomic == b.atomic || return "$(say(name)): the memory order $(a.atomic), and then $(b.atomic)"
        for d in X.waits[n]
            get(Y.numbers, X.names[d], 0) in Y.waits[k] || return "$(say(name)) no longer waits for $(say(X.names[d]))"
        end
    end
    # Nothing comes between the rows of a step: there still is one with them and no others. How many are around
    # it does not matter.
    counted = Set(X.names[X.counts])
    steps = Set(values(together(Y, ys, counted)))
    for names in values(together(X, xs, counted))
        length(names) == 1 || names in steps || return "$(join(say.(sort!(collect(names))), ", ")) are not one step any more"
    end
    return nothing
end
"The rows of each step, those of `counted`."
function together(o::Order, xs::Vector{Access}, counted)
    steps = Dict{Int,Set{NTuple{3,Int}}}()
    for (n, x) in enumerate(xs), s in x.steps
        o.names[n] in counted && push!(get!(Set{NTuple{3,Int}}, steps, s), o.names[n])
    end
    return steps
end

"Is `e` an event of a row that could run in tick `t`, but did not get to because another one threw?"
mayrun(x::Run, t::Int, e) = any(x.record.maybe) do (tick, i)
    tick == t && any(o -> isliteral(o) && literal(x.ir.body, o) === e[1], operands(x.ir.body, i))
end

times(@nospecialize(v), events) = count(w -> samevalue(v, w), events)
"""
    lost(before::Run, outcomes::Vector{Outcome})

The same for a program that ran as ordinary code. Each call of `event` begins with a tag of its own.
"""
function lost(x::Run, outcomes::Vector{Outcome})
    X = Order(x; dead=false)
    xs = x.record.accesses
    length(x.outcomes) == length(outcomes) || return "ends in tick $(length(outcomes)): $(outcomes[end])"
    for (t, (a, b)) in enumerate(zip(x.outcomes, outcomes))
        a.kind === b.kind || return "tick $t: $(a.kind) $(repr(a.value)), and as native code $(b.kind) $(repr(b.value))"
        mine = [n for n in eachindex(xs) if xs[n].tick == t && xs[n].kind === :effect]
        # if a `try` caught something, the rows beside the one that threw may have run or not
        caught = any(x -> x.tick == t && x.kind === :throw && !(a.kind === :threw && x.value === a.value), xs)
        if a.kind === :returned
            samevalue(a.value, b.value) || return "tick $t returns $(repr(a.value)), and as native code $(repr(b.value))"
            total = sum(n -> length(xs[n].value), mine; init=0)
            total == length(b.events) || caught || return "tick $t: $total events, and as native code $(length(b.events))"
        elseif isempty(x.record.maybe) && !any(n -> xs[n].tick == t && xs[n].kind === :throw && samevalue(xs[n].value, b.value), eachindex(xs))
            return "tick $t: native code throws $(b.value)"
        end
        done = BitSet()
        for (m, e) in enumerate(b.events)
            k = findfirst(n -> !(n in done) && any(v -> samevalue(v, e), xs[n].value), mine)
            if k === nothing
                mayrun(x, t, e) && continue
                return "tick $t: native code has the event $e"
            end
            late = filter(d -> xs[d].tick == t && xs[d].kind === :effect && !isempty(xs[d].value) && !(d in done), X.waits[mine[k]])
            # and if one of several that are equal did not run, it is not known which one
            caught && filter!(d -> any(v -> any(w -> samevalue(v, w), b.events[m+1:end]) &&
                times(v, b.events) == sum(n -> times(v, xs[n].value), mine), xs[d].value), late)
            isempty(late) || return "tick $t: as native code, $e comes before $(xs[first(late)].value)"
            push!(done, mine[k])
        end
    end
    return nothing
end
