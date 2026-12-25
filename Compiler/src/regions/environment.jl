# This file is a part of Julia. License is MIT: https://julialang.org/license

# What is known of a value besides the type of its row. `env` is what is known at the current row. Comments and tests name these
# rules by their numbers:
#
# 1. What an edge brings to a binder is evaluated with what is known on that edge.
# 2. What a `Conditional`, a `MustAlias` or a fact is about has to be the same value behind an edge. If the edge leaves operation `X`
#    or starts a round of loop `X`, that is so for the rows before `X`. In the place of any other row comes the binder that gets its value
#    on this edge, or else the row or the object that the value came from. If there is none, nothing is said any more. Otherwise a
#    condition that a loop carries would tell something about the value of the next round.
# 3. The outcome of a test tells something about the tested value and, if that was loaded from a field that cannot change, about the
#    object and the other loads of the field. A load of a global is not followed.
# 4. The tested `Bool` itself is known, too: in the arms of an `if`, and behind a `throw_undef_if_not`. So `@isdefined(x)` also tells
#    that later reads of `x` do not throw.
# 5. A binder that gets the same value on all edges is that value, as long as no other edge has been found: see `same` in `RegionState`.
#    What follows from this has to be found again when it ends.
# 6. Whoever reads here what is known of a row that is no operand of the current row makes the current segment a reader of it
#    (`readrow!`), so that it is visited again when that changes.
# 7. A parameter of a handler gets each value, from the start of the `try` or from a `stash`, that can be current at a row that throws. No
#    condition or fact from the body becomes one about the parameter: which of the values it has depends on the row that threw.

const MAX_REFINEMENT_STEPS = 8

function readrow!(frame::InferenceState, row::Int)
    regions = frame.regions::RegionState
    addreader!(regions.readers, row, regions.source.turn[frame.currbb])
    return nothing
end

"The row that operand `x` of a statement names, or 0."
statementrow(@nospecialize(x)) = isa(x, SSAValue) ? x.id : isa(x, SlotNumber) ? slot_id(x) : isa(x, Argument) ? x.n : 0

"""
    joinfacts(𝕃ᵢ, old::Environment, new::Environment)::Environment

What is known if control comes with either: a fact about a row that has one in both, with `tmerge` of the types. The tail
that both share stays as it is, but one side may have a newer fact about a row that has one there: then the older one is
that of the other side. Returns `old` itself if nothing changes. A fact that is gone does not come back, and
`tmerge` bounds the height of the others, so a loop ends.
"""
function joinfacts(𝕃ᵢ::AbstractLattice, old::Environment, new::Environment)
    a, b = old.facts, new.facts
    a === b && return old
    while factdepth(a) > factdepth(b)
        a = (a::Fact).next
    end
    while factdepth(b) > factdepth(a)
        b = (b::Fact).next
    end
    while a !== b
        a, b = (a::Fact).next, (b::Fact).next
    end
    tail = a
    # For each row that has a fact before the common tail, on either side: the last one of `old`, of `new` and in the tail
    lasts = Union{Fact,Nothing}[]
    place = old.rows.place
    lastfacts!(lasts, place, old.facts, tail, 1)
    lastfacts!(lasts, place, new.facts, tail, 2)
    absent = length(lasts) ÷ 3
    f = tail
    while f !== nothing && absent > 0
        k = Int(place[f.row])
        if k != 0 && lasts[k+2] === nothing
            lasts[k+2] = f
            absent -= 1
        end
        f = f.next
    end
    changed = false
    facts = tail
    # Many rows in a row often have the same types on both sides, as the loads of a field do: then they get the same one.
    left = right = typ = nothing
    for k = length(lasts)-3:-3:0
        was, is, common = lasts[k+1], lasts[k+2], lasts[k+3]
        row = was === nothing ? (is::Fact).row : was.row
        place[row] = 0
        was === nothing && (was = common)
        was === nothing && continue
        is === nothing && (is = common)
        if is === nothing
            changed = true
            continue
        end
        if was.typ !== left || is.typ !== right
            left, right = was.typ, is.typ
            typ = ⊑(𝕃ᵢ, right, left) ? left : tmerge(𝕃ᵢ, left, right)
        end
        typ === left || (changed = true)
        # Both sides have been where the fact in the tail was found, so it still holds. A join may be wider than that.
        common === nothing || !⊑(𝕃ᵢ, common.typ, typ) || continue
        facts = Fact(row, typ, facts)
    end
    return changed ? Environment(facts, old.rows) : old
end

"""
The facts from `f` up to `tail`, for `joinfacts`. Each row that has one gets three places in `lasts`, from `place[row]` on: for the last fact
of each of the two sides and for the one in the tail.
"""
function lastfacts!(lasts::Vector{Union{Fact,Nothing}}, place::Vector{Int32}, f::Union{Fact,Nothing}, tail::Union{Fact,Nothing}, side::Int)
    while f !== tail
        f = f::Fact
        k = Int(place[f.row])
        if k == 0
            k = length(lasts) + 1
            place[f.row] = k % Int32
            push!(lasts, nothing, nothing, nothing)
        end
        lasts[k-1+side] === nothing && (lasts[k-1+side] = f)
        f = f.next
    end
    return nothing
end
factdepth(f::Union{Fact,Nothing}) = f === nothing ? 0 : f.depth

"""
    origin(frame::InferenceState, env::Environment, row::Int)::Union{MustAlias,Nothing}

The field from which row `row` was loaded, if it cannot change: the `MustAlias` that is the type of the row, for which
`abstract_call_builtin` has seen to that (rule 3), with what `env` knows of the object. A load of a global has none.
"""
function origin(frame::InferenceState, env::Environment, row::Int)
    readrow!(frame, row)
    alias = ignorelimited(env.rows.types[row])
    isa(alias, MustAlias) || return nothing
    readrow!(frame, alias.slot)
    known = widenslotwrapper(ignorelimited(env[alias.slot].typ))
    if known !== alias.vartyp && !isa(known, Const)
        t, vartyp = widenconst(known), widenconst(alias.vartyp)
        dt, dvartyp = unwrap_unionall(t), unwrap_unionall(vartyp)
        if isa(dt, DataType) && isa(dvartyp, DataType) && dt.name === dvartyp.name && t <: vartyp
            return MustAlias(alias.slot, 0, known, alias.fldidx, alias.fldtyp)::MustAlias
        end
    end
    return alias
end

"""
The type of an object if the value of the field `alias` has type `typ`. It is the type that the object had if that is no news: a
`PartialStruct` that says nothing would look like something worth telling the callers, or worth a constant propagation.
"""
function withfield(𝕃ᵢ::AbstractLattice, alias::MustAlias, @nospecialize(typ))
    typ === Bottom && return Bottom
    if ⊑(𝕃ᵢ, alias.fldtyp, typ) && alias.fldidx <= datatype_min_ninitialized(unwrap_unionall(widenconst(alias.vartyp)))
        return alias.vartyp
    end
    object = form_mustalias_refinement(alias, typ)
    return object === nothing ? Bottom : object
end

"""
    refine(𝕃ᵢ, frame::InferenceState, env::Environment, row::Int, typ)::Environment

`env`, and the value of row `row` also has type `typ` (rule 3): a fact with the narrower of the two, one about the object of
its `origin` with the field narrowed (`form_mustalias_refinement`), one about the row that it is the `same` as, and so on, at most
8 steps. The other loads of that field that have been reached and are still needed get the same fact: they are among the uses of the object.
There is a fact even if it is no news (see `Environment`), but none that is wider than what is known. Registers the
current segment as a reader of every row whose type it uses (rule 6). The type of a `LimitedAccuracy` keeps its causes.
"""
function refine(𝕃ᵢ::AbstractLattice, frame::InferenceState, env::Environment, row::Int, @nospecialize(typ),
                steps::Int=MAX_REFINEMENT_STEPS)
    typ = ignorelimited(typ)
    typ === Bottom && return env # control does not get here
    readrow!(frame, row)
    known = env[row].typ
    old = ignorelimited(known)
    if isa(old, Conditional) && isa(typ, Const) && isa(typ.val, Bool)
        # The outcome of a test: it says something about the subject, here and wherever the value is tested again.
        value = typ.val::Bool
        side = value ? old.thentype : old.elsetype
        side === Bottom && return env # control does not get here either
        outcome = value ? Conditional(old.slot, 0, side, Bottom) : Conditional(old.slot, 0, Bottom, side)
        env = withfact(env, row, narrow_limited_typ(outcome, known))
        (steps == 0 || old.slot == row) && return env
        return refine(𝕃ᵢ, frame, env, old.slot, side, steps - 1)
    end
    new = narrower(𝕃ᵢ, typ, old)
    if new !== old || findfact(env, row) === nothing
        env = withfact(env, row, narrow_limited_typ(new, known))
    end
    steps == 0 && return env
    new = widenslotwrapper(ignorelimited(new))
    alias = origin(frame, env, row)
    if alias !== nothing && alias.slot != row
        env = refine(𝕃ᵢ, frame, env, alias.slot, withfield(𝕃ᵢ, alias, new), steps - 1)
        env = refineloads(𝕃ᵢ, frame, env, alias, row, new)
    end
    source = Int(env.rows.same[row])
    if source > 0
        env = refine(𝕃ᵢ, frame, env, source, new, steps - 1)
    end
    return env
end

"The narrower one of `typ` and the type `old` that is known; `old` itself if they cannot be compared."
function narrower(𝕃ᵢ::AbstractLattice, @nospecialize(typ), @nospecialize(old))
    wide = widenslotwrapper(old)
    # `isa(x, DataType)` has `DataType` as the type of `x` where it holds, see `isa_condition`
    (iskindtype(typ) || ⊑(𝕃ᵢ, typ, wide)) && !⊑(𝕃ᵢ, wide, typ) || return old
    return narrow_mustalias(𝕃ᵢ, typ, old)
end

"Row `row` is a load of the field `alias`, and that has type `typ`. So have the other loads of it that have been reached and are still needed."
function refineloads(𝕃ᵢ::AbstractLattice, frame::InferenceState, env::Environment, alias::MustAlias, row::Int, @nospecialize(typ))
    source = (frame.regions::RegionState).source
    users = source.uses[alias.slot]
    # the last user before the current row
    lo, k = users.start, users.stop
    while lo <= k
        m = (lo + k) >>> 1
        users.data[m] < frame.currpc ? (lo = m + 1) : (k = m - 1)
    end
    types = env.rows.types
    loads = Int[]
    while k >= users.start
        r = users.data[k]
        if !isneeded(frame, r, frame.currpc)
            k = Int(source.longer[k])
            continue
        end
        k -= 1
        r == row && continue
        readrow!(frame, r)
        other = ignorelimited(types[r])
        isa(other, MustAlias) && other.slot == alias.slot && other.fldidx == alias.fldidx && push!(loads, r)
    end
    isempty(loads) && return env
    place = env.rows.place
    lasts = Fact[]
    f = env.facts
    while f !== nothing
        if place[f.row] == 0
            push!(lasts, f)
            place[f.row] = length(lasts) % Int32
        end
        f = f.next
    end
    old = new = nothing
    for r in loads
        f = place[r] == 0 ? nothing : lasts[place[r]]
        known = f === nothing ? types[r] : f.typ
        if ignorelimited(known) !== old # often they all have the same type
            old = ignorelimited(known)
            new = narrower(𝕃ᵢ, typ, old)
        end
        new === old && f !== nothing || (env = withfact(env, r, narrow_limited_typ(new, known)))
    end
    for f in lasts
        place[f.row] = 0
    end
    return env
end

"""
    assume(𝕃ᵢ, frame::InferenceState, env::Environment, cond, value::Bool)::Union{Environment,Nothing}

What is known where the operand `cond` has been found to be `value`: the subject of its `Conditional` has the type of that side
(rule 3), and `cond` itself, if it is a row, has a fact too (rule 4): `Const(value)`, or if it was a `Conditional` one whose other
side is `Union{}`, so that a later test of it still says something about the subject. `nothing` if that cannot be.
"""
function assume(𝕃ᵢ::AbstractLattice, frame::InferenceState, env::Environment, @nospecialize(cond), value::Bool)
    row = statementrow(cond)
    if row == 0
        isa(cond, QuoteNode) && (cond = cond.value)
        return cond === !value ? nothing : env
    end
    known = ignorelimited(env[row].typ)
    maybe_extract_const_bool(known) === !value && return nothing
    return refine(𝕃ᵢ, frame, env, row, Const(value))
end

"""
    rekey(𝕃ᵢ, frame::InferenceState, env::Environment, X::Int, feed::Union{UnifiedIR.Feed,Nothing}, typ, [old])

The type `typ` of a value that goes along `feed` as seen behind the edge (rule 2). `X` is the first row that is not known there, or that
is another value in the next round of a loop. If the subject of a `Conditional` or `MustAlias` is no row before `X`, it becomes, in this
order: the binder that gets the same value on this edge, see `newsubject`; or it becomes a statement about the row that its subject is the
`same` as, or about the object from which it was loaded, and this is tried again; or it is widened. A subject before `X` can become the
binder, too: `old`, the type so far of the binder that gets this value, may be about that.

`feed` is `nothing` where no binder can be the subject: for a `stash` or the operands of a `try`, since the columns of a
handler get their values at different times, and for a `return`, where `X` is the first row after the arguments.
"""
function rekey(𝕃ᵢ::AbstractLattice, frame::InferenceState, env::Environment, X::Int,
               feed::Union{UnifiedIR.Feed,Nothing}, @nospecialize(typ), @nospecialize(old=nothing))
    wrapper = ignorelimited(typ)
    isa(wrapper, Union{Conditional,MustAlias}) || return typ
    feed === nothing && wrapper.slot < X && return typ
    new = lift(𝕃ᵢ, frame, env, wrapper) do subject::Int
        feed === nothing || return newsubject(frame, X, feed, subject, old)
        return subject < X ? subject : 0
    end
    new === nothing && (new = widenslotwrapper(wrapper))
    return isa(typ, LimitedAccuracy) ? LimitedAccuracy(new, typ.causes) : new
end

"""
    operandwrapper(𝕃ᵢ, frame::InferenceState, env::Environment, args::Vector{Any}, typ)

The type `typ` of an operand of a call. What a `Conditional` or `MustAlias` says about a row that is no operand is of no use for the
callee: say it about one of the operands `args`, if there is one whose value or field that is.
"""
function operandwrapper(𝕃ᵢ::AbstractLattice, frame::InferenceState, env::Environment, args::Vector{Any}, @nospecialize(typ))
    wrapper = ignorelimited(typ)
    isa(wrapper, Union{Conditional,MustAlias}) || return typ
    new = lift(𝕃ᵢ, frame, env, wrapper) do subject::Int
        for x in args
            statementrow(x) == subject && return subject
        end
        return 0
    end
    (new === nothing || new === wrapper) && return typ
    return isa(typ, LimitedAccuracy) ? LimitedAccuracy(new, typ.causes) : new
end

"""
The `Conditional` or `MustAlias` `wrapper` as a statement about the row that `accept` makes of its subject, 0 for none. If there is none,
try the row that the subject is the `same` as, then the object of which it was loaded, and so on. `nothing` if none is accepted.
"""
function lift(accept::F, 𝕃ᵢ::AbstractLattice, frame::InferenceState, env::Environment, @nospecialize(wrapper)) where {F}
    for _ = 1:MAX_REFINEMENT_STEPS
        wrapper = wrapper::Union{Conditional,MustAlias}
        subject = wrapper.slot
        accepted = accept(subject)::Int
        accepted == subject && return wrapper
        accepted == 0 || return withsubject(wrapper, accepted)
        readrow!(frame, subject)
        source = Int(env.rows.same[subject])
        if source > 0
            wrapper = withsubject(wrapper, source)
            continue
        end
        isa(wrapper, Conditional) || return nothing
        alias = origin(frame, env, subject)
        (alias === nothing || alias.slot == subject) && return nothing
        wrapper = Conditional(alias.slot, 0, withfield(𝕃ᵢ, alias, wrapper.thentype), withfield(𝕃ᵢ, alias, wrapper.elsetype))
    end
    return nothing
end

withsubject(x::Conditional, subject::Int) = Conditional(subject, 0, x.thentype, x.elsetype)::Conditional
withsubject(x::MustAlias, subject::Int) = MustAlias(subject, 0, x.vartyp, x.fldidx, x.fldtyp)::MustAlias

"""
    newsubject(frame, X::Int, feed::UnifiedIR.Feed, row::Int, old)

Which row a condition or alias about `row` is about behind the edge `feed`: a binder of the edge that gets the value of `row`, or `row`
itself if it stands before `X`, the first row that is not known there; 0 if there is none. If that leaves a choice: what the binder of the
condition is about already, by its type `old`; then the row that is still used behind the edge.
"""
function newsubject(frame::InferenceState, X::Int, feed::UnifiedIR.Feed, row::Int, @nospecialize(old))
    regions = frame.regions::RegionState
    old = ignorelimited(old)
    subject = isa(old, Union{Conditional,MustAlias}) ? old.slot : 0
    row < X && row == subject && return row
    if 0 < subject < X && (regions.same[row] == subject || regions.same[subject] == row)
        # They are the same value now. If that changes, this edge is followed again, and disagrees with the type of the binder then.
        readrow!(frame, row)
        readrow!(frame, subject)
        return subject
    end
    receiver = 0
    for k = 1:feed.count
        x = UnifiedIR.value(regions.source.ir.body, feed, k)
        UnifiedIR.isrow(x) || continue
        v = UnifiedIR.rowof(x)
        # or another row with the same value: if that changes, this edge is followed again, since the current row uses it
        v == row || regions.same[v] == row || continue
        p = UnifiedIR.binder(regions.source.ir.body, feed, k)
        p == subject && return p
        receiver == 0 && (receiver = p)
    end
    (receiver == 0 || row >= X) && return row < X ? row : receiver
    behind = feed.region == 0 ? UnifiedIR.lastrow(regions.source.ir.body, feed.target) : feed.target
    return last(frame.ssavalue_uses[row]) > behind ? row : receiver # `feed` is a user
end

"""
    crossing(frame::InferenceState, env::Environment, X::Int, to::Int)::Environment

The facts of `env` as seen behind an edge that leaves a region of `X` and goes to row `to` (rule 2): those about rows before `X`. If such
a fact is a `Conditional` or `MustAlias` whose subject is no such row, it is widened. The facts about a value that a binder receives are in
the type of the binder. An edge from `X` into one of its regions keeps all facts.

Facts about rows that nothing uses any more are left out: without that the list, which is searched and joined, would only grow.
"""
function crossing(frame::InferenceState, env::Environment, X::Int, to::Int)
    last = nothing # the last one in the list that cannot stay as it is: what follows it is shared
    f = env.facts
    while f !== nothing
        staysbefore(f, X) && isneeded(frame, f.row, to) || (last = f)
        f = f.next
    end
    last === nothing && return env
    kept = Fact[]
    f = env.facts
    while true
        f = f::Fact
        f.row < X && isneeded(frame, f.row, to) && push!(kept, f)
        f === last && break
        f = f.next
    end
    facts = last.next
    for i = length(kept):-1:1
        f = kept[i]
        typ = f.typ
        if !staysbefore(f, X)
            typ = isa(typ, LimitedAccuracy) ? LimitedAccuracy(widenslotwrapper(typ.typ), typ.causes) : widenslotwrapper(typ)
        end
        facts = Fact(f.row, typ, facts)
    end
    return Environment(facts, env.rows)
end
function staysbefore(f::Fact, X::Int)
    f.row < X || return false
    typ = ignorelimited(f.typ)
    return !isa(typ, Union{Conditional,MustAlias}) || typ.slot < X
end

"""
Does a statement at row `to` or behind it use row `row`, or one that comes again in the next round of a loop around `to`? For any row
before `to`. If not, a fact about the row is left out. One use of such a fact is lost with that: `refine` of a value that was loaded from
the row still asks for it, to say something about the row's other fields. Types are wider then, never wrong.
"""
isneeded(frame::InferenceState, row::Int, to::Int) = Int((frame.regions::RegionState).source.needed[row]) >= to
