# This file is a part of Julia. License is MIT: https://julialang.org/license

# Dead code, constant branches, narrowing of joins.
#
# A scan forwards goes to all rows that control can reach, and folds on the way (`scan!`). A scan backwards marks what
# they need (`live!`). What has no mark is dropped (`dropunused!`). In a body without unordered regions one round finds
# everything, because each value but that of a loop parameter is seen before its uses. In others the driver repeats `dead!`.

using .UnifiedIR: COPY, CUT, DROP, NOHANDLER, NOINTS, NOOPERANDS, PUT1, PUT2, action,
    anyadded, columnsflatten, eachadded, lastrow, newfeed, saysmore

# What is known of a row ...
const ROW_REACHED = 0x01 # Control may get here. A row that the plan drops counts: others may be inserted before it.
const ROW_USED = 0x02
const ROW_COUNTED = 0x04 # it stays, and what it uses has been counted
const ROW_PASSED = 0x08  # the scan backwards has seen it, and it was not needed
const ROW_SKIPPED = 0x10 # an operation that goes as a whole
# (`scan!` sets REACHED. `live!` sets the others: a row that is needed has USED, COUNTED or both; PASSED and SKIPPED
# say that it was not needed when the scan came by. SKIPPED is taken back, PASSED stays though the row is counted later.)
# ... of a region ...
const REGION_THROWS = 0x01
# ... and of an operation, kept at its first region:
const OP_CONTINUED = 0x02 # one of its regions is restarted

struct Stashed
    value::Operand
    next::Int32
end
const NOSTASHED = Stashed[]

"What `scan!` and `live!` find out."
mutable struct DeadCode
    const p::Plan
    const row::Vector{UInt8}      # by the number of the row
    const uses::Vector{Int32}     # the same: how many operands name it
    const region::Vector{UInt8}
    # By first region of an operation: the `exit` by which control leaves it, 0 if none does, -1 for several.
    const exits::Vector{Int32}
    # The same: how far out it is noticed that the operation runs, apart from its results. That is the outermost operation
    # that something inside leaves, 0 for an effect. Less than the operation itself: it is needed.
    const reach::Vector{Int32}
    # The value that all feeders of a `param` or `out` row give it. `NOVALUE`: none so far. `UNDEF`: they differ.
    const same::Vector{Operand}
    hasunion::Bool                # is there a join of a `Union` type?
    named::Vector{Bool}           # which rows any operand names, see `isnamed`
    # The feeders of each join that `live!` has counted, as linked lists
    const lastfeeder::Vector{Int32}
    const nextfeeder::Vector{Int32}
    # What the parameter of a handler gets from each `stash` that `live!` has counted, as long as nobody needs it: a linked list, too
    laststashed::Vector{Int32}    # by the number of the parameter; empty if there is none
    const stashed::Vector{Stashed}
    const work::Vector{Int32}     # rows that turned out to be needed after they had been passed
    const reopened::Vector{Int32} # operations that were skipped, and one of whose values is needed after all
end
const NOFLAGS = UInt8[]
const NOBOOLS = Bool[]
function DeadCode(p::Plan)
    b = p.ir.body
    n = nnumbers(p)
    nr = nregions(b)
    row, uses = zeros(UInt8, n), zeros(Int32, n)
    # No joins, and all definitions are passed after their uses: the rest is not needed. (Not so for rows that the plan adds
    # at one place, which are visited forwards.)
    if nr == 1 && !b.unordered && isempty(p.last)
        return DeadCode(p, row, uses, NOFLAGS, NOINTS, NOINTS, NOOPERANDS, false, NOBOOLS, NOINTS, NOINTS, NOINTS, NOSTASHED, NOINTS, NOINTS)
    end
    same = Vector{Operand}(undef, n)
    for d in 1:n
        same[d] = NOVALUE
    end
    reach = fill!(Vector{Int32}(undef, nr), typemax(Int32))
    return DeadCode(p, row, uses, zeros(UInt8, nr), zeros(Int32, nr), reach, same, false, NOBOOLS, zeros(Int32, 2nr),
        zeros(Int32, nrows(b)), NOINTS, Stashed[], Int32[], Int32[])
end

isreached(s::DeadCode, d::Int) = s.row[d] & ROW_REACHED !== 0x00
isused(s::DeadCode, d::Int) = s.row[d] & ROW_USED !== 0x00
iscounted(s::DeadCode, d::Int) = s.row[d] & ROW_COUNTED !== 0x00
isforwarded(p::Plan, d::Int) = !isempty(p.to) && p.to[d] !== NOVALUE
hasadded(p::Plan, i::Int) = !isempty(p.last) && p.last[i] != 0
firstregion(b::Body, X::Int) = regionof(b, X + 1)
"Is `r` the last region of its operation?"
islastregion(b::Body, r::Int) = r == nregions(b) || owner(b, r + 1) != owner(b, r)
"The row that comes after operation `X` and its `out` rows."
rowafter(b::Body, X::Int) = last(outs(b, X)) + 1

############
# forwards #
############

"""
    scan!(s, state)

Visits the rows that control reaches if the plan is applied, as the walk of `rebuild` will, and marks them. Notes which
operations do something besides their results. Also adds to the plan what follows from types and constants alone. What a
row says about its uses is known before they are visited, but for those that come round a loop.
"""
function scan!(s::DeadCode, state::PassState)
    p = s.p
    b = p.ir.body
    i = 1
    while i != 0
        s.row[i] |= ROW_REACHED
        hasadded(p, i) && scanadded!(s, state, i)
        k = kind(b, i)
        a = action(p, i)
        if isoperation(k)
            i = a === DROP ? rowafter(b, i) : enter!(s, state, i, k, a)
            continue
        end
        ends = UnifiedIR.isterminator(k)
        if a === DROP
        elseif ends
            scanend!(s, i, k)
        elseif isbinder(k)
            isa(rowtype(p.ir, i), Union) && binderjoin(p, i)[1] != 0 && (s.hasunion = true)
        else
            if k === K_STASH
                seenfeed!(s, feed(b, i)::Feed)
            else
                foldrow!(s, state, i)
                foldcut!(p, i)
                a = action(p, i)
            end
            a === DROP || scaneffects!(s, i, regionof(b, i))
            ends = a === CUT
        end
        i = ends ? leave!(s, state, regionof(b, i)) : i + 1
    end
    return nothing
end

@noinline function scanadded!(s::DeadCode, state::PassState, i::Int)
    p = s.p
    r = regionof(p.ir.body, i)
    eachadded(p, i) do d
        d <= length(s.row) || return nothing # `foldrow!` has made it
        if kind(p, d) === K_STASH
            xs = operands(p, d)
            for q in 1:2:length(xs)
                seen!(s, rowof(xs[q]), xs[q+1])
            end
        else
            foldrow!(s, state, d)
        end
        isdropped(p, d) || scaneffects!(s, d, r)
        nothing
    end
end

"What row `d`, which stands in region `r` and is no operation or terminator, does besides its value."
function scaneffects!(s::DeadCode, d::Int, r::Int)
    p = s.p
    isremovable(p, d) && return nothing
    k = kind(p, d)
    k === K_NOP && return nothing
    if k === K_STASH
        # Of what lies between it and its `try`. That one is never idle as long as it has a handler.
        busy!(s, r, aux(p, d))
        return nothing
    end
    busy!(s, r, 0)
    # The other rows that mean something by their place do not throw, whatever their flags say.
    (k === K_EXPR || k === K_LATESTWORLD || !ispositional(k)) && !has_flag(rowflag(p, d), IR_FLAG_NOTHROW) && throws!(s, r)
    return nothing
end
throws!(s::DeadCode, r::Int) = (isempty(s.region) || (s.region[r] |= REGION_THROWS); nothing)

"""
The operations around region `r` are needed for more than their results: up to operation `X`, without it, or all if it is 0.
Only the innermost one is told, and hands it on when `leave!` is done with it: else deep nests would need quadratic time.
"""
function busy!(s::DeadCode, r::Int, X::Int)
    r == 1 && return nothing
    r1 = firstregion(s.p.ir.body, owner(s.p.ir.body, r))
    s.reach[r1] = min(s.reach[r1], X % Int32)
    return nothing
end
"Is operation `X`, which the scan has left, needed for more than its results?"
isbusy(s::DeadCode, X::Int) = s.reach[firstregion(s.p.ir.body, X)] < X

"One of the feeders of the `param` or `out` row `d` gives it the value `x`."
function seen!(s::DeadCode, d::Int, x::Operand)
    x = resolve(s.p, x)
    (x === UNDEF || x === rowval(d)) && return nothing
    y = s.same[d]
    s.same[d] = y === NOVALUE || y !== UNDEF && issame(s.p.ir.body, x, y) ? x : UNDEF
    return nothing
end
function seenfeed!(s::DeadCode, f::Feed)
    b = s.p.ir.body
    for q in 1:f.count
        seen!(s, binder(b, f, q), value(b, f, q))
    end
end

"The terminator in row `i`."
function scanend!(s::DeadCode, i::Int, k::Kind)
    b = s.p.ir.body
    r = regionof(b, i)
    r == 1 && return nothing
    if k === K_EXIT
        X = aux(b, i)
        r1 = firstregion(b, X)
        s.exits[r1] = s.exits[r1] == 0 ? i % Int32 : Int32(-1)
        busy!(s, r, X)
        noperands(b, i) != 0 && seenfeed!(s, feed(b, i)::Feed)
    elseif k === K_CONTINUE
        # The loop may not end, and so may all that is around it.
        s.region[firstregion(b, target(b, i))] |= OP_CONTINUED
        busy!(s, r, 0)
        noperands(b, i) != 0 && seenfeed!(s, feed(b, i)::Feed)
    else
        busy!(s, r, owner(b, activation(b, i)))
    end
    return nothing
end

"Operation `X`, for which the plan has the action `a`. Returns the row with which the scan goes on."
function enter!(s::DeadCode, state::PassState, X::Int, k::Kind, a::UInt8)
    p = s.p
    b = p.ir.body
    r1 = firstregion(b, X)
    if k === K_IF
        if a === COPY
            x = operand(p, X, 1)
            T = argextype(x, p)
            if T !== Bool
                T = widenconditional(T)
                if isa(T, Const) && isa(T.val, Bool) && mayfold(p, x)
                    putregion!(p, X, T.val ? 1 : 2)
                    a = action(p, X)
                elseif !⊑(state.lattice, T, Bool)
                    busy!(s, r1, 0)
                    throws!(s, regionof(b, X))
                end
            end
        end
        a === PUT2 && return terminator(b, r1) + 1
    elseif k === K_ANYLOOP || k === K_TRY && a === COPY
        f = noperands(b, X) != 0 ? feed(b, X) : nothing # a `try` may have a scope alone
        f === nothing || seenfeed!(s, f)
    elseif k === K_EXTOP
        flag = rowflag(p, X)
        has_flag(flag, IR_FLAGS_REMOVABLE) && rowtype(p, X) !== Union{} || busy!(s, r1, 0)
        has_flag(flag, IR_FLAG_NOTHROW) || throws!(s, regionof(b, X))
    end
    if a === UnifiedIR.CALLBACK # nobody knows what it will be
        busy!(s, r1, 0)
        throws!(s, regionof(b, X))
    end
    return X + 1
end

"Region `r` has ended. Returns the row with which the scan goes on, 0 at the end of the body."
function leave!(s::DeadCode, state::PassState, r::Int)
    p = s.p
    b = p.ir.body
    while r != 1
        X = owner(b, r)
        k = kind(b, X)
        a = action(p, X)
        r1 = firstregion(b, X)
        around = UnifiedIR.parent(b, r)
        more = !islastregion(b, r)
        throws = s.region[r] & REGION_THROWS !== 0x00
        if k === K_TRY && r == r1 && more && a === COPY
            if !throws && !(isunordered(b, r) && isunordered(b, around)) && !waitsforstart(p, X)
                # Nothing gets to the handler. As for inference, `nothrow` says nothing of stack overflow and the like.
                # Beside unordered rows, a `try` is what makes one step of an unordered body (`DESIGN.md` 8.5).
                drophandler!(p, X)
                a = action(p, X)
            else
                foldbinders!(s, state, params(b, r + 1), X)
            end
        elseif throws && !isactivation(k)
            throws!(s, around)
        end
        if more && k === K_ANYLOOP && r == r1 && a === COPY && s.region[r1] & OP_CONTINUED === 0x00 &&
                !waitsforstart(p, X)
            putregion!(p, X, 1) # no `continue` goes to the other regions
            a = PUT1
        end
        if more && !(a === NOHANDLER || a === PUT1 || a === PUT2)
            return terminator(b, r) + 1
        end
        # That was the last region of `X` which runs.
        k === K_TRY && (a === COPY || a === NOHANDLER) && busy!(s, r1, 0)
        isbusy(s, X) && busy!(s, around, Int(s.reach[r1]))
        i = rowafter(b, X)
        left = s.exits[r1] != 0 || isactivation(k) || isunordered(b, around)
        if k === K_ANYLOOP
            for q in r1:r
                foldbinders!(s, state, params(b, q), X)
            end
        end
        if s.exits[r1] != 0
            mayreplaceout(p) && foldbinders!(s, state, outs(b, X), X)
        elseif !left && kind(b, i) !== K_UNREACHABLE
            cutafter!(p, X)
        end
        left && return lastrow(b, X) + 1 # the `out` rows
        r = around # Control does not get past `X`.
    end
    return 0
end
isunordered(b::Body, r::Int) = b.unordered && UnifiedIR.isunordered(b, r)

########
# fold #
########

"The uses of `param` or `out` rows of operation `X` name what all feeders give them, if that is one value from outside."
function foldbinders!(s::DeadCode, state::PassState, ds::UnitRange{Int}, X::Int)
    p = s.p
    for d in ds
        x = s.same[d]
        (x === NOVALUE || x === UNDEF || isforwarded(p, d) || isdropped(p, d)) && continue
        x = resolve(p, x)
        mayorder(p, x) && continue # the parameter will stay, and `simplify` would do this again and again
        (x === rowval(d) || !isvisible(p, x, X)) && continue
        # The join may say more than the value does. That may be true only where the join is used (see `Plan`), so it is no
        # `refine`. Then the join stays, as a phi node does today.
        ⊑(state.lattice, argextype(x, p), rowtype(p, d)) || continue
        forward!(p, d, x)
    end
end

"""
May someone wait for the value `x` that a `loop` starts with, or a `try` hands to its handler? In an unordered body such
an operation waits for its operands (rule 5 of `DESIGN.md` 8.5), so `x` stays one, although nobody may read the parameter.
The arguments of the body are there from the start.
"""
function mayorder(p::Plan, x::Operand)
    mayfold(p, x) && return false
    d = rowof(resolve(p, x))
    return isadded(p, d) || kind(p, d) !== K_PARAM || regionof(p.ir.body, d) != 1
end
"Is there such a value for operation `X`, a `loop` or a `try`?"
function waitsforstart(p::Plan, X::Int)
    hasunordered(p.ir.body) || return false
    f = feed(p.ir.body, X)
    f === nothing && return false
    for q in 1:f.count
        mayorder(p, value(p.ir.body, f, q)) && return true
    end
    return false
end

"What follows from the types about row `d`, which is no binder, operation or terminator. It may be one that the plan adds."
function foldrow!(s::DeadCode, state::PassState, d::Int)
    p = s.p
    k = kind(p, d)
    if k === K_NOP
        drop!(p, d)
        return nothing
    elseif k === K_THROW_UNDEF_IF_NOT
        x = operand(p, d, 1)
        argextype(x, p) === Const(true) && mayfold(p, x) && drop!(p, d)
        return nothing
    end
    (k === K_GC_PRESERVE_BEGIN || !hasvalue(k)) && return nothing
    # Another pass has given its uses something else. What is left to do is a check that cannot fail.
    isforwarded(p, d) && !(k === K_CALL && istypeassert(p, d)) && return nothing
    if k === K_REFINE
        x = operand(p, d, 1)
        if isliteral(x) || isglobal(x) || argextype(x, p) === rowtype(p, d) ||
           ⊑(state.lattice, argextype(x, p), rowtype(p, d))
            forward!(p, d, x) && drop!(p, d)
            return nothing
        end
    elseif k === K_CALL && istypeassert(p, d)
        x, y = operand(p, d, 2), operand(p, d, 3)
        T, isexact = instanceof_tfunc(argextype(y, p), true)
        if isexact && ⊑(state.lattice, argextype(x, p), T) && mayfold(p, y) && mayfold(p, operand(p, d, 1)) &&
           (!isadded(p, d) || isforwarded(p, d) || ⊑(state.lattice, argextype(x, p), rowtype(p, d)))
            isforwarded(p, d) && return drop!(p, d)
            c = mayfold(p, x) ? constoperand!(p, rowtype(p, d)) : NOVALUE
            (c === NOVALUE ? forwardvalue!(p, d, x) : forward!(p, d, c)) && drop!(p, d)
            return nothing
        end
        isforwarded(p, d) && return nothing
    elseif k === K_GETGLOBAL && has_flag(rowflag(p, d), IR_FLAG_CONSISTENT | IR_FLAG_EFFECT_FREE | IR_FLAG_NOTHROW)
        g = auxvalue(p, d)
        if isa(g, GlobalRef) ? world1_const(g) : is_defined_const_binding(binding_kind(g::Core.BindingPartition))
            isnamed(s, d) && forward!(p, d, globalval!(p, g))
            return nothing
        end
    end
    T = rowtype(p, d)
    if isa(T, Const) && isnamed(s, d) && mayfoldrow(p, d)
        x = constoperand!(p, T)
        x === NOVALUE || forward!(p, d, x)
    end
    return nothing
end

"May the uses of row `d` name a constant? In an unordered region they may wait for it."
function mayfoldrow(p::Plan, d::Int)
    hasunordered(p.ir.body) || return true
    isremovable(p, d) && has_flag(rowflag(p, d), IR_FLAG_CONSISTENT) || return false
    for x in operands(p, d)
        mayfold(p, x) || return false
    end
    return true
end

"Nothing runs after row `i` of the body if it never returns, or throws for sure."
function foldcut!(p::Plan, i::Int)
    b = p.ir.body
    k = kind(b, i)
    if k === K_THROW_UNDEF_IF_NOT
        x = operand(p, i, 1)
        argextype(x, p) === Const(false) && mayfold(p, x) || return nothing
    elseif rowtype(p, i) !== Union{} || !hasvalue(k) || k === K_REFINE || isremovable(p, i)
        return nothing
    end
    kind(b, i + 1) === K_UNREACHABLE || action(p, i) !== COPY || cutafter!(p, i)
    return nothing
end

"Is row `d` a call of `typeassert`? Mostly the called function is a literal or a name in `Core`: then no binding is looked up."
function istypeassert(p::Plan, d::Int)
    noperands(p, d) == 3 || return false
    f = operand(p, d, 1)
    isliteral(f) && return literal(p, f) === typeassert
    if isglobal(f)
        g = literal(p, f)
        isa(g, GlobalRef) && g.mod === Core && g.name !== :typeassert && return false
    end
    return singletonof(p, f) === typeassert
end

"""
Does any operand of the body or the plan name row `d`? Also one in dead code. A row of a constant type that nobody
names needs no change of its uses, and then no rebuild. Most bodies never ask.
"""
function isnamed(s::DeadCode, d::Int)
    p = s.p
    isempty(p.ir.columns) || return true
    if isempty(s.named)
        s.named = zeros(Bool, length(s.row))
        name!(s.named, p, p.ir.body.operands)
        name!(s.named, p, p.values)
    end
    return s.named[d]
end
function name!(named::Vector{Bool}, p::Plan, xs::Vector{Operand})
    for x in xs
        for y in (x, resolve(p, x))
            isrow(y) && rowof(y) <= length(named) && (named[rowof(y)] = true)
        end
    end
end

#############
# backwards #
#############

"""
    live!(s)

Counts the uses of each row by those that stay, and marks the rows that are needed. An operation that does nothing
besides its results, none of which is needed, is skipped with all in it (`DESIGN.md` 4.6).
"""
function live!(s::DeadCode)
    b = s.p.ir.body
    livebetween!(s, 1, nrows(b))
    while !isempty(s.reopened)
        X = Int(pop!(s.reopened))
        livebetween!(s, X, lastrow(b, X))
    end
    return nothing
end
function livebetween!(s::DeadCode, lo::Int, i::Int)
    p = s.p
    b = p.ir.body
    while i >= lo
        k = kind(b, i)
        if UnifiedIR.isterminator(k)
            r = regionof(b, i)
            if r != 1 && islastregion(b, r)
                X = owner(b, r)
                if !isreached(s, X) || isdropped(p, X)
                    i = X
                    continue
                elseif !isbusy(s, X) && !anyoutused(s, X)
                    s.row[X] |= ROW_SKIPPED
                    i = X
                    continue
                end
            end
        end
        if isreached(s, i)
            if isdropped(p, i) || k === K_NOP
            elseif isbinder(k)
                # No feeder: it stays, and with it what its extra columns name. The `out` rows stay with their operation.
                k === K_PARAM && !isempty(p.ir.columns) && binderjoin(p, i)[1] == 0 && count!(s, i)
            else
                if isoperation(k) ? s.row[i] & ROW_SKIPPED === 0x00 :
                   isused(s, i) || k === K_STASH || UnifiedIR.isterminator(k) || !isremovable(p, i)
                    count!(s, i)
                else
                    s.row[i] |= ROW_PASSED
                end
            end
            isempty(s.work) || work!(s)
            if hasadded(p, i)
                liveadded!(s, i)
                isempty(s.work) || work!(s)
            end
        end
        i -= 1
    end
    return nothing
end
@noinline function liveadded!(s::DeadCode, i::Int)
    p = s.p
    eachadded(p, i) do d
        if isused(s, d) || kind(p, d) === K_STASH || !isremovable(p, d)
            count!(s, d)
        else
            # Rows at one place name earlier ones, so a use may come only now.
            s.row[d] |= ROW_PASSED
        end
        nothing
    end
end
work!(s::DeadCode) = while !isempty(s.work)
    count!(s, Int(pop!(s.work)))
end
"Does anyone need a result of operation `X`?"
function anyoutused(s::DeadCode, X::Int)
    p = s.p
    b = p.ir.body
    for d in outs(b, X)
        isused(s, d) && return true
    end
    return p.joins && anyadded(d -> isused(s, d), p, nrows(b) + outjoin(p, X))
end

"The operand `x` of a row that stays, or what stands for it."
function use!(s::DeadCode, x::Operand)
    x = resolve(s.p, x)
    isrow(x) || return nothing
    d = rowof(x)
    s.uses[d] += Int32(1)
    isused(s, d) && return nothing
    s.row[d] |= ROW_USED
    isempty(s.region) && return nothing
    # `work` and not a call, so that joins that feed each other are no recursion.
    (isbinder(kind(s.p, d)) || s.row[d] & ROW_PASSED !== 0x00) && push!(s.work, d % Int32)
    return nothing
end

"Row `d` stays: count what it uses."
function count!(s::DeadCode, d::Int)
    iscounted(s, d) && return nothing
    s.row[d] |= ROW_COUNTED
    p = s.p
    k = kind(p, d)
    if !isempty(p.ir.columns)
        columnuses(x -> use!(s, x), p, d)
        for i in (isactivation(k) ? outs(p.ir.body, d) : (1:0))
            count!(s, i) # nothing feeds these, but they stay
        end
    end
    if isbinder(k)
        countbinder!(s, d)
    elseif isadded(p, d)
        if k === K_STASH
            xs = operands(p, d)
            for q in 1:2:length(xs)
                usestashed!(s, rowof(xs[q]), xs[q+1])
            end
        else
            useall!(s, d)
        end
    elseif k === K_EXIT || k === K_CONTINUE || k === K_ANYLOOP
        k === K_ANYLOOP && usestart!(s, d)
        countfeed!(s, feed(p.ir.body, d)::Feed)
    elseif k === K_STASH
        if action(p, aux(p, d)) === COPY
            b = p.ir.body
            f = feed(b, d)::Feed
            for q in 1:f.count
                usestashed!(s, binder(b, f, q), value(b, f, q))
            end
        end
    elseif k === K_TRY
        f = feed(p.ir.body, d)
        if action(p, d) === COPY && f !== nothing
            usestart!(s, d)
            countfeed!(s, f)
        elseif action(p, d) !== PUT1
            use!(s, operands(p, d)[1]) # the scope
        end
    elseif k !== K_IF || action(p, d) === COPY
        useall!(s, d)
    end
    return nothing
end
"A `stash` gives the parameter `d` of a handler the value `x`, which counts if the parameter is needed, now or later."
function usestashed!(s::DeadCode, d::Int, x::Operand)
    iscounted(s, d) && return use!(s, x)
    isempty(s.laststashed) && (s.laststashed = zeros(Int32, length(s.row)))
    push!(s.stashed, Stashed(x, s.laststashed[d]))
    s.laststashed[d] = length(s.stashed) % Int32
    return nothing
end
function useall!(s::DeadCode, d::Int)
    for x in operands(s.p, d)
        use!(s, x)
    end
end
"Operation `X` stays, a `loop` or a `try`, and so do the parameters for whose first value it waits."
function usestart!(s::DeadCode, X::Int)
    p = s.p
    waitsforstart(p, X) || return nothing
    f = feed(p.ir.body, X)::Feed
    for q in 1:f.count
        d = binder(p.ir.body, f, q)
        (isused(s, d) || isdropped(p, d) || !mayorder(p, value(p.ir.body, f, q))) && continue
        s.row[d] |= ROW_USED
        push!(s.work, d % Int32)
    end
    return nothing
end
"A feeder, but not a `stash`: of the values it gives, only those count that are needed. What is needed later counts it itself, see `countbinder!`."
function countfeed!(s::DeadCode, f::Feed)
    p = s.p
    b = p.ir.body
    j = joinof(b, f)
    s.nextfeeder[f.row] = s.lastfeeder[j]
    s.lastfeeder[j] = f.row % Int32
    for q in 1:f.skip
        use!(s, operand(b, f.row, q))
    end
    for q in 1:f.count
        iscounted(s, binder(b, f, q)) && use!(s, value(b, f, q))
    end
    if p.joins
        eachadded(p, nrows(b) + j) do c
            iscounted(s, c) && use!(s, newfeed(p, c, f.row))
            nothing
        end
    end
    return nothing
end
"The `param` or `out` row `d` is needed, and so is what the feeders give it that were counted before."
function countbinder!(s::DeadCode, d::Int)
    p = s.p
    b = p.ir.body
    j, q = binderjoin(p, d)
    j == 0 && return nothing
    if j > nregions(b)
        X = owner(b, j - nregions(b))
        if s.row[X] & ROW_SKIPPED !== 0x00
            s.row[X] &= ~ROW_SKIPPED
            push!(s.reopened, X % Int32)
        end
    end
    e = Int(s.lastfeeder[j])
    while e != 0
        use!(s, isadded(p, d) ? newfeed(p, d, e) : value(b, feed(b, e)::Feed, q))
        e = Int(s.nextfeeder[e])
    end
    e = isempty(s.laststashed) ? 0 : Int(s.laststashed[d])
    while e != 0
        (; value, next) = s.stashed[e]
        use!(s, value)
        e = Int(next)
    end
    return nothing
end

"""
    dropunused!(s)

Drops what `live!` has not marked. Rows that stay get the flag `UNUSED` or lose it.
"""
function dropunused!(s::DeadCode)
    p = s.p
    b = p.ir.body
    i = 0
    while i < nrows(b)
        i += 1
        isreached(s, i) || continue
        hasadded(p, i) && eachadded(d -> dropifunused!(s, d), p, i)
        isdropped(p, i) && continue
        k = kind(b, i)
        if isbinder(k)
            isused(s, i) || binderjoin(p, i)[1] == 0 || drop!(p, i)
        elseif isoperation(k)
            if s.row[i] & ROW_SKIPPED !== 0x00
                drop!(p, i)
                i = rowafter(b, i) - 1
            elseif dissolves(s, i)
                putregion!(p, i, 1)
            end
        elseif !UnifiedIR.isterminator(k)
            dropifunused!(s, i)
        end
    end
    for d in nrows(b)+1:nnumbers(p) # new columns of joins: what fed one that goes has not been counted
        isbinder(kind(p, d)) && !isused(s, d) && !isdropped(p, d) && drop!(p, d)
    end
    return nothing
end
function dropifunused!(s::DeadCode, d::Int)
    p = s.p
    isdropped(p, d) && return nothing
    k = kind(p, d)
    if k === K_STASH
        isstashused(s, d) || drop!(p, d)
    elseif !iscounted(s, d)
        drop!(p, d)
    elseif hasvalue(k)
        flag = rowflag(p, d)
        new = s.uses[d] == 0 ? flag | IR_FLAG_UNUSED : flag & ~IR_FLAG_UNUSED
        new === flag || setflag!(p, d, new)
    end
    return nothing
end
"""
Is there no need for the operation in row `X`, which stays? A `block` can go, as the walk of `rebuild` will decide, if one
`exit` at most leaves it, at the end, with values. A `loop` that is never restarted is at most a `block`, unless a
parameter starts without a value. A `block` whose result has a type that says more than its value stays for this type,
which is no promise.
"""
function dissolves(s::DeadCode, X::Int)
    p = s.p
    b = p.ir.body
    k = kind(b, X)
    action(p, X) === COPY && (k === K_BLOCK || k === K_ANYLOOP) || return false
    r = firstregion(b, X)
    e = Int(s.exits[r])
    atend = e != 0 && e == terminator(b, r)
    if k === K_ANYLOOP
        i = first(params(b, r)) - 1
        return s.region[r] & OP_CONTINUED === 0x00 && !givesundef(s, X, i) && !waitsforstart(p, X)
    end
    isunordered(b, r) === isunordered(b, regionof(b, X)) || return false
    e == 0 || atend && !givesundef(s, e, lastrow(b, X)) && !givesless(s, e, lastrow(b, X)) || return false
    return isempty(p.ir.columns) || columnsflatten(p, X, r)
end
"Does row `i`, whose operands go to the rows after `base`, give no value to one that is used?"
function givesundef(s::DeadCode, i::Int, base::Int)
    xs = operands(s.p, i)
    for q in 1:length(xs)
        isused(s, base + q) && resolve(s.p, xs[q]) === UNDEF && return true
    end
    return false
end
"Is the type of one of the rows after `base` that are used news about the value that row `i` gives it?"
function givesless(s::DeadCode, i::Int, base::Int)
    xs = operands(s.p, i)
    for q in 1:length(xs)
        isused(s, base + q) || continue
        x = resolve(s.p, xs[q])
        isrow(x) && saysmore(rowtype(s.p, base + q), rowtype(s.p, rowof(x))) && return true
    end
    return false
end
"Does the `stash` in row `d` set a column that the handler needs?"
function isstashused(s::DeadCode, d::Int)
    p = s.p
    b = p.ir.body
    if isadded(p, d)
        xs = operands(p, d)
        for q in 1:2:length(xs)
            isused(s, rowof(xs[q])) && return true
        end
        return false
    end
    action(p, aux(p, d)) === COPY || return false
    f = feed(b, d)::Feed
    for q in 1:f.count
        isused(s, binder(b, f, q)) && return true
    end
    return false
end

##########
# narrow #
##########

"""
    narrow!(s, state)::Bool

A join of a `Union` type that is used only where one part of the type is needed: by `refine`s, and by joins whose type
says less. Then a source that cannot be of that part gives `UNDEF`, and the join has the type of the others. A source that
may be of that part and may be of another keeps its type in the join, so no row has a value that is not of its type.
Returns whether a source has gone. Changes rows in place.
"""
function narrow!(s::DeadCode, state::PassState)
    p = s.p
    b = p.ir.body
    𝕃 = state.lattice
    hasunordered(b) && return false # the uses may wait for the source that would go
    needed = Vector{Any}(undef, length(s.row)) # of what type the uses need the row, for joins of a `Union` type
    for d in 1:length(needed)
        needed[d] = Union{}
    end
    for d in length(needed):-1:nrows(b)+1
        iscounted(s, d) && need!(needed, s, state, d)
    end
    changed = false
    for i in nrows(b):-1:1
        iscounted(s, i) || continue
        need!(needed, s, state, i)
        isbinder(kind(b, i)) || continue
        T = rowtype(p, i)
        (isa(T, Union) && binderjoin(p, i)[1] != 0) || continue
        N = needed[i]
        (N === Any || N === Union{} || !strictpartialorder(𝕃)(N, T)) && continue
        new = Union{}
        gone = false
        W = widenconst(N)
        j, c = binderjoin(p, i)
        for q in 1:nfeeders(p, j)
            iscounted(s, feeder(p, j, q)) || continue
            t = addsource(𝕃, p, new, columnfeed(p, i, q), W)
            t === nothing ? setfeed!(p, rowval(i), q, UNDEF) : (new = t)
            gone |= t === nothing
        end
        if j <= nregions(b) && kind(b, owner(b, j)) === K_TRY
            for e_ in stashesof(p, i)
                e = Int(e_)
                iscounted(s, e) || continue
                k = stashedvalue(b, e, c)
                t = addsource(𝕃, p, new, operand(p, e, k), W)
                t === nothing ? setoperand!(p, e, k, UNDEF) : (new = t)
                gone |= t === nothing
            end
        end
        changed |= gone
        if gone && new !== Union{} && strictpartialorder(𝕃)(new, T)
            settype!(p, i, new)
            setflag!(p, i, rowflag(p, i) | IR_FLAG_REFINED)
        end
    end
    return changed
end
"The type `new` of a join, with its source `x` added; `nothing` if that cannot be of the type `W`."
function addsource(𝕃::AbstractLattice, p::Plan, @nospecialize(new), x::Operand, @nospecialize(W))
    x === UNDEF && return new
    S = argextype(x, p)
    return hasintersect(widenconst(S), W) ? tmerge(𝕃, new, S) : nothing
end
"Note of which type row `d` needs its operands."
function need!(needed::Vector{Any}, s::DeadCode, state::PassState, d::Int)
    p = s.p
    b = p.ir.body
    isempty(p.ir.columns) || columnuses(x -> needas!(needed, s, state, x, Any), p, d)
    k = kind(p, d)
    if isbinder(k) && !isadded(p, d)
    elseif k === K_REFINE
        needas!(needed, s, state, operand(p, d, 1), rowtype(p, d))
    elseif isadded(p, d) || !(k === K_EXIT || k === K_CONTINUE || k === K_ANYLOOP || k === K_TRY || k === K_STASH)
        for x in operands(p, d)
            needas!(needed, s, state, x, Any) # also what feeds an added column, and the parameters that an added `stash` names
        end
    else
        f = feed(b, d)
        skip = f === nothing ? noperands(b, d) : f.skip
        for q in 1:skip
            needas!(needed, s, state, operand(b, d, q), Any)
        end
        f === nothing && return nothing
        for q in 1:f.count
            j = binder(b, f, q)
            isused(s, j) && needas!(needed, s, state, value(b, f, q), rowtype(p, j))
        end
    end
    return nothing
end
function needas!(needed::Vector{Any}, s::DeadCode, state::PassState, x::Operand, @nospecialize(T))
    x = resolve(s.p, x)
    isrow(x) || return nothing
    d = rowof(x)
    (isbinder(kind(s.p, d)) && isa(rowtype(s.p, d), Union)) || return nothing
    N = needed[d]
    N === Any || (needed[d] = T === Any ? Any : tmerge(state.lattice, N, T))
    return nothing
end

############
# the pass #
############

"""
    dead!(p, state)

Folds what is constant, puts the only region that runs in the place of its operation, cuts where control ends, narrows
joins, and drops all that nobody needs. The last pass that uses a plan. `p` may hold anything; new columns of joins are not
folded, only dropped if nobody needs them.
"""
function dead!(p::Plan, state::PassState)
    s = DeadCode(p)
    scan!(s, state)
    for _ in length(s.row)+1:nnumbers(p) # what `scan!` has added
        push!(s.row, 0x00)
        push!(s.uses, Int32(0))
    end
    live!(s)
    if s.hasunion && narrow!(s, state)
        fill!(s.uses, Int32(0))
        for d in 1:length(s.row)
            s.row[d] &= ROW_REACHED
        end
        fill!(s.lastfeeder, Int32(0))
        empty!(s.stashed)
        s.laststashed = NOINTS
        live!(s)
    end
    dropunused!(s)
    return nothing
end
