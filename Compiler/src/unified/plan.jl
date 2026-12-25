# This file is a part of Julia. License is MIT: https://julialang.org/license

# Changes of the structure: a pass writes down what should change, a `Plan`, and `rebuild` copies
# the body once and applies it. The old body stays as it is.

########
# plan #
########

# What happens to a row. For an operation, `DROP` includes its regions and `out` rows.
const COPY = 0x00
const DROP = 0x01
const CALLBACK = 0x02
const NOHANDLER = 0x03 # a `try` without its second region
const PUT1 = 0x04      # the first region takes the place of the operation
const PUT2 = 0x05      # the second one does
const CUT = 0x06       # a copy, and control does not get past it

# A row that the plan adds. It has a number too: `nrows(old) + ` its position in `plan.added`.
struct Added
    kind::Kind     # `K_PARAM` or `K_OUT` for a column of a join
    place::Int32   # the join; of any other row, the row before which it goes
    next::Int32    # the next one at the same place; that of the last is the first
    offset::Int32  # its operands are `values[offset+1:offset+count]`, for a column one per feeder
    count::Int32
    aux::Int32
    flag::UInt32
    type::Any
    info::Any
end

"The plan makes no sense. `row` is the row of the old body, or the number of an added one, that it is about."
struct PlanError <: Exception
    message::String
    row::Int
end

const NOACTIONS = UInt8[]
const NOADDED = Added[]

"""
    Plan(ir; le=samerowtype)

What `rebuild` shall change in `ir`. Nothing at first, and then it costs next to nothing.

- rows: `drop!`, `forward!`, `insertrow!`, `insertafter!`, `insertstash!`, `callback!`, `cutafter!`
- operations: `drop!`, `putregion!`, `drophandler!`
- joins: `drop!` of a `param` or `out` row, `joincolumn!` with `setfeed!`

What the plan adds, a row or a column of a join, is named by an operand like a row of the body: its
number is larger than `nrows(ir.body)`. Such operands are only for this plan. A plan is applied once.

A pass that owns `ir` also changes rows in place: `replacerow!(p, d, ...)`, `setoperand!(p, d, k, x)`,
`settype!`, `setflag!` and `setinfo!` take the number `d` of either sort of row, and so do `kind`,
`operands`, `operand`, `noperands`, `aux`, `auxvalue`, `rowtype`, `rowflag` and `rowinfo`. So the row
is what these say, and its operands are what `resolve` makes of them. Such a change alone does not
make the plan do anything. In place, an operand may also name what the plan adds: then `ir` is no valid
body until the plan is applied.

`le(S, T)`: does the type `S` say at least as much as `T`? If the value that takes the place of another says
more, the rows that use it get the flag `FLAG_REFINED`.

A value that takes the place of a `param` or `out` row never gets a `refine` to the type of that row, even if that says more.
Such a type may hold only where the row is used: optimizers narrow it to what the uses need. A `refine` is a promise that it
holds wherever control gets, and constant evaluation takes one that cannot hold as the end of control.
"""
mutable struct Plan
    const ir::IR
    const le::Any
    # These two have an entry for each row and for each that is added, or are empty.
    action::Vector{UInt8}
    to::Vector{Operand}         # what the uses of a row name instead, `NOVALUE`: the row itself
    joins::Bool                 # does any join get or lose a column?
    # what is added
    added::Vector{Added}
    values::Vector{Operand}
    last::Vector{Int32}         # the last of `added` at a place: a row, or `nrows + ` a join
    # the feeders of join `j`: `feeders[firstfeeder[j+1]:firstfeeder[j+2]-1]`
    firstfeeder::Vector{Int32}
    feeders::Vector{Int32}
    feedpos::Vector{Int32}      # which one of them a row is
    # the rows `stash` that set the parameter `d`: `stashes[firststash[d]:firststash[d+1]-1]`
    firststash::Vector{Int32}
    stashes::Vector{Int32}
end
Plan(ir::IR; @nospecialize(le=samerowtype)) =
    Plan(ir, le, NOACTIONS, NOOPERANDS, false, NOADDED, NOOPERANDS, NOINTS, NOINTS, NOINTS, NOINTS, NOINTS, NOINTS)
samerowtype(@nospecialize(S), @nospecialize(T)) = S === T || T === Any

"Does the plan change nothing?"
isempty(p::Plan) = isempty(p.action) && isempty(p.to) && isempty(p.added)

nnumbers(p::Plan) = nrows(p.ir.body) + length(p.added)
isadded(p::Plan, d::Int) = d > nrows(p.ir.body)
addedrow(p::Plan, d::Int) = p.added[d-nrows(p.ir.body)]

action(p::Plan, i::Int) = isempty(p.action) ? COPY : p.action[i]
function setaction!(p::Plan, i::Int, a::UInt8)
    isempty(p.action) && (p.action = zeros(UInt8, nnumbers(p)))
    p.action[i] = a
    return nothing
end

"""
    drop!(p, d)

Leave row `d` out, which may be one that the plan adds. An operation goes with its regions and `out`
rows. Without a `param` or `out` row, nothing feeds it any more. The uses of a dropped row have to go
too, or be forwarded.
"""
function drop!(p::Plan, d::Int)
    if isadded(p, d)
        setaction!(p, d, DROP)
        return nothing
    end
    b = p.ir.body
    k = kind(b, d)
    @assert !isterminator(k) "the end of a region cannot be dropped"
    if isbinder(k)
        r = regionof(b, d)
        @assert(k === K_OUT ? !isactivation(kind(b, outowner(b, d))) : d - first(params(b, r)) >= nsupplied(b, r),
            "the operation itself gives this row its value")
        p.joins = true
    end
    setaction!(p, d, DROP)
    return nothing
end
"Is row `d` itself dropped? (Not whether an operation around it is.)"
isdropped(p::Plan, d::Int) = action(p, d) === DROP

"""
    forward!(p, d, x)::Bool

All uses of row `d`, which may be one that the plan adds, name `x` instead, also those in what the plan
adds. So a new row that needs the old value of `d` cannot take its place: let a callback make it. The
row itself stays, unless it is dropped. `false`, and nothing happens, if `x` already leads back to `d`, or
if an extra column does not allow it. `x` has to be visible wherever `d` is used.
"""
function forward!(p::Plan, d::Int, x::Operand)
    x = resolve(p, x)
    @assert !(x === UNDEF || x === NOVALUE) "not a value"
    isrow(x) && rowof(x) == d && return false
    isempty(p.ir.columns) || !isrow(x) || columnsallow(p, d, rowof(x)) || return false
    if isempty(p.to)
        p.to = Operand[]
        sizehint!(p.to, nnumbers(p))
        for _ in 1:nnumbers(p)
            push!(p.to, NOVALUE)
        end
    end
    p.to[d] = x
    return true
end

"What stands for `x` after all that is forwarded so far."
resolve(p::Plan, x::Operand) = isrow(x) && !isempty(p.to) ? followed(p.to, x) : x
function followed(to::Vector{Operand}, x::Operand)
    y = to[rowof(x)]
    y === NOVALUE && return x
    while isrow(y) # `y` is the end of the chain after this ...
        z = to[rowof(y)]
        z === NOVALUE && break
        y = z
    end
    while isrow(x) # ... and all of the chain names it, so that a long one is followed once
        z = to[rowof(x)]
        z === NOVALUE && break
        to[rowof(x)] = y
        x = z
    end
    return y
end

"""
    callback!(p, i)

Row `i`, which may be one that the plan adds, is not copied: the function that `rebuild` is given is
called instead. Not for terminators, `param`, `out` and `stash`.
"""
function callback!(p::Plan, i::Int)
    k = kind(p, i)
    @assert isreplaceable(k) || isoperation(k) "no callback for this kind of row"
    setaction!(p, i, CALLBACK)
end

"""
    cutafter!(p, i)

Control does not get past row `i`, which itself stays: the rest of its region goes. If `i` is an operation, that is
because no `exit` leaves it any more. Then the walk would find that out by itself, but from now on the rows after it
count as dropped, the terminator too. In an unordered region this does nothing.
"""
function cutafter!(p::Plan, i::Int)
    b = p.ir.body
    r = regionof(b, i)
    k = kind(b, i)
    @assert !isbinder(k) && !isterminator(k) "nothing ends here"
    isunordered(b, r) && return nothing
    isoperation(k) || setaction!(p, i, CUT)
    j = last(outs(b, i)) + 1
    while j <= terminator(b, r)
        setaction!(p, j, DROP)
        j = lastrow(b, j) + 1
    end
    return nothing
end

"""
    putregion!(p, X, k)

Region `k` takes the place of operation `X`, and its other regions go. For a `block`, an arm of an
`if`, the body of a `try` whose handler is not needed, and the first region of a `loop` in which no
`continue` is left. What `X` does itself is lost: an `if` no longer throws, a `try` sets no scope.

Where the rows cannot simply stand in the region around `X`, there is a `block` around them, or a
`loop` if a parameter starts as `undef`.
"""
putregion!(p::Plan, X::Int, k::Int) = setaction!(p, X, checkedput(p.ir.body, X, k))
function checkedput(b::Body, X::Int, k::Int)
    o = kind(b, X)
    @assert(o === K_IF ? 1 <= k <= 2 : k == 1 && (o === K_BLOCK || o === K_TRY || o === K_ANYLOOP),
        "this region cannot stand alone")
    return k == 1 ? PUT1 : PUT2
end

"""
    drophandler!(p, X)

The handler of the `try` in row `X` goes, with its state and every `stash`. The `try` stays if it sets a scope.
"""
function drophandler!(p::Plan, X::Int)
    b = p.ir.body
    @assert kind(b, X) === K_TRY
    if operand(b, X, 1) === UNDEF
        putregion!(p, X, 1)
    elseif length(regions(b, X)) == 2
        setaction!(p, X, NOHANDLER)
    end
    return nothing
end

"Add `x` to the literals of the body. That changes nothing in it, so a pass that must not change its body may do it too."
literal!(p::Plan, @nospecialize(x)) = literal!(p.ir, x)
literalval!(p::Plan, @nospecialize(x)) = literalval!(p.ir, x)
globalval!(p::Plan, x::AnyBinding) = globalval!(p.ir, x)
literal(p::Plan, x::Operand) = literal(p.ir.body, x)

# To read and to change a row in place, be it one of the body or one that the plan adds.

"The kind of row `d`, which may be one that the plan adds: `K_PARAM` or `K_OUT` for a column of a join."
kind(p::Plan, d::Int) = isadded(p, d) ? addedrow(p, d).kind : kind(p.ir.body, d)
rowtype(p::Plan, d::Int) = isadded(p, d) ? addedrow(p, d).type : rowtype(p.ir, d)
rowflag(p::Plan, d::Int) = isadded(p, d) ? addedrow(p, d).flag : rowflag(p.ir, d)
rowinfo(p::Plan, d::Int) = isadded(p, d) ? addedrow(p, d).info : rowinfo(p.ir, d)
aux(p::Plan, d::Int) = isadded(p, d) ? Int(addedrow(p, d).aux) : aux(p.ir.body, d)
auxvalue(p::Plan, d::Int) = p.ir.body.literals[aux(p, d)]
"The operands of row `d`: for a column of a join that the plan adds, one per feeder. Not resolved."
function operands(p::Plan, d::Int)
    isadded(p, d) || return operands(p.ir.body, d)
    x = addedrow(p, d)
    return Operands(p.values, Int(x.offset), Int(x.count))
end
noperands(p::Plan, d::Int) = length(operands(p, d))
"Operand `k` of row `d`, resolved."
operand(p::Plan, d::Int, k::Int) = resolve(p, operands(p, d)[k])

function changeadded!(p::Plan, d::Int, k::Kind, offset::Int32, count::Int32, aux::Int32, flag::UInt32,
                      @nospecialize(type), @nospecialize(info))
    x = addedrow(p, d)
    p.added[d-nrows(p.ir.body)] = Added(k, x.place, x.next, offset, count, aux, flag, type, info)
    return nothing
end
function settype!(p::Plan, d::Int, @nospecialize(type))
    isadded(p, d) || return settype!(p.ir, d, type)
    x = addedrow(p, d)
    return changeadded!(p, d, x.kind, x.offset, x.count, x.aux, x.flag, type, x.info)
end
function setflag!(p::Plan, d::Int, flag::UInt32)
    isadded(p, d) || return setflag!(p.ir, d, flag)
    x = addedrow(p, d)
    return changeadded!(p, d, x.kind, x.offset, x.count, x.aux, flag, x.type, x.info)
end
function setinfo!(p::Plan, d::Int, @nospecialize(info))
    isadded(p, d) || return setinfo!(p.ir, d, info)
    x = addedrow(p, d)
    return changeadded!(p, d, x.kind, x.offset, x.count, x.aux, x.flag, x.type, info)
end
function setoperand!(p::Plan, d::Int, k::Int, x::Operand)
    xs = operands(p, d)
    1 <= k <= length(xs) || throw(BoundsError(xs, k))
    xs.pool[xs.offset+k] = x
    return nothing
end
function replacerow!(p::Plan, d::Int, k::Kind, xs, aux::Int=0)
    isadded(p, d) || return replacerow!(p.ir, d, k, xs, aux)
    x = addedrow(p, d)
    @assert isreplaceable(x.kind) && isreplaceable(k) "row cannot be replaced in place"
    offset = addvalues!(p, xs)
    return changeadded!(p, d, k, offset % Int32, (length(p.values) - offset) % Int32, aux % Int32, x.flag, x.type, x.info)
end

# Append to `added`, as the last one at `place`. Returns its number.
function add!(p::Plan, k::Kind, place::Int, key::Int, offset::Int, aux::Int, @nospecialize(type), flag::UInt32,
              @nospecialize(info))
    b = p.ir.body
    if isempty(p.added)
        p.added = Added[]
        p.last = zeros(Int32, nrows(b) + 2nregions(b))
    end
    c = length(p.added) + 1
    t = Int(p.last[key])
    next = c
    if t != 0
        x = p.added[t]
        next = Int(x.next)
        p.added[t] = Added(x.kind, x.place, c % Int32, x.offset, x.count, x.aux, x.flag, x.type, x.info)
    end
    p.last[key] = c % Int32
    push!(p.added, Added(k, place % Int32, next % Int32, offset % Int32, (length(p.values) - offset) % Int32,
        aux % Int32, flag, type, info))
    isempty(p.action) || push!(p.action, COPY)
    isempty(p.to) || push!(p.to, NOVALUE)
    return nrows(b) + c
end
function addvalues!(p::Plan, xs)
    p.values === NOOPERANDS && (p.values = Operand[])
    offset = length(p.values)
    for x in xs
        push!(p.values, x)
    end
    return offset
end

"""
    insertrow!(p, i, kind, operands, type=Any, flag=0x00000000, aux=0, info=nothing)::Operand

A new row before row `i`, after those that were inserted there earlier. If `i` is never reached, or is
inside of something that goes, it is not made. For kinds that own no regions and are neither a
terminator nor a binder. For a `stash` see `insertstash!`.
"""
function insertrow!(p::Plan, i::Int, k::Kind, xs, @nospecialize(type=Any), flag::UInt32=UInt32(0), aux::Int=0,
                    @nospecialize(info=nothing))
    @assert isreplaceable(k) && !isbinder(kind(p.ir.body, i)) "no such row can be inserted here"
    return rowval(add!(p, k, i, i, addvalues!(p, xs), aux, type, flag, info))
end

"""
    insertafter!(p, i, kind, operands, type=Any, flag=0x00000000, aux=0, info=nothing)::Operand

A new row directly behind row `i`, where its value can be used: behind the `out` rows if `i` is an operation
or one of them, and behind the parameters if it is one. In an unordered region, where that means nothing, `i` is the
row from which the extra columns get their values.
"""
function insertafter!(p::Plan, i::Int, k::Kind, xs, @nospecialize(type=Any), flag::UInt32=UInt32(0), aux::Int=0,
                      @nospecialize(info=nothing))
    b = p.ir.body
    r = regionof(b, i)
    o = kind(b, i)
    @assert !isterminator(o) "nothing comes after the end of a region"
    if o === K_PARAM
        i = last(params(b, r)) + 1
    elseif isunordered(b, r)
        o === K_OUT && (i = outowner(b, i))
    elseif o === K_OUT
        while kind(b, i) === K_OUT
            i += 1
        end
    else
        i = last(outs(b, i)) + 1
    end
    return insertrow!(p, i, k, xs, type, flag, aux, info)
end

"""
    insertstash!(p, i, T, param1, x1, param2, x2, ...)

A new `stash` before row `i`, in the body of the `try` in row `T`: the parameter `param1` of its
handler, an old one or a new column, becomes `x1`, and so on, in any order, but each parameter once. The
others keep what they have. This is the only way to set a new column in the body: no old `stash` gets it.
"""
function insertstash!(p::Plan, i::Int, T::Int, xs::Operand...)
    @assert kind(p.ir.body, T) === K_TRY && iseven(length(xs)) && !isbinder(kind(p.ir.body, i))
    for q in 3:2:length(xs), r in 1:2:q-2
        @assert xs[q] !== xs[r] "a parameter is named twice"
    end
    add!(p, K_STASH, i, i, addvalues!(p, xs), T, Any, FLAGS_VALUE, nothing)
    return nothing
end

"The number of the join that sets the parameters of region `r`: of a `loop`, or the handler of a `try`."
paramjoin(p::Plan, r::Int) = r
"The number of the join that sets the `out` rows of operation `X`."
outjoin(p::Plan, X::Int) = outjoin(p.ir.body, X)
outjoin(b::Body, X::Int) = nregions(b) + regionof(b, X + 1)
joinof(b::Body, f::Feed) = f.region != 0 ? f.region : outjoin(b, f.target)

# Find the feeders of all joins. A `stash` is none: it is one for the columns that it sets, see `stashesof`.
function index!(p::Plan)
    isempty(p.firstfeeder) || return nothing
    b = p.ir.body
    start = zeros(Int32, 2nregions(b) + 2)
    pos = zeros(Int32, nrows(b))
    for f in feeds(b)
        f.pairs && continue
        j = joinof(b, f)
        pos[f.row] = start[j+2] += Int32(1)
    end
    start[1] = start[2] = Int32(1)
    for j in 3:length(start)
        start[j] += start[j-1]
    end
    rows = zeros(Int32, Int(start[end]) - 1)
    for i in 1:nrows(b)
        pos[i] == 0 && continue
        j = joinof(b, feed(b, i)::Feed)
        rows[start[j+1]+pos[i]-1] = i % Int32
    end
    p.firstfeeder = start
    p.feeders = rows
    p.feedpos = pos
    return nothing
end
"""
The number of rows that feed join `j`: the `Feed`s of the body, also those that are dropped or cannot be reached. For the
parameters of a handler this is the `try` alone, and what it gives them is only the start: for the rest see `stashesof`.
"""
nfeeders(p::Plan, j::Int) = (index!(p); Int(p.firstfeeder[j+2] - p.firstfeeder[j+1]))
"The `k`-th row that feeds join `j`, in the order of the rows."
feeder(p::Plan, j::Int, k::Int) = (index!(p); Int(p.feeders[p.firstfeeder[j+1]+k-1]))
"The rows of the body that set the parameter `d` of a handler, each a `stash`: `stashedvalue` finds the operand."
function stashesof(p::Plan, d::Int)
    isempty(p.firststash) && indexstashes!(p)
    return view(p.stashes, Int(p.firststash[d]):Int(p.firststash[d+1])-1)
end
function indexstashes!(p::Plan)
    b = p.ir.body
    start = zeros(Int32, nrows(b) + 1)
    for i in 1:nrows(b)
        kind(b, i) === K_STASH || continue
        f = feed(b, i)::Feed
        for k in 1:f.count
            start[binder(b, f, k)] += Int32(1)
        end
    end
    n = Int32(1)
    for d in 1:length(start)
        n += start[d]
        start[d] = n
    end
    rows = Vector{Int32}(undef, n - 1)
    for i in nrows(b):-1:1 # from the end, so that `start` is where they start in the end
        kind(b, i) === K_STASH || continue
        f = feed(b, i)::Feed
        for k in 1:f.count
            rows[start[binder(b, f, k)] -= Int32(1)] = i % Int32
        end
    end
    p.firststash = start
    p.stashes = rows
    return nothing
end

"""
    joincolumn!(p, j, type)::Operand

A new `param` or `out` row for join `j`, after those that are there. What each feeder gives it is set with
`setfeed!`, and is `UNDEF` until then. To a column of a handler the `try` gives the value at the start. What the
body changes is said with `insertstash!`.
"""
function joincolumn!(p::Plan, j::Int, @nospecialize(type))
    b = p.ir.body
    out = j > nregions(b)
    X = owner(b, out ? j - nregions(b) : j)
    @assert X != 0 && !isactivation(kind(b, X)) && (out || nregions(b) >= j && (kind(b, X) === K_ANYLOOP ||
        kind(b, X) === K_TRY && regionof(b, X + 1) < j)) "nothing feeds this"
    offset = addvalues!(p, ())
    for _ in 1:nfeeders(p, j)
        push!(p.values, UNDEF)
    end
    p.joins = true
    return rowval(add!(p, out ? K_OUT : K_PARAM, j, nrows(b) + j, offset, 0, type, FLAGS_VALUE, nothing))
end
"The join of a column that was made with `joincolumn!`."
joinof(p::Plan, c::Operand) = Int(addedrow(p, rowof(c)).place)
"The `q`-th feeder of its join gives the value `x` to column `c`, which may be an old one: then this is a change in place."
function setfeed!(p::Plan, c::Operand, q::Int, x::Operand)
    d = rowof(c)
    isadded(p, d) && return setoperand!(p, d, q, x)
    j, k = binderjoin(p, d)
    f = feed(p.ir.body, feeder(p, j, q))::Feed
    return setoperand!(p.ir, f.row, f.skip + k, x)
end
"""
    binderjoin(p, d) -> j, k

Row `d`, a `param` or `out`, is the `k`-th column of join `j`; for a new column `k` is 0. `(0, 0)` if nothing feeds
it: what an operation supplies itself, the arguments, and all rows of an operation whose regions are activations.
"""
function binderjoin(p::Plan, d::Int)
    isadded(p, d) && return (Int(addedrow(p, d).place), 0)
    b = p.ir.body
    r = regionof(b, d)
    if kind(b, d) === K_OUT
        X = outowner(b, d)
        return isactivation(kind(b, X)) ? (0, 0) : (outjoin(b, X), d - lastrow(b, X))
    end
    k = d - first(params(b, r)) + 1 - nsupplied(b, r)
    return k > 0 ? (r, k) : (0, 0)
end
"What the `q`-th feeder of its join gives to row `d`, a `param` or `out`: resolved, may be `UNDEF`."
function columnfeed(p::Plan, d::Int, q::Int)
    isadded(p, d) && return operand(p, d, q)
    j, k = binderjoin(p, d)
    b = p.ir.body
    return resolve(p, value(b, feed(b, feeder(p, j, q))::Feed, k))
end

"""
    isvisible(p, x, i)::Bool

Is there a value `x`, which may be what the plan adds, at row `i` of the body? That is, may row `i`, or one that is
inserted now before it, name `x`? And if `i` is an operation, may what takes the place of its `out` rows, or of the
parameters of a `loop`? For values that go, ask before they are dropped.
"""
function isvisible(p::Plan, x::Operand, i::Int)
    x = resolve(p, x)
    isrow(x) || return isliteral(x) || isglobal(x) || issparam(x)
    d = rowof(x)
    b = p.ir.body
    isadded(p, d) || return isvisible(b, d, i)
    y = addedrow(p, d)
    q = Int(y.place)
    y.kind === K_PARAM && return i in regionrows(b, q)
    if y.kind === K_OUT
        q = owner(b, q - nregions(b))
        r = regionof(b, q)
        return i in regionrows(b, r) && (i > lastrow(b, q) || isunordered(b, r))
    end
    r = regionof(b, q)
    return i in regionrows(b, r) && (i >= q || isunordered(b, r))
end

# The old row in whose place an added one stands, for the extra columns.
function anchor(p::Plan, d::Int)
    isadded(p, d) || return d
    b = p.ir.body
    x = addedrow(p, d)
    isbinder(x.kind) && return joinanchor(p, Int(x.place))
    return Int(x.place)
end
"The same for a new column of join `j`."
joinanchor(p::Plan, j::Int) = (b = p.ir.body; j > nregions(b) ? owner(b, j - nregions(b)) : terminator(b, j))
@noinline function columnsallow(p::Plan, d::Int, i::Int)
    for c in p.ir.columns
        c.canreplace === nothing || c.canreplace(valuenow(p, c, d), valuenow(p, c, i))::Bool || return false
    end
    return true
end
"""
May the uses of row `d` name what is going to be made beside row `r`: a new column if that is a `param` or `out`, or a
row behind it?
"""
@noinline function columnsallownew(p::Plan, d::Int, r::Int)
    j, _ = isbinder(kind(p, r)) ? binderjoin(p, r) : (0, 0)
    return columnsallow(p, anchor(p, d), isadded(p, d), j == 0 ? anchor(p, r) : joinanchor(p, j), true)
end
"May the uses of a row at `d` name one at `i`? Each is a row of the body, or a new one in its place if `isnew` or `isnew2`."
@noinline function columnsallow(p::Plan, d::Int, isnew::Bool, i::Int, isnew2::Bool)
    for c in p.ir.columns
        c.canreplace === nothing || c.canreplace(valuenow(p, c, d, isnew), valuenow(p, c, i, isnew2))::Bool || return false
    end
    return true
end
valuenow(p::Plan, c::Column, d::Int) = valuenow(p, c, anchor(p, d), isadded(p, d))
function valuenow(p::Plan, c::Column, i::Int, isnew::Bool)
    v = columnvalue(c, i, isnew)
    return c.remap === nothing ? v : c.remap(v, x -> resolve(p, x))
end
"Calls `f(x)` for each row `x`, an operand, that an extra column with the bit `uses` names for row `d`, be it added or not."
@noinline function columnuses(@nospecialize(f), p::Plan, d::Int)
    for c in p.ir.columns
        c.uses && c.remap !== nothing && c.remap(columnvalue(c, anchor(p, d), isadded(p, d)), x -> (f(x); x))
    end
end
"The value for a row that is a copy of row `i`, or that is new and stands in its place."
columnvalue(c::Column, i::Int, isnew::Bool) =
    !isnew ? c.values[i] : c.derive === nothing ? c.default : c.derive(c.values[i])

########
# walk #
########

const LEFT = 0x01 # an `exit` to the operation was copied
const FLAT = 0x02 # its rows stand in the region around it
const LAST = 0x04 # no other region of the operation follows this one

"""
    Rewrite

The state of `rebuild`, which a callback gets. `w.b` is the `Builder` to which it can append rows, in final
order. It has the location of `w.row`, the row for which the callback is called, so new rows get that too.

- `w[x]`: the value in the new body of the operand `x` of the old one, or of the plan
- `replacewith!(w, x)`: the uses of the row name `x`, a value of the new body. If a row that has a value
  is not given one, nothing may use it.
- `copyrow!(w)`: the row as it is, with its value. Not together with `replacewith!`.
- `putregion!(w, k)`: as with a `Plan`. An operation of which the callback says nothing is copied.
- `cut!(w)`: control does not get past here; the rest of the region goes, unless it is unordered
- `splicebody!(w, callee, args)`: the body of a callee
"""
mutable struct Rewrite
    old::IR
    const b::Builder
    plan::Plan
    row::Int
    map::Vector{Operand}      # old row, or number of the plan -> value in the new body
    region::Vector{Int32}     # old region -> the new one, 0 if there is none
    state::Vector{UInt8}      # by region; `LEFT` and `FLAT` at the first of the operation
    exits::Vector{Int32}      # for each region, how many `exit`s in it leave its operation; empty: not counted
    choice::UInt8             # what a callback wants for its operation
    column::Vector{Int32}     # only if joins change: of each parameter of a handler, old or of the plan, the column it is now, 0: none
    # Only with extra columns, for each new row: the one it copies, or - the one in whose place it stands.
    origin::Vector{Int32}
    # a callee in the place of a row
    spliced::Bool
    target::Int               # the operation to which `return`s exit; 0: they become no row
    returned::Operand         # the value of the last `return`
    offset::Int               # of the literals
    sparams::Vector{Operand}
    context::Any
    loc::NTuple{3,Int32}
    sub::Union{Nothing,Rewrite}  # for the callees, used again
end
Rewrite(old::IR, b::Builder, p::Plan) =
    Rewrite(old, b, p, 0, novalues(nnumbers(p)), regionints(old.body), regionstates(old.body), NOINTS, COPY, NOINTS,
        NOINTS, false, 0, NOVALUE, 0, NOOPERANDS, nothing, NOLOC, nothing)
function novalues(n::Int)
    map = Vector{Operand}(undef, n)
    for i in 1:n
        map[i] = NOVALUE
    end
    return map
end
regionints(b::Body) = nregions(b) == 1 ? NOINTS : zeros(Int32, nregions(b))
regionstates(b::Body) = nregions(b) == 1 ? NOACTIONS : zeros(UInt8, nregions(b))

"""
    rebuild(f, p::Plan; extra=0) -> new, map
    rebuild(p)

A copy of `p.ir` with the changes of the plan. For each row marked with `callback!`, `f(w, i)` is called
with the `Rewrite`. `extra` is a guess of how many rows it adds.

`map[i]` is what stands for the old row `i` in the new body: its copy, else the value that took its place, and
`NOVALUE` if it is gone. The same for what the plan added, behind the old rows. If the plan is
empty, `new` is the old `IR` itself, and `map` is empty: use `newvalue(map, x)`.

After an operation that no `exit` leaves any more, the rest of the region goes, and so on outwards, but
not in an unordered region. `nop` rows go too.
"""
function rebuild(@nospecialize(f), p::Plan; extra::Int=0)
    isempty(p) && return p.ir, NOOPERANDS
    old = p.ir
    b = Builder(newbody(p, extra); unordered=isunordered(old.body, 1))
    w = Rewrite(old, b, p)
    isempty(old.columns) || (w.origin = Int32[])
    walk!(w, f, params!(w, 1))
    new = finish!(b)
    isempty(b.standins) || settlemap!(w)
    isempty(old.columns) || fillcolumns!(w)
    isempty(p.to) || forwardmap!(w)
    return new, w.map
end
rebuild(p::Plan) = rebuild(nothing, p)

"What the operand `x` of the old body is in the new one, by the map that `rebuild` returned. Only for rows: literals keep their number."
newvalue(map::Vector{Operand}, x::Operand) = isrow(x) && !isempty(map) ? map[rowof(x)] : x

# Like `emptycopy`, but with the literals, whose numbers stay valid.
function newbody(p::Plan, extra::Int)
    old = p.ir
    columns = isempty(old.columns) ? NOCOLUMNS : Column[emptycolumn(c) for c in old.columns]
    new = IR(Body(Stmt[], Operand[], copy(old.body.literals), Region[], false), Any[], UInt32[], Any[], columns,
        old.sptypes, old.valid_worlds, old.edges, old.debuginfo, old.meta)
    n = nnumbers(p) + extra
    sizehint!(new.body.stmts, n)
    sizehint!(new.body.operands, length(old.body.operands) + length(p.values) + 2extra)
    sizehint!(new.body.regions, nregions(old.body))
    sizehint!(new.type, n)
    sizehint!(new.flag, n)
    isempty(old.info) || sizehint!(new.info, n)
    return new
end

function settlemap!(w::Rewrite)
    for i in 1:length(w.map)
        w.map[i] = resolve(w.b, w.map[i])
    end
end
function forwardmap!(w::Rewrite)
    for i in 1:length(w.plan.to)
        w.map[i] === NOVALUE && (w.map[i] = placeholder(w, rowval(i)))
    end
end
# The value for `x`, or `NOVALUE`. When the walk is over.
function placeholder(w::Rewrite, x::Operand)
    x = resolve(w.plan, x)
    return isrow(x) ? w.map[rowof(x)] : x
end
function fillcolumns!(w::Rewrite)
    f = x -> placeholder(w, x)
    for (c, d) in zip(w.old.columns, w.b.ir.columns)
        for j in 1:length(w.origin)
            i = Int(w.origin[j])
            v = columnvalue(c, abs(i), i < 0)
            d.values[j] = c.remap === nothing ? v : c.remap(v, f)
        end
    end
end
# The rows without an entry in `origin` were made in the place of old row `i`; row `j`, if it is one of them, is its copy.
@noinline function origin!(w::Rewrite, i::Int, j::Int)
    while length(w.origin) < nrows(w.b.ir.body)
        push!(w.origin, (length(w.origin) + 1 == j ? i : -i) % Int32)
    end
end
note!(w::Rewrite, i::Int, j::Int=0) = isempty(w.old.columns) || w.spliced || origin!(w, i, j)

# values

function getindex(w::Rewrite, x::Operand)
    x = resolve(w.plan, x)
    if isrow(x)
        v = w.map[rowof(x)]
        return v === NOVALUE ? later!(w, rowof(x)) : v
    elseif w.spliced
        return issparam(x) ? w.sparams[sparamof(x)] : moved(x, w.offset)
    end
    return x
end
# Row `d` has no value. In an unordered region it may still get one.
@noinline function later!(w::Rewrite, d::Int)
    b = w.old.body
    r = isadded(w.plan, d) ? addedregion(w.plan, d) : regionof(b, d)
    if !isunordered(b, r)
        throw(PlanError("the value of this row is used where there is none: it is gone, or comes later", d))
    end
    return w.map[d] = standin!(w.b)
end
function addedregion(p::Plan, d::Int)
    x = addedrow(p, d)
    x.kind === K_PARAM && return Int(x.place)
    return regionof(p.ir.body, anchor(p, d))
end

# The uses of old row or number `d` name `v`.
function setvalue!(w::Rewrite, d::Int, v::Operand)
    s = w.map[d]
    if s !== NOVALUE && isstandin(s) # it was used before
        if resolve(w.b, v) === s
            # Nothing but itself would be left of it. A row that names itself keeps the circle. There is never a value,
            # so the type is no promise.
            v = refinerow!(w, d, s)
        end
        fulfill!(w.b, s, v)
    end
    w.map[d] = v
    return nothing
end
replacewith!(w::Rewrite, v::Operand) = setvalue!(w, w.row, v)

oldtype(w::Rewrite, d::Int) = rowtype(w.plan, d)
function refinerow!(w::Rewrite, d::Int, v::Operand)
    b = w.b
    push!(b.ir.body.operands, v)
    return rowval(row!(b, K_REFINE, lastoperands(b, 1), 0, oldtype(w, d), FLAGS_VALUE, nothing,
        rowloc(w, w.old.body.stmts[anchor(w.plan, d)])))
end
lastoperands(b::Builder, n::Int) = (pool = b.ir.body.operands; Operands(pool, length(pool) - n, n))

rowloc(w::Rewrite, s::Stmt) = w.spliced ? (w.loc[1], w.loc[2], s.loc[1]) : s.loc

# rows

"""
What a row of a callee that is spliced means depends on the call for these kinds: on the static parameters, or
on whether bounds are checked there.
"""
iscontextual(k::Kind) = k === K_SPARAM || k === K_SPARAM_ISDEFINED || k === K_BOUNDSCHECK || k === K_FOREIGNCALL ||
    k === K_CFUNCTION || k === K_FOREIGNGLOBAL

copyrow!(w::Rewrite) = isadded(w.plan, w.row) ? insertedrow!(w, anchor(w.plan, w.row), w.row) : copyrow!(w, w.row)
function copyrow!(w::Rewrite, i::Int)
    old = w.old
    b = old.body
    s = b.stmts[i]
    k = s.kind
    aux = Int(s.aux)
    if k === K_EXIT
        r = regionof(b, aux + 1)
        w.state[r] |= LEFT
        w.state[r] & FLAT === 0x00 || return flatexit!(w, i, aux)
    elseif k === K_RETURN && w.spliced
        if activation(b, i) == 1
            v = w[operand(b, i, 1)]
            w.returned = v
            if w.target != 0
                push!(w.b.ir.body.operands, v)
                row!(w.b, K_EXIT, lastoperands(w.b, 1), w.target, Any, rowflag(old, i), nothing, rowloc(w, s))
            end
            return nothing
        end
    elseif k === K_STASH
        hashandler(w, aux) || return nothing
    elseif k === K_LOOPINFO
        # It belongs to the innermost loop around it. If that goes, it must not become a part of the next one.
        L = innermostloop(b, regionof(b, i))
        L == 0 || isloopstill(w, L) || return nothing
    end
    pool = w.b.ir.body.operands
    n = length(pool)
    if w.plan.joins && k === K_STASH
        f = feed(b, i)::Feed
        for q in 1:f.count
            pair!(w, binder(b, f, q), value(b, f, q))
        end
        length(pool) == n && return nothing # nothing is left that it sets
    elseif w.plan.joins && (k === K_EXIT || k === K_CONTINUE)
        feedoperands!(w, feed(b, i)::Feed)
    else
        for q in Int(s.offset)+1:Int(s.offset)+Int(s.noperands)
            push!(pool, w[b.operands[q]])
        end
    end
    flag = old.flag[i]
    isempty(w.plan.to) || !hasrefined(w.plan, i) || (flag |= FLAG_REFINED)
    j = row!(w.b, k, lastoperands(w.b, length(pool) - n), newaux(w, i, k, aux), old.type[i], flag, rowinfo(old, i),
        rowloc(w, s))
    setvalue!(w, i, rowval(j))
    note!(w, i, j)
    return nothing
end
# `IR_FLAG_REFINED`: inference may find out more about this row now. `Compiler` looks for it when it infers a stored body again.
const FLAG_REFINED = UInt32(1) << 16
"Does row `i` of the body get a value in the place of another whose type says less?"
function hasrefined(p::Plan, i::Int)
    for x in operands(p.ir.body, i)
        (isrow(x) && p.to[rowof(x)] !== NOVALUE) || continue
        T = rowtype(p, rowof(x))
        y = resolve(p, x)
        if isrow(y) ? !(p.le(T, rowtype(p, rowof(y)))::Bool) : isliteral(y) && !isa(T, Core.Const)
            return true
        end
    end
    return false
end
function newaux(w::Rewrite, i::Int, k::Kind, aux::Int)
    what = auxkind(k)
    if what === AUX_NONE || what === AUX_NUMBER
        return aux
    elseif what === AUX_LITERAL
        return aux + w.offset
    elseif what === AUX_ROW
        return rowof(w.map[aux])
    end
    isloopstill(w, owner(w.old.body, aux)) || throw(PlanError("a `continue` is left in a `loop` that goes", i))
    return Int(w.region[aux])
end
"Does the operation in row `T`, a `try` with a handler, still have it?"
hashandler(w::Rewrite, T::Int) = w.region[regionof(w.old.body, T + 1)+1] != 0
"Is the operation in row `L`, a `loop`, one in the new body too?"
isloopstill(w::Rewrite, L::Int) = w.map[L] !== NOVALUE && kind(w.b.ir.body, rowof(w.map[L])) === K_ANYLOOP

# The operands of a row that feeds a join, some of whose columns may be new or gone. Not for a `stash`.
function feedoperands!(w::Rewrite, f::Feed)
    p = w.plan
    b = w.old.body
    pool = w.b.ir.body.operands
    for k in 1:f.skip
        push!(pool, w[operand(b, f.row, k)])
    end
    start = length(pool)
    istry = kind(b, f.row) === K_TRY # then each `stash` in it asks for the numbers of the columns
    istry && isempty(w.column) && (w.column = zeros(Int32, nnumbers(p)))
    for k in 1:f.count
        isdropped(p, f.base + k) && continue
        push!(pool, w[value(b, f, k)])
        istry && (w.column[f.base+k] = (length(pool) - start) % Int32)
    end
    eachadded(p, nrows(b) + joinof(b, f)) do c
        push!(pool, w[newfeed(p, c, f.row)])
        istry && (w.column[c] = (length(pool) - start) % Int32)
    end
    return nothing
end
"Two operands of a `stash`: the parameter `d` of the handler, an old one or a new one, becomes `x`. None if it goes."
function pair!(w::Rewrite, d::Int, x::Operand)
    isdropped(w.plan, d) && return nothing
    c = w.plan.joins ? Int(w.column[d]) : binderjoin(w.plan, d)[2]
    push!(w.b.ir.body.operands, columnval(c), w[x])
    return nothing
end
# Sort the pairs behind the first `n` operands by their columns. There are only a few.
function sortpairs!(pool::Vector{Operand}, n::Int)
    for q in n+3:2:length(pool)
        c, x = pool[q], pool[q+1]
        while q > n + 1 && columnof(pool[q-2]) > columnof(c)
            pool[q], pool[q+1] = pool[q-2], pool[q-1]
            q -= 2
        end
        pool[q], pool[q+1] = c, x
    end
    return nothing
end
"What row `i`, one of the feeders of its join, gives the new column with the number `c`."
newfeed(p::Plan, c::Int, i::Int) = p.values[Int(addedrow(p, c).offset)+Int(p.feedpos[i])]

# Call `g` with the number of each row that is added at a place, unless it is dropped.
function eachadded(g, p::Plan, key::Int)
    isempty(p.last) && return nothing
    t = c = Int(p.last[key])
    t == 0 && return nothing
    while true
        c = Int(p.added[c].next)
        isdropped(p, nrows(p.ir.body) + c) || g(nrows(p.ir.body) + c)
        c == t && return nothing
    end
end
# Is `g` true for one of them?
function anyadded(g, p::Plan, key::Int)
    isempty(p.last) && return false
    t = c = Int(p.last[key])
    t == 0 && return false
    while true
        c = Int(p.added[c].next)
        !isdropped(p, nrows(p.ir.body) + c) && g(nrows(p.ir.body) + c) && return true
        c == t && return false
    end
end

# The `exit` in row `i` is the last row of a region that takes the place of operation `X`: its values take that of the `out` rows.
function flatexit!(w::Rewrite, i::Int, X::Int)
    b = w.old.body
    base = lastrow(b, X)
    for k in 1:noperands(b, i)
        isdropped(w.plan, base + k) || setvalue!(w, base + k, w[operand(b, i, k)])
    end
    eachadded(w.plan, nrows(b) + outjoin(b, X)) do c
        setvalue!(w, c, w[newfeed(w.plan, c, i)])
    end
    note!(w, X)
    return nothing
end

# The rows that are inserted before row `i`. Returns whether one of them has ended the region.
@noinline function inserted!(w::Rewrite, @nospecialize(f), i::Int)
    p = w.plan
    t = c = Int(p.last[i])
    while true
        c = Int(p.added[c].next)
        d = nrows(p.ir.body) + c
        a = action(p, d)
        if a === CALLBACK
            called!(w, f, d) && return true
        elseif a !== DROP
            insertedrow!(w, i, d)
        end
        c == t && return false
    end
end
function insertedrow!(w::Rewrite, i::Int, d::Int)
    p = w.plan
    b = w.old.body
    x = addedrow(p, d)
    xs = operands(p, d)
    pool = w.b.ir.body.operands
    n = length(pool)
    aux = Int(x.aux)
    if x.kind === K_STASH
        hashandler(w, aux) || return nothing
        for q in 1:2:length(xs)
            pair!(w, rowof(xs[q]), xs[q+1])
        end
        length(pool) == n && return nothing
        sortpairs!(pool, n)
        aux = rowof(w.map[aux])
    else
        for y in xs
            push!(pool, w[y])
        end
        auxkind(x.kind) === AUX_LITERAL && (aux += w.offset)
    end
    j = row!(w.b, x.kind, lastoperands(w.b, length(pool) - n), aux, x.type, x.flag, x.info, rowloc(w, b.stmts[i]))
    setvalue!(w, d, rowval(j))
    note!(w, i)
    return nothing
end

# regions

# The rest of a body. Row `i` is the first after the parameters of region 1, which is open in the new body.
function walk!(w::Rewrite, @nospecialize(f), i::Int)
    b = w.old.body
    p = w.plan
    r = 1
    while true
        if !(isempty(p.last) || p.last[i] == 0) && inserted!(w, f, i)
            i, r = leave!(w, r)
            r == 0 && return nothing
            continue
        end
        k = b.stmts[i].kind
        a = isempty(p.action) ? COPY : p.action[i]
        if isoperation(k)
            i, r = enter!(w, f, i, r, a)
            r == 0 && return nothing
            continue
        end
        ends = isterminator(k)
        stays = a === COPY || a === CUT
        if a === CALLBACK || stays && w.context !== nothing && iscontextual(k)
            ends = called!(w, a === CALLBACK ? f : w.context, i)
        elseif stays && k !== K_NOP
            copyrow!(w, i)
        end
        if a === CUT ? !ends : a === DROP && ends
            w.b.loc = rowloc(w, b.stmts[i])
            cut!(w)
            note!(w, i)
            ends = true
        end
        if ends
            i, r = leave!(w, r)
            r == 0 && return nothing
        else
            i += 1
        end
    end
end

# Call `f` for row `d`, which may be one that the plan adds. Returns whether it has ended the region.
@noinline function called!(w::Rewrite, @nospecialize(f), d::Int)
    b = w.b
    w.row = d
    i = anchor(w.plan, d)
    b.loc = rowloc(w, w.old.body.stmts[i])
    f(w, d)
    note!(w, i)
    n = nrows(b.ir.body)
    return n > 0 && regionof(b.ir.body, n) == b.region && isterminator(kind(b.ir.body, n))
end

"Control does not get past here. In an unordered region this does nothing: other rows do not wait for this one."
function cut!(w::Rewrite)
    isunordered(w.b) || row!(w.b, K_UNREACHABLE, 0, Union{}, FLAGS_VALUE)
    return nothing
end
putregion!(w::Rewrite, k::Int) = (w.choice = checkedput(w.old.body, w.row, k); nothing)

# Start region `r`: its parameters. Returns the row after them.
function params!(w::Rewrite, r::Int)
    old = w.old
    b = old.body
    ps = params(b, r)
    for i in ps
        isdropped(w.plan, i) && continue
        j = row!(w.b, K_PARAM, 0, old.type[i], old.flag[i], rowinfo(old, i), rowloc(w, b.stmts[i]))
        setvalue!(w, i, rowval(j))
        note!(w, i, j)
    end
    w.plan.joins && newbinders!(w, r, r)
    return last(ps) + 1
end
# The new columns of join `j`; `r` is a region of the operation.
function newbinders!(w::Rewrite, j::Int, r::Int)
    b = w.old.body
    eachadded(w.plan, nrows(b) + j) do c
        x = addedrow(w.plan, c)
        setvalue!(w, c, rowval(row!(w.b, x.kind, 0, x.type, x.flag, nothing, rowloc(w, b.stmts[owner(b, r)]))))
        note!(w, anchor(w.plan, c))
    end
end

# Operation `X` in region `r0`, with the action `a`. Returns the next row and its region.
function enter!(w::Rewrite, @nospecialize(f), X::Int, r0::Int, a::UInt8)
    old = w.old
    b = old.body
    p = w.plan
    if a === CALLBACK
        w.choice = COPY
        called!(w, f, X) && return leave!(w, r0)
        a = w.choice
    elseif a === DROP
        return after(b, X), r0
    end
    s = b.stmts[X]
    r1 = r = regionof(b, X + 1)
    k = s.kind
    flat = false
    if a === COPY
        rs = regions(b, X)
    elseif a === NOHANDLER
        rs = r1:r1
    else
        r += a === PUT1 ? 0 : 1
        rs = r:r
        if k !== K_ANYLOOP || !startsundef(w, X, r)
            flat = canflatten!(w, X, r)
            k = K_BLOCK
        end
    end
    for q in rs
        w.state[q] = 0x00
    end
    w.state[r1] = flat ? FLAT : 0x00
    w.state[last(rs)] |= LAST
    flat && return blockparams!(w, X, r), r
    pool = w.b.ir.body.operands
    n = length(pool)
    if k === s.kind
        if a === NOHANDLER
            push!(pool, w[operand(b, X, 1)])
        elseif p.joins && (k === K_ANYLOOP || k === K_TRY && length(rs) == 2)
            feedoperands!(w, feed(b, X)::Feed)
        else
            for x in operands(b, X)
                push!(pool, w[x])
            end
        end
        Y, new = operation!(w.b, k, length(rs), newaux(w, X, k, Int(s.aux)), old.flag[X], rowloc(w, s),
            lastoperands(w.b, length(pool) - n))
        settype!(w.b.ir, Y, old.type[X])
        isempty(old.info) || setinfo!(w.b.ir, Y, old.info[X])
    else
        Y, new = operation!(w.b, k, 1, 0, FLAGS_VALUE, rowloc(w, s))
    end
    w.map[X] = rowval(Y)
    note!(w, X, Y)
    for q in 1:length(rs)
        w.region[rs[q]] = new[q] % Int32
    end
    open!(w.b, first(new); unordered=isunordered(b, r))
    return (k === s.kind ? params!(w, r) : blockparams!(w, X, r)), r
end
# The row after operation `X` and its `out` rows.
after(b::Body, X::Int) = last(outs(b, X)) + 1

# The region `r` of `X` starts, and has no parameters in the new body: those of a `loop` are what it starts with.
function blockparams!(w::Rewrite, X::Int, r::Int)
    b = w.old.body
    ps = params(b, r)
    kind(b, X) === K_ANYLOOP || return last(ps) + 1
    for k in 1:length(ps)
        isdropped(w.plan, ps[k]) || setvalue!(w, ps[k], w[operand(b, X, k)])
    end
    eachadded(w.plan, nrows(b) + r) do c
        setvalue!(w, c, w[newfeed(w.plan, c, X)])
    end
    note!(w, X)
    return last(ps) + 1
end

isundef(p::Plan, x::Operand) = resolve(p, x) === UNDEF
"Does row `i`, whose values go to the rows after `base` and to the new columns of join `j`, give `undef` to one of them?"
function givesundef(w::Rewrite, i::Int, base::Int, j::Int)
    b = w.old.body
    p = w.plan
    for k in 1:noperands(b, i)
        isdropped(p, base + k) || !isundef(p, operand(b, i, k)) || return true
    end
    return anyadded(c -> isundef(p, newfeed(p, c, i)), p, nrows(b) + j)
end
"""
Is the type of one of the rows after `base` news about the value that row `i` gives it? Then the join stays for that type,
though it has one source only: it is no promise, so no `refine` can say it.
"""
function givesless(p::Plan, i::Int, base::Int)
    b = p.ir.body
    for k in 1:noperands(b, i)
        d = base + k
        (isdropped(p, d) || !isempty(p.to) && p.to[d] !== NOVALUE) && continue
        x = resolve(p, operand(b, i, k))
        isrow(x) && saysmore(rowtype(p, d), rowtype(p, rowof(x))) && return true
    end
    return false
end
startsundef(w::Rewrite, X::Int, r::Int) = givesundef(w, X, first(params(w.old.body, r)) - 1, r)

# Can the rows of region `r` of `X` stand in the region around it?
function canflatten!(w::Rewrite, X::Int, r::Int)
    b = w.old.body
    isunordered(b, r) == isunordered(b, regionof(b, X)) || return false
    isempty(w.exits) && countexits!(w)
    if w.exits[r] != 0
        i = terminator(b, r)
        w.exits[r] == 1 && kind(b, i) === K_EXIT && aux(b, i) == X && !isdropped(w.plan, i) || return false
        givesundef(w, i, lastrow(b, X), outjoin(b, X)) && return false
        givesless(w.plan, i, lastrow(b, X)) && return false
    end
    return isempty(w.old.columns) || columnsflatten(w.plan, X, r)
end
# What a column says of `X` (when it runs, say) holds for the rows inside only as long as they are there.
@noinline function columnsflatten(p::Plan, X::Int, r::Int)
    b = p.ir.body
    for i in rows(b, r)
        k = kind(b, i)
        isterminator(k) || isbinder(k) || k === K_NOP || isdropped(p, i) || columnsallow(p, i, X) || return false
    end
    return true
end
# Without those that the plan removes for sure. One that cannot be reached for another reason counts, so there may be a
# `block` that is not needed.
function countexits!(w::Rewrite)
    b = w.old.body
    p = w.plan
    nr = nregions(b)
    gone = zeros(UInt8, nr)
    for r in 2:nr
        X = owner(b, r)
        a = action(p, X)
        if gone[parent(b, r)] !== 0x00 || a === DROP ||
           a !== COPY && a !== CALLBACK && r != regionof(b, X + 1) + (a === PUT2 ? 1 : 0)
            gone[r] = 0x01
        end
    end
    exits = zeros(Int32, nr)
    for i in 1:nrows(b)
        (kind(b, i) === K_EXIT && gone[regionof(b, i)] === 0x00 && !isdropped(p, i)) || continue
        X = aux(b, i)
        r = regionof(b, X + 1)
        while i > terminator(b, r) # only the first two regions can take the place of `X`
            r += 1
        end
        exits[r] += Int32(1)
    end
    w.exits = exits
    return nothing
end

# Region `r` has ended. Returns the next row and its region, which is 0 at the end of the body.
function leave!(w::Rewrite, r::Int)
    old = w.old
    b = old.body
    nb = w.b
    while r != 1
        X = owner(b, r)
        r1 = regionof(b, X + 1)
        flat = w.state[r1] & FLAT !== 0x00
        flat || close!(nb)
        if w.state[r] & LAST === 0x00
            r += 1
            open!(nb, Int(w.region[r]); unordered=isunordered(b, r))
            return params!(w, r), r
        end
        r = regionof(b, X)
        if w.state[r1] & LEFT === 0x00 && !isactivation(kind(b, X)) && !isunordered(b, r)
            # Control does not get here, so region `r` ends too.
            i = after(b, X)
            if flat
                # its own terminator ends the region
            elseif kind(b, i) === K_UNREACHABLE
                copyrow!(w, i)
            else
                row!(nb, K_UNREACHABLE, 0, Union{}, FLAGS_VALUE, nothing, rowloc(w, b.stmts[X]))
                note!(w, X)
            end
            continue
        end
        ys = outs(b, X)
        if !flat
            for i in ys
                isdropped(w.plan, i) && continue
                j = row!(nb, K_OUT, 0, old.type[i], old.flag[i], rowinfo(old, i), rowloc(w, b.stmts[i]))
                setvalue!(w, i, rowval(j))
                note!(w, i, j)
            end
            w.plan.joins && newbinders!(w, outjoin(b, X), r1)
        end
        return last(ys) + 1, r
    end
    return 0, 0
end

###########
# callees #
###########

"""
    splicebody!(w, callee::IR, args::Vector{Operand}; type=Any, target=0, loc=w.b.loc, sparams, context=nothing,
                action, replace=nothing)::Operand

The rows of `callee`, whose body has no unordered region, at the end of the new body. `args` are the values of its
parameters, one for each. The result is what it returns, or `NOVALUE` if it never does, and then the open region has ended.

- `type`: of what it returns, if there has to be a `block` for its `return`s
- `target`: an open operation of the new body with one result, to which all `return`s exit. Then the open
  region has ended in any case, and the result is `UNDEF` if there is a `return`.
- `loc`: a row at `(line, 0, 0)` of the callee gets the location `(loc[1], loc[2], line)`
- `sparams`: the values of its static parameters, for operands that name one
- `context`: a function `(x::Rewrite, i)` that is called, like a callback, for each row whose meaning depends on the
  call (`iscontextual`). Within it, `x` is the walk over the callee. `nothing`: they are copied.
- `action`: that of a `Plan` for `callee` which adds nothing, forwards nothing and drops no `param` or `out` row of an
  operation that stays; empty if all is copied. `replace` is called like `context` for each row that it marks with `CALLBACK`.
"""
function splicebody!(w::Rewrite, callee::IR, args::Vector{Operand}; @nospecialize(type=Any), target::Int=0,
                     loc::NTuple{3,Int32}=w.b.loc, sparams::Vector{Operand}=NOOPERANDS, @nospecialize(context=nothing),
                     action::Vector{UInt8}=NOACTIONS, @nospecialize(replace=nothing))
    b = w.b
    cb = callee.body
    np = length(params(cb, 1))
    @assert !cb.unordered && !isunordered(b) "not in an unordered region"
    @assert length(args) == np "one value for each parameter"
    x = calleewalk!(w, callee)
    x.plan.action = action
    x.offset = appendliterals!(b, cb)
    x.sparams = sparams
    x.context = context
    x.loc = loc
    for i in 1:np
        x.map[i] = args[i]
    end
    n = countreturns(cb, action)
    around = b.loc
    block = 0
    if target == 0 && n > 0 && !(n == 1 && kind(cb, nrows(cb)) === K_RETURN && !isdropped(x.plan, nrows(cb)))
        block, rs = operation!(b, K_BLOCK, 1, 0, FLAGS_VALUE)
        open!(b, first(rs))
        target = block
    end
    x.target = target
    walk!(x, replace, np + 1)
    b.loc = around
    if block != 0
        close!(b)
        x.returned === NOVALUE || return rowval(row!(b, K_OUT, 0, type, FLAGS_VALUE))
        cut!(w) # `action` has left no `return` that control gets to
    end
    return target == 0 || x.returned === NOVALUE ? x.returned : UNDEF
end
function countreturns(b::Body, action::Vector{UInt8})
    n = 0
    for i in 1:nrows(b)
        b.stmts[i].kind === K_RETURN && activation(b, i) == 1 && (isempty(action) || action[i] !== DROP) && (n += 1)
    end
    return n
end
# A walk over `callee`, in the vectors of an earlier one if they are long enough.
function calleewalk!(w::Rewrite, callee::IR)
    x = w.sub
    p = Plan(callee)
    if x === nothing
        x = w.sub = Rewrite(callee, w.b, p)
        x.spliced = true
        return x
    end
    b = callee.body
    x.old = callee
    x.plan = p
    x.returned = NOVALUE
    x.exits = NOINTS
    if length(x.map) < nrows(b)
        x.map = novalues(nrows(b))
    else
        for i in 1:nrows(b)
            x.map[i] = NOVALUE
        end
    end
    if length(x.region) < nregions(b)
        x.region = regionints(b)
        x.state = regionstates(b)
    else
        for r in 1:nregions(b)
            x.region[r] = Int32(0)
        end
    end
    return x
end
