# This file is a part of Julia. License is MIT: https://julialang.org/license

# Objects that change, but that nobody else can see; and finalizers.
#
# Each field of such an object is a local variable. What a read gives is found by going back from it through the regions:
# to the last write, or to a join, which gets a column for the field, and then what feeds the join is asked the same.

###########
# objects #
###########

const USE_OTHER = 0x00     # anything that the passes know nothing about
const USE_READ = 0x01      # `getfield`
const USE_WRITE = 0x02     # `setfield!`
const USE_ISDEFINED = 0x03
const USE_PRESERVE = 0x04  # a `foreigncall` keeps the object alive
const USE_FINALIZER = 0x05 # `Core.finalizer`, and the inliner has found out what is needed to call it

struct ObjectUse
    row::Int32
    field::Int32 # 0 if it is not about one
    what::UInt8
end
"A `new` of a mutable type, and all rows that name it, or a `refine` of it, in their order."
struct MutableObject
    row::Int
    type::DataType # with free type variables, if the type is not known
    names::Vector{Int32} # the `out` rows that can be nothing else: their uses are its uses
    uses::Vector{ObjectUse}
end
function countuses(o::MutableObject, what::UInt8)
    n = 0
    for u in o.uses
        n += u.what === what
    end
    return n
end
hasuse(o::MutableObject, what::UInt8) = countuses(o, what) != 0

"The mutable objects that the body makes and uses."
function mutableobjects(p::Plan)
    b = p.ir.body
    objects = MutableObject[]
    for d in 1:nrows(b)
        kind(p, d) === K_NEW && !isdropped(p, d) || continue
        T = unwrap_unionall(widenconst(rowtype(p, d)))
        # `new` of an immutable type stands here too, and of an unknown one.
        isa(T, DataType) && ismutabletype(T) && T.name.atomicfields == C_NULL || continue # TODO: atomic fields
        mayfold(p, operand(p, d, 1)) || continue # who reads a field waits for the type
        push!(objects, MutableObject(d, T, Int32[], ObjectUse[]))
    end
    isempty(objects) && return objects
    dropunnamed!(p)
    # Which object is it? Also for an `out`: what its feeders gave it so far, -1 if that is not always the same object.
    number = zeros(Int32, nrows(b))
    for q in 1:length(objects)
        number[objects[q].row] = q % Int32
    end
    whose(x::Operand) = (d = definition(p, x); d == 0 || isadded(p, d) ? Int32(0) : max(number[d], Int32(0)))
    ordered = !hasunordered(b)
    for i in 1:nnumbers(p)
        isdropped(p, i) && continue
        # Whatever a column says about an object is more than is known here.
        isadded(p, i) || isempty(p.ir.columns) || columnuses(p.ir, i) do e
            q = whose(rowval(e))
            q == 0 || push!(objects[q].uses, ObjectUse(i % Int32, Int32(0), USE_OTHER))
        end
        k = kind(p, i)
        k === K_REFINE && continue # its uses are those of the object
        if k === K_OUT && !isadded(p, i) && number[i] > 0
            push!(objects[number[i]].names, i % Int32)
        end
        f = jumpfeed(p, i)
        xs = operands(p, i)
        for j in 1:length(xs)
            f !== nothing && isdropped(p, binder(b, f, j)) && continue
            x = xs[j]
            q = isrow(x) ? whose(x) : Int32(0)
            if k === K_EXIT && ordered
                # The `out` stands behind all rows that feed it.
                y = binder(b, f::Feed, j)
                q == 0 && (q = Int32(-1))
                old = number[y]
                number[y] = old == 0 || old == q ? q : Int32(-1)
                (old == 0 || old == q) && continue
                old > 0 && push!(objects[old].uses, ObjectUse(i % Int32, Int32(0), USE_OTHER))
            end
            q > 0 && push!(objects[q].uses, objectuse(p, objects[q], i, j))
        end
    end
    return objects
end
"The `Feed` of a row all of whose operands go to an `out` or to a parameter of a loop, else `nothing`."
function jumpfeed(p::Plan, i::Int)
    k = kind(p, i)
    return k === K_EXIT || k === K_CONTINUE || k === K_ANYLOOP ? feed(p.ir.body, i) : nothing
end
"""
Drops the rows that nobody names and that do nothing else, so that they are no uses. `dead!` would find more, but what is
only found to be dead must not stay behind and read an object whose writes are gone.
"""
function dropunnamed!(p::Plan)
    b = p.ir.body
    hasunordered(b) && return nothing # there, rows are named by earlier ones
    named = zeros(Bool, nnumbers(p))
    namedbycolumns!(named, p)
    # Parameters of loops come first: what feeds them stands behind them. Often nobody names the state of an iteration.
    hasloop = false
    for r in 2:nregions(b)
        hasloop |= kind(b, owner(b, r)) === K_ANYLOOP
    end
    if hasloop
        for i in 1:nnumbers(p)
            isdropped(p, i) || nameoperands!(named, p, i)
        end
        for r in 2:nregions(b)
            kind(b, owner(b, r)) === K_ANYLOOP || continue
            for d in params(b, r)
                named[d] || isdropped(p, d) || drop!(p, d)
            end
        end
        fill!(named, false)
        namedbycolumns!(named, p)
    end
    for i in nnumbers(p):-1:1
        isdropped(p, i) && continue
        if !isadded(p, i) && !named[i] # What the plan adds stands somewhere between the others.
            k = kind(p, i)
            if k === K_OUT ? binderjoin(p, i)[1] != 0 : k !== K_PARAM && isremovable(p, i)
                drop!(p, i)
                continue
            end
        end
        nameoperands!(named, p, i)
    end
    return nothing
end
function namedbycolumns!(named::Vector{Bool}, p::Plan)
    isempty(p.ir.columns) && return nothing
    for i in 1:nrows(p.ir.body)
        columnuses(p.ir, i) do d
            x = resolve(p, rowval(d))
            isrow(x) && (named[rowof(x)] = true)
        end
    end
    return nothing
end
# Mark what row `i` names. What feeds a dropped column is not named, and no column names itself.
function nameoperands!(named::Vector{Bool}, p::Plan, i::Int)
    b = p.ir.body
    f = jumpfeed(p, i)
    xs = operands(p, i)
    for j in 1:length(xs)
        x = resolve(p, xs[j])
        isrow(x) || continue
        f !== nothing && (isdropped(p, binder(b, f, j)) || binder(b, f, j) == rowof(x)) && continue
        named[rowof(x)] = true
    end
    return nothing
end

# What does row `i` do with the object, which is its operand `k`?
function objectuse(p::Plan, o::MutableObject, i::Int, k::Int)
    b = p.ir.body
    other = ObjectUse(i % Int32, Int32(0), USE_OTHER)
    # The regions of an `extop` run any number of times, or never.
    (isadded(p, i) || activation(b, i) != activation(b, o.row)) && return other
    if kind(p, i) === K_FOREIGNCALL
        ex = auxvalue(p, i)::Expr
        k > (ex.args[1] === HOLE) + length(ex.args[3]::SimpleVector) || return other
        return ObjectUse(i % Int32, Int32(0), USE_PRESERVE)
    end
    kind(p, i) === K_CALL || return other
    xs = operands(p, i)
    n = length(xs)
    f = singletonof(p, xs[1])
    if f === Core.finalizer
        return ObjectUse(i % Int32, Int32(0), k == 3 && iscallablefinalizer(p, i) ? USE_FINALIZER : USE_OTHER)
    end
    k == 2 || return other # `setfield!(o, :x, o)`
    if f === getfield && 3 <= n <= 5
        isplainread(p, xs) || return other
        what = USE_READ
    elseif f === setfield! && 4 <= n <= 5
        n == 5 && !isnotatomic(p, xs[5]) && return other
        what = USE_WRITE
    elseif f === isdefined && 3 <= n <= 4
        n == 4 && !isnotatomic(p, xs[4]) && return other
        what = USE_ISDEFINED
    else
        return other
    end
    for q in 1:n # What is known of these by their types makes the row wait in an unordered body, and so do they.
        q == 2 || q == 4 && what === USE_WRITE || mayfold(p, xs[q]) || return other
    end
    name = argextype(xs[3], p)
    isa(name, Const) || return other
    field = try_compute_fieldidx(o.type, name.val)
    field === nothing && return other
    what === USE_WRITE && isconst(o.type, field) && return other # throws
    return ObjectUse(i % Int32, field % Int32, what)
end
# Behind the field, `getfield` takes the order, whether to check the bounds, or both. Here that must be `:not_atomic` and a `Bool`.
function isplainread(p::Plan, xs)
    n = length(xs)
    n == 3 && return true
    widenconst(argextype(xs[n], p)) === Bool && return n == 4 || isnotatomic(p, xs[4])
    return n == 4 && isnotatomic(p, xs[4])
end
isnotatomic(p::Plan, x::Operand) = (T = argextype(x, p); isa(T, Const) && T.val === :not_atomic)

# The inliner appends what it knows about the finalizer: `nothing`, if it does nothing; or whether it may be inlined, and
# its code. Without that there is only the call info, which cached code has not.
function iscallablefinalizer(p::Plan, i::Int)
    xs = operands(p, i)
    n = length(xs)
    3 <= n <= 5 || return false
    info = callinfo(p, i)
    if isa(info, FinalizerInfo)
        is_finalizer_inlineable(info.effects) || return false
        n == 3 && return true
    end
    n >= 4 && isliteral(xs[4]) || return false
    x = literal(p, xs[4])
    n == 4 && return x === nothing
    return isa(x, Bool) && isliteral(xs[5]) && isa(literal(p, xs[5]), CodeInstance)
end

################
# their fields #
################

"""
The columns that the fields of one object need, all of them found before the plan is changed: often it turns out late
that nothing can be done. Until they are made, they are named by the numbers that they will get.
"""
mutable struct FieldColumns
    const plan::Plan
    const joins::Vector{Int32}    # for each column, the join, ...
    const start::Vector{Int32}    # ... and what feeds it: `feeds[start[q]:start[q+1]-1]`
    const feeds::Vector{Operand}  # `NOVALUE`: from a row that goes
    const undefined::Vector{Bool} # may there be no value?
    const number::Vector{Int32}   # for each join, the column for the field below, 0 if there is none
    new::Int                      # row `new + q` will be column `q`
    # the field
    object::Int
    init::Operand                 # its first value, or `UNDEF`
    const writes::Vector{Int32}   # rows, in their order
    blocked::Bool                 # a handler would have to know it
end
FieldColumns(p::Plan) = FieldColumns(p, Int32[], Int32[1], Operand[], Bool[], zeros(Int32, 2nregions(p.ir.body)),
    nnumbers(p), 0, UNDEF, Int32[], false)

function setobject!(v::FieldColumns, o::MutableObject)
    empty!(v.joins)
    resize!(v.start, 1)
    empty!(v.feeds)
    empty!(v.undefined)
    v.new = nnumbers(v.plan)
    v.object = o.row
    return nothing
end
function choosefield!(v::FieldColumns, o::MutableObject, field::Int)
    p = v.plan
    v.init = field < noperands(p, o.row) ? operand(p, o.row, field + 1) : UNDEF
    empty!(v.writes)
    for u in o.uses
        u.what === USE_WRITE && u.field == field && push!(v.writes, u.row)
    end
    v.blocked = false
    return nothing
end

iscolumn(v::FieldColumns, x::Operand) = isrow(x) && rowof(x) > v.new
maybeundefined(v::FieldColumns, x::Operand) = x === UNDEF || iscolumn(v, x) && v.undefined[rowof(x)-v.new]

# How many writes stand before row `i`?
function writesbefore(v::FieldColumns, i::Int)
    lo, hi = 0, length(v.writes)
    while lo < hi
        mid = (lo + hi + 1) >>> 1
        v.writes[mid] < i ? (lo = mid) : (hi = mid - 1)
    end
    return lo
end
iswrittenin(v::FieldColumns, is::UnitRange{Int}) = writesbefore(v, last(is) + 1) > writesbefore(v, first(is))

"""
The value of the field just before row `u` runs: an operand, a column that is still to be made, or `UNDEF`. This is right
for the last object that the `new` has made. There is no other one that `u` can name.
"""
function valuebefore!(v::FieldColumns, u::Int)
    b = v.plan.ir.body
    while true
        r = regionof(b, u)
        q = writesbefore(v, u)
        # what gives it a value last in this region or below: a write, or the `new`
        w = q == 0 ? 0 : Int(v.writes[q])
        w < first(regionrows(b, r)) && (w = v.object in regionrows(b, r) ? v.object : 0)
        if w != 0
            regionof(b, w) == r && return w == v.object ? v.init : operand(v.plan, w, 4)
            while regionof(b, w) != r # the operation in this region that contains it
                w = owner(b, regionof(b, w))
            end
            return column!(v, outjoin(v.plan, w))
        end
        X = owner(b, r)
        k = kind(b, X)
        if k === K_ANYLOOP
            # No matter where it is written: this may be a later round.
            iswrittenin(v, extent(b, X)) && return column!(v, paramjoin(v.plan, r))
        elseif k === K_TRY && regionnumber(b, r) == 2
            # The handler sees a write only if the body gets that far. TODO: a `stash` behind each write.
            if iswrittenin(v, regionrows(b, first(regions(b, X))))
                v.blocked = true
                return UNDEF
            end
        end
        u = X
    end
end
function column!(v::FieldColumns, j::Int)
    if v.number[j] == 0
        push!(v.joins, j % Int32)
        v.number[j] = length(v.joins) % Int32
    end
    return rowval(v.new + Int(v.number[j]))
end

# Find out what feeds the columns that `valuebefore!` has asked for.
function fillcolumns!(v::FieldColumns)
    p = v.plan
    firstnew = length(v.start)
    while length(v.start) <= length(v.joins)
        j = Int(v.joins[length(v.start)])
        for q in 1:nfeeders(p, j)
            i = feeder(p, j, q)
            push!(v.feeds, isdropped(p, i) ? NOVALUE : valuebefore!(v, i))
        end
        push!(v.start, (length(v.feeds) + 1) % Int32)
        push!(v.undefined, false)
    end
    v.init === UNDEF || return nothing
    changed = true
    while changed
        changed = false
        for c in length(v.joins):-1:firstnew, q in v.start[c]:v.start[c+1]-1
            if !v.undefined[c] && maybeundefined(v, v.feeds[q])
                v.undefined[c] = changed = true
            end
        end
    end
    return nothing
end
# Forget all columns but the first `n`.
function keepcolumns!(v::FieldColumns, n::Int)
    resize!(v.joins, n)
    resize!(v.undefined, n)
    resize!(v.start, n + 1)
    resize!(v.feeds, v.start[n+1] - 1)
    return nothing
end

"""
Do the extra columns of the package allow the new columns? Each may name what feeds it, as a read in its place might, and
the reads may name them. `values`: which row gets which value.
"""
function columnsallowfields(v::FieldColumns, values::Vector{Pair{Int32,Operand}})
    p = v.plan
    # the place of `x`, and whether it is new there
    place(x::Operand) = iscolumn(v, x) ? (UnifiedIR.joinanchor(p, Int(v.joins[rowof(x)-v.new])), true) :
        (UnifiedIR.anchor(p, rowof(x)), isadded(p, rowof(x)))
    for (i, x) in values
        iscolumn(v, x) && kind(p, Int(i)) !== K_FOREIGNCALL || continue
        UnifiedIR.columnsallow(p, Int(i), false, place(x)...) || return false
    end
    for c in 1:length(v.joins), q in v.start[c]:v.start[c+1]-1
        x = v.feeds[q]
        isrow(x) || continue
        UnifiedIR.columnsallow(p, UnifiedIR.joinanchor(p, Int(v.joins[c])), true, place(x)...) || return false
    end
    return true
end

"Make the columns, with the type of what feeds them."
function makecolumns!(v::FieldColumns, 𝕃::AbstractLattice)
    p = v.plan
    n = length(v.joins)
    n == 0 && return nothing
    types = Vector{Any}(undef, n)
    fill!(types, Union{})
    changed = true
    while changed # columns feed each other
        changed = false
        # Most are fed by later ones, because those were asked for by them.
        for c in n:-1:1, q in v.start[c]:v.start[c+1]-1
            x = v.feeds[q]
            x === NOVALUE && continue
            T = iscolumn(v, x) ? types[rowof(x)-v.new] : argextype(x, p)
            ⊑(𝕃, T, types[c]) && continue
            types[c] = tmerge(𝕃, types[c], T)
            changed = true
        end
    end
    for c in 1:n
        x = joincolumn!(p, Int(v.joins[c]), types[c])
        @assert rowof(x) == v.new + c
    end
    for c in 1:n, q in v.start[c]:v.start[c+1]-1
        x = v.feeds[q]
        x === NOVALUE || setfeed!(p, rowval(v.new + c), Int(q - v.start[c]) + 1, x)
    end
    return nothing
end

"""
    mutable!(p, state)::Bool

Puts values in the place of the fields of mutable objects that do not escape, and calls their finalizers. Returns whether
the plan has to be applied for `finalizers!`, or because it holds calls to inline. `p` holds no new columns when this is
called.
"""
function mutable!(p::Plan, state::PassState)
    objects = mutableobjects(p)
    isempty(objects) && return false
    v = FieldColumns(p)
    more = false
    for o in objects
        isempty(o.uses) && continue
        if hasuse(o, USE_OTHER)
            more |= state.inlining !== nothing && hasuse(o, USE_FINALIZER)
            continue
        end
        # Before the reads go: a finalizer that ran above them could change what is read through a field.
        callfinalizer!(p, state, o, Int[Int(u.row) for u in o.uses])
        replacefields!(p, state, v, o)
    end
    return more || !isempty(state.todo)
end

function replacefields!(p::Plan, state::PassState, v::FieldColumns, o::MutableObject)
    b = p.ir.body
    hasunordered(b) && !isordered(p, o) && return nothing
    setobject!(v, o)
    values = Pair{Int32,Operand}[]    # a read and its value, a `foreigncall` and what it has to preserve
    defined = Int32[]                 # `isdefined` that are true
    complete = !hasuse(o, USE_FINALIZER) # does nothing need the object any more? A finalizer does.
    for field in 1:fieldcount(o.type)
        choosefield!(v, o, field)
        nold = length(v.joins)
        # What has no reference in it need not be preserved, unless the `foreigncall` may wait for it.
        bits = isbitstype(fieldtype(o.type, field)) && !hasunordered(b)
        nvalues = length(values)
        for u in o.uses
            u.what === USE_READ && u.field == field || u.what === USE_PRESERVE && !bits || continue
            x = valuebefore!(v, Int(u.row))
            # There is nothing to preserve in a field that is not initialized.
            x === UNDEF && u.what === USE_PRESERVE && !v.blocked || push!(values, u.row => x)
        end
        fillcolumns!(v)
        ok = !v.blocked
        for q in nvalues+1:length(values)
            ok &= !maybeundefined(v, values[q].second)
        end
        nkeep = length(v.joins)
        ntests = length(defined)
        if ok
            tests = Pair{Int32,Operand}[]
            for u in o.uses
                u.what === USE_ISDEFINED && u.field == field || continue
                # A field that has a value from the start has one everywhere, also where a handler would have to know which.
                push!(tests, u.row => v.init === UNDEF ? valuebefore!(v, Int(u.row)) : v.init)
            end
            fillcolumns!(v)
            for (i, x) in tests
                if v.blocked || maybeundefined(v, x) || !mayfold(p, rowval(o.row))
                    complete = false
                else
                    push!(defined, i)
                end
            end
        end
        for c in nold+1:length(v.joins)
            v.number[v.joins[c]] = Int32(0)
        end
        ok || return nothing
        keepcolumns!(v, nkeep) # The tests need no value.
    end
    if hasunordered(b) # there, a `foreigncall` waits for what the object was made of, also if that was overwritten
        for u in o.uses, q in 2:noperands(p, o.row)
            x = u.row => operand(p, o.row, q)
            u.what === USE_PRESERVE && !(x in values) && push!(values, x)
        end
    end
    isempty(p.ir.columns) || columnsallowfields(v, values) || return nothing
    # Nothing can fail from here on, unless an extra column forbids it.
    makecolumns!(v, state.lattice)
    for (i, x) in values
        if kind(p, Int(i)) === K_FOREIGNCALL
            complete &= isempty(p.ir.columns) || !isrow(x) || UnifiedIR.columnsallow(p, o.row, rowof(x))
            continue
        end
        complete &= replacevalue!(p, Int(i), x)
    end
    for i in defined
        complete &= replacevalue!(p, Int(i), literalval!(p, true))
    end
    complete || return nothing
    for u in o.uses
        i = Int(u.row)
        if u.what === USE_WRITE
            if has_flag(rowflag(p, i), IR_FLAG_NOTHROW)
                replacevalue!(p, i, operand(p, i, 4)) # which is what `setfield!` returns
            else
                # It stays for its check, but if ever it is found not to throw, it can go.
                setflag!(p, i, rowflag(p, i) | IR_FLAG_EFFECT_FREE)
            end
        elseif u.what === USE_PRESERVE
            preservevalues!(p, i, o, values)
        end
    end
    return nothing
end
function replacevalue!(p::Plan, i::Int, x::Operand)
    forwardvalue!(p, i, x) || return false
    drop!(p, i)
    return true
end
# The `foreigncall` in row `i` preserves its values from `values`, not the object.
function preservevalues!(p::Plan, i::Int, o::MutableObject, values::Vector{Pair{Int32,Operand}})
    ex = auxvalue(p, i)::Expr
    n = (ex.args[1] === HOLE) + length(ex.args[3]::SimpleVector)
    xs = Operand[]
    for k in 1:noperands(p, i)
        x = operands(p, i)[k]
        d = definition(p, x)
        k > n && (d == o.row || d in o.names) || push!(xs, x)
    end
    length(xs) == noperands(p, i) && return nothing # it stood there twice, and this is the second time
    for (j, x) in values
        j == i && iskept(p, x) && push!(xs, x)
    end
    replacerow!(p, i, K_FOREIGNCALL, xs, aux(p, i))
    return nothing
end

"""
In a body with unordered regions: does the order of the rows say which write a read sees? Yes, if nobody writes; or if all
uses stand in one ordered region or below it, with no unordered region between.
"""
function isordered(p::Plan, o::MutableObject)
    b = p.ir.body
    isremovable(p, o.row) || return false # who names the object waits until it is known that `new` does not throw
    hasuse(o, USE_WRITE) || hasuse(o, USE_FINALIZER) || return true
    r = regionof(b, Int(o.uses[1].row))
    for u in o.uses
        while !(u.row in regionrows(b, r))
            r = UnifiedIR.parent(b, r)
        end
    end
    for u in o.uses
        q = regionof(b, Int(u.row))
        while true
            UnifiedIR.isunordered(b, q) && return false
            q == r && break
            q = UnifiedIR.parent(b, q)
        end
    end
    return true
end

##############
# finalizers #
##############

"""
    finalizers!(p, state)

Calls the finalizers of objects that others see, but do not keep: that takes escape analysis. (For all others `mutable!`
has done it, or found that it is not possible.) `p` is empty when this is called. A call that is to be inlined is a new
row and an `inline_row!`.
"""
function finalizers!(p::Plan, state::PassState)
    (state.inlining === nothing || hasunordered(p.ir.body)) && return nothing
    escapes = nothing
    for o in mutableobjects(p)
        hasuse(o, USE_FINALIZER) && hasuse(o, USE_OTHER) && !isstoredinloop(p, o) || continue
        if escapes === nothing
            cache = get_escape_cache((state.inlining::InliningState).interp)
            escapes = EscapeAnalysis.analyze_escapes(p.ir, state.lattice, cache)
        end
        uses = Int[Int(u.row) for u in o.uses]
        alluses!(uses, p, escapes, o) && callfinalizer!(p, state, o, uses)
    end
    return nothing
end

"""
Is the object made and stored in a loop? What it is stored in may still hold that of the round before, and `GC.@preserve` of
that keeps it alive in the next round, also in rows before the one that makes the object.
"""
function isstoredinloop(p::Plan, o::MutableObject)
    UnifiedIR.innermostloop(p.ir.body, regionof(p.ir.body, o.row)) == 0 && return false
    for u in o.uses
        i = Int(u.row)
        u.what === USE_OTHER && (kind(p, i) === K_NEW || iscallto(p, i, tuple) || iscallto(p, i, setfield!)) && return true
    end
    return false
end

# Add to `uses` all rows for which the object has to be alive. `false` if that is not known.
function alluses!(uses::Vector{Int}, p::Plan, escapes::EscapeAnalysis.RowEscapes, o::MutableObject)
    names = EscapeAnalysis.getaliases(o.row, escapes.state)
    if names !== nothing
        for d in names
            # Can it be nothing else than the object? In a loop, it may be that of the round before.
            d = definition(p, rowval(d))
            d == o.row || d in o.names || return false
        end
    end
    info = escapes[rowval(o.row)]
    EscapeAnalysis.has_no_escape(info) || return false
    for i in info.Liveness
        push!(uses, i)
    end
    return true
end

"""
The row or operation behind which nothing uses the object any more, whose finalizer is registered by row `i`: in the same
region, or further out if control gets there only from behind row `i`. 0 if there is none, or if control may leave the
region before: then the finalizer would not run.
"""
function lastuse(p::Plan, state::PassState, o::MutableObject, i::Int, uses::Vector{Int})
    b = p.ir.body
    # Once for each object?
    q = regionof(b, i)
    while !(o.row in regionrows(b, q))
        k = kind(b, owner(b, q))
        (k === K_ANYLOOP || isactivation(k)) && return 0
        q = UnifiedIR.parent(b, q)
    end
    from = at = i # `from`: the outermost operation around row `i` that is left only behind it
    r = regionof(b, i)
    for u in uses
        u > i || continue
        while !(u in regionrows(b, r))
            isleftbehind(p, owner(b, r), r, from) || return 0
            from = owner(b, r)
            r = regionof(b, from)
        end
        kind(b, u) === K_GC_PRESERVE_BEGIN && (u = preserveend(b, u); u == 0 && return 0)
        at = max(at, u)
    end
    while regionof(b, at) != r
        at = owner(b, regionof(b, at))
    end
    kind(b, at) === K_OUT && (at = outowner(b, at))
    next = last(outs(b, at)) + 1
    kind(b, next) === K_UNREACHABLE && return 0
    fatal = OptimizationParams((state.inlining::InliningState).interp).assume_fatal_throw
    for j in i+1:next-1
        isdropped(p, j) || passes(p, state, i, from, j, fatal) || return 0
    end
    for j in nrows(b)+1:nnumbers(p) # what the plan inserts there
        isbinder(kind(p, j)) || isdropped(p, j) || !(i < UnifiedIR.anchor(p, j) <= next) ||
            passes(p, state, i, from, j, fatal) || return 0
    end
    return at
end
# Is operation `X` only left from its region `r`, and there behind row `i` of that region?
function isleftbehind(p::Plan, X::Int, r::Int, i::Int)
    b = p.ir.body
    isactivation(kind(b, X)) && return false
    j = outjoin(p, X)
    for q in 1:nfeeders(p, j)
        e = feeder(p, j, q)
        isdropped(p, e) || last(extent(b, i)) < e <= terminator(b, r) || return false
    end
    return true
end
# The end of what row `i` preserves, if all ways lead there. The import may have dropped one. On a way out without an end, as with a
# `return` in a loop, the object is preserved until the function returns.
function preserveend(b::Body, i::Int)
    for j in i+1:terminator(b, regionof(b, i))
        k = kind(b, j)
        if k === K_EXIT || k === K_CONTINUE
            target(b, j) > i || return 0
        elseif k === K_GC_PRESERVE_END && operand(b, j, 1) === rowval(i)
            regionof(b, j) == regionof(b, i) && return j
        end
    end
    return 0
end
# Is it certain that row `j`, if it ends, does not lead out of the region of operation `from`, and not back to before row `i`?
function passes(p::Plan, state::PassState, i::Int, from::Int, j::Int, fatal::Bool)
    b = p.ir.body
    k = kind(p, j)
    if k === K_EXIT
        return target(b, j) >= from
    elseif k === K_CONTINUE
        return target(b, j) > i
    elseif k === K_RETURN || k === K_EXTOP
        return false
    elseif isbinder(k) || k === K_BLOCK || k === K_ANYLOOP || k === K_TRY || k === K_REFINE || k === K_STASH || k === K_NOP ||
            k === K_GC_PRESERVE_BEGIN || k === K_GC_PRESERVE_END || k === K_LOOPINFO || k === K_COVERAGE ||
            k === K_UNREACHABLE # which comes after something that throws, leaves or does not end
        return true
    end
    return fatal || has_flag(rowflag(p, j), IR_FLAG_NOTHROW) || has_flag(effectflags(state.lattice, p, j), IR_FLAG_NOTHROW)
end

# If possible, the finalizer of the object is called behind the last of `uses`, and not registered.
function callfinalizer!(p::Plan, state::PassState, o::MutableObject, uses::Vector{Int})
    (state.inlining === nothing || hasunordered(p.ir.body)) && return nothing
    countuses(o, USE_FINALIZER) == 1 || return nothing # TODO: more than one
    i = 0
    for u in o.uses
        u.what === USE_FINALIZER && (i = Int(u.row))
    end
    at = lastuse(p, state, o, i, uses)
    at == 0 && return nothing
    f, x = operand(p, i, 2), operand(p, i, 3)
    next = last(outs(p.ir.body, at)) + 1
    for y in o.names # Behind an operation that contains it, the object has another name.
        isvisible(p, x, next) || (x = rowval(Int(y)))
    end
    isvisible(p, f, next) && isvisible(p, x, next) || return nothing
    xs = (f, x)
    info = callinfo(p, i)
    flag = isa(info, FinalizerInfo) ? flags_for_effects(info.effects) : IR_FLAG_NULL
    inlined = noperands(p, i) >= 4 ? literal(p, operand(p, i, 4)) : false
    if noperands(p, i) == 3
        insertafter!(p, at, K_CALL, xs, Nothing, flag)
    elseif inlined !== nothing
        code = literal(p, operand(p, i, 5))::CodeInstance
        if !(inlined::Bool && inlinefinalizer!(p, state, at, code, info, xs, flag))
            insertafter!(p, at, K_INVOKE, xs, Any, flag, literal!(p, code))
        end
    end
    forwardvalue!(p, i, literalval!(p, nothing))
    drop!(p, i)
    return nothing
end
# The code is looked up only here: compiler data must not get into cached code.
function inlinefinalizer!(p::Plan, state::PassState, at::Int, code::CodeInstance, @nospecialize(info::CallInfo),
                          xs::Tuple{Operand,Operand}, flag::UInt32)
    inlining = state.inlining::InliningState
    mi = get_ci_mi(code)
    if !use_const_api(code) # else there is nothing to run
        src = ci_get_source(inlining.interp, code)
        src_inlining_policy(inlining.interp, mi, src, info, IR_FLAG_NULL) || return false
        callee = inlinecallee(mi, src)
        nregions(callee.ir.body) == 1 || return false
        x = insertafter!(p, at, K_CALL, xs, Any, flag)
        inline_row!(p, state, rowof(x), callee)
    end
    add_inlining_edge!(InliningEdgeTracker(inlining), code)
    return true
end
