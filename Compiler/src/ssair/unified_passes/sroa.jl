# This file is a part of Julia. License is MIT: https://julialang.org/license

# Values that need not be read out of an object: fields of what does not change, comparisons, `ifelse`, `KeyValue`.

# A read is a question to the value that it reads. That value is followed to the rows that make it. If it comes through
# joins, `out`s or parameters of loops, each of them gets a column for the answer; a `Core.ifelse` gets a second one
# behind it. Nothing is added to the plan before all sources have answered.

const FIELD = 0x01     # field number `field`; `UNDEF` if it has no value
const DEFINED = 0x02   # does that field have a value?
const EGAL = 0x03      # `===` with a value of type `with`
const ISA = 0x04       # `isa` such a value
const ISDEFINED = 0x05 # `isdefined(x, name)`, `with` is the type of the name
const KEYVALUE = 0x06  # what a `KeyValue` collection has for the key `with`, an operand
struct Question
    what::UInt8
    field::Int
    with::Any
    Question(what::UInt8, field::Int, @nospecialize(with)) = new(what, field, with)
end

"The answer to a question at a join, for later reads: all that asks the same of the same join gets the same. `NOVALUE`: none."
struct JoinAnswer
    question::Question
    type::Any       # sources that cannot be of this type were left out
    value::Operand
    undef::Bool     # may the field have no value?
    holes::Bool     # is it undefined for some of the sources, because of that or because their type is ruled out?
    next::Int32     # an older one for the same join
end

"The joins of one walk, whose vectors are used again; and the answers of all."
struct JoinWalk
    joins::Vector{Int}      # those that the value comes through: a `param`, an `out`, or an `ifelse`
    from::Vector{Int32}     # for each of them which one of `joins` led to it first, 0 for the first of all
    position::Vector{Int32} # by number: where in `joins` it is, or 0
    given::Vector{Operand}  # for each feeder of each join its answer ...
    inner::Vector{Int32}    # ... or this one of `joins` has it
    values::Vector{Operand} # for each join what stands for the answer behind it
    answers::Vector{JoinAnswer}
    last::Vector{Int32}     # by number: the newest of `answers` for this join
end

mutable struct FieldScan{L<:AbstractLattice}
    const p::Plan
    const lattice::L
    const unordered::Bool   # see `mayfold`: then only what needs no order of effects is done
    walk::Union{Nothing,JoinWalk}
    undef::Bool             # may what was asked last have no value?
    objects::Bool           # is a mutable object made ...
    accessed::Bool          # ... and is one read, written, preserved or finalized?
end

"""
    sroa!(p, state)::Bool

One forward scan, which replaces each value that is known without the object. Returns whether there may be work for
`mutable!`: a `new` of a mutable type, and an access to such an object.
"""
function sroa!(p::Plan, state::PassState)
    b = p.ir.body
    s = FieldScan(p, state.lattice, hasunordered(b), nothing, false, false, false)
    gone = 0 # up to here, an operation that is dropped
    for d in defsfirst(b)
        if isdropped(p, d)
            s.unordered || (gone = max(gone, last(extent(b, d))))
            continue
        end
        d <= gone && !s.unordered && continue
        k = kind(b, d)
        if k === K_CALL
            simplifycall!(s, d)
        elseif k === K_INVOKE
            callee(p, d) === Core.OptimizedGenerics.KeyValue.get && keyvalue!(s, d)
        elseif k === K_NEW
            T = unwrap_unionall(widenconst(rowtype(p, d)))
            isa(T, DataType) && ismutabletype(T) && (s.objects = true)
            growflags!(s, d)
        elseif k === K_FOREIGNCALL
            preserves!(s, d)
        end
    end
    return s.objects && s.accessed
end

"Which function row `d` calls, `nothing` if that is not known."
callee(p::Plan, d::Int) = (x = operand(p, d, 1); isliteral(x) ? literal(p, x) : singletonof(p, x))
"Does row `d` call the builtin `f`? In an unordered body, not if someone may wait for the function."
calls(p::Plan, d::Int, @nospecialize(f)) =
    kind(p, d) === K_CALL && callee(p, d) === f && mayfold(p, operand(p, d, 1))

function simplifycall!(s::FieldScan, d::Int)
    p = s.p
    f = callee(p, d)
    if f === Core.OptimizedGenerics.KeyValue.get
        keyvalue!(s, d)
        return nothing
    end
    (isa(f, Builtin) && !isa(f, IntrinsicFunction) && mayfold(p, operand(p, d, 1))) || return nothing
    if f === getfield
        readfield!(s, d)
    elseif f === (===)
        compare!(s, d, EGAL)
    elseif f === isa
        compare!(s, d, ISA)
    elseif f === typeassert
        assertedtype!(s, d)
    elseif f === Core.ifelse
        foldifelse!(s, d)
    elseif f === isdefined
        noperands(p, d) >= 3 || return nothing
        T = widenconst(argextype(operand(p, d, 2), p))
        name = argument_datatypename(T)
        if name === nothing
            isa(T, Union) && compare!(s, d, ISDEFINED)
        elseif ismutabletypename(name)
            s.accessed = true
        end
    elseif f === setfield! || f === Core.finalizer
        s.accessed = true
    elseif f === Core._svec_ref
        elementofsvec!(s, d)
    elseif f === Core.current_scope
        innerscope!(s, d)
    elseif f === Core._apply_iterate
        tuplestosvecs!(s, d)
    end
    return nothing
end

"The value `x` takes the place of row `d`, which has no effect and does not throw."
function take!(s::FieldScan, d::Int, x::Operand)
    p = s.p
    # The row may know a constant where `x` only has the same type.
    if mayfold(p, rowval(d))
        c = constoperand!(p, rowtype(p, d))
        c === NOVALUE || (x = c)
    end
    forwardvalue!(p, d, x) && drop!(p, d)
    return nothing
end

#############
# questions #
#############

"`Core.ifelse(c, x, y)`: another join, but an ordinary row."
isifelse(p::Plan, d::Int) = kind(p, d) === K_CALL && noperands(p, d) == 4 && calls(p, d, Core.ifelse)
# A handler's parameters are no joins here: `stash` rows feed them.
function isjoin(p::Plan, x::Operand)
    isrow(x) || return false
    d = rowof(x)
    k = kind(p, d)
    isbinder(k) || return isifelse(p, d)
    j, _ = binderjoin(p, d)
    return j != 0 && (k === K_OUT || kind(p.ir.body, owner(p.ir.body, j)) === K_ANYLOOP)
end

"Can `x` not be what the reader got, because that has the type `T`?"
isruledout(p::Plan, x::Operand, @nospecialize(T)) =
    T !== Any && !hasintersect(widenconst(argextype(x, p)), T) && mayfold(p, x)

"""
What makes the value `x`, behind all that has the same answer: any `refine`, an `ifelse` one side of which is ruled out
by the type `T` of the reader, and for a `KeyValue` a `set` of another key. `UNDEF` if no value is possible, `NOVALUE`
if there is no answer.
"""
function behind(s::FieldScan, q::Question, x::Operand, @nospecialize(T))
    p = s.p
    for _ in 1:nnumbers(p) # `refine`s can form a circle in an unordered region
        x = resolve(p, x)
        isrow(x) || return x
        d = rowof(x)
        if kind(p, d) === K_REFINE
            x = operand(p, d, 1)
        elseif !s.unordered && isifelse(p, d)
            y, z = operand(p, d, 3), operand(p, d, 4)
            if isruledout(p, y, T)
                isruledout(p, z, T) && return UNDEF
                x = z
            elseif isruledout(p, z, T)
                x = y
            else
                return x
            end
        elseif q.what === KEYVALUE && isset(p, d)
            same = samekey(s, q.with::Operand, d)
            same === nothing && return NOVALUE
            same && return x
            x = operand(p, d, noperands(p, d) - 2)
        else
            return x
        end
    end
    return NOVALUE
end

"""
    ask!(s, q, x, T, d)::Operand

The answer to the question `q` about `x`, for row `d`, which reads `x` and knows that its type is `T`. `UNDEF` if it is
asked for a field that never has a value, `NOVALUE` if there is no answer. If `s.undef`, it is a value that may only be used
if `DEFINED` says so. May add columns to joins.
"""
function ask!(s::FieldScan, q::Question, x::Operand, @nospecialize(T), d::Int)
    p = s.p
    s.undef = false
    y = behind(s, q, x, T)
    (y === UNDEF || y === NOVALUE) && return NOVALUE
    isjoin(p, y) && return askjoin!(s, q, rowof(y), T, d)
    return answer(s, q, y, x)
end

"The answer of a source: `x` as the reader or a feeder names it, and `y` what stands behind it."
function answer(s::FieldScan, q::Question, y::Operand, x::Operand)
    p = s.p
    if q.what === FIELD
        return fieldof(s, q.field, y, x)
    elseif q.what === DEFINED
        v = fieldof(s, q.field, y, x)
        return v === NOVALUE ? v : literalval!(p, v !== UNDEF)
    elseif q.what === KEYVALUE
        (isrow(y) && isset(p, rowof(y))) || return NOVALUE # `behind` stops there only at the right key
        return operand(p, rowof(y), noperands(p, rowof(y)))
    end
    mayfold(p, x) || return NOVALUE
    result = compared(s, q, argextype(x, p))
    isa(result, Const) || (result = compared(s, q, argextype(y, p)))
    return isa(result, Const) ? literalval!(p, result.val) : NOVALUE
end
compared(s::FieldScan, q::Question, @nospecialize(T)) =
    q.what === EGAL ? egal_tfunc(s.lattice, T, q.with) :
    q.what === ISA ? isa_tfunc(s.lattice, T, q.with) : isdefined_tfunc(s.lattice, T, q.with)

"Field `f` of the object that `y` makes, which does not change."
function fieldof(s::FieldScan, f::Int, y::Operand, x::Operand)
    p = s.p
    if isrow(y)
        d = rowof(y)
        k = kind(p, d)
        if k === K_CALL
            calls(p, d, tuple) && return f < noperands(p, d) ? operand(p, d, 1 + f) : NOVALUE
            v = calls(p, d, getfield) ? captured(s, f, d) : NOVALUE
            v === NOVALUE || return v
        elseif k === K_NEW
            # In an unordered body, one that may throw makes others wait, and so may what gave the type.
            s.unordered && !has_flag(rowflag(p, d), IR_FLAG_NOTHROW) && return NOVALUE
            mayfold(p, operand(p, d, 1)) || return NOVALUE
            T = unwrap_unionall(widenconst_split(rowtype(p, d)))
            (isa(T, DataType) && !isabstracttype(T)) || return NOVALUE
            ismutabletype(T) && !isconst(T, f) && return NOVALUE
            f < noperands(p, d) && return operand(p, d, 1 + f)
            n = datatype_fieldcount(T) # `nothing` for a `Tuple` of any length
            return !s.unordered && n !== nothing && f <= n && isundefref(fieldtype(T, f)) ? UNDEF : NOVALUE
        end
    end
    mayfold(p, x) || return NOVALUE
    T = argextype(y, p)
    isa(T, Const) || return NOVALUE
    object = T.val
    (ismutable(object) || is_relocatable_ptr_field(T, Const(f)) || !isdefined(object, f)) && return NOVALUE
    return constoperand!(p, Const(getfield(object, f)))
end
"""
Does a read throw if `new` got no value for a field of type `T`? A field that is stored in the object and has no
reference in it always has a value. Such a type need not be a `DataType`: it can be `Type{Union{}}`.
"""
function isundefref(@nospecialize T)
    has_free_typevars(T) && return false
    allocatedinline(T) || return true
    return isa(T, DataType) && !datatype_pointerfree(T)
end
"Element `f` of what row `d` reads, if that is `getfield(closure, :captures)`."
function captured(s::FieldScan, f::Int, d::Int)
    p = s.p
    (noperands(p, d) >= 3 && !s.unordered) || return NOVALUE
    name = argextype(operand(p, d, 3), p)
    (isa(name, Const) && name.val === :captures) || return NOVALUE
    x = operand(p, d, 2)
    ⊑(s.lattice, argextype(x, p), Core.OpaqueClosure) || return NOVALUE
    c = definition(p, x)
    (c != 0 && kind(p, c) === K_NEW_OPAQUE_CLOSURE && f <= noperands(p, c) - 5) || return NOVALUE
    return operand(p, c, 5 + f)
end

#########
# joins #
#########

function joinwalk(s::FieldScan)
    w = s.walk
    w === nothing && (w = s.walk = JoinWalk(Int[], Int32[], Int32[], Operand[], Int32[], Operand[], JoinAnswer[], Int32[]))
    for _ in length(w.position)+1:nnumbers(s.p)
        push!(w.position, Int32(0))
        push!(w.last, Int32(0))
    end
    return w
end
function known(w::JoinWalk, q::Question, d::Int, @nospecialize(T))
    a = d <= length(w.last) ? Int(w.last[d]) : 0
    while a != 0
        x = w.answers[a]
        o = x.question
        o.what === q.what && o.field == q.field && o.with === q.with && x.type === T && return a
        a = Int(x.next)
    end
    return 0
end

function remember!(w::JoinWalk, d::Int, q::Question, @nospecialize(T), v::Operand, undef::Bool, holes::Bool)
    push!(w.answers, JoinAnswer(q, T, v, undef, holes, w.last[d]))
    w.last[d] = Int32(length(w.answers))
    return v
end
"Join number `n` of the walk has no answer, so those that led to it have none."
function noanswer!(w::JoinWalk, q::Question, @nospecialize(T), n::Int)
    while n != 0
        remember!(w, w.joins[n], q, T, NOVALUE, false, false)
        n = Int(w.from[n])
    end
    return NOVALUE
end

"The value that `x` and `y` both are, else `NOVALUE`. Often each arm of an `if` on the type of a value hands on that value."
function agreeing(p::Plan, x::Operand, y::Operand)
    for _ in 1:nnumbers(p)
        z = y
        for _ in 1:nnumbers(p)
            issame(p.ir.body, x, z) && return x
            isrefine(p, z) || break
            z = operand(p, rowof(z), 1)
        end
        isrefine(p, x) || break
        x = operand(p, rowof(x), 1)
    end
    return NOVALUE
end
isrefine(p::Plan, x::Operand) = isrow(x) && kind(p, rowof(x)) === K_REFINE

"The row whose place join `d` has: what is visible there was made before anything came through the join."
function joinrow(p::Plan, d::Int)
    if !isbinder(kind(p, d))
        return isadded(p, d) ? Int(p.added[d-nrows(p.ir.body)].place) : d
    end
    j, _ = binderjoin(p, d)
    n = nregions(p.ir.body)
    return owner(p.ir.body, j > n ? j - n : j)
end
joinfeeders(p::Plan, d::Int) = isbinder(kind(p, d)) ? nfeeders(p, binderjoin(p, d)[1]) : 2

# `ask!` for a join. All that comes through it answers, and then the answers go the same way.
function askjoin!(s::FieldScan, q::Question, r::Int, @nospecialize(T), reader::Int)
    p = s.p
    w = joinwalk(s)
    a = known(w, q, r, T)
    if a != 0
        s.undef = w.answers[a].undef
        return w.answers[a].value
    end
    push!(w.joins, r)
    push!(w.from, Int32(0))
    w.position[r] = Int32(1)
    v = askall!(s, w, q, T, reader)
    for d in w.joins
        w.position[d] = Int32(0)
    end
    empty!(w.joins)
    empty!(w.from)
    empty!(w.given)
    empty!(w.inner)
    empty!(w.values)
    return v
end
function askall!(s::FieldScan, w::JoinWalk, q::Question, @nospecialize(T), reader::Int)
    p = s.p
    b = p.ir.body
    compares = !(q.what === FIELD || q.what === KEYVALUE)
    R = compares ? Bool : Union{}
    only = NOVALUE # the answer of all sources ...
    same = true    # ... if it is one
    holes = choices = false
    n = 0
    while n < length(w.joins)
        n += 1
        d = w.joins[n]
        isold = !isadded(p, d)
        ischoice = !isbinder(kind(p, d))
        choices |= ischoice
        if q.what === KEYVALUE && !isa(argextype(q.with::Operand, p), Const)
            # A key made behind the join: what comes through the join was set with the key of an earlier iteration.
            isvisible(p, q.with::Operand, joinrow(p, d)) || return noanswer!(w, q, T, n)
        end
        j, k = ischoice ? (0, 0) : binderjoin(p, d)
        for f in 1:joinfeeders(p, d)
            if ischoice
                x = operand(p, d, 2 + f)
            elseif isdropped(p, feeder(p, j, f))
                x = UNDEF
            else
                x = isold ? resolve(p, value(b, feed(b, feeder(p, j, f))::Feed, k)) : operand(p, d, f)
            end
            v, i = UNDEF, 0
            if x !== UNDEF
                y = isruledout(p, x, T) ? UNDEF : behind(s, q, x, T)
                y === NOVALUE && return noanswer!(w, q, T, n)
                if y === UNDEF
                    holes = true
                elseif isjoin(p, y)
                    a = known(w, q, rowof(y), T)
                    if a != 0
                        v = w.answers[a].value
                        v === NOVALUE && return noanswer!(w, q, T, n)
                        w.answers[a].undef && (s.undef = true)
                        holes |= w.answers[a].holes
                    else
                        i = Int(w.position[rowof(y)])
                        if i == 0
                            push!(w.joins, rowof(y))
                            push!(w.from, Int32(n))
                            i = w.position[rowof(y)] = Int32(length(w.joins))
                        end
                    end
                else
                    v = answer(s, q, y, x)
                    v === NOVALUE && return noanswer!(w, q, T, n)
                    v === UNDEF && (s.undef = holes = true)
                end
                if isrow(y) && isrow(v) && !isempty(p.ir.columns) # what named `y` will name `v`
                    UnifiedIR.columnsallow(p, rowof(y), rowof(v)) || return noanswer!(w, q, T, n)
                end
            end
            push!(w.given, v)
            push!(w.inner, Int32(i))
            (v === UNDEF || i != 0) && continue
            compares || (R = tmerge(s.lattice, R, argextype(v, p)))
            if only === NOVALUE
                only = v
            elseif same
                v = agreeing(p, only, v)
                same = v !== NOVALUE
                same && (only = v)
            end
        end
    end
    only === NOVALUE && return s.undef ? UNDEF : NOVALUE
    # One value for all takes the place of the join only if it was there before all of them. If not, it may be that
    # of this iteration of a loop, and the reader has the one of the last.
    if same && mayreplaceout(p)
        visible = true
        for d in w.joins
            visible = visible && isvisible(p, only, joinrow(p, d))
        end
        if visible
            for d in w.joins
                remember!(w, d, q, T, only, s.undef, holes)
            end
            return only
        end
    end
    # An `ifelse` may stand where one side is not what the reader wants, and no operand of a call may be undefined.
    holes && choices && return noanswer!(w, q, T, 1)
    if !isempty(p.ir.columns)
        # What is new at a join takes the place of that join where another one names it, and the first that of the reader.
        for n in 1:length(w.joins)
            UnifiedIR.columnsallownew(p, n == 1 ? reader : w.joins[n], w.joins[n]) ||
                return n == 1 ? NOVALUE : noanswer!(w, q, T, 1) # another reader may be allowed to name it
        end
    end
    makejoins!(s, w, q, T, R, holes)
    return w.values[1]
end
"Sets `w.values`: for each join what has the answer behind it, a column or a second `ifelse` where that is needed."
function makejoins!(s::FieldScan, w::JoinWalk, q::Question, @nospecialize(T), @nospecialize(R), holes::Bool)
    p = s.p
    agreed!(s, w, R)
    for n in 1:length(w.joins)
        d = w.joins[n]
        v = w.values[n]
        if v !== NOVALUE
            # needs no column
        elseif isbinder(kind(p, d))
            v = joincolumn!(p, binderjoin(p, d)[1], R)
        else
            xs = (operand(p, d, 1), operand(p, d, 2), UNDEF, UNDEF)
            v = isadded(p, d) ? insertrow!(p, joinrow(p, d), K_CALL, xs, R, rowflag(p, d)) :
                insertafter!(p, d, K_CALL, xs, R, rowflag(p, d))
        end
        w.position[d] = w.values[n] === NOVALUE ? Int32(1) : Int32(0) # is it new?
        w.values[n] = v
        remember!(w, d, q, T, v, s.undef, holes)
    end
    at = 0
    for n in 1:length(w.joins)
        d = w.joins[n]
        c = w.values[n]
        for f in 1:joinfeeders(p, d)
            at += 1
            w.position[d] == 1 || continue
            i = Int(w.inner[at])
            v = i == 0 ? w.given[at] : w.values[i]
            v === UNDEF && continue
            isbinder(kind(p, d)) ? setfeed!(p, c, f, v) : setoperand!(p, rowof(c), 2 + f, v)
        end
    end
    return nothing
end
"""
Sets `w.values`: for each join the one value that all its feeders have, if that is visible there, else `NOVALUE`. Joins
that others lead to stand behind those, so this goes backwards; what goes round in a loop has no such value.
"""
function agreed!(s::FieldScan, w::JoinWalk, @nospecialize(R))
    p = s.p
    for _ in w.joins
        push!(w.values, NOVALUE)
    end
    mayreplaceout(p) || return nothing
    last = length(w.given)
    for n in length(w.joins):-1:1
        d = w.joins[n]
        first = last - joinfeeders(p, d) + 1
        only = NOVALUE
        for at in first:last
            i = Int(w.inner[at])
            v = i == 0 ? w.given[at] : w.values[i]
            v === UNDEF && continue
            only = v === NOVALUE || only === NOVALUE ? v : agreeing(p, only, v)
            only === NOVALUE && break
        end
        last = first - 1
        if only !== NOVALUE && isvisible(p, only, joinrow(p, d)) && ⊑(s.lattice, argextype(only, p), R) &&
           (isempty(p.ir.columns) || !isrow(only) || UnifiedIR.columnsallow(p, d, rowof(only)))
            w.values[n] = only
        end
    end
    return nothing
end

##########
# fields #
##########

function readfield!(s::FieldScan, d::Int)
    p = s.p
    n = noperands(p, d)
    # With five operands, the fourth is the order. That form comes only from calls that name one, for atomic fields.
    3 <= n <= 4 || return nothing
    x = operand(p, d, 2)
    T = widenconst(argextype(x, p))
    name = argument_datatypename(T)
    name === nothing && return nothing
    name.atomicfields == C_NULL || return nothing
    if n == 4 # the order, or whether bounds are checked
        order = argextype(operand(p, d, 4), p)
        widenconst(order) === Bool || (isa(order, Const) && order.val === :not_atomic) || return nothing
        mayfold(p, operand(p, d, 4)) || return nothing
    end
    if ismutabletypename(name)
        s.accessed = true
        return nothing
    end
    mayfold(p, operand(p, d, 3)) || return nothing
    f = argextype(operand(p, d, 3), p)
    (isa(f, Const) && isa(f.val, Union{Int,Symbol})) || return nothing
    f = try_compute_fieldidx(T, f.val)
    f === nothing && return nothing
    v = ask!(s, Question(FIELD, f, nothing), x, T, d)
    if v === NOVALUE
        return nothing
    elseif v === UNDEF
        checkdefined!(s, d, literalval!(p, false))
        cutafter!(p, d)
    elseif s.undef
        isempty(p.ir.columns) || !isrow(v) || UnifiedIR.columnsallow(p, d, rowof(v)) || return nothing
        isdef = ask!(s, Question(DEFINED, f, nothing), x, T, d)
        isdef === NOVALUE && return nothing
        forwardvalue!(p, d, v; after=true) || return nothing
        checkdefined!(s, d, isdef)
    else
        take!(s, d, v)
    end
    return nothing
end
# The read of a field in row `d` becomes what is left of it: it throws if the field has no value.
function checkdefined!(s::FieldScan, d::Int, isdef::Operand)
    p = s.p
    replacerow!(p, d, K_THROW_UNDEF_IF_NOT, (isdef,), literal!(p, Symbol("##getfield##")))
    settype!(p, d, Nothing)
    setflag!(p, d, IR_FLAG_EFFECT_FREE | IR_FLAG_CONSISTENT | IR_FLAG_NOUB)
    return nothing
end

###############
# comparisons #
###############

"""
`===`, `isa` or `isdefined` of a value of a `Union` type that is known for each source of the value. This helps code
generation, for which such a comparison is expensive, above all in the iteration protocol: `iterate(x) === nothing`.
"""
function compare!(s::FieldScan, d::Int, what::UInt8)
    p = s.p
    noperands(p, d) == 3 || return nothing
    x, y = operand(p, d, 2), operand(p, d, 3)
    X, Y = argextype(x, p), argextype(y, p)
    if what === EGAL
        result = egal_tfunc(s.lattice, X, Y)
        if isa(result, Const)
            mayfold(p, x) && mayfold(p, y) && take!(s, d, literalval!(p, result.val))
            return nothing
        end
        if isa(X, Const)
            x, y, X, Y = y, x, Y, X
        end
        isa(Y, Const) || return nothing
    elseif what === ISA
        isa_nothrow(s.lattice, X, Y) || return nothing # the call must stay to throw
    else
        isa(Y, Const) || return nothing
    end
    T = widenconst(X)
    (isa(T, Union) && mayfold(p, y)) || return nothing
    v = ask!(s, Question(what, 0, Y), x, T, d)
    v === NOVALUE || take!(s, d, v)
    return nothing
end

function foldifelse!(s::FieldScan, d::Int)
    p = s.p
    noperands(p, d) == 4 || return nothing
    c = operand(p, d, 2)
    C = argextype(c, p)
    mayfold(p, c) || return nothing
    if isa(C, Const)
        isa(C.val, Bool) && take!(s, d, operand(p, d, C.val ? 3 : 4))
    elseif ⊑(s.lattice, C, Bool) && issame(p.ir.body, operand(p, d, 3), operand(p, d, 4))
        take!(s, d, operand(p, d, 3))
    end
    return nothing
end

"The uses of `typeassert(x, T)` name `x` with the better type, so that the call can go if it does not throw."
function assertedtype!(s::FieldScan, d::Int)
    p = s.p
    (noperands(p, d) == 3 && rowtype(p, d) !== Union{}) || return nothing
    if s.unordered
        # Who uses the result waits for the check.
        (has_flag(rowflag(p, d), IR_FLAG_NOTHROW) && mayfold(p, operand(p, d, 3))) || return nothing
    end
    forwardvalue!(p, d, operand(p, d, 2); after=true)
    return nothing
end

#########################
# what `KeyValue` holds #
#########################

"Does row `d` call `KeyValue.set` with a collection, a key and a value, its last operands?"
isset(p::Plan, d::Int) = (kind(p, d) === K_INVOKE || kind(p, d) === K_CALL) && 4 <= noperands(p, d) <= 5 &&
    callee(p, d) === Core.OptimizedGenerics.KeyValue.set
"Does row `d`, a `set`, set the key `key`? `nothing` if that is not known."
function samekey(s::FieldScan, key::Operand, d::Int)
    p = s.p
    k = operand(p, d, noperands(p, d) - 1)
    issame(p.ir.body, k, resolve(p, key)) && return true
    result = egal_tfunc(s.lattice, argextype(key, p), argextype(k, p))
    return isa(result, Const) ? result.val::Bool : nothing
end

"`KeyValue.get(collection, key)` of a key that was set becomes `Some(value)`."
function keyvalue!(s::FieldScan, d::Int)
    p = s.p
    (noperands(p, d) == 3 && !s.unordered) || return nothing
    # `Some{V}`, if the type of the call is `Union{Nothing,Some{V}}`
    T = typesubtract(widenconst(rowtype(p, d)), Nothing, 0)
    (isconcretetype(T) && fieldcount(T) == 1) || return nothing
    v = ask!(s, Question(KEYVALUE, 0, operand(p, d, 3)), operand(p, d, 2), Any, d)
    v === NOVALUE && return nothing
    ⊑(s.lattice, argextype(v, p), fieldtype(T, 1)) || return nothing
    replacerow!(p, d, K_NEW, (literalval!(p, T), v))
    settype!(p, d, T)
    setinfo!(p, d, nothing)
    setflag!(p, d, rowflag(p, d) | IR_FLAG_REFINED)
    growflags!(s, d)
    return nothing
end

##############
# small ones #
##############

"The operands of a `new` may say more now than when its flags were found."
function growflags!(s::FieldScan, d::Int)
    p = s.p
    flag = rowflag(p, d)
    has_flag(flag, IR_FLAGS_REMOVABLE) || setflag!(p, d, flag | effectflags(s.lattice, p, d))
    return nothing
end

"`Core._svec_ref(v, i)`, of which the inliner makes many for static parameters."
function elementofsvec!(s::FieldScan, d::Int)
    p = s.p
    noperands(p, d) == 3 || return nothing
    i = argextype(operand(p, d, 3), p)
    (isa(i, Const) && isa(i.val, Int) && mayfold(p, operand(p, d, 3))) || return nothing
    i = i.val::Int
    i >= 1 || return nothing
    x = operand(p, d, 2)
    if isliteral(x)
        v = literal(p, x)
        isa(v, SimpleVector) && i <= length(v) && take!(s, d, literalval!(p, v[i]))
        return nothing
    end
    c = definition(p, x)
    c == 0 && return nothing
    if calls(p, c, Core.svec)
        i < noperands(p, c) && take!(s, d, operand(p, c, 1 + i))
    elseif i == 1 && !s.unordered && calls(p, c, Core._compute_sparams)
        firstsparam!(s, d, c)
    end
    return nothing
end
"""
Row `d` reads the first static parameter that `Core._compute_sparams(method, f, args...)` in row `c` finds. If only one parameter
of the method names it, as in `f(::Foo{T}) where T`, and the type of that argument is made by `Core.apply_type(Foo, x)`, then it is
`x`, or the parameter of that type if `x` may be a type: `Val{x}` can be a type that there was already, whose parameter is only
equal to `x`.
"""
function firstsparam!(s::FieldScan, d::Int, c::Int)
    p = s.p
    noperands(p, c) >= 3 || return nothing
    m = argextype(operand(p, c, 2), p)
    isa(m, Const) || return nothing
    m = m.val
    isa(m, Method) || return nothing
    sig = m.sig
    isa(sig, UnionAll) || return nothing
    var = sig.var
    sig = sig.body
    (isa(sig, DataType) && sig.name === Tuple.name) || return nothing
    q = 0
    for i in 1:length(sig.parameters)
        has_typevar(sig.parameters[i], var) || continue
        q == 0 || return nothing
        q = i
    end
    (q != 0 && 2 + q <= noperands(p, c)) || return nothing
    T = sig.parameters[q]
    made = operand(p, c, 2 + q) # the type
    t = definition(p, made)
    t == 0 && return nothing
    if kind(p, t) === K_NEW
        made = operand(p, t, 1)
        t = definition(p, made)
        t == 0 && return nothing
    else
        isType(T) || return nothing
        T = type_parameter(T)
    end
    (calls(p, t, Core.apply_type) && noperands(p, t) == 3) || return nothing
    C = argextype(operand(p, t, 2), p)
    isa(C, Const) || return nothing
    C = C.val
    isa(C, UnionAll) || return nothing
    inbound = false # does a parameter that is missing in `T` depend on `var`?
    while isa(T, UnionAll)
        inbound |= has_typevar(T.var.lb, var) || has_typevar(T.var.ub, var)
        T = T.body
    end
    body = unwrap_unionall(C)
    (isa(T, DataType) && isa(body, DataType) && body.name === T.name) || return nothing
    length(body.parameters) == length(T.parameters) || return nothing
    for i in 1:length(T.parameters)
        body.parameters[i] === C.var && T.parameters[i] === var || continue
        x = operand(p, t, 3)
        # What is no type is the same object in the new type.
        hasintersect(widenconst(argextype(x, p)), Type) || return take!(s, d, x)
        # `var` can be yet another equal type if it has a lower bound, or stands in a second place. The bound of a missing parameter
        # is no such place if the new type has the same bound, because it is made from the name itself, as in `Hermitian{x}`.
        (var.lb === Union{} && (!inbound || C === body.name.wrapper)) || return nothing
        for j in 1:length(T.parameters)
            j != i && has_typevar(T.parameters[j], var) && return nothing
        end
        # Has the new type a `UnionAll` for each missing parameter? In the type that the name stands for, each is itself one of the
        # parameters. Others can lose one: `(Tuple{S,Union{S,B}} where B) where S` with `S = Any` is a `DataType`.
        isa(C.body, DataType) || C === body.name.wrapper || return nothing
        C = C.body
        while isa(C, UnionAll)
            made = insertread!(s, d, made, UnionAll, :body, Any)
            C = C.body
        end
        made = insertread!(s, d, made, DataType, :parameters, SimpleVector)
        replacerow!(p, d, K_CALL, (literalval!(p, Core._svec_ref), made, literalval!(p, i)))
        return nothing
    end
    return nothing
end
"A new row before row `d` that reads the field `name`, of type `S`, of `x`, which is a `T`. It always has a value."
function insertread!(s::FieldScan, d::Int, x::Operand, @nospecialize(T), name::Symbol, @nospecialize(S))
    x = insertrow!(s.p, d, K_REFINE, (x,), T, FLAGS_VALUE)
    x = insertcall!(s, d, (literalval!(s.p, getfield), x, literalval!(s.p, name)), S)
    setflag!(s.p, rowof(x), rowflag(s.p, rowof(x)) | IR_FLAGS_REMOVABLE)
    return x
end

"`Core.current_scope()` in the body of a `try` that sets one."
function innerscope!(s::FieldScan, d::Int)
    p = s.p
    noperands(p, d) == 1 || return nothing
    b = p.ir.body
    r = regionof(b, d)
    while r != 1
        X = owner(b, r)
        k = kind(b, X)
        isactivation(k) && return nothing
        # The handler has the scope around the `try`.
        if k === K_TRY && r == first(regions(b, X)) && operand(p, X, 1) !== UNDEF
            take!(s, d, operand(p, X, 1))
            return nothing
        end
        r = regionof(b, X)
    end
    return nothing
end

"""
`Core._apply_iterate(iterate, f, args...)`: tuples among `args` become a `Core.svec`, which is what code generation wants, and
which does not need the tuple.
"""
function tuplestosvecs!(s::FieldScan, d::Int)
    p = s.p
    for q in 4:noperands(p, d)
        x = operand(p, d, q)
        T = widenconst(argextype(x, p))
        (isa(T, DataType) && T.name === Tuple.name) || continue
        xs = Operand[literalval!(p, Core.svec)]
        c = definition(p, x)
        if c != 0 && calls(p, c, tuple) && columnsallowparts(p, c)
            for i in 2:noperands(p, c)
                push!(xs, operand(p, c, i))
            end
        else
            n = length(T.parameters)
            (n > 0 && !isvarargtype(T.parameters[n])) || continue
            for i in 1:n
                push!(xs, insertcall!(s, d, (literalval!(p, getfield), x, literalval!(p, i)), T.parameters[i]))
            end
        end
        setoperand!(p, d, q, insertcall!(s, d, xs, SimpleVector))
    end
    return nothing
end
function insertcall!(s::FieldScan, d::Int, xs, @nospecialize(T))
    x = insertrow!(s.p, d, K_CALL, xs, T)
    setflag!(s.p, rowof(x), effectflags(s.lattice, s.p, rowof(x)))
    return x
end

"""
What a `foreigncall` keeps alive: not a tuple or an object that does not change, but the values in it that may hold
references. If there are none, the call stays as it is.
"""
function preserves!(s::FieldScan, d::Int)
    p = s.p
    ex = auxvalue(p, d)::Expr
    n = noperands(p, d)
    args = countholes(ex) + length(ex.args[3]::SimpleVector)
    changed = false
    for q in args+1:n
        c = definition(p, operand(p, d, q))
        c == 0 && continue
        if kind(p, c) === K_NEW
            T = unwrap_unionall(widenconst(rowtype(p, c)))
            isa(T, DataType) && ismutabletype(T) && (s.accessed = true)
        end
        changed = changed || iswrapper(s, c) && any(i -> iskept(p, operand(p, c, i)), 2:noperands(p, c))
    end
    changed || return nothing
    xs = Operand[]
    for q in 1:n
        x = operand(p, d, q)
        c = q > args ? definition(p, x) : 0
        if c != 0 && iswrapper(s, c)
            for i in 2:noperands(p, c)
                y = operand(p, c, i)
                iskept(p, y) && push!(xs, y)
            end
        else
            push!(xs, x)
        end
    end
    replacerow!(p, d, K_FOREIGNCALL, xs, aux(p, d))
    return nothing
end
"May who names row `c` name instead what `c` is made of? That is for the extra columns to say."
function columnsallowparts(p::Plan, c::Int)
    isempty(p.ir.columns) && return true
    for i in 2:noperands(p, c)
        x = operand(p, c, i)
        isrow(x) && !UnifiedIR.columnsallow(p, c, rowof(x)) && return false
    end
    return true
end
iskept(p::Plan, x::Operand) = !isbitstype(widenconst(argextype(x, p))) || !mayfold(p, x)
# Does row `c` make an object of its operands from the second on, that does not change?
function iswrapper(s::FieldScan, c::Int)
    p = s.p
    columnsallowparts(p, c) || return false
    calls(p, c, tuple) && return true
    kind(p, c) === K_NEW || return false
    s.unordered && !has_flag(rowflag(p, c), IR_FLAG_NOTHROW) && return false
    mayfold(p, operand(p, c, 1)) || return false
    T = unwrap_unionall(widenconst(rowtype(p, c)))
    return isa(T, DataType) && !ismutabletype(T)
end
