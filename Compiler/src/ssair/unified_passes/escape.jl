# This file is a part of Julia. License is MIT: https://julialang.org/license

# Escape analysis of a body of `UnifiedIR`. The lattice, the sets of aliases, the state and the cache are those of
# `EscapeAnalysis.jl`, in whose module this file is. Here is what each row does.
#
# The number of a row stands for its value and for the place where something happens: where a comment on `EscapeInfo` says
# "SSA statement number", read "row". The arguments are the parameters of region 1, which are the first rows. So for a result
# `x` and a row `i` ask `x[rowval(i)]`, or `x[Argument(i)]` if it is an argument. That says what this body does with the value.
# Whether others may have the object anyway is another question: see `staysinside`.
#
# The analysis does not know in which order things happen. So it does not matter whether a region is unordered, or which
# iteration of a loop a value is from: a row stands for all the values that it ever has.

using ..Compiler: UnifiedIR, get_ci_mi, ignorelimited, is_mutation_free_argtype, partialorder, widenconditional,
    widenconst_split
using ..Compiler.UnifiedIR: HOLE, K_ANYLOOP, K_BLOCK, K_BOUNDSCHECK, K_CALL, K_CONTINUE, K_COPYAST, K_EXIT, K_EXTOP,
    K_FOREIGNCALL, K_FOREIGNGLOBAL, K_GC_PRESERVE_BEGIN, K_GC_PRESERVE_END, K_GETGLOBAL, K_IF, K_INVOKE, K_LOOPINFO, K_NEW,
    K_NOP, K_OUT, K_PARAM, K_REFINE, K_RETURN, K_SPARAM, K_SPARAM_ISDEFINED, K_SPLATNEW, K_STASH, K_THROW_UNDEF_IF_NOT,
    K_TRY, K_UNREACHABLE, Operand, Operands, UNDEF, auxvalue, binder, columnuses, extent, feed, feeds, isglobal, isliteral,
    isrow, kind, nrows, nsupplied, operands, outowner, outs, params, regionrows, regions, rowof, rowtype, rowval,
    uses, value
using Base: BitVector, falses, isbitstype, last, <=, >=

iridx(x::Operand, estate::EscapeState) = isrow(x) ? rowof(x) : nothing

"What `analyze_escapes` finds out about the rows of a body."
struct RowEscapes
    state::EscapeState
    # Sets of aliases in which there may be an object that others have too, though it does not escape here: what a call
    # returns, say. Asked and changed at the root of the set: see `isforeign`.
    foreign::BitVector
end
getindex(x::RowEscapes, v::Union{Operand,Argument}) = x.state[v]
isforeign(x::RowEscapes, i::Int) = x.foreign[find_root!(x.state.aliasset, i)]

"""
    staysinside(x::RowEscapes, ir::UnifiedIR.IR, i::Int)

Is the object that row `i` gives made here, or an argument, and does this body give it to nobody? `x[rowval(i)]` alone does not
say that of what a call returns or of what is read from an object: it has no escape here, but may be known elsewhere.
(A callee that gets at nothing but its arguments may give back one of them. So who asks for its result has to ask for them too.)
"""
function staysinside(x::RowEscapes, ir::UnifiedIR.IR, i::Int)
    has_no_escape(ignore_argescape(escapeinfo(i, x.state))) || return false
    k = kind(ir.body, i)
    # An object made here may hold what others have, but it is not that itself.
    return !isforeign(x, i) || i <= x.state.nargs || k === K_NEW || k === K_SPLATNEW
end

# The caller has to know too that an argument may now hold what others have. The other analysis does not tell it, so
# what is marked is the good case.
function ArgEscapeCache(x::RowEscapes)
    cache = ArgEscapeCache(x.state)
    for i in 1:x.state.nargs
        info = cache.argescapes[i]
        has_all_escape(info) || isforeign(x, i) ||
            (cache.argescapes[i] = ArgEscapeInfo(info.escape_bits | ARG_HOLDS_NO_OTHERS))
    end
    return cache
end

mutable struct RowAnalysis{GetEscapeCache, Lattice<:AbstractLattice}
    const ir::UnifiedIR.IR
    const escapes::RowEscapes
    const estate::EscapeState # that of `escapes`
    const changes::Changes
    const 𝕃ₒ::Lattice
    const get_escape_cache::GetEscapeCache
    # `param` and `out` rows that are fed something that is not of their type
    const untyped::BitVector
    # rows whose value is used
    const used::BitVector
    # rows inside of an operation whose regions are activations of their own; empty if there is none
    const inner::BitVector
    # did anything change in this round?
    changed::Bool
end

"""
    analyze_escapes(ir::UnifiedIR.IR, 𝕃ₒ, get_escape_cache) -> RowEscapes

Where the values of the body `ir` can get to, from the arguments on, which are the parameters of region 1. All numbers in the
result are rows.
"""
function analyze_escapes(ir::UnifiedIR.IR, 𝕃ₒ::AbstractLattice, get_escape_cache)
    b = ir.body
    n = nrows(b)
    nargs = length(params(b, 1))
    escapes = RowEscapes(EscapeState(nargs, n - nargs), falses(n))
    a = RowAnalysis(ir, escapes, escapes.state, Changes(), 𝕃ₒ, get_escape_cache,
        untypedjoins(ir, 𝕃ₒ), usedrows(ir), innerrows(ir), true)
    caught = caughtrows(ir)
    while a.changed
        a.changed = false
        for i in n:-1:1
            escape_row!(a, i)
            propagate!(a)
        end
        if !isempty(caught)
            escape_exception!(a, caught)
            propagate!(a)
        end
    end
    return escapes
end
function propagate!(a::RowAnalysis)
    isempty(a.changes) && return nothing
    a.changed |= propagate_changes!(a.estate, a.changes)
    empty!(a.changes)
    return nothing
end

# The type of a join is no promise about what comes in from one side. Where it says less than the types of what comes in, it
# is as good as any other type; where it does not, nothing is concluded from it. The type of any other row is a promise: whoever
# writes it there has to know that it holds, also if it was inferred from the type of a join.
function untypedjoins(ir::UnifiedIR.IR, 𝕃ₒ::AbstractLattice)
    b = ir.body
    untyped = falses(nrows(b))
    ⊑ = partialorder(𝕃ₒ)
    found = false
    for f in feeds(b), k in 1:f.count
        x = value(b, f, k)
        x === UNDEF && continue
        T = rowtype(ir, binder(b, f, k))
        T === Any && continue
        S = argextype(x, ir)
        S === T && continue
        if !(widenconditional(ignorelimited(S)) ⊑ widenconditional(ignorelimited(T)))
            untyped[binder(b, f, k)] = found = true
        end
    end
    while found
        found = false
        for f in feeds(b), k in 1:f.count
            x = value(b, f, k)
            isrow(x) && untyped[rowof(x)] && !untyped[binder(b, f, k)] || continue
            rowtype(ir, binder(b, f, k)) === Any && continue
            untyped[binder(b, f, k)] = found = true
        end
    end
    return untyped
end
function usedrows(ir::UnifiedIR.IR)
    used = falses(nrows(ir.body))
    for i in 1:nrows(ir.body)
        for d in uses(ir.body, i)
            used[d] = true
        end
        isempty(ir.columns) || columnuses(d -> (used[d] = true; nothing), ir, i)
    end
    return used
end
function innerrows(ir::UnifiedIR.IR)
    b = ir.body
    inner = falses(0)
    for i in 1:nrows(b)
        kind(b, i) === K_EXTOP || continue
        isempty(inner) && (inner = falses(nrows(b)))
        for j in extent(b, i)
            j == i || (inner[j] = true)
        end
    end
    return inner
end
# The rows from which an exception gets to a handler, for each handler.
function caughtrows(ir::UnifiedIR.IR)
    b = ir.body
    caught = UnitRange{Int}[]
    for i in 1:nrows(b)
        kind(b, i) === K_TRY || continue
        rs = regions(b, i)
        length(rs) == 2 && push!(caught, regionrows(b, first(rs)))
    end
    return caught
end

##########
# values #
##########

valuetype(a::RowAnalysis, x::Operand) = isrow(x) && a.untyped[rowof(x)] ? Any : argextype(x, a.ir)

"""
May `x` be an object that can be told from others that look the same, or lead to one? For all other values it does not matter
where they go. (A `SimpleVector` has no identity, but may hold what has one; it is not free of mutation.)
"""
function mayhold(a::RowAnalysis, x::Operand)
    T = valuetype(a, x)
    return T !== Union{} && !(is_identity_free_argtype(T) && is_mutation_free_argtype(T))
end

function escapes!(a::RowAnalysis, x::Operand, info::EscapeInfo, force::Bool=false)
    isrow(x) && (force || mayhold(a, x)) && push!(a.changes, EscapeChange(rowof(x), info))
    return nothing
end
function liveat!(a::RowAnalysis, x::Operand, i::Int)
    isrow(x) && mayhold(a, x) && push!(a.changes, LivenessChange(rowof(x), i))
    return nothing
end
# Through the bits of a number nobody gets to an object, so it connects nothing; nor does what has no value at all.
function connects(a::RowAnalysis, i::Int)
    T = widenconst_split(valuetype(a, rowval(i)))
    return !(isbitstype(T) || T === Union{})
end
"Rows `i` and `j` may be the same object, or one may be reached through the other, nobody knows how."
function aliasrows!(a::RowAnalysis, i::Int, j::Int)
    connects(a, i) && connects(a, j) || return nothing
    # the change of the sets comes first
    isaliased(i, j, a.estate) || pushfirst!(a.changes, AliasChange(i, j))
    return nothing
end
"The value of row `i` may be `x`."
function mayaliased!(a::RowAnalysis, i::Int, x::Operand)
    if isrow(x)
        aliasrows!(a, i, rowof(x))
    elseif isglobal(x)
        escapes!(a, rowval(i), ⊤)
    elseif isliteral(x) && mayhold(a, x)
        foreign!(a, i)
    end
    return nothing
end

"""
The value of row `i` may be an object that somebody else holds too, or lead to one. That does not make an escape of what this
row is made of, but of all that is stored there: see `isforeign`. And nothing is known of its fields.
(When two sets become one, the root of the new one is marked in the next round.)
"""
function foreign!(a::RowAnalysis, i::Int)
    mayhold(a, rowval(i)) || return nothing
    if !isforeign(a, i)
        a.escapes.foreign[find_root!(a.estate.aliasset, i)] = true
        a.changed = true
    end
    unknownfields!(a, i)
    return nothing
end
function unknownfields!(a::RowAnalysis, i::Int)
    escapeinfo(i, a.estate).AliasInfo === true || escapes!(a, rowval(i), EscapeInfo(NoEscape(), true))
    return nothing
end
isforeign(a::RowAnalysis, i::Int) = isforeign(a.escapes, i)

function escape_conservatively!(a::RowAnalysis, i::Int, xs::Operands, from::Int=1)
    for k in from:length(xs)
        escapes!(a, xs[k], ⊤)
    end
    escapes!(a, rowval(i), ⊤)
    return nothing
end
isnothrow(a::RowAnalysis, i::Int) = has_flag(UnifiedIR.rowflag(a.ir, i), IR_FLAG_NOTHROW)
# Row `i` uses these values and, if it throws, may throw them.
function use!(a::RowAnalysis, i::Int, xs::Operands, from::Int=1, nothrow::Bool=isnothrow(a, i))
    for k in from:length(xs)
        nothrow || escapes!(a, xs[k], ThrownEscape(i))
        liveat!(a, xs[k], i)
    end
    return nothing
end

########
# rows #
########

function escape_row!(a::RowAnalysis, i::Int)
    ir = a.ir
    b = ir.body
    k = kind(b, i)
    # What a column of a package says about a value is not known here.
    isempty(ir.columns) || columnuses(d -> escapes!(a, rowval(d), ⊤, true), ir, i)
    xs = operands(b, i)
    if !isempty(a.inner) && a.inner[i]
        # When and how often such a region runs, and who gets what it returns, only the package knows.
        escape_conservatively!(a, i, xs)
    elseif k === K_EXTOP
        # The same for what the operation itself gets and gives.
        escape_conservatively!(a, i, xs)
        for o in outs(b, i)
            escapes!(a, rowval(o), ⊤)
        end
    elseif k === K_PARAM || k === K_OUT || k === K_BLOCK || k === K_NOP || k === K_UNREACHABLE || k === K_BOUNDSCHECK ||
            k === K_LOOPINFO || k === K_SPARAM || k === K_SPARAM_ISDEFINED ||
            k === K_THROW_UNDEF_IF_NOT # which throws a name
        # nothing: for binders see what feeds them
    elseif k === K_EXIT || k === K_CONTINUE || k === K_ANYLOOP || k === K_STASH
        escape_feed!(a, i)
    elseif k === K_TRY
        # All that the body calls sees the scope.
        escapes!(a, xs[1], ⊤)
        rs = regions(b, i)
        if length(rs) == 2
            escape_feed!(a, i)
            # What is caught may come from everywhere, and `current_exceptions` finds it too.
            r = last(rs)
            for j in 1:nsupplied(b, r)
                escapes!(a, rowval(params(b, r)[j]), ⊤)
            end
        end
    elseif k === K_IF
        # It throws an error that holds what is not a `Bool`.
        widenconst_split(valuetype(a, xs[1])) === Bool || use!(a, i, xs)
    elseif k === K_RETURN
        escapes!(a, xs[1], ReturnEscape(i))
    elseif k === K_REFINE
        mayaliased!(a, i, xs[1])
    elseif k === K_CALL
        escape_call!(a, i, xs)
    elseif k === K_INVOKE
        escape_invoke!(a, i, xs)
    elseif k === K_NEW
        escape_new!(a, i, xs)
        isnothrow(a, i) || use!(a, i, xs)
    elseif k === K_SPLATNEW
        # The fields are those of the tuple, but which row knows them is not looked for.
        storeunknown!(a, i, xs)
        use!(a, i, xs)
    elseif k === K_FOREIGNCALL
        escape_foreigncall!(a, i, xs)
    elseif k === K_FOREIGNGLOBAL
        use!(a, i, xs) # gives a pointer
    elseif k === K_GETGLOBAL
        escapes!(a, rowval(i), ⊤)
    elseif k === K_COPYAST
        # A copy holds the same objects in the end, and others may hold them too.
        mayaliased!(a, i, xs[1])
        foreign!(a, i)
        use!(a, i, xs)
    elseif k === K_GC_PRESERVE_BEGIN
        use!(a, i, xs, 1, true)
    elseif k === K_GC_PRESERVE_END
        # The object has to live from the beginning to here.
        use!(a, i, operands(b, beginningof(b, xs[1])), 1, true)
    else
        # `invoke_modify`, `cfunction`, `new_opaque_closure`, `setglobal`, what only the interpreter runs, and what
        # belongs to packages
        escape_conservatively!(a, i, xs)
    end
    return nothing
end

function escape_feed!(a::RowAnalysis, i::Int)
    b = a.ir.body
    f = feed(b, i)
    f === nothing && return nothing
    for k in 1:f.count
        mayaliased!(a, binder(b, f, k), value(b, f, k)) # nothing for `UNDEF`
    end
    return nothing
end

# Which `gc_preserve_begin` made the token `x`? All ways out of an operation carry the same.
function beginningof(b::UnifiedIR.Body, x::Operand)
    while kind(b, rowof(x)) === K_OUT
        X = outowner(b, rowof(x))
        for f in feeds(b, X)
            if f.region == 0
                x = value(b, f, rowof(x) - f.base)
                break
            end
        end
    end
    return rowof(x)
end

# What is thrown in the body of a `try` with a handler escapes: what the handler calls finds it with `current_exceptions`.
function escape_exception!(a::RowAnalysis, caught::Vector{UnitRange{Int}})
    estate = a.estate
    for i in 1:length(estate.escapes)
        find_root!(estate.aliasset, i) == i || continue
        info = estate.escapes[i]
        info === ⊤ && continue
        iscaught(info.ThrownEscape, caught) && push!(a.changes, EscapeChange(i, ⊤))
    end
    return nothing
end
function iscaught(thrown::BitSet, caught::Vector{UnitRange{Int}})
    thrown === TOP_THROWN_ESCAPE && return true
    for i in thrown, range in caught
        i ∈ range && return true
    end
    return false
end

function escape_invoke!(a::RowAnalysis, i::Int, xs::Operands)
    code = auxvalue(a.ir.body, i)
    cache = a.get_escape_cache(code)
    if cache isa Bool
        cache || return escape_conservatively!(a, i, xs)
        # It has no effect and looks at nothing but its arguments, so it stores them nowhere. But it may throw or return them.
        use!(a, i, xs)
        mayhold(a, rowval(i)) || return nothing
        # Otherwise it returns something new. To get hold of what others have would count as a look at it: see
        # `inaccessiblememonly` in `effects.jl`.
        for x in xs
            if isrow(x)
                aliasrows!(a, i, rowof(x))
            elseif !is_mutation_free_argtype(valuetype(a, x)) # not the callee itself, say
                foreign!(a, i)
            end
        end
        unknownfields!(a, i)
        return nothing
    end
    cache = cache::ArgEscapeCache
    method = (code isa MethodInstance ? code : get_ci_mi(code)).def::Method
    nargs = Int(method.nargs)
    for k in 1:length(xs)
        # The last argument may be a tuple of all that are left.
        info = cache.argescapes[min(k, nargs)]
        escapes!(a, xs[k], from_interprocedural(info, i))
        # The callee may have stored there what others have.
        info.escape_bits & ARG_HOLDS_NO_OTHERS == 0 && isrow(xs[k]) && foreign!(a, rowof(xs[k]))
        # What escapes everywhere may be returned too: the cache does not say it then.
        (has_return_escape(info) || has_all_escape(info)) && mayhold(a, rowval(i)) && mayaliased!(a, i, xs[k])
    end
    for (; aidx, bidx) in cache.argaliases
        for j in argrange(aidx, nargs, xs), k in argrange(bidx, nargs, xs)
            aliasarguments!(a, xs[j], xs[k])
        end
    end
    if method.isva
        # The cache does not say which of them were stored into others.
        for j in nargs:length(xs), k in j+1:length(xs)
            mayhold(a, xs[j]) && mayhold(a, xs[k]) && aliasarguments!(a, xs[j], xs[k])
        end
    end
    foreign!(a, i)
    return nothing
end
argrange(k::Int, nargs::Int, xs::Operands) = k:(k == nargs ? length(xs) : k)
# The callee may have stored one of them into the other.
function aliasarguments!(a::RowAnalysis, x::Operand, y::Operand)
    if isrow(x) && isrow(y)
        aliasrows!(a, rowof(x), rowof(y))
        isforeign(a, rowof(x)) || isforeign(a, rowof(y)) || return nothing
    end
    mayhold(a, x) && mayhold(a, y) || return nothing
    escapes!(a, x, ⊤)
    escapes!(a, y, ⊤)
    return nothing
end

# The descriptor holds the name or a place for it, the types and the convention; the operands are the name, if it is a value,
# the arguments, and what has to stay alive.
function escape_foreigncall!(a::RowAnalysis, i::Int, xs::Operands)
    ex = auxvalue(a.ir.body, i)::Expr
    named = ex.args[1] === HOLE ? 1 : 0
    length(xs) == named && return escape_conservatively!(a, i, xs)
    argtypes = ex.args[3]::SimpleVector
    nothrow = isnothrow(a, i)
    for k in 1:length(xs)
        x = xs[k]
        if named < k <= named + length(argtypes)
            # Only an object that is itself an argument can be kept. A pointer to it does not keep it.
            if !isbitstype(argtypes[k-named])
                escapes!(a, x, ⊤)
            elseif !nothrow
                escapes!(a, x, ThrownEscape(i))
            end
        elseif k <= named && !nothrow
            escapes!(a, x, ThrownEscape(i))
        end
        liveat!(a, x, i)
    end
    foreign!(a, i)
    return nothing
end

function escape_call!(a::RowAnalysis, i::Int, xs::Operands)
    f = singleton_type(valuetype(a, xs[1]))
    if f isa IntrinsicFunction
        if f === Core.Intrinsics.pointerset || f === Core.Intrinsics.atomic_pointerset ||
                f === Core.Intrinsics.atomic_pointerswap || f === Core.Intrinsics.atomic_pointermodify ||
                f === Core.Intrinsics.atomic_pointerreplace || f === Core.Intrinsics.llvmcall
            escape_conservatively!(a, i, xs, 2)
        else
            use!(a, i, xs, 2)
            foreign!(a, i) # `pointerref`
        end
    elseif f === setfield! && length(xs) >= 4
        escape_setfield!(a, i, xs)
    elseif f === getfield && length(xs) >= 3
        escape_getfield!(a, i, xs)
        use!(a, i, xs, 2)
    elseif f === tuple
        escape_new!(a, i, xs)
        use!(a, i, xs, 2)
    elseif f === ifelse && length(xs) == 4
        T = valuetype(a, xs[2])
        T === Const(false) || mayaliased!(a, i, xs[3])
        T === Const(true) || mayaliased!(a, i, xs[4])
        use!(a, i, xs, 2)
    elseif f === typeassert && length(xs) == 3
        mayaliased!(a, i, xs[2])
        use!(a, i, xs, 2)
    elseif f === Core.finalizer && length(xs) >= 3
        # The function is called at any time later on, and so gets to what it holds. The object is no escape here.
        # TODO: `EscapeInfo` does not say that it has a finalizer.
        escapes!(a, xs[2], ⊤)
        use!(a, i, xs, 2)
    elseif f === isa || f === typeof || f === sizeof || f === (===) || f === isdefined || f === Core.donotdelete ||
            f === throw || f === Core.throw_methoderror
        use!(a, i, xs, 2)
    else
        escape_conservatively!(a, i, xs)
    end
    return nothing
end

##########
# fields #
##########

# Row `i` makes an object with the fields `xs[2:end]`.
function escape_new!(a::RowAnalysis, i::Int, xs::Operands)
    mayhold(a, rowval(i)) || return nothing # then its fields do not either
    info = escapeinfo(i, a.estate)
    fields = info.AliasInfo
    if fields === true
        return storeunknown!(a, i, xs)
    elseif fields === false
        n = fieldcount_noerror(widenconst_split(valuetype(a, rowval(i))))
        fields = n === nothing ? Unindexable() : IndexableFields(n)
    else
        fields = copy(fields::Union{IndexableFields,Unindexable})
    end
    if fields isa IndexableFields
        # An alias of another type can have fewer.
        while length(fields.infos) < length(xs) - 1
            push!(fields.infos, AInfo())
        end
    end
    inherited = ignore_aliasinfo(info)
    for k in 2:length(xs)
        storefield!(a, i, xs[k], fields isa IndexableFields ? fields.infos[k-1] : fields.info)
        escapes!(a, xs[k], inherited)
        liveat!(a, xs[k], i)
    end
    escapes!(a, rowval(i), EscapeInfo(info, fields))
    return nothing
end
# What is read from such an object can be any of its fields, and what is stored into that belongs to the field too: so they
# are all the same to us.
function storeunknown!(a::RowAnalysis, i::Int, xs::Operands)
    unknownfields!(a, i)
    for k in 2:length(xs)
        x = xs[k]
        mayhold(a, x) || continue
        if isrow(x)
            aliasrows!(a, i, rowof(x))
            liveat!(a, x, i)
        else
            foreign!(a, i)
        end
    end
    return nothing
end
# Row `i` stores `x` where `info` says who reads.
function storefield!(a::RowAnalysis, i::Int, x::Operand, info::AInfo)
    for u in info
        isa(u, LocalUse) && mayaliased!(a, u.idx, x)
    end
    push!(info, LocalDef(i))
    return nothing
end

"The fields of the object `x`, a copy to change, and the number of the one that `name` says; no number for `Unindexable`."
function fieldsof(a::RowAnalysis, x::Operand, name::Operand)
    fields = escapeinfo(rowof(x), a.estate).AliasInfo
    T = widenconst_split(valuetype(a, x))
    N = valuetype(a, name)
    index = nothing
    n = fieldcount_noerror(T)
    if n !== nothing && isa(T, DataType) && isa(N, Const) && isa(N.val, Union{Int,Symbol})
        index = try_compute_fieldidx(T, N.val)
    end
    if index === nothing
        return isa(fields, IndexableFields) ? merge_to_unindexable(fields) :
            isa(fields, Unindexable) ? copy(fields) : Unindexable(), 0
    elseif isa(fields, Unindexable)
        return copy(fields), 0
    end
    fields = isa(fields, IndexableFields) ? copy(fields) : IndexableFields(n::Int)
    while length(fields.infos) < index
        push!(fields.infos, AInfo())
    end
    return fields, index
end

function escape_getfield!(a::RowAnalysis, i::Int, xs::Operands)
    x = xs[2]
    if !isrow(x) || hasintersect(widenconst_split(valuetype(a, x)), Module)
        escapes!(a, rowval(i), ⊤)
        isrow(x) || return nothing
    end
    info = escapeinfo(rowof(x), a.estate)
    if info.AliasInfo === true
        # The field may be the object itself, for all that is known.
        aliasrows!(a, rowof(x), i)
        return nothing
    end
    fields, index = fieldsof(a, x, xs[3])
    push!(fields isa IndexableFields ? fields.infos[index] : fields.info, LocalUse(i))
    escapes!(a, x, EscapeInfo(info, fields))
    return nothing
end

function escape_setfield!(a::RowAnalysis, i::Int, xs::Operands)
    x, y = xs[2], xs[4]
    if !isrow(x)
        # Everybody sees it. That is recorded even for a value without identity, a `String` say: `EscapeAnalysis` does so too.
        escapes!(a, y, ⊤, true)
    else
        info = escapeinfo(rowof(x), a.estate)
        if info.AliasInfo === true
            mayaliased!(a, rowof(x), y)
        else
            fields, index = fieldsof(a, x, xs[3])
            storefield!(a, i, y, fields isa IndexableFields ? fields.infos[index] : fields.info)
            info = EscapeInfo(info, fields)
            escapes!(a, x, info)
            escapes!(a, y, ignore_aliasinfo(info))
        end
        isforeign(a, rowof(x)) && escapes!(a, y, ⊤, true)
    end
    a.used[i] && mayaliased!(a, i, y) # which it returns
    # The flags do not say whether it throws.
    n = length(xs)
    nothrow = n == 4 ? setfield!_nothrow(a.𝕃ₒ, valuetype(a, x), valuetype(a, xs[3]), valuetype(a, y)) :
        n == 5 && setfield!_nothrow(a.𝕃ₒ, valuetype(a, x), valuetype(a, xs[3]), valuetype(a, y), valuetype(a, xs[5]))
    use!(a, i, xs, 2, nothrow)
    return nothing
end
