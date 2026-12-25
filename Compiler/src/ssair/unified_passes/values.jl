# This file is a part of Julia. License is MIT: https://julialang.org/license

# What more than one pass on `UnifiedIR` asks: what is this value, what does this row do, may
# this value take the place of that one. A pass gets a `Plan` and a `PassState`. It reads the
# body through the plan, so it sees what earlier passes with the same plan have changed.

using .UnifiedIR: AUX_LITERAL, BOUNDSCHECK_INHERITED, BOUNDSCHECK_OFF, BOUNDSCHECK_ON, Body, Builder, FLAGS_VALUE, Feed,
    HOLE, K_ALIASSCOPE_BEGIN, K_ALIASSCOPE_END, K_ANYLOOP, K_BLOCK, K_BOUNDSCHECK, K_CALL, K_CFUNCTION, K_CONTINUE,
    K_COPYAST, K_COVERAGE, K_EXIT, K_EXPR, K_EXT, K_EXTOP, K_FOREIGNCALL, K_FOREIGNGLOBAL, K_GC_PRESERVE_BEGIN,
    K_GC_PRESERVE_END, K_GETGLOBAL, K_IF, K_INVOKE, K_INVOKE_MODIFY, K_LATESTWORLD, K_LOOPINFO, K_NEW,
    K_NEW_OPAQUE_CLOSURE, K_NOP, K_OUT, K_PARAM, K_REFINE, K_RETURN, K_SETGLOBAL, K_SPARAM, K_SPARAM_ISDEFINED, K_SPLATNEW,
    K_STASH, K_THROW_UNDEF_IF_NOT, K_TRY, K_UNREACHABLE, Kind, NOVALUE, Operand, Operands, Plan, Rewrite, UNDEF, activation,
    aux, auxkind, auxvalue, binder, binderjoin, callback!, canreplace, close!, columnfeed, columnuses, copyrow!, countholes,
    cut!, cutafter!, defsfirst, deleterow!, drophandler!, drop!, emit!, extent, feed, feeder, feeds, forward!, globalval!,
    hasunordered, hasvalue, insertafter!, insertrow!, insertstash!, isactivation, isadded, isbefore, isbinder,
    isdeletable, isdropped, isglobal, isliteral, isloop, isoperation, ispositional, isreplaceable, isrow, issame,
    issparam, isvisible, joincolumn!, joinof, kind, literal, literal!, literalval!, location, nfeeders, nnumbers, noperands,
    nregions, nrows, nsupplied, open!, operand, operand!, operands, operation!, outjoin, outowner, outs, owner, paramjoin,
    params, putregion!, rebuild, regionnumber, regionof, regionrows, regions, replacerow!, replacewith!, resolve, row!,
    rowflag, rowinfo, rowof, rows, rowtype, rowval, setfeed!, setflag!, setinfo!, setoperand!, settype!, sparamof,
    sparamval, splicebody!, stashedvalue, stashesof, target, targetregion, terminator, uses, value
# These have another meaning in `Compiler`: write `UnifiedIR.isterminator(k)`, `UnifiedIR.isunordered(b, r)`,
# `UnifiedIR.parent(b, r)`, `UnifiedIR.finish!(b)`.

"""
    PassState(lattice, inlining=nothing, opt=nothing, propagate_inbounds=false)

What a pass knows besides the body.

- `lattice`: that of the caller. A pass uses no other one.
- `inlining`: the interpreter, the edges to add to, and the code of the running cycle; `nothing` if a package runs
  SROA or dead code alone. Then nothing is inlined, finalizers neither.
- `opt`: only for the globals, which narrow the worlds of `opt.src`
- `propagate_inbounds`: of the function that is optimized
- `todo`: the calls to inline, see `inline_row!`
"""
struct PassState{L<:AbstractLattice,I<:Union{Nothing,InliningState},O<:Union{Nothing,OptimizationState}}
    lattice::L
    inlining::I
    opt::O
    propagate_inbounds::Bool
    todo::Vector{Pair{Int,Any}}
end
PassState(lattice::AbstractLattice, inlining=nothing, opt=nothing, propagate_inbounds::Bool=false) =
    PassState(lattice, inlining, opt, propagate_inbounds, Pair{Int,Any}[])
function PassState(opt::OptimizationState)
    inlining = InliningState(opt.inlining.edges, opt.inlining.interp, opt.inlining.opt_cache, true)
    return PassState(optimizer_lattice(inlining.interp), inlining, opt, opt.src.propagate_inbounds)
end

struct NarrowerIn{L<:AbstractLattice}
    lattice::L
end
(x::NarrowerIn)(@nospecialize(S), @nospecialize(T)) = ⊑(x.lattice, S, T)
"The plan of a pass: with the order of its lattice."
UnifiedIR.Plan(ir::UnifiedIR.IR, state::PassState) = Plan(ir; le=NarrowerIn(state.lattice))

#########
# types #
#########

"""
    argextype(x::Operand, p::Plan)
    argextype(x::Operand, ir::UnifiedIR.IR)

The type of a value, a lattice element: of what now stands for `x`, which may be a row that the plan adds. A stored
body has widened types: ask `singleton_type` of it, not `isa(T, Const)`, for which function a callee is.
`Union{}` for `UNDEF`.
"""
argextype(x::Operand, p::Plan) = (x = resolve(p, x); isrow(x) ? rowtype(p, rowof(x)) : valuetype(x, p.ir))
argextype(x::Operand, ir::UnifiedIR.IR) = isrow(x) ? rowtype(ir, rowof(x)) : valuetype(x, ir)
function valuetype(x::Operand, ir::UnifiedIR.IR)
    if isliteral(x)
        return Const(literal(ir.body, x))
    elseif isglobal(x)
        g = literal(ir.body, x)
        return partition_rt(g isa GlobalRef ? leafpartition(g, ir) : g::Core.BindingPartition)
    elseif issparam(x)
        return (ir.sptypes::Vector{VarState})[sparamof(x)].typ
    end
    @assert x === UNDEF "not a value"
    return Union{}
end
# As `globalref_leaf_partition`: inference has made sure that all worlds of the body agree.
function leafpartition(g::GlobalRef, ir::UnifiedIR.IR)
    worlds = ir.valid_worlds
    world = worlds isa WorldRange ? max_world(worlds) : worlds isa UnitRange{UInt} ? last(worlds) : get_world_counter()
    binding = convert(Core.Binding, g)
    return walk_to_leaf_partition(binding, lookup_binding_partition(world, binding), world)[2]
end

"The only value that `x` can have, or `nothing` if that is not known (or if it is `nothing`): which function, module, name."
singletonof(p::Plan, x::Operand) = singleton_type(argextype(x, p))
"Is row `d` a `call` of `f`, which is not `nothing`?"
iscallto(p::Plan, d::Int, @nospecialize(f)) = kind(p, d) === K_CALL && singletonof(p, operands(p, d)[1]) === f

"The call info of row `d`: a row without any has `NoCallInfo()`, for which the tables hold `nothing`."
callinfo(p::Plan, d::Int) = (info = rowinfo(p, d); info === nothing ? NoCallInfo() : info::CallInfo)

"""
    definition(p, x)::Int

The row that makes the value `x`, behind any `refine`: one of the body, one that the plan adds, or a `param` or `out`.
0 if `x` is not a row. Read it with `kind(p, d)`, `operand(p, d, k)` and so on.
"""
function definition(p::Plan, x::Operand)
    x = resolve(p, x)
    # In an unordered region a `refine` may lead back to itself.
    for _ in 1:nnumbers(p)
        isrow(x) || return 0
        d = rowof(x)
        kind(p, d) === K_REFINE || return d
        x = operand(p, d, 1)
    end
    return 0
end

# Inference may have narrowed a field read further than the type `val_t` of the value `val`
# that SROA forwards to it, e.g. after an `isa` check on the field. Return the `PiNode` that
# keeps that type to replace the read with, and the type of the `PiNode`, or `nothing` if
# `val` itself can replace the read.
function narrow_forwarded_value(@nospecialize(val), @nospecialize(val_t), @nospecialize(read_t))
    val_wt, read_wt = widenconst_split(val_t), widenconst_split(read_t)
    val_wt <: read_wt && return nothing
    read_wt <: val_wt && return Pair{PiNode,Any}(PiNode(val, read_t), read_t)
    # Neither type contains the other: keep what both say.
    meet_t = typeintersect(val_wt, read_wt)
    meet_t === Union{} && return nothing # the read is unreachable
    return Pair{PiNode,Any}(PiNode(val, meet_t), meet_t)
end

"`x` as an operand, if the type `T` says what it is and it may stand in the code. Otherwise `NOVALUE`."
constoperand!(p::Plan, @nospecialize(T)) =
    isa(T, Const) && is_inlineable_constant(T.val) ? literalval!(p, T.val) : NOVALUE

##########
# values #
##########

"""
    forwardvalue!(p, d, x; after=false)::Bool

The uses of row `d` name `x`, and still know what the type of `d` says: where that is more than what the type of `x`
says, there is a `refine`. It stands before row `d`, or behind it if `after`: for a row that becomes the check which `x`
needs. `false`, and nothing happens, if `forward!` would say so. Not for a `param` or `out` row, whose type is no
promise: use `forward!` there. As `forward!`, it does not drop `d`.
"""
function forwardvalue!(p::Plan, d::Int, x::Operand; after::Bool=false)
    x = resolve(p, x)
    if isrow(x)
        rowof(x) == d && return false
        isempty(p.ir.columns) || UnifiedIR.columnsallow(p, d, rowof(x)) || return false
    end
    narrowed = isliteral(x) ? nothing : narrow_forwarded_value(nothing, argextype(x, p), rowtype(p, d))
    if narrowed !== nothing
        @assert !isadded(p, d) "make the row with the better type"
        T = narrowed.second
        x = after ? insertafter!(p, d, K_REFINE, (x,), T, FLAGS_VALUE) : insertrow!(p, d, K_REFINE, (x,), T, FLAGS_VALUE)
    end
    return forward!(p, d, x)
end

"""
    mayfold(p, x)::Bool

May a pass put a constant, or another value that does not come from `x`, in the place of what is computed from `x`?
Not if there are unordered regions and `x` is a row: someone may wait for it (rule 3 of the order of effects, in its
cheap form: only literals fold). Ask it of every operand on which the result depends, before folding by type or by `===`,
before one side of an `if` or `ifelse` goes, and before a source of type `Union{}` is left out of a join. Looking
through a `refine`, or reading a field of a `tuple` or `new`, is no folding.
"""
mayfold(p::Plan, x::Operand) = !hasunordered(p.ir.body) || !isrow(resolve(p, x))
"May an `out` row go because all that feed it give the same value? The same rule."
mayreplaceout(p::Plan) = !hasunordered(p.ir.body)

"May row `d` go if nothing uses it? (For an operation: never by this alone.)"
isremovable(p::Plan, d::Int) =
    isdeletable(kind(p, d)) && has_flag(rowflag(p, d), IR_FLAGS_REMOVABLE) && rowtype(p, d) !== Union{}

#########
# flags #
#########

"""
    effectflags(𝕃, p::Plan, d)::UInt32
    effectflags(𝕃, ir::UnifiedIR.IR, i)::UInt32

The flags for row `d` as its kind, operands and type are now: `recompute_effects_flags` for a row. For a row that a pass
makes or changes. Those of a row that is there already only grow: `setflag!(p, d, rowflag(p, d) | effectflags(𝕃, p, d))`.
In a callback, the second form serves for a row of the new body, `w.b.ir`.
"""
function effectflags(𝕃::AbstractLattice, p::Plan, d::Int)
    (consistent, removable, nothrow) = roweffects(𝕃, p, d)
    flag = IR_FLAG_NULL
    consistent && (flag |= IR_FLAG_CONSISTENT)
    if removable
        flag |= IR_FLAGS_REMOVABLE
    elseif nothrow
        flag |= IR_FLAG_NOTHROW
    end
    k = kind(p, d)
    if !(k === K_CALL || k === K_INVOKE || k === K_FOREIGNCALL || k === K_FOREIGNGLOBAL)
        flag |= IR_FLAG_NOUB
    end
    return flag
end
effectflags(𝕃::AbstractLattice, ir::UnifiedIR.IR, i::Int) = effectflags(𝕃, Plan(ir), i)

# `stmt_effect_flags` for a row: `(consistent, removable, nothrow)`.
function roweffects(𝕃::AbstractLattice, p::Plan, d::Int)
    k = kind(p, d)
    if k === K_CALL
        xs = operands(p, d)
        f = singletonof(p, xs[1])
        # What is not a builtin needs the effects of the callee: the inliner has them.
        (isa(f, Builtin) && f !== Intrinsics.llvmcall && f !== Core._apply_iterate) || return (false, false, false)
        argtypes = Any[argextype(xs[q], p) for q in 2:length(xs)]
        effects = builtin_effects(𝕃, f, argtypes, rowtype(p, d))
        nothrow = is_nothrow(effects)
        return (is_consistent(effects), is_effect_free(effects) & nothrow & is_terminates(effects), nothrow)
    elseif k === K_NEW
        return neweffects(𝕃, p, d)
    elseif k === K_NEW_OPAQUE_CLOSURE
        return closureeffects(p, d)
    elseif k === K_SPARAM
        nothrow = !(p.ir.sptypes::Vector{VarState})[aux(p, d)].undef
        return (true, nothrow, nothrow)
    elseif k === K_GETGLOBAL
        g = auxvalue(p, d)
        isa(g, Core.BindingPartition) || return (false, false, false)
        (; effects) = abstract_eval_partition_load(partition_owner(g), g, false)
        return (is_consistent(effects), is_removable_if_unused(effects), is_nothrow(effects))
    elseif k === K_IF
        return (true, false, ⊑(𝕃, argextype(operands(p, d)[1], p), Bool))
    elseif k === K_REFINE || isbinder(k) || k === K_STASH || k === K_NOP
        return (true, true, true)
    elseif isoperation(k) && !isactivation(k) || UnifiedIR.isterminator(k)
        return (true, false, true)
    elseif k === K_BOUNDSCHECK || k === K_SPARAM_ISDEFINED || k === K_COPYAST
        return (false, true, true)
    end
    return (false, false, false)
end

"""
If `x` is made by `Core.apply_type` of a constant type constructor: the row of that call, the body of the type
constructor, and its variables. See `apply_type_unionall_def`.
"""
function applytypedef(p::Plan, x::Operand)
    x = resolve(p, x)
    (isrow(x) && iscallto(p, rowof(x), Core.apply_type)) || return nothing
    d = rowof(x)
    noperands(p, d) >= 2 || return nothing
    T = argextype(operands(p, d)[2], p)
    isa(T, Const) || return nothing
    body = T.val
    isa(body, UnionAll) || return nothing
    vars = TypeVar[]
    while isa(body, UnionAll)
        push!(vars, body.var)
        body = body.body
    end
    return d, body, vars
end

# `new_expr_effect_flags` for row `d`, a `new`, with what `pattern_match_typeof` adds.
function neweffects(𝕃::AbstractLattice, p::Plan, d::Int)
    xs = operands(p, d)
    typetype = argextype(xs[1], p)
    if !(widenconst(typetype) <: DataType)
        def = applytypedef(p, xs[1])
        def === nothing && return (false, false, false)
        call, body, vars = def
        isa(body, DataType) && body.name !== Tuple.name && noperands(p, call) - 2 == length(vars) ||
            return (false, false, false)
    end
    typ, isexact = instanceof_tfunc(typetype, true)
    if !isexact
        typetype = unwrap_unionall(widenconst(typetype))
        isType(typetype) && isTypeDataType(type_parameter(typetype)) || return (false, false, false)
        typ = type_parameter(typetype)
        isabstracttype(typ) && return (false, false, false)
    else
        isconcretedispatch(typ) || return (false, false, false)
    end
    typ = typ::DataType
    datatype_hashiddenfields(typ) && return (false, false, false) # `new` throws
    fcount = datatype_fieldcount(typ)
    fcount === nothing && return (false, false, false)
    datatype_min_ninitialized(typ) <= length(xs) - 1 <= fcount || return (false, false, false)
    for f in 1:length(xs)-1
        T = fieldtype(typ, f)
        if !isexact && has_free_typevars(T)
            istypeof(p, typ, f, xs[1], xs[f+1]) || return (false, false, false)
        elseif !⊑(𝕃, argextype(xs[f+1], p), T)
            return (false, false, false)
        end
    end
    return (false, true, true)
end
# Is field `f` of `typ`, which `apply_type` made, declared as a variable for which `typeof(x)` was put in?
function istypeof(p::Plan, typ::DataType, f::Int, typex::Operand, x::Operand)
    def = applytypedef(p, typex)
    def === nothing && return false
    call, body, vars = def
    (isa(body, DataType) && body.name === typ.name) || return false
    T = fieldtype(body, f)
    for q in 1:length(vars)
        vars[q] === T || continue
        2 + q <= noperands(p, call) || return false
        y = operand(p, call, 2 + q)
        return isrow(y) && iscallto(p, rowof(y), typeof) && noperands(p, rowof(y)) == 2 &&
            operand(p, rowof(y), 2) === resolve(p, x)
    end
    return false
end

# The case `:new_opaque_closure` of `stmt_effect_flags`.
function closureeffects(p::Plan, d::Int)
    xs = operands(p, d)
    argt = argextype(xs[1], p)
    if !(widenconst(argt) <: DataType)
        x = resolve(p, xs[1])
        (isrow(x) && iscallto(p, rowof(x), Core.apply_type) && noperands(p, rowof(x)) >= 2) ||
            return (false, false, false)
        T = argextype(operands(p, rowof(x))[2], p)
        (isa(T, Const) && T.val === Tuple) || return (false, false, false)
    end
    typ, isexact = instanceof_tfunc(argt)
    (isexact && isa(typ, DataType) && typ.name === Tuple.name && !has_free_typevars(typ)) || return (false, false, false)
    source = argextype(xs[5], p)
    isa(source, Const) || return (false, false, false)
    source = source.val
    (isa(source, Method) && isdefined(source, :source) && is_valid_oc_argtype(typ, source)) || return (false, false, false)
    ok = is_closed_type_value(argextype(xs[2], p)) && is_closed_type_value(argextype(xs[3], p))
    return (false, ok, ok)
end
