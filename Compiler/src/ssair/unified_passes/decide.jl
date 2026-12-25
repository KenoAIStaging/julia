# This file is a part of Julia. License is MIT: https://julialang.org/license

# What to inline: `assemble_inline_todo!` for `UnifiedIR`. What does not look at the body is in `inlining.jl`.

"""
    decide!(p, state)

Looks at each row of the body and at each `iterate` that it inserts itself. A call that is a constant, an `invoke` or
something simpler is changed in place or with the plan. For a call that is to be inlined or split it says so:
`inline_row!`.
"""
function decide!(p::Plan, state::PassState)
    for i in 1:nrows(p.ir.body)
        k = kind(p, i)
        if k === K_CALL
            decidecall!(p, state, i)
        elseif k === K_INVOKE
            # `NativeInterpreter` won't need this, but others may run this pass more than once.
            callsignature(p, i) === nothing && continue
            code = auxvalue(p, i)::Union{CodeInstance,MethodInstance}
            carryout!(p, state, i, invoke_expr_item(code, callinfo(p, i), rowflag(p, i), state.inlining))
        elseif !(isbinder(k) || k === K_STASH || k === K_NOP)
            if k === K_SPLATNEW
                splatnew!(p, state, i)
            elseif k === K_NEW_OPAQUE_CLOSURE
                narrowclosure!(p, state, i)
            end
            addeffectflags!(p, state, i)
        end
    end
    return nothing
end

function decidecall!(p::Plan, state::PassState, i::Int)
    inlining = state.inlining::InliningState
    flag = rowflag(p, i) # what is found out below does not count for the decisions
    sig = callsignature(p, i)
    sig === nothing && return nothing
    sig = flattenapply!(p, state, i, flag, sig)
    sig === nothing && return nothing

    xs = operands(p, i)
    sameargs = length(xs) == 4 && issame(p.ir.body, resolve(p, xs[3]), resolve(p, xs[4]))
    case = early_special_case(flag, rowtype(p, i), sig, sameargs, inlining)
    if isa(case, SomeCase)
        return takeconstant!(p, i, case.val)
    elseif isa(case, Int)
        takevalue!(p, i, xs[case]) && return nothing
    end

    nothrow = has_flag(addeffectflags!(p, state, i), IR_FLAG_NOTHROW)
    if nothrow && (sig.f === typeassert || ⊑(state.lattice, sig.ft, typeof(typeassert)))
        takevalue!(p, i, xs[2])
        return nothing
    end

    is_builtin(state.lattice, sig) && !is_inlineable_builtin(sig.f) && return nothing

    case = late_special_case(flag, rowtype(p, i), sig, inlining)
    if isa(case, SomeCase)
        return takeconstant!(p, i, case.val)
    elseif case !== nothing
        writebody!(p, i, case)
        addeffectflags!(p, state, i)
        return nothing
    end

    info = callinfo(p, i)
    if isa(info, MethodResultPure)
        takeconstanttype!(p, i) && return nothing
        info = info.info
    end
    # Inference determined this couldn't be analyzed. Don't question it.
    info === NoCallInfo() && return nothing

    if isa(info, OpaqueClosureCallInfo)
        item = opaque_closure_call_item(info, flag, sig, inlining)
        item === nothing && return nothing
        d = info.typecheck === nothing ? i : checkclosuretypes!(p, state, i, info.typecheck, sig)
        d == 0 || carryout!(p, state, d, item)
    elseif isa(info, ModifyOpInfo)
        case = indirect_invoke_case(info.info, inlining)
        case === nothing || replacerow!(p, i, K_INVOKE_MODIFY, operands(p, i), literal!(p, case.invoke))
    elseif isa(info, TaskCallInfo)
        length(xs) == 3 || return nothing
        case = indirect_invoke_case(info.info, inlining)
        # The runtime (`jl_f_invoke`) takes no `MethodInstance`.
        case !== nothing && isa(case.invoke, CodeInstance) &&
            replacerow!(p, i, K_CALL, (xs[1], xs[2], xs[3], literalval!(p, case.invoke)))
    elseif sig.f === Core.invoke
        decideinvoke!(p, state, i, info, flag, sig)
    elseif isa(info, FinalizerInfo)
        decidefinalizer!(p, state, i, info)
    else
        carryout!(p, state, i, call_item(info, flag, sig, inlining))
    end
    return nothing
end

# `call_sig`
function callsignature(p::Plan, d::Int)
    xs = operands(p, d)
    ft = argextype(xs[1], p)
    has_free_typevars(ft) && return nothing
    f = singleton_type(ft)
    f === Core.Intrinsics.llvmcall && return nothing
    argtypes = Vector{Any}(undef, length(xs))
    argtypes[1] = ft
    for q in 2:length(xs)
        T = argextype(xs[q], p)
        (T === Bottom || isvarargtype(T)) && return nothing
        argtypes[q] = T
    end
    return Signature(f, ft, argtypes)
end

function addeffectflags!(p::Plan, state::PassState, d::Int)
    flag = effectflags(state.lattice, p, d)
    setflag!(p, d, rowflag(p, d) | flag)
    return flag
end

#################
# what is known #
#################

# Row `d` goes, and `x` takes its place. `false` if an extra column does not allow that.
function takevalue!(p::Plan, d::Int, x::Operand)
    forwardvalue!(p, d, x) || return false
    drop!(p, d)
    return true
end
# The same with a constant, which `inlining.jl` quotes if it has to be in an `Expr`.
function takeconstant!(p::Plan, d::Int, @nospecialize(val))
    takevalue!(p, d, literalval!(p, isa(val, QuoteNode) ? val.value : val))
    return nothing
end
# `inline_const_if_inlineable!`: row `d` is known to have no effect.
function takeconstanttype!(p::Plan, d::Int)
    x = constoperand!(p, rowtype(p, d))
    x === NOVALUE || return takevalue!(p, d, x)
    setflag!(p, d, rowflag(p, d) | IR_FLAGS_REMOVABLE)
    return false
end

# Do with row `d`, a call or an `invoke`, what `call_item` or one of its like says.
function carryout!(p::Plan, state::PassState, d::Int, @nospecialize(item))
    if item === nothing
        return nothing
    elseif isa(item, ConstantCase)
        takeconstant!(p, d, item.val)
    elseif isa(item, Effects)
        setflag!(p, d, rowflag(p, d) | flags_for_effects(item))
    elseif isa(item, InvokeCase)
        is_foldable_nothrow(item.effects) && takeconstanttype!(p, d) && return nothing
        replacerow!(p, d, K_INVOKE, operands(p, d), literal!(p, item.invoke))
        setflag!(p, d, rowflag(p, d) | flags_for_effects(item.effects))
    else
        inline_row!(p, state, d, item)
    end
    return nothing
end

# Row `i` becomes the body of `f`, one of those that `late_special_case` returns.
function writebody!(p::Plan, i::Int, @nospecialize(f))
    xs = operands(p, i)
    if f === Core.:(!==)
        same = insertrow!(p, i, K_CALL, (globalval!(p, GlobalRef(Core, :(===))), xs[2], xs[3]), Bool, IR_FLAGS_REMOVABLE)
        replacerow!(p, i, K_CALL, (globalval!(p, GlobalRef(Core.Intrinsics, :not_int)), same))
    elseif f === Core.:(>:)
        replacerow!(p, i, K_CALL, (globalval!(p, GlobalRef(Core, :(<:))), xs[3], xs[2]))
    elseif f === TypeVar
        lb = length(xs) < 4 ? literalval!(p, Bottom) : xs[3]
        ub = length(xs) == 2 ? literalval!(p, Any) : xs[length(xs)]
        replacerow!(p, i, K_CALL, (globalval!(p, GlobalRef(Core, :_typevar)), xs[2], lb, ub))
    else
        @assert f === UnionAll
        call = Expr(:foreigncall, Expr(:tuple, QuoteNode(:jl_type_unionall)), Any, svec(Any, Any), 0, QuoteNode(:ccall))
        replacerow!(p, i, K_FOREIGNCALL, (xs[2], xs[3]), literal!(p, call))
    end
    return nothing
end

#############################
# calls that contain a call #
#############################

# While row `i` calls `Core._apply_iterate` and it is known what the arguments consist of, make it a call of the function
# itself. Returns the signature of the call that it is then, or `nothing` if there is no more to do.
function flattenapply!(p::Plan, state::PassState, i::Int, flag::UInt32, sig::Signature)
    inlining = state.inlining::InliningState
    while sig.f === Core._apply_iterate
        argtypes = sig.argtypes
        length(argtypes) >= 3 || return nothing
        info = only_apply_info(callinfo(p, i))
        k = splatted_tuple_idx(state.lattice, argtypes, 3)
        k != 0 && takevalue!(p, i, operands(p, i)[k]) && return nothing
        arginfos = apply_arginfos(argtypes, info, 3, OptimizationParams(inlining.interp))
        arginfos === nothing && return nothing
        # Independent of whether we can inline, this is a regular call from now on.
        argtypes = flattenarguments!(p, state, i, flag, argtypes, arginfos)
        info = isa(info, ApplyCallInfo) ? info.call : info
        setinfo!(p, i, info === NoCallInfo() ? nothing : info)
        ft = argtypes[1]
        has_free_typevars(ft) && return nothing
        sig = Signature(singleton_type(ft), ft, argtypes)
    end
    return sig
end

# `rewrite_apply_exprargs!`: the arguments of the `_apply_iterate` in row `i` one by one. Returns the types of the new
# operands.
function flattenarguments!(p::Plan, state::PassState, i::Int, flag::UInt32, argtypes::Vector{Any},
                           arginfos::Vector{MaybeAbstractIterationInfo})
    xs = operands(p, i)
    args = Operand[xs[3]]
    types = Any[argtypes[3]]
    for q in 4:length(xs)
        x = xs[q]
        arginfo = arginfos[q-3]
        if arginfo === nothing
            elements = apply_element_types(argtypes[q])
            for j in 1:length(elements)
                T = elements[j]
                y = constoperand!(p, T)
                push!(args, y === NOVALUE ? insertgetfield!(p, state, i, x, j, T) : y)
                push!(types, T)
            end
            continue
        end
        iteration = Operand[xs[2], x] # and the state, from the second one on
        for j in 1:length(arginfo.each)
            call = arginfo.each[j]
            # As in `rewrite_apply_exprargs!`, the new row has no info, nor the flags, which are those of the whole call.
            y = insertrow!(p, i, K_CALL, iteration, call.rt)
            d = rowof(y)
            item = call_item(call.info, flag, callsignature(p, d)::Signature, state.inlining)
            carryout!(p, state, d, item)
            j == length(arginfo.each) && break # it says that there is no more
            T = getfield_tfunc(state.lattice, call.rt, Const(1))
            push!(args, insertgetfield!(p, state, i, y, 1, T))
            push!(types, T)
            next = insertgetfield!(p, state, i, y, 2, getfield_tfunc(state.lattice, call.rt, Const(2)))
            iteration = Operand[xs[2], x, next]
        end
    end
    replacerow!(p, i, K_CALL, args)
    return types
end

# A new row before row `i` that reads element `k` of `x`.
function insertgetfield!(p::Plan, state::PassState, i::Int, x::Operand, k::Int, @nospecialize(type))
    y = insertrow!(p, i, K_CALL, (globalval!(p, GlobalRef(Core, :getfield)), x, literalval!(p, k)), type)
    addeffectflags!(p, state, rowof(y))
    return y
end

# Row `i` calls an opaque closure of type `octype`: makes the checks of `opaque_closure_typechecks` rows of their own. Returns
# the row that is the call then, or 0 if the call has to stay as it is.
function checkclosuretypes!(p::Plan, state::PassState, i::Int, @nospecialize(octype), sig::Signature)
    𝕃, T = state.lattice, rowtype(p, i)
    checks = opaque_closure_typechecks(𝕃, octype, sig.argtypes, T)
    checks === nothing && return 0
    argchecks, declared = checks
    xs = collect(Operand, operands(p, i))
    assertion(x::Operand, @nospecialize(S)) = (globalval!(p, GlobalRef(Core, :typeassert)), x, literalval!(p, S))
    for (q, S) in argchecks
        xs[q] = insertrow!(p, i, K_CALL, assertion(xs[q], S), tmeet(𝕃, sig.argtypes[q], S))
        addeffectflags!(p, state, rowof(xs[q]))
    end
    if declared === nothing
        replacerow!(p, i, K_CALL, xs)
        return i
    end
    y = insertrow!(p, i, K_CALL, xs, T, rowflag(p, i), 0, callinfo(p, i))
    replacerow!(p, i, K_CALL, assertion(y, declared))
    settype!(p, i, tmeet(𝕃, T, declared))
    setinfo!(p, i, nothing)
    setflag!(p, i, IR_FLAG_NULL)
    addeffectflags!(p, state, i)
    return rowof(y)
end

function splatnew!(p::Plan, state::PassState, i::Int)
    xs = operands(p, i)
    tuptype = argextype(xs[2], p)
    n = splatnew_nfields(state.lattice, rowtype(p, i), tuptype)
    n === nothing && return nothing
    args = Operand[xs[1]]
    for k in 1:n
        push!(args, insertgetfield!(p, state, i, xs[2], k, getfield_tfunc(state.lattice, tuptype, Const(k))))
    end
    replacerow!(p, i, K_NEW, args)
    return nothing
end

function narrowclosure!(p::Plan, state::PassState, i::Int)
    info = callinfo(p, i)
    isa(info, OpaqueClosureCreateInfo) || return nothing
    xs = operands(p, i)
    T = narrowed_closure_bound(state.lattice, argextype(xs[2], p), argextype(xs[3], p), info)
    T === nothing || setoperand!(p, i, 3, literalval!(p, T))
    return nothing
end

# `invoke(f, T, xs...)`
function decideinvoke!(p::Plan, state::PassState, i::Int, @nospecialize(info::CallInfo), flag::UInt32, sig::Signature)
    if isa(info, InvokeCICallInfo)
        # `invoke(f, code, xs...)`: exactly this code has to be called.
        code = info.edge
        invoke_ci_argtypes_valid(argtypes_to_type(invoke_rewrite(sig.argtypes)), code) || return nothing
        replacerow!(p, i, K_INVOKE, invokedoperands(p, i), literal!(p, code))
        return nothing
    end
    item = invoke_call_item(info, flag, sig, state.inlining)
    item === nothing && return nothing
    replacerow!(p, i, K_CALL, invokedoperands(p, i)) # what is said about the operands of an item holds for `f(xs...)`
    carryout!(p, state, i, item)
    return nothing
end
function invokedoperands(p::Plan, i::Int)
    xs = operands(p, i)
    args = Operand[xs[2]]
    for q in 4:length(xs)
        push!(args, xs[q])
    end
    return args
end

function decidefinalizer!(p::Plan, state::PassState, i::Int, info::FinalizerInfo)
    noperands(p, i) == 3 || return nothing # an earlier run has added what it found out
    inlining = state.inlining::InliningState
    # Finalizers don't return values, so if their execution is not observable,
    # we can just not register them
    if is_removable_if_unused(info.effects)
        # That it may go is known from these effects, so the edges have to stay.
        add_edges!(inlining.edges, info.info)
        takeconstant!(p, i, nothing)
        return nothing
    end

    # Only inline finalizers that are known nothrow and notls.
    # This avoids having to set up state for finalizer isolation
    is_finalizer_inlineable(info.effects) || return nothing
    xs = operands(p, i)
    ft = argextype(xs[2], p)
    has_free_typevars(ft) && return nothing
    sig = Signature(singleton_type(ft), ft, Any[ft, argextype(xs[3], p)])
    resolution = finalizer_resolution(info, sig, inlining)
    isempty(resolution) && return nothing
    args = Operand[]
    append!(args, xs)
    for x in resolution
        push!(args, literalval!(p, x))
    end
    replacerow!(p, i, K_CALL, args)
    return nothing
end
