# This file is a part of Julia. License is MIT: https://julialang.org/license

# What the inliner on an `IRCode` (`inlining.jl`) and the one on `UnifiedIR` (`unified_passes/decide.jl`) both ask.

# The types of the elements of an argument that passed `is_valid_type_for_apply_rewrite`
function apply_element_types(@nospecialize(def_type))
    if def_type isa PartialStruct
        # def_type.typ <: Tuple is assumed
        return def_type.fields
    end
    def_argtypes = Any[]
    if isa(def_type, Const) # && isa(def_type.val, Union{Tuple, SimpleVector}) is implied
        for p in def_type.val
            push!(def_argtypes, Const(p))
        end
    else
        ti = widenconst(def_type)::DataType # checked by `is_valid_type_for_apply_rewrite`
        if ti.name === _NAMEDTUPLE_NAME
            ti = ti.parameters[2]::DataType # checked by `is_valid_type_for_apply_rewrite`
        end
        for p in ti.parameters
            if issingletontype(p)
                # replace singleton types with their equivalent Const object
                p = Const(p.instance)
            elseif isconstType(p)
                p = Const(type_parameter(p))
            end
            push!(def_argtypes, p)
        end
    end
    return def_argtypes
end

# The number of fields that a `splatnew` of type `rt` takes from a tuple of type `tt`, if it is known to fit
function splatnew_nfields(𝕃ₒ::AbstractLattice, @nospecialize(rt), @nospecialize(tt))
    nf = nfields_tfunc(𝕃ₒ, rt)
    nf isa Const || return nothing
    tnf = nfields_tfunc(𝕃ₒ, tt)
    # TODO: hoisting this tnf.val === nf.val check into codegen
    # would enable us to almost always do this transform
    tnf isa Const && tnf.val === nf.val || return nothing
    return tnf.val::Int
end

# The info of an `_apply_iterate`, or `NoCallInfo()` if it is of no use here
function only_apply_info(@nospecialize(info::CallInfo))
    if isa(info, UnionSplitApplyCallInfo)
        # TODO: Handle union split applies?
        length(info.infos) == 1 && return info.infos[1]
    else
        @assert info === NoCallInfo()
    end
    return NoCallInfo()
end

# If one argument of `tuple(args...)` is a tuple already, and the rest are empty, we can just return it,
# e.g. rewrite `((t::Tuple)...,)` to `t`. Returns which one that is, or 0.
function splatted_tuple_idx(𝕃ₒ::AbstractLattice, argtypes::Vector{Any}, arg_start::Int)
    ft = argtypes[arg_start]
    ft isa Const && ft.val === Core.tuple || return 0
    nonempty_idx = 0
    for i = (arg_start+1):length(argtypes)
        ti = argtypes[i]
        ⊑(𝕃ₒ, ti, Tuple{}) && continue
        ⊑(𝕃ₒ, ti, Tuple) && nonempty_idx == 0 || return 0
        nonempty_idx = i
    end
    return nonempty_idx
end

# What to iterate the arguments of an `_apply_iterate` with, each: `nothing` if its elements are known from its type.
# Returns `nothing` if that is not possible for all of them.
function apply_arginfos(argtypes::Vector{Any}, @nospecialize(info::CallInfo), arg_start::Int, params::OptimizationParams)
    arginfos = MaybeAbstractIterationInfo[]
    for i = (arg_start+1):length(argtypes)
        thisarginfo = nothing
        if !is_valid_type_for_apply_rewrite(argtypes[i], params)
            isa(info, ApplyCallInfo) || return nothing
            thisarginfo = info.arginfo[i-arg_start]
            if thisarginfo === nothing || !thisarginfo.complete
                return nothing
            end
        end
        push!(arginfos, thisarginfo)
    end
    return arginfos
end

# No inlining is defined for the other builtins, so there is an early exit for them
is_inlineable_builtin(@nospecialize(f)) =
    f === Core.invoke || f === Core.finalizer || f === modifyfield! || f === Core.modifyglobal! ||
    f === Core.modifyglobal_partition || f === Core.memoryrefmodify! || f === atomic_pointermodify || f === Core._task

# A better upper bound for the return type of an opaque closure whose bounds are values of type `lbt` and `ubt`
function narrowed_closure_bound(𝕃ₒ::AbstractLattice, @nospecialize(lbt), @nospecialize(ubt), info::OpaqueClosureCreateInfo)
    lb, exact = instanceof_tfunc(lbt)
    exact || return nothing
    ub, exact = instanceof_tfunc(ubt)
    exact || return nothing
    # the runtime rejects bounds with free type variables, so keep them as is
    (has_free_typevars(lb) || has_free_typevars(ub)) && return nothing
    # Narrow opaque closure type
    newT = widenconst(tmeet(𝕃ₒ, tmerge(𝕃ₒ, lb, info.unspec.rt), ub))
    # N.B.: Narrowing the ub requires a backedge on the mi whose type
    # information we're using, since a change in that function may
    # invalidate ub result.
    return newT != ub ? newT : nothing
end

# What the runtime should call for a function that a builtin will call, now or later
function indirect_invoke_case(@nospecialize(info::CallInfo), state::InliningState)
    info_edge = extract_indirect_invoke(info)
    info_edge === nothing && return nothing
    info, edge = info_edge
    return compileable_specialization(edge, Effects(), InliningEdgeTracker(state), info, state)
end

function opaque_closure_call_item(info::OpaqueClosureCallInfo, flag::UInt32, sig::Signature, state::InliningState)
    result = info.result
    if isa(result, ConcreteResult)
        return concrete_result_item(result, info.edge, info.match, info, state)
    elseif isa(result, SemiConcreteResult)
        return semiconcrete_result_item(result, info, flag, state)
    end
    return analyze_method!(result, info.edge, info.match, sig.argtypes, info, flag, state;
        allow_typevars=false)
end

# A call of an opaque closure checks its arguments and its result against the type `octype` of the closure. Neither the body
# of the closure nor an `:invoke` of it does that. So what is inlined needs these checks: the number of each argument and
# the type to check it against, and the type for the result, or `nothing` if it needs none. Returns `nothing` if the call
# has to stay as it is: if such a type is only known at run time, or if a check always fails.
function opaque_closure_typechecks(𝕃ₒ::AbstractLattice, @nospecialize(octype), argtypes::Vector{Any}, @nospecialize(rt))
    argt, declared = (unwrap_unionall(octype)::DataType).parameters
    (isa(argt, DataType) && !has_free_typevars(argt)) || return nothing
    argchecks = Pair{Int,Any}[]
    for i = 2:length(argtypes)
        argtype, checktype = argtypes[i], fieldtype(argt, i-1)
        ⊑(𝕃ₒ, argtype, checktype) && continue
        tmeet(𝕃ₒ, argtype, checktype) === Bottom && return nothing
        push!(argchecks, Pair{Int,Any}(i, checktype))
    end
    ⊑(𝕃ₒ, rt, isa(declared, TypeVar) ? declared.ub : declared) && return argchecks, nothing
    # `new_opaque_closure` chooses the value of a variable, depending on the inferred result
    (isa(declared, TypeVar) || has_free_typevars(declared)) && return nothing
    tmeet(𝕃ₒ, rt, declared) === Bottom && return nothing
    return argchecks, declared
end
