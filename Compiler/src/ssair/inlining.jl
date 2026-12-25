# This file is a part of Julia. License is MIT: https://julialang.org/license

struct Signature
    f::Any
    ft::Any
    argtypes::Vector{Any}
    Signature(@nospecialize(f), @nospecialize(ft), argtypes::Vector{Any}) = new(f, ft, argtypes)
end

struct InliningTodo
    # The MethodInstance to be inlined
    mi::MethodInstance
    # The IR of the inlinee
    ir::IRCode
    # The SpecInfo for the inlinee
    spec_info::SpecInfo
    # The DebugInfo table for the inlinee
    di::DebugInfo
    # If the function being inlined is a single basic block we can use a
    # simpler inlining algorithm. This flag determines whether that's allowed
    linear_inline_eligible::Bool
    # Effects of the call statement
    effects::Effects
end
function InliningTodo(mi::MethodInstance, ir::IRCode, spec_info::SpecInfo, di::DebugInfo, effects::Effects)
    return InliningTodo(mi, ir, spec_info, di, linear_inline_eligible(ir), effects)
end

struct ConstantCase
    val::Any
    ConstantCase(@nospecialize(val)) = new(val)
end

struct SomeCase
    val::Any
    SomeCase(@nospecialize val) = new(val)
end

struct InvokeCase
    invoke::Union{CodeInstance,MethodInstance}
    effects::Effects
    info::CallInfo
end

struct InliningCase
    sig  # Type
    item # Union{InliningTodo, InlineCallee, InvokeCase, ConstantCase}
    function InliningCase(@nospecialize(sig), @nospecialize(item))
        @assert isa(item, Union{InliningTodo, InlineCallee, InvokeCase, ConstantCase}) "invalid inlining item"
        return new(sig, item)
    end
end

struct UnionSplit
    handled_all_cases::Bool # All possible dispatches are included in the cases
    fully_covered::Bool # All handled cases are fully covering
    atype::DataType
    cases::Vector{InliningCase}
    bbs::Vector{Int}
    UnionSplit(handled_all_cases::Bool, fully_covered::Bool, atype::DataType, cases::Vector{InliningCase}) =
        new(handled_all_cases, fully_covered, atype, cases, Int[])
end

struct InliningEdgeTracker
    edges::Vector{Any}
    InliningEdgeTracker(state::InliningState) = new(state.edges)
end

add_inlining_edge!(et::InliningEdgeTracker, edge::CodeInstance) = add_inlining_edge!(et.edges, edge)
add_inlining_edge!(et::InliningEdgeTracker, edge::MethodInstance) = add_inlining_edge!(et.edges, edge)

# TODO append `inlinee_debuginfo` to inner linetable when `inlined_at[2] ≠ 0`
function ir_inline_linetable!(debuginfo::DebugInfoStream, inlinee_debuginfo::DebugInfo, inlined_at::NTuple{3,Int32})
    # Append the linetable of the inlined function to our edges table
    linetable_offset = 1
    while true
        if linetable_offset > length(debuginfo.edges)
            push!(debuginfo.edges, inlinee_debuginfo)
            break
        elseif debuginfo.edges[linetable_offset] === inlinee_debuginfo
            break
        end
        linetable_offset += 1
    end
    return (inlined_at[1], Int32(linetable_offset), Int32(0))
end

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

function compileable_specialization(code::Union{MethodInstance,CodeInstance}, effects::Effects,
    et::InliningEdgeTracker, @nospecialize(info::CallInfo), state::InliningState)
    mi = code isa CodeInstance ? get_ci_mi(code) : code
    mi_invoke = mi
    method, atype, sparams = mi.def::Method, mi.specTypes, mi.sparam_vals
    if OptimizationParams(state.interp).compilesig_invokes
        new_atype = get_compileable_sig(method, atype, sparams)
        new_atype === nothing && return nothing
        if atype !== new_atype
            (_, sparams) = typeintersect_env(new_atype, method.sig)
            mi_invoke = specialize_method(method, new_atype, sparams)
            mi_invoke === nothing && return nothing
        end
    else
        # If this caller does not want us to optimize calls to use their
        # declared compilesig, then it is also likely they would handle sparams
        # incorrectly if there were any unknown typevars, so we conservatively return nothing
        if any(@nospecialize(t)->isa(t, SimpleVector), mi.sparam_vals)
            return nothing
        end
    end
    if unionall_depth(method.sig) != length(sparams) || !validate_sparams(sparams)
        return nothing
    end
    # prefer using a CodeInstance gotten from the cache, since that is where the invoke target should get compiled to normally
    # TODO: can this code be gotten directly from inference sometimes?
    cached = get(code_cache(state), mi_invoke, nothing)
    if cached isa CodeInstance
        code = cached
    else
        #println("missing code for ", mi_invoke, " for ", mi)
        code = mi_invoke
    end
    add_inlining_edge!(et, code) # to the code and edges
    return InvokeCase(code, effects, info)
end

struct InferredCode
    src::Any # CodeInfo or IRCode
    effects::Effects
    InferredCode(@nospecialize(src), effects::Effects) = new(src, effects)
end
@inline function get_local_code(local_result::LocalInferenceResult)
    inf_result = local_result.result
    effects = inf_result.ipo_effects
    if is_foldable_nothrow(effects)
        res = inf_result.result
        if isa(res, Const) && is_inlineable_constant(res.val)
            # use constant calling convention
            return SomeCase(quoted(res.val))
        end
    end
    return InferredCode(inf_result.src, effects)
end

function add_inlining_dispatch_edge!(edges::Vector{Any}, mi::MethodInstance,
                                     @nospecialize(info::CallInfo))
    if info isa InvokeCallInfo
        add_invoke_edge!(edges, info.atype, mi)
    elseif info isa VirtualMethodMatchInfo
        add_inlining_dispatch_edge!(edges, mi, info.info)
    elseif info isa MethodMatchInfo || info isa UnionSplitInfo
        # A standalone `MethodInstance` edge claims `mi.specTypes` has a single
        # fully-covering match, which is false when this call matched several methods.
        # Encode the lookup instead; `mi_edge` keeps the invalidation target.
        _add_edges_impl(edges, info, #=mi_edge=#true)
    else
        add_one_edge!(edges, mi)
    end
    return nothing
end

# the general resolver for usual and const-prop'ed calls
function resolve_todo(mi::MethodInstance, call_result::Union{Nothing,LocalInferenceResult},
    call_edge::Union{Nothing,MethodInstance,CodeInstance},
    @nospecialize(info::CallInfo), flag::UInt32, state::InliningState)
    et = InliningEdgeTracker(state)
    target = call_edge === nothing ? mi : call_edge

    if call_result === nothing
        # there is no cached source available for this, but there might be code for the compilation sig
        item = compileable_specialization(target, Effects(), et, info, state)
        if item !== nothing && call_edge === nothing
            # The inlining edge added above certifies the selected method body, but
            # a target synthesized by the optimizer must separately certify how the
            # runtime call selected that method. Add this after the identity edge so
            # edge deduplication cannot upgrade the dispatch edge into an invoke edge.
            add_inlining_dispatch_edge!(et.edges, mi, info)
        end
        return item
    end

    # The local result's proof justifies its inferred facts and retained source. The
    # ordinary call edge remains a separate executable target.
    add_inlining_edge!(et, target)
    add_inference_proof!(et.edges, inference_proof(call_result), target)
    inferred_result = get_local_code(call_result)
    if inferred_result isa SomeCase
        return ConstantCase(inferred_result.val)
    end
    (; src, effects) = inferred_result

    # the duplicated check might have been done already within `analyze_method!`, but still
    # we need it here too since we may come here directly using a constant-prop' result
    if !OptimizationParams(state.interp).inlining || is_stmt_noinline(flag)
        return compileable_specialization(target, effects, et, info, state)
    end

    src_inlining_policy(state.interp, mi, src, info, flag) ||
        return compileable_specialization(target, effects, et, info, state)

    state.unified && return inlinecallee(mi, src)
    ir, spec_info, debuginfo = retrieve_ir_for_inlining(mi, src, true)
    return InliningTodo(mi, ir, spec_info, debuginfo, effects)
end

function validate_sparams(sparams::SimpleVector)
    for i = 1:length(sparams)
        spᵢ = sparams[i]
        (isa(spᵢ, SimpleVector) || has_free_typevars(spᵢ) || isvarargtype(spᵢ)) && return false
    end
    return true
end

function may_have_fcalls(m::Method)
    isdefined(m, :source) || return true
    src = m.source
    isa(src, MaybeCompressed) || return true
    return ccall(:jl_ir_flag_has_fcall, Bool, (Any,), src)
end

# Whether a frame inlined at statement `pc` of `di`, in this or an earlier optimization step, is instrumented.
function has_instrumented_frame(di::DebugInfo, pc::Int)
    prev, prevpc = prev_debuginfo(di, pc)
    prev !== nothing && prevpc > 0 && has_instrumented_frame(prev, prevpc) && return true
    _, edge, edgepc = getdebugidx(di, pc)
    0 < edge <= length(di.edges) || return false
    edgedi = di.edges[Int(edge)]::DebugInfo
    def = edgedi.def
    def isa MethodInstance && (def = def.def)
    def isa Method && should_insert_coverage(def.module, edgedi) && return true
    return has_instrumented_frame(edgedi, Int(edgepc))
end

# Drop the coverage effects of an uninstrumented inlinee, except for instrumented code inlined into it.
function strip_untracked_coverage_effects!(mi::MethodInstance, src::Union{CodeInfo,IRCode},
                                         debuginfo::DebugInfo)
    method = mi.def::Method
    should_insert_coverage(method.module, debuginfo) && return src
    stmts = src isa CodeInfo ? src.code : src.stmts.stmt
    for idx in 1:length(stmts)
        isexpr(stmts[idx], :code_coverage_effect) || continue
        has_instrumented_frame(debuginfo, idx) || (stmts[idx] = nothing)
    end
    return src
end

function analyze_method!(
        call_result::Union{Nothing,LocalInferenceResult},
        call_edge::Union{Nothing,MethodInstance,CodeInstance},
        match::MethodMatch, argtypes::Vector{Any},
        @nospecialize(info::CallInfo), flag::UInt32, state::InliningState;
        allow_typevars::Bool
    )
    method = match.method

    # Check that we have the correct number of arguments
    na = Int(method.nargs)
    npassedargs = length(argtypes)
    if na != npassedargs && !(na > 0 && method.isva)
        # we have a method match only because an earlier
        # inference step shortened our call args list, even
        # though we have too many arguments to actually
        # call this function
        return nothing
    end
    if !match.fully_covers
        # type-intersection was not able to give us a simple list of types, so
        # ir_inline_unionsplit won't be able to deal with inlining this
        spec_types = match.spec_types
        if !(spec_types isa DataType && length(spec_types.parameters) == npassedargs &&
             !isvarargtype(spec_types.parameters[end]))
            return nothing
        end
    end

    if !validate_sparams(match.sparams)
        (allow_typevars && !may_have_fcalls(match.method)) || return nothing
    end

    # Get the specialization for this method signature
    # (later we will decide what to do with it)
    mi = specialize_method(match)
    return resolve_todo(mi, call_result, call_edge, info, flag, state)
end

function retrieve_ir_for_inlining(cached_result::CodeInstance, src::String)
    src = _uncompressed_ir(cached_result, src)
    mi = get_ci_mi(cached_result)
    strip_untracked_coverage_effects!(mi, src, src.debuginfo)
    return inflate_ir!(src, mi), SpecInfo(src), src.debuginfo
end
function retrieve_ir_for_inlining(cached_result::CodeInstance, src::CodeInfo)
    mi = get_ci_mi(cached_result)
    src = copy(src)
    strip_untracked_coverage_effects!(mi, src, src.debuginfo)
    return inflate_ir!(src, mi), SpecInfo(src), src.debuginfo
end
function retrieve_ir_for_inlining(mi::MethodInstance, src::CodeInfo, preserve_local_sources::Bool)
    if preserve_local_sources
        src = copy(src)
    end
    strip_untracked_coverage_effects!(mi, src, src.debuginfo)
    return inflate_ir!(src, mi), SpecInfo(src), src.debuginfo
end
function retrieve_ir_for_inlining(mi::MethodInstance, ir::IRCode, preserve_local_sources::Bool)
    if preserve_local_sources
        ir = copy(ir)
    end
    ir.debuginfo.def = mi
    debuginfo = DebugInfo(ir.debuginfo, length(ir.stmts))
    strip_untracked_coverage_effects!(mi, ir, debuginfo)
    # COMBAK this is not correct, we should make `InferenceResult` propagate `SpecInfo`
    spec_info = let m = mi.def::Method
        SpecInfo(Int(m.nargs), m.isva, false, nothing)
    end
    return ir, spec_info, debuginfo
end
function retrieve_ir_for_inlining(mi::MethodInstance, opt::OptimizationState, preserve_local_sources::Bool)
    result = opt.optresult
    if result !== nothing
        ir = result.ir
        isa(ir, UnifiedIR.IR) && return retrieve_ir_for_inlining(mi, export_ircode(ir), false)
        !result.simplified && simplify_ir!(result)
        return retrieve_ir_for_inlining(mi, result.ir::IRCode, preserve_local_sources)
    end
    retrieve_ir_for_inlining(mi, opt.src, preserve_local_sources)
end

function is_valid_type_for_apply_rewrite(@nospecialize(typ), params::OptimizationParams)
    if isa(typ, Const) && (v = typ.val; isa(v, SimpleVector))
        length(v) > params.max_tuple_splat && return false
        for p in v
            is_inlineable_constant(p) || return false
        end
        return true
    end
    typ = widenconst(typ)
    if isa(typ, DataType) && typ.name === _NAMEDTUPLE_NAME
        typ = typ.parameters[2]
        typ = unwraptv(typ)
    end
    isa(typ, DataType) || return false
    if typ.name === Tuple.name
        return !isvatuple(typ) && length(typ.parameters) <= params.max_tuple_splat
    else
        return false
    end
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

# TODO: this test is wrong if we start to handle Unions of function types later
function is_builtin(𝕃ₒ::AbstractLattice, s::Signature)
    isa(s.f, IntrinsicFunction) && return true
    ⊑(𝕃ₒ, s.ft, IntrinsicFunction) && return true
    isa(s.f, Builtin) && return true
    ⊑(𝕃ₒ, s.ft, Builtin) && return true
    return false
end

# No inlining is defined for the other builtins, so there is an early exit for them
is_inlineable_builtin(@nospecialize(f)) =
    f === Core.invoke || f === Core.finalizer || f === modifyfield! || f === Core.modifyglobal! ||
    f === Core.modifyglobal_partition || f === Core.memoryrefmodify! || f === atomic_pointermodify || f === Core._task

# What takes the place of a `Core.invoke` of which `sig` is the signature, `nothing` if that call stays
function invoke_call_item(@nospecialize(info), flag::UInt32, sig::Signature, state::InliningState)
    nspl = nsplit(info)
    nspl == 0 && return nothing
    @assert nspl == 1
    mresult = getsplit(info, 1)
    match = mresult.matches[1]
    if !match.fully_covers
        # TODO: We could union split out the signature check and continue on
        return nothing
    end
    result = getresult(info, 1)
    if isa(result, ConcreteResult)
        return concrete_result_item(result, info.edge, match, info, state)
    elseif isa(result, SemiConcreteResult)
        return semiconcrete_result_item(result, info, flag, state)
    end
    argtypes = invoke_rewrite(sig.argtypes)
    if isa(result, LocalInferenceResult)
        mi = result.result.linfo
        validate_sparams(mi.sparam_vals) || return nothing
        if Union{} !== argtypes_to_type(argtypes) <: mi.def.sig
            return resolve_todo(mi, result, info.edge, info, flag, state)
        end
    end
    return analyze_method!(result, info.edge, match, argtypes, info, flag, state;
        allow_typevars=false)
end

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

function extract_indirect_invoke(@nospecialize info::CallInfo)
    info isa MethodResultPure && (info = info.info)
    info isa MethodMatchInfo || return nothing
    length(info.edges) == length(info.results) == 1 || return nothing
    match = info.results[1]::MethodMatch
    match.fully_covers || return nothing
    edge = info.edges[1]
    edge === nothing && return nothing
    return info, edge
end

# What the runtime should call for a function that a builtin will call, now or later
function indirect_invoke_case(@nospecialize(info::CallInfo), state::InliningState)
    info_edge = extract_indirect_invoke(info)
    info_edge === nothing && return nothing
    info, edge = info_edge
    return compileable_specialization(edge, Effects(), InliningEdgeTracker(state), info, state)
end

function handle_any_call_result!(
        cases::Vector{InliningCase}, @nospecialize(call_result::Union{Nothing,InferredCallResult}),
        call_edge::Union{Nothing,CodeInstance}, match::MethodMatch, argtypes::Vector{Any},
        @nospecialize(info::CallInfo),
        flag::UInt32, state::InliningState;
        allow_typevars::Bool
    )
    if isa(call_result, ConcreteResult)
        return handle_concrete_result!(cases, call_result, call_edge, match, info, state)
    elseif isa(call_result, SemiConcreteResult)
        return handle_semi_concrete_result!(cases, call_result, match, info, flag, state)
    else
        return handle_call_result!(cases, call_result, call_edge, match, argtypes, info, flag,
            state; allow_typevars)
    end
end

function info_effects(@nospecialize(call_result::Union{Nothing,InferredCallResult}), match::MethodMatch, state::InliningState)
    if call_result === nothing
        return Effects()
    elseif isa(call_result, LocalInferenceResult)
        return call_result.result.ipo_effects
    elseif isa(call_result, ConcreteResult)
        return call_result.effects
    elseif isa(call_result, SemiConcreteResult)
        return call_result.effects
    else error("Unknown InferredCallResult type") end
end

function compute_inlining_cases(@nospecialize(info::CallInfo), flag::UInt32, sig::Signature,
    state::InliningState)
    nunion = nsplit(info)
    nunion === nothing && return nothing
    cases = InliningCase[]
    argtypes = sig.argtypes
    local handled_all_cases = local fully_covered = true
    local revisit_idx = nothing
    local all_result_count = 0
    local joint_effects = EFFECTS_TOTAL
    for i = 1:nunion
        meth = getsplit(info, i)
        if meth.ambig
            # Too many applicable methods
            # Or there is a (partial?) ambiguity
            return nothing
        end
        local split_fully_covered = false
        for (j, match) in enumerate(meth)
            all_result_count += 1
            call_result = getresult(info, all_result_count)
            call_edge = getedge(info, all_result_count)
            joint_effects = merge_effects(joint_effects, info_effects(call_result, match, state))
            split_fully_covered |= match.fully_covers
            if !validate_sparams(match.sparams)
                if match.fully_covers
                    if revisit_idx === nothing
                        revisit_idx = (i, j, all_result_count)
                    else
                        handled_all_cases = false
                        revisit_idx = nothing
                    end
                else
                    handled_all_cases = false
                end
            elseif !(match.fully_covers || match.spec_types <: match.method.sig) # the requirement for correct union-split
                handled_all_cases = false
            else
                handled_all_cases &= handle_any_call_result!(cases,
                    call_result, call_edge, match, argtypes, info, flag, state;
                    allow_typevars=false)
            end
        end
        fully_covered &= split_fully_covered
    end

    (handled_all_cases & fully_covered) || (joint_effects = Effects(joint_effects; nothrow=false))

    if handled_all_cases
        if revisit_idx !== nothing
            # we handled everything except one match with unmatched sparams,
            # so try to handle it by bypassing validate_sparams
            (i, j, k) = revisit_idx
            match = getsplit(info, i)[j]
            call_result = getresult(info, k)
            call_edge = getedge(info, k)
            handled_all_cases &= handle_any_call_result!(cases,
                call_result, call_edge, match, argtypes, info, flag, state;
                allow_typevars=true)
        end
        if !fully_covered
            # We will emit an inline MethodError in this case, but that info already came inference, so we must already have the uncovered edge for it
        end
    elseif !isempty(cases)
        # if we've not seen all candidates, union split is valid only for dispatch tuples
        filter!(case::InliningCase->isdispatchtuple(case.sig), cases)
    end
    return cases, handled_all_cases, fully_covered, joint_effects
end

# What takes the place of a call: the item of its only case, or a `UnionSplit`. If it stays as it is, the `Effects`
# that it is now known to have, or `nothing`.
function call_item(@nospecialize(info::CallInfo), flag::UInt32, sig::Signature, state::InliningState)
    cases = compute_inlining_cases(info, flag, sig, state)
    cases === nothing && return nothing
    cases, handled_all_cases, fully_covered, joint_effects = cases
    atype = argtypes_to_type(sig.argtypes)
    atype === Union{} && return nothing # accidentally actually unreachable
    # If we only have one case and that case is fully covered, we may either
    # be able to do the inlining now (for constant cases), or push it directly
    # onto the todo list
    if fully_covered && handled_all_cases && length(cases) == 1
        return cases[1].item
    elseif length(cases) > 0 || handled_all_cases
        isa(atype, DataType) || return nothing
        for case in cases
            isa(case.sig, DataType) || return nothing
        end
        return UnionSplit(handled_all_cases, fully_covered, atype, cases)
    end
    return joint_effects
end

function handle_call_result!(
        cases::Vector{InliningCase}, call_result::Union{Nothing,LocalInferenceResult},
        call_edge::Union{Nothing,CodeInstance}, match::MethodMatch, argtypes::Vector{Any},
        @nospecialize(info::CallInfo), flag::UInt32,
        state::InliningState;
        allow_typevars::Bool
    )
    # We may see duplicated dispatch signatures here when a signature gets widened
    # during abstract interpretation: for the purpose of inlining, we can just skip
    # processing this dispatch candidate (unless unmatched type parameters are present)
    !allow_typevars && any(case::InliningCase->case.sig === match.spec_types, cases) && return true

    item = analyze_method!(call_result, call_edge, match, argtypes, info, flag, state;
        allow_typevars)
    item === nothing && return false
    push!(cases, InliningCase(match.spec_types, item))
    return true
end

function semiconcrete_result_item(result::SemiConcreteResult,
        @nospecialize(info::CallInfo), flag::UInt32, state::InliningState)
    code = result.edge
    mi = get_ci_mi(code)
    et = InliningEdgeTracker(state)
    add_inlining_edge!(et, code)
    add_inference_proof!(et.edges, inference_proof(result), code)

    if (!OptimizationParams(state.interp).inlining || is_stmt_noinline(flag) ||
        # For `NativeInterpreter`, `SemiConcreteResult` may be produced for
        # a `@noinline`-declared method when it's marked as `@constprop :aggressive`.
        # Suppress the inlining here (unless inlining is requested at the callsite).
        (is_declared_noinline(mi.def::Method) && !is_stmt_inline(flag)))
        return compileable_specialization(code, result.effects, et, info, state)
    end
    src_inlining_policy(state.interp, mi, result.ir, info, flag) ||
        return compileable_specialization(code, result.effects, et, info, state)

    body = result.ir
    state.unified && isa(body, AbstractEvaluatedBody) && return inlinecallee(mi, body)
    preserve_local_sources = isa(body, IRCode) && OptimizationParams(state.interp).preserve_local_sources
    ir, _, debuginfo = retrieve_ir_for_inlining(mi, semiconcrete_ircode(result), preserve_local_sources)
    state.unified && return inlinecallee(mi, ir, result.spec_info, debuginfo)
    return InliningTodo(mi, ir, result.spec_info, debuginfo, result.effects)
end

function handle_semi_concrete_result!(cases::Vector{InliningCase}, result::SemiConcreteResult,
    match::MethodMatch, @nospecialize(info::CallInfo), flag::UInt32, state::InliningState)
    mi = get_ci_mi(result.edge)
    validate_sparams(mi.sparam_vals) || return false
    item = semiconcrete_result_item(result, info, flag, state)
    item === nothing && return false
    push!(cases, InliningCase(match.spec_types, item))
    return true
end

function handle_concrete_result!(cases::Vector{InliningCase}, result::ConcreteResult,
    call_edge::Union{Nothing,CodeInstance}, match::MethodMatch,
    @nospecialize(info::CallInfo), state::InliningState)
    case = concrete_result_item(result, call_edge, match, info, state)
    case === nothing && return false
    push!(cases, InliningCase(match.spec_types, case))
    return true
end

may_inline_concrete_result(result::ConcreteResult) =
    isdefined(result, :result) && is_inlineable_constant(result.result)

function concrete_result_item(result::ConcreteResult,
        call_edge::Union{Nothing,CodeInstance}, match::MethodMatch,
        @nospecialize(info::CallInfo), state::InliningState)
    target = result.edge === nothing ? call_edge : result.edge
    target === nothing && (target = specialize_method(match))
    target === nothing && return nothing
    et = InliningEdgeTracker(state)
    add_inlining_edge!(et, target)
    add_inference_proof!(et.edges, inference_proof(result), target)
    if !may_inline_concrete_result(result)
        return compileable_specialization(target, result.effects, et, info, state)
    end
    # a successful concrete evaluation may retain the `:inaccessiblememonly` taint of the call
    # (see `_concrete_eval_call`), which doesn't matter for replacing it with the constant
    @assert Effects(result.effects; inaccessiblememonly=ALWAYS_TRUE) === EFFECTS_TOTAL
    return ConstantCase(quoted(result.result))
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

# What SROA has to know to run a finalizer early: `svec(true, code)`, inline it; `svec(false, code)`, call it;
# `svec(nothing)`, there is nothing to do; `svec()`, leave it alone
function finalizer_resolution(info::FinalizerInfo, sig::Signature, state::InliningState)
    cases = compute_inlining_cases(info.info, #=flag=#UInt32(0), sig, state)
    cases === nothing && return svec()
    cases, all_covered, _ = cases
    if all_covered && length(cases) == 1
        # NOTE we don't return `item1` here so that we don't serialize
        # `Core.Compiler` data structure into the global cache
        item1 = cases[1].item
        if isa(item1, Union{InliningTodo,InlineCallee})
            code = get(code_cache(state), item1.mi, nothing) # COMBAK: this seems like a bad design, can we use stmt_info instead to store the correct info?
            code isa CodeInstance && return svec(true, code)
        elseif isa(item1, InvokeCase) && item1.invoke isa CodeInstance
            # like handle_task_call!, an uncached MethodInstance is unusable here, since
            # `try_resolve_finalizer!` requires a CodeInstance in this argument position
            return svec(false, item1.invoke)
        elseif isa(item1, ConstantCase)
            return svec(nothing)
        end
    end
    return svec()
end

function invoke_expr_item(edge::Union{MethodInstance,CodeInstance}, @nospecialize(info::CallInfo), flag::UInt32,
                          state::InliningState)
    mi = isa(edge, MethodInstance) ? edge : get_ci_mi(edge::CodeInstance)
    call_result = nothing
    let info = info
        info isa MethodResultPure && (info = info.info)
        if isa(info, InvokeCallInfo)
            call_result = info.result
        elseif isa(info, MethodMatchInfo)
            # We didn't preserve the converted info when inserting :invoke node so we cannot recover this with accuracy.
            # Since that info isn't used, but this is enough for the "apply `ssa_inlining_pass` multiple times" test
            if length(info.edges) == length(info.results) == 1
                call_result = getresult(info, 1)
            end
        end
    end
    # A call that inference has evaluated can still be an `:invoke`, if it throws. That result has no source to inline.
    call_result isa LocalInferenceResult || (call_result = nothing)
    return resolve_todo(mi, call_result, edge, info, flag, state)
end

# A constant as `SomeCase`, or the number of the operand that takes the place of the call, or `nothing`.
# `sameargs`: are there four operands, and the last two are the same?
function early_special_case(flag::UInt32, @nospecialize(type), sig::Signature, sameargs::Bool, state::InliningState)
    OptimizationParams(state.interp).inlining || return nothing
    (; f, argtypes) = sig

    if isa(type, Const) # || isconstType(type)
        val = type.val
        is_inlineable_constant(val) || return nothing
        if isa(f, IntrinsicFunction)
            if is_pure_intrinsic_infer(f) && has_flag(flag, IR_FLAG_NOTHROW)
                return SomeCase(quoted(val))
            end
        elseif contains_is(_PURE_BUILTINS, f)
            return SomeCase(quoted(val))
        elseif contains_is(_EFFECT_FREE_BUILTINS, f)
            if has_flag(flag, IR_FLAG_NOTHROW)
                return SomeCase(quoted(val))
            end
        end
    end
    if f === compilerbarrier
        # check if this `compilerbarrier` has already imposed a barrier on abstract interpretation
        # so that it can be eliminated here
        length(argtypes) == 3 || return nothing
        setting = argtypes[2]
        isa(setting, Const) || return nothing
        setting = setting.val
        isa(setting, Symbol) || return nothing
        # setting === :const || setting === :type barrier const evaluation,
        # so they can't be eliminated at IPO time
        setting === :conditional || return nothing
        # barriered successfully already, eliminate it
        return 3
    elseif f === Core.ifelse && length(argtypes) == 4
        cond = argtypes[2]
        if isa(cond, Const)
            if cond.val === true
                return 3
            elseif cond.val === false
                return 4
            end
        elseif sameargs && ⊑(optimizer_lattice(state.interp), cond, Bool)
            return 3
        end
    elseif (f === Core.task_result_type && length(argtypes) == 2 &&
            ⊑(optimizer_lattice(state.interp), argtypes[2], Task))
        return SomeCase(quoted(instanceof_tfunc(type)[1]))
    end
    return nothing
end

# A constant as `SomeCase`, or which of the functions it is whose body the caller has to write down, or `nothing`
function late_special_case(flag::UInt32, @nospecialize(type), sig::Signature, state::InliningState)
    OptimizationParams(state.interp).inlining || return nothing
    (; f, argtypes) = sig
    if length(argtypes) == 3 && f === Core.:(!==)
        # special-case inliner for !== that precedes _methods_by_ftype union splitting
        # and that works, even though inference generally avoids inferring the `!==` Method
        return isa(type, Const) ? SomeCase(quoted(type.val)) : f
    elseif length(argtypes) == 3 && f === Core.:(>:)
        # special-case inliner for issupertype
        # that works, even though inference generally avoids inferring the `>:` Method
        return isa(type, Const) && has_flag(flag, IR_FLAG_NOTHROW) ? SomeCase(quoted(type.val)) : f
    elseif f === TypeVar && 2 <= length(argtypes) <= 4 && ⊑(optimizer_lattice(state.interp), argtypes[2], Symbol)
        return f
    elseif f === UnionAll && length(argtypes) == 3 && ⊑(optimizer_lattice(state.interp), argtypes[2], TypeVar)
        return f
    elseif is_return_type(f)
        if isconstType(type)
            return SomeCase(quoted(type_parameter(type)))
        elseif isa(type, Const)
            return SomeCase(quoted(type.val))
        end
    end
    return nothing
end
