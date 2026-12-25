# This file is a part of Julia. License is MIT: https://julialang.org/license

#############
# constants #
#############

const SLOT_ASSIGNEDONCE = 16 # slot is assigned to only once
# const SLOT_CALLED      = 64

# NOTE make sure to sync the flag definitions below with julia.h and `jl_code_info_set_ir` in method.c

const IR_FLAG_NULL        = zero(UInt32)
# This statement is marked as @inbounds by user.
# If replaced by inlining, any contained boundschecks may be removed.
const IR_FLAG_INBOUNDS    = one(UInt32) << 0
# This statement is marked as @inline by user
const IR_FLAG_INLINE      = one(UInt32) << 1
# This statement is marked as @noinline by user
const IR_FLAG_NOINLINE    = one(UInt32) << 2
# This statement is proven :consistent
const IR_FLAG_CONSISTENT  = one(UInt32) << 3
# This statement is proven :effect_free
const IR_FLAG_EFFECT_FREE = one(UInt32) << 4
# This statement is proven :nothrow
const IR_FLAG_NOTHROW     = one(UInt32) << 5
# This statement is proven :terminates_globally
const IR_FLAG_TERMINATES  = one(UInt32) << 6
#const IR_FLAG_TERMINATES_LOCALLY = one(UInt32) << 7
#const IR_FLAG_NOTASKSTATE = one(UInt32) << 8
#const IR_FLAG_INACCESSIBLEMEM = one(UInt32) << 9
const IR_FLAG_NOUB        = one(UInt32) << 10
#const IR_FLAG_NOUBINIB   = one(UInt32) << 11
#const IR_FLAG_CONSISTENTOVERLAY = one(UInt32) << 12
# This statement is :nortcall
const IR_FLAG_NORTCALL = one(UInt32) << 13
# This statement is proven :reset_safe
const IR_FLAG_RESET_SAFE = one(UInt32) << 14
# An optimization pass has updated this statement in a way that may
# have exposed information that inference did not see. Re-running
# inference on this statement may be profitable.
const IR_FLAG_REFINED     = one(UInt32) << 16
# This statement has no users and may be deleted if flags get refined to IR_FLAGS_REMOVABLE
const IR_FLAG_UNUSED      = one(UInt32) << 17
# TODO: Both of these next two should eventually go away once
# This statement is :effect_free == EFFECT_FREE_IF_INACCESSIBLEMEMONLY
const IR_FLAG_EFIIMO      = one(UInt32) << 18
# This statement is :inaccessiblememonly == INACCESSIBLEMEM_OR_ARGMEMONLY
const IR_FLAG_INACCESSIBLEMEM_OR_ARGMEM = one(UInt32) << 19
# This statement is :reset_safe == RESET_SAFE_IF_INACCESSIBLEMEMONLY
const IR_FLAG_RSIIMO      = one(UInt32) << 20

const NUM_IR_FLAGS = 3 # sync with julia.h

const IR_FLAGS_EFFECTS =
    IR_FLAG_CONSISTENT | IR_FLAG_EFFECT_FREE | IR_FLAG_NOTHROW |
    IR_FLAG_TERMINATES | IR_FLAG_NOUB | IR_FLAG_NORTCALL | IR_FLAG_RESET_SAFE

const IR_FLAGS_REMOVABLE = IR_FLAG_EFFECT_FREE | IR_FLAG_NOTHROW | IR_FLAG_TERMINATES

# N.B.: RSIIMO is deliberately not included: `has_flag` requires all bits, and
# nothing consumes an escape-analysis outcome for reset-safety yet. When such
# a consumer exists, it needs its own (RSIIMO | INACCESSIBLEMEM_OR_ARGMEM)
# qualification, not membership in this conjunction.
const IR_FLAGS_NEEDS_EA = IR_FLAG_EFIIMO | IR_FLAG_INACCESSIBLEMEM_OR_ARGMEM

has_flag(curr::UInt32, flag::UInt32) = (curr & flag) == flag

function iscallstmt(@nospecialize stmt)
    stmt isa Expr || return false
    head = stmt.head
    return head === :call || head === :invoke || head === :foreigncall || head === :foreignglobal
end

function flags_for_effects(effects::Effects)
    flags = zero(UInt32)
    if is_consistent(effects)
        flags |= IR_FLAG_CONSISTENT
    end
    if is_effect_free(effects)
        flags |= IR_FLAG_EFFECT_FREE
    elseif is_effect_free_if_inaccessiblememonly(effects)
        flags |= IR_FLAG_EFIIMO
    end
    # N.B.: Inference does not yet model `reset_safe` separately from
    # `effect_free`, so until it does, only statements that are additionally
    # proven effect-free may be treated as reset-safe (execution can safely
    # be reset across them, since they have no externally visible effects).
    # This flag describes the statement's IPO contract only: machinery the
    # runtime inserts implicitly to execute it (allocation, write barriers,
    # runtime library calls), whose frames must never be abandoned
    # asynchronously, is handled separately by eagerly dropping the published
    # reset context around it (see llvm-cancellation-lowering.cpp).
    if is_reset_safe(effects) && is_effect_free(effects)
        flags |= IR_FLAG_RESET_SAFE
    elseif is_reset_safe_if_inaccessiblememonly(effects) && is_effect_free_if_inaccessiblememonly(effects)
        flags |= IR_FLAG_RSIIMO
    end
    if is_nothrow(effects)
        flags |= IR_FLAG_NOTHROW
    end
    if is_terminates(effects)
        flags |= IR_FLAG_TERMINATES
    end
    if is_inaccessiblemem_or_argmemonly(effects)
        flags |= IR_FLAG_INACCESSIBLEMEM_OR_ARGMEM
    end
    if is_noub(effects)
        flags |= IR_FLAG_NOUB
    end
    if is_nortcall(effects)
        flags |= IR_FLAG_NORTCALL
    end
    return flags
end

const TOP_TUPLE = GlobalRef(Core, :tuple)

inlining_cost(@nospecialize src) =
    src isa Union{MaybeCompressed,UInt8} ? ccall(:jl_ir_inlining_cost, InlineCostType, (Any,), src) : MAX_INLINE_COST
is_inlineable(@nospecialize src) = inlining_cost(src) != MAX_INLINE_COST
set_inlineable!(src::CodeInfo, val::Bool) =
    src.inlining_cost = (val ? MIN_INLINE_COST : MAX_INLINE_COST)

function inline_cost_clamp(x::Int)
    x > MAX_INLINE_COST && return MAX_INLINE_COST
    x < MIN_INLINE_COST && return MIN_INLINE_COST
    x = ccall(:jl_encode_inlining_cost, UInt8, (InlineCostType,), x)
    x = ccall(:jl_decode_inlining_cost, InlineCostType, (UInt8,), min(x, 0xfe)) # 0xff means never inline
    return x
end

const SRC_FLAG_DECLARED_INLINE = 0x1
const SRC_FLAG_DECLARED_NOINLINE = 0x2

is_declared_inline(@nospecialize src::MaybeCompressed) =
    ccall(:jl_ir_flag_inlining, UInt8, (Any,), src) == SRC_FLAG_DECLARED_INLINE

is_declared_noinline(@nospecialize src::MaybeCompressed) =
    ccall(:jl_ir_flag_inlining, UInt8, (Any,), src) == SRC_FLAG_DECLARED_NOINLINE

#####################
# OptimizationState #
#####################

# return whether this src should be inlined. If so, retrieve_ir_for_inlining must return an IRCode from it

function src_inlining_policy(interp::AbstractInterpreter, mi::MethodInstance,
    @nospecialize(src), @nospecialize(info::CallInfo), stmt_flag::UInt32)
    # If we have a generator, but we can't invoke it (because argument type information is lacking),
    # don't inline so we defer its invocation to runtime where we'll have precise type information.
    if isa(mi.def, Method) && hasgenerator(mi)
        may_invoke_generator(mi) || return false
    end
    return src_inlining_policy(interp, src, info, stmt_flag)
end

function src_inlining_policy(::AbstractInterpreter,
    @nospecialize(src), @nospecialize(info::CallInfo), stmt_flag::UInt32)
    isa(src, OptimizationState) && (src = src.src)
    if isa(src, MaybeCompressed)
        src_inlineable = is_stmt_inline(stmt_flag) || is_inlineable(src)
        return src_inlineable
    elseif isa(src, Union{IRCode,AbstractEvaluatedBody})
        return true
    end
    @assert !isa(src, CodeInstance) # handled by caller
    return false
end

struct InliningState{Interp<:AbstractInterpreter}
    edges::Vector{Any}
    interp::Interp
    opt_cache::IdDict{MethodInstance,CodeInstance}
    unified::Bool # are callees wanted as `UnifiedIR`?
end
InliningState(edges::Vector{Any}, interp::AbstractInterpreter, opt_cache::IdDict{MethodInstance,CodeInstance}) =
    InliningState(edges, interp, opt_cache, false)
function InliningState(sv::InferenceState, interp::AbstractInterpreter,
                       opt_cache::IdDict{MethodInstance,CodeInstance}=IdDict{MethodInstance,CodeInstance}())
    return InliningState(sv.edges, interp, opt_cache)
end
function InliningState(interp::AbstractInterpreter,
                       opt_cache::IdDict{MethodInstance,CodeInstance}=IdDict{MethodInstance,CodeInstance}())
    return InliningState(Any[], interp, opt_cache)
end

struct OptimizerCache{CodeCache}
    cache::CodeCache
    opt_cache::IdDict{MethodInstance,CodeInstance}
    function OptimizerCache(
        cache::CodeCache,
        opt_cache::IdDict{MethodInstance,CodeInstance}) where CodeCache
        return new{CodeCache}(cache, opt_cache)
    end
end
function get((; cache, opt_cache)::OptimizerCache, mi::MethodInstance, default)
    if haskey(opt_cache, mi)
        return opt_cache[mi] # this is incomplete right now, but will be finished (by finish_cycle) before caching anything
    end
    return get(cache, mi, default)
end

# get `code_cache(::AbstractInterpreter)` from `state::InliningState`
function code_cache(state::InliningState)
    cache = code_cache(state.interp)
    return OptimizerCache(cache, state.opt_cache)
end

mutable struct OptimizationResult
    ir::Union{IRCode,UnifiedIR.IR} # an `IRCode`, but for an interpreter with `keepsregions`
    inline_flag::UInt8
    simplified::Bool # indicates whether the IR was processed with `cfg_simplify!`
end

mutable struct OptimizationState{Interp<:AbstractInterpreter}
    linfo::MethodInstance
    src::CodeInfo
    optresult::Union{Nothing, OptimizationResult}
    stmt_info::Vector{CallInfo}
    mod::Module
    sptypes::Vector{VarState}
    slottypes::Vector{Any}
    inlining::InliningState{Interp}
    cfg::CFG
    unreachable::BitSet
    bb_states::Vector{Union{Nothing,BBEntryState}}
    insert_coverage::Bool
    # The inferred body if inference worked on `UnifiedIR`, until the passes have run: they start here. Unless `iscoderead`, all that
    # is said of statements above is about the rows of the `Source`, and `src` is no code before `ir_to_codeinf!`.
    inferred::Union{Nothing,UnifiedIR.IR}
end
function OptimizationState(sv::InferenceState, interp::AbstractInterpreter,
                           opt_cache::IdDict{MethodInstance,CodeInstance}=IdDict{MethodInstance,CodeInstance}())
    inlining = InliningState(sv, interp, opt_cache)
    regions = regionstate(interp, sv)
    inferred = regions === nothing ? nothing : hascode(sv) ? regions.inferred : inferred_ir(interp, sv)
    return OptimizationState(sv.linfo, sv.src, nothing, sv.stmt_info, sv.mod,
                             sv.sptypes, sv.slottypes, inlining, sv.cfg,
                             sv.unreachable, sv.bb_states, sv.insert_coverage, inferred)
end
function OptimizationState(mi::MethodInstance, src::CodeInfo, interp::AbstractInterpreter,
                           opt_cache::IdDict{MethodInstance,CodeInstance}=IdDict{MethodInstance,CodeInstance}())
    # prepare src for running optimization passes if it isn't already
    nssavalues = src.ssavaluetypes
    if nssavalues isa Int
        src.ssavaluetypes = Any[ Any for _ = 1:nssavalues ]
    else
        nssavalues = length(src.ssavaluetypes::Vector{Any})
    end
    sptypes = sptypes_from_meth_instance(mi)
    nslots = length(src.slotflags)
    slottypes = src.slottypes
    if slottypes === nothing
        slottypes = Any[ Any for _ = 1:nslots ]
    end
    stmt_info = CallInfo[ NoCallInfo() for _ = 1:nssavalues ]
    # cache some useful state computations
    def = mi.def
    mod = isa(def, Method) ? def.module : def
    # Allow using the global MI cache, but don't track edges.
    # This method is mostly used for unit testing the optimizer
    inlining = InliningState(interp, opt_cache)
    cfg = compute_basic_blocks(src.code)
    unreachable = BitSet()
    nbbstate = zeros(Int, nslots)
    bb_states = Union{BBEntryState,Nothing}[
        BBEntryState(VarState[
            # Conservatively assume non-argument slots may be undefined at
            # entry (matching inference's initial state); slotflags carry no
            # trustworthy used-undef information.
            VarState(slottypes[slot], typemin(Int), slot > Int(src.nargs))
            for slot = 1:nslots
        ], nbbstate)
        for _ = 1:length(cfg.blocks)]
    return OptimizationState(mi, src, nothing, stmt_info, mod, sptypes, slottypes, inlining, cfg, unreachable, bb_states, false, nothing)
end
function OptimizationState(mi::MethodInstance, interp::AbstractInterpreter)
    world = get_inference_world(interp)
    src = retrieve_code_info(mi, world)
    src === nothing && return nothing
    return OptimizationState(mi, src, interp)
end

function argextype end # imported by EscapeAnalysis
function argextype_widened end # imported by EscapeAnalysis
function try_compute_field end # imported by EscapeAnalysis

include("ssair/heap.jl")
include("ssair/slot2ssa.jl")
include("ssair/inlining.jl")
include("ssair/inline_ircode.jl")
include("ssair/verify.jl")
include("ssair/legacy.jl")
include("ssair/EscapeAnalysis.jl")
include("ssair/passes.jl")
include("ssair/ircode_passes.jl")
include("ssair/irinterp.jl")
include("ssair/ipo_ircode.jl")

function ir_to_codeinf!(opt::OptimizationState{I}, frame::InferenceState{I}, edges::SimpleVector) where {I<:AbstractInterpreter}
    ir_to_codeinf!(opt, edges, compute_inlining_cost(frame.interp::I, frame.result, opt.optresult))
end

function ir_to_codeinf!(opt::OptimizationState, edges::SimpleVector, inlining_cost::InlineCostType)
    src = ir_to_codeinf!(opt, edges)
    src.inlining_cost = inlining_cost
    src
end

function ir_to_codeinf!(opt::OptimizationState, edges::SimpleVector)
    src = ir_to_codeinf!(opt)
    src.edges = edges
    src
end

function ir_to_codeinf!(opt::OptimizationState)
    (; linfo, src, optresult) = opt
    if optresult === nothing
        return src
    end
    src = ir_to_codeinf!(src, optresult.ir)
    opt.optresult = nothing
    opt.src = src
    maybe_validate_code(linfo, src, "optimized")
    return src
end

function ir_to_codeinf!(src::CodeInfo, ir::IRCode)
    replace_code_newstyle!(src, ir)
    widen_all_consts!(src)
    return src
end

# widen all Const elements in type annotations
function widen_all_consts!(src::CodeInfo)
    ssavaluetypes = src.ssavaluetypes::Vector{Any}
    for i = 1:length(ssavaluetypes)
        ssavaluetypes[i] = widenconst_split(ssavaluetypes[i])
    end

    for i = 1:length(src.code)
        x = src.code[i]
        if isa(x, PiNode)
            src.code[i] = PiNode(x.val, widenconst_split(x.typ))
        end
    end

    return src
end

#########
# logic #
#########

_topmod(sv::OptimizationState) = _topmod(sv.mod)

is_stmt_inline(stmt_flag::UInt32) = has_flag(stmt_flag, IR_FLAG_INLINE)
is_stmt_noinline(stmt_flag::UInt32) = has_flag(stmt_flag, IR_FLAG_NOINLINE)

# `Expr(:new)` throws unless the value of `Targ` is a `DataType`, but a `Type{T}`-typed value
# may be a `UnionAll` or `Union` rep that is `==` to `T` (#61323). So we require the type of
# `Targ` to be a subtype of `DataType`, or `Targ` to be the result of `Core.apply_type` fully
# applying a constant `UnionAll` type constructor whose body is a non-tuple `DataType`.
# Other `Core.apply_type` calls may return something else, e.g. `Core.apply_type(Union, T)`
# returns `T` itself.
function is_new_type_datatype(@nospecialize(atyp), @nospecialize(Targ),
                              src::Union{IRCode,IncrementalCompact})
    widenconst(atyp) <: DataType && return true
    def = apply_type_unionall_def(Targ, src)
    def === nothing && return false
    stmt, body, tvars = def
    isa(body, DataType) && body.name !== Tuple.name || return false
    return length(stmt.args) - 2 == length(tvars)
end

# If `Targ` is defined by a `Core.apply_type` call on a constant `UnionAll` type constructor,
# return the call together with the body of the type constructor and its type variables.
function apply_type_unionall_def(@nospecialize(Targ), src::Union{IRCode,IncrementalCompact})
    isa(Targ, SSAValue) || return nothing
    stmt = src[Targ][:stmt]
    is_known_call(stmt, Core.apply_type, src) || return nothing
    length(stmt.args) ≥ 2 || return nothing
    tc = argextype(stmt.args[2], src)
    isa(tc, Const) || return nothing
    body = tc.val
    isa(body, UnionAll) || return nothing
    tvars = TypeVar[]
    while isa(body, UnionAll)
        push!(tvars, body.var)
        body = body.body
    end
    return stmt::Expr, body, tvars
end

function new_expr_effect_flags(𝕃ₒ::AbstractLattice, args::Vector{Any}, src::Union{IRCode,IncrementalCompact}, pattern_match=nothing)
    Targ = args[1]
    atyp = argextype(Targ, src)
    # `Expr(:new)` of unknown type could raise arbitrary TypeError.
    is_new_type_datatype(atyp, Targ, src) || return (false, false, false)
    typ, isexact = instanceof_tfunc(atyp, true)
    if !isexact
        atyp = unwrap_unionall(widenconst(atyp))
        if isType(atyp) && isTypeDataType(type_parameter(atyp))
            typ = type_parameter(atyp)
        else
            return (false, false, false)
        end
        isabstracttype(typ) && return (false, false, false)
    else
        isconcretedispatch(typ) || return (false, false, false)
    end
    typ = typ::DataType
    datatype_hashiddenfields(typ) && return (false, false, false) # `new` throws
    fcount = datatype_fieldcount(typ)
    fcount === nothing && return (false, false, false)
    # `new` throws on a wrong number of values (see `jl_new_structv`)
    datatype_min_ninitialized(typ) ≤ length(args) - 1 ≤ fcount || return (false, false, false)
    for fidx in 1:(length(args) - 1)
        farg = args[fidx + 1]
        eT = argextype(farg, src)
        fT = fieldtype(typ, fidx)
        if !isexact && has_free_typevars(fT)
            if pattern_match !== nothing && pattern_match(src, typ, fidx, Targ, farg)
                continue
            end
            return (false, false, false)
        end
        ⊑(𝕃ₒ, eT, fT) || return (false, false, false)
    end
    return (false, true, true)
end

# `new_opaque_closure` throws unless the value of `argt` is a tuple `DataType`, but a
# `Type{T}`-typed value may be a `UnionAll` rep that is `==` to `T` (#61323). So we require the
# type of `argt` to be a subtype of `DataType`, or `argt` to be the result of
# `Core.apply_type(Tuple, ...)`, which always returns a tuple `DataType` (or throws).
function is_oc_argt_datatype(@nospecialize(atyp), @nospecialize(argt),
                             src::Union{IRCode,IncrementalCompact})
    widenconst(atyp) <: DataType && return true
    isa(argt, SSAValue) || return false
    stmt = src[argt][:stmt]
    is_known_call(stmt, Core.apply_type, src) || return false
    length(stmt.args) ≥ 2 || return false
    tc = argextype(stmt.args[2], src)
    return isa(tc, Const) && tc.val === Tuple
end

# whether a value of type `t` is known to be a type without free type variables
function is_closed_type_value(@nospecialize t)
    isa(t, Const) && return isa(t.val, Type) && !has_free_typevars(t.val)
    t = widenconst(t)
    return isType(t) && !has_free_typevars(type_parameter(t))
end

# Returns a tuple of `(:consistent, :removable, :nothrow)` flags for a given statement.
function stmt_effect_flags(𝕃ₒ::AbstractLattice, @nospecialize(stmt), @nospecialize(rt), src::Union{IRCode,IncrementalCompact})
    # TODO: We're duplicating analysis from inference here.
    isa(stmt, PiNode) && return (true, true, true)
    isa(stmt, PhiNode) && return (true, true, true)
    isa(stmt, ReturnNode) && return (true, false, true)
    isa(stmt, EnterNode) && return (true, false, true)
    isa(stmt, GotoNode) && return (true, false, true)
    isa(stmt, GotoIfNot) && return (true, false, ⊑(𝕃ₒ, argextype(stmt.cond, src), Bool))
    if isa(stmt, GlobalRef)
        # Modeled more precisely in abstract_eval_globalref. In general, if a
        # GlobalRef was moved to statement position, it is probably not `const`,
        # so we can't say much about it anyway.
        return (false, false, false)
    elseif isa(stmt, Core.BindingPartition)
        # A resolved global read: its effects come from the partition kind.
        (; effects) = abstract_eval_partition_load(partition_owner(stmt), stmt, false)
        return (is_consistent(effects), is_removable_if_unused(effects), is_nothrow(effects))
    elseif isa(stmt, Expr)
        (; head, args) = stmt
        if head === :static_parameter
            # if we aren't certain enough about the type, it might be an UndefVarError at runtime
            sptypes = isa(src, IRCode) ? src.sptypes : src.ir.sptypes
            nothrow = !sptypes[args[1]::Int].undef
            return (true, nothrow, nothrow)
        end
        if head === :call
            f = argextype(args[1], src)
            f = singleton_type(f)
            f === nothing && return (false, false, false)
            if f === Intrinsics.llvmcall
                # TODO: these are not yet linearized
                return (false, false, false)
            end
            isa(f, Builtin) || return (false, false, false)
            # Needs to be handled in inlining to look at the callee effects
            f === Core._apply_iterate && return (false, false, false)
            argtypes = Any[argextype(args[arg], src) for arg in 2:length(args)]
            effects = builtin_effects(𝕃ₒ, f, argtypes, rt)
            consistent = is_consistent(effects)
            effect_free = is_effect_free(effects)
            nothrow = is_nothrow(effects)
            terminates = is_terminates(effects)
            removable = effect_free & nothrow & terminates
            return (consistent, removable, nothrow)
        elseif head === :new
            return new_expr_effect_flags(𝕃ₒ, args, src)
        elseif head === :foreigncall
            effects = foreigncall_effects(stmt) do @nospecialize x
                argextype(x, src)
            end
            consistent = is_consistent(effects)
            effect_free = is_effect_free(effects)
            nothrow = is_nothrow(effects)
            terminates = is_terminates(effects)
            removable = effect_free & nothrow & terminates
            return (consistent, removable, nothrow)
        elseif head === :foreignglobal
            return (false, false, false)
        elseif head === :new_opaque_closure
            length(args) < 5 && return (false, false, false)
            # match the checks `new_opaque_closure` performs at runtime
            atyp = argextype(args[1], src)
            is_oc_argt_datatype(atyp, args[1], src) || return (false, false, false)
            typ, isexact = instanceof_tfunc(atyp)
            isexact || return (false, false, false)
            (isa(typ, DataType) && typ.name === Tuple.name && !has_free_typevars(typ)) ||
                return (false, false, false)
            source = argextype(args[5], src)
            isa(source, Const) || return (false, false, false)
            source = source.val
            (isa(source, Method) && isdefined(source, :source)) || return (false, false, false)
            is_valid_oc_argtype(typ, source) || return (false, false, false)
            rt_lb = argextype(args[2], src)
            rt_ub = argextype(args[3], src)
            (is_closed_type_value(rt_lb) && is_closed_type_value(rt_ub)) ||
                return (false, false, false)
            return (false, true, true)
        elseif head === :inbounds
            return (true, true, true)
        elseif head === :boundscheck || head === :isdefined || head === :the_exception || head === :copyast
            return (false, true, true)
        else
            # e.g. :loopinfo
            return (false, false, false)
        end
    end
    isa(stmt, SlotNumber) && error("unexpected IR elements")
    return (true, true, true)
end

function recompute_effects_flags(𝕃ₒ::AbstractLattice, @nospecialize(stmt), @nospecialize(rt),
                                 src::Union{IRCode,IncrementalCompact})
    flag = IR_FLAG_NULL
    (consistent, removable, nothrow) = stmt_effect_flags(𝕃ₒ, stmt, rt, src)
    if consistent
        flag |= IR_FLAG_CONSISTENT
    end
    if removable
        flag |= IR_FLAGS_REMOVABLE
    elseif nothrow
        flag |= IR_FLAG_NOTHROW
    end
    if !iscallstmt(stmt)
        # There is a bit of a subtle point here, which is that some non-call
        # statements (e.g. PiNode) can be UB, however, we consider it
        # illegal to introduce such statements that actually cause UB (for any
        # input). Ideally that'd be handled at insertion time (TODO), but for
        # the time being just do that here.
        flag |= IR_FLAG_NOUB
    end
    return flag
end

"""
    argextype(x, src::Union{IRCode,IncrementalCompact}) -> t
    argextype(x, src::CodeInfo, sptypes::Vector{VarState}) -> t

Return the type of value `x` in the context of inferred source `src`.
Note that `t` might be an extended lattice element.
Use `widenconst(t)` to get the native Julia type of `x`.
"""
argextype(@nospecialize(x), ir::IRCode, sptypes::Vector{VarState} = ir.sptypes) =
    argextype(x, ir, sptypes, ir.argtypes)
function argextype(@nospecialize(x), compact::IncrementalCompact, sptypes::Vector{VarState} = compact.ir.sptypes)
    isa(x, AnySSAValue) && return types(compact)[x]
    return argextype(x, compact, sptypes, compact.ir.argtypes)
end
function argextype(@nospecialize(x), src::CodeInfo, sptypes::Vector{VarState})
    return argextype(x, src, sptypes, src.slottypes::Union{Vector{Any},Nothing})
end
function argextype(
    @nospecialize(x), src::Union{IRCode,IncrementalCompact,CodeInfo},
    sptypes::Vector{VarState}, slottypes::Union{Vector{Any},Nothing})
    if isa(x, Expr)
        if x.head === :static_parameter
            idx = x.args[1]::Int
            (1 ≤ idx ≤ length(sptypes)) || throw(InvalidIRError())
            return sptypes[idx].typ
        elseif x.head === :boundscheck
            return Bool
        elseif x.head === :copyast
            length(x.args) == 0 && throw(InvalidIRError())
            return argextype(x.args[1], src, sptypes, slottypes)
        end
        Core.println("argextype called on Expr with head ", x.head,
                     " which is not valid for IR in argument-position.")
        @assert false
    elseif isa(x, SlotNumber)
        slottypes === nothing && return Any
        (1 ≤ x.id ≤ length(slottypes)) || throw(InvalidIRError())
        return slottypes[x.id]
    elseif isa(x, SSAValue)
        return abstract_eval_ssavalue(x, src)
    elseif isa(x, Argument)
        slottypes === nothing && return Any
        (1 ≤ x.n ≤ length(slottypes)) || throw(InvalidIRError())
        return slottypes[x.n]
    elseif isa(x, QuoteNode)
        return Const(x.value)
    elseif isa(x, GlobalRef)
        return globalref_rt(x, src)
    elseif isa(x, Core.BindingPartition)
        return partition_rt(x)
    elseif isa(x, PhiNode) || isa(x, PhiCNode) || isa(x, UpsilonNode)
        return Any
    elseif isa(x, PiNode)
        return x.typ
    else
        return Const(x)
    end
end

# `widenconst(argextype(x, src, ...))` without the throwaway `Const` for GlobalRef args.
@inline function argextype_widened(@nospecialize(x),
        src::Union{IRCode,IncrementalCompact,CodeInfo}, sptypes::Vector{VarState})
    isa(x, GlobalRef) && return globalref_rt_widened(x, src)
    isa(x, Core.BindingPartition) && return partition_rt_widened(x)
    return widenconst_split(argextype(x, src, sptypes))
end
@inline argextype_widened(@nospecialize(x), ir::IRCode) = argextype_widened(x, ir, ir.sptypes)
@inline argextype_widened(@nospecialize(x), compact::IncrementalCompact) =
    argextype_widened(x, compact, compact.ir.sptypes)
function abstract_eval_ssavalue(s::SSAValue, src::CodeInfo)
    ssavaluetypes = src.ssavaluetypes
    if ssavaluetypes isa Int
        (1 ≤ s.id ≤ ssavaluetypes) || throw(InvalidIRError())
        return Any
    else
        return abstract_eval_ssavalue(s, ssavaluetypes::Vector{Any})
    end
end
abstract_eval_ssavalue(s::SSAValue, src::Union{IRCode,IncrementalCompact}) = types(src)[s]

"""
    finishopt!(interp::AbstractInterpreter, opt::OptimizationState, ir::IRCode)

Called at the end of optimization to store the resulting IR back into the OptimizationState.
"""
function finishopt!(::AbstractInterpreter, opt::OptimizationState, ir::Union{IRCode,UnifiedIR.IR})
    opt.optresult = OptimizationResult(ir, ccall(:jl_ir_flag_inlining, UInt8, (Any,), opt.src), false)
    return nothing
end

struct GetNativeEscapeCache{CodeCache}
    code_cache::CodeCache
    GetNativeEscapeCache(code_cache::CodeCache) where CodeCache = new{CodeCache}(code_cache)
end
GetNativeEscapeCache(interp::AbstractInterpreter) = GetNativeEscapeCache(code_cache(interp))
function ((; code_cache)::GetNativeEscapeCache)(codeinst::Union{CodeInstance,MethodInstance})
    if codeinst isa MethodInstance
        codeinst = get(code_cache, codeinst, nothing)
        codeinst === nothing && return false
    end
    argescapes = traverse_analysis_results(codeinst) do @nospecialize result
        return result isa EscapeAnalysis.ArgEscapeCache ? result : nothing
    end
    if argescapes !== nothing
        return argescapes
    end
    effects = codeinst isa CodeInstance ? decode_effects(codeinst.ipo_purity_bits) : codeinst.ipo_effects
    if is_effect_free(effects) && is_inaccessiblememonly(effects)
        # We might not have run EA on simple frames without any escapes (e.g. when optimization
        # is skipped when result is constant-folded by abstract interpretation). If those
        # frames aren't inlined, the accuracy of EA for caller context takes a big hit.
        # This is a HACK to avoid that, but obviously, a more comprehensive fix would be ideal.
        return true
    end
    return false
end

function is_ipo_dataflow_analysis_profitable(effects::Effects)
    return !(is_consistent(effects) && is_effect_free(effects) &&
             is_nothrow(effects) && is_noub(effects))
end

"""
    keepsregions(interp)::Bool

May what the optimizer makes stay `UnifiedIR` until it is stored? Not for an interpreter of a package: it may have methods of
`ipo_dataflow_analysis!`, `finishopt!` and `src_inlining_policy` that expect an `IRCode`, and read that of a `SemiConcreteResult`.
"""
keepsregions(::AbstractInterpreter) = false
keepsregions(::NativeInterpreter) = true

# run the optimization work
function optimize(interp::AbstractInterpreter, opt::OptimizationState{I}, caller::InferenceResult) where {I<:AbstractInterpreter}
    @zone "CC: OPTIMIZER" ir = run_passes(opt.src, opt, nothing, keepsregions(interp))
    opt.inferred = nothing # a local result keeps `opt`
    if isa(ir, UnifiedIR.IR) || !keepsregions(interp)
        ipo_dataflow_analysis!(interp, opt, ir, caller)
        finishopt!(interp, opt, ir)
    else # refused, or without `unified`
        apart(ipo_dataflow_analysis!)(interp, opt, ir, caller)
        apart(finishopt!)(interp, opt, ir)
    end
    return nothing
end

"""
    run_passes_ipo_safe(ci::CodeInfo, sv::OptimizationState, optimize_until=nothing)::IRCode

The inferred code `ci` after all passes of the optimizer, or after the pass `optimize_until`: its name or its number in
`pass_names(sv.inlining.interp)`.
"""
run_passes_ipo_safe(ci::CodeInfo, sv::OptimizationState, optimize_until::Union{Nothing, Int, String} = nothing) =
    run_passes(ci, sv, optimize_until, false)::IRCode

# With `regions` the result is the `UnifiedIR` if the passes on that have made it.
function run_passes(ci::CodeInfo, sv::OptimizationState, optimize_until::Union{Nothing, Int, String}, regions::Bool)
    OptimizationParams(sv.inlining.interp).unified || return apart(run_ircode_passes)(ci, sv, optimize_until)::IRCode
    stage = stagenumber(optimize_until)
    ir = run_unified_passes(ci, sv, stage, regions)
    ir === nothing && return apart(run_ircode_passes)(ci, sv, ircode_stage(stage))::IRCode
    stage == STAGE_ALL && verify_passes(ir, sv)
    return ir
end

"The names of the passes that the optimizer runs for `interp`, in their order."
pass_names(interp::AbstractInterpreter) = OptimizationParams(interp).unified ? UNIFIED_PASS_NAMES : ALL_PASS_NAMES

function verify_passes(ir::Union{IRCode,UnifiedIR.IR}, sv::OptimizationState)
    is_asserts() || return nothing
    @zone "CC: VERIFY_3" begin
        isa(ir, UnifiedIR.IR) && (ir = export_ircode(ir))
        verify_ir(ir, true, false, optimizer_lattice(sv.inlining.interp), sv.linfo)
        verify_linetable(ir.debuginfo, length(ir.stmts))
    end
    return nothing
end

# Narrow the validity of the code being optimized to `valid_worlds`, the optimizer's
# counterpart of `update_valid_age!`. `sv.src` carries the frame's `valid_worlds` at this
# point (set by `finishinfer!`), and `finish_nocycle`/`finish_cycle` intersect it back into
# the frame after optimization.
function narrow_valid_worlds!(sv::OptimizationState, world::UInt, valid_worlds::WorldRange)
    src = sv.src
    valid_worlds = intersect(world_range(src), valid_worlds)
    if !(world in valid_worlds)
        error("invalid age range update")
    end
    src.min_world = first(valid_worlds)
    src.max_world = last(valid_worlds)
    return valid_worlds
end

# Resolve a read of `g` to a leaf `Core.BindingPartition` that fully captures the behavior.
# Return the leaf partition to use, the leaf binding it belongs to, whether `getglobal` would
# deprecation-warn for this access, and whether the walk crossed an import (determining the
# name to use for errors).
const ResolvedRead = Tuple{Core.BindingPartition,Core.Binding,Bool,Bool}

function reformulate_read(g::GlobalRef, sv::OptimizationState, world::UInt, edges::Vector{Any},
                          cache::IdDict{Core.Binding,Union{ResolvedRead,Nothing}})
    binding = convert(Core.Binding, g)
    haskey(cache, binding) && return cache[binding]
    p = resolve_read(g, binding, world)
    if p !== nothing
        push!(edges, binding)
        valid_worlds, _ = binding_access_range(g, WorldWithRange(world, world_range(sv.src)), false)
        narrow_valid_worlds!(sv, world, valid_worlds)
    end
    cache[binding] = p
    return p
end

function resolve_read(g::GlobalRef, binding::Core.Binding, world::UInt)
    # A world-1 constant (builtin/intrinsic/core type) is immutable: leave it as a bare
    # `GlobalRef` for codegen to embed directly, with no `BindingPartition` and no edge.
    world1_const(g) && return nothing
    partition = lookup_binding_partition(world, binding)
    access = walk_binding_partition(binding, partition, world, false).second
    leaf_binding, leaf, depwarn = access.binding, access.partition, access.depwarn
    kind = binding_kind(leaf)
    # Freeze only what codegen embeds by value (a real constant) or by slot (a typed global,
    # whose identity `binding_access_key` tracks). A backdated constant is neither: inference
    # types it as an untyped global, which keeps it as a runtime `getglobal` and also keeps
    # the backdate admonition.
    # `PARTITION_KIND_DECLARED` (an untyped `global x`) is notably also omitted here, per the comment in `binding_access_key`.
    if !(is_defined_const_binding(kind) && kind !== PARTITION_KIND_BACKDATED_CONST) &&
       kind !== PARTITION_KIND_GLOBAL
        return nothing
    end
    # `leaf_binding !== binding` means the walk crossed an import, so the leaf no longer names
    # the access the source asked for in UndefVarError. That only matters for a leaf that can
    # actually be undefined (not a constant).
    return (leaf, leaf_binding, depwarn, kind === PARTITION_KIND_GLOBAL && leaf_binding !== binding)
end

# The store counterpart of `reformulate_read`.
# `PARTITION_KIND_DECLARED` (an untyped `global x`) is notably omitted here per the comment in `binding_access_key`.
function reformulate_write(g::GlobalRef, sv::OptimizationState, world::UInt, edges::Vector{Any},
                           cache::IdDict{Core.Binding,Union{Core.BindingPartition,Nothing}})
    binding = convert(Core.Binding, g)
    haskey(cache, binding) && return cache[binding]
    partition = lookup_binding_partition(world, binding)
    p = binding_kind(partition) === PARTITION_KIND_GLOBAL ? partition : nothing
    if p !== nothing
        push!(edges, binding)
        valid_worlds, _ = binding_access_range(g, WorldWithRange(world, world_range(sv.src)), true)
        narrow_valid_worlds!(sv, world, valid_worlds)
    end
    cache[binding] = p
    return p
end

"May a `code_coverage_effect` stand before this statement? Not among phi nodes, and not between a call that throws and the `unreachable` behind it."
maycover(@nospecialize(stmt)) =
    !(isa(stmt, PhiNode) || isa(stmt, PhiCNode) || isunreachable(stmt))
isunreachable(@nospecialize(stmt)) = isa(stmt, ReturnNode) && !isdefined(stmt, :val)

function changed_lineinfo(di::DebugInfo, codeloc::Int, prevloc::Int)
    while true
        next = getdebugidx(di, codeloc)
        line = next[1]
        line < 0 && return false # invalid info
        line == 0 && next[2] == 0 && return false # no new info
        prevloc <= 0 && return true # no old info
        prev = getdebugidx(di, prevloc)
        next === prev && return false # exactly identical
        prevline = prev[1]
        prevline < 0 && return true # previous invalid info, now valid
        edge = next[2]
        edge === prev[2] || return true # change to this edge
        linetable = di.linetable
        # check for change to line number here
        if !(linetable isa DebugInfo) || line == 0
            line == prevline || return true
        else
            changed_lineinfo(linetable, Int(line), Int(prevline)) && return true
        end
        # check for change to edge here
        edge == 0 && return false # no edge here
        di = di.edges[Int(edge)]::DebugInfo
        codeloc = Int(next[3])
        prevloc = Int(prev[3])
    end
end

## Computing the cost of a function body

# saturating sum and product (inputs are non-negative), prevents overflow with typemax(Int)
plus_saturate(x::Int, y::Int) = max(x, y, x+y)
times_saturate(x::Int, y::Int) = x == 0 || y <= typemax(Int) ÷ x ? x * y : typemax(Int)

# known return type
isknowntype(@nospecialize T) = (T === Union{}) || isa(T, Const) || isconcretetype(widenconst(T))

function statement_cost(ex::Expr, line::Int, src::Union{CodeInfo, IRCode}, sptypes::Vector{VarState},
                        params::OptimizationParams)
    #=const=# UNKNOWN_CALL_COST = 20
    head = ex.head
    if is_meta_expr_head(head)
        return 0
    elseif head === :call
        farg = ex.args[1]
        ftyp = argextype(farg, src, sptypes)
        if ftyp === IntrinsicFunction && farg isa SSAValue
            # if this comes from code that was already inlined into another function,
            # Consts have been widened. try to recover in simple cases.
            farg = isa(src, CodeInfo) ? src.code[farg.id] : src[farg][:stmt]
            if isa(farg, GlobalRef) || isa(farg, QuoteNode) || isa(farg, IntrinsicFunction) || isexpr(farg, :static_parameter)
                ftyp = argextype(farg, src, sptypes)
            end
        end
        f = singleton_type(ftyp)
        if isa(f, IntrinsicFunction)
            iidx = Int(reinterpret(Int32, f::IntrinsicFunction)) + 1
            if isassigned(T_IFUNC, iidx)
                minarg, maxarg, = T_IFUNC[iidx]
                nargs = length(ex.args)
                if minarg <= nargs - 1 <= maxarg
                    # With mostly constant arguments, many Intrinsics tend to become very cheap
                    # and are likely to combine with the operations around them,
                    # so reduce their cost by half.
                    cost = T_IFUNC_COST[iidx]
                    if cost == 0 || nargs < 3 || f === Intrinsics.llvmcall
                        # llvmcall holds malformed IR, so argextype will crash on it
                        return cost
                    end
                    nconst = 0
                    for i = 2:nargs
                        aty = widenconditional(argextype(ex.args[i], src, sptypes))
                        aty′ = widenconst_split(aty)
                        if !isdispatchelem(aty′)
                            return cost
                        end
                        nconst += aty isa Const && isconcretedispatch(aty′)
                    end
                    if nconst > 0 && nconst + 2 >= nargs
                        cost = (cost - 1) ÷ 2
                    end
                    return cost
                end
            end
            # unknown/unhandled intrinsic: hopefully the caller gets a slightly better answer after the inlining
            return UNKNOWN_CALL_COST
        end
        if isa(f, Builtin) && f !== invoke
            # The efficiency of operations like a[i] and s.b
            # depend strongly on whether the result can be
            # inferred, so check the type of ex
            if f === Core.getfield || f === Core.tuple || f === Core.getglobal
                # we might like to penalize non-inferrability, but
                # tuple iteration/destructuring makes that impossible
                # return plus_saturate(argcost, isknowntype(extyp) ? 1 : params.inline_nonleaf_penalty)
                return 0
            elseif (f === Core.memoryrefget || f === Core.const_memoryrefget || f === Core.memoryref_isassigned || f === Core.unsafe_memoryrefload) && length(ex.args) >= 3
                atyp = argextype(ex.args[2], src, sptypes)
                return isknowntype(atyp) ? 1 : params.inline_nonleaf_penalty
            elseif (f === Core.memoryrefset! || f === Core.unsafe_memoryrefstore!) && length(ex.args) >= 3
                atyp = argextype(ex.args[2], src, sptypes)
                return isknowntype(atyp) ? 5 : params.inline_nonleaf_penalty
            elseif f === Core.memoryrefunset! && length(ex.args) >= 3
                atyp = argextype(ex.args[2], src, sptypes)
                return isknowntype(atyp) ? 5 : params.inline_nonleaf_penalty
            elseif f === typeassert && length(ex.args) == 3 && isconstType(argextype_widened(ex.args[3], src, sptypes))
                return 1
            elseif f === Core._apply_iterate && length(ex.args) >= 3
                fa = singleton_type(argextype(ex.args[3], src, sptypes))
                if !isa(fa, Builtin) || fa === invoke
                    extyp = line == -1 ? Any : argextype(SSAValue(line), src, sptypes)
                    return extyp === Union{} ? 0 : params.inline_nonleaf_penalty
                end
            end
            fidx = find_tfunc(f)
            if fidx === nothing
                # unknown/unhandled builtin
                # Use the generic cost of a direct function call
                return UNKNOWN_CALL_COST
            end
            return T_FFUNC_COST[fidx]
        end
        extyp = line == -1 ? Any : argextype(SSAValue(line), src, sptypes)
        if extyp === Union{}
            return 0
        end
        return params.inline_nonleaf_penalty
    elseif head === :foreigncall
        foreigncall = ex.args[1]
        if isexpr(foreigncall, :tuple, 1)
            foreigncall = foreigncall.args[1]
            if foreigncall isa QuoteNode && foreigncall.value === :jl_string_ptr
                return 1
            end
        end
        return 20
    elseif head === :foreignglobal
        return 1
    elseif head === :invoke || head === :invoke_modify
        # Calls whose "return type" is Union{} do not actually return:
        # they are errors. Since these are not part of the typical
        # run-time of the function, we omit them from
        # consideration. This way, non-inlined error branches do not
        # prevent inlining.
        extyp = line == -1 ? Any : argextype(SSAValue(line), src, sptypes)
        return extyp === Union{} ? 0 : UNKNOWN_CALL_COST
    elseif head === :(=)
        # A resolved store to a global should cost the same or less than the `setglobal!` tfunc declared.
        lhs = ex.args[1]
        cost = (isa(lhs, GlobalRef) || isa(lhs, Core.BindingPartition)) ? 3 : 0
        rhs = ex.args[2]
        isa(rhs, Expr) && (cost += statement_cost(rhs, -1, src, sptypes, params))
        return cost
    elseif head === :copyast
        return 100
    end
    return 0
end

function statement_or_branch_cost(@nospecialize(stmt), line::Int, src::Union{CodeInfo, IRCode}, sptypes::Vector{VarState},
                                  params::OptimizationParams)
    thiscost = 0
    dst(tgt) = isa(src, IRCode) ? first(src.cfg.blocks[tgt].stmts) : tgt
    if stmt isa Expr
        thiscost = statement_cost(stmt, line, src, sptypes, params)::Int
    elseif stmt isa GotoNode
        # loops are generally always expensive
        # but assume that forward jumps are already counted for from
        # summing the cost of the not-taken branch
        thiscost = dst(stmt.label) < line ? 40 : 0
    elseif stmt isa GotoIfNot
        thiscost = dst(stmt.dest) < line ? 40 : 0
    elseif stmt isa EnterNode
        # try/catch is a couple function calls,
        # but don't inline functions with try/catch
        # since these aren't usually performance-sensitive functions,
        # and llvm is more likely to miscompile them when these functions get large
        thiscost = typemax(Int)
    end
    return thiscost
end

function inline_cost_model(ir::IRCode, params::OptimizationParams, cost_threshold::Int)
    bodycost = 0
    for i = 1:length(ir.stmts)
        stmt = ir[SSAValue(i)][:stmt]
        thiscost = statement_or_branch_cost(stmt, i, ir, ir.sptypes, params)
        bodycost = plus_saturate(bodycost, thiscost)
        if bodycost > cost_threshold
            return MAX_INLINE_COST
        end
    end
    return inline_cost_clamp(bodycost)
end

function statement_costs!(cost::Vector{Int}, body::Vector{Any}, src::Union{CodeInfo, IRCode}, sptypes::Vector{VarState}, params::OptimizationParams)
    maxcost = 0
    for line = 1:length(body)
        stmt = body[line]
        thiscost = statement_or_branch_cost(stmt, line, src, sptypes,
                                            params)
        cost[line] = thiscost
        if thiscost > maxcost
            maxcost = thiscost
        end
    end
    return maxcost
end
