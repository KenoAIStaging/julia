# This file is a part of Julia. License is MIT: https://julialang.org/license
@ircode_file # out of the image if not the default, see `apart`

# The optimizer on `IRCode`: the order of its passes, the conversion of inferred code, and the globals. It runs if
# `OptimizationParams.unified` is off, and for packages.

############
# pipeline #
############

const ALL_PASS_NAMES = String[]
macro pass(name::String, expr)
    optimize_until = esc(:optimize_until)
    stage = esc(:__stage__)
    macrocall = :(@zone $name $(esc(expr)))
    macrocall.args[2] = __source__  # `@timeit` may want to use it
    push!(ALL_PASS_NAMES, name)
    quote
        $macrocall
        matchpass($optimize_until, ($stage += 1), $name) && $(esc(:(@goto __done__)))
    end
end

matchpass(optimize_until::Int, stage, _) = optimize_until == stage
matchpass(optimize_until::String, _, name) = optimize_until == name
matchpass(::Nothing, _, _) = false

# The passes on `IRCode`. All run if `optimize_until` is `nothing`.
function run_ircode_passes(ci::CodeInfo, sv::OptimizationState, optimize_until::Union{Nothing, Int, String})
    if optimize_until isa String && !contains_is(ALL_PASS_NAMES, optimize_until)
        error("invalid `optimize_until` argument, no such optimization pass")
    elseif optimize_until isa Int && (optimize_until < 1 || optimize_until > length(ALL_PASS_NAMES))
        error("invalid `optimize_until` argument, no such optimization pass")
    end

    __stage__ = 0  # used by @pass
    # NOTE: The pass name MUST be unique for `optimize_until::String` to work
    @pass "CC: CONVERT"   ir = sv.inferred === nothing ? convert_to_ircode!(ci, sv) : export_ircode(sv.inferred)
    @pass "CC: SLOT2REG"  ir = sv.inferred === nothing ? slot2reg(ir, ci, sv) : ir
    # TODO: Domsorting can produce an updated domtree - no need to recompute here
    @pass "CC: COMPACT_1" ir = compact!(ir)
    @pass "CC: INLINING"  ir = ssa_inlining_pass!(ir, sv.inlining, ci.propagate_inbounds)
    # @zone "CC: VERIFY 2" verify_ir(ir)
    @pass "CC: COMPACT_2" ir = compact!(ir)
    @pass "CC: SROA"      ir = sroa_pass!(ir, sv.inlining)
    @pass "CC: GLOBALS"   ir = reformulate_globals_pass!(ir, sv)
    @pass "CC: ADCE"      (ir, made_changes) = adce_pass!(ir, sv.inlining)
    if made_changes
        @pass "CC: COMPACT_3" ir = compact!(ir, true)
    end
    verify_passes(ir, sv)
    @label __done__  # used by @pass
    return ir
end

# The same from inlining on, for `optimize_ircode`.
function run_ircode_passes(ir::IRCode, inlining::InliningState, opt::Union{Nothing,OptimizationState},
                           propagate_inbounds::Bool, inline::Bool)
    if inline
        ir = ssa_inlining_pass!(ir, inlining, propagate_inbounds)
        ir = compact!(ir)
    end
    ir = sroa_pass!(ir, inlining)
    opt === nothing || (ir = reformulate_globals_pass!(ir, opt))
    ir, changed = adce_pass!(ir, inlining)
    return changed ? compact!(ir, true) : ir
end

##############
# conversion #
##############

function strip_trailing_junk!(code::Vector{Any}, ssavaluetypes::Vector{Any}, ssaflags::Vector, debuginfo::DebugInfoStream, cfg::CFG, info::Vector{CallInfo})
    # Remove `nothing`s at the end, we don't handle them well
    # (we expect the last instruction to be a terminator)
    codelocs = debuginfo.codelocs
    for i = length(code):-1:1
        if code[i] !== nothing
            resize!(code, i)
            resize!(ssavaluetypes, i)
            resize!(codelocs, 3i)
            resize!(info, i)
            resize!(ssaflags, i)
            break
        end
    end
    # If the last instruction is not a terminator, add one. This can
    # happen for implicit return on dead branches.
    term = code[end]
    if !isa(term, GotoIfNot) && !isa(term, GotoNode) && !isa(term, ReturnNode)
        push!(code, ReturnNode())
        push!(ssavaluetypes, Union{})
        push!(codelocs, 0, 0, 0)
        push!(info, NoCallInfo())
        push!(ssaflags, IR_FLAG_NOTHROW)

        # Update CFG to include appended terminator
        old_range = cfg.blocks[end].stmts
        new_range = StmtRange(first(old_range), last(old_range) + 1)
        cfg.blocks[end] = BasicBlock(cfg.blocks[end], new_range)
        (length(cfg.index) == length(cfg.blocks)) && (cfg.index[end] += 1)
    end
    nothing
end

function convert_to_ircode!(ci::CodeInfo, sv::OptimizationState)
    # Update control-flow to reflect any unreachable branches.
    ssavaluetypes = ci.ssavaluetypes::Vector{Any}
    # ci is always a fresh private copy so we can reuse it here.
    code = ci.code
    di = DebugInfoStream(sv.linfo, ci.debuginfo, length(code))
    codelocs = di.codelocs
    ssaflags = ci.ssaflags
    for i = 1:length(code)
        expr = code[i]
        if !(i in sv.unreachable)
            if isa(expr, GotoIfNot)
                # Replace this live GotoIfNot with:
                # - no-op if :nothrow and the branch target is unreachable
                # - cond if :nothrow and both targets are unreachable
                # - typeassert if must-throw
                block = block_for_inst(sv.cfg, i)
                if ssavaluetypes[i] === Bottom
                    destblock = block_for_inst(sv.cfg, expr.dest)
                    cfg_delete_edge!(sv.cfg, block, block + 1)
                    ((block + 1) != destblock) && cfg_delete_edge!(sv.cfg, block, destblock)
                    expr = Expr(:call, Core.typeassert, expr.cond, Bool)
                elseif i + 1 in sv.unreachable
                    @assert has_flag(ssaflags[i], IR_FLAG_NOTHROW)
                    cfg_delete_edge!(sv.cfg, block, block + 1)
                    expr = GotoNode(expr.dest)
                elseif expr.dest in sv.unreachable
                    @assert has_flag(ssaflags[i], IR_FLAG_NOTHROW)
                    cfg_delete_edge!(sv.cfg, block, block_for_inst(sv.cfg, expr.dest))
                    expr = nothing
                end
                code[i] = expr
            elseif isa(expr, EnterNode)
                catchdest = expr.catch_dest
                if catchdest in sv.unreachable
                    cfg_delete_edge!(sv.cfg, block_for_inst(sv.cfg, i), block_for_inst(sv.cfg, catchdest))
                    if isdefined(expr, :scope)
                        # We've proven that nothing inside the enter region throws,
                        # but we don't yet know whether something might read the scope,
                        # so we need to retain this enter for the time being. However,
                        # we use the special marker `0` to indicate that setting up
                        # the try/catch frame is not required.
                        code[i] = EnterNode(expr, 0)
                    else
                        code[i] = nothing
                    end
                end
            elseif isa(expr, PhiNode)
                new_edges = Int32[]
                new_vals = Any[]
                for j = 1:length(expr.edges)
                    edge = expr.edges[j]
                    (edge in sv.unreachable || (ssavaluetypes[edge] === Union{} && !isa(code[edge], PhiNode))) && continue
                    push!(new_edges, edge)
                    if isassigned(expr.values, j)
                        push!(new_vals, expr.values[j])
                    else
                        resize!(new_vals, length(new_edges))
                    end
                end
                code[i] = PhiNode(new_edges, new_vals)
            end
        end
    end

    # Go through and add an unreachable node after every
    # Union{} call. Then reindex labels.
    stmtinfo = sv.stmt_info
    meta = Expr[]
    idx = 1
    oldidx = 1
    nstmts = length(code)
    ssachangemap = labelchangemap = blockchangemap = nothing
    prevloc = 0
    while idx <= length(code)
        if sv.insert_coverage && maycover(code[idx]) && changed_lineinfo(ci.debuginfo, oldidx, prevloc)
            # insert a side-effect instruction before the current instruction in the same basic block
            insert!(code, idx, Expr(:code_coverage_effect))
            splice!(codelocs, 3idx-2:3idx-3, (codelocs[3idx-2], codelocs[3idx-1], codelocs[3idx-0]))
            insert!(ssavaluetypes, idx, Nothing)
            insert!(stmtinfo, idx, NoCallInfo())
            insert!(ssaflags, idx, IR_FLAG_NULL)
            if ssachangemap === nothing
                ssachangemap = fill(0, nstmts)
            end
            if labelchangemap === nothing
                labelchangemap = fill(0, nstmts)
            end
            ssachangemap[oldidx] += 1
            if oldidx < length(labelchangemap)
                labelchangemap[oldidx + 1] += 1
            end
            if blockchangemap === nothing
                blockchangemap = fill(0, length(sv.cfg.blocks))
            end
            blockchangemap[block_for_inst(sv.cfg, oldidx)] += 1
            idx += 1
            prevloc = oldidx
        end
        if ssavaluetypes[idx] === Union{} && !(oldidx in sv.unreachable) && !isa(code[idx], PhiNode)
            # We should have converted any must-throw terminators to an equivalent w/o control-flow edges
            @assert !isterminator(code[idx])

            block = block_for_inst(sv.cfg, oldidx)
            block_end = last(sv.cfg.blocks[block].stmts) + (idx - oldidx)

            # Delete all successors to this basic block
            for succ in sv.cfg.blocks[block].succs
                preds = sv.cfg.blocks[succ].preds
                deleteat!(preds, findfirst(x::Int->x==block, preds)::Int)
            end
            empty!(sv.cfg.blocks[block].succs)

            if !(idx < length(code) && isa(code[idx + 1], ReturnNode) && !isdefined((code[idx + 1]::ReturnNode), :val))
                # Any statements from here to the end of the block have been wrapped in Core.Const(...)
                # by type inference (effectively deleting them). Only task left is to replace the block
                # terminator with an explicit `unreachable` marker.

                if block_end > idx
                    if is_asserts()
                        # Verify that type-inference did its job
                        for i = (oldidx + 1):last(sv.cfg.blocks[block].stmts)
                            @assert i in sv.unreachable
                        end
                    end
                    code[block_end] = ReturnNode()
                    codelocs[3block_end-2], codelocs[3block_end-1], codelocs[3block_end-0] = (codelocs[3idx-2], codelocs[3idx-1], codelocs[3idx-0])
                    ssavaluetypes[block_end] = Union{}
                    stmtinfo[block_end] = NoCallInfo()
                    ssaflags[block_end] = IR_FLAG_NOTHROW
                    idx += block_end - idx
                else
                    insert!(code, idx + 1, ReturnNode())
                    splice!(codelocs, 3idx-2:3idx-3, (codelocs[3idx-2], codelocs[3idx-1], codelocs[3idx-0]))
                    insert!(ssavaluetypes, idx + 1, Union{})
                    insert!(stmtinfo, idx + 1, NoCallInfo())
                    insert!(ssaflags, idx + 1, IR_FLAG_NOTHROW)
                    if ssachangemap === nothing
                        ssachangemap = fill(0, nstmts)
                    end
                    if labelchangemap === nothing
                        labelchangemap = sv.insert_coverage ? fill(0, nstmts) : ssachangemap
                    end
                    if oldidx < length(ssachangemap)
                        ssachangemap[oldidx + 1] += 1
                        sv.insert_coverage && (labelchangemap[oldidx + 1] += 1)
                    end
                    if blockchangemap === nothing
                        blockchangemap = fill(0, length(sv.cfg.blocks))
                    end
                    blockchangemap[block] += 1
                    idx += 1
                end
                oldidx = last(sv.cfg.blocks[block].stmts)
            end
        elseif isunreachable(code[idx])
            ssavaluetypes[idx] = Union{} # or it would be removed as something that has no effect
        end
        idx += 1
        oldidx += 1
    end
    empty!(sv.unreachable)

    if ssachangemap !== nothing && labelchangemap !== nothing
        renumber_ir_elements!(code, ssachangemap, labelchangemap)
    end
    if blockchangemap !== nothing
        renumber_cfg_stmts!(sv.cfg, blockchangemap)
    end

    for i = 1:length(code)
        code[i] = process_meta!(meta, code[i])
    end
    strip_trailing_junk!(code, ssavaluetypes, ssaflags, di, sv.cfg, stmtinfo)
    types = Any[]
    stmts = InstructionStream(code, types, stmtinfo, codelocs, ssaflags)
    # NOTE this `argtypes` contains types of slots yet: it will be modified to contain the
    # types of call arguments only once `slot2reg` converts this `IRCode` to the SSA form
    # and eliminates slots (see below)
    argtypes = sv.slottypes
    return IRCode(stmts, sv.cfg, di, argtypes, meta, sv.sptypes, world_range(ci))
end

function process_meta!(meta::Vector{Expr}, @nospecialize stmt)
    if isexpr(stmt, :meta) && length(stmt.args) ≥ 1
        push!(meta, stmt)
        return nothing
    end
    return stmt
end

function slot2reg(ir::IRCode, ci::CodeInfo, sv::OptimizationState)
    # need `ci` for the slot metadata, IR for the code
    @zone "CC: DOMTREE_1" domtree = construct_domtree(ir)
    defuse_insts = scan_slot_def_use(Int(ci.nargs), ci, ir.stmts.stmt)
    𝕃ₒ = optimizer_lattice(sv.inlining.interp)
    @zone "CC: CONSTRUCT_SSA" ir = construct_ssa!(ci, ir, sv, domtree, defuse_insts, 𝕃ₒ) # consumes `ir`
    # NOTE now we have converted `ir` to the SSA form and eliminated slots
    # let's resize `argtypes` now and remove unnecessary types for the eliminated slots
    resize!(ir.argtypes, ci.nargs)
    return ir
end

###########
# globals #
###########

# Optimized conversion of a argument type to a singleton value, or nothing
function _global_call_singleton(@nospecialize(callee), ir::Union{IRCode,IncrementalCompact})
    isa(callee, QuoteNode) && return callee.value
    isa(callee, GlobalRef) && return globalref_singleton(callee, ir)
    isa(callee, Core.BindingPartition) && return partition_singleton(callee)
    return singleton_type(argextype(callee, ir))
end

# The atomic-order argument at position `i`.
function order_arg(stmt::Expr, i::Int, ir::IRCode)
    a = stmt.args[i]
    o = _global_call_singleton(a, ir)
    return isa(o, Symbol) ? QuoteNode(o) : a
end

# The atomic-order argument at position `i`, which may be absent (reported as returning nothing).
function optional_order_arg(stmt::Expr, i::Int, ir::IRCode)
    i > length(stmt.args) && return nothing
    o = order_arg(stmt, i, ir)
    return o === nothing ? QuoteNode(nothing) : o
end

# The callee of a `:call` or `:invoke_modify` statement as a singleton, or nothing.
function global_callee(@nospecialize(stmt), ir::IRCode)
    isa(stmt, Expr) || return nothing
    if stmt.head === :call
        length(stmt.args) >= 1 && return _global_call_singleton(stmt.args[1], ir)
    elseif stmt.head === :invoke_modify
        length(stmt.args) >= 2 && return _global_call_singleton(stmt.args[2], ir)
    end
    return nothing
end

# Recognize a statement that reads a global binding value.
# `f` is the statement's callee, as computed by `global_callee`.
function recognize_global_read(@nospecialize(stmt), @nospecialize(f), ir::IRCode)
    if isa(stmt, GlobalRef)
        return Pair{GlobalRef,Any}(stmt, QuoteNode(:unordered))
    end
    # separate checks, so that `stmt` is known to be an `Expr` below
    isa(stmt, Expr) || return nothing
    stmt.head === :call || return nothing
    na = length(stmt.args)
    (na == 3 || na == 4) || return nothing
    if f === Core.getglobal
        M = _global_call_singleton(stmt.args[2], ir)
        s = _global_call_singleton(stmt.args[3], ir)
        if isa(M, Module) && isa(s, Symbol)
            order = na == 4 ? order_arg(stmt, 4, ir) : QuoteNode(:monotonic)
            return Pair{GlobalRef,Any}(GlobalRef(M, s), order)
        end
    elseif f === Core.getfield && na == 3
        M = _global_call_singleton(stmt.args[2], ir)
        s = _global_call_singleton(stmt.args[3], ir)
        if isa(M, Module) && isa(s, Symbol)
            return Pair{GlobalRef,Any}(GlobalRef(M, s), QuoteNode(:unordered))
        end
    end
    return nothing
end

# The module and name a store names, taken from the two arguments following the callee at
# `base` (see `recognize_global_write`), as a `GlobalRef`, or nothing if either is unproven.
function _global_write_target(stmt::Expr, base::Int, ir::IRCode)
    M = _global_call_singleton(stmt.args[base+1], ir)
    s = _global_call_singleton(stmt.args[base+2], ir)
    (isa(M, Module) && isa(s, Symbol)) ? GlobalRef(M, s) : nothing
end

# A description of a recognized store to a global binding.
struct GlobalWriteInfo
    g::GlobalRef
    op::Symbol
    order::Any
    failorder::Any
    value::Any
    cmp::Any
    # the reduce function's code instance, for a store recognized as an `:invoke_modify`
    # node; `nothing` for the plain call form.
    invoke::Any
end

# Build the reformulated store from GlobalWriteInfo.
# An `:invoke_modify` store is rebuilt as one, keeping the reduce function's code instance
# ahead of the call.
function build_global_write_partition_call(part::Core.BindingPartition, w::GlobalWriteInfo)
    callee = GlobalRef(Core, w.op)
    ex = w.invoke === nothing ? Expr(:call, callee, QuoteNode(part)) :
        Expr(:invoke_modify, w.invoke, callee, QuoteNode(part))
    (w.op === :replaceglobal_partition || w.op === :modifyglobal_partition) && push!(ex.args, w.cmp)
    push!(ex.args, w.value)
    if w.order !== nothing
        push!(ex.args, w.order)
        w.failorder === nothing || push!(ex.args, w.failorder)
    end
    return ex
end

# Recognize a statement that writes a global binding through one of the store operator builtins.
# `modifyglobal!` upgrades like the rest, in both the plain call form and the `:invoke_modify`
# form the inliner gives it -- the code instance that node carries for the reduce function
# rides along on the upgraded one.
function recognize_global_write(@nospecialize(stmt), @nospecialize(f), ir::IRCode)
    if isexpr(stmt, :call)
        base = 1
        invoke = nothing
    elseif isexpr(stmt, :invoke_modify)
        base = 2
        invoke = stmt.args[1]
    else
        return nothing
    end
    na = length(stmt.args) - base
    3 <= na <= 6 || return nothing # cheap arity check for the narrowest and widest list accepted below
    if f === Core.modifyglobal! && (na == 4 || na == 5)
        g = _global_write_target(stmt, base, ir)
        g === nothing && return nothing
        order = optional_order_arg(stmt, base+5, ir)
        return GlobalWriteInfo(g, :modifyglobal_partition, order, nothing, stmt.args[base+4], stmt.args[base+3], invoke)
    elseif invoke !== nothing
        return nothing # only `modifyglobal!` is invoked this way
    elseif f === Core.setglobal! && (na == 3 || na == 4)
        g = _global_write_target(stmt, base, ir)
        g === nothing && return nothing
        order = optional_order_arg(stmt, base+4, ir)
        return GlobalWriteInfo(g, :setglobal_partition, order, nothing, stmt.args[base+3], nothing, nothing)
    elseif f === Core.swapglobal! && (na == 3 || na == 4)
        g = _global_write_target(stmt, base, ir)
        g === nothing && return nothing
        order = optional_order_arg(stmt, base+4, ir)
        return GlobalWriteInfo(g, :swapglobal_partition, order, nothing, stmt.args[base+3], nothing, nothing)
    elseif f === Core.replaceglobal! && (4 <= na <= 6)
        g = _global_write_target(stmt, base, ir)
        g === nothing && return nothing
        order = optional_order_arg(stmt, base+5, ir)
        failorder = optional_order_arg(stmt, base+6, ir)
        return GlobalWriteInfo(g, :replaceglobal_partition, order, failorder, stmt.args[base+4], stmt.args[base+3], nothing)
    elseif f === Core.setglobalonce! && (3 <= na <= 5)
        g = _global_write_target(stmt, base, ir)
        g === nothing && return nothing
        order = optional_order_arg(stmt, base+4, ir)
        failorder = optional_order_arg(stmt, base+5, ir)
        return GlobalWriteInfo(g, :setglobalonce_partition, order, failorder, stmt.args[base+3], nothing, nothing)
    end
    return nothing
end

# Recognize a definedness query on a global binding:
# `isdefinedglobal(M, s[, allow_import[, order]])` or `isdefined(M::Module, s)`.
# Only an `allow_import === true` query reformulates (it walks imports to the leaf, matching the resolution below).
# An `allow_import === false` query is left on the runtime path (if not already folded by inference), which is conservatively correct.
function recognize_global_isdefined(@nospecialize(stmt), @nospecialize(f), ir::IRCode)
    isa(stmt, Expr) || return nothing
    stmt.head === :call || return nothing
    na = length(stmt.args)
    if f === Core.isdefinedglobal && (3 <= na <= 5)
        M = _global_call_singleton(stmt.args[2], ir)
        s = _global_call_singleton(stmt.args[3], ir)
        (isa(M, Module) && isa(s, Symbol)) || return nothing
        if na >= 4
            _global_call_singleton(stmt.args[4], ir) === true || return nothing
        end
        order = na == 5 ? order_arg(stmt, 5, ir) : QuoteNode(:unordered)
        return Pair{GlobalRef,Any}(GlobalRef(M, s), order)
    elseif f === Core.isdefined && na == 3
        M = _global_call_singleton(stmt.args[2], ir)
        s = _global_call_singleton(stmt.args[3], ir)
        (isa(M, Module) && isa(s, Symbol)) || return nothing
        return Pair{GlobalRef,Any}(GlobalRef(M, s), QuoteNode(:unordered))
    end
    return nothing
end

# Preserve depwarn effect explicitly.
function emit_depwarn_binding!(ir::IRCode, idx::Int, b::Core.Binding)
    insert_node!(ir, idx, NewInstruction(
        Expr(:call, GlobalRef(Core, :depwarn_binding), QuoteNode(b)), Nothing))
    return nothing
end

function _reformulate_globals!(ir::IRCode, opt::OptimizationState)
    world = get_inference_world(opt.inlining.interp)
    edges = opt.inlining.edges
    read_cache = IdDict{Core.Binding,Union{ResolvedRead,Nothing}}()
    write_cache = IdDict{Core.Binding,Union{Core.BindingPartition,Nothing}}()
    for idx = 1:length(ir.stmts)
        inst = ir[SSAValue(idx)]
        stmt = inst[:stmt]
        f = global_callee(stmt, ir)
        r = recognize_global_read(stmt, f, ir)
        if r !== nothing
            rr = reformulate_read(r.first, opt, world, edges, read_cache)
            if rr !== nothing
                (p, leaf_binding, depwarn, imported) = rr
                depwarn && emit_depwarn_binding!(ir, idx, leaf_binding)
                # Decide if simple `p` has the right semantics, or needs the full `getglobal_partition` call to preserve semantics.
                stmt = (r.second !== QuoteNode(:unordered) || imported) ?
                    Expr(:call, GlobalRef(Core, :getglobal_partition),
                         QuoteNode(r.first), QuoteNode(p), r.second) : p
                inst[:stmt] = stmt
                r.second isa QuoteNode && continue # optimize the loop in the common case
                f = nothing
            end
            # fall through: a read call may still contain nested `GlobalRef` operands worth rewriting (including for `order`).
        end
        d = recognize_global_isdefined(stmt, f, ir)
        if d !== nothing
            rr = reformulate_read(d.first, opt, world, edges, read_cache)
            if rr !== nothing
                stmt = Expr(:call, GlobalRef(Core, :isdefinedglobal_partition), QuoteNode(rr[1]), d.second)
                inst[:stmt] = stmt
                d.second isa QuoteNode && continue # optimize the loop in the common case
                f = nothing
            end
            # fall through: as for a read, a non-constant `order` operand may still be a `GlobalRef` worth rewriting.
        end
        w = recognize_global_write(stmt, f, ir)
        if w !== nothing
            part = reformulate_write(w.g, opt, world, edges, write_cache)
            if part !== nothing
                # A store never follows imports, so its binding is the one the source names.
                (part.kind & PARTITION_FLAG_DEPWARN) != 0 && emit_depwarn_binding!(ir, idx, convert(Core.Binding, w.g))
                # Decide if simple `p = val` has the right semantics, or needs the full call form to preserve all semantics.
                stmt = (w.op === :setglobal_partition && w.order === nothing) ?
                    Expr(:(=), part, w.value) : build_global_write_partition_call(part, w)
                inst[:stmt] = stmt
            end
            # An unresolved store keeps the runtime path it came in on: nothing froze, so
            # there is no partition to name its target with, and every `Core.*_partition`
            # builtin takes one.
            # fall through: a write call may still contain other nested `GlobalRef` operands worth rewriting.
        end

        # `ccall`/`cglobal` name their target with a nested `Expr(:tuple, name, library)`,
        # with special semantics, since that GlobalRef is permitted to have side-effects and throw,
        # but we still want to apply the same GlobalRef -> BindingPartition transform optimization.
        if isexpr(stmt, :foreigncall) || isexpr(stmt, :foreignglobal)
            target = stmt.args[1]
            if isexpr(target, :tuple)
                newargs = nothing
                for i = 1:length(target.args)
                    use = target.args[i]
                    isa(use, GlobalRef) || continue
                    rr = reformulate_read(use, opt, world, edges, read_cache)
                    rr === nothing && continue
                    (p, _, depwarn, _) = rr
                    depwarn && continue # skip optimizing since we don't have a good place to put the depwarn node -- this should end up on a cold branch in codegen anyways
                    if newargs === nothing
                        newargs = copy(target.args)
                    end
                    newargs[i] = p
                end
                if newargs !== nothing
                    newtarget = Expr(:tuple)
                    newtarget.args = newargs
                    stmt.args[1] = newtarget
                    inst[:stmt] = stmt
                end
            end
        end

        # Rewrite (effect-free) `GlobalRef` operands nested inside this statement.
        if isa(stmt, Expr) && (stmt.head === :invoke || stmt.head === :call)
            # the common case, as `userefs` would, without its generic operand access
            args = stmt.args
            for i = 1:length(args)
                use = args[i]
                isa(use, GlobalRef) || continue
                rr = reformulate_read(use, opt, world, edges, read_cache)
                rr === nothing || (args[i] = rr[1])
            end
            continue
        end
        urs = userefs(stmt)
        changed = false
        for ur in urs
            use = ur[]
            if isa(use, GlobalRef)
                rr = reformulate_read(use, opt, world, edges, read_cache)
                if rr !== nothing
                    (p, _, _) = rr
                    ur[] = p
                    changed = true
                end
            end
        end
        if changed
            inst[:stmt] = urs[]
        end
    end
    return nothing
end

# Rather than repeat the `bb_saw_latestworld` analysis,
# skip reformulating any IR that carries a `:latestworld` marker at all.
# It isn't usually hot code, and usually bails early anyways.
function has_latestworld(ir::IRCode)
    for idx = 1:length(ir.stmts)
        isexpr(ir[SSAValue(idx)][:stmt], :latestworld) && return true
    end
    return false
end

function reformulate_globals_pass!(ir::IRCode, opt::OptimizationState)
    has_latestworld(ir) || _reformulate_globals!(ir, opt)
    # Reflect any narrowing on the IR itself, which inherited the frame's range at conversion.
    valid_worlds = world_range(opt.src)
    valid_worlds == ir.valid_worlds || (ir = IRCode(ir, valid_worlds))
    return ir
end
