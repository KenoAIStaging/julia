# This file is a part of Julia. License is MIT: https://julialang.org/license

# From inferred code to `UnifiedIR`. This does what `convert_to_ircode!`, `slot2reg` and the first
# `compact!` do on the way to an `IRCode`.

"""
    import_inferred(ci::CodeInfo, opt::OptimizationState)::UnifiedIR.IR

The code `ci` of `opt` as inference leaves it. Its variables become values, a `coverage` row stands where a new line
begins if somebody counts that, and what control does not reach or nobody needs is gone. The location of a row is the
number of its statement in `ci.debuginfo`. Neither `ci` nor `opt` is changed, so the code can still go another way after
an `UnifiedIR.ImportError`.
"""
function import_inferred(ci::CodeInfo, opt::OptimizationState)
    starts = Int[first(block.stmts) for block in opt.cfg.blocks]
    push!(starts, length(ci.code) + 1)
    states = SlotStates(optimizer_lattice(opt.inlining.interp), opt.bb_states)
    code = UnifiedIR.Code(ci.code, ci.ssavaluetypes::Vector{Any}, ci.ssaflags, callinfos(opt.stmt_info), UnifiedIR.NOINTS,
        starts, false, length(ci.slotnames), ci.slotnames, opt.slottypes, opt.sptypes, states,
        get_inference_world(opt.inlining.interp), statementmarks(ci, opt))
    ir = UnifiedIR.importcode(code, opt.slottypes[1:Int(ci.nargs)])
    ir.meta = metastatements(ci.code)
    ir.valid_worlds = world_range(ci)
    ir.debuginfo = DebugInfoStream(opt.linfo, ci.debuginfo, 0) # the export makes the locations of the statements
    return dropunused!(ir)
end

"What inference and the line numbers say of each statement, see `UnifiedIR.Code`."
function statementmarks(ci::CodeInfo, opt::OptimizationState)
    types = ci.ssavaluetypes::Vector{Any}
    opt.insert_coverage || !isempty(opt.unreachable) || contains_is(types, Union{}) || return UnifiedIR.NOMARKS
    marks = zeros(UInt8, length(ci.code))
    for s in opt.unreachable
        marks[s] = UnifiedIR.MARK_DEAD
    end
    covered = 0 # the last statement before which there is a `coverage` row
    for block in opt.cfg.blocks
        throws = false
        for s in block.stmts
            if throws
                marks[s] = UnifiedIR.MARK_DEAD
                continue
            end
            # In the order of the source, whether control gets there or not.
            if opt.insert_coverage && maycover(ci.code[s]) && changed_lineinfo(ci.debuginfo, s, covered)
                marks[s] |= UnifiedIR.MARK_COVERED
                covered = s
            end
            # A phi of type `Union{}` does not throw. It only has no value that could be used.
            if types[s] === Union{} && marks[s] & UnifiedIR.MARK_DEAD == 0 && !isa(ci.code[s], PhiNode)
                marks[s] |= UnifiedIR.MARK_THROWS
                throws = true
            end
        end
    end
    return marks
end

"All `Expr(:meta, ...)` statements in their order, also those that control does not reach, or `nothing`."
function metastatements(code::Vector{Any})
    meta = nothing
    for x in code
        isexpr(x, :meta) && !isempty(x.args) || continue
        meta === nothing ? (meta = Expr[x]) : push!(meta, x)
    end
    return meta
end
