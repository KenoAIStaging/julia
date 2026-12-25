# This file is a part of Julia. License is MIT: https://julialang.org/license

# Between `UnifiedIR` and the types that belong to `Compiler`.

"What inference found out about the variables where each block starts, for `UnifiedIR.slotstate`."
struct SlotStates{L<:AbstractLattice}
    lattice::L
    states::Vector{Union{Nothing,BBEntryState}}
end
function UnifiedIR.slotstate(x::SlotStates, block::Int, slot::Int)
    state = x.states[block]
    state === nothing && return nothing # inference does not get there
    vt = state.vartable[slot]
    return vt.typ, vt.undef
end
UnifiedIR.narrows(x::SlotStates, @nospecialize(from), @nospecialize(to)) = !⊑(x.lattice, from, to)

"""
    import_ircode(ir::IRCode)::UnifiedIR.IR
    import_ircode(ir::IRCode, ci::CodeInfo, sv::OptimizationState)::UnifiedIR.IR

The `IRCode` as a tree of regions. With `ci` and `sv` it is what `convert_to_ircode!` made of an
inferred `ci`, its variables become values, and what nobody needs is gone, as after the first
`compact!`: see `dropunused!`. `ir` is not changed. The location of a row is what `ir.debuginfo` has
for its statement. Throws an `UnifiedIR.ImportError` if the code is damaged.
"""
import_ircode(ir::IRCode) =
    import_ircode(ir, ir.argtypes, ir.stmts.type, true, 0, Symbol[], UnifiedIR.NOTYPES, nothing, Base.tls_world_age())
import_ircode(ir::IRCode, ci::CodeInfo, sv::OptimizationState) =
    dropunused!(import_ircode(ir, sv.slottypes[1:Int(ci.nargs)], ci.ssavaluetypes::Vector{Any}, false,
        length(ci.slotnames), ci.slotnames, sv.slottypes, SlotStates(optimizer_lattice(sv.inlining.interp), sv.bb_states),
        get_inference_world(sv.inlining.interp)))
function import_ircode(ir::IRCode, argtypes::Vector{Any}, types::Vector{Any}, blocklabels::Bool, nslots::Int,
                       slotnames::Vector{Symbol}, slottypes::Vector{Any}, @nospecialize(states), world::UInt)
    @assert isempty(ir.new_nodes) "`compact!` comes first"
    infos = callinfos(ir.stmts.info)
    starts = Int[first(block.stmts) for block in ir.cfg.blocks]
    push!(starts, length(ir.stmts) + 1)
    new = UnifiedIR.importcode(UnifiedIR.Code(ir.stmts.stmt, types, ir.stmts.flag, infos, ir.stmts.line, starts,
        blocklabels, nslots, slotnames, slottypes, ir.sptypes, states, world, throwmarks(ir)), argtypes)
    if !isempty(ir.meta)
        new.meta = new.meta === nothing ? copy(ir.meta) : append!(copy(ir.meta), new.meta)
    end
    new.valid_worlds = ir.valid_worlds
    new.debuginfo = ir.debuginfo
    return new
end

"Only its `cfg` says of a block that it ends with a call that always throws: there need not be an `unreachable`."
function throwmarks(ir::IRCode)
    marks = UnifiedIR.NOMARKS
    for block in ir.cfg.blocks
        isempty(block.succs) && !isempty(block.stmts) && !isa(ir.stmts.stmt[last(block.stmts)], ReturnNode) || continue
        isempty(marks) && (marks = zeros(UInt8, length(ir.stmts)))
        marks[last(block.stmts)] = UnifiedIR.MARK_THROWS
    end
    return marks
end

"What `UnifiedIR` keeps: `nothing` in the place of `NoCallInfo()`, and an empty vector if there is nothing else."
function callinfos(infos::Vector{CallInfo})
    for x in infos
        x === NoCallInfo() || return Any[x === NoCallInfo() ? nothing : x for x in infos]
    end
    return UnifiedIR.NOTYPES
end

"""
    dropunused!(ir::UnifiedIR.IR)

Put known constants in place of the calls that compute them, then delete the rows that nobody uses
and whose flags allow it. The inliner would otherwise paste the bodies of calls whose values nobody
needs, and what is left of their branches keeps the rest alive.
"""
function dropunused!(ir::UnifiedIR.IR)
    b = ir.body
    n = UnifiedIR.nrows(b)
    nuses = zeros(Int32, n)
    for i in 1:n, k in 1:UnifiedIR.noperands(b, i)
        x = UnifiedIR.operand(b, i, k)
        UnifiedIR.isrow(x) || continue
        d = UnifiedIR.rowof(x)
        T, kd = ir.type[d], UnifiedIR.kind(b, d)
        # a global keeps its name
        if isa(T, Const) && UnifiedIR.isdeletable(kd) && kd !== UnifiedIR.K_GETGLOBAL && is_inlineable_constant(T.val)
            UnifiedIR.setoperand!(ir, i, k, UnifiedIR.literalval!(ir, T.val))
        else
            nuses[d] += Int32(1)
        end
    end
    # Definitions come before uses, but for the values that a loop hands to itself.
    for i in n:-1:1
        nuses[i] == 0 && UnifiedIR.isdeletable(UnifiedIR.kind(b, i)) || continue
        has_flag(ir.flag[i], IR_FLAGS_REMOVABLE) && ir.type[i] !== Bottom || continue
        for d in UnifiedIR.uses(b, i)
            nuses[d] -= Int32(1)
        end
        UnifiedIR.deleterow!(ir, i)
    end
    return ir
end

"""
    import_ssa(src::CodeInfo, mi::MethodInstance)::UnifiedIR.IR

Optimized code of `mi`, as it is stored. See `UnifiedIR.import_ssa`.
"""
function import_ssa(src::CodeInfo, mi::MethodInstance)
    argtypes = src.slottypes === nothing ?
        va_process_argtypes(fallback_lattice, matching_cache_argtypes(fallback_lattice, mi), src.nargs, src.isva, mi) :
        src.slottypes[1:src.nargs]
    ir = UnifiedIR.import_ssa(src, argtypes, sptypes_from_meth_instance(mi))
    ir.valid_worlds = world_range(src)
    return ir
end

"""
    export_ircode(ir::UnifiedIR.IR, x=UnifiedIR.layout(ir, true))::IRCode

The body `ir` as an `IRCode`, for packages and for passes that work on that. Throws an
`UnifiedIR.ExportError` if there is an unordered region or an operation of a package.
Who wants to know from which row a statement comes gives the layout `x` and reads `x.row`.
"""
function export_ircode(ir::UnifiedIR.IR, x::UnifiedIR.Layout=UnifiedIR.layout(ir, true))
    ir = x.ir # it can have more rows
    n = length(x.code)
    info = Vector{CallInfo}(undef, n)
    fill!(info, NoCallInfo())
    if !isempty(ir.info)
        for s in 1:n
            i = Int(x.row[s])
            i == 0 && continue
            y = ir.info[i]
            y === nothing || (info[s] = y)
        end
    end
    line = UnifiedIR.codelocs(x)
    di = ir.debuginfo
    if di isa DebugInfoStream
        di = copy(di)
        di.edges = copy(di.edges)
    elseif di isa DebugInfo
        di = DebugInfoStream(nothing, di, 0)
    else
        di = DebugInfoStream(line)
    end
    di.codelocs = line
    argtypes = Any[ir.type[p] for p in UnifiedIR.params(ir.body, 1)]
    meta = ir.meta === nothing ? Expr[] : copy(ir.meta)
    sptypes = ir.sptypes isa Vector{VarState} ? ir.sptypes : VarState[]
    worlds = ir.valid_worlds
    if !(worlds isa WorldRange)
        worlds = worlds isa UnitRange{UInt} ? WorldRange(first(worlds), last(worlds)) :
            WorldRange(typemin(UInt), typemax(UInt))
    end
    return IRCode(InstructionStream(x.code, x.type, info, line, x.flag), export_cfg(x.code, x.start),
        di, argtypes, meta, sptypes, worlds)
end

# The control flow graph of statements whose jumps name blocks, where block `p` begins at `start[p]`.
function export_cfg(code::Vector{Any}, start::Vector{Int32})
    nb = length(start)
    index = Vector{Int}(undef, nb - 1)
    blocks = Vector{BasicBlock}(undef, nb)
    for p in 1:nb
        p == 1 || (index[p-1] = start[p])
        blocks[p] = BasicBlock(StmtRange(Int(start[p]), p == nb ? length(code) : Int(start[p+1]) - 1))
    end
    push!(blocks[1].preds, 0)
    edge!(p::Int, s::Int) = (push!(blocks[p].succs, s); push!(blocks[s].preds, p); nothing)
    for p in 1:nb
        stmt = code[last(blocks[p].stmts)]
        if stmt isa ReturnNode
            continue
        elseif stmt isa GotoNode
            edge!(p, stmt.label)
            continue
        elseif stmt isa GotoIfNot
            edge!(p, stmt.dest)
        elseif stmt isa EnterNode && stmt.catch_dest != 0
            edge!(p, stmt.catch_dest)
            push!(blocks[stmt.catch_dest].preds, 0)
        end
        edge!(p, p + 1)
    end
    return CFG(blocks, index)
end

"""
    export_codeinfo(ir::UnifiedIR.IR, like::CodeInfo)::CodeInfo

What code generation and the cache take: `UnifiedIR.export_codeinfo` with types that are no
lattice elements.
"""
export_codeinfo(ir::UnifiedIR.IR, like::CodeInfo) = widen_all_consts!(UnifiedIR.export_codeinfo(ir, like))

"The optimized code `ir` in the place of the inferred code in `src`, for the cache and code generation: its worlds, edges and settings stay."
ir_to_codeinf!(src::CodeInfo, ir::UnifiedIR.IR) = widen_all_consts!(UnifiedIR.export_codeinfo!(src, ir))
