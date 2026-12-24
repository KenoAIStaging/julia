# This file is a part of Julia. License is MIT: https://julialang.org/license

# Between `UnifiedIR` and the types that belong to `Compiler`.

"""
    export_ircode(ir::UnifiedIR.IR)::IRCode

The body `ir` as an `IRCode`, for packages and for passes that work on that. Throws an
`UnifiedIR.ExportError` if there is an unordered region or an operation of a package.
"""
function export_ircode(ir::UnifiedIR.IR)
    x = UnifiedIR.layout(ir, true)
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
