# This file is a part of Julia. License is MIT: https://julialang.org/license

# What a frame on `UnifiedIR` has to say to those who know the lowered code and not the rows, such as who shows inferred code to people.

"""
    showsvariables(interp::AbstractInterpreter)::Bool

Is `sv.src` of a frame on `UnifiedIR` the lowered code again when the frame has ended, with its variables, statements and their numbers, and
with the types that were inferred? It is by default if `interp` does not optimize, because then its frames are there to be read. Otherwise `sv.src`
is code without variables, which takes less time to make, or no code at all: see `iscoderead`. An interpreter that both optimizes
and shows unoptimized code says `true`.
"""
showsvariables(interp::AbstractInterpreter) = !may_optimize(interp)

"""
    show_variables!(interp::AbstractInterpreter, frame::InferenceState)

`frame`, of which nothing has been inferred yet, is to end as if `showsvariables(interp)`. The import always makes the same rows of the same
code, so the variables of another `Source` are as good.
"""
function show_variables!(interp::AbstractInterpreter, frame::InferenceState)
    regions = frame.regions
    regions === nothing && return nothing
    source = regions.source
    if source.variables === nothing
        source = getsource(frame.linfo, get_inference_world(interp), #=variables=#true)::Source
        nrows(source.ir.body) == nrows(regions.source.ir.body) || return nothing # a generator that made other code this time
    end
    regions.variables = source.variables
    return nothing
end

"""
What is known in front of each row of a frame, for rows that are no binders. It is that where the segment starts, or behind the last row before that
has said something.
"""
function factsbefore(regions::RegionState)
    source = regions.source
    known = Vector{Union{Fact,Nothing}}(undef, nrows(source.ir.body))
    for s in 1:length(source.cfg.blocks)
        env = regions.entry[s]
        facts = env === nothing ? nothing : env.facts
        for i in source.cfg.blocks[s].stmts
            known[i] = facts
            isempty(regions.after) || (new = regions.after[i]; new === nothing || (facts = new))
        end
    end
    return known
end

"The type that the operand `x` has with these `facts`. As in `narrow!`, a fact that does not say more than the type of the row counts nothing."
function operandtype(𝕃::AbstractLattice, regions::RegionState, facts::Union{Fact,Nothing}, x::Operand)
    b = regions.source.ir.body
    if !isrow(x)
        val = UnifiedIR.literal(b, x)
        return UnifiedIR.isglobal(x) ? argextype(val, Any[], VarState[]) : Const(val)
    end
    env = Environment(facts, regions.env.rows)
    was = ignorelimited(env.rows.types[rowof(x)])
    was === NOT_FOUND && return Bottom
    typ = ignorelimited(env[rowof(x)].typ)
    now, old = widenslotwrapper(typ), widenslotwrapper(was)
    return now !== Bottom && !⊑(𝕃, old, now) && (iskindtype(now) || ⊑(𝕃, now, old)) ? typ : was
end

"The type that a statement without a value has in inferred code: `Nothing` if it is only a mark, else `Any`. If it has a value, `nothing`."
function statementtype(@nospecialize(stmt))
    if isa(stmt, Expr)
        stmt.head === :leave && return Any
        return stmt.head === :latestworld || stmt.head !== :boundscheck && is_meta_expr(stmt) ? Nothing : nothing
    end
    return isa(stmt, NewvarNode) || isterminator(stmt) ? Any : nothing
end

"""
    finish_variables!(interp, frame::InferenceState)

What `finish_regions!` does for a frame that is to show the variables. `frame` then has all that it would have if inference had worked on the
lowered code: `src` is that code, and `ssavaluetypes`, `slottypes`, `ssaflags`, `stmt_info`, `cfg` and `bb_states` are about its
statements, slots and blocks. The type of a statement is that of its value where it stands. What a variable is at the start of a block is
known if somebody may read it; for the others there is only the type of all that is assigned to them.
"""
function finish_variables!(interp::AbstractInterpreter, frame::InferenceState)
    regions = frame.regions::RegionState
    (; src, trace) = regions.variables::Variables
    # the types and flags of the rows are needed for this, and are gone afterwards
    map = nothing
    if may_optimize(interp) || frame.cache_mode === CACHE_MODE_NULL
        regions.inferred, map = rebuilt_ir(interp, frame)
    end
    𝕃ᵢ = typeinf_lattice(interp)
    b = regions.source.ir.body
    known = factsbefore(regions)
    rowtypes, rowflags, rowinfos = frame.ssavaluetypes, frame.ssaflags, frame.stmt_info
    lowered = copy(src)
    code = lowered.code
    n = length(code)
    types, flags, infos = Vector{Any}(undef, n), lowered.ssaflags, Vector{CallInfo}(undef, n)
    rows = Vector{NTuple{2,Int32}}(undef, n)
    for s in 1:n
        first, last = Int(trace.first[s]), Int(trace.last[s])
        infos[s] = NoCallInfo()
        rows[s] = (Int32(0), Int32(0))
        if first == 0 || rowtypes[first] === NOT_FOUND
            types[s] = NOT_FOUND # as in a frame on lowered code, so `type_annotate!` marks it
            continue
        end
        row = mainrow(b, first, last)
        if row != 0
            new = map === nothing ? NOVALUE : isempty(map) ? UnifiedIR.rowval(row) : map[row]
            rows[s] = (row % Int32, (isrow(new) ? rowof(new) : 0) % Int32)
            infos[s] = rowinfos[row]
        end
        throws = false
        effects = IR_FLAGS_EFFECTS
        for i in first:(row == 0 ? last : row)
            throws |= rowtypes[i] === Bottom || rowtypes[i] === NOT_FOUND
            effects &= rowflags[i]
            flags[s] |= rowflags[i] & ~IR_FLAGS_EFFECTS
        end
        # A statement without a row that is no value has no more flags than on lowered code: a jump that looks removable is removed.
        flags[s] |= row != 0 ? effects : isa(code[s], GotoNode) || isa(code[s], GotoIfNot) ? IR_FLAG_NOTHROW :
            isa(code[s], NewvarNode) || isexpr(code[s], (:leave, :pop_exception)) ? IR_FLAG_NULL : UnifiedIR.FLAGS_VALUE
        if throws
            types[s] = Bottom
            continue
        end
        typ = statementtype(code[s])
        value = trace.value[s]
        if typ === nothing
            typ = value === NOVALUE ? Any : operandtype(𝕃ᵢ, regions, known[last+1], value)
        end
        types[s] = typ
    end
    slottypes = frame.slottypes
    nslots = length(lowered.slotnames)
    for _ in length(slottypes)+1:nslots
        push!(slottypes, Bottom) # `type_annotate!` adds what is assigned
    end
    frame.src.code = code
    frame.src.slotnames = lowered.slotnames
    frame.src.slotflags = lowered.slotflags
    frame.src.debuginfo = lowered.debuginfo
    frame.src.ssavaluetypes = types
    frame.src.ssaflags = flags
    frame.ssavaluetypes = types
    frame.ssaflags = flags
    frame.stmt_info = infos
    frame.cfg = compute_basic_blocks(code)
    frame.handler_info = ComputeTryCatch{TryCatchFrame}()(code)
    frame.ssavalue_uses = find_ssavalue_uses(code, n)
    frame.slot_defs = find_slot_defs(code, nslots)
    regions.rows = rows
    type_annotate!(interp, frame)
    frame.bb_states = blockstates(𝕃ᵢ, frame, known)
    return nothing
end

"Of the rows of a statement the one that does what it says. Before it there can be loads and checks of its operands, and behind it comes a `stash` for each handler. The rows of an `if` or `try` end with the operation itself."
function mainrow(b::Body, first::Int, last::Int)
    row = 0
    for i in first:last
        kind(b, i) === K_STASH || (row = i)
    end
    return row
end

"The states of all variables where the blocks of the lowered code start. `known` is from `factsbefore`."
function blockstates(𝕃::AbstractLattice, frame::InferenceState, known::Vector{Union{Fact,Nothing}})
    regions = frame.regions::RegionState
    trace = (regions.variables::Variables).trace
    (; cfg, slottypes, unreachable) = frame
    nargs, nslots = Int(frame.src.nargs), length(slottypes)
    states = Vector{Union{Nothing,BBEntryState}}(undef, length(cfg.blocks))
    for b in 1:length(cfg.blocks)
        states[b] = first(cfg.blocks[b].stmts) in unreachable ? nothing :
            BBEntryState(VarState[VarState(slottypes[i], 0, i > nargs) for i in 1:nslots], zeros(Int, nslots))
    end
    for x in trace.entries
        b = block_for_inst(cfg, Int(x.stmt))
        first(cfg.blocks[b].stmts) == x.stmt || continue # a node that starts within a block
        entry = states[b]
        entry === nothing && continue
        facts = known[trace.first[x.stmt]]
        (; value, defined) = x.state
        undef = defined === UnifiedIR.UNDEFINED || defined !== UnifiedIR.DEFINED &&
            widenslotwrapper(operandtype(𝕃, regions, facts, defined)) !== Const(true)
        typ = value === UnifiedIR.UNDEF ? Bottom : operandtype(𝕃, regions, facts, value)
        entry.vartable[x.slot] = VarState(widenslotwrapper(typ), 0, undef)
    end
    return states
end
