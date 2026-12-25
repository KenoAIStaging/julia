# This file is a part of Julia. License is MIT: https://julialang.org/license

# What a frame on `UnifiedIR` has to say to those who know the lowered code and not the rows: the methods of an interpreter of a package,
# and who shows inferred code to people. The functions are for frames of both kinds.

"""
    with_lowered_code(interp::AbstractInterpreter, sv::InferenceState, src::CodeInfo)::InferenceState

A frame like `sv`, of which nothing has been inferred yet, but with the lowered code `src`. It has the edges, worlds and effects that `sv` has by now.
This is for an interpreter that wants other code for some methods, for example with other values for some globals. It changes what
`retrieve_code_info(sv.linfo, get_inference_world(interp))` returns, which is a copy, and calls this in its method of `InferenceState(result, cache_mode, interp)`.
What it writes into `sv.src.code` instead reaches inference, but not the code that is compiled.
"""
function with_lowered_code(interp::AbstractInterpreter, sv::InferenceState, src::CodeInfo)
    @assert !is_inferred(sv) && sv.currpc == 1 && isempty(sv.tasks)
    (; result, cache_mode, regions) = sv
    src.parent = sv.linfo
    new = nothing
    if infers_on_regions(interp) && regions !== nothing
        try
            source = Source(src, #=variables=#true) # `show_variables!` could not find them
            new = InferenceState(result, source, cache_mode, interp)
            regions.variables === nothing || show_variables!(interp, new)
        catch e
            isa(e, UnifiedIR.ImportError) || rethrow()
            @atomic REGION_COUNTS.refused += 1
        end
    end
    new === nothing && (new = InferenceState(result, src, cache_mode, interp))
    new.edges = sv.edges
    new.valid_worlds = intersect(new.valid_worlds, sv.valid_worlds)
    new.ipo_effects = sv.ipo_effects
    return new
end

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
    source_statement(sv::InferenceState, pc::Int=sv.currpc)::Int

The number of the statement in the lowered code that inference is about when `sv.currpc` is `pc`. The number does not change when the
frame ends, unlike that of a row, so it is what to remember a remark or a call by. A statement can take several rows, such as the load
of a global, the check that a variable has a value, and the call that needs both.
"""
function source_statement(sv::InferenceState, pc::Int=sv.currpc)
    regions = sv.regions
    regions === nothing && return pc
    return Int(location(regions.source.ir.body, pc)[1])
end

"""
    lowered_source(sv::InferenceState)::CodeInfo

The lowered code of a frame that shows variables, with all of them, to which the numbers of `source_statement` and `unassigned_variable` belong; also while
inference works. Nobody may change it. For a frame that does not show variables, it is `sv.src`, which has only the arguments.
"""
lowered_source(sv::InferenceState) = (regions = sv.regions; regions === nothing || regions.variables === nothing ? sv.src : regions.variables.src)

"""
    source_row(sv::InferenceState, s::Int)::Int

What `sv.currpc` was when inference last looked at statement `s` of `sv.src`, for a frame that has ended (after `finishinfer!`). It is 0 if
control never got there, and for what takes no row, such as `x = 1` or `goto`. Of the rows of a statement it is the one that does what the statement says.
"""
function source_row(sv::InferenceState, s::Int)
    regions = sv.regions
    regions === nothing && return s in sv.unreachable ? 0 : s
    rows = regions.rows
    rows === nothing && return s # not ended: `src` has one statement per row
    return Int(rows[s][1])
end

"""
    set_stmt_info!(sv::InferenceState, s::Int, info::CallInfo)

Puts `info` in the place of `sv.stmt_info[s]` when the frame has ended, also for the optimizer, which need not look at `sv.stmt_info`.
"""
function set_stmt_info!(sv::InferenceState, s::Int, info::CallInfo)
    sv.stmt_info[s] = info
    regions = sv.regions
    regions === nothing && return nothing
    (; inferred, rows) = regions
    if inferred !== nothing && rows !== nothing
        row = Int(rows[s][2])
        row == 0 || UnifiedIR.setinfo!(inferred, row, info)
    end
    return nothing
end

"""
    state_at(sv::InferenceState, block::Int=sv.currbb)::Union{VarTable,Nothing}

What is known where block `block` of `sv.cfg` starts, `nothing` if control does not get there. It is a table by the numbers of
slots in `sv.src`. While inference works on `UnifiedIR`, its only slots are the arguments, but the table also has all rows: that of `SSAValue(i)` is at `i`.
"""
function state_at(sv::InferenceState, block::Int=sv.currbb)
    regions = sv.regions
    if regions !== nothing && regions.rows === nothing
        return regions.entry[block]
    end
    state = sv.bb_states[block]
    return state === nothing ? nothing : state.vartable
end

"""
    unassigned_variable(sv::InferenceState, pc::Int=sv.currpc)::Int

If row `pc` checks that a variable has a value before it is read, the slot of that variable in the lowered code, otherwise 0. The row is a `throw_undef_if_not`, and
the variable has no value if the condition is `false`. If the lowered code itself has that statement, it is about no slot, and this is 0.
It is also 0 for frames on lowered code, where whoever reads a slot looks at `VarState.undef`.
"""
function unassigned_variable(sv::InferenceState, pc::Int=sv.currpc)
    regions = sv.regions
    regions === nothing && return 0
    (; source, variables) = regions
    kind(source.ir.body, pc) === UnifiedIR.K_THROW_UNDEF_IF_NOT && variables !== nothing || return 0
    stmt = variables.src.code[source_statement(sv, pc)]
    isexpr(stmt, :throw_undef_if_not) && return 0
    name = auxvalue(source.ir.body, pc)
    return findslot(stmt, name, variables.src.slotnames)
end
"The slot with this name that `x` reads, or 0."
function findslot(@nospecialize(x), @nospecialize(name), names::Vector{Symbol})
    isa(x, SlotNumber) && return names[x.id] === name ? x.id : 0
    isa(x, GotoIfNot) && return findslot(x.cond, name, names)
    isa(x, ReturnNode) && return isdefined(x, :val) ? findslot(x.val, name, names) : 0
    isa(x, EnterNode) && return isdefined(x, :scope) ? findslot(x.scope, name, names) : 0
    isa(x, Expr) || return 0
    for k in (x.head === :(=) ? 2 : 1):length(x.args)
        i = findslot(x.args[k], name, names)
        i == 0 || return i
    end
    return 0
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
