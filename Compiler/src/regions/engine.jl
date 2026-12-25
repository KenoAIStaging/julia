# This file is a part of Julia. License is MIT: https://julialang.org/license

# The local loop of inference on `UnifiedIR`. `typeinf`, cycles, calls and all that is between frames is that of
# abstractinterpretation.jl and typeinfer.jl. What is known at the current row is in `frame.regions`: `env` and
# `saw_latestworld`; `frame.currpc` is the row and `frame.currbb` its segment.

"""
    typeinf_regions(interp, frame::InferenceState, next::CurrentState)::CurrentState

`typeinf_local` for a frame with `regions`: visit the segments in `frame.ip`, the first one first, until there is none or a call
has to wait. Then the result has its future, `frame.currpc` its row, and `env` and `saw_latestworld` of `frame.regions` what is
known there. What a row means is in the table of kinds in `visit!`; a row of type `Union{}` that is no binder ends the segment.
"""
function typeinf_regions(interp::AbstractInterpreter, frame::InferenceState, next::CurrentState)
    regions = frame.regions::RegionState
    body = regions.source.ir.body
    waiting = isdefined(next, :result) ? next.result : nothing
    while true
        if waiting === nothing
            segment = _bits_findnext(frame.ip.bits, 1)::Int
            segment == -1 && return CurrentState()
            delete!(frame.ip, segment)
            frame.currbb = segment
            regions.env = regions.entry[segment]::Environment
            regions.saw_latestworld = frame.bb_saw_latestworld[segment]
            row = first(frame.cfg.blocks[segment].stmts)
            starthandler!(interp, frame, row)
        else
            row = frame.currpc
        end
        final = last(frame.cfg.blocks[frame.currbb].stmts)
        while row <= final
            frame.currpc = row
            kind = UnifiedIR.kind(body, row)
            if UnifiedIR.isbinder(kind)
                # its type comes from the edges, and `Union{}` only means that nobody may use it
            elseif row == final || kind === UnifiedIR.K_STASH
                visit!(interp, frame, row)
            else
                if waiting === nothing
                    @assert isempty(frame.tasks)
                end
                sstate = StatementState(regions.env, regions.saw_latestworld)
                result = abstract_eval_basic_statement(interp, frame.src.code[row], sstate, frame, waiting)
                waiting = nothing
                result isa Future{RTEffects} && return CurrentState(result)
                (@inline finishrow!(interp, frame, row, result)) || break # inlined: see `abstract_eval_value`
            end
            row += 1
        end
    end
end

"""
    finishrow!(interp, frame::InferenceState, row::Int, result::AbstractEvalBasicStatementResult)::Bool

Apply the result of a statement: effects, exceptions, type, and what it says about its operands. Does control go on?
"""
function finishrow!(interp::AbstractInterpreter, frame::InferenceState, row::Int, result::AbstractEvalBasicStatementResult)
    regions = frame.regions::RegionState
    (; rt, exct, effects, refinements) = result
    effects === nothing || merge_override_effects!(interp, effects, frame)
    if !has_curr_ssaflag(frame, IR_FLAG_NOTHROW)
        # the handler sees what was known before the row
        throwto!(interp, frame, regions.env, exct)
    end
    if rt === Bottom
        frame.ssavaluetypes[row] = Bottom
        return false
    end
    regions.saw_latestworld = result.currsaw_latestworld
    𝕃ᵢ = typeinf_lattice(interp)
    env = regions.env
    if refinements isa SlotRefinement
        env = refine(𝕃ᵢ, frame, env, slot_id(refinements.slot), refinements.typ)
    elseif refinements isa Vector{Any}
        for i = 1:length(refinements)
            refinement = refinements[i]::SlotRefinement
            env = refine(𝕃ᵢ, frame, env, slot_id(refinement.slot), refinement.typ)
        end
    end
    if UnifiedIR.kind(regions.source.ir.body, row) === UnifiedIR.K_THROW_UNDEF_IF_NOT
        cond = (frame.src.code[row]::Expr).args[2]
        known = assume(𝕃ᵢ, frame, env, cond, true)
        known === nothing || (env = known)
    end
    if env.facts !== regions.env.facts
        # The type of an operand can be narrower from here on. The optimizer has to know, since later calls were inferred with that.
        isempty(regions.after) && (regions.after = Union{Fact,Nothing}[nothing for _ = 1:length(frame.ssavaluetypes)])
        regions.after[row] = env.facts
    elseif !isempty(regions.after)
        regions.after[row] = nothing
    end
    regions.env = env
    assign!(𝕃ᵢ, frame, row, rt)
    return true
end

"""
    visit!(interp, frame::InferenceState, row::Int)

The rows that are no statements. The caller sends all other kinds through `abstract_eval_basic_statement` with the statement
that `frame.src.code` has, and `finishrow!` applies the result.

- `param`, `out`: nothing, `followedge!` gave them their types. The first parameter of a handler: see `starthandler!`.
- `block`: an edge to its region. `loop`: an edge to the first region with the operands. `try`: an edge to its body; the
  scope as at an `EnterNode`; the operands are a first `stash`.
- `if`: as at a `GotoIfNot`, with `assume` for each arm that is live.
- `exit`: an edge to the row after the operation. `continue`: an edge to the region, and `handle_control_backedge!`.
- `return`: `rekey`, then `update_bestguess!` with `env` as the table. `unreachable`: nothing.
- `stash`: its values go to the handler, if a row that throws has been found behind it: see `showstashes!`. So do those of a `try`.
- `throw_undef_if_not`: a statement, and then `assume` that the operand is `true` (rule 4).
"""
function visit!(interp::AbstractInterpreter, frame::InferenceState, row::Int)
    regions = frame.regions::RegionState
    env = regions.env
    body = regions.source.ir.body
    kind = UnifiedIR.kind(body, row)
    frame.ssavaluetypes[row] = Any # it is reached
    if kind === UnifiedIR.K_IF
        visitif!(interp, frame, env, row)
    elseif kind === UnifiedIR.K_RETURN
        visitreturn!(interp, frame, env, row)
    elseif kind === UnifiedIR.K_UNREACHABLE
    elseif kind === UnifiedIR.K_STASH
        visitstash!(interp, frame, row, Int(regions.source.stashes.at[row]))
    else
        add_curr_ssaflag!(frame, IR_FLAG_NOTHROW)
        feed = UnifiedIR.feed(body, row)
        if kind === UnifiedIR.K_EXIT
            X = UnifiedIR.target(body, row)
            waiting = regions.source.stashes.at # empty without a `try`
            isempty(waiting) || openexit!(interp, frame, Int(waiting[row]))
            followedge!(interp, frame, env, UnifiedIR.lastrow(body, X) + 1, X, feed)
        elseif kind === UnifiedIR.K_CONTINUE
            r = UnifiedIR.targetregion(body, row)
            to = first(UnifiedIR.regionrows(body, r))
            handle_control_backedge!(interp, frame, row, to)
            followedge!(interp, frame, env, to, UnifiedIR.owner(body, r), feed)
        else
            to = row + 1 # the first region follows its operation directly
            if kind === UnifiedIR.K_TRY
                visitscope!(interp, frame, env, row)
                literaleffect!(interp, frame, UnifiedIR.operand(body, row, 1))
                visitstash!(interp, frame, row, Int(regions.source.stashes.start[first(regions.source.handler_at[to])]))
                feed = nothing
            else
                @assert kind === UnifiedIR.K_BLOCK || kind === UnifiedIR.K_ANYLOOP
            end
            followedge!(interp, frame, env, to, 0, feed)
        end
    end
    return nothing
end

function visitif!(interp::AbstractInterpreter, frame::InferenceState, env::Environment, row::Int)
    regions = frame.regions::RegionState
    body = regions.source.ir.body
    𝕃ᵢ = typeinf_lattice(interp)
    cond = (frame.src.code[row]::GotoIfNot).cond
    condt = abstract_eval_value(interp, cond, StatementState(env, regions.saw_latestworld), frame)
    if condt === Bottom
        frame.ssavaluetypes[row] = Bottom
        empty!(frame.pclimitations)
        return nothing
    end
    condval = maybe_extract_const_bool(condt)
    if condval !== nothing || ⊑(𝕃ᵢ, condt, Bool)
        add_curr_ssaflag!(frame, IR_FLAG_NOTHROW)
    else
        set_curr_ssaflag!(frame, IR_FLAG_NULL, IR_FLAG_NOTHROW) # the condition can have become wider
        throwto!(interp, frame, env, TypeError)
        merge_effects!(interp, frame, EFFECTS_THROWS)
        if !hasintersect(widenconst(condt), Bool)
            frame.ssavaluetypes[row] = Bottom
        end
    end
    if !isempty(frame.pclimitations)
        # we can't model the possible effect of control dependencies on the return
        # directly to all the return values (unless we error first)
        condval isa Bool || union!(frame.limitations, frame.pclimitations)
        empty!(frame.pclimitations)
    end
    frame.ssavaluetypes[row] === Bottom && return nothing
    arms = UnifiedIR.regions(body, row)
    for k = 1:2
        value = k == 1
        condval === !value && continue
        known = assume(𝕃ᵢ, frame, env, cond, value)
        known === nothing && continue
        followedge!(interp, frame, known, first(UnifiedIR.regionrows(body, arms[k])), 0, nothing)
    end
    return nothing
end

function visitreturn!(interp::AbstractInterpreter, frame::InferenceState, env::Environment, row::Int)
    regions = frame.regions::RegionState
    val = (frame.src.code[row]::ReturnNode).val
    rt = abstract_eval_value(interp, val, StatementState(env, regions.saw_latestworld), frame)
    # the caller knows the arguments, and no other row
    rt = rekey(typeinf_lattice(interp), frame, env, Int(frame.src.nargs) + 1, nothing, rt)
    if update_bestguess!(interp, frame, env, rt)
        update_cycle_worklists!(frame) do caller::InferenceState, caller_pc::Int
            # no reason to revisit if that call-site doesn't affect the final result
            caller.ssavaluetypes[caller_pc] !== Any && return true
            # What `iterate` returns decides which arguments a splat passes, and so what it calls and whether it
            # throws, even if its own type is already `Any`.
            return caller.stmt_info[caller_pc] isa UnionSplitApplyCallInfo
        end
    end
    return nothing
end

function visitscope!(interp::AbstractInterpreter, frame::InferenceState, env::Environment, row::Int)
    enter = frame.src.code[row]::EnterNode
    isdefined(enter, :scope) || return nothing
    𝕃ᵢ = typeinf_lattice(interp)
    sstate = StatementState(env, (frame.regions::RegionState).saw_latestworld)
    scopet = abstract_eval_value(interp, enter.scope, sstate, frame)
    handler = gethandler(frame, row + 1)::TryCatchFrame
    @assert handler.scopet !== nothing
    if !⊑(𝕃ᵢ, scopet, handler.scopet)
        handler.scopet = tmerge(𝕃ᵢ, scopet, handler.scopet)
        if isdefined(handler, :scope_uses)
            for segment in handler.scope_uses
                push!(frame.ip, segment)
            end
        end
    end
    return nothing
end

"If a handler starts with `row`: its first parameter is the exception, whose type `update_exc_bestguess!` collects."
function starthandler!(interp::AbstractInterpreter, frame::InferenceState, row::Int)
    body = (frame.regions::RegionState).source.ir.body
    UnifiedIR.kind(body, row) === UnifiedIR.K_PARAM || return nothing
    r = UnifiedIR.regionof(body, row)
    r == 1 && return nothing
    UnifiedIR.kind(body, UnifiedIR.owner(body, r)) === UnifiedIR.K_TRY || return nothing
    frame.currpc = row
    (; rt, effects) = abstract_eval_the_exception(interp, frame)
    isempty(frame.ssavalue_uses[row]) || merge_effects!(interp, frame, effects)
    assign!(typeinf_lattice(interp), frame, row, rt)
    return nothing
end

"The operand `x` of the current row as a statement has it."
function statementvalue(body::UnifiedIR.Body, x::UnifiedIR.Operand)
    UnifiedIR.isrow(x) && return SSAValue(UnifiedIR.rowof(x))
    UnifiedIR.isglobal(x) && return UnifiedIR.literal(body, x)
    @assert UnifiedIR.isliteral(x)
    return QuoteNode(UnifiedIR.literal(body, x))
end

"A constant taints the effects where it is put into a variable, and a `stash` stands where that was."
function literaleffect!(interp::AbstractInterpreter, frame::InferenceState, x::UnifiedIR.Operand)
    UnifiedIR.isliteral(x) || UnifiedIR.isglobal(x) || return nothing
    regions = frame.regions::RegionState
    sstate = StatementState(regions.env, regions.saw_latestworld)
    rte = abstract_eval_special_value(interp, statementvalue(regions.source.ir.body, x), sstate, frame)
    merge_effects!(interp, frame, rte.effects)
    return nothing
end

"""
    followedge!(interp, frame::InferenceState, env::Environment, to::Int, X::Int, feed::Union{UnifiedIR.Feed,Nothing})

An edge from the current row to the segment that starts with row `to`. It leaves a region of operation `X`; for an edge into a region
`X` is 0. The values of `feed` are evaluated in `env` (rule 1), with the effects of those
that are no rows, and go through `rekey`; each binder gets `tmerge` of its type and the new one, and `same` of it is updated
(rule 5): when it becomes -1, all users and readers of the binder are visited again. `UNDEF` brings `Union{}`, which does not end
control flow. Then the entry of the segment becomes `joinfacts` of itself and `crossing`, and the segment is queued if it is new or
anything changed. The bit of `bb_saw_latestworld` goes along.
"""
function followedge!(interp::AbstractInterpreter, frame::InferenceState, env::Environment, to::Int, X::Int,
                     feed::Union{UnifiedIR.Feed,Nothing})
    𝕃ᵢ = typeinf_lattice(interp)
    regions = frame.regions::RegionState
    changed = false
    if feed !== nothing
        body = regions.source.ir.body
        sstate = StatementState(env, regions.saw_latestworld)
        for k = 1:feed.count
            x = UnifiedIR.value(body, feed, k)
            p = UnifiedIR.binder(body, feed, k)
            if x === UnifiedIR.UNDEF
                changed |= widenbinder!(𝕃ᵢ, frame, feed.target, p, Bottom)
                continue
            end
            rte = abstract_eval_special_value(interp, statementvalue(body, x), sstate, frame)
            merge_effects!(interp, frame, rte.effects)
            typ = rte.rt
            typ = rekey(𝕃ᵢ, frame, env, X == 0 ? feed.target : X, feed, typ, frame.ssavaluetypes[p])
            changed |= widenbinder!(𝕃ᵢ, frame, feed.target, p, typ)
        end
        # `widenbinder!` needs to know what was the same on the edges before this one
        for k = 1:feed.count
            changed |= notesource!(frame, UnifiedIR.binder(body, feed, k), UnifiedIR.value(body, feed, k), feed.target)
        end
    end
    X == 0 || (env = crossing(frame, env, X, to))
    segment = resume_point(frame, to)
    changed |= joinentry!(𝕃ᵢ, frame, segment, env, length(frame.cfg.blocks[segment].preds) == 1)
    changed && push!(frame.ip, segment)
    return nothing
end

"What is known where `segment` starts also has to hold if control comes with `env`. Has it changed?"
function joinentry!(𝕃ᵢ::AbstractLattice, frame::InferenceState, segment::Int, env::Environment, onlyedge::Bool=false)
    regions = frame.regions::RegionState
    changed = false
    if regions.saw_latestworld && !frame.bb_saw_latestworld[segment]
        frame.bb_saw_latestworld[segment] = true
        changed = true
    end
    old = regions.entry[segment]
    new = old === nothing ? env : joinfacts(𝕃ᵢ, old, env)
    if onlyedge && old !== nothing
        # As for the type of a statement, only the last visit counts. An earlier one can have had nothing to say about a row since
        # its type was narrower then.
        new = new === old && joinfacts(𝕃ᵢ, env, old) === env ? old : env
    end
    new === old && return changed
    regions.entry[segment] = new
    return true
end

"""
Binder `p` of operation `X` can also get the value `x`: see `same` in `RegionState`. Only a row before `X` is still the same value
wherever `p` can be used. Returns whether `p` has got a second source; then all that was concluded from the first is done again.
"""
function notesource!(frame::InferenceState, p::Int, x::UnifiedIR.Operand, X::Int)
    same = (frame.regions::RegionState).same
    old = Int(same[p])
    old == -1 && return false
    row = UnifiedIR.isrow(x) ? UnifiedIR.rowof(x) : 0
    (row == p || row != 0 && row == old) && return false
    if old == 0 && 0 < row < X
        same[p] = row
        return false
    end
    same[p] = -1
    old == 0 && return false
    queueusers!(frame, p)
    return true
end

"Binder `row` of operation `X` can also get a value of type `typ`. Has its type changed?"
function widenbinder!(𝕃ᵢ::AbstractLattice, frame::InferenceState, X::Int, row::Int, @nospecialize(typ))
    old = frame.ssavaluetypes[row]
    if old === NOT_FOUND
        new = typ
    else
        known = old
        if isa(old, Union{Conditional,MustAlias}) && isa(typ, Union{Conditional,MustAlias}) && old.slot != typ.slot
            if typ.slot > X && (frame.regions::RegionState).same[typ.slot] == old.slot
                # Both are binders of `X`, and got the same value on all edges before this one. That stays true, while `same` of a binder
                # of another operation can change, and nothing would take back what was concluded from it here.
                known = withsubject(old, typ.slot)
            elseif isa(old, Conditional) && isa(typ, Conditional)
                # Keep the outcomes that are known. What `old` says about its subject need not hold on this edge, so it cannot stay.
                known, typ = knownoutcome(old), knownoutcome(typ)
            end
        end
        known === old && ⊑(𝕃ᵢ, typ, old) && return false
        new = tmerge(𝕃ᵢ, known, typ)
        # Of two limited types that are equal but for their causes the one with fewer causes stays, though the other is not `⊑` it
        new === old && return false
    end
    frame.ssavaluetypes[row] = new
    queueusers!(frame, row)
    return true
end

function knownoutcome(cond::Conditional)
    val = maybe_extract_const_bool(cond)
    return val === nothing ? cond : Const(val)
end

"Visit all users and readers of binder `row` again, also those in the current segment: they do not come after this, as after a statement."
function queueusers!(frame::InferenceState, row::Int)
    for r in frame.ssavalue_uses[row]
        was_reached(frame, r) && push!(frame.ip, resume_point(frame, r))
    end
    queuereaders!(frame, row)
    return nothing
end

function queuereaders!(frame::InferenceState, row::Int)
    readers = (frame.regions::RegionState).readers
    k = Int(readers.first[row])
    while k != 0
        push!(frame.ip, Int(readers.segment[k]))
        k = Int(readers.next[k])
    end
    return nothing
end

"""
    throwto!(interp, frame::InferenceState, env::Environment, exct)

The current row may throw a value of type `exct`. After `update_exc_bestguess!`, its handler, if any, starts with the facts of `env`
about rows before the `try`, and its parameters get what `Source.stashes` has for this row (rule 7): see `showstashes!`. `env` is what
was known before the row, not what a refinement of it adds. The first parameter is the exception and gets its type where the
handler starts, with the effects of `the_exception_info` if it is used.
"""
function throwto!(interp::AbstractInterpreter, frame::InferenceState, env::Environment, @nospecialize(exct))
    exct === Union{} || update_exc_bestguess!(interp, exct, frame)
    handler = gethandler(frame)
    handler === nothing && return nothing
    𝕃ᵢ = typeinf_lattice(interp)
    regions = frame.regions::RegionState
    body = regions.source.ir.body
    changed = showstashes!(interp, frame, Int(regions.source.stashes.at[frame.currpc]))
    T = handler.enter_idx
    segment = handler_entry(frame, handler)
    to = first(UnifiedIR.regionrows(body, last(UnifiedIR.regions(body, T))))
    changed |= joinentry!(𝕃ᵢ, frame, segment, crossing(frame, env, T, to))
    changed && push!(frame.ip, segment)
    return nothing
end

"""
    showstashes!(interp, frame::InferenceState, start::Int)::Bool

Control can go to the handler of a `try` from a place with node `start` of `Source.stashes`. All values that can be current there are `shown`
to the handler from now on: such a value goes to its parameter now if its `stash` has been reached, and again on each visit of the
`stash`, which is one of the users of the value. So the row that throws need not read it again, and each node is looked at
once in a frame. Has a parameter changed?
"""
function showstashes!(interp::AbstractInterpreter, frame::InferenceState, start::Int)
    regions = frame.regions::RegionState
    shown = regions.shown
    (start == 0 || shown[start]) && return false
    nodes = regions.source.stashes.nodes
    values = Int[]
    work = Int[start]
    while !isempty(work)
        k = pop!(work)
        (k == 0 || shown[k]) && continue
        shown[k] = true
        node = nodes[k]
        if node.row == 0
            push!(work, Int(node.b))
            push!(work, Int(node.a))
        elseif node.row < 0
            was_reached(frame, -Int(node.row)) && push!(work, Int(node.a)) # or it waits for `openexit!`
        else
            push!(values, k)
        end
    end
    changed = false
    for k in sort!(values) # in the order of the rows
        was_reached(frame, Int(nodes[k].row)) && (changed |= feedhandler!(interp, frame, k))
    end
    return changed
end

"The current row is an `exit` for which the nodes from `k` on wait: what of them is `shown` goes to the handler."
function openexit!(interp::AbstractInterpreter, frame::InferenceState, k::Int)
    k == 0 && return nothing
    regions = frame.regions::RegionState
    nodes = regions.source.stashes.nodes
    while k != 0
        regions.shown[k] && showstashes!(interp, frame, Int(nodes[k].a))
        k = Int(nodes[k].b)
    end
    return nothing
end

"""
The value of node `k` goes to its parameter of the handler: its type with what was known of it at the `stash`, through `rekey`. That stays true:
the row has the same value until the next `stash`. Whatever this reads has the segment of the `stash` as a reader (rule 6), also if it is another
one that throws. If the parameter has changed, the handler is visited again.
"""
function feedhandler!(interp::AbstractInterpreter, frame::InferenceState, k::Int)
    regions = frame.regions::RegionState
    body = regions.source.ir.body
    node = regions.source.stashes.nodes[k]
    row = Int(node.row)
    feed = UnifiedIR.feed(body, row)::UnifiedIR.Feed
    x = UnifiedIR.value(body, feed, Int(node.a))
    p = UnifiedIR.binder(body, feed, Int(node.a))
    𝕃ᵢ = typeinf_lattice(interp)
    typ = Bottom
    if x !== UnifiedIR.UNDEF
        current = frame.currbb
        frame.currbb = resume_point(frame, row)
        env = Environment(regions.stashed[k], regions.env.rows)
        if UnifiedIR.isrow(x)
            typ = rekey(𝕃ᵢ, frame, env, feed.target, nothing, env[UnifiedIR.rowof(x)].typ)
        else
            sstate = StatementState(env, regions.saw_latestworld)
            typ = abstract_eval_special_value(interp, statementvalue(body, x), sstate, frame).rt
        end
        frame.currbb = current
    end
    widenbinder!(𝕃ᵢ, frame, feed.target, p, typ) || return false
    segment = resume_point(frame, first(UnifiedIR.regionrows(body, feed.region)))
    # or it waits until something has been thrown
    regions.entry[segment] === nothing || push!(frame.ip, segment)
    return true
end

"Row `row`, a `stash` or `try` whose values have the nodes from `k` on, is reached: the effects of the values, and those that are `shown` go to the handler."
function visitstash!(interp::AbstractInterpreter, frame::InferenceState, row::Int, k::Int)
    regions = frame.regions::RegionState
    body = regions.source.ir.body
    nodes = regions.source.stashes.nodes
    k == 0 && return nothing
    feed = UnifiedIR.feed(body, row)::UnifiedIR.Feed
    while k <= length(nodes) && nodes[k].row == row
        literaleffect!(interp, frame, UnifiedIR.value(body, feed, Int(nodes[k].a)))
        regions.stashed[k] = regions.env.facts
        regions.shown[k] && feedhandler!(interp, frame, k)
        k += 1
    end
    return nothing
end

"""
    assign!(𝕃ᵢ, frame::InferenceState, row::Int, typ)

`record_ssa_assign!`, which queues the segments of the operands, and then those in `readers`. The type may also become
narrower: a call can have a better result on a later visit.
"""
function assign!(𝕃ᵢ::AbstractLattice, frame::InferenceState, row::Int, @nospecialize(typ))
    old = frame.ssavaluetypes[row]
    record_ssa_assign!(𝕃ᵢ, row, typ, frame)
    frame.ssavaluetypes[row] === old || queuereaders!(frame, row)
    return nothing
end
