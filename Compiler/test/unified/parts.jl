# This file is a part of Julia. License is MIT: https://julialang.org/license

# The optimizer in parts, for the tests of one of them: the others do nothing then, or the pass on `IRCode` does the work,
# between an export and an import. Goes away with those passes.

using .Compiler: IncrementalCompact, InliningState, export_ircode, import_ircode

"""
Who does the work of each part: `:new`, the pass on `UnifiedIR`; `:today`, the pass on `IRCode`; `:none`. With
`inline=:borrowed`, today's inliner decides and the new splice does the rest. `sroa` is for values that do not change;
`:today` does the work of `sroa` and `mutable` at once.
"""
const NOPARTS = (; inline=:none, sroa=:none, mutable=:none, globals=:none, dead=:none)
const NEWPARTS = map(_ -> :new, NOPARTS)
const TODAYPARTS = Base.merge(map(_ -> :today, NOPARTS), (; mutable=:none))
const PARTS = Ref{NamedTuple}(NEWPARTS)

"Calls `f()` while `optimized` uses these parts of the optimizer."
function withpasses(f; parts...)
    old = PARTS[]
    PARTS[] = Base.merge(NOPARTS, values(parts))
    try
        return f()
    finally
        PARTS[] = old
    end
end

function verified(ir::IR)
    problems = verify(ir)
    isempty(problems) || error("not valid: ", first(problems), "\n", shown(ir))
    return ir
end
"`f` changes the body as an `IRCode`. Extra columns are lost, and unordered regions refused."
through_ircode(f, ir::IR) = verified(import_ircode(Compiler.compact!(f(export_ircode(ir)), true)))

"As `Compiler.unified_passes`, with the parts of `withpasses`, and every step is verified."
function passesinparts(ir::IRCode, ci::Core.CodeInfo, opt::Compiler.OptimizationState, stage::Int=4)
    parts = PARTS[]
    new = verified(import_ircode(ir, ci, opt))
    stage == 1 && return new
    state = PassState(opt)
    if parts.inline === :today
        # This one wants callees as `IRCode`.
        today = InliningState(state.inlining.edges, state.inlining.interp, state.inlining.opt_cache)
        new = through_ircode(x -> Compiler.ssa_inlining_pass!(x, today, state.propagate_inbounds), new)
    elseif parts.inline !== :none
        p = parts.inline === :borrowed ? borrowed(new, state) : Plan(new, state)
        parts.inline === :borrowed || Compiler.decide!(p, state)
        new = verified(applyplan(p, state))
    end
    stage == 2 && return new
    p = Plan(new, state)
    more = true
    parts.sroa === :new && (more = Compiler.sroa!(p, state))
    if parts.sroa === :today || parts.mutable === :today
        # What the splice leaves unused must go before today's SROA counts uses.
        p = Plan(through_ircode(x -> Compiler.sroa_pass!(Compiler.compact!(x, true), state.inlining), verified(applyplan(p, state))), state)
    elseif more && parts.mutable === :new
        p = Compiler.settled(p, state)
        if Compiler.mutable!(p, state)
            p = Plan(verified(applyplan(p, state)), state)
            Compiler.finalizers!(p, state)
        end
    end
    stage == 3 && return verified(applyplan(p, state))
    p = Plan(verified(applyplan(p, state)), state)
    if parts.globals === :today
        p = Plan(through_ircode(x -> Compiler.reformulate_globals_pass!(x, opt), p.ir), state)
    elseif parts.globals === :new
        Compiler.globals!(p, state)
    end
    parts.dead === :new && Compiler.dead!(p, state)
    new = verified(applyplan(p, state))
    parts.dead === :today && (new = through_ircode(x -> adcetoday!(x, state), new))
    return new
end

function adcetoday!(ir::IRCode, state::PassState)
    # `adce_pass!` drops a `typeassert` that holds, and counts on `sroa_pass!` for that nobody uses its value.
    compact = IncrementalCompact(ir)
    for ((_, idx), stmt) in compact
        Compiler.is_known_call(stmt, typeassert, compact) && Compiler.canonicalize_typeassert!(compact, idx, stmt::Expr)
    end
    return Compiler.adce_pass!(Compiler.finish(compact), state.inlining)[1]
end

struct TodoInfo <: Compiler.CallInfo # marks a call until it is a row again
    item::Any
    info::Compiler.CallInfo
end
"The plan with what `assemble_inline_todo!` wants to have inlined, and the body with what it has changed."
function borrowed(ir::IR, state::PassState)
    code = export_ircode(ir)
    for (idx, item) in Compiler.assemble_inline_todo!(code, state.inlining)
        inst = code[Core.SSAValue(idx)]
        inst[:info] = TodoInfo(item, inst[:info])
    end
    p = Plan(import_ircode(Compiler.compact!(code)), state)
    for i in 1:nrows(p.ir.body)
        info = UnifiedIR.rowinfo(p, i)
        isa(info, TodoInfo) || continue
        UnifiedIR.setinfo!(p, i, info.info === Compiler.NoCallInfo() ? nothing : info.info)
        Compiler.inline_row!(p, state, i, info.item)
    end
    return p
end
