# This file is a part of Julia. License is MIT: https://julialang.org/license

# The optimizer on `UnifiedIR`: from inferred code to optimized code.

checked(ir::UnifiedIR.IR) = is_asserts() ? verified(ir) : ir
@noinline function verified(ir::UnifiedIR.IR)
    problems = UnifiedIR.verify(ir)
    isempty(problems) || throw(ErrorException(problems[1].message))
    return ir
end

"A plan like `p`, or `p` applied and a new one if it has columns that a pass has added."
function settled(p::Plan, state::PassState)
    for x in p.added
        isbinder(x.kind) && return Plan(checked(applyplan(p, state)), state)
    end
    return p
end

"The body with callees in the place of calls. It has no unordered region."
function inline(ir::UnifiedIR.IR, state::PassState)
    @assert !hasunordered(ir.body) "inlining would lose the order of effects"
    p = Plan(ir, state)
    decide!(p, state)
    return checked(applyplan(p, state))
end

"""
    simplify(ir, state; dead=true)::UnifiedIR.IR

SROA, globals and dead code; SROA alone without `dead`. A body with unordered regions may go through this too, but not
through more, and without `state.opt`.
"""
function simplify(ir::UnifiedIR.IR, state::PassState; dead::Bool=true)
    # Where a row may name later ones, a pass can find out something after it has seen the row that needed it. So for such a
    # body all is repeated until nothing changes. Each round but the last makes something constant or takes something away.
    # Most bodies need a few rounds. One in which each `if` decides one that comes earlier takes time quadratic in its size.
    for _ in 1:nrows(ir.body)
        new = simplifyonce(ir, state, dead)
        (new === ir || !hasunordered(new.body)) && return new
        ir = new
    end
    return ir
end
function simplifyonce(ir::UnifiedIR.IR, state::PassState, dead::Bool)
    p = Plan(ir, state)
    if sroa!(p, state)
        p = settled(p, state)
        if mutable!(p, state)
            p = Plan(checked(applyplan(p, state)), state)
            finalizers!(p, state)
            p = Plan(checked(applyplan(p, state)), state)
        end
    end
    dead || return checked(applyplan(p, state))
    p = settled(p, state)
    state.opt === nothing || globals!(p, state)
    dead!(p, state)
    return checked(applyplan(p, state))
end

mutable struct RefusedCount
    @atomic n::Int
end
"How many bodies `run_unified_passes` left to the other passes, also while the image was built. Tests require zero."
const UNIFIED_REFUSED = RefusedCount(0)

"""
    run_unified_passes(ci::CodeInfo, opt::OptimizationState, stage::Int, regions::Bool=false)

The code `ci`, as inference leaves it, after all passes that work on `UnifiedIR`. `stage` is the number of the pass in
`ALL_PASS_NAMES` after which to stop, from 3 on. The result is an `IRCode`, or with `regions` the `UnifiedIR.IR`. It is
`nothing` if the import or an export refuses the body. Then `ci` and `opt` are as they were, but for worlds that are fewer
and edges that are more than needed. Any other exception is a mistake and is not caught, like one in the other passes.
"""
function run_unified_passes(ci::CodeInfo, opt::OptimizationState, stage::Int, regions::Bool=false)
    try
        new = unified_passes(ci, opt, stage)
        regions && return new
        @zone "CC: UIR_EXPORT" ir = export_ircode(new)
        return ir
    catch e
        isa(e, UnifiedIR.ImportError) || isa(e, UnifiedIR.ExportError) || rethrow()
        @atomic UNIFIED_REFUSED.n += 1
        return nothing
    end
end

"The same before the export."
function unified_passes(ci::CodeInfo, opt::OptimizationState, stage::Int=length(ALL_PASS_NAMES))
    @zone "CC: UIR_IMPORT" new = checked(import_inferred(ci, opt))
    return unified_passes(new, opt, stage)
end
# From what `convert_to_ircode!` makes of `ci`, to compare with. Goes away with that.
unified_passes(ir::IRCode, ci::CodeInfo, opt::OptimizationState, stage::Int=length(ALL_PASS_NAMES)) =
    unified_passes(checked(import_ircode(ir, ci, opt)), opt, stage)
function unified_passes(new::UnifiedIR.IR, opt::OptimizationState, stage::Int)
    stage <= 3 && return new                    # COMPACT_1
    state = PassState(opt)
    new = inline(new, state)
    stage <= 5 && return new                    # INLINING, COMPACT_2
    return simplify(new, state; dead=stage != 6) # SROA; the others are one step
end
