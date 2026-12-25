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
The passes on `UnifiedIR` in their order. `optimize_until` is one of these names or its number:
the code as imported, with callees in the place of calls, after SROA, and after globals and dead code, which are one step.
"""
const UNIFIED_PASS_NAMES = String["CC: IMPORT", "CC: INLINING", "CC: SROA", "CC: ADCE"]
const STAGE_IMPORT, STAGE_INLINING, STAGE_SROA, STAGE_ALL = 1, 2, 3, 4
const OTHER_PASS_NAMES = Pair{String,Int}["CC: CONVERT" => STAGE_IMPORT, "CC: SLOT2REG" => STAGE_IMPORT,
    "CC: COMPACT_1" => STAGE_IMPORT, "CC: COMPACT_2" => STAGE_INLINING, "CC: GLOBALS" => STAGE_ALL, "CC: COMPACT_3" => STAGE_ALL]

"""
    stagenumber(optimize_until)::Int

The number of the pass after which to stop, all if `optimize_until` is `nothing`. The name of a pass on `IRCode` stands for
the first one here that has done what that pass does.
"""
stagenumber(::Nothing) = STAGE_ALL
function stagenumber(optimize_until::Union{Int,String})
    if isa(optimize_until, Int)
        1 <= optimize_until <= length(UNIFIED_PASS_NAMES) && return optimize_until
    else
        for i in 1:length(UNIFIED_PASS_NAMES)
            UNIFIED_PASS_NAMES[i] == optimize_until && return i
        end
        for (name, i) in OTHER_PASS_NAMES
            name == optimize_until && return i
        end
    end
    error("invalid `optimize_until` argument, no such optimization pass")
end
# Where the passes on `IRCode` stop for the same: a body that is refused goes there.
ircode_stage(stage::Int) = stage == STAGE_IMPORT ? "CC: COMPACT_1" : stage == STAGE_INLINING ? "CC: COMPACT_2" :
    stage == STAGE_SROA ? "CC: SROA" : nothing

"""
    run_unified_passes(ci::CodeInfo, opt::OptimizationState, stage::Int, regions::Bool=false)

The code `ci`, as inference leaves it, after the pass `stage` of `UNIFIED_PASS_NAMES`: an `IRCode`, or with `regions` the
`UnifiedIR.IR`. The result is `nothing` if the import or an export refuses the body.
Then `ci` and `opt` are as they were, but for worlds that are fewer and edges that are more than needed. Any other
exception is a mistake and is not caught, like one in the other passes.
"""
function run_unified_passes(ci::CodeInfo, opt::OptimizationState, stage::Int, regions::Bool=false)
    try
        new = unified_passes(ci, opt, stage)
        regions && return new
        @zone "CC: UIR_EXPORT" ir = export_ircode(new)
        return ir
    catch e
        countrefused(e) || rethrow()
        return nothing
    end
end
"Is `e` what the import and the export throw if they refuse a body? Then it is counted."
function countrefused(@nospecialize(e))
    isa(e, UnifiedIR.ImportError) || isa(e, UnifiedIR.ExportError) || return false
    @atomic UNIFIED_REFUSED.n += 1
    return true
end

"The same before the export."
function unified_passes(ci::CodeInfo, opt::OptimizationState, stage::Int=STAGE_ALL)
    inferred = opt.inferred # changed by nobody: the other passes start from it if these refuse the body
    @zone "CC: UIR_IMPORT" new = checked(inferred === nothing ? import_inferred(ci, opt) : dropunused!(copy(inferred)))
    return unified_passes(new, opt, stage)
end
# From what `convert_to_ircode!` makes of `ci`, to compare with. Goes away with that.
unified_passes(ir::IRCode, ci::CodeInfo, opt::OptimizationState, stage::Int=STAGE_ALL) =
    unified_passes(checked(import_ircode(ir, ci, opt)), opt, stage)
unified_passes(new::UnifiedIR.IR, opt::OptimizationState, stage::Int) = unified_passes(new, PassState(opt), stage)
function unified_passes(new::UnifiedIR.IR, state::PassState, stage::Int)
    stage == STAGE_IMPORT && return new
    new = inline(new, state)
    stage == STAGE_INLINING && return new
    return simplify(new, state; dead=stage != STAGE_SROA)
end

"""
    typeinf_unifiedir(interp, match::MethodMatch, optimize_until=nothing) -> (ir::Union{UnifiedIR.IR,Nothing}, returntype::Type)
    typeinf_unifiedir(interp, mi::MethodInstance, optimize_until=nothing) -> (ir::Union{UnifiedIR.IR,Nothing}, returntype::Type)

As `typeinf_ircode`, but the passes on `UnifiedIR` run whatever `OptimizationParams.unified` says, and their result is not exported.
If the body is refused, or if inference fails, `ir` is `nothing` and `returntype` is `Any`.
"""
typeinf_unifiedir(interp::AbstractInterpreter, match::MethodMatch, optimize_until::Union{Int,String,Nothing}=nothing) =
    typeinf_unifiedir(interp, specialize_method(match), optimize_until)
function typeinf_unifiedir(interp::AbstractInterpreter, mi::MethodInstance, optimize_until::Union{Int,String,Nothing}=nothing)
    stage = stagenumber(optimize_until)
    frame = typeinf_frame(interp, mi, false)
    frame === nothing && return nothing, Any
    opt = OptimizationState(frame, interp)
    ir = run_unified_passes(opt.src, opt, stage, true)
    return ir, ir === nothing ? Any : widenconst(ignorelimited(frame.result.result))
end

"""
    keepsregions(interp)::Bool

May what the optimizer makes stay `UnifiedIR` until it is stored? Not for an interpreter of a package: it may have methods of
`ipo_dataflow_analysis!`, `finishopt!` and `src_inlining_policy` that expect an `IRCode`, and read that of a `SemiConcreteResult`.
"""
keepsregions(::AbstractInterpreter) = false
keepsregions(::NativeInterpreter) = true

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

"May a `code_coverage_effect` stand before this statement? Not among phi nodes, and not between a call that throws and the `unreachable` behind it."
maycover(@nospecialize(stmt)) =
    !(isa(stmt, PhiNode) || isa(stmt, PhiCNode) || isunreachable(stmt))
isunreachable(@nospecialize(stmt)) = isa(stmt, ReturnNode) && !isdefined(stmt, :val)
