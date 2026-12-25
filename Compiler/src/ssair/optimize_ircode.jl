# This file is a part of Julia. License is MIT: https://julialang.org/license

# For packages that make or change an `IRCode`: the optimizer from inlining on.

"""
    optimize_ircode(ir::IRCode, opt::OptimizationState; inline=true)::IRCode
    optimize_ircode(ir::IRCode, inlining::InliningState; inline=true, propagate_inbounds=false)::IRCode
    optimize_ircode(ir::IRCode, interp::AbstractInterpreter; inline=true, propagate_inbounds=false)::IRCode

Inlining (unless `inline` is `false`), SROA and dead code for an `ir` in SSA form that did not come from inference as it is
now. With `opt` the globals are resolved too, as for Julia's own code. These are the passes that the optimizer runs for the
interpreter, on `UnifiedIR` or on `IRCode`, see `OptimizationParams.unified`; no caller needs to know which.

- The types, flags and call infos in `ir` are believed, and only a call that has an info is inlined. For statements that
  are new, call `ir_abstract_constant_propagation` first.
- `ir` may be changed. Pass a `copy` to keep it. The infos are shared with a copy, and with them bodies of callees that the
  passes on `IRCode` use up: to optimize both, set `OptimizationParams.preserve_local_sources`.
- What is inlined is decided for the interpreter as always: by its `src_inlining_policy`, `OptimizationParams`, lattice and
  code cache. The code is valid only in the worlds of `ir`, which should be only that of the interpreter if it calls
  anything that is inlined.
- The edges of what is inlined go to `inlining.edges`, or `opt.inlining.edges`. The code is valid only while they and the
  edges of the inference that made `ir` hold: a call that is deleted, and not inlined, leaves no edge here. With only an
  `interp` nobody gets the edges, so that method is for code that is not kept when a method changes.
- With `opt`, the result and `opt.src` get the worlds in which both were valid and the globals mean the same.
"""
function optimize_ircode(ir::IRCode, opt::OptimizationState; inline::Bool=true)
    narrow_valid_worlds!(opt, get_inference_world(opt.inlining.interp), ir.valid_worlds)
    return optimize_ircode(ir, opt.inlining, opt, opt.src.propagate_inbounds, inline)
end
optimize_ircode(ir::IRCode, inlining::InliningState; inline::Bool=true, propagate_inbounds::Bool=false) =
    optimize_ircode(ir, inlining, nothing, propagate_inbounds, inline)
optimize_ircode(ir::IRCode, interp::AbstractInterpreter; inline::Bool=true, propagate_inbounds::Bool=false) =
    optimize_ircode(ir, InliningState(interp), nothing, propagate_inbounds, inline)

function optimize_ircode(ir::IRCode, inlining::InliningState, opt::Union{Nothing,OptimizationState},
                         propagate_inbounds::Bool, inline::Bool)
    length(ir.new_nodes) == 0 || (ir = apart(compact!)(ir)::IRCode)
    if OptimizationParams(inlining.interp).unified
        new = nothing
        try
            new = export_ircode(optimize_regions(ir, inlining, opt, propagate_inbounds, inline))
        catch e
            countrefused(e) || rethrow()
        end
        new === nothing || return new
    end
    return apart(run_ircode_passes)(ir, inlining, opt, propagate_inbounds, inline)::IRCode
end

function optimize_regions(ir::IRCode, inlining::InliningState, opt::Union{Nothing,OptimizationState},
                          propagate_inbounds::Bool, inline::Bool)
    state = PassState(optimizer_lattice(inlining.interp),
        InliningState(inlining.edges, inlining.interp, inlining.opt_cache, true), opt, propagate_inbounds)
    new = checked(dropunused!(import_ircode(ir)))
    return inline ? unified_passes(new, state, STAGE_ALL) : simplify(new, state)
end

# The passes on `IRCode` from inlining on.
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
