# This file is a part of Julia. License is MIT: https://julialang.org/license

# What there is to ask of a frame of inference that works for both forms of it: on lowered code, and on `UnifiedIR` (see `state.jl`).

"""
    infers_on_regions(interp::AbstractInterpreter)::Bool

May methods that `interp` infers have a frame with `regions`, if `InferenceParams.unified` is on? The state of such a frame has
another form: `bb_states` is empty, there are no variables but the arguments, `currpc` is a row, and until inference of the frame ends
`src` has one statement per row. So an interpreter whose methods look at that state has to say itself that they can read both forms, with
`source_statement`, `state_at` and `unassigned_variable`, say. All others get frames on lowered code, whatever the parameter says.
"""
infers_on_regions(::AbstractInterpreter) = false
infers_on_regions(::NativeInterpreter) = true

"""
    regionstate([interp::AbstractInterpreter,] sv::InferenceState)::Union{RegionState,Nothing}

`sv.regions`. For an interpreter that never asks for it, it is known to be `nothing` where the caller is compiled. So whoever chooses between
the two forms of a frame has to do it with this, or the code for both is compiled for each interpreter. Give it `interp` if it is there:
often its type is known better than that of `sv`.
"""
regionstate(interp::AbstractInterpreter, sv::InferenceState) = infers_on_regions(interp) ? sv.regions : nothing
regionstate(sv::InferenceState{I}) where {I<:AbstractInterpreter} = regionstate(sv.interp::I, sv)

"Is `sv.src` code? Else it has one statement per row of a `Source`, and so it stays if nobody reads it, see `iscoderead`."
hascode(sv::InferenceState) = sv.regions === nothing || sv.regions.rows !== nothing

"""
    InferenceState(result::InferenceResult, source::Source, cache_mode::UInt8, interp)

A frame for inference on `UnifiedIR`, see `region_frame`. Its `CodeInfo` is its own, but for the statements and locations of a
`NativeInterpreter`'s frame, which belong to `source`: nobody may change them, see `hascode`.

Other interpreters may have methods that change `src.code` of a new frame, as was possible with lowered code. They get a copy, so that what
they write does not reach the other frames of the method, with which the code of another interpreter would be wrong. It also has no
effect on the body that is optimized: who wants other code has to make another `Source`.
"""
function InferenceState(result::InferenceResult, source::Source, cache_mode::UInt8, interp::I) where {I<:AbstractInterpreter}
    if isa(interp, NativeInterpreter)
        src = ccall(:jl_copy_code_info, Ref{CodeInfo}, (Any,), source.src) # shallow: the arrays are still those of `source`
    else
        src = copy(source.src)
    end
    src.parent = result.linfo
    return InferenceState{I}(result, src, cache_mode, interp, source)
end
"The handlers of a frame, whose types are its own."
function region_handlers(source::Source)
    isempty(source.trys) && return nothing
    code = source.src.code
    handlers = TryCatchFrame[TryCatchFrame(code[pc]::EnterNode, pc) for pc in source.trys]
    return HandlerInfo{TryCatchFrame}(handlers, source.handler_at)
end

# The handler whose exception `:the_exception` reads at statement `pc`, or `nothing`.
function get_exception_handler(frame::InferenceState, pc::Int=frame.currpc)
    handler_info = frame.handler_info
    handler_info === nothing && return nothing
    handler_idx = handler_info.handler_at[pc][2]
    handler_idx == 0 && return nothing
    return handler_info.handlers[handler_idx]
end

# Inference of a frame can only be resumed at certain points, the starts of its basic blocks.
# The members of `frame.ip` are such points, in the order in which they are visited: to have statement `pc` visited again,
# push `resume_point(frame, pc)`; `handler_entry` is the point where `handler` starts. A point is the number of a basic block,
# or in a frame with `regions` the turn of a segment, see `visitorder`.
resume_point(frame::InferenceState, pc::Int) = point_of_block(frame, block_for_inst(frame.cfg, pc))
function point_of_block(frame::InferenceState, block::Int)
    regions = regionstate(frame)
    return regions === nothing ? block : Int(regions.source.turn[block])
end
function handler_entry(frame::InferenceState, handler::TryCatchFrame)
    enter = frame.src.code[handler.enter_idx]::EnterNode
    return resume_point(frame, enter.catch_dest)
end

set_curr_stmt_info!(sv::InferenceState, info::CallInfo) = (sv.stmt_info[sv.currpc] = info; nothing)
set_curr_stmt_info!(sv::IRInterpretationState, info::CallInfo) = (sv.ir.stmts[sv.curridx][:info] = info; nothing)
