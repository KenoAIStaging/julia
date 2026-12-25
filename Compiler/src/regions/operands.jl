# This file is a part of Julia. License is MIT: https://julialang.org/license

# Operands and subjects
# =====================
# The rules for calls, builtins and conditions learn about the operands of the current statement
# from the functions below, `abstract_eval_value`, `holds_slot_value` and `widen_stale_slotwrapper`,
# and not from the statement or the `VarTable`, whose form is known only to `typeinf_local` and them.
#
# The subject of a `Conditional`, a `MustAlias` or a refinement is what its `slot` names: a variable
# whose type the refinement narrows. An operand has a subject if it holds the current value of one.

# The state of variable or argument `e` at the current statement, or `nothing` if it is not known.
operand_state(e::Union{SlotNumber,Argument}, @nospecialize(vtypes::Union{VarTable,Nothing}), ::AbsIntState) =
    vtypes === nothing ? nothing : vtypes[slot_id(e)]

# The type of `s` at the current statement. A lowered or optimized body has one for all uses of `s`.
abstract_eval_ssavalue(s::SSAValue, ::Union{VarTable,Nothing}, sv::AbsIntState) = abstract_eval_ssavalue(s, sv)
# On `UnifiedIR`, something can be known about it.
abstract_eval_ssavalue(s::SSAValue, env::Environment, ::InferenceState) = env[s.id].typ

# The subject whose current value operand `arg` holds, or `nothing`.
@nospecializeinfer function refinement_subject(@nospecialize(arg), @nospecialize(vtypes::Union{VarTable,Nothing}), sv::AbsIntState)
    slot = ssa_def_slot(arg, vtypes, sv)
    return slot === nothing ? nothing : slot_id(slot)
end

# In a frame on `UnifiedIR` each row is its own variable. The value of a constant that was loaded is none: a test says
# something about what it is compared with.
function region_subject(@nospecialize(arg), sv::InferenceState)
    row = statementrow(arg)
    row == 0 && return nothing
    stmt = sv.src.code[row]
    if isa(stmt, GlobalRef) || isexpr(stmt, :static_parameter)
        isa(ignorelimited(sv.ssavaluetypes[row]), Const) && return nothing
    end
    return SlotNumber(row)
end

# The definition of `subject` that is current, for the `ssadef` of a new `Conditional` or `MustAlias`.
@nospecializeinfer function subject_def(subject::Int, @nospecialize(vtypes::Union{VarTable,Nothing}), ::AbsIntState)
    @assert vtypes !== nothing
    return current_ssadef(subject, vtypes)
end
@nospecializeinfer current_ssadef(slot::Int, @nospecialize(vtypes::VarTable)) =
    isa(vtypes, Environment) ? 0 : vtypes[slot].ssadef # a row has one definition

# The subject that the signature of a call refines when operand `arg` is passed to it, or `nothing`.
# Other than `refinement_subject` this does not look through SSA values.
function refinable_operand(@nospecialize(arg), sv::InferenceState)
    if regionstate(sv) !== nothing
        slot = region_subject(arg, sv)
        return slot === nothing ? nothing : slot_id(slot)
    end
    return isa(arg, SlotNumber) ? slot_id(arg) : nothing
end

# Add `subject => typ` to the refinements that one call makes, `nothing` if there are none yet, and
# return them. With `replace=false` a refinement of `subject` that is already there stays.
# Here the refinements are a table indexed by slot, or a list of `SlotRefinement`s for a frame on `UnifiedIR`,
# where the narrowest one of a subject counts. Only `typeinf_local` reads it.
function add_refinement!(refinements::Union{Nothing,Vector{Any}}, subject::Int, @nospecialize(typ),
                         sv::InferenceState; replace::Bool=true)
    if regionstate(sv) !== nothing
        refinements === nothing && (refinements = Any[])
        if !replace
            for refinement in refinements
                slot_id((refinement::SlotRefinement).slot) == subject && return refinements
            end
        end
        push!(refinements, SlotRefinement(subject, typ))
        return refinements
    end
    if refinements === nothing
        refinements = fill!(Vector{Any}(undef, length(sv.slottypes)), nothing)
    end
    if replace || refinements[subject] === nothing
        refinements[subject] = typ
    end
    return refinements
end

issamefield(@nospecialize(a), @nospecialize(b)) = isa(a, MustAlias) && isa(b, MustAlias) && is_same_alias(a, b)
