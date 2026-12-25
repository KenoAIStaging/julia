# This file is a part of Julia. License is MIT: https://julialang.org/license

# With the passes on `UnifiedIR` as the default of a build, its image has no code of the passes on `IRCode` (see `apart`).

using Test

# In a process of its own: the session of the tests may have used these passes already.
const PROGRAM = """
    const C = Base.Compiler
    "The functions among the code of the passes on `IRCode` for which there is native code."
    function compiled()
        names = Set{Symbol}()
        Base.visit(Core.methodtable) do m
            C.is_ircode_part(m) || return true
            for mi in Base.specializations(m)
                code = isdefined(mi, :cache) ? mi.cache : nothing
                while code !== nothing
                    code.invoke == C_NULL || push!(names, m.name)
                    code = isdefined(code, :next) ? code.next : nothing
                end
            end
            return true
        end
        return join(sort!(collect(names)), ' ')
    end
    println(C.IRCODE_PASSES_APART)
    println(length(C.IRCODE_PARTS))
    println(compiled())
    interp = C.NativeInterpreter(; inf_params=C.InferenceParams(; unified=false), opt_params=C.OptimizationParams(; unified=false))
    Base.code_typed(gcd, (Int, Int); interp)
    println(compiled())
    """

# What the passes on `UnifiedIR`, inference or `show` call directly. If a change adds a function here that is not as small
# as these, the call has to go through `apart`.
const NEEDED = Set(["BBIdxIter", "SkipToken", "TypesView", "_global_call_singleton", "abstract_call", "abstract_eval_ssavalue", "bbidxiter",
    "collect_limitations!", "concrete_eval_code", "getindex", "iterate", "narrow_forwarded_value", "replace_code_newstyle!", "types", "world1_const"])
# What both optimizers use, between the passes on `IRCode` in the same file: in `inlining.jl` what decides about a call,
const DECIDES = Set(["InferredCode", "add_inlining_dispatch_edge!", "analyze_method!", "call_item", "compileable_specialization", "compute_inlining_cases",
    "concrete_result_item", "early_special_case", "extract_indirect_invoke", "finalizer_resolution", "get_local_code", "handle_any_call_result!",
    "handle_call_result!", "handle_concrete_result!", "handle_semi_concrete_result!", "has_instrumented_frame", "info_effects", "invoke_call_item",
    "invoke_expr_item", "ir_inline_linetable!", "is_builtin", "is_valid_type_for_apply_rewrite", "late_special_case", "may_have_fcalls",
    "may_inline_concrete_result", "resolve_todo", "semiconcrete_result_item", "validate_sparams"])
# and in `optimize.jl` the entry, and what looks up globals and the results of escape analysis.
const FRAME = Set(["GetNativeEscapeCache", "changed_lineinfo", "is_ipo_dataflow_analysis_profitable", "narrow_valid_worlds!", "optimize",
    "reformulate_read", "reformulate_write", "resolve_read"])

@testset "the passes on `IRCode` are not in the image" begin
    apart, parts, atstart, afteruse = eachline(`$(Base.julia_cmd()) --startup-file=no -e $PROGRAM`)
    # Without closures: their names have numbers, and each belongs to one of these functions.
    atstart, afteruse = map(names -> Set(filter(!startswith('#'), split(names))), (atstart, afteruse))
    passes = Set(["convert_to_ircode!", "sroa_pass!", "adce_pass!"])
    @test parse(Int, parts) == 10
    @test passes ⊆ afteruse # they are found if they are there
    if parse(Bool, apart)
        @test setdiff(atstart, NEEDED, DECIDES, FRAME) == Set{String}()
    else
        @test passes ⊆ atstart
    end
end
