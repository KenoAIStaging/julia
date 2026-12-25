# This file is a part of Julia. License is MIT: https://julialang.org/license

# With the passes on `UnifiedIR` as the default of a build, its image has no code of the passes on `IRCode` (see `apart`).

using Test

# In a process of its own: the session of the tests may have used these passes already.
const PROGRAM = """
    const C = Base.Compiler
    "The functions in the files of the passes on `IRCode` for which there is native code."
    function compiled()
        names = Set{Symbol}()
        Base.visit(Core.methodtable) do m
            m.module === C && m.file in C.IRCODE_FILES || return true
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
    println(length(C.IRCODE_FILES))
    println(compiled())
    interp = C.NativeInterpreter(; inf_params=C.InferenceParams(; unified=false), opt_params=C.OptimizationParams(; unified=false))
    Base.code_typed(gcd, (Int, Int); interp)
    println(compiled())
    """

# What the passes on `UnifiedIR`, inference or `show` call directly. If a change adds a function here that is not as small
# as these, the call has to go through `apart`.
const NEEDED = Set(["SkipToken", "_global_call_singleton", "abstract_call", "abstract_eval_ssavalue", "collect_limitations!", "concrete_eval_code",
    "getindex", "replace_code_newstyle!"])

@testset "the passes on `IRCode` are not in the image" begin
    apart, files, atstart, afteruse = eachline(`$(Base.julia_cmd()) --startup-file=no -e $PROGRAM`)
    # Without closures: their names have numbers, and each belongs to one of these functions.
    atstart, afteruse = map(names -> Set(filter(!startswith('#'), split(names))), (atstart, afteruse))
    passes = Set(["convert_to_ircode!", "sroa_pass!", "adce_pass!"])
    @test parse(Int, files) == 9
    @test passes ⊆ afteruse # they are found if they are there
    if parse(Bool, apart)
        @test setdiff(atstart, NEEDED) == Set{String}()
    else
        @test passes ⊆ atstart
    end
end
