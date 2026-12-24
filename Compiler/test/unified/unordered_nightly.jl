# This file is a part of Julia. License is MIT: https://julialang.org/license

# The long part of `unordered.jl`: random programs for a while.
#
#     julia unordered_nightly.jl [SECONDS] [FIRST SEED]
#
# Without a first seed each run has other programs. It prints the seed.

using Test

function randomforawhile(seconds, from)
    println("random programs from seed ", from)
    @testset "$name" for (name, pass, _) in PASSES
        failed, nopen = testrandom(pass, from:typemax(Int); seconds=seconds / length(PASSES))
        println("$name: $(length(failed)) failed, $nopen without a single result")
        for (seed, e) in Iterators.take(failed, 5)
            println("\nseed $seed: $e")
            before, after, e = reduced(pass, seed)
            println("made smaller: $e")
            UnifiedIR.print_ir(stdout, before)
            UnifiedIR.print_ir(stdout, after)
        end
        @test isempty(failed)
    end
end

let seconds = parse(Int, get(ARGS, 1, "600")), from = parse(Int, get(ARGS, 2, string(rand(10^6:10^12))))
    @testset "nightly" begin # in one set, so that a wrong example does not stop it
        include("unordered.jl")
        Base.invokelatest(randomforawhile, seconds, from)
    end
end
