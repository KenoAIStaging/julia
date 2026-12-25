# This file is a part of Julia. License is MIT: https://julialang.org/license

# For `effects.jl`: is a function `:consistent`? What is right comes from running a body several times with the same arguments,
# where the rows that are not consistent give another value each time.

include("passlib.jl")

using .Compiler: ALWAYS_FALSE, ALWAYS_TRUE, EFFECTS_UNKNOWN, EFFECT_FREE_IF_INACCESSIBLEMEMONLY, Effects,
    IR_FLAGS_EFFECTS, IR_FLAGS_NEEDS_EA, IR_FLAGS_REMOVABLE, IR_FLAG_CONSISTENT, IR_FLAG_EFFECT_FREE, IR_FLAG_NORTCALL,
    IR_FLAG_NOTHROW, IR_FLAG_NOUB, NOUB_IF_NOINBOUNDS, is_consistent, is_effect_free, is_noub

const TERMINATES = Effects(EFFECTS_UNKNOWN; terminates=true)
anything(f, x) = nothing
const ANYFRAME = inferred(calledinstance(anything, (Any, Int)))
"The effects of `ir` for one of which `before` is known. `ir` may be an `IRCode`: what today's analysis says."
shows(ir, before::Effects=TERMINATES) = analyzed(ir, before).ipo_effects
"The same: the whole result."
function analyzed(ir, before::Effects=TERMINATES)
    result = Compiler.InferenceResult(ANYFRAME.linfo)
    result.ipo_effects = before
    ANYFRAME.src.nargs = isa(ir, IRCode) ? length(ir.argtypes) : length(params(ir.body, 1)) # today's analysis asks for it
    changed = Compiler.ipo_dataflow_analysis!(NativeInterpreter(), ANYFRAME, ir, result)
    changed || (@test result.ipo_effects === before)
    return result
end

###################
# random programs #
###################

const ALLFLAGS = IR_FLAGS_REMOVABLE | IR_FLAG_CONSISTENT | IR_FLAG_NOUB | IR_FLAG_NORTCALL
const SECRETS = Xoshiro(1)
"Not the same each time."
secret(x::Int) = 31x + rand(SECRETS, 0:4)
secretcondition(x::Int) = rand(SECRETS, 0:1) == 0 ? true : x > 9 ? false : 1
pure(x::Int) = 31x + 3
secretfail(x::Int) = rand(SECRETS, 0:1) == 0 ? throw(Failure(x)) : x
throwsif(x::Int) = x % 3 == 0 ? throw(Failure(x)) : x + 1

"All flags for each row, without those in `but`."
allflags(ir::IR; but::UInt32=0x00000000) = (foreach(i -> setflag!(ir, i, ALLFLAGS & ~but), 1:nrows(ir.body)); ir)

"The program with calls that may stand in a test of effects, `nsecrets` of them of `secret`, and flags that hold. `nothing` if it has a `try`."
function withsecrets(rng, ir::IR, nsecrets::Int)
    b = ir.body
    hastry(ir) && return nothing
    calls = Int[]
    for i in 1:nrows(b)
        k = kind(b, i)
        setflag!(ir, i, ALLFLAGS)
        if k === K_CALL
            f = literal(b, operand(b, i, 1))
            if f === note
                push!(calls, i)
                x = operand(b, i, 2)
                replacerow!(ir, i, K_CALL, (literalval!(ir, pure), x))
                setflag!(ir, i, ALLFLAGS & ~IR_FLAG_EFFECT_FREE) # so that it stays
            elseif f === mayfail || f === fail
                replacerow!(ir, i, K_CALL, (literalval!(ir, f === fail ? fail : throwsif), operand(b, i, 2)))
                setflag!(ir, i, ALLFLAGS & ~IR_FLAGS_REMOVABLE | IR_FLAG_EFFECT_FREE)
            elseif f === getfield
                setflag!(ir, i, ALLFLAGS & ~IR_FLAG_CONSISTENT)
            elseif f === setfield!
                setflag!(ir, i, ALLFLAGS & ~IR_FLAG_EFFECT_FREE)
            elseif f === ncaught || f === inscopenow
                replacerow!(ir, i, K_CALL, (literalval!(ir, pure), literalval!(ir, 1)))
            end
        elseif k === K_NEW
            setflag!(ir, i, ALLFLAGS & ~IR_FLAG_CONSISTENT)
        elseif k === K_THROW_UNDEF_IF_NOT || k === K_IF && rowtype_(ir, operand(b, i, 1)) !== Bool
            setflag!(ir, i, ALLFLAGS & ~IR_FLAGS_REMOVABLE | IR_FLAG_EFFECT_FREE)
        elseif k === K_RETURN && rand(rng) < 0.8
            # What it returns is `mix(mix(mix(x, _), _), _)`: nearly always something not consistent. Take `x`, or a number.
            x = operand(b, i, 1)
            for _ in 1:3
                x = operand(b, rowof(x), 2)
            end
            setoperand!(ir, i, 1, rand(rng) < 0.3 ? literalval!(ir, rand(rng, 1:2)) : x)
        end
    end
    for i in shuffle(rng, calls)[1:min(end, nsecrets)]
        replacerow!(ir, i, K_CALL, (literalval!(ir, secret), operand(b, i, 2)))
        setflag!(ir, i, ALLFLAGS & ~IR_FLAG_CONSISTENT)
    end
    return ir
end
rowtype_(ir::IR, x::Operand) = isrow(x) ? rowtype(ir, rowof(x)) : isliteral(x) ? typeof(literal(ir.body, x)) : Any

"A random program for this test, or `nothing`. Without regions to which control does not get: optimized code has none either."
function secretprogram(rng)
    ir = withsecrets(rng, randomprogram(rng, rand(rng, 5:40); self=true), rand(rng, 1:4))
    ir === nothing && return nothing
    ir = import_ircode(export_ircode(runpass(Compiler.dead!, ir)))
    return any(i -> kind(ir.body, i) === K_CALL && rowflag(ir, i) & IR_FLAG_CONSISTENT == 0, 1:nrows(ir.body)) ? ir : nothing
end

"Does the program end in another way, or with another result, when it runs again?"
function varies(ir::IR, args::Vector{Any}, runs::Int)
    first = interpret(ir, copy(args))
    first.kind in (:returned, :threw) || error("the test is wrong: $(first.kind) $(first.value)\n$(shown(ir))")
    for _ in 2:runs
        out = interpret(ir, copy(args))
        (out.kind === first.kind && (out.kind === :threw || out.value === first.value)) || return true
    end
    return false
end

"""
How many random programs are said to be consistent, of those that have a row that is not. A `@test` fails at the first that is
not. Counts too how many of the others did not vary, and for how many of them today's analysis is right, wrong, and says less.
"""
function randomconsistent(seeds; analysis=ir -> is_consistent(shows(ir)), runs=12)
    n = (; ran=Ref(0), consistent=Ref(0), novariation=Ref(0), todaywrong=Ref(0), todayless=Ref(0), todaymore=Ref(0))
    for seed in seeds
        rng = Xoshiro(seed)
        ir = secretprogram(rng)
        ir === nothing && continue
        inputs = [Any[nothing, rand(rng, 0:9), rand(rng, 0:9)] for _ in 1:4]
        wrong(ir) = analysis(ir) && any(args -> varies(ir, args, runs), inputs)
        n.ran[] += 1
        says = analysis(ir)
        bad = any(args -> varies(ir, args, runs), inputs)
        n.consistent[] += says
        n.novariation[] += !says && !bad
        if says && bad
            small = shrink(wrong, ir)
            println("seed ", seed, " is not consistent:\n", shown(small))
            @test !(says && bad)
            break
        end
        today = is_consistent(shows(export_ircode(ir)))
        n.todaywrong[] += today && bad
        n.todayless[] += says && !today
        n.todaymore[] += today && !says && !bad
    end
    return map(getindex, n)
end
