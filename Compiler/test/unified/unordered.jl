# This file is a part of Julia. License is MIT: https://julialang.org/license

# SROA and dead code on bodies with unordered regions (DESIGN 8.5), and tests of what tests them.
# The nightly part is `unordered_nightly.jl`.

include("setup.jl")
include("parser.jl")
include("interpreter.jl")
include("programs.jl")
include("compile.jl")
include("order.jl")
include("schedule.jl")
include("dataflow.jl")
include("unorderedprograms.jl")
include("unorderedrandom.jl")
include("unorderedpasses.jl")
include("unorderedmodels.jl")

#############
# the judge #
#############

# Pairs of programs, written from the rules, and whether the second one is a right result for the first.
# This is what shows that the judge can say no.

"""
Give each row of `after` the location of the row of `before` that calls the same function with the same tag or field.
"""
function pairlocations!(after::IR, before::IR)
    function key(ir, i)
        literals = Any[literal(ir.body, x) for x in operands(ir.body, i) if isliteral(x)]
        return kind(ir.body, i), counted(ir, i), get(literals, 2, nothing)
    end
    left = collect(1:nrows(before.body))
    for (i, s) in enumerate(after.body.stmts)
        k = findfirst(j -> key(before, j) == key(after, i), left)
        j = k === nothing ? 1000 + i : popat!(left, k)
        after.body.stmts[i] = Stmt(s.kind, s.region, s.offset, s.noperands, s.aux, (Int32(j), Int32(0), Int32(0)))
    end
    return after
end
function judged(right::Bool, before, after, ticks)
    x = program(before)
    @test broken(identity, x, [ticks]) === nothing
    # what is wrong the judge has to see, not the comparison with native code
    return broken(_ -> pairlocations!(program(after), x), x, [ticks]; native=right)
end

const EVEN = inputs([(true, true, 1, 2), (false, true, 4, 5), (true, false, 5, 1)])
const NOTTAKEN = inputs([(false, true, 1, 2), (false, true, 4, 5)])

@testset "the judge" begin
    a, z, r, w = "%a = call tick(:a, 1)\n", "%z = call tick(:z, 1)\n", "return nothing\n", "%w = call setfield!(%m, :a, 9)\n"
    b(x) = "%b = call tick(:b, $x)\n"
    both(c, x, y, mark=" unordered") = "if $c$mark {\n$x} else$mark {\n$y}\nout %o\n"
    step(x) = "block {\n$x}\nout %o\n"
    is(x, y="nothing") = "%s = call ===($x, $y)\n"
    read, delayed = "%s = call getfield(%m, :a)\n", "%d1 = ext delay(%e, 0)\n%e = call emit(:e, %d1)\n"
    object = "%n1 = new Plain(%z1, nothing)\n%x = call setfield!(%n1, :a, 5)\n%r = call getfield(%n1, :a)\nexit (%r)\n"
    yes = "%y = call yes(:y, 1)\n"
    typed = "%p = new %T(3, 1)::Part [flag=0x478]\n%v = call getfield(%p, 1)\n"
    kept(x) = "%q = new Plain(1, nothing)\n%w = call setfield!(%q, $x)\n"
    safepoint(x) = "foreigncall SAFEPOINT ($x)::Nothing\n"
    attempt(x, y, params) = "try ($x) {\n$(y)exit\n} catch {\nparam $params\nexit\n}\n"
    mayfail(T) = "%v = call Core.ifelse(%c, 1, :no)::Union{Int,Symbol}\n%q = new $T(%v, nothing)\n%x = call getfield(%q, 2)\n"
    once(x, t=1) = "ext once($t) {\n$x}\nout %o::Int\n"
    nest = z * step("if %c {\n%b = call tick(:b, %z)\nexit\n} else {\nexit\n}\nexit (1)\n") * "%a = call tick(:a, %o)\n" * r
    for (right, name, before, after, ticks...) in [
            (true, "two calls, no order", a * b(1) * r, b(1) * a * r),
            (false, "a token", a * b("%a") * r, a * b("nothing") * r),
            (false, "a call is gone", a * b(1) * r, a * r),
            (false, "a call is new", a * r, a * b(1) * r),
            (false, "a call has another argument", a * b(1) * r, a * b(2) * r),
            (false, "`===` by type", a * is("%a") * b("%s") * r, a * b("true") * r),
            (true, "a field of a tuple", a * "%t = call tuple(%a, 1)\n%g = call getfield(%t, 2)\n" * b("%g") * r, a * b(1) * r),
            (false, "the other field", a * "%t = call tuple(%a, 1)\n%g = call getfield(%t, 1)\n" * b("%g") * r, a * b("nothing") * r),
            (true, "`ifelse`, constant", a * "%f = call Core.ifelse(true, nothing, %a)\n" * b("%f") * r, a * b("nothing") * r),
            (false, "`ifelse`, not constant", a * is("%a") * "%f = call Core.ifelse(%s, 1, 1)\n" * b("%f") * r, a * b(1) * r),
            (true, "`ifelse`, the side that is not taken", a * "%f = call Core.ifelse(%d, 1, %a)\n" * b("%f") * r, a * b(1) * r, NOTTAKEN),
            (false, "equal exits", a * is("%a") * both("%s", "exit (1)\n", "exit (1)\n") * b("%o") * r, a * b(1) * r),
            (true, "equal exits, a free condition", a * both("%c", "exit (1)\n", "exit (1)\n") * b("%o") * r, a * b(1) * r),
            (false, "a row in an arm waits for the condition", a * is("%a") * both("%s", b(1) * "exit (1)\n", "exit (1)\n") * r, a * b(1) * r),
            (false, "an effect leaves its arm", both("%c", b(1) * "exit (1)\n", "exit (1)\n") * r, b(1) * r),
            (true, "an unordered arm is no step", both("true", a * z * "exit (1)\n", "exit (1)\n") * b(1) * r, a * b(1) * z * r),
            (false, "an ordered block is one step", step(a * z * "exit (1)\n") * b(1) * r, a * b(1) * z * r),
            (false, "its order inside", step(a * z * "exit (1)\n") * r, step(z * a * "exit (1)\n") * r),
            (false, "its result waits for all of it", step(a * "exit (1)\n") * b("%o") * r, step(a * "exit (1)\n") * b(1) * r),
            (false, "also when it hands on what came from outside", z * step(a * "exit (%z)\n") * b("%o") * r, z * step(a * "exit (1)\n") * b("%z") * r),
            (true, "it does not wait for a dead row", z * step(a * is("%z") * "exit (1)\n") * r, z * step(a * "exit (1)\n") * r),
            (true, "nor for a dead read", z * step(a * "%x = ext after(%m, %z)\n%s = call getfield(%x, :a)\nexit (1)\n") * r, z * step(a * "exit (1)\n") * r),
            (false, "but for a read whose value counts", z * step(a * "%x = ext after(%m, %z)\n%s = call getfield(%x, :a)\nexit (%s)\n") * "return %o\n",
                z * step(a * "exit (1)\n") * "return 4\n", inputs([(true, true, 1, 2)])),
            (true, "a dead read is nothing", step(read * "exit (1)\n") * b("%o") * r, b(1) * r),
            (false, "a read before a write", read * "%x = ext after(%m, %s)\n%w = call setfield!(%x, :a, 9)\nreturn %s\n", read * w * "return %s\n"),
            (false, "a write before a read", w * "%x = ext after(%m, %w)\n%s = call getfield(%x, :a)\nreturn %s\n", w * read * "return %s\n"),
            (false, "a write is gone", w * r, r),
            (false, "a test of what was read", replace(read, ":a" => ":b") * "%i = call ===(%s, nothing)\n%b = call tick(:b, %i)\n" * r,
                replace(read, ":a" => ":b") * b("true") * r),
            (false, "the condition of a step", a * is("%a") * both("%s", "exit (1)\n", "exit (1)\n", "") * b("%o") * r, a * b(1) * r),
            (false, "a `delay`", delayed * "return %d1\n", "%d1 = ext delay(%e, 0)\n%e = call emit(:e, 0)\nreturn %d1\n"),
            (false, "a `delay` starts after an order", a * "%x = ext delay(1, %a)\n" * b("%x") * r, a * "%x = ext delay(1, nothing)\n" * b("%x") * r),
            (true, "the operand for the next tick is none", a * "%x = ext delay(%a, nothing)\n" * b("%x") * r, "%x = ext delay(%a, nothing)\n" * b("%x") * a * r),
            (true, "a step does not wait for an arm that is not taken", nest, z * "%a = call tick(:a, 1)\n" * r, NOTTAKEN),
            (true, "an object of the body", "%z1 = call emit(:z, 1)\n" * step(object) * "return %o\n", "%z1 = call emit(:z, 1)\nreturn 5\n"),
            (false, "an object of the body, another value", "%z1 = call emit(:z, 1)\n" * step(object) * "return %o\n", "%z1 = call emit(:z, 1)\nreturn %z1\n"),
            (true, "an object that is private without a dead row", "%o = new Plain(1, nothing)\n%p = ext after(%o, %w)\n%w = call setfield!(%o, :a, %n)\n%f = ext after(1, %w)\n%r = call getfield(%o, %f)\nreturn %r\n",
                "%o = new Plain(1, nothing)\nnop\n%w = call setfield!(%o, :a, %n)\n%f = ext after(1, %w)\n%r = call getfield(%o, %f)\nreturn %r\n"),
            (false, "the same, but the read does not wait", "%o = new Plain(1, nothing)\n%p = ext after(%o, %w)\n%w = call setfield!(%o, :a, %n)\n%f = ext after(1, %w)\n%r = call getfield(%o, %f)\nreturn %r\n",
                "%o = new Plain(1, nothing)\nnop\n%w = call setfield!(%o, :a, %n)\n%f = ext after(1, %w)\n%r = call getfield(%o, 1)\nreturn %r\n"),
            (true, "two steps around the same rows are one", "try (undef) unordered {\nblock {\n%a = call tick(:a, 1)\n%b = call tick(:b, 2)\nexit\n}\nexit\n} catch unordered {\nparam %e\nexit\n}\n" * r,
                "try (undef) {\n%a = call tick(:a, 1)\n%b = call tick(:b, 2)\nexit\n} catch unordered {\nparam %e\nexit\n}\n" * r),
            (false, "a row beside the inner step is in it", "block {\n%z = call tick(:z, 0)\nblock ^Q unordered {\nblock {\n%a = call tick(:a, 1)\n%b = call tick(:b, 2)\nexit\n}\n%d2 = call tick(:d, 3)\nexit ^Q\n}\nexit\n}\n" * r,
                "block {\n%z = call tick(:z, 0)\n%a = call tick(:a, 1)\n%d2 = call tick(:d, 3)\n%b = call tick(:b, 2)\nexit\n}\n" * r),
            (false, "an effect after a check", "%s = call strict(%n)\n%i = call isa(%s, Int)\n" * b("%i") * r, "%s = call strict(%n)\n" * b("true") * r, inputs([(true, true, 3, 2)])),
            (true, "an effect beside a check", "%s = call strict(%n)\n" * b(1) * r, b(1) * "%s = call strict(%n)\n" * r, inputs([(true, true, 3, 2)])),
            (false, "a `new` that may throw", mayfail("Pair{Int,Nothing}") * b("%x") * r, mayfail("Pair{Int,Nothing}") * b("nothing") * r),
            (false, "a mutable one", mayfail("Plain") * b("%x") * r, mayfail("Plain") * b("nothing") * r),
            (false, "another result", "return 1\n", "return 2\n"),
            (false, "another value is written", w * r, replace(w, "9" => "8") * r),
            (false, "another memory order", "%s = call getfield(%m, :z, :acquire)\nreturn %s\n", "%s = call getfield(%m, :z, :monotonic)\nreturn %s\n"),
            (false, "the state of a `delay`", a * "%d1 = ext delay(%a, nothing)\n" * b("%d1") * r, a * "%d1 = ext delay(%a, nothing)\n" * b("nothing") * r),
            (false, "the condition of a `merge`", yes * "%v = ext merge(%y, 1, 2)\n" * b("%v") * r, yes * b(1) * r),
            (false, "the called function", "%f = call getter_token(:y, 1)::Core.Const(getfield)\n%p = call tuple(%n, 3)\n%v = call %f(%p, 2)::Int [flag=0x478]\n" * b("%v") * r,
                "%f = call getter_token(:y, 1)::Core.Const(getfield)\n" * b(3) * r),
            (false, "the number of a field", yes * "%i = call Core.ifelse(%y, 2, 1)\n%p = call tuple(%n, 3)\n%v = call getfield(%p, %i)::Int\n" * b("%v") * r,
                yes * b(3) * r),
            (false, "the type of a `typeassert`", "%T = call typeof_token(:y, 1)\n%v = call typeassert(3, %T)::Int [flag=0x478]\n" * b("%v") * r,
                "%T = call typeof_token(:y, 1)\n" * b(3) * r),
            (false, "the type of a `new`", "%T = call part_token(:y, 1)::Core.Const(Part)\n" * typed * b("%v") * r, "%T = call part_token(:y, 1)::Core.Const(Part)\n" * b(3) * r),
            (false, "a condition inside a step", yes * "block ^B {\nif %y {\nexit ^B (1)\n} else {\nexit ^B (2)\n}\nunreachable\n}\nout %o\n" * b("%o") * r, yes * b(1) * r),
            (false, "what follows a jump in a step", yes * "block ^B {\nif %y {\nexit\n} else {\nexit ^B\n}\n%q = call tick(:q, 1)\nexit ^B\n}\n" * r,
                yes * "%q = call tick(:q, 1)\n" * r),
            (true, "a step waits for what one of its rows needs", z * step("%a = call tick(:a, %z)\n%b = call tick(:b, %z)\nexit (1)\n") * r,
                z * step("%a = call tick(:a, nothing)\n%b = call tick(:b, %z)\nexit (1)\n") * r),
            (false, "an `ext` row with a region is one step", once(a * z * "return 1\n") * r, a * z * r),
            (false, "all in it waits for its operands", a * once(b(1) * "return 1\n", "%a") * r, a * once(b(1) * "return 1\n") * r),
            (false, "its result waits for all of that", once(a * "return 1\n") * b("%o") * r, once(a * "return 1\n") * b(1) * r),
            (true, "but not for what stands beside it", join("call tick(:x$k, 1)\n" for k in 1:6) * once(a * "return 1\n") * b("%o") * r,
                join("call tick(:x$k, 1)\n" for k in 1:6) * once(a * "return 1\n") * b("%o") * r),
            (false, "which field is written", yes * "%i = call Core.ifelse(%y, 1, 2)\n" * step(kept("%i, 7") * "%v = call getfield(%q, 1)\nexit (%v)\n") * b("%o") * r,
                yes * b(7) * r),
            (false, "what was written into an object that is kept", a * step(kept(":b, %a") * safepoint("%q") * b(1) * "exit (1)\n") * r,
                a * step(safepoint("%n") * b(1) * "exit (1)\n") * r),
            (true, "the same, but what is kept instead waits", a * step(kept(":b, %a") * safepoint("%q") * b(1) * "exit (1)\n") * r,
                a * step(safepoint("%a") * b(1) * "exit (1)\n") * r),
            (true, "a write beside it, which may as well come later", a * "%q = new Plain(1, nothing)\n%w = call setfield!(%q, :b, %a)\n" * step(safepoint("%q") * b(1) * "exit (1)\n") * r,
                a * step(safepoint("%n") * b(1) * "exit (1)\n") * r),
            (true, "the side of an `ifelse` that is never taken throws", "%s = call strict(%n)\n" * attempt("undef", "%x = call Core.ifelse(false, %s, 0)\n" * b("%x"), "%e") * r,
                "%s = call strict(%n)\n" * attempt("undef", b(0), "%e") * r, inputs([(true, true, 3, 2)])),
            (false, "what a loop starts with", a * "loop ^L (0, %a) {\nparam %i::Int, %t\n$(b(1))exit ^L\n}\n" * r, a * "loop ^L (0) {\nparam %i::Int\n$(b(1))exit ^L\n}\n" * r),
            (false, "what a handler gets", a * attempt("undef, %a", b(1), "%e, %t") * r, a * attempt("undef", b(1), "%e") * r),
            (false, "a check is gone", "%s = call strict(%n)\n" * b(1) * r, b(1) * r, inputs([(true, true, 3, 2)]))]
        e = judged(right, HEADER * before * "}", HEADER * after * "}", isempty(ticks) ? EVEN : ticks[1])
        (e === nothing) == right || println(name, ": ", something(e, "nothing found"))
        @test (e === nothing) == right
    end
    # a program that has more than one result is no test
    @test isopen(run(program(HEADER * read * w * "return %s\n}"), EVEN))
    # so has one where that value only decides whether something runs, or throws; and one where nobody needs it has not
    @test isopen(run(program(HEADER * read * w * "%q = call test(%s)\nif %q {\ncall tick(:a, 1)\nexit\n} else {\nexit\n}\nreturn %n\n}"), EVEN))
    @test isopen(run(program(HEADER * read * w * "%q = call strict(%s)\nreturn %n\n}"), EVEN))
    @test !isopen(run(program(HEADER * read * w * "%q = call mix(%s, 1)\nreturn %n\n}"), EVEN))
    @test isopen(run(program(HEADER * "%o = new Plain(1, nothing)\n%s = call getfield(%o, :a)\n%w = call setfield!(%o, :a, 2)\nreturn %s\n}"), EVEN))
end

@testset "the scheduler" begin
    e = try
        schedule(program(HEADER * "%a = call mix(%b, 1)\n%b = call mix(%x, 1)\n%x = call mix(%a, 1)\nreturn %n\n}"))
    catch e
        e
    end
    @test e isa CycleError && sort(e.rows) == 6:8
    # what native code does wrong, the judge finds
    ir = program(HEADER * "%a = call tick(:a, 1)\n%b = call tick(:b, %a)\nreturn %n\n}")
    x = run(ir, EVEN)
    outcomes = runcompiled(ir, EVEN)
    @test lost(x, outcomes) === nothing
    @test lost(x, [Outcome(o.kind, o.value, o.row, reverse(o.events)) for o in outcomes]) !== nothing
    @test lost(x, [Outcome(o.kind, o.value, o.row, o.events[1:1]) for o in outcomes]) !== nothing
    # `:b` may run, because what it stands with is needed only in an arm that is not taken; `:c` may not
    x = run(program(HEADER * """
        try (undef) unordered {
          %s = call strict(%n)
          block {
            if false {
              call tick(:a, %s)
              exit
            } else {
              exit
            }
            call tick(:b, 1)
            exit
          }
          call tick(:c, %s)
          exit
        } catch unordered {
          param %e
          exit
        }
        return %n
      }"""), inputs([(true, true, 3, 2)]))
    ran(events...) = [Outcome(:returned, 3, 0, collect(Any, events))]
    @test lost(x, ran()) === lost(x, ran((:b, 1))) === nothing
    @test lost(x, ran((:c, 3))) !== nothing
end

##############
# the passes #
##############

# in one set, so that the others run too when one pass is wrong
@testset "passes" begin
@testset "$name" for (name, pass, full) in PASSES
    for e in EXAMPLES
        w = broken(pass, program(e.text; e.columns), TICKS; seeds=1:e.seeds, want=full ? e.want : ())
        w === nothing || println(e.name, ": ", w)
        @test w === nothing
    end
    if full # and then nothing changes any more: it is not the limit in `simplify` that has ended it
        settles(ir) = (new = pass(ir); pass(new) === new)
        @test all(e -> settles(program(e.text; e.columns)), EXAMPLES)
        @test all(seed -> settles(randomunordered(seed)[1]), 1:300)
    end
    failed, nopen = testrandom(pass, 1:1000)
    foreach(println, Iterators.take(failed, 10))
    @test isempty(failed)
    @test nopen < 300
end
end

@testset "larger programs" begin
@testset "$(x[1])" for x in MODELS
    for (name, pass, full) in PASSES, seed in 1:3
        w = wrongmodel(pass, x, Xoshiro(seed), full)
        w === nothing || println(x[1], ", ", name, ": ", w)
        @test w === nothing
    end
    # what is said to be right matters: another state, or an event more, is noticed
    (name, make, expected, argument, chains) = x
    ticks = [argument(Xoshiro(k)) for k in 1:12]
    DEVICE.a = 4
    right = expected(ticks)
    outcomes = [Outcome(:returned, value, 0, copy(events)) for (value, events) in right]
    @test wrong(outcomes, right, chains) === nothing
    @test wrong(outcomes, circshift(right, 1), chains) !== nothing
    push!(right[end][2], (:more,))
    @test wrong(outcomes, right, chains) !== nothing
end
end
