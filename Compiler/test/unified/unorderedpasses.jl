# This file is a part of Julia. License is MIT: https://julialang.org/license

# What the tests of unordered regions do with a pass, and which passes there are.

"What an example wants to count: what is called, the descriptor of an `ext` row, or the kind."
function counted(ir::IR, i::Int)
    b = ir.body
    k = kind(b, i)
    f = k === K_CALL ? typeof_(ir, operand(b, i, 1)) : nothing
    return f isa Core.Const ? f.val : k in (K_EXT, K_EXTOP) ? auxvalue(b, i) : kindinfo(k).name
end

const CALLED = compiled() # what a `foreigncall` does
const OPEN = "the program has more than one result"
"Does the scheduler find a circle?"
iscyclic(ir::IR) = try
    lowered(ir)
    false
catch e
    e isa CycleError || rethrow()
    true
end

"""
    broken(pass, before::IR, ticks; seeds=1:3, want=(), native=true) -> nothing or a String

What is wrong with `pass(copy(before))`, in the interpreter in several orders and as native code. `ticks`
are functions as `run` wants them, and `want` pairs of what `counted` returns and a number. An `ext` row with
regions has no native code here, so programs with one run only in the interpreter.
"""
function broken(pass, before::IR, ticks; seeds=1:3, want=(), native::Bool=true)
    after = pass(copy(before))
    problems = verify(after)
    isempty(problems) || return "not a valid body: " * join(problems, "; ")
    native &= !any(i -> kind(before.body, i) === K_EXTOP, 1:nrows(before.body))
    for t in ticks, seed in seeds
        x = run(before, t; clock=clockof, ext=operate, foreign=CALLED, seed)
        w = findfirst(o -> !(o.kind in (:returned, :threw)), x.outcomes)
        w === nothing || return "the program is wrong: $(x.outcomes[w])"
        isopen(x) && return OPEN
        y = run(after, t; clock=clockof, ext=operate, foreign=CALLED, seed=seed + 1)
        e = lost(x, y)
        e === nothing || return e
        native && seed == first(seeds) || continue
        outcomes = try
            runcompiled(after, t; rng=Xoshiro(seed))
        catch e # in arms that are not taken together, so the interpreter did not see it
            e isa CycleError || rethrow()
            iscyclic(before) && continue
            return "$e, which was not so before"
        end
        e = lost(x, outcomes)
        e === nothing || return e
    end
    for (x, n) in want # last, so that a wrong number does not hide a wrong program
        m = count(i -> counted(after, i) == x, 1:nrows(after.body))
        m == n || return "$m rows `$x`, not $n"
    end
    return nothing
end

"""
    testrandom(pass, seeds; seconds=Inf) -> failed, number of programs without a single result

Run `pass` on random programs. What fails is a pair of the seed and what is wrong; `reduced(pass, seed)` makes
such a program small.
"""
function testrandom(pass, seeds; seconds=Inf)
    failed, nopen = Pair{Int,String}[], 0
    stop = time() + seconds
    for seed in seeds
        time() < stop || break
        ir, ticks = randomunordered(seed)
        e = whatfails(pass, ir, ticks)
        e === nothing && continue
        e == OPEN ? (nopen += 1) : push!(failed, seed => e)
    end
    return failed, nopen
end
whatfails(pass, ir::IR, ticks) = try
    broken(pass, ir, [ticks])
catch e
    e isa InterruptException && rethrow()
    first(sprint(showerror, e), 300)
end

"The random program of `seed` with as few rows as possible, and what the pass makes of it."
function reduced(pass, seed::Int)
    ir, ticks = randomunordered(seed)
    kindof(e) = e === nothing ? "" : first(replace(e, r"[0-9]+" => ""), 30)
    wanted = kindof(whatfails(pass, ir, ticks))
    small = shrink(ir) do x
        x = mark!(copy(x))
        kindof(whatfails(pass, x, ticks)) == wanted && whatfails(identity, x, ticks) === nothing
    end
    small = mark!(copy(small))
    return small, pass(copy(small)), whatfails(pass, small, ticks)
end

"One pass of `Compiler`, `pass(plan, state)`, alone."
function alone(pass, ir::IR)
    state = Compiler.PassState(LATTICE)
    p = UnifiedIR.Plan(ir, state)
    pass(p, state)
    return Compiler.applyplan(p, state)
end

# The name of a pass, `f(ir) -> IR`, and whether it is SROA and dead code together, until nothing changes: only then
# an example can say what has to be left.
const PASSES = Tuple{String,Any,Bool}[("no pass", identity, false),
    ("`sroa!` alone", ir -> alone(Compiler.sroa!, ir), false),
    ("`mutable!` alone", ir -> alone(Compiler.mutable!, ir), false),
    ("`dead!` alone", ir -> alone(Compiler.dead!, ir), false),
    ("SROA without dead code", ir -> Compiler.simplify(ir, Compiler.PassState(LATTICE); dead=false), false),
    ("all passes", ir -> Compiler.simplify(ir, Compiler.PassState(LATTICE)), true)]
