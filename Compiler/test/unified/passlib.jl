# This file is a part of Julia. License is MIT: https://julialang.org/license

# For the tests of the passes: run one of them on a text, on random programs, or all of them on functions, and compare
# what the code does with what it did before. What is right comes from the interpreter of `interpreter.jl` or from the
# compiler that runs this session, never from the pass.

include("setup.jl")
include("parser.jl")
include("interpreter.jl")
include("programs.jl")
include("compile.jl")

using .Compiler: IRCode, NativeInterpreter, PassState, applyplan, optimizer_lattice
using .UnifiedIR: Plan

include("parts.jl")

shown(ir::IR) = sprint(show, MIME"text/plain"(), ir)

"The state for a test, with the lattice of the native compiler. `inlining=true`: with an interpreter, and `state.inlining.edges`."
function passstate(; inlining::Bool=false)
    interp = NativeInterpreter()
    𝕃 = optimizer_lattice(interp)
    inlining || return PassState(𝕃)
    return PassState(𝕃, Compiler.InliningState(Any[], interp, IdDict{Core.MethodInstance,Core.CodeInstance}(), true))
end

"""
    runpass(pass!, ir; state=passstate()) -> IR

`pass!(p, state)` with a new plan on a copy of `ir`, and the plan applied. The result is a valid body.
"""
function runpass(pass!, ir::IR; state::PassState=passstate())
    p = Plan(copy(ir), state)
    pass!(p, state)
    new = applyplan(p, state)
    problems = verify(new)
    isempty(problems) || error("the pass makes a body that is not valid: ", first(problems), "\n", shown(new))
    return new
end

"Without flags, if they are not to be compared."
plain(ir::IR) = (ir = copy(ir); foreach(i -> setflag!(ir, i, 0x00000000), 1:nrows(ir.body)); ir)

"""
    turns(pass!, before, after; types=false, flags=false, state)::Bool

Does the pass make the body of the text `after` of that of `before`? Prints the first difference. For a pass that stays idle,
`after` is `before`. Compares kinds, operands, regions and `aux`; types (with info and locations) and flags on request.
"""
function turns(pass!, before::String, after::String; types::Bool=false, flags::Bool=false, state::PassState=passstate())
    new, want = runpass(pass!, parse_ir(before); state), parse_ir(after)
    flags || ((new, want) = (plain(new), plain(want)))
    d = difference(new, want; code=!types)
    d === nothing || println(shown(new), d)
    return d === nothing
end

"""
    sameruns(ir, new, arguments; native=true) -> nothing, or a String

Runs both bodies with each vector of arguments in `arguments`, `new` also natively, and says what differs from the
interpreted `ir`: result, exception or events. The first argument is the function itself, `nothing` will do.
"""
function sameruns(ir::IR, new::IR, arguments; native::Bool=true)
    f = native ? compile(new) : nothing
    for args in arguments
        out = interpret(ir, deepcopy(args))
        out.kind in (:returned, :threw) || return "the test is wrong: $(out.kind) $(out.value)"
        d = difference(out, interpret(new, deepcopy(args)))
        d === nothing || return "interpreted, with $args: $d"
        native || continue
        d = difference(out, outcome(() -> f(deepcopy(args[2:end])...)))
        d === nothing || return "natively, with $args: $d"
    end
    return nothing
end

writestoobjects(ir::IR) = any(1:nrows(ir.body)) do i
    kind(ir.body, i) === K_CALL && (x = operand(ir.body, i, 1); isliteral(x) && literal(ir.body, x) === setfield!)
end
hastry(ir::IR) = any(i -> kind(ir.body, i) === K_TRY, 1:nrows(ir.body))

"""
    randomruns(pass!, seeds; marks=false, native=4, size=5:60) -> (; run, changed)

The pass on random programs: how many ran, and in how many the pass changed anything. Fails a `@test` at the first
program that then does something else, and prints it as small as it gets. Every `native`-th runs natively too. `marks`: with
unordered regions; then the events may come in another order, and only runs without an exception count.
"""
function randomruns(pass!, seeds; marks::Bool=false, native::Int=4, size=5:60)
    nrun = nchanged = 0
    sorted(out) = sort!(map(string, out.events))
    clean(out) = out.kind === :returned && !any(e -> any(x -> x isa Exception, e), out.events)
    for seed in seeds
        rng = Xoshiro(seed)
        ir = randomprogram(rng, rand(rng, size); marks, self=true)
        args = Any[nothing, rand(rng, 0:9), rand(rng, 0:9)]
        # Code generation loses writes to an object in a `try` until it knows that a handler sees them.
        natively = !marks && seed % native == 0 && !(writestoobjects(ir) && hastry(ir))
        function wrong(ir)
            new = try
                runpass(pass!, ir)
            catch e
                return sprint(showerror, e)
            end
            marks || return sameruns(ir, new, (args,); native=natively)
            out = interpret(ir, args)
            clean(out) || return nothing
            now = interpret(new, args)
            now.kind === :returned && samevalue(out.value, now.value) && sorted(out) == sorted(now) && return nothing
            return "$(out.value), $(out.events) and then $(now.value), $(now.events)"
        end
        d = wrong(ir)
        @test d === nothing
        if d !== nothing
            small = shrink(x -> wrong(x) !== nothing, ir)
            println("seed ", seed, ": ", wrong(small), "\n", shown(small))
            break
        end
        nrun += 1
        nchanged += difference(ir, runpass(pass!, ir)) !== nothing
    end
    return (; run=nrun, changed=nchanged)
end

##################
# whole pipeline #
##################

"The specialization that `f(args...)` calls."
function calledinstance(@nospecialize(f), @nospecialize(argtypes))
    match = Base._which(Base.signature_type(f, argtypes))
    return Core.Compiler.specialize_method(match)
end
"The `OptimizationState` for inferred code of `mi`, as the optimizer gets it."
function inferred(mi::Core.MethodInstance)
    interp = NativeInterpreter()
    frame = Compiler.typeinf_frame(interp, mi, false)
    frame === nothing && return nothing
    return Compiler.OptimizationState(frame, interp)
end
"The body of `mi` after the passes of `withpasses`, or all if there is no such call. `stage` as in `unified_passes`."
function optimized(mi::Core.MethodInstance, stage::Int=9)
    opt = inferred(mi)
    opt === nothing && return nothing
    return passesinparts(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt, stage)
end
optimized(@nospecialize(f), @nospecialize(argtypes), stage::Int=9) = optimized(calledinstance(f, argtypes), stage)

usesself(ir::IR) = any(i -> any(==(rowval(1)), operands(ir.body, i)), 1:nrows(ir.body))

"The same body for one method instance: its static parameters are literals."
function withoutsparams(ir::IR, mi::Core.MethodInstance)
    ir = copy(ir)
    b = ir.body
    for i in 1:nrows(b)
        k = kind(b, i)
        for q in 1:noperands(b, i)
            x = operand(b, i, q)
            issparam(x) && setoperand!(ir, i, q, literalval!(ir, mi.sparam_vals[sparamof(x)]))
        end
        k === K_SPARAM || k === K_SPARAM_ISDEFINED || continue
        v = mi.sparam_vals[aux(b, i)]
        isdef = !(v isa Union{TypeVar,Core.SimpleVector})
        k === K_SPARAM && !isdef && error("no value for a static parameter")
        replacerow!(ir, i, K_REFINE, (literalval!(ir, k === K_SPARAM ? v : isdef),))
    end
    return ir
end

"""
    sourceruns(f, args...) -> nothing, or a String

`f(args...)` as this session compiles it, against its code after the passes of `withpasses`: interpreted, and natively if
the code does not use the function itself.
"""
function sourceruns(@nospecialize(f), args...)
    want = outcome(() -> f(deepcopy(args)...))
    mi = calledinstance(f, Base.typesof(args...))
    ir = optimized(mi)
    isempty(verify(ir)) || return "not valid: $(first(verify(ir)))"
    ir = withoutsparams(ir, mi)
    m = mi.def::Method
    given = Any[deepcopy(args)...]
    m.isva && (given = Any[given[1:m.nargs-2]..., Tuple(given[m.nargs-1:end])])
    d = difference(want, interpret(ir, Any[f, deepcopy(given)...]; foreign=compiled()))
    d === nothing || return "interpreted: $d"
    usesself(ir) && return nothing
    g = compile(ir)
    d = difference(want, outcome(() -> g(given...)))
    return d === nothing ? nothing : "natively: $d"
end

###########
# quality #
###########

const COUNTED = (:rows, :dynamic, :invoke, :builtin, :new, :newmutable, :tuple, :getfield, :setfield, :isa, :typeassert, :branch)
"What is left in optimized code: how many statements of each sort. `rows` leaves out jumps, phi nodes and `nothing`."
function leftover(ir::IRCode)
    n = Dict{Symbol,Int}(k => 0 for k in COUNTED)
    for s in 1:length(ir.stmts)
        x = ir.stmts.stmt[s]
        n[:branch] += x isa Core.GotoIfNot
        (x === nothing || x isa Union{Core.GotoNode,Core.GotoIfNot,Core.PhiNode,Core.ReturnNode,Core.PiNode}) && continue
        n[:rows] += 1
        x isa Expr || continue
        if x.head === :invoke
            n[:invoke] += 1
        elseif x.head === :new
            T = Compiler.widenconst(ir.stmts.type[s])
            n[T isa DataType && ismutabletype(T) ? :newmutable : :new] += 1
        elseif x.head === :call
            f = Compiler.singleton_type(Compiler.argextype(x.args[1], ir))
            k = f === tuple ? :tuple : f === getfield ? :getfield : f === setfield! ? :setfield : f === isa ? :isa :
                f === typeassert ? :typeassert : f isa Core.Builtin ? :builtin : :dynamic
            n[k] += 1
        end
    end
    return n
end
nativeinterpreter(unified::Bool) = NativeInterpreter(; opt_params=Compiler.OptimizationParams(; unified))
"The body of `mi` after the passes on `IRCode`, also in a build in which those on `UnifiedIR` are switched on."
function today(mi::Core.MethodInstance)
    interp = nativeinterpreter(false)
    opt = Compiler.OptimizationState(Compiler.typeinf_frame(interp, mi, false), interp)
    return Compiler.run_passes_ipo_safe(opt.src, opt)
end
"The counts for `mi` with the passes of `withpasses`, and with those of today."
function quality(mi::Core.MethodInstance)
    ir = optimized(mi)
    ir === nothing && return nothing
    return leftover(Compiler.export_ircode(ir)), leftover(today(mi))
end
"""
    qualitytable(mis; seconds=60, worst=5)

Sums for the method instances, and those bodies in which more is left than today. Returns the number of bodies.
"""
function qualitytable(mis; seconds=60, worst::Int=5)
    sums = Dict(k => [0, 0, 0, 0] for k in COUNTED) # new, today, bodies worse, bodies better
    examples = Dict(k => Any[] for k in COUNTED)
    failed = Any[]
    nbodies = 0
    start = time()
    for mi in mis
        time() - start > seconds && break
        q = try
            quality(mi)
        catch e
            push!(failed, mi => first(sprint(showerror, e), 200))
            continue
        end
        q === nothing && continue
        nbodies += 1
        for k in COUNTED
            new, today = q[1][k], q[2][k]
            sums[k] .+= (new, today, new > today, new < today)
            new > today && push!(examples[k], (new - today, new, today, mi))
        end
    end
    println(nbodies, " bodies, ", length(failed), " failed\n", rpad("", 12), "       new     today  worse in  better in")
    foreach(k -> println(rpad(k, 12), join(lpad.(sums[k], 10))), COUNTED)
    foreach(((mi, e),) -> println("FAILED ", mi, ": ", e), first(failed, worst))
    for k in COUNTED, (d, new, today, mi) in first(sort!(examples[k]; by=x -> (x[2], -x[1])), worst)
        println(k, " +", d, " (", today, " -> ", new, ") ", mi)
    end
    return nbodies
end
