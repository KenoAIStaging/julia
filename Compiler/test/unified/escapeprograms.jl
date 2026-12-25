# This file is a part of Julia. License is MIT: https://julialang.org/license

# What escape analysis claims about a body, against what the interpreter sees: programs that store objects in objects and
# hand them to functions, and a run in which each object is followed.

mutable struct Cell
    a::Any
    b::Any
end
struct Both
    a::Any
    b::Any
end
# What everybody can get at. It is as before at the start of each run.
const INNERCELL = Cell(nothing, nothing)
const GLOBALCELL = Cell(INNERCELL, INNERCELL)
function resetglobals!()
    INNERCELL.a = INNERCELL.b = INNERCELL
    GLOBALCELL.a = GLOBALCELL.b = INNERCELL
end
resetglobals!()

# Called with a cache of the escapes of their arguments
@noinline touch(x) = (Core.donotdelete(x); nothing)
@noinline store!(x, y) = (setfield!(x::Cell, 1, y); nothing)
@noinline hide!(x, y) = (setfield!(x::Cell, 1, Cell(y, y)); nothing)
@noinline deepstore!(x, y) = (setfield!(getfield(x::Cell, 1)::Cell, 2, y); nothing)
@noinline firstof(x) = getfield(x::Cell, 1)
@noinline same(x) = x
@noinline wrap(x) = Cell(x, INNERCELL)
@noinline box(x) = Cell(x, x)
@noinline getcell(x) = GLOBALCELL
@noinline leak!(x) = (setfield!(GLOBALCELL, 2, x); nothing)
@noinline leakinto!(x, y) = (setfield!(getcell(x)::Cell, 2, y); y)
@eval @noinline fill1!(x) = (setfield!(x::Cell, 1, $GLOBALCELL); nothing) # the object itself stands in the code
@noinline manystore!(x, ys...) = (setfield!(x::Cell, 2, ys[2]); nothing)
@noinline manyinto!(ys...) = (setfield!(ys[1]::Cell, 2, ys[2]); nothing)
@noinline failing(x) = throw(x)
const LIBRARY = Any[(touch, 1), (store!, 2), (hide!, 2), (deepstore!, 2), (firstof, 1), (same, 1), (wrap, 1), (box, 1), (getcell, 1),
    (fill1!, 1), (leak!, 1), (leakinto!, 2), (manystore!, 3), (manyinto!, 2), (failing, 1)]
# These have no effect and get at nothing but their arguments, not even at a global that they only return.
const HARMLESS = Any[same, box, failing]

"The cache for these functions, made by `analyze(ir, cache)`; those in `HARMLESS` have none."
struct LibraryCache
    known::IdDict{Core.MethodInstance,Any}
end
function LibraryCache(analyze)
    cache = LibraryCache(IdDict{Core.MethodInstance,Any}())
    # The body of one names others: those are analyzed before.
    for f in (getcell, touch, store!, hide!, deepstore!, firstof, same, wrap, box, fill1!, leak!, leakinto!, manystore!, manyinto!, failing)
        m = only(methods(f))
        mi = Compiler.specialize_method(m, m.isva ? Tuple{typeof(f),ntuple(_ -> Any, m.nargs + 1)...} :
            Tuple{typeof(f),ntuple(_ -> Any, m.nargs - 1)...}, Core.svec())
        cache.known[mi] = EA.ArgEscapeCache(analyze(librarybody(mi), cache))
        INSTANCES[f] = mi
    end
    return cache
end
const INSTANCES = IdDict{Any,Core.MethodInstance}()
function librarybody(mi)
    interp = Compiler.NativeInterpreter(; opt_params=Compiler.OptimizationParams(; unified=false))
    opt = Compiler.OptimizationState(Compiler.typeinf_frame(interp, mi, false), interp)
    return Compiler.import_ircode(Compiler.run_passes_ipo_safe(opt.src, opt))
end
(x::LibraryCache)(mi::Core.MethodInstance) = any(f -> INSTANCES[f] === mi, HARMLESS) && !EVERYCACHE[] ? true : x.known[mi]
(x::LibraryCache)(ci::Core.CodeInstance) = x(Compiler.get_ci_mi(ci))
const EVERYCACHE = Ref(false) # also for the harmless ones

##############
# generation #
##############

mutable struct CellProgrammer
    const rng::Xoshiro
    const b::Builder
    const marks::Bool
    budget::Int
    vals::Vector{Operand}                     # all of them have two fields with such values
    around::Vector{Tuple{Int,Int,Int}}        # operation, number of `out`s, region to `continue` or 0 with as many parameters
    tries::Vector{Tuple{Int,Int}}             # `try`s whose body is open, and the size of the state
end
chance(g::CellProgrammer, x) = rand(g.rng) < x
function cell!(g::CellProgrammer)
    chance(g, 0.04) && return literalval!(g.b, GLOBALCELL)
    chance(g, 0.03) && return globalval!(g.b, GlobalRef(@__MODULE__, :GLOBALCELL))
    # mostly what is new, but also the arguments and what is far away
    return chance(g, 0.6) ? g.vals[end-min(rand(g.rng, 0:3), length(g.vals) - 1)] : rand(g.rng, g.vals)
end
add!(g::CellProgrammer, x::Operand) = (push!(g.vals, x); x)
builtin!(g::CellProgrammer, @nospecialize(T), f, xs...) = emit!(g.b, K_CALL, literalval!(g.b, f), xs...; type=T)
function number!(g::CellProgrammer)
    chance(g, 0.85) && return literalval!(g.b, rand(g.rng, 1:2))
    return builtin!(g, Int, Core.ifelse, condition!(g), literalval!(g.b, 1), literalval!(g.b, 2))
end
condition!(g::CellProgrammer) = emit!(g.b, K_CALL, literalval!(g.b, flip); type=Bool)
const FLIPS = Xoshiro(0)
flip() = rand(FLIPS, Bool)
function cellrow!(g::CellProgrammer)
    b = g.b
    lit(x) = literalval!(b, x)
    g.budget -= 1
    x = rand(g.rng)
    if x < 0.2
        T = chance(g, 0.7) ? Cell : Both
        add!(g, emit!(b, K_NEW, lit(T), cell!(g), cell!(g); type=T, flag=NOTHROW | EFFECT_FREE))
    elseif x < 0.23
        add!(g, builtin!(g, Tuple{Any,Any}, tuple, cell!(g), cell!(g)))
    elseif x < 0.26
        t = builtin!(g, Tuple{Any,Any}, tuple, cell!(g), cell!(g))
        add!(g, emit!(b, K_SPLATNEW, lit(Both), t; type=Both))
    elseif x < 0.42
        add!(g, builtin!(g, Any, getfield, cell!(g), number!(g)))
    elseif x < 0.6
        y = cell!(g)
        chance(g, 0.5) && !(isrow(y) && rowtype(b.ir, rowof(y)) === Both) && (y = add!(g, builtin!(g, Cell, typeassert, y, lit(Cell))))
        y = builtin!(g, Any, setfield!, y, number!(g), cell!(g))
        chance(g, 0.1) && add!(g, y)
    elseif x < 0.63
        add!(g, builtin!(g, Any, Core.ifelse, condition!(g), cell!(g), cell!(g)))
    elseif x < 0.64
        add!(g, emit!(b, K_GETGLOBAL; aux=literal!(b, GlobalRef(@__MODULE__, :GLOBALCELL)), type=Any))
    elseif x < 0.65
        p = lit(pointer_from_objref(GLOBALCELL))
        add!(g, emit!(b, K_FOREIGNCALL, p; type=Any,
            aux=literal!(b, Expr(:foreigncall, Expr(:tuple, QuoteNode(:jl_value_ptr)), Any, Core.svec(Ptr{Cvoid}), 0, QuoteNode(:ccall)))))
    elseif x < 0.66
        add!(g, builtin!(g, Any, identity, cell!(g)))
    elseif x < 0.68
        emit!(b, K_REFINE, cell!(g); type=Any) |> y -> add!(g, y)
    elseif x < 0.76
        f, n = rand(g.rng, LIBRARY[1:end-!chance(g, 0.2)])
        # Sometimes something is stored into what the callee stored, and nothing else is known of the two objects.
        again = f in (fill1!, store!, hide!) && chance(g, 0.5)
        fresh() = emit!(b, K_NEW, lit(Cell), lit(nothing), lit(nothing); type=Cell, flag=NOTHROW | EFFECT_FREE)
        xs = Operand[again && j == 1 ? fresh() : cell!(g) for j in 1:n]
        y = emit!(b, K_INVOKE, lit(f), xs...; type=Any, aux=literal!(b, INSTANCES[f]))
        f in (firstof, same, wrap, box, getcell, leakinto!) && add!(g, y)
        if again
            y = builtin!(g, Cell, typeassert, builtin!(g, Any, getfield, xs[1], lit(1)), lit(Cell))
            builtin!(g, Any, setfield!, y, number!(g), fresh())
        end
    elseif x < 0.83 && !isempty(g.tries) && !g.marks
        T, n = rand(g.rng, g.tries)
        emit!(b, K_STASH, pairs_((chance(g, 0.3) ? nothing : cell!(g) for _ in 1:n)...)...; aux=T)
    elseif g.budget < 0
    elseif x < 0.88
        cells!(g, K_IF, (condition!(g),), 2, rand(g.rng, 0:2))
    elseif x < 0.9
        cells!(g, K_BLOCK, (), 1, rand(g.rng, 1:2))
    elseif x < 0.95 && !g.marks
        cells!(g, K_TRY, (UNDEF, (cell!(g) for _ in 1:rand(g.rng, 0:2))...), 2, 1)
    else
        n = rand(g.rng, 1:2)
        cells!(g, K_ANYLOOP, [cell!(g) for _ in 1:n], 1, rand(g.rng, 0:2))
    end
    return
end
function cells!(g::CellProgrammer, k::Kind, xs, n::Int, nout::Int)
    b = g.b
    X, rs = operation!(b, k, n)
    foreach(x -> operand!(b, x), xs)
    for (j, r) in enumerate(rs)
        vals, around, tries = copy(g.vals), copy(g.around), copy(g.tries)
        unordered = g.marks && k !== K_ANYLOOP && chance(g, 0.4)
        open!(b, r; unordered)
        unordered && empty!(g.around)
        push!(g.around, (X, nout, 0))
        nparams = k === K_ANYLOOP ? length(xs) : k === K_TRY && j == 2 ? length(xs) : 0
        foreach(_ -> add!(g, emit!(b, K_PARAM; type=Any)), 1:nparams)
        k === K_TRY && j == 1 && push!(g.tries, (X, length(xs) - 1))
        foreach(_ -> cellrow!(g), 1:rand(g.rng, 1:5))
        if k === K_ANYLOOP
            inner = copy(g.vals)
            op!(b, K_IF, (condition!(g),), function (_, _)
                    foreach(_ -> cellrow!(g), 1:rand(g.rng, 0:2))
                    emit!(b, K_CONTINUE, (cell!(g) for _ in 1:nparams)...; aux=r)
                    g.vals = inner
                end, (_, _) -> leave!(g; own=true))
            emit!(b, K_UNREACHABLE)
        else
            leave!(g; unordered, own=j == n)
        end
        close!(b)
        g.vals, g.around, g.tries = vals, around, tries
    end
    foreach(_ -> add!(g, emit!(b, K_OUT; type=Any)), 1:nout)
end
"The end of a region; `own`: one that goes on behind the operation."
function leave!(g::CellProgrammer; unordered::Bool=false, own::Bool=false)
    x = own ? 1.0 : rand(g.rng)
    if x < 0.05 && !unordered
        emit!(g.b, K_RETURN, cell!(g))
    elseif x < (isempty(g.tries) ? 0.12 : 0.3) && !unordered
        builtin!(g, Union{}, throw, cell!(g))
        emit!(g.b, K_UNREACHABLE)
    else
        X, n, _ = own || chance(g, 0.8) ? g.around[end] : rand(g.rng, g.around)
        emit!(g.b, K_EXIT, (cell!(g) for _ in 1:n)...; aux=X)
    end
end
"A program with two arguments, which are `Cell`s that hold others."
function cellprogram(rng::Xoshiro, size::Int; marks::Bool=false)
    g = CellProgrammer(rng, Builder(; unordered=false), marks, size, [], [], [])
    emit!(g.b, K_PARAM)
    add!(g, emit!(g.b, K_PARAM; type=Any))
    add!(g, emit!(g.b, K_PARAM; type=Cell))
    foreach(_ -> cellrow!(g), 1:size)
    emit!(g.b, K_RETURN, chance(g, 0.4) ? literalval!(g.b, 1) : cell!(g))
    return finish!(g.b)
end

##############
# what it is #
##############

"All objects with an identity that `x` leads to, itself too."
function reachable!(seen::Base.IdSet{Any}, @nospecialize(x))
    x isa Union{Module,Type,Symbol,String,Number,Method,Core.MethodInstance,Function,Undefined,NotRun,Core.SimpleVector} && return seen
    if ismutable(x)
        x in seen && return seen
        push!(seen, x)
    end
    for k in 1:nfields(x)
        isdefined(x, k) && reachable!(seen, getfield(x, k))
    end
    return seen
end
reachable(@nospecialize(x)) = reachable!(Base.IdSet{Any}(), x)

"""
    wrongclaims(ir, estate; seed) -> kind of the outcome, Vector{String}

Runs the program and follows all objects that are arguments, hang on arguments or are made by a `new` in it. What does
`estate` say about the row that brought them in: that they escape, if they did, all rows that did something with them, and
all rows that had them as a value, as aliases?
Of other rows it says only what this body does with them: a call may return what is known everywhere. If `estate` is the
analysis of rows, it says for each row whether that can be.
"""
function wrongclaims(ir::IR, escapes; seed::Int=1)
    b = ir.body
    estate = escapes isa EA.RowEscapes ? escapes.state : escapes
    others = BitSet() # rows whose value was an object that is reached from a global
    resetglobals!()
    Random.seed!(FLIPS, seed)
    origins = IdDict{Any,Int}()
    touched = IdDict{Any,BitSet}() # the rows that did something with it
    names = IdDict{Any,BitSet}()   # the rows whose value it was
    function look(m, i)
        k = kind(b, i)
        global_ = reachable(GLOBALCELL)
        for x in operands(b, i)
            isrow(x) || continue
            v = m.values[rowof(x)]
            v isa Union{Undefined,NotRun} && continue
            kind(b, rowof(x)) === K_NEW && ismutable(v) && (origins[v] = rowof(x))
            ismutable(v) && push!(get!(BitSet, names, v), rowof(x))
            v in global_ && push!(others, rowof(x))
            if k === K_INVOKE || k === K_CALL && isliteral(operand(b, i, 1)) && !(literal(b, operand(b, i, 1)) isa Core.Builtin)
                for w in reachable(v)
                    push!(get!(BitSet, touched, w), i)
                end
            elseif k === K_CALL && ismutable(v)
                push!(get!(BitSet, touched, v), i)
            end
        end
    end
    argument() = (c = Cell(nothing, nothing); c.a = c.b = c; Cell(Cell(c, c), Cell(c, c)))
    args = Any[nothing, argument(), argument()]
    for d in 2:3, w in reachable(args[d])
        origins[w] = d
    end
    out = interpret(ir, copy(args); limit=400, seed, foreign=compiled(), trace=look)
    out.kind in (:returned, :threw, :limit) || return out.kind, [string(out.value, " in row ", out.row)]
    wrong = String[]
    leaked = reachable(GLOBALCELL)
    given = reachable(args)
    left = out.kind === :limit ? Base.IdSet{Any}() : reachable(out.value)
    if escapes isa EA.RowEscapes
        for d in others
            EA.staysinside(escapes, ir, d) && push!(wrong, "%$d is an object of others")
        end
    end
    for (w, d) in origins
        x = estate[rowval(d)]
        w in leaked && !EA.has_all_escape(x) && push!(wrong, "%$d is reached from a global")
        w in given && !EA.has_arg_escape(x) && push!(wrong, "%$d is reached from an argument")
        if w in left
            out.kind === :returned && !EA.has_return_escape(x) && push!(wrong, "%$d is reached from what is returned")
            out.kind === :threw && !EA.has_thrown_escape(x) && push!(wrong, "%$d is reached from what is thrown")
        end
        EA.has_all_escape(x) && continue
        for i in get(names, w, ())
            i == d || EA.isaliased(i, d, estate) || push!(wrong, "%$i has the value of %$d")
        end
        -1 in x.Liveness && continue
        for i in get(touched, w, ())
            i in x.Liveness || push!(wrong, "row $i does something with %$d")
        end
    end
    return out.kind, unique!(wrong)
end
