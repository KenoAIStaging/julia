# This file is a part of Julia. License is MIT: https://julialang.org/license

# What a package whose programs run in ticks would have, as far as the tests of unordered regions
# need it: operations, types and flags for rows written without them, and the way to native code.
# `delay`, `merge` and `after` are in `interpreter.jl`.

##############################
# what the programs can call #
##############################

mutable struct Cell # memory
    a::Int
    b::Nothing
    @atomic z::Int
end
mutable struct Plain
    a::Int
    b::Nothing
end
now(x::Cell) = Cell(x.a, x.b, x.z)
now(x::Plain) = Plain(x.a, x.b)
now(@nospecialize x) = x
struct Part # its last field may be missing
    a::Int
    b::Any
    Part(a) = new(a)
    Part(a, b) = new(a, b)
end
global counter::Int = 0

# Effects. Each call in a program has a `tag` of its own. A value of type `Nothing` is a token.
tick(tag::Symbol, @nospecialize(xs...)) = (event(tag, map(now, xs)...); nothing)
emit(tag::Symbol, x::Int) = (event(tag, x); 2x + 1)
both(tag::Symbol, x::Int) = (event(tag, x); (x, nothing))
yes(tag::Symbol, x::Int) = (event(tag, x); true)
typeof_token(tag::Symbol, x::Int) = (event(tag, x); Int)
pairtype_token(tag::Symbol, x::Int) = (event(tag, x); Tuple{Int,Nothing})
part_token(tag::Symbol, x::Int) = (event(tag, x); Part)
plain_token(tag::Symbol, x::Int) = (event(tag, x); Plain)
getter_token(tag::Symbol, x::Int) = (event(tag, x); getfield)
tuple_token(tag::Symbol, x::Int) = (event(tag, x); tuple)
one_token(tag::Symbol, x::Int) = (event(tag, x); 1)
risky(tag::Symbol, x::Int) = (event(tag, x); x % 3 == 0 ? throw(Failure(x)) : 2x + 1)
# and without: this one may throw, these read memory, this one is what only the package knows
@noinline strict(x::Int) = x % 3 == 0 ? throw(Failure(x)) : x
@noinline look(c::Cell) = c.a
@noinline looked(c::Cell) = (c.a; nothing)
const READS = Any[look, looked] # they read memory, which their effects say no more when the compiler is done with them
"As the first row of an ordered block it makes the block wait."
hold(@nospecialize(xs...)) = nothing

"For a `foreigncall` that does nothing: here it matters what it keeps alive."
const SAFEPOINT = Expr(:foreigncall, Expr(:tuple, QuoteNode(:jl_gc_safepoint)), Nothing, Core.svec(), 0, QuoteNode(:ccall))

# Operations with a region, which is an activation of its own and ends with `return`.
struct Once end  # runs it once, and its value is what that returns
struct Twice end # `twice(x, ...)` runs it with `x`, and then with what that returned
const once, twice = Once(), Twice()
"What an `ext` row does, for the interpreter."
operate(d::Function, xs::Vector{Any}, _) = Base.invokelatest(d, xs...)
operate(::Once, ::Vector{Any}, regions) = (only(regions)(),)
operate(::Twice, xs::Vector{Any}, regions) = (f = only(regions); (f(f(xs[1])),))

####################
# types and flags  #
####################

const PURE = Compiler.IR_FLAGS_REMOVABLE | Compiler.IR_FLAG_CONSISTENT | Compiler.IR_FLAG_NOUB
const LATTICE = Compiler.SimpleInferenceLattice.instance

typeof_(ir::IR, x::Operand) = isrow(x) ? rowtype(ir, rowof(x)) : isliteral(x) ? Core.Const(literal(ir.body, x)) :
    isglobal(x) ? Core.Const(getglobal(literal(ir.body, x).mod, literal(ir.body, x).name)) : x === UNDEF ? Union{} : Any
known(@nospecialize(T)) = T isa DataType && isdefined(T, :instance) ? Core.Const(T.instance) : T
widened(ts) = Tuple{map(Compiler.widenconst, ts)...}

function infer(ir::IR, i::Int)
    b = ir.body
    k = kind(b, i)
    ts = Any[typeof_(ir, x) for x in operands(b, i)]
    d = k === K_EXT ? auxvalue(b, i) : nothing
    d === delay && return Compiler.tmerge(Compiler.fallback_lattice, ts...), Compiler.IR_FLAGS_REMOVABLE
    d === merge && return Compiler.tmerge(Compiler.fallback_lattice, ts[2:3]...), Compiler.IR_FLAGS_REMOVABLE
    any(t -> t === Union{}, ts) && return Union{}, UInt32(0)
    d === after && return ts[1], PURE
    if d isa Function # what reads memory is flagged as having an effect
        flag = Compiler.flags_for_effects(Base.infer_effects(d, widened(ts)))
        d in READS && (flag = PURE)
        (d === hold || d in READS) && (flag &= ~Compiler.IR_FLAG_EFFECT_FREE)
        return known(Base.infer_return_type(d, widened(ts))), flag
    elseif k === K_CALL && ts[1] isa Core.Const && ts[1].val isa Core.Builtin
        f = ts[1].val
        T = Compiler.builtin_tfunction(Compiler.NativeInterpreter(), f, ts[2:end], nothing)
        f === Core._svec_ref && return T, PURE # the programs only ask for what is there
        return known(T), Compiler.flags_for_effects(Compiler.builtin_effects(LATTICE, f, ts[2:end], T))
    elseif (k === K_CALL || k === K_INVOKE) && ts[1] isa Core.Const
        f = ts[1].val
        flag = f in READS ? PURE & ~Compiler.IR_FLAG_CONSISTENT : Compiler.flags_for_effects(Base.infer_effects(f, widened(ts[2:end])))
        return known(Base.infer_return_type(f, widened(ts[2:end]))), flag
    elseif k === K_NEW && ts[1] isa Core.Const
        T = ts[1].val
        ok = all(k -> Compiler.widenconst(ts[k+1]) <: fieldtype(T, k), 1:length(ts)-1)
        flag = ismutabletype(T) ? PURE & ~Compiler.IR_FLAG_CONSISTENT : PURE
        return T, ok ? flag : flag & ~Compiler.IR_FLAG_NOTHROW
    elseif k === K_REFINE
        return ts[1], PURE
    elseif k === K_GETGLOBAL
        g = auxvalue(b, i)
        return isconst(g) ? (Core.Const(getglobal(g.mod, g.name)), PURE) : (Core.get_binding_type(g.mod, g.name), PURE & ~Compiler.IR_FLAG_CONSISTENT)
    end
    return Any, UInt32(0)
end

"""
    annotate!(ir; widen=false)

Give each row whose type is `Any` the type that inference would find, and each whose flags are 0 its flags. The
types are as sharp as possible, `Core.Const` also for what an effect returns if its type has one value, because
that tempts a pass to forget the effect. With `widen` they are plain types.
"""
function annotate!(ir::IR; widen::Bool=false)
    b = ir.body
    given = [Operand[] for _ in 1:nrows(b)]
    for f in feeds(b), k in 1:f.count
        push!(given[binder(b, f, k)], value(b, f, k))
    end
    todo = [i for i in 1:nrows(b) if hasvalue(kind(b, i)) && rowtype(ir, i) === Any && !(kind(b, i) === K_PARAM && isempty(given[i]))]
    foreach(i -> settype!(ir, i, Union{}), todo)
    more = true
    while more
        more = false
        for i in todo
            T = isbinder(kind(b, i)) ? foldl((T, x) -> Compiler.tmerge(Compiler.fallback_lattice, T, typeof_(ir, x)), given[i]; init=Union{}) : infer(ir, i)[1]
            T = Compiler.tmerge(Compiler.fallback_lattice, rowtype(ir, i), T)
            T == rowtype(ir, i) || (settype!(ir, i, T); more = true)
        end
    end
    for i in 1:nrows(b)
        k = kind(b, i)
        rowflag(ir, i) == 0 && !isbinder(k) && !isoperation(k) && !isterminator(k) && setflag!(ir, i, infer(ir, i)[2])
        widen && i in todo && settype!(ir, i, Compiler.widenconst(rowtype(ir, i)))
    end
    return ir
end
"A program from its text, ready for a pass and for the judge."
program(text::String; columns=Column[], widen::Bool=false) =
    mark!(annotate!(parse_ir(text; columns); widen))

#####################
# clocks in a column #
#####################

# A row with the clock `on(%c, true)` runs in the ticks in which `%c` is `true`. `%c` can have a clock too, `outer`.
struct Clock
    outer::Union{Nothing,Clock}
    condition::Operand
    value::Bool
end
on(x::Operand, v::Bool, outer::Union{Nothing,Clock}=nothing) = Clock(outer, x, v)
remapclock(c, f) = c === nothing ? nothing : Clock(remapclock(c.outer, f), f(c.condition), c.value)
clockcolumn() = Column(:clock, nothing; remap=remapclock, derive=identity, uses=true,
    # a row may use a value of its own clock or of one around that
    canreplace = (old, new) -> new === nothing || old !== nothing && (old == new || canreplaceclock(old.outer, new)))
canreplaceclock(old, new) = old !== nothing && (old == new || canreplaceclock(old.outer, new))
function clockof(ir::IR, i::Int)
    column(ir, :clock) === nothing && return ()
    c = column(ir, :clock).values[i]
    conditions = Tuple{Operand,Bool}[]
    while c !== nothing
        pushfirst!(conditions, (c.condition, c.value))
        c = c.outer
    end
    return conditions
end

###############
# native code #
###############

load(slot::Ref{Any}, @nospecialize(init)) = isassigned(slot) ? slot[] : init
save(slot::Ref{Any}, @nospecialize(x), _) = (slot[] = x; nothing)
passon(@nospecialize(x), @nospecialize(ts...)) = x

"Turn each `delay` into a read and a write of state, and all operations but `merge` into calls."
function lower(ir::IR)
    copybody(ir) do new, i, xs
        kind(ir.body, i) === K_EXT || return nothing
        d = auxvalue(ir.body, i)
        type = Compiler.widenconst(rowtype(ir, i))
        call(f, xs...; type) = emit!(new, K_CALL, literalval!(new, f), xs...; type)
        d === merge && return nothing
        d === delay || return call(d === after ? passon : d, xs...; type)
        slot = literalval!(new, Ref{Any}())
        v = call(load, slot, xs[2]; type)
        call(save, slot, xs[1], v; type=Nothing)
        return v
    end
end
lowered(ir::IR; rng=nothing) = schedule(lower(ir); clock=clockof, ischoice= ==(merge), rng)

"The outcomes of a program as native code, one for each tick."
function runcompiled(ir::IR, inputs; rng=nothing)
    new = lowered(ir; rng)
    UnifiedIR.check(new)
    f = compile(copybody(new; self=true))
    outcomes = Outcome[]
    for xs in inputs()
        push!(outcomes, outcome(() -> f(xs...)))
        outcomes[end].kind === :returned || break
    end
    return outcomes
end
