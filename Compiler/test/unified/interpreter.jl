# This file is a part of Julia. License is MIT: https://julialang.org/license

# The reference interpreter: what a body means, written without a thought
# about speed. It uses neither import nor export, so it can judge both, and passes.
#
#     out = interpret(ir, Any[f, 1, 2])
#     out.kind    # :returned, :threw, :invalid, :unsupported or :limit
#     out.value   # what was returned or thrown, or a message
#     out.row     # for the last three, the row that they are about
#     out.events  # the arguments of all calls of `event`
#
# `:invalid` says that the program broke a rule that no verifier can check: it used an undefined
# value, reached `unreachable`, or a row did not keep what its type or flags promise.
#
# Exceptions, the stack of caught exceptions and the scope are those of the running task, because
# a `try` here is a `try` of Julia. Everything else is in `Machine`.

"What the programs of a test do to the world: `event(x...)` puts `x` here."
const EVENTS = Any[]
event(@nospecialize(x...)) = (push!(EVENTS, x); nothing)

struct Undefined end  # the value of a `param` or `out` that was fed `undef`
struct NotRun end     # of a row that did not run since its region was entered
struct Kept end       # what a `stash` has for a value that stays as it is

"Stops the program. No `try` of the program catches it."
struct Stop <: Exception
    kind::Symbol
    row::Int
    message::String
end

struct Outcome
    kind::Symbol
    value::Any
    row::Int
    events::Vector{Any}
end

struct Options
    sparams::Vector{Any}
    check::Bool         # do rows keep their promises?
    limit::Int          # of rows run
    rng::Xoshiro        # chooses the order in unordered regions
    ext::Any
    foreign::Any
    boundscheck::Bool   # what an inherited `boundscheck` is
    trace::Any
end
mutable struct Machine
    const ir::IR
    const values::Vector{Any}            # one for each row
    const state::Dict{Int,Vector{Any}}   # of each `try`
    const options::Options
    const steps::Base.RefValue{Int}
    const thrown::Base.RefValue{Any}     # the last exception from an action of a row
    world::UInt
end

"A region ended with the terminator in `row`, which carries `values`."
struct Jump
    row::Int
    values::Vector{Any}
end

"""
    interpret(ir, args; check=true, seed=1, ext=nothing, sparams=[], limit=100_000, ...) -> Outcome

Run a body. `args` are the values of all parameters of region 1, the function first if it is one.

- `check`: is it an error if a row marked `nothrow` throws, one marked effect-free calls `event`
  or changes one of its arguments, or a value is not of the type of its row?
- `ext(descriptor, args, regions)` is called for `ext` rows. The result is the value of the row,
  or, if it has regions, a tuple with the values of the `out` rows. `regions` are functions: each
  call of one is a new activation.
- `foreign(kind, descriptor, args)` is called for a `foreigncall`, `cfunction`, `foreignglobal`, `expr`
  and `new_opaque_closure`; `compiled` makes such a function.
- `seed` decides the order in unordered regions. `sparams` are the static parameters, a `TypeVar`
  for one that is undefined. `trace`: an `IO` for each row that runs, with its value, or a function
  that is called with the `Machine` and the row before the row runs.
"""
function interpret(ir::IR, args::Vector{Any}; check::Bool=true, seed::Int=1, ext=nothing, foreign=nothing,
                   sparams::Vector{Any}=Any[], limit::Int=100_000, boundscheck::Bool=true, trace=nothing)
    options = Options(sparams, check, limit, Xoshiro(seed), ext, foreign, boundscheck, trace)
    m = Machine(ir, fill!(Vector{Any}(undef, nrows(ir.body)), NotRun()), Dict{Int,Vector{Any}}(),
        options, Ref(0), Ref{Any}(), Base.get_world_counter())
    out = outcome(() -> result(m, runregion!(m, 1, args)))
    # an error in this file must not look like one of the program
    out.kind === :threw && !isthrown(m, out.value) && throw(out.value)
    return out
end
isthrown(m::Machine, @nospecialize(e)) = isassigned(m.thrown) && m.thrown[] === e

"Run `f()`, which calls `event`, and say what came of it."
function outcome(f)
    empty!(EVENTS)
    try
        x = f()
        return Outcome(:returned, x, 0, copy(EVENTS))
    catch e
        e isa Stop && return Outcome(e.kind, e.message, e.row, copy(EVENTS))
        return Outcome(:threw, e, 0, copy(EVENTS))
    end
end
result(m::Machine, j::Jump) =
    kind(m.ir.body, j.row) === K_RETURN ? only(j.values) : throw(Stop(:invalid, j.row, "left the activation"))

##########
# values #
##########

"The value that operand `x` of row `i` hands on, which may be undefined."
function feedvalue(m::Machine, i::Int, x::Operand)
    b = m.ir.body
    x === UNDEF && return Undefined()
    x === KEEP && return Kept()
    isliteral(x) && return literal(b, x)
    isglobal(x) && return globalvalue(m, i, literal(b, x))
    if issparam(x)
        v = sparam(m, i, sparamof(x))
        v isa TypeVar && throw(Stop(:invalid, i, "\$$(sparamof(x)) is not defined"))
        return v
    end
    v = m.values[rowof(x)]
    v isa NotRun && throw(Stop(:invalid, i, "uses %$(rowof(x)), which did not run"))
    return v
end
"The same for a row that needs the value."
function usevalue(m::Machine, i::Int, x::Operand)
    v = feedvalue(m, i, x)
    v isa Undefined && throw(Stop(:invalid, i, "uses an undefined value"))
    return v
end
usevalues(m::Machine, i::Int) = Any[usevalue(m, i, x) for x in operands(m.ir.body, i)]
feedvalues(m::Machine, i::Int, xs=operands(m.ir.body, i)) = Any[feedvalue(m, i, x) for x in xs]

sparam(m::Machine, i::Int, k::Int) =
    k in eachindex(m.options.sparams) ? m.options.sparams[k] : throw(Stop(:unsupported, i, "no value for the static parameter $k"))

function globalvalue(m::Machine, i::Int, @nospecialize(g))
    g isa GlobalRef && return Base.invoke_in_world(m.world, getglobal, g.mod, g.name)
    Base.is_defined_const_binding(Base.binding_kind(g)) || throw(Stop(:unsupported, i, "a binding that is not constant"))
    return Base.partition_restriction(g)
end

"Does a value have this type, which may be an element of the compiler's lattice?"
hastype(@nospecialize(v), @nospecialize(T)) =
    T isa Type ? v isa T :
    T isa Core.Const ? v === T.val :
    T isa Core.PartialStruct ? v isa T.typ && hasfields(v, T) :
    v isa Compiler.widenconst(T)
hasfields(@nospecialize(v), T::Core.PartialStruct) = all(1:length(T.fields)) do k
    U, undef = T.fields[k], T.undefs[k]
    U isa Core.TypeofVararg && return true # says no more than `T.typ`
    return isdefined(v, k) ? undef !== true && hastype(getfield(v, k), U) : undef !== false
end

function setvalue!(m::Machine, i::Int, @nospecialize(v))
    m.values[i] = v
    # What is undefined has no type: an `out` that is `undef` on all paths says `Union{}`.
    if m.options.check && !(v isa Undefined) && !hastype(v, rowtype(m.ir, i))
        throw(Stop(:invalid, i, "the value $(repr(v)) is not of the type $(rowtype(m.ir, i))"))
    end
    m.options.trace isa Base.IO && println(m.options.trace, "%", i, " = ", repr(v))
    return nothing
end
function setvalues!(m::Machine, i::Int, rows, values)
    length(rows) == length(values) || throw(Stop(:invalid, i, "$(length(values)) values for $(length(rows)) rows"))
    foreach((r, v) -> setvalue!(m, r, v), rows, values)
end

###########
# regions #
###########

function step!(m::Machine, i::Int)
    (m.steps[] += 1) > m.options.limit && throw(Stop(:limit, i, "too many rows"))
    m.options.trace isa Function && m.options.trace(m, i)
    return nothing
end

"Run region `r`, whose parameters get `values`, up to the terminator that leaves it."
function runregion!(m::Machine, r::Int, values::Vector{Any})
    b = m.ir.body
    m.values[regionrows(b, r)] .= Ref(NotRun())
    X = max(owner(b, r), 1)
    setvalues!(m, X, params(b, r), values)
    isunordered(b, r) && return unordered!(m, r)
    for i in rows(b, r)
        k = kind(b, i)
        isbinder(k) && continue # these got their values with the region, or the operation
        step!(m, i)
        if isterminator(k)
            return jump(m, i)
        elseif isoperation(k)
            j = runoperation!(m, i)
            j === nothing || return j
        else
            runrow!(m, i)
        end
    end
end
function jump(m::Machine, i::Int)
    k = kind(m.ir.body, i)
    k === K_UNREACHABLE && throw(Stop(:invalid, i, "reached `unreachable`"))
    return Jump(i, k === K_RETURN ? usevalues(m, i) : feedvalues(m, i))
end

"Run operation `i`. Returns the jump that leaves it for an operation around it, or `nothing` if control goes on after it."
function runoperation!(m::Machine, i::Int)
    b = m.ir.body
    k = kind(b, i)
    rs = regions(b, i)
    if k === K_EXTOP
        m.options.ext === nothing && throw(Stop(:unsupported, i, "no `ext` was given"))
        now = newactivation(m) # what the regions see, also if they run when the body has gone on
        f = [(args...) -> (n = newactivation(now); result(n, runregion!(n, r, collect(Any, args)))) for r in rs]
        xs = usevalues(m, i)
        setvalues!(m, i, outs(b, i), keeping(() -> m.options.ext(auxvalue(b, i), xs, f), m, i, xs))
        return nothing
    elseif k === K_BLOCK
        j = runregion!(m, only(rs), Any[])
    elseif k === K_IF
        j = runregion!(m, arm(m, i), Any[])
    elseif k === K_ANYLOOP
        j = runregion!(m, first(rs), feedvalues(m, i))
        while kind(b, j.row) === K_CONTINUE && target(b, j.row) == i
            j = runregion!(m, targetregion(b, j.row), j.values)
        end
    elseif k === K_TRY
        j = try!(m, i, rs)
    else
        throw(Stop(:unsupported, i, "unknown operation"))
    end
    kind(b, j.row) === K_EXIT && target(b, j.row) == i || return j
    setvalues!(m, i, outs(b, i), j.values)
    return nothing
end
"An activation of its own sees the values that there are now, and does not change them."
newactivation(m::Machine) = Machine(m.ir, copy(m.values), Dict{Int,Vector{Any}}(), m.options, m.steps, m.thrown, m.world)

function arm(m::Machine, i::Int)
    c = usevalue(m, i, operand(m.ir.body, i, 1))
    c isa Bool || return keeping(() -> throw(TypeError(:if, Bool, c)), m, i, Any[c])
    return regions(m.ir.body, i)[c ? 1 : 2]
end

function try!(m::Machine, i::Int, rs)
    b = m.ir.body
    scope, state... = feedvalues(m, i)
    operand(b, i, 1) === UNDEF || (scope = usevalue(m, i, operand(b, i, 1)))
    run() = operand(b, i, 1) === UNDEF ? runregion!(m, first(rs), Any[]) : inscope(() -> runregion!(m, first(rs), Any[]), scope)
    length(rs) == 1 && return run()
    m.state[i] = state
    try
        return run()
    catch e
        isthrown(m, e) || rethrow()
        return runregion!(m, last(rs), Any[e, m.state[i]...])
    end
end
@eval inscope(f, scope) = $(Expr(:tryfinally, :(f()), nothing, :scope))

########
# rows #
########

const NOTHROW, EFFECT_FREE = 0x00000020, 0x00000010 # `IR_FLAG_NOTHROW` and `IR_FLAG_EFFECT_FREE`
hasflag(m::Machine, i::Int, flag::UInt32) = rowflag(m.ir, i) & flag != 0

"Run `f`, the action of row `i` with these values, and see that it does what the flags say."
function keeping(f, m::Machine, i::Int, xs::Vector{Any})
    check = m.options.check
    effectfree = check && hasflag(m, i, EFFECT_FREE)
    before = effectfree ? map(contents, xs) : nothing
    nevents = length(EVENTS)
    v = try
        f()
    catch e
        e isa Stop && rethrow()
        m.thrown[] = e
        check && hasflag(m, i, NOTHROW) && throw(Stop(:invalid, i, "is `nothrow`, but threw $(repr(e))"))
        rethrow()
    end
    if effectfree && !(length(EVENTS) == nevents && all(splat(===), zip(before, map(contents, xs))))
        throw(Stop(:invalid, i, "is effect-free, but had an effect"))
    end
    return v
end
"What a call could change in `x`: only one level of it."
contents(@nospecialize(x)) =
    x isa Union{Module,Type,Function,Symbol,String} || !ismutable(x) ? () :
    x isa Union{Array,Memory} ? (size(x)..., (isassigned(x, k) ? x[k] : Undefined() for k in Iterators.take(eachindex(x), 16))...) :
    ntuple(k -> isdefined(x, k) ? getfield(x, k) : Undefined(), nfields(x))

"Run row `i`, which is neither a terminator nor an operation."
function runrow!(m::Machine, i::Int)
    b = m.ir.body
    k = kind(b, i)
    if k === K_STASH
        state = m.state[target(b, i)]
        for (n, v) in enumerate(feedvalues(m, i))
            v === Kept() || (state[n] = v)
        end
        return nothing
    end
    xs = usevalues(m, i)
    v = keeping(() -> evaluate(m, i, k, xs), m, i, xs)
    if hasvalue(k)
        setvalue!(m, i, v)
    elseif m.options.check && rowtype(m.ir, i) === Union{}
        throw(Stop(:invalid, i, "the type says that control does not get past it"))
    end
    return nothing
end

function evaluate(m::Machine, i::Int, k::Kind, xs::Vector{Any})
    b = m.ir.body
    call(f, xs...) = Base.invoke_in_world(m.world, f, xs...)
    # calls
    if k === K_CALL || k === K_INVOKE_MODIFY # the code instance of the second is for a call inside
        return call(xs...)
    elseif k === K_INVOKE
        mi = auxvalue(b, i)
        mi isa Core.CodeInstance && (mi = mi.def)
        mi isa Core.MethodInstance && mi.def isa Method || throw(Stop(:unsupported, i, "`invoke` of $mi"))
        return call(invoke, xs[1], mi.def, xs[2:end]...)
    elseif k === K_NEW
        return make(xs...)
    elseif k === K_SPLATNEW
        return makesplat(xs...)
    elseif k === K_EXT
        m.options.ext === nothing && throw(Stop(:unsupported, i, "no `ext` was given"))
        return m.options.ext(auxvalue(b, i), xs, ())
    elseif k in (K_FOREIGNCALL, K_CFUNCTION, K_FOREIGNGLOBAL, K_NEW_OPAQUE_CLOSURE, K_EXPR)
        m.options.foreign === nothing && throw(Stop(:unsupported, i, "no `foreign` was given"))
        return m.options.foreign(k, auxkind(k) === AUX_LITERAL ? auxvalue(b, i) : nothing, xs)
    # values
    elseif k === K_REFINE
        return only(xs)
    elseif k === K_GETGLOBAL
        return globalvalue(m, i, auxvalue(b, i))
    elseif k === K_SETGLOBAL
        g = auxvalue(b, i)
        g isa GlobalRef || throw(Stop(:unsupported, i, "a binding that is no `GlobalRef`"))
        m.options.check && hasflag(m, i, EFFECT_FREE) && throw(Stop(:invalid, i, "is effect-free, but sets a global"))
        call(setglobal!, g.mod, g.name, only(xs))
        return nothing
    elseif k === K_SPARAM
        v = sparam(m, i, aux(b, i))
        v isa TypeVar && throw(UndefVarError(v.name, :static_parameter))
        return v
    elseif k === K_SPARAM_ISDEFINED
        return !(sparam(m, i, aux(b, i)) isa TypeVar)
    elseif k === K_COPYAST
        return only(xs) isa Expr ? copy(only(xs)) : only(xs)
    # checks
    elseif k === K_THROW_UNDEF_IF_NOT
        only(xs) isa Bool || throw(Stop(:invalid, i, "the condition is not a `Bool`"))
        name = auxvalue(b, i)
        only(xs) || throw(name === Symbol("##getfield##") ? UndefRefError() : UndefVarError(name, :local))
        return nothing
    elseif k === K_BOUNDSCHECK
        return (false, true, m.options.boundscheck)[aux(b, i)+1]
    # markers
    elseif k === K_GC_PRESERVE_BEGIN
        return Ref(i) # a token: another one each time
    elseif k === K_LATESTWORLD
        m.world = Base.get_world_counter()
        return nothing
    elseif k in (K_GC_PRESERVE_END, K_ALIASSCOPE_BEGIN, K_ALIASSCOPE_END, K_LOOPINFO, K_COVERAGE, K_NOP)
        return nothing
    end
    throw(Stop(:unsupported, i, "unknown kind"))
end
@generated make(T, xs...) = Expr(:new, :T, (:(xs[$k]) for k in eachindex(xs))...)
@eval makesplat(T, xs) = $(Expr(:splatnew, :T, :xs))

"""
    compiled()

For the argument `foreign` of `interpret`: compiles a function for each descriptor, which is an
`Expr` as `HOLE` describes it, and calls it.
"""
function compiled()
    functions = IdDict{Any,Any}()
    return function (k::Kind, @nospecialize(d), xs::Vector{Any})
        k === K_NEW_OPAQUE_CLOSURE && throw(Stop(:unsupported, 0, "no function can make an opaque closure"))
        f = get!(functions, d) do
            names = [Symbol(:x, j) for j in eachindex(xs)]
            rest = copy(names)
            put(x) = x === HOLE ? popfirst!(rest) : x isa Expr ? Expr(x.head, map(put, x.args)...) : x
            ex = put(d::Expr)
            Core.eval(@__MODULE__, Expr(:->, Expr(:tuple, names...), Expr(ex.head, ex.args..., rest...)))
        end
        return Base.invokelatest(f, xs...)
    end
end

#####################
# unordered regions #
#####################

# Each row runs once, when its operands have their values, and a row in an unordered arm of an
# `if` or in an unordered `block` just like those around it, once it is known that the arm is
# taken. Any order that this allows is right, so one is drawn. An ordered region, a `loop`, a
# `try` and an `ext` row with regions run as one step, when everything has a value that the rows
# in it use from outside.

"Something that can run when the rows in `needs` have values."
struct Pending
    needs::Vector{Int}
    run::Any # called without arguments
end

"What rows `is` use from outside of them. For an operation, these are the rows in its extent."
function needsof(b::Body, is::UnitRange{Int})
    needs = Int[]
    for i in is, d in uses(b, i)
        d in is || push!(needs, d)
    end
    return needs
end

function unordered!(m::Machine, r::Int)
    b = m.ir.body
    tasks = Pending[]
    addrows!(m, tasks, r)
    while !isempty(tasks)
        ready = findall(t -> !any(d -> m.values[d] isa NotRun, t.needs), tasks)
        if isempty(ready)
            throw(Stop(:invalid, terminator(b, r), "rows wait for each other: $(sort!(unique!(reduce(vcat, (t.needs for t in tasks)))))"))
        end
        k = rand(m.options.rng, ready)
        t = tasks[k]
        deleteat!(tasks, k)
        t.run()
    end
    step!(m, terminator(b, r))
    return jump(m, terminator(b, r))
end

"The rows of an unordered region, without its terminator, are to be run now."
function addrows!(m::Machine, tasks::Vector{Pending}, r::Int)
    b = m.ir.body
    for i in rows(b, r)
        k = kind(b, i)
        (isbinder(k) || isterminator(k)) && continue
        if k === K_BLOCK && isunordered(b, only(regions(b, i)))
            addarm!(m, tasks, i, only(regions(b, i)))
        elseif k === K_IF
            push!(tasks, Pending(collect(uses(b, i)), () -> (step!(m, i); addarm!(m, tasks, i, arm(m, i)))))
        elseif isoperation(k)
            push!(tasks, Pending(needsof(b, extent(b, i)), () -> (step!(m, i); wholestep!(m, i))))
        else
            push!(tasks, Pending(collect(uses(b, i)), () -> (step!(m, i); runrow!(m, i))))
        end
    end
end
"Region `r` of operation `X` is taken. If it is unordered, each of the `out` rows has its value as soon as that is there."
function addarm!(m::Machine, tasks::Vector{Pending}, X::Int, r::Int)
    b = m.ir.body
    if !isunordered(b, r)
        push!(tasks, Pending(needsof(b, regionrows(b, r)), () -> stays(m, X, runregion!(m, r, Any[]))))
        return
    end
    addrows!(m, tasks, r)
    e = terminator(b, r)
    for (k, o) in enumerate(outs(b, X))
        x = operand(b, e, k)
        push!(tasks, Pending(isrow(x) ? [rowof(x)] : Int[], () -> setvalue!(m, o, feedvalue(m, e, x))))
    end
end
wholestep!(m::Machine, X::Int) = (j = runoperation!(m, X); j === nothing || stays(m, X, j))
function stays(m::Machine, X::Int, j::Jump)
    b = m.ir.body
    kind(b, j.row) === K_EXIT && target(b, j.row) == X || throw(Stop(:invalid, j.row, "leaves an unordered region from inside"))
    setvalues!(m, X, outs(b, X), j.values)
end

###############
# comparisons #
###############

"Are the results of two runs the same, up to the identity of objects made in them?"
function samevalue(@nospecialize(x), @nospecialize(y), seen=IdDict{Any,Any}())
    x === y && return true
    typeof(x) === typeof(y) || return false
    x isa Union{Module,Type,Symbol,String,Method,Number,AbstractDict,AbstractSet} && return isequal(x, y)
    haskey(seen, x) && return seen[x] === y
    ismutable(x) && (seen[x] = y)
    if x isa Union{Array,Memory}
        return size(x) == size(y) && all(k -> isassigned(x, k) == isassigned(y, k) &&
            (!isassigned(x, k) || samevalue(x[k], y[k], seen)), eachindex(x))
    end
    nfields(x) == 0 && return ismutable(x)
    return all(fieldnames(typeof(x))) do k
        x isa Exception && k === :world && return true
        isdefined(x, k) == isdefined(y, k) && (!isdefined(x, k) || samevalue(getfield(x, k), getfield(y, k), seen))
    end
end

"""
    difference(before::Outcome, after::Outcome)

Why a program with the outcome `before` may not be replaced by one with the outcome `after`, or
`nothing`. If `before` is not `:returned` or `:threw`, nothing can be said, and the result is
`nothing`: count these cases, so that a test does not consist of them.
"""
function difference(x::Outcome, y::Outcome)
    x.kind in (:returned, :threw) || return nothing
    x.kind === y.kind || return "$(x.kind) $(repr(x.value)), and then $(y.kind) $(repr(y.value)) (row $(y.row))"
    samevalue(x.value, y.value) || return "$(x.kind) $(repr(x.value)), and then $(repr(y.value))"
    for k in 1:min(length(x.events), length(y.events))
        samevalue(x.events[k], y.events[k]) || return "event $k is $(x.events[k]), and then $(y.events[k])"
    end
    length(x.events) == length(y.events) || return "$(length(x.events)) events, and then $(length(y.events))"
    return nothing
end
