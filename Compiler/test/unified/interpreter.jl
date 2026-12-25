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

# Operations of a package whose programs run in ticks (DESIGN 8.5), the descriptors of `ext` rows.
# `delay(x, init)` is what `x` was the last time the row ran, and at first `init`; `merge(c, x, y)` is
# `x` or `y`, and the other need not be there; `after(x, t...)` is `x`, when the `t` are there.
struct Delay end
struct Merge end
struct After end
const delay, merge, after = Delay(), Merge(), After()

"""
What a value depends on: numbers of `Access`es, those of the whole and, if a row of the body put it
together, those of each field. They are negative if only the order counts and not what the row returned.
"""
struct Deps
    all::BitSet
    fields::Union{Nothing,Vector{Deps}}
end
const NODEPS = Deps(BitSet(), nothing)
isin(xs) = BitSet(-n for n in xs) # the result of an ordered operation depends on all that is in it
flat(d::Deps) = d.fields === nothing ? d.all : union(d.all, map(flat, d.fields)...)
add(d::Deps, more::BitSet) = isempty(more) ? d : Deps(union(d.all, more), d.fields)

"""
A row ran whose place among others shows: it has an effect, writes or reads memory that another row
may change, or threw. The kinds: `:effect`, `:write`, `:read`, `:throw`.
"""
struct Access
    row::Int
    tick::Int
    kind::Symbol
    memory::Vector{Any}  # pairs `object => field`, field 0 for all of it
    value::Any           # what was read, written or thrown, or the events
    atomic::Vector{Any}  # the memory orders that the call of a builtin function names
    uses::BitSet         # what its operands and the conditions around it depend on
    before::BitSet       # what stands before it in the ordered region
    steps::Vector{Int}   # the ordered operations around it that run as one step, the outermost first
end
"What a run did, for the judge in `order.jl`."
mutable struct Record
    const accesses::Vector{Access}
    const private::IdDict{Any,Bool}          # is this object, made by the body, still unknown outside?
    const stored::IdDict{Any,Dict{Int,Deps}} # by object and field
    const written::Dict{Int,BitSet}          # by the number of a `setfield!`: what the value depends on, and which field it is
    const returned::BitSet
    const decided::BitSet            # what decides what runs: the conditions of `if`s and clocks, and what a row that may throw uses
    const maybe::Set{Tuple{Int,Int}} # (tick, row): rows that a rule lets run although this run was stopped before them
    open::Bool             # may another order give another result?
    steps::Int
    tick::Int
end
Record() = Record(Access[], IdDict{Any,Bool}(), IdDict{Any,Dict{Int,Deps}}(), Dict{Int,BitSet}(), BitSet(), BitSet(), Set{Tuple{Int,Int}}(), false, 0, 0)
"What all rows of the region that runs wait for."
mutable struct Context
    conditions::BitSet
    const before::Union{Nothing,BitSet}      # `nothing` in an unordered region
    const steps::Vector{Int}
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
    delays::Dict{Int,Any} # the state of each `delay`, from one run to the next
    clock::Any
    record::Union{Nothing,Record}
    trace::Any
    watcher::Any        # see `onrow`
end
mutable struct Machine
    const ir::IR
    const values::Vector{Any}            # one for each row
    const deps::Vector{Deps}             # the same, or empty
    const state::Dict{Int,Vector{Any}}   # of each `try`
    const statedeps::Dict{Int,Vector{Deps}}
    const options::Options
    const steps::Base.RefValue{Int}
    const thrown::Base.RefValue{Any}     # the last exception from an action of a row
    context::Context
    world::UInt
end

"A region ended with the terminator in `row`, which carries `values`."
struct Jump
    row::Int
    values::Vector{Any}
    deps::Vector{Deps}
end

"""
    interpret(ir, args; check=true, seed=1, ext=nothing, sparams=[], limit=100_000, ...) -> Outcome

Run a body. `args` are the values of all parameters of region 1, the function first if it is one.

- `check`: is it an error if a row marked `nothrow` throws, one marked effect-free calls `event`
  or changes one of its arguments, or a value is not of the type of its row?
- `ext(descriptor, args, regions)` is called for `ext` rows. The result is the value of the row,
  or, if it has regions, a tuple with the values of the `out` rows. `regions` are functions: each
  call of one is a new activation. If there is none, the descriptor is called if it is a function.
- `foreign(kind, descriptor, args)` is called for a `foreigncall`, `cfunction`, `foreignglobal`, `expr`
  and `new_opaque_closure`; `compiled` makes such a function.
- `seed` decides the order in unordered regions. `sparams` are the static parameters, a `TypeVar`
  for one that is undefined. `trace`: an `IO` for each row that runs, with its value, or a function
  that is called with the `Machine` and the row before the row runs.
- `delays` keeps the state of the `delay` rows from one tick to the next.
- `clock(ir, i)` gives the conditions under which a row of an unordered region runs, pairs of an operand and a
  `Bool`, the outer ones first.
- `record`: a `Record` to fill. If a row of an unordered region throws, the others still run as far as they can.
- `watcher` sees the run: `onrow` and the functions after it have methods for its type.
"""
function interpret(ir::IR, args::Vector{Any}; record=nothing, options...)
    record === nothing || (record.tick += 1)
    m = Machine(ir; record, options...)
    out = outcome(() -> result(m, runregion!(m, 1, args)))
    # an error in this file must not look like one of the program
    out.kind === :threw && !isthrown(m, out.value) && throw(out.value)
    return out
end
"What runs `ir` once, with the options of `interpret`."
function Machine(ir::IR; check::Bool=true, seed::Int=1, ext=nothing, foreign=nothing, sparams::Vector{Any}=Any[],
                 limit::Int=100_000, boundscheck::Bool=true, trace=nothing, delays=Dict{Int,Any}(), clock=nothing, record=nothing,
                 watcher=nothing)
    options = Options(sparams, check, limit, Xoshiro(seed), ext, foreign, boundscheck, delays, clock, record, trace, watcher)
    n = nrows(ir.body)
    return Machine(ir, fill!(Vector{Any}(undef, n), NotRun()), fill(NODEPS, record === nothing ? 0 : n),
        Dict{Int,Vector{Any}}(), Dict{Int,Vector{Deps}}(), options, Ref(0), Ref{Any}(),
        Context(BitSet(), BitSet(), Int[]), Base.get_world_counter())
end

"Row `i`, which is no `param` or `out`, is about to run."
onrow(::Nothing, m::Machine, i::Int) = nothing
"The rows `is` have got their values: one row that has run, or all that get theirs at the same time."
onvalues(::Nothing, m::Machine, is) = nothing
"Row `i` threw `e`."
onthrow(::Nothing, m::Machine, i::Int, @nospecialize(e)) = nothing
"The result of a call in the body."
oncall(::Nothing, m::Machine, @nospecialize(f), xs::Vector{Any}) = Base.invoke_in_world(m.world, f, xs...)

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
function result(m::Machine, j::Jump)
    kind(m.ir.body, j.row) === K_RETURN || throw(Stop(:invalid, j.row, "left the activation"))
    rec = m.options.record
    rec === nothing || (escape!(rec, only(j.values)); union!(rec.returned, flat(only(j.deps))))
    return only(j.values)
end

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
naccesses(m::Machine) = m.options.record === nothing ? 0 : length(m.options.record.accesses)
depsof(m::Machine, x::Operand) = isrow(x) && !isempty(m.deps) ? m.deps[rowof(x)] : NODEPS
depsof(m::Machine, i::Int) = Deps[depsof(m, x) for x in operands(m.ir.body, i)]
nodeps(xs) = fill(NODEPS, length(xs))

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

function setvalue!(m::Machine, i::Int, @nospecialize(v), d::Deps=NODEPS)
    m.values[i] = v
    isempty(m.deps) || (m.deps[i] = d)
    # What is undefined has no type: an `out` that is `undef` on all paths says `Union{}`.
    if m.options.check && !(v isa Undefined) && !hastype(v, rowtype(m.ir, i))
        throw(Stop(:invalid, i, "the value $(repr(v)) is not of the type $(rowtype(m.ir, i))"))
    end
    m.options.trace isa Base.IO && println(m.options.trace, "%", i, " = ", repr(v))
    return nothing
end
function setvalues!(m::Machine, i::Int, rows, values, deps=nodeps(values))
    length(rows) == length(values) || throw(Stop(:invalid, i, "$(length(values)) values for $(length(rows)) rows"))
    foreach((r, v, d) -> setvalue!(m, r, v, d), rows, values, deps)
    onvalues(m.options.watcher, m, rows)
end

###########
# regions #
###########

function step!(m::Machine, i::Int)
    (m.steps[] += 1) > m.options.limit && throw(Stop(:limit, i, "too many rows"))
    m.options.trace isa Function && m.options.trace(m, i)
    return nothing
end

"""
Run `f()`, an operation or a region of one, whose rows wait for `conditions` too. In an unordered region it
is a step.
"""
function within(f, m::Machine, conditions::BitSet)
    outer = m.context
    rec = m.options.record
    rec === nothing && return f()
    all = union(outer.conditions, conditions)
    m.context = outer.before !== nothing ? Context(all, outer.before, outer.steps) :
        Context(all, BitSet(), [outer.steps; rec.steps += 1])
    try
        return f()
    finally
        m.context = outer
    end
end

"Run region `r`, whose parameters get `values`, up to the terminator that leaves it."
function runregion!(m::Machine, r::Int, values::Vector{Any}, deps::Vector{Deps}=nodeps(values))
    b = m.ir.body
    m.values[regionrows(b, r)] .= Ref(NotRun())
    X = max(owner(b, r), 1)
    setvalues!(m, X, params(b, r), values, deps)
    isunordered(b, r) && return unordered!(m, r)
    for i in rows(b, r)
        k = kind(b, i)
        isbinder(k) && continue # these got their values with the region, or the operation
        step!(m, i)
        onrow(m.options.watcher, m, i)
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
    deps = Deps[add(d, m.context.conditions) for d in depsof(m, i)]
    return Jump(i, k === K_RETURN ? usevalues(m, i) : feedvalues(m, i), deps)
end

"Run operation `i`. Returns the jump that leaves it for an operation around it, or `nothing` if control goes on after it."
function runoperation!(m::Machine, i::Int)
    rec = m.options.record
    step = m.context.before === nothing
    from = naccesses(m) + 1
    # A condition, what a loop starts with, what a handler gets: the operation waits for all its operands (rule 5).
    c = kind(m.ir.body, i) in (K_IF, K_ANYLOOP, K_TRY) ? union(BitSet(), map(flat, depsof(m, i))...) : BitSet()
    inner = m.context
    j = within(m, c) do
        inner = m.context
        runoperation1!(m, i)
    end
    b = m.ir.body
    # whether the rows after `i` run depends on what decided that it was not left for good
    rec !== nothing && leaves(b, i) && union!(m.context.conditions, inner.conditions)
    j === nothing && return nothing
    if step # its results wait for all that is in it
        j = Jump(j.row, j.values, Deps[add(d, isin(from:naccesses(m))) for d in j.deps])
    end
    kind(b, j.row) === K_EXIT && target(b, j.row) == i || return j
    setvalues!(m, i, outs(b, i), j.values, j.deps)
    return nothing
end
"Does a terminator in operation `i` leave more than that?"
leaves(b::Body, i::Int) = any(extent(b, i)) do e
    k = kind(b, e)
    k === K_RETURN && activation(b, e) == activation(b, i) || (k === K_EXIT || k === K_CONTINUE) && target(b, e) < i
end
function runoperation1!(m::Machine, i::Int)
    b = m.ir.body
    k = kind(b, i)
    rs = regions(b, i)
    if k === K_EXTOP
        m.options.ext === nothing && throw(Stop(:unsupported, i, "no `ext` was given"))
        now = newactivation(m) # what the regions see, also if they run when the body has gone on
        f = [(args...) -> (n = newactivation(now); result(n, runregion!(n, r, collect(Any, args)))) for r in rs]
        xs = usevalues(m, i)
        union!(m.context.conditions, map(flat, depsof(m, i))...) # what it does with them, and when, is not known
        from = naccesses(m) + 1
        vs = keeping(() -> m.options.ext(auxvalue(b, i), xs, f), m, i, xs)
        rec = m.options.record
        d = rec === nothing ? NODEPS : Deps(union(m.context.conditions, isin(from:naccesses(m))), nothing)
        setvalues!(m, i, outs(b, i), vs, fill(d, length(vs)))
        return nothing
    elseif k === K_BLOCK
        j = runregion!(m, only(rs), Any[])
    elseif k === K_IF
        j = runregion!(m, arm(m, i), Any[])
    elseif k === K_ANYLOOP
        j = runregion!(m, first(rs), feedvalues(m, i), depsof(m, i))
        while kind(b, j.row) === K_CONTINUE && target(b, j.row) == i
            j = runregion!(m, targetregion(b, j.row), j.values, j.deps)
        end
    elseif k === K_TRY
        j = try!(m, i, rs)
    else
        throw(Stop(:unsupported, i, "unknown operation"))
    end
    return j
end
"An activation of its own sees the values that there are now, and does not change them."
newactivation(m::Machine) = Machine(m.ir, copy(m.values), copy(m.deps), Dict{Int,Vector{Any}}(), Dict{Int,Vector{Deps}}(),
    m.options, m.steps, m.thrown, m.context, m.world)

function arm(m::Machine, i::Int)
    c = usevalue(m, i, operand(m.ir.body, i, 1))
    m.options.record === nothing || union!(m.options.record.decided, flat(only(depsof(m, i))))
    c isa Bool || return keeping(() -> throw(TypeError(:if, Bool, c)), m, i, Any[c])
    return regions(m.ir.body, i)[c ? 1 : 2]
end

function try!(m::Machine, i::Int, rs)
    b = m.ir.body
    scope, state... = feedvalues(m, i)
    _, statedeps... = depsof(m, i)
    operand(b, i, 1) === UNDEF || (scope = usevalue(m, i, operand(b, i, 1)))
    run() = operand(b, i, 1) === UNDEF ? runregion!(m, first(rs), Any[]) : inscope(() -> runregion!(m, first(rs), Any[]), scope)
    length(rs) == 1 && return run()
    m.state[i] = state
    m.statedeps[i] = statedeps
    try
        return run()
    catch e
        isthrown(m, e) || rethrow()
        rec = m.options.record
        rec === nothing && return runregion!(m, last(rs), Any[e, m.state[i]...])
        # The handler runs because of the last row that threw. That stands before it in this step.
        k = findlast(x -> x.kind === :throw && x.value === e, rec.accesses)
        d = Deps(BitSet(something(k, Int[])), nothing)
        return runregion!(m, last(rs), Any[e, m.state[i]...], Deps[d; m.statedeps[i]])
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
        onthrow(m.options.watcher, m, i, e)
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
        state, deps = m.state[target(b, i)], m.statedeps[target(b, i)]
        for (n, v) in enumerate(feedvalues(m, i))
            v === Kept() || (state[n] = v; deps[n] = depsof(m, operand(b, i, n)))
        end
        return nothing
    end
    d = k === K_EXT ? auxvalue(b, i) : nothing
    if d isa Union{Delay,Merge}
        d === merge && return pass!(m, i, usevalue(m, i, operand(b, i, 1)) ? 2 : 3)
        # here `x` is an earlier row, so it is known already
        delayed!(m, i)
        return savedelay!(m, i)
    end
    xs = usevalues(m, i)
    v = nothing
    # with other values it might throw
    m.options.record === nothing || hasflag(m, i, NOTHROW) || foreach(q -> union!(m.options.record.decided, flat(q)), depsof(m, i))
    deps = recorded(m, i, xs) do
        v = keeping(() -> evaluate(m, i, k, xs), m, i, xs)
    end
    if hasvalue(k)
        setvalue!(m, i, v, deps)
        made!(m, i)
        onvalues(m.options.watcher, m, i:i)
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
        return oncall(m.options.watcher, m, xs[1], xs[2:end])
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
        d = auxvalue(b, i)
        d === after && return xs[1]
        m.options.ext === nothing || return m.options.ext(d, xs, ())
        d isa Function || throw(Stop(:unsupported, i, "no `ext` was given"))
        return call(d, xs...)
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
        # what is kept alive is not in the descriptor
        f = get!(get!(Dict{Int,Any}, functions, d), length(xs)) do
            names = [Symbol(:x, j) for j in eachindex(xs)]
            rest = copy(names)
            put(x) = x === HOLE ? popfirst!(rest) : x isa Expr ? Expr(x.head, map(put, x.args)...) : x
            ex = put(d::Expr)
            Core.eval(@__MODULE__, Expr(:->, Expr(:tuple, names...), Expr(ex.head, ex.args..., rest...)))
        end
        return Base.invokelatest(f, xs...)
    end
end

"The operand `k` of a `merge` was chosen."
function pass!(m::Machine, i::Int, k::Int)
    x = operand(m.ir.body, i, k)
    setvalue!(m, i, usevalue(m, i, x), add(depsof(m, x), flat(depsof(m, operand(m.ir.body, i, 1)))))
    return nothing
end
function delayed!(m::Machine, i::Int)
    x = operand(m.ir.body, i, 2)
    v, d = usevalue(m, i, x), flat(depsof(m, x))
    haskey(m.options.delays, i) && ((v, old) = m.options.delays[i]; d = union(d, old))
    setvalue!(m, i, v, Deps(d, nothing))
    return nothing
end
function savedelay!(m::Machine, i::Int)
    x = operand(m.ir.body, i, 1)
    v = usevalue(m, i, x)
    m.options.record === nothing || escape!(m.options.record, v)
    m.options.delays[i] = (v, flat(depsof(m, x)))
    return nothing
end

#######################
# what waits for what #
#######################

# Only with a `Record`. This is what rules 1 and 2 of DESIGN 8.5 say, for the rows that ran.

const CONSISTENT, TERMINATES = 0x00000008, 0x00000040 # flags, as above
const WRITERS = Any[setfield!, swapfield!, modifyfield!, replacefield!, setfieldonce!]

"`nothing`, or the kind of `Access` that row `i` is if it does not throw, and to which memory."
function access(m::Machine, i::Int, xs::Vector{Any})
    b = m.ir.body
    k = kind(b, i)
    f = k === K_CALL ? xs[1] : nothing
    if f isa Core.Builtin
        if f === getfield || f === isdefined && length(xs) == 3
            ismutable(xs[2]) && !(xs[2] isa Union{Module,Type}) || return nothing
            n = fieldnumber(xs)
            return isconst(typeof(xs[2]), n) ? nothing : (:read, Any[xs[2] => n])
        end
        return any(g -> f === g, WRITERS) ? (:write, Any[xs[2] => fieldnumber(xs)]) : nothing
    elseif k === K_GETGLOBAL || k === K_SETGLOBAL
        g = auxvalue(b, i)
        g isa GlobalRef || return nothing
        k === K_GETGLOBAL && isconst(g) && return nothing
        return k === K_GETGLOBAL ? :read : :write, Any[convert(Core.Binding, g) => 0]
    elseif k in (K_CALL, K_INVOKE, K_INVOKE_MODIFY, K_FOREIGNCALL, K_EXT)
        memory = Any[x => 0 for x in passed(m, i, xs) if ismutable(x) && !(x isa Union{Module,Type,Function,String,Symbol})]
        hasflag(m, i, EFFECT_FREE) || return :effect, memory
        # a package flags an operation that reads as one that has an effect
        k === K_EXT || hasflag(m, i, CONSISTENT) || return :read, memory
    end
    return nothing
end
"The operands that the callee gets, not those that a `foreigncall` only keeps alive."
passed(m::Machine, i::Int, xs::Vector{Any}) = kind(m.ir.body, i) === K_FOREIGNCALL ? xs[1:argcount(auxvalue(m.ir.body, i))] : xs
argcount(ex::Expr) = UnifiedIR.countholes(ex) + length(ex.args[3]::Core.SimpleVector)
fieldnumber(xs::Vector{Any}) = xs[3] isa Int ? xs[3] : Base.fieldindex(typeof(xs[2]), xs[3], false)
"The memory orders that row `i` names, if it calls a builtin function that reads or writes a field."
function memoryorders(m::Machine, i::Int, xs::Vector{Any})
    kind(m.ir.body, i) === K_CALL && any(f -> f === xs[1], (getfield, isdefined, WRITERS...)) || return Any[]
    return Any[x for x in xs[4:end] if x isa Symbol && x !== :not_atomic] # and perhaps the value that it writes
end

"Run `f`, the action of row `i`, and return what its value depends on."
function recorded(f, m::Machine, i::Int, xs::Vector{Any})
    rec = m.options.record
    rec === nothing && (f(); return NODEPS)
    deps = depsof(m, i)
    all = union(BitSet(), map(flat, deps)...)
    if kind(m.ir.body, i) === K_FOREIGNCALL # what it keeps alive counts with all that was written into it
        foreach(x -> kept!(all, rec, m.context.before, x), xs[argcount(auxvalue(m.ir.body, i))+1:end])
    end
    c = m.context
    function new!(kind::Symbol, memory, @nospecialize(value))
        push!(rec.accesses, Access(i, rec.tick, kind, memory, value, memoryorders(m, i, xs), union(all, c.conditions),
            c.before === nothing ? BitSet() : copy(c.before), c.steps))
        c.before === nothing || push!(c.before, length(rec.accesses))
        return length(rec.accesses)
    end
    nevents = length(EVENTS)
    a = access(m, i, xs)
    v = try
        f()
    catch e
        if isthrown(m, e)
            a !== nothing && a[1] === :effect && new!(a..., EVENTS[nevents+1:end])
            new!(:throw, Any[], e)
        end
        rethrow()
    end
    b = m.ir.body
    k = kind(b, i)
    self = BitSet()
    if a !== nothing
        push!(self, new!(a[1], a[2], a[1] === :effect ? EVENTS[nevents+1:end] : v))
    end
    g = k === K_CALL ? xs[1] : nothing
    if g === tuple || g === Core.svec
        return Deps(deps[1].all, deps[2:end])
    elseif g === Core.ifelse
        return add(deps[xs[2] ? 3 : 4], union(flat(deps[1]), flat(deps[2])))
    elseif g === typeassert
        return add(deps[2], union(flat(deps[1]), flat(deps[3])))
    elseif g === getfield || g === Core._svec_ref
        n = g === getfield ? fieldnumber(xs) : xs[3]
        whole = union(deps[2].all, self, flat(deps[1]), map(flat, deps[3:end])...)
        stored = get(rec.stored, xs[2], nothing)
        stored === nothing || return add(get(stored, n, NODEPS), whole)
        return add(deps[2].fields === nothing || n > length(deps[2].fields) ? NODEPS : deps[2].fields[n], whole)
    elseif g === setfield!
        get!(Dict{Int,Deps}, rec.stored, xs[2])[fieldnumber(xs)] = add(deps[4], flat(deps[3])) # and which field it is
        rec.written[only(self)] = union(flat(deps[3]), flat(deps[4]))
        haskey(rec.private, xs[2]) || escape!(rec, xs[4])
        return add(deps[4], self)
    elseif k === K_REFINE
        return deps[1]
    elseif k === K_NEW
        return Deps(flat(deps[1]), deps[2:end])
    end
    foreach(x -> escape!(rec, x), g isa Core.Builtin && g in (===, isa, isdefined) ? () : passed(m, i, xs))
    return Deps(union(all, self), nothing)
end
"""
Add to `all` what the fields of the object `x` depend on, or of objects in it: what was last written there by one of the
rows `before`, those that come first because of their place. Another write may as well come later.
"""
function kept!(all::BitSet, rec::Record, before::Union{Nothing,BitSet}, @nospecialize(x))
    (before === nothing || x isa Union{Module,Type,Function,String,Symbol,Number}) && return
    if ismutable(x)
        fields = Set{Int}()
        for n in sort!(collect(before); rev=true)
            haskey(rec.written, n) || continue
            object, field = only(rec.accesses[n].memory)
            object === x && !(field in fields) && (push!(fields, field); union!(all, rec.written[n]))
        end
    else
        foreach(k -> isdefined(x, k) && kept!(all, rec, before, getfield(x, k)), 1:nfields(x))
    end
end
"An object that a `new` made: until it escapes, reads and writes of it order nothing."
function made!(m::Machine, i::Int)
    rec = m.options.record
    x = m.values[i]
    if rec !== nothing && kind(m.ir.body, i) === K_NEW && ismutable(x)
        rec.private[x] = true
        rec.stored[x] = Dict{Int,Deps}(enumerate(depsof(m, i)[2:end]))
    end
    return
end
"Somebody outside of the body can see `x` now."
function escape!(rec::Record, @nospecialize(x))
    x isa Union{Module,Type,Function,String,Symbol,Number} && return
    if ismutable(x)
        get(rec.private, x, false) || return
        rec.private[x] = false
    end
    foreach(k -> isdefined(x, k) && escape!(rec, getfield(x, k)), 1:nfields(x))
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
    row::Int
    needs::Vector{Int}
    context::Context
    run::Any # called without arguments
end

"What rows `is` use from outside of them. For an operation, these are the rows in its extent."
needsof(m::Machine, is::UnitRange{Int}) = Int[d for i in is for d in usesof(m, i) if !(d in is)]
function usesof(m::Machine, i::Int)
    clock = m.options.clock
    return append!(collect(Int, uses(m.ir.body, i)), clock === nothing ? () : rowsin(map(first, clock(m.ir, i))))
end
rowsin(xs) = Int[rowof(x) for x in xs if isrow(x)]

function unordered!(m::Machine, r::Int)
    b = m.ir.body
    rec = m.options.record
    outer = m.context
    c = outer.before === nothing ? outer : Context(union(outer.conditions, isin(outer.before)), nothing, outer.steps)
    tasks = Pending[]
    delays = Int[]
    from = naccesses(m) + 1
    thrown = Any[]
    addrows!(m, tasks, delays, r, c)
    while true
        ready = findall(t -> !any(d -> m.values[d] isa NotRun, t.needs), tasks)
        isempty(ready) && break
        k = rand(m.options.rng, ready)
        t = tasks[k]
        deleteat!(tasks, k)
        m.context = t.context
        try
            t.run()
        catch e
            rec !== nothing && isthrown(m, e) || rethrow()
            push!(thrown, e)
        finally
            m.context = outer
        end
    end
    if rec !== nothing && outer.before !== nothing # a handler comes after what threw, not after the rows beside it
        union!(outer.before, filter(n -> isempty(thrown) || rec.accesses[n].kind === :throw, from:naccesses(m)))
    end
    if !isempty(thrown)
        # Which one does a handler get? Did a row beside it run before, whose state shows later?
        if r != 1 && (length(thrown) > 1 || any(i -> kind(b, i) === K_EXT && auxvalue(b, i) === delay, regionrows(b, r)) ||
                any(n -> rec.accesses[n].kind === :write, from:naccesses(m)))
            rec.open = true
        end
        couldrun!(m, tasks)
        m.thrown[] = thrown[1]
        throw(thrown[1])
    elseif !isempty(tasks)
        throw(Stop(:invalid, terminator(b, r), "rows wait for each other: $(sort!(unique!(reduce(vcat, (t.needs for t in tasks)))))"))
    end
    foreach(i -> savedelay!(m, i), delays)
    step!(m, terminator(b, r))
    return jump(m, terminator(b, r))
end

"The rows of an unordered region, without its terminator, are to be run now."
function addrows!(m::Machine, tasks::Vector{Pending}, delays::Vector{Int}, r::Int, c::Context)
    b = m.ir.body
    clock = m.options.clock
    for i in rows(b, r)
        k = kind(b, i)
        (isbinder(k) || isterminator(k)) && continue
        guarded!(m, tasks, i, clock === nothing ? () : clock(m.ir, i), c) do c
            later(f, needs) = push!(tasks, Pending(i, needs, c, () -> (step!(m, i); f())))
            d = k === K_EXT ? auxvalue(b, i) : nothing
            if k === K_BLOCK && isunordered(b, only(regions(b, i)))
                addarm!(m, tasks, delays, i, only(regions(b, i)), c, BitSet())
            elseif k === K_IF
                later(() -> (r = arm(m, i); addarm!(m, tasks, delays, i, r, c, flat(only(depsof(m, i))))), collect(uses(b, i)))
            elseif isoperation(k)
                later(() -> wholestep!(m, i), needsof(m, extent(b, i)))
            elseif d === delay
                push!(delays, i)
                later(() -> delayed!(m, i), rowsin(operands(b, i)[2:2]))
            elseif d === merge
                later(rowsin(operands(b, i)[1:1])) do
                    k = usevalue(m, i, operand(b, i, 1)) ? 2 : 3
                    push!(tasks, Pending(i, rowsin(operands(b, i)[k:k]), c, () -> pass!(m, i, k)))
                end
            else
                later(() -> runrow!(m, i), collect(uses(b, i)))
            end
        end
    end
end
"Call `add` with the context of row `i` when it is known that its clock is on."
function guarded!(add, m::Machine, tasks::Vector{Pending}, i::Int, clock, c::Context)
    isempty(clock) && return add(c)
    (x, wanted), rest = clock[1], clock[2:end]
    push!(tasks, Pending(i, rowsin((x,)), c, function ()
        m.options.record === nothing || union!(m.options.record.decided, flat(depsof(m, x)))
        usevalue(m, i, x) === wanted || return
        guarded!(add, m, tasks, i, rest, Context(union(c.conditions, flat(depsof(m, x))), nothing, c.steps))
    end))
    return
end
"""
Region `r` of operation `X` is taken, because of `condition`. If it is unordered, each of the `out` rows has
its value as soon as that is there.
"""
function addarm!(m::Machine, tasks::Vector{Pending}, delays::Vector{Int}, X::Int, r::Int, c::Context, condition::BitSet)
    b = m.ir.body
    if !isunordered(b, r)
        push!(tasks, Pending(X, needsof(m, regionrows(b, r)), c, function ()
            from = naccesses(m) + 1
            j = within(() -> runregion!(m, r, Any[]), m, condition)
            all = union(condition, isin(from:naccesses(m)))
            stays(m, X, Jump(j.row, j.values, Deps[add(d, all) for d in j.deps]))
        end))
        return
    end
    addrows!(m, tasks, delays, r, Context(union(c.conditions, condition), nothing, c.steps))
    e = terminator(b, r)
    for (k, o) in enumerate(outs(b, X))
        x = operand(b, e, k)
        push!(tasks, Pending(o, rowsin((x,)), c, () -> setvalue!(m, o, feedvalue(m, e, x), add(depsof(m, x), condition))))
    end
end
wholestep!(m::Machine, X::Int) = (j = runoperation!(m, X); j === nothing || stays(m, X, j))
function stays(m::Machine, X::Int, j::Jump)
    b = m.ir.body
    kind(b, j.row) === K_EXIT && target(b, j.row) == X || throw(Stop(:invalid, j.row, "leaves an unordered region from inside"))
    setvalues!(m, X, outs(b, X), j.values, j.deps)
end

# Rule 5: an ordered operation waits only for what its ordering rows need. Above it waits for all that is
# used in it. This shows only if a value never comes because a row threw: note what could run nevertheless.
function couldrun!(m::Machine, tasks::Vector{Pending})
    b = m.ir.body
    rec = m.options.record
    maybe = Set{Int}()
    # `true` for a value that could be there, and for one that the body puts together a vector for its fields
    given = Dict{Int,Any}()
    have(d::Int) = m.values[d] isa NotRun ? get(given, d, false) : true
    have(x::Operand) = isrow(x) ? have(rowof(x)) : true
    whole(@nospecialize h) = h isa Vector ? all(whole, h) : h
    part(@nospecialize(h), n) = h isa Vector && n in eachindex(h) ? h[n] : whole(h)
    function gives(t::Pending)
        i, k = t.row, kind(b, t.row)
        xs = operands(b, i)
        g = callee(m, i)
        if g === tuple || g === Core.svec || k === K_NEW
            return Any[have(x) for x in xs[2:end]]
        elseif (n = literalfield(m, i)) !== nothing
            return part(have(xs[2]), n)
        elseif g === Core.ifelse && !(isrow(xs[2]) && m.values[rowof(xs[2])] isa NotRun)
            return have(xs[usevalue(m, i, xs[2]) === true ? 3 : 4])
        elseif g === typeassert && whole(have(xs[3]))
            return have(xs[2])
        elseif g === setfield! && isrow(xs[2]) && kind(b, rowof(xs[2])) === K_NEW
            return have(xs[4])
        elseif k === K_REFINE || k === K_OUT && length(t.needs) == 1
            return have(only(t.needs))
        end
        return all(d -> whole(have(d)), t.needs)
    end
    more = true
    while more
        more = false
        for t in tasks
            t.row in maybe && continue
            if isoperation(kind(b, t.row))
                is = extent(b, t.row)
                all(((d, n),) -> n == 0 ? whole(have(d)) : whole(part(have(d), n)), needed(m, is)) || continue
                foreach(o -> given[o] = true, outs(b, t.row))
                union!(maybe, is)
            else
                g = gives(t)
                g == get(given, t.row, false) && continue
                given[t.row] = g
                whole(g) && push!(maybe, t.row)
            end
            more = true
        end
    end
    # what such a row writes, another one may read
    any(i -> kind(b, i) === K_SETGLOBAL || any(g -> g === callee(m, i), WRITERS), maybe) && (rec.open = true)
    union!(rec.maybe, ((rec.tick, i) for i in maybe))
    return
end
"The function that row `i` calls, if that can be seen without running it, else `nothing`."
function callee(m::Machine, i::Int)
    b = m.ir.body
    kind(b, i) === K_CALL || return nothing
    x = operand(b, i, 1)
    return isliteral(x) ? literal(b, x) : isglobal(x) ? globalvalue(m, i, literal(b, x)) : nothing
end
"The number of the field that row `i` reads, if it is a literal."
function literalfield(m::Machine, i::Int)
    b = m.ir.body
    callee(m, i) in (getfield, Core._svec_ref) && noperands(b, i) == 3 || return nothing
    x, n = operand(b, i, 2), operand(b, i, 3)
    isliteral(n) && isrow(x) || return nothing
    n = literal(b, n)
    return n isa Symbol ? Base.fieldindex(Compiler.widenconst(rowtype(m.ir, rowof(x))), n, false) : n
end
"""
Rows outside of the operation with the rows `is` that the rows with an order in it depend on, each with the number of a
field, or 0 for all of it.
"""
function needed(m::Machine, is::UnitRange{Int})
    b = m.ir.body
    function orders(i) # a read counts if something that counts needs it
        k = kind(b, i)
        (isoperation(k) || isbinder(k) || isterminator(k) || k in (K_NEW, K_STASH, K_REFINE, K_NOP)) && return false
        x = k === K_CALL && noperands(b, i) > 2 ? operand(b, i, 2) : UNDEF
        isrow(x) && kind(b, rowof(x)) === K_NEW && return false # an object of its own
        flags = EFFECT_FREE | NOTHROW | TERMINATES
        return rowflag(m.ir, i) & flags != flags
    end
    function certain(i) # Whether an arm or a handler will run is not known here, so what they need does not count.
        r = regionof(b, i)
        while (X = owner(b, r)) in is
            k = kind(b, X)
            (k === K_IF || k === K_TRY && r != first(regions(b, X))) && return false
            r = parent(b, r)
        end
        return true
    end
    given = Dict{Int,Vector{Int}}() # what is fed to each binder; a `continue` may never run
    for f in feeds(b), k in 1:f.count
        kind(b, f.row) === K_CONTINUE && !certain(Int(f.row)) && continue
        append!(get!(Vector{Int}, given, binder(f, k)), rowsin((value(b, f, k),)))
    end
    seen = Set{Tuple{Int,Int}}()
    todo = Tuple{Int,Int}[]
    for i in is
        if certain(i) && (kind(b, i) in (K_IF, K_ANYLOOP, K_TRY) ? any(orders, extent(b, i)) : orders(i))
            append!(todo, ((d, 0) for d in usesof(m, i)))
        end
    end
    while !isempty(todo)
        d, n = x = pop!(todo)
        x in seen && continue
        push!(seen, x)
        d in is || continue
        k, g = kind(b, d), callee(m, d)
        if n != 0 && (g === tuple || g === Core.svec || k === K_NEW)
            append!(todo, ((e, 0) for e in rowsin((operand(b, d, n + 1),))))
        elseif g === Core.ifelse && !(isrow(operand(b, d, 2)) && m.values[rowof(operand(b, d, 2))] isa NotRun)
            # only the side that is taken, and what decides that
            c = operand(b, d, 2)
            append!(todo, ((e, n) for e in rowsin((operand(b, d, usevalue(m, d, c) === true ? 3 : 4),))))
            append!(todo, ((e, 0) for e in rowsin((c,))))
        elseif (j = literalfield(m, d)) !== nothing
            push!(todo, (rowof(operand(b, d, 2)), j))
        elseif k === K_REFINE || isbinder(k)
            append!(todo, ((e, n) for e in (k === K_REFINE ? usesof(m, d) : get(given, d, Int[]))))
            k === K_OUT || continue
            X = UnifiedIR.outowner(b, d)
            # of what a loop starts with, only what comes through its parameters, and what decides when it ends
            ds = kind(b, X) === K_ANYLOOP ? (e for i in extent(b, X) if kind(b, i) === K_IF for e in usesof(m, i)) : usesof(m, X)
            append!(todo, ((e, 0) for e in ds))
        else
            append!(todo, ((e, 0) for e in usesof(m, d)))
        end
    end
    return filter!(x -> !(x[1] in is), seen)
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
