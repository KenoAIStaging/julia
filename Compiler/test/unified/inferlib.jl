# This file is a part of Julia. License is MIT: https://julialang.org/license

# Is what inference says true? This runs code in the reference interpreter and compares each value of each row,
# each exception, and what was done to the world with every result that inference has recorded for that code.
#
#     s = Session(; unified=true)           # an interpreter of its own, with its own cache
#     infer(s, f, (Int, Any))               # infers, and records each frame that ends on the way
#     run!(s, f, 1, "a")                    # runs `f(1, "a")`
#     s.faults                              # what was not true: empty
#
# It works for both engines, and it does not trust either: the code that runs is the import of the lowered code. With
# the engine for `UnifiedIR` types are compared row by row, and facts at the start of each segment. With today's the
# type of a statement is compared with the value of the row that was made of it; the types of variables show only in
# `look(k, x)`, so programs for this test have many of them.
#
# Calls of methods in a module that `s.watch` accepts run in the interpreter, too, with the same checks.

using .Compiler: AbstractInterpreter, CodeInfo, InferenceCache, InferenceParams, InferenceState, MethodInstance,
    OptimizationParams, ignorelimited, widenconst

"What inference says of a frame that has ended. The types are those before any widening."
struct Typing
    mi::MethodInstance
    argtypes::Vector{Any}     # one for each parameter of the body
    regions::Any              # the `RegionState`, or `nothing` if today's engine inferred it
    entry::Vector{Any}        # facts at the start of each segment, `nothing` where control does not get
    types::Vector{Any}        # for each row or statement
    flags::Vector{UInt32}
    result::Any
    exct::Any
    effects::Compiler.Effects
    edges::Vector{Any}
    isconst::Bool             # constant propagation, or a result that is not for everybody
    isfinal::Bool             # it had no limited accuracy
end

"What can run of a method."
struct Program
    ir::IR
    pcs::Vector{Int}     # for each row the statement it was made of, or 0
    main::Vector{Int}    # the same for the one row that has the value of the statement
    starts::Vector{Int}  # of the engine's segments: the segment of which this row is the first that runs, or 0
    code::Vector{Any}
end

struct Fault
    kind::Symbol
    method::Method
    row::Int             # 0: about the whole call
    pc::Int
    message::String
    argtypes::Vector{Any}
end
Base.show(io::IO, x::Fault) = print(io, x.kind, " in ", x.method.name, x.row == 0 ? "" : " at %$(x.row) (statement $(x.pc))", ": ", x.message,
    "\n    inferred for (", join(map(t -> sprint(show, t; context=:limit => true), x.argtypes), ", "), ")")

mutable struct Session
    const params::InferenceParams
    const optparams::OptimizationParams
    const owner::Any
    const watch::Any                                # which modules run in the interpreter
    const typings::IdDict{Method,Vector{Typing}}
    const programs::IdDict{Any,Program}
    const faults::Vector{Fault}
    const seen::Set{Any}                            # one fault of a kind at a row is enough
    const counts::Dict{Symbol,Int}
    const results::IdDict{Any,Any}                  # of calls that inference finds `:consistent`
    const fixpoint::Bool                            # see `typeinf_local`
    const optimize::Bool                            # callees, which is what semi-concrete evaluation needs
    const checking::Base.IdSet{InferenceState}
    const snapshots::IdDict{InferenceState,Any}
    record::Any                                     # which modules' frames are recorded
    warm::Bool                                      # are the callees outside of these modules in the cache?
    steps::Int
    limit::Int
    depth::Int
    maxdepth::Int
end
mutable struct Owner end # another one for each session

"""
    Session(; unified=false, watch, record=watch, fixpoint=false, optimize=true, limit, maxdepth, params...)

An interpreter with everything that it has found out. Two of them share nothing, so their results can be compared.
`fixpoint`: at the end of each frame visit all of it again, which must change nothing. Without `optimize` there is
no optimized code of callees, so calls with constants are inferred where they would be evaluated.
"""
function Session(; unified::Bool=false, watch=(m -> false), record=watch, fixpoint::Bool=false, optimize::Bool=true, limit::Int=200_000, maxdepth::Int=60, params...)
    owner = Owner()
    return Session(InferenceParams(; unified, cache_owner=owner, params...), OptimizationParams(), owner, watch, IdDict{Method,Vector{Typing}}(),
        IdDict{Any,Program}(), Fault[], Set{Any}(), Dict{Symbol,Int}(), IdDict{Any,Any}(), fixpoint, optimize, Base.IdSet{InferenceState}(),
        IdDict{InferenceState,Any}(), record, true, 0, limit, 0, maxdepth)
end
count!(s::Session, k::Symbol, n::Int=1) = (s.counts[k] = get(s.counts, k, 0) + n; nothing)

struct Watched <: AbstractInterpreter
    session::Session
    world::UInt
    cache::InferenceCache
end
Compiler.InferenceParams(x::Watched) = x.session.params
Compiler.infers_on_regions(::Watched) = true # if `unified` is on
Compiler.OptimizationParams(x::Watched) = x.session.optparams
Compiler.get_inference_world(x::Watched) = x.world
Compiler.get_inference_cache(x::Watched) = x.cache
Compiler.cache_owner(x::Watched) = x.session.owner
Compiler.may_optimize(x::Watched) = x.session.optimize

#################
# what is known #
#################

regionsof(frame::InferenceState) = isdefined(frame, :regions) ? frame.regions : nothing

# All frames end here, those of constant propagation too. What the raw types say is gone behind it.
function Compiler.finishinfer!(me::InferenceState, interp::Watched, cycleid::Int, cache::IdDict{MethodInstance,Core.CodeInstance})
    s = interp.session
    m = me.linfo.def
    wanted = m isa Method && s.record(m.module)::Bool
    if wanted
        regions = regionsof(me)
        entry = regions === nothing ? Any[] : Any[x for x in regions.entry]
        types, flags = copy(me.ssavaluetypes), copy(me.ssaflags)
        argtypes = me.slottypes[1:Int(m.nargs)]
    end
    x = @invoke Compiler.finishinfer!(me::InferenceState, interp::AbstractInterpreter, cycleid::Int, cache::IdDict{MethodInstance,Core.CodeInstance})
    if wanted
        r = me.result
        push!(get!(() -> Typing[], s.typings, m), Typing(me.linfo, argtypes, regions, entry, types, flags, ignorelimited(r.result), ignorelimited(r.exc_result),
            r.ipo_effects, collect(Any, me.edges), r.overridden_by_const !== nothing, !(r.result isa Compiler.LimitedAccuracy)))
        count!(s, regions === nothing ? :frames_today : :frames_regions)
        regions === nothing || names!(s, m, last(s.typings[m]))
        if regions !== nothing && !r.tombstone
            regions.inferred === nothing && Compiler.finish_regions!(interp, me) # nobody reads it, but it has to be right
            readable!(s, m, last(s.typings[m]), me.src)
        end
    end
    if s.fixpoint && !iszero(me.cache_mode & Compiler.CACHE_MODE_GLOBAL)
        # The cache keeps the type of an exception and not which one it is, so whoever asks first hears more than all others. The second
        # visit in `typeinf_local` asks the cache, and must not find something else because of that.
        me.result.exc_result = me.exc_bestguess = Compiler.widenconst_split(me.exc_bestguess)
    end
    return x
end

"""
A condition, an alias or a fact may name only a row that can be named where it stands, or a parameter or result that gets
its value with it: any other row has another value the next time, or is not there (rules 2 and 7). No run shows
this as long as nobody asks for the name.
"""
function names!(s::Session, m::Method, t::Typing)
    ir = t.regions.source.ir
    b = ir.body
    subject(T) = (T = ignorelimited(T); T isa Union{Compiler.AnyConditional,Compiler.AnyMustAlias} ? T.slot : 0)
    for i in 1:nrows(b)
        k = subject(t.types[i])
        k == 0 || isvisible(b, k, i) || isbinder(kind(b, i)) && isbinder(kind(b, k)) && regionof(b, i) == regionof(b, k) && all(j -> kind(b, j) === kind(b, i), min(i, k):max(i, k)) ||
            fault!(s, :name, m, i, i, t, "the type $(short(t.types[i])) is about a row that is not visible")
        k == 0 || count!(s, :names)
        X = owner(b, regionof(b, i))
        k != 0 && kind(b, i) === K_PARAM && X != 0 && kind(b, X) === K_TRY && !(k < X) && fault!(s, :name, m, i, i, t, "$(short(t.types[i])) in a handler is about a parameter of it")
    end
    for (g, env) in enumerate(t.entry)
        env === nothing && continue
        i = last(t.regions.source.cfg.blocks[g].stmts)
        f = env.facts
        while f !== nothing
            k = subject(f.typ)
            # a binder that starts the segment has its value there
            # What is known of a field also goes to loads of it that stand elsewhere: they give the same value.
            row = isvisible(b, f.row, i) ? f.row : subject(t.types[f.row])
            row != 0 && isvisible(b, row, i) && (k == 0 || isvisible(b, k, i)) ||
                fault!(s, :name, m, i, i, t, "the fact that %$(f.row) is $(short(f.typ)) in segment $g is about a row that is not visible")
            f = f.next
        end
    end
    return nothing
end

"""
For whoever reads the inferred code, type `Union{}` means that the statement throws. So nothing else may have it, and
control ends there.
"""
function readable!(s::Session, m::Method, t::Typing, src::CodeInfo)
    for pc in misread(src)
        fault!(s, :readable, m, 0, pc, t, "statement $pc of the inferred code, `$(short(src.code[pc]))`, has type Union{}, but control goes on")
    end
    return nothing
end
function misread(src::CodeInfo)
    ends(x) = x isa Core.ReturnNode && !isdefined(x, :val)
    throws(x) = !(Compiler.isterminator(x) || x isa Union{Core.PhiNode,Core.PhiCNode,Core.UpsilonNode} || Meta.isexpr(x, :the_exception))
    types = src.ssavaluetypes::Vector{Any}
    return [pc for pc in eachindex(types) if types[pc] === Union{} && !(throws(src.code[pc]) && pc < length(types) && ends(src.code[pc+1]))]
end
"""
The inferred code of `frame` on the way of a package that has its own pipeline: through `convert_to_ircode!` and `slot2reg`.
With `coverage` statements are put in between, so all are numbered anew.
"""
function through_ircode(frame::InferenceState, interp::AbstractInterpreter; coverage::Bool=false)
    opt = Compiler.OptimizationState(frame, interp)
    opt.src, opt.stmt_info, opt.insert_coverage = copy(opt.src), copy(opt.stmt_info), coverage
    opt.cfg = Compiler.compute_basic_blocks(opt.src.code)
    ir = Compiler.compact!(Compiler.slot2reg(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt))
    Compiler.verify_ir(ir)
    return ir
end

"""
    infer(s, f, types)

The frame for `f(::types...)`, or `nothing`.
"""
infer(s::Session, @nospecialize(f), @nospecialize(types)) = infer(s, Base.signature_type(f, types))
function infer(s::Session, @nospecialize(sig::Type))
    match = Base._which(sig; raise=false)
    match === nothing && return nothing
    return infer(s, Compiler.specialize_method(match))
end
infer(s::Session, mi::MethodInstance) = Compiler.typeinf_frame(interpreter(s), mi, false)
interpreter(s::Session) = Watched(s, Base.get_world_counter(), InferenceCache())

############
# programs #
############

const VALUE_HEADS = (:call, :new, :splatnew, :foreigncall, :cfunction, :new_opaque_closure, :copyast, :static_parameter)

function program(s::Session, m::Method, mi::MethodInstance, regions)
    key = isdefined(m, :generator) ? mi : m
    p = get(s.programs, key, nothing)
    p === nothing || return p
    src = Compiler.retrieve_code_info(mi, Base.get_world_counter())::CodeInfo
    ir = regions === nothing ? UnifiedIR.import_slots(src, Any[Any for _ in 1:Int(src.nargs)], Core.svec()) : regions.source.ir
    return s.programs[key] = Program(ir, src, regions)
end
function Program(ir::IR, src::CodeInfo, regions)
    b = ir.body
    n = nrows(b)
    pcs, main, starts, last = zeros(Int, n), zeros(Int, n), zeros(Int, n), zeros(Int, length(src.code))
    for i in 1:n
        k = kind(b, i)
        isbinder(k) && continue
        pc = Int(first(location(b, i)))
        pc in eachindex(src.code) || continue
        (isterminator(k) || isoperation(k) && k !== K_IF || k === K_STASH) && continue
        pcs[i] = pc
        hasvalue(k) || continue
        x = src.code[pc]
        x isa Expr && x.head === :(=) && (x = x.args[2])
        # an operand that is a global or a static parameter has a row of its own, before that of the statement
        if x isa GlobalRef ? k === K_GETGLOBAL : x isa Expr && x.head in VALUE_HEADS && (x.head === :static_parameter) == (k === K_SPARAM) && k !== K_GETGLOBAL
            last[pc] == 0 || (main[last[pc]] = 0)
            last[pc] = i
            main[i] = pc
        end
    end
    if regions !== nothing
        for (g, block) in enumerate(regions.source.cfg.blocks)
            i = findfirst(i -> !isbinder(kind(b, i)), block.stmts)
            i === nothing || (starts[block.stmts[i]] = g)
        end
    end
    return Program(ir, pcs, main, starts, src.code)
end

#############
# the check #
#############

"One call that runs, with all that inference has said about such calls."
mutable struct Watcher
    const session::Session
    const method::Method
    const program::Program
    const typings::Vector{Typing}
    # how many there were before this row
    events::Int
end

function fault!(s::Session, kind::Symbol, m::Method, row::Int, pc::Int, t::Typing, message::String)
    count!(s, :faults)
    key = (kind, m, row, t.isconst, t.regions === nothing)
    key in s.seen && return nothing
    push!(s.seen, key)
    push!(s.faults, Fault(kind, m, row, pc, message, t.argtypes))
    return nothing
end
fault!(w::Watcher, kind::Symbol, row::Int, t::Typing, message::String) = fault!(w.session, kind, w.method, row, row == 0 ? 0 : w.program.pcs[row], t, message)
short(@nospecialize x) = first(repr(x; context=:limit => true), 300)

"""
    admits(value, type, subject)

Is the value one that the type allows? A `Conditional` says something about row `k`, whose value is `subject(k)`, or `nothing`
if that is not known; a `MustAlias` says what object the value was loaded from.
"""
function admits(@nospecialize(v), @nospecialize(T), subject)
    T = ignorelimited(T)
    if T isa Compiler.AnyConditional
        v isa Bool || return false
        U = ignorelimited(v ? T.thentype : T.elsetype)
        U === Union{} && return false
        x = subject(T.slot)
        return x === nothing || admits(something(x), U, subject)
    elseif T isa Compiler.AnyMustAlias
        admits(v, T.fldtyp, subject) || return false
        x = subject(T.slot)
        x === nothing && return true
        o = something(x)
        return admits(o, T.vartyp, subject) && isdefined(o, T.fldidx) && getfield(o, T.fldidx) === v
    elseif T isa Core.PartialStruct
        v isa T.typ || return false
        for k in 1:length(T.fields)
            U, undef = T.fields[k], T.undefs[k]
            U isa Core.TypeofVararg && break # says no more than `T.typ`
            k <= nfields(v) || return false
            isdefined(v, k) ? (undef !== true && admits(getfield(v, k), U, subject) || return false) : (undef === false && return false)
        end
        return true
    elseif T isa Core.Const
        return v === T.val
    end
    # `Vector{T}` with a free `T` is no `Type{Vector{T}}`, but there is nothing better to say of it.
    return v isa widenconst(T) || v isa Type && Compiler.has_free_typevars(v) && T <: Type
end
nosubject(k) = nothing
"""
`Some(v)` without the type of `v` in its own: some programs put values into each other until their type is too deep for that, and there is no
`Some{Type{Vector{T}}}` as long as `T` is a free variable.
"""
some(@nospecialize v) = Some{Any}(v)

"The type of row `i` in `t`, or `nothing` if there is none."
function typeofrow(w::Watcher, t::Typing, i::Int)
    t.regions === nothing || return some(t.types[i])
    pc = w.program.main[i]
    return pc == 0 ? nothing : some(t.types[pc])
end
function flagofrow(w::Watcher, t::Typing, i::Int)
    t.regions === nothing || return t.flags[i]
    pc = w.program.pcs[i]
    return pc == 0 ? 0x00000000 : t.flags[pc]
end
# The number of a variable says nothing here, so a condition inside a frame of today's engine is about nobody.
subjects(m::Machine, t::Typing) = t.regions === nothing ? nosubject : k -> (v = m.values[k]; v isa Union{NotRun,Undefined} ? nothing : some(v))

function onrow(w::Watcher, m::Machine, i::Int)
    s = w.session
    (s.steps += 1) > s.limit && throw(Stop(:limit, i, "too many rows"))
    w.events = length(EVENTS)
    p = w.program
    for t in w.typings
        if t.regions === nothing
            pc = p.pcs[i]
            pc != 0 && t.types[pc] === Compiler.NOT_FOUND && fault!(w, :unreached, i, t, "inference has not got here")
            continue
        end
        g = p.starts[i]
        g == 0 && continue
        env = t.entry[g]
        if env === nothing
            fault!(w, :unreached, i, t, "inference has not got to segment $g")
            continue
        end
        count!(s, :segments)
        fact, about = env.facts, Int[]
        while fact !== nothing
            r = fact.row
            if !(r in about)
                push!(about, r)
                v = m.values[r]
                if v isa Union{NotRun,Undefined}
                    count!(s, :facts_about_nothing)
                else
                    count!(s, :facts)
                    admits(v, fact.typ, subjects(m, t)) || fault!(w, :fact, i, t, "%$r is $(short(v)), but known as $(short(fact.typ)) in segment $g")
                end
            end
            fact = fact.next
        end
    end
    return nothing
end

function onvalues(w::Watcher, m::Machine, is)
    s = w.session
    for i in is
        v = m.values[i]
        v isa Undefined && continue
        for t in w.typings
            T = typeofrow(w, t, i)
            T === nothing && continue
            T = something(T)
            count!(s, :values)
            if T === Compiler.NOT_FOUND
                fault!(w, :unreached, i, t, "has the value $(short(v)), but inference has not got here")
            elseif !admits(v, T, subjects(m, t))
                kind = admits(v, T, nosubject) ? :condition : :value
                fault!(w, kind, i, t, "the value $(short(v)) is not of the type $(short(T))")
            end
        end
    end
    isempty(is) || effects!(w, m, last(is))
    return nothing
end
function effects!(w::Watcher, m::Machine, i::Int)
    isbinder(kind(m.ir.body, i)) && return nothing # what is inside of the operation had these effects
    length(EVENTS) == w.events && return nothing
    for t in w.typings
        flagofrow(w, t, i) & Compiler.IR_FLAG_EFFECT_FREE != 0 && fault!(w, :row_effects, i, t, "is effect-free, but had an effect")
    end
    return nothing
end

function onthrow(w::Watcher, m::Machine, i::Int, @nospecialize(e))
    for t in w.typings
        flagofrow(w, t, i) & Compiler.IR_FLAG_NOTHROW != 0 && fault!(w, :row_nothrow, i, t, "is `nothrow`, but threw $(short(e))")
    end
    return nothing
end

"Is the call `f(xs...)` one that runs here? Then run it."
function oncall(w::Watcher, m::Machine, @nospecialize(f), xs::Vector{Any})
    s = w.session
    if !(f isa Core.Builtin) && s.depth < s.maxdepth
        match = methodof(s, f, xs, m.world)
        match === nothing || return runcall(s, match, f, xs)
    end
    return Base.invoke_in_world(m.world, f, xs...)
end
function methodof(s::Session, @nospecialize(f), xs::Vector{Any}, world::UInt)
    # only what can be in a watched module: the search for a method is slow
    match = Base._which(Tuple{Core.Typeof(f), map(Core.Typeof, xs)...}; raise=false, world)
    match === nothing && return nothing
    return s.watch(match.method.module)::Bool ? match : nothing
end

"""
The static parameters of `mi` for the interpreter, where a `TypeVar` stands for one without a value: in `mi` that is a pair of the variable and a
`Bool`. A `TypeVar` that is the value itself cannot be told from that, so there is no answer then.
"""
function staticparams(mi::MethodInstance)
    any(x -> x isa TypeVar, mi.sparam_vals) && return nothing
    return Any[x isa Core.SimpleVector ? (x[1] isa TypeVar ? x[1] : TypeVar(:_)) : x for x in mi.sparam_vals]
end

"One call in the interpreter, with the checks for it."
function runcall(s::Session, match::Core.MethodMatch, @nospecialize(f), xs::Vector{Any})
    method = match.method
    all = Any[f; xs]
    types = Tuple{map(Core.Typeof, all)...}
    n = Int(method.nargs)
    args = method.isva ? Any[all[1:n-1]; tuple(all[n:end]...)] : all
    mi = Compiler.specialize_method(match)
    # An argument can say something about another one. Where that is not true the result does not hold.
    subject(k) = k <= n ? some(args[k]) : nothing
    typings = filter(get(s.typings, method, Typing[])) do t
        types <: t.mi.specTypes && length(t.argtypes) == n && (t.mi === mi || !isdefined(method, :generator)) && # each instance of a generated method has its own code
            Base.all(k -> admits(args[k], t.argtypes[k], subject), 1:n)
    end
    regions = nothing
    for t in typings
        t.regions === nothing || (regions = t.regions; break)
    end
    sparams = staticparams(mi)
    if sparams === nothing
        count!(s, :typevar_parameter)
        return Base.invokelatest(f, xs...)
    end
    p = try
        program(s, method, mi, regions)
    catch e
        e isa UnifiedIR.ImportError || rethrow()
        count!(s, :not_imported)
        return Base.invokelatest(f, xs...)
    end
    count!(s, isempty(typings) ? :calls_without_typing : :calls)
    w = Watcher(s, method, p, typings, 0)
    m = Machine(p.ir; sparams, check=false, limit=typemax(Int), foreign=FOREIGN, watcher=w)
    events, before = length(EVENTS), map(contents, args)
    s.depth += 1
    v = try
        result(m, runregion!(m, 1, args))
    catch e
        e isa Stop && rethrow()
        isthrown(m, e) || (count!(s, :broken); rethrow())
        threw!(w, args, e)
        frame_effects!(w, args, events, before)
        rethrow()
    finally
        s.depth -= 1
    end
    returned!(w, args, v)
    frame_effects!(w, args, events, before)
    return v
end
const FOREIGN = compiled()

function returned!(w::Watcher, args::Vector{Any}, @nospecialize(v))
    s = w.session
    for t in w.typings
        count!(s, :returns)
        admits(v, t.result, k -> k <= length(args) ? some(args[k]) : nothing) ||
            fault!(w, :result, 0, t, "returned $(short(v)), not of the type $(short(t.result)), for ($(join(map(short, args[2:end]), ", ")))")
        consistent!(w, args, t, some(v))
    end
end
function threw!(w::Watcher, args::Vector{Any}, @nospecialize(e))
    for t in w.typings
        count!(w.session, :throws)
        if Compiler.is_nothrow(t.effects)
            fault!(w, :nothrow, 0, t, "threw $(short(e)) for ($(join(map(short, args[2:end]), ", ")))")
        end
        admits(e, t.exct, nosubject) || fault!(w, :exception, 0, t, "threw $(short(e)), not of the type $(short(t.exct)), for ($(join(map(short, args[2:end]), ", ")))")
        consistent!(w, args, t, nothing)
    end
end
function frame_effects!(w::Watcher, args::Vector{Any}, events::Int, before::Vector)
    changed = length(EVENTS) != events || !all(k -> before[k] === contents(args[k]), eachindex(args))
    changed || return nothing
    for t in w.typings
        Compiler.is_effect_free(t.effects) && fault!(w, :effect_free, 0, t, "had an effect")
    end
    return nothing
end
const MAXPARTS = 1000
"Has the immutable value `x` no more parts than are left?"
function issmall(@nospecialize(x), left::Ref{Int})
    (left[] -= 1) < 0 && return false
    (ismutable(x) || x isa Type) && return true # by identity
    return all(k -> !isdefined(x, k) || issmall(getfield(x, k), left), 1:nfields(x))
end
"The same arguments must give the same result, whatever `clock` says. Which exception is thrown may differ."
function consistent!(w::Watcher, args::Vector{Any}, t::Typing, outcome)
    Compiler.is_consistent(t.effects) || return nothing
    # the key is hashed and compared value by value, which takes for ever if a value has the same parts again and again
    size = Ref(MAXPARTS)
    all(x -> issmall(x, size), args) && (outcome === nothing || issmall(something(outcome), size)) || return count!(w.session, :too_large)
    count!(w.session, :consistent)
    key = (w.method, args...)
    old = get!(w.session.results, key, some(outcome))
    something(old) === outcome ||
        fault!(w, :consistent, 0, t, "gave $(short(something(old))) and then $(short(outcome)) for ($(join(map(short, args[2:end]), ", ")))")
    return nothing
end

"""
    run!(s, f, args...) -> Outcome

Run `f(args...)`. What is wrong comes into `s.faults`. If it does not end, and inference has said that it does, that is wrong, too.
"""
function run!(s::Session, @nospecialize(f), args...)
    s.steps = s.depth = 0
    xs = collect(Any, args)
    match = Base._which(Tuple{Core.Typeof(f), map(Core.Typeof, xs)...}; raise=false)
    match === nothing && return Outcome(:unsupported, "no method", 0, Any[])
    CLOCK[] += 1
    broken = get(s.counts, :broken, 0)
    out = outcome(() -> runcall(s, match, f, xs))
    # an error in this file must not look like one of the program
    get(s.counts, :broken, 0) == broken || throw(out.value)
    count!(s, out.kind)
    if out.kind === :limit
        for t in get(s.typings, match.method, Typing[])
            types = Tuple{Core.Typeof(f), map(Core.Typeof, xs)...}
            types <: t.mi.specTypes && !match.method.isva && all(k -> admits(k == 1 ? f : xs[k-1], t.argtypes[k], nosubject), eachindex(t.argtypes)) &&
                Compiler.is_terminates(t.effects) && fault!(s, :terminates, match.method, 0, 0, t, "did not end after $(s.limit) rows")
        end
    end
    return out
end

"""
    checkbodies!(s, f, types, inputs)

What inference hands on must do what the function does, and keep the promises of its types and flags: the inferred body
on `UnifiedIR`, the inferred `CodeInfo`, the `IRCode` that a package can make of that, and optimized code, which has to do the same only. They run in the interpreter, calls inside natively.
"""
function checkbodies!(s::Session, @nospecialize(f), @nospecialize(types), inputs)
    match = Base._which(Base.signature_type(f, types); raise=false)
    match === nothing && return nothing
    mi = Compiler.specialize_method(match)
    any(x -> x isa Union{TypeVar,Core.SimpleVector}, mi.sparam_vals) && return count!(s, :body_not_specialized) # no call has this instance
    frame = infer(s, mi)
    frame === nothing && return nothing
    bodies = Pair{Symbol,Any}[]
    r = regionsof(frame)
    r === nothing || r.inferred === nothing || push!(bodies, :inferred_ir => r.inferred)
    argtypes = Any[widenconst(ignorelimited(t)) for t in frame.slottypes[1:Int(match.method.nargs)]]
    push!(bodies, :inferred_code => UnifiedIR.import_slots(frame.src, argtypes, Compiler.sptypes_from_meth_instance(mi)))
    r === nothing || for coverage in (false, true)
        push!(bodies, (coverage ? :ircode_coverage : :ircode) => Compiler.import_ircode(through_ircode(frame, interpreter(s); coverage)))
    end
    if s.optimize
        src = Compiler.typeinf_code(interpreter(s), mi, true)
        src isa CodeInfo && push!(bodies, :optimized => Compiler.import_ssa(src, mi))
    end
    t = Typing(mi, argtypes, r, Any[], Any[], UInt32[], nothing, nothing, Compiler.Effects(), Any[], false, true)
    for (name, ir) in bodies
        problems = verify(ir)
        isempty(problems) || (fault!(s, name, match.method, first(problems).row, 0, t, first(problems).message); continue)
        for xs in inputs
            all(k -> xs[k] isa argtypes[k+1], eachindex(xs)) || continue
            before = interpret(r === nothing ? lowered(s, match.method, mi) : r.source.ir, Any[f, fresh(xs)...]; foreign=FOREIGN, sparams=collect(Any, mi.sparam_vals), limit=20_000)
            before.kind in (:returned, :threw) || (count!(s, Symbol(:body_, before.kind)); continue)
            # In optimized code a value can be of another type than its row says where nobody uses it.
            after = interpret(ir, Any[f, fresh(xs)...]; check=name !== :optimized, foreign=FOREIGN, sparams=collect(Any, mi.sparam_vals), limit=100_000)
            after.kind === :unsupported && (count!(s, :body_unsupported); continue)
            count!(s, name)
            # Where a condition is never a `Bool`, or both of its targets are the same, `IRCode` has `x::Bool`, and the message is another one.
            before.value isa TypeError && after.value isa TypeError && (r === nothing ? name === :optimized : name in (:ircode, :ircode_coverage)) &&
                samevalue(before.value.got, after.value.got) && continue
            d = difference(before, after)
            d === nothing || fault!(s, name, match.method, after.row, 0, t, "$d for $(short(xs))")
        end
    end
    return nothing
end
"A program may change its arguments, and the next run has to find them as they were."
fresh(xs) = Any[deepcopy(x) for x in xs]
lowered(s::Session, m::Method, mi::MethodInstance) = program(s, m, mi, nothing).ir

"Another value in each run, and no effect: a function that calls it is not consistent."
const CLOCK = Ref(0)
@noinline clock() = CLOCK[]
"""
    look(k, x)

`x` has a type here that both engines write down, with all that is known of `x` in this place: the result of a call that
does nothing else.
"""
macro look(k, x)
    return :(event($(esc(k)), Core.typeassert($(esc(x)), Any)))
end

############
# fixpoint #
############

# When a frame has nothing more to do, everything is visited once more. If that changes a type, somebody reads that type
# without being a reader of it, and it was luck that the result was right. This is a check of the engine by itself.
# But the result of a call may change, too: from what its frame has just found out to what the cache keeps of it. So
# `check!` infers each program twice, and only the second time, when the cache has it all, counts (`warm`).
# What a call does, too, has to be what it was found to do last: its flags, which are cleared before, since one that is only
# ever added to would not change, and what it calls.
function Compiler.typeinf_local(interp::Watched, frame::InferenceState, next::Compiler.CurrentState)
    s = interp.session
    run(next) = @invoke Compiler.typeinf_local(interp::AbstractInterpreter, frame::InferenceState, next::Compiler.CurrentState)
    next = run(next)
    m = frame.linfo.def
    s.fixpoint && s.warm && m isa Method && s.record(m.module)::Bool || return next
    isdefined(next, :result) && return next # it waits
    if !(frame in s.checking)
        frame.frameid == 0 || frame.cycleid == frame.frameid == length(frame.callstack) || return next
        isempty(frame.pclimitations) && isempty(frame.limitations) || return next
        push!(s.checking, frame)
        s.snapshots[frame] = snapshot(frame)
        count!(s, :fixpoints)
        foreach(i -> frame.ssaflags[i] &= ~FLAGS_OF_CALLS, callrows(frame))
        entered = regionsof(frame) === nothing ? frame.bb_states : frame.regions.entry
        regionsof(frame) === nothing || fill!(frame.regions.shown, false) # the handlers get all values once more
        for (g, x) in enumerate(entered)
            x === nothing || push!(frame.ip, regionsof(frame) === nothing ? g : Int(frame.regions.source.turn[g]))
        end
        next = run(Compiler.CurrentState())
        isdefined(next, :result) && return next
    end
    old = pop!(s.snapshots, frame, nothing)
    old === nothing || compare_snapshots!(s, frame, old, snapshot(frame))
    return next
end
const FLAGS_OF_CALLS = Compiler.IR_FLAGS_EFFECTS | Compiler.IR_FLAGS_NEEDS_EA | Compiler.IR_FLAG_RSIIMO
"The calls that control reaches. (Only for frames on `UnifiedIR`.)"
function callrows(frame::InferenceState)
    regions = regionsof(frame)
    regions === nothing && return Int[]
    return filter(i -> kind(regions.source.ir.body, i) === K_CALL && frame.ssavaluetypes[i] !== Compiler.NOT_FOUND, 1:length(frame.ssaflags))
end
"What the call in row `i` may call, by what its result depends on."
function callees(frame::InferenceState, i::Int)
    edges = Any[]
    Compiler.add_edges!(edges, frame.stmt_info[i])
    return Any[x isa Core.CodeInstance ? Compiler.get_ci_mi(x) : x for x in edges if !(x isa Compiler.LocalInferenceProof)]
end
function snapshot(frame::InferenceState)
    r = regionsof(frame)
    entry = r === nothing ? Any[x === nothing ? nothing : copy(x.vartable) for x in frame.bb_states] : Any[x for x in r.entry]
    calls = [(i, frame.ssaflags[i], callees(frame, i)) for i in callrows(frame)]
    return (; types=copy(frame.ssavaluetypes), entry, calls, result=frame.bestguess, exct=frame.exc_bestguess)
end
function compare_snapshots!(s::Session, frame::InferenceState, a, b)
    m = frame.linfo.def
    m isa Method || return nothing
    t = Typing(frame.linfo, frame.slottypes[1:Int(m.nargs)], regionsof(frame), Any[], Any[], UInt32[], nothing, nothing, Compiler.Effects(), Any[], frame.result.overridden_by_const !== nothing, true)
    note(kind, i, x, y) = fault!(s, kind, m, i, i, t, "was $(short(x)) at the end, and then $(short(y))")
    for i in eachindex(a.types)
        samelattice(a.types[i], b.types[i]) || note(:fixpoint_type, i, a.types[i], b.types[i])
    end
    for g in eachindex(a.entry)
        x, y = a.entry[g], b.entry[g]
        same = x === y || x !== nothing && y !== nothing && (x isa Vector ? all(k -> samelattice(x[k].typ, y[k].typ) && x[k].undef == y[k].undef, eachindex(x)) : samefacts(x, y))
        same || note(:fixpoint_entry, g, facts(x), facts(y))
    end
    for ((i, flag, called), (j, newflag, newcalled)) in zip(a.calls, b.calls)
        i == j || break # then a type has changed
        # What a call of the function itself does is known at the end of the cycle: `narrow_cycle_call_flags!`.
        flag == newflag || (frame, i) in frame.cycle_backedges || note(:fixpoint_flags, i, flag, newflag)
        isequal(called, newcalled) || note(:fixpoint_callees, i, called, newcalled)
    end
    samelattice(a.result, b.result) || note(:fixpoint_result, 0, a.result, b.result)
    samelattice(a.exct, b.exct) || note(:fixpoint_exception, 0, a.exct, b.exct)
    return nothing
end
samelattice(@nospecialize(x), @nospecialize(y)) = x === y || isequal(x, y) || repr(x) == repr(y)
facts(x) = x isa Compiler.Environment ? (l = Any[]; f = x.facts; while f !== nothing; push!(l, f.row => f.typ); f = f.next; end; l) : x
samefacts(x, y) = x.facts === y.facts || isequal(repr(facts(x)), repr(facts(y)))
