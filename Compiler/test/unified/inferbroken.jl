# This file is a part of Julia. License is MIT: https://julialang.org/license

# Inference broken on purpose, to see that the tests can fail: `breakengine!(name)` replaces functions of `Compiler`
# for the rest of the session.

struct Broken
    engine::Symbol  # :today, :regions or :both
    what::String
    functions::Any  # name => what takes its place; it is called with the function as it was, and the arguments
end
the(T::Type, args) = args[findfirst(x -> x isa T, args)::Int]
frameof(args) = the(InferenceState, args)

const BROKEN = Dict{Symbol,Broken}(
    :stale_conditions => Broken(:today, "a condition survives an assignment to its variable",
        [:conditional_valid => (old, condt, state) -> true, :renumber_slotwrapper => (old, typ, more...) -> typ]),
    :aliases => Broken(:today, "a variable stays the same as another one that was assigned",
        [:clear_slot_aliases! => (old, aliases, slot) -> aliases]),
    :handler_first => Broken(:today, "only the first throw brings its variables to the handler",
        [:propagate_to_error_handler! => function (old, args...)
            frame = frameof(args)
            h = Compiler.gethandler(frame)
            h === nothing && return nothing
            enter = frame.src.code[h.enter_idx]::Core.EnterNode
            frame.bb_states[Compiler.block_for_inst(frame.cfg, enter.catch_dest)] === nothing || return nothing
            return old(args...)
        end]),
    # these belong to both engines
    :exception_first => Broken(:both, "only the first exception of a `try` or function counts",
        [:update_exc_bestguess! => function (old, args...)
            frame = frameof(args)
            h = Compiler.gethandler(frame)
            return (h === nothing ? frame.exc_bestguess : h.exct) === Union{} ? old(args...) : nothing
        end]),
    :exception_quiet => Broken(:both, "a handler is not visited again when the type of its exception grows",
        [:update_exc_bestguess! => function (old, args...)
            frame = frameof(args)
            h = Compiler.gethandler(frame)
            h === nothing && return old(args...)
            entry = Compiler.handler_entry(frame, h)
            waits = entry in frame.ip
            old(args...)
            reached = (frame.regions === nothing ? frame.bb_states[entry] : frame.regions.entry[frame.regions.source.segment[entry]]) !== nothing
            reached && !waits && delete!(frame.ip, entry)
            return nothing
        end]),
    :result_first => Broken(:both, "only the first `return` counts",
        [:update_bestguess! => (old, args...) -> frameof(args).bestguess === Union{} && old(args...)]),
    :nothrow => Broken(:both, "no builtin throws", [:builtin_nothrow => (old, args...) -> true]),
    :effect_free => Broken(:both, "nothing has an effect",
        [:merge_effects! => (old, interp, frame, x) -> old(interp, frame, Compiler.Effects(x; effect_free=Compiler.ALWAYS_TRUE))]),
    :consistent => Broken(:both, "everything is consistent",
        [:merge_effects! => (old, interp, frame, x) -> old(interp, frame, Compiler.Effects(x; consistent=Compiler.ALWAYS_TRUE))]),
    :terminates => Broken(:both, "each loop ends", [:handle_control_backedge! => (old, args...) -> nothing]),
    :edges => Broken(:both, "no result knows which calls it came from: see `CHANGES`", [:compute_edges! => (old, args...) -> nothing]),
    # the rules are at the start of `Compiler/src/regions/environment.jl`
    :rekey => Broken(:regions, "rule 2: a condition keeps its subject on each edge",
        [:rekey => (old, 𝕃, frame, env, X, feed, typ, more...) -> typ]),
    :rekey_handler => Broken(:regions, "rule 7: a condition keeps its subject on the way into a handler",
        [:rekey => (old, 𝕃, frame, env, X, feed, typ, more...) -> feed === nothing && X <= Int(frame.linfo.def.nargs) + 1 || feed !== nothing ? old(𝕃, frame, env, X, feed, typ, more...) : typ]),
    :crossing => Broken(:regions, "rule 2: all facts leave a region", [:crossing => (old, args...) -> the(Compiler.Environment, args)]),
    :crossing_subject => Broken(:regions, "rule 2: a fact keeps a subject that is behind it", [:staysbefore => (old, fact, X) -> fact.row < X]),
    :joinfacts => Broken(:regions, "a fact stays although one side of a join does not have it", [:joinfacts => (old, 𝕃, a, b) -> a]),
    :readers => Broken(:regions, "rule 6: nobody is a reader but by an operand", [:addreader! => (old, args...) -> nothing]),
    :stash_operands => Broken(:regions, "rule 7: the operands of a `try` do not count",
        [:stashstates => (old, b, args...) -> changenodes((k, x) -> x.row > 0 && kind(b, Int(x.row)) === K_TRY ? joinnode(0, 0) : x, old(b, args...))]),
    :stash_last => Broken(:regions, "rule 7: only the last stash before a row counts",
        [:joinleaves! => (old, x, a, b, more...) -> max(a, b)]),
    :exit_quiet => Broken(:regions, "rule 7: an `exit` that is reached after the row that throws brings nothing", [:openexit! => (old, args...) -> nothing]),
    :exit_first => Broken(:regions, "rule 7: what two `exit`s bring waits for the first one only",
        [:stashflow! => function (old, x, i, from=0)
            s = Compiler.block_for_inst(x.cfg, i)
            was = x.from[s]
            old(x, i, from)
            was == 0 || (x.from[s] = was)
            return nothing
        end]),
    :stash_facts => Broken(:regions, "rule 7: what was known at a `stash` when it was visited first stays",
        [:visitstash! => let seen = IdDict{Any,Any}()
            function (old, interp, frame, row, k)
                env = frame.regions.env
                facts = get!(() -> Dict{Int,Any}(), seen, frame)
                frame.regions.env = Compiler.Environment(get!(facts, row, env.facts), env.rows)
                old(interp, frame, row, k)
                frame.regions.env = env
                return nothing
            end
        end]),
    :news => Broken(:regions, "the outcome of a test is recorded only if it is news; this is less precise, not wrong",
        [:withfact => function (old, env, row, typ)
            known(t) = Compiler.widenconst(ignorelimited(t))
            return known(env.rows.types[row]) <: known(typ) ? env : old(env, row, typ)
        end]),
)
joinnode(a, b) = Compiler.StashNode(0, a, b)
changenodes(change, x) = Compiler.StashStates([change(k, node) for (k, node) in enumerate(x.nodes)], x.at, x.start)

function breakengine!(name::Symbol)
    x = BROKEN[name]
    world = Base.get_world_counter()
    for (fname, new) in x.functions
        f = getglobal(Compiler, fname)
        # in the old world all is as it was, also what the function calls
        old(args...) = Base.invoke_in_world(world, f, args...)
        ms = collect(methods(f, Compiler))
        @assert !isempty(ms)
        for m in ms
            m.isva && error("a method with varargs: ", m)
            types = Base.unwrap_unionall(m.sig).parameters[2:end]
            names = [Symbol(:x, k) for k in eachindex(types)]
            m.sig isa UnionAll && error("a method with parameters: ", m)
            call = Expr(:call, GlobalRef(Compiler, fname), (:($n::$T) for (n, T) in zip(names, types))...)
            Core.eval(Compiler, :($call = $new($old, $(names...))))
        end
        # each method was replaced, and there is none beside them
        @assert length(methods(f, Compiler)) == length(ms)
    end
    return x
end
