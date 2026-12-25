# This file is a part of Julia. License is MIT: https://julialang.org/license

# What optimized code shows about the effects of calling it: `ipo_dataflow_analysis!` for `UnifiedIR`.
#
# Most of it is read off the flags of the rows: a function does not throw if no row of it can. Operations, terminators,
# `param` and `out` rows do nothing of their own, except that an `if` may throw. So their flags do not count, but for that.
#
# The type of a `param` or `out` row may hold only where the value is used, since passes narrow it to what the uses need. Here
# a type is only asked for an operand, to say what the row that uses it does. For that it holds.
#
# `:consistent` is a question about two calls with the same arguments. Both run in step, and each row gives the same value in
# both, until a row that is not consistent. From there, `marked` is what may differ:
# - A row that uses a marked value is marked, and so is a `param` or `out` row that is fed one. If such a row may throw, or if
#   the value is returned, the calls may end differently: not consistent.
# - At an `if` whose condition is marked, the calls may take different ways. They are in step again at the first place where all
#   ways meet: behind an operation, which is the `if` or one around it, or at the start of a region of a loop around it. No row
#   between here and there is visible there (`DESIGN.md` 4.3), and what comes from before the `if` is the same in both. So only
#   the rows that take values there are marked: the `out`s of the operation, or the parameters of the region. That holds if both
#   calls do get there. So no row on the way may throw or return, and the function has to terminate.
#
# That is less than what the iterated dominance frontier has, which also names joins further on. A value gets there only
# through the first one, and is followed from there.

mutable struct OptimizedEffects
    const ir::UnifiedIR.IR
    const terminates::Bool
    const pending::Vector{Int} # rows that have no effect if what they are given does not escape
    consistent::Bool
    effect_free::Bool
    effect_free_if_argmem_only::Bool
    nothrow::Bool
    noub::Bool
    conditional_ub::Bool
    nortcall::Bool
end

"""
    ipo_dataflow_analysis!(interp, opt::OptimizationState, ir::UnifiedIR.IR, result::InferenceResult)::Bool

Improve the effects in `result` by what the optimized body `ir` shows. Were they improved?
"""
function ipo_dataflow_analysis!(interp::AbstractInterpreter, opt::OptimizationState, ir::UnifiedIR.IR, result::InferenceResult)
    effects = result.ipo_effects
    is_ipo_dataflow_analysis_profitable(effects) || return false
    s = OptimizedEffects(ir, effects.terminates, Int[], true, true, false, true, true, false, true)
    readflags!(s) || return false
    s.consistent = !is_consistent(effects) && isconsistent(s)
    if !is_effect_free(effects) && s.effect_free && !isempty(s.pending)
        escapes = ArgumentEscapes(interp, ir)
        stack_analysis_result!(result, EscapeAnalysis.ArgEscapeCache(escapes.state))
        s.effect_free = arelocal!(s, escapes)
    end
    improves = !is_consistent(effects) & s.consistent | !is_effect_free(effects) & s.effect_free |
        !is_nothrow(effects) & s.nothrow | !is_noub(effects) & s.noub | !is_nortcall(effects) & s.nortcall
    improves || return false
    result.ipo_effects = Effects(effects;
        consistent = s.consistent ? ALWAYS_TRUE : effects.consistent,
        effect_free = s.effect_free ? ALWAYS_TRUE :
            s.effect_free_if_argmem_only ? EFFECT_FREE_IF_INACCESSIBLEMEMONLY : effects.effect_free,
        nothrow = s.nothrow | effects.nothrow,
        # inference may know that there is no undefined behavior at all, when the body only shows that there is none without `@inbounds`
        noub = s.noub && !is_noub(effects) ? (s.conditional_ub ? NOUB_IF_NOINBOUNDS : ALWAYS_TRUE) : effects.noub,
        nortcall = s.nortcall | effects.nortcall)
    return true
end

"All but `consistent`, which needs more than one look at each row. `false` if nothing can be said."
function readflags!(s::OptimizedEffects)
    ir = s.ir
    b = ir.body
    hasunordered(b) && return false
    for i in 1:nrows(b)
        k = kind(b, i)
        flag = rowflag(ir, i)
        if k === K_IF
            s.nothrow &= has_flag(flag, IR_FLAG_NOTHROW)
            continue
        elseif k === K_TRY || k === K_EXT || k === K_EXTOP
            return false # not modeled, as `EnterNode`, and operations of packages
        end
        doesnothing(k) && continue
        if has_flag(flag, IR_FLAGS_NEEDS_EA)
            # HACK, as today: escape analysis takes long, so only for code that works with the fields of objects
            if k === K_INVOKE || k === K_NEW || k === K_CALL && calledvalue(ir, i) === setfield!
                push!(s.pending, i)
            else
                s.effect_free = false
            end
        else
            s.effect_free &= has_flag(flag, IR_FLAG_EFFECT_FREE)
        end
        s.nothrow &= has_flag(flag, IR_FLAG_NOTHROW)
        if !has_flag(flag, IR_FLAG_NOUB)
            isinboundscheck(ir, i) ? (s.conditional_ub = true) : (s.noub = false)
        end
        if !has_flag(flag, IR_FLAG_NORTCALL)
            if k === K_CALL || k === K_INVOKE || k === K_FOREIGNCALL || k === K_FOREIGNGLOBAL
                s.nortcall = false
            elseif k === K_INVOKE_MODIFY # not in `iscallstmt`, but the builtin does call this one function
                code = auxvalue(ir.body, i)
                s.nortcall &= isa(code, CodeInstance) && is_nortcall(ipo_effects(code))
            end
        end
    end
    return true
end
"Does a row of this kind only name values, or say where control goes? (An `if` can throw, a `try` is something else.)"
doesnothing(k::Kind) = isbinder(k) || k === K_NOP || k === K_BLOCK || k === K_ANYLOOP || UnifiedIR.isterminator(k)

"What a `call` in row `i` calls, if that is one value, or `nothing`."
calledvalue(ir::UnifiedIR.IR, i::Int) = singleton_type(argextype(operand(ir.body, i, 1), ir))

"Is row `i` a `call` whose last operand, a value of a row, says whether to check the bounds? See `iscall_with_boundscheck`."
function takesboundscheck(ir::UnifiedIR.IR, i::Int)
    b = ir.body
    kind(b, i) === K_CALL || return false
    f = calledvalue(ir, i)
    n = f === memoryrefnew ? 3 :
        f === getfield || f === memoryrefget || f === const_memoryrefget || f === memoryref_isassigned || f === memoryrefunset! ? 4 :
        f === memoryrefset! ? 5 : return false
    noperands(b, i) >= n || return false
    x = operand(b, i, noperands(b, i))
    return isrow(x) && rowtype(ir, rowof(x)) === Bool
end
"The same with a `boundscheck` that is not off: without `@inbounds` there is no undefined behavior."
function isinboundscheck(ir::UnifiedIR.IR, i::Int)
    takesboundscheck(ir, i) || return false
    b = ir.body
    d = rowof(operand(b, i, noperands(b, i)))
    return kind(b, d) === K_BOUNDSCHECK && aux(b, d) != BOUNDSCHECK_OFF
end

##############
# consistent #
##############

"Which operands name a row, as lists."
struct UseLists
    head::Vector{Int32} # row: its first use, 0 if there is none
    next::Vector{Int32} # use: the next one of the same row ...
    row::Vector{Int32}  # ... the row that uses it ...
    place::Vector{Int32} # ... and as which operand
end
function UseLists(b::Body)
    x = UseLists(zeros(Int32, nrows(b)), Int32[], Int32[], Int32[])
    for i in 1:nrows(b)
        xs = operands(b, i)
        for q in 1:length(xs)
            isrow(xs[q]) || continue
            d = rowof(xs[q])
            push!(x.next, x.head[d])
            push!(x.row, i % Int32)
            push!(x.place, q % Int32)
            x.head[d] = length(x.row) % Int32
        end
    end
    return x
end

"A place where ways meet: behind the operation `row` if `region` is 0, otherwise the start of this region of the loop `row`."
struct MeetingPlace
    row::Int
    region::Int
end

struct Marks
    marked::Vector{Bool}
    work::Vector{Int}
    ifs::BitSetBoundedMinPrioritySet # with a marked condition, still to be looked at
    passed::Vector{Bool} # the row stands between an `if` with a marked condition and the place where its ways meet
    places::Vector{MeetingPlace}
end
function mark!(x::Marks, i::Int)
    x.marked[i] && return nothing
    x.marked[i] = true
    push!(x.work, i)
    return nothing
end

function isconsistent(s::OptimizedEffects)
    ir = s.ir
    b = ir.body
    n = nrows(b)
    x = Marks(zeros(Bool, n), Int[], BitSetBoundedMinPrioritySet(n), zeros(Bool, n), MeetingPlace[])
    for i in 1:n
        k = kind(b, i)
        (doesnothing(k) || k === K_IF || has_flag(rowflag(ir, i), IR_FLAG_CONSISTENT)) && continue
        # Throwing is a way to end. TODO: separate :consistent_return and :consistent_termination from :consistent
        has_flag(rowflag(ir, i), IR_FLAG_NOTHROW) || return false
        mark!(x, i)
    end
    isempty(x.work) && return true
    uses = UseLists(b)
    while true
        while !isempty(x.work)
            u = Int(uses.head[pop!(x.work)])
            while u != 0
                usemarked!(s, x, Int(uses.row[u]), Int(uses.place[u])) || return false
                u = Int(uses.next[u])
            end
        end
        isempty(x.ifs) && return true
        # The first one first: its ways often pass the others, and then nothing has to be done for those. In the other order
        # the same rows are passed again for each.
        i = popfirst!(x.ifs)
        # An `if` between another one and its meeting place adds nothing: the ways from it lead there too.
        x.passed[i] || meet!(s, x, i) || return false
    end
end

"Operand `q` of row `i` may differ. `false` if then the function is not consistent."
function usemarked!(s::OptimizedEffects, x::Marks, i::Int, q::Int)
    x.marked[i] && return true
    ir = s.ir
    k = kind(ir.body, i)
    if k === K_RETURN
        return false
    elseif k === K_EXIT || k === K_CONTINUE || k === K_ANYLOOP
        mark!(x, binder(feed(ir.body, i)::Feed, q)) # none of these has an operand that is not a value for a binder
        return true
    elseif q == noperands(ir.body, i) && takesboundscheck(ir, i)
        return true # may differ by what the caller says about `@inbounds`, but not in the value
    end
    has_flag(rowflag(ir, i), IR_FLAG_NOTHROW) || return false
    k === K_IF || (mark!(x, i); return true)
    # TODO: only the ways from here to where they meet have to come to an end.
    s.terminates || return false
    x.marked[i] = true
    push!(x.ifs, i)
    return true
end

"Mark what is fed where all ways from the `if` in row `X` meet. `false` if one of them may throw or return, or if there is no such place."
function meet!(s::OptimizedEffects, x::Marks, X::Int)
    b = s.ir.body
    places = x.places
    empty!(places)
    pass!(s, x, X, X+1:last(extent(b, X))) || return false
    while length(places) > 1
        # From the innermost place on to the next ones. The start of a loop comes before what is behind it.
        j = 1
        for l in 2:length(places)
            (places[l].row > places[j].row || places[l].row == places[j].row && places[l].region != 0) && (j = l)
        end
        p = places[j]
        if p.region == 0
            deleteat!(places, j)
            rest = last(outs(b, p.row))+1:terminator(b, regionof(b, p.row))
            pass!(s, x, first(rest), rest) || return false
        else
            # Some of the ways leave this loop, or go to another of its regions. So any number of rounds can follow here.
            for l in length(places):-1:1
                places[l].row == p.row && places[l].region != 0 && deleteat!(places, l)
            end
            pass!(s, x, p.row, p.row+1:last(extent(b, p.row))) || return false
        end
    end
    for p in places # one, or none if no way comes to an end
        for d in (p.region == 0 ? outs(b, p.row) : params(b, p.region))
            mark!(x, d)
        end
    end
    return true
end

"""
The ways go through the rows `range`. Add the places outside to which they lead: all that belongs to row `from` or a later one is
inside, but for what is behind `from`. `false` if a row may throw, or returns.
"""
function pass!(s::OptimizedEffects, x::Marks, from::Int, range::UnitRange{Int})
    ir = s.ir
    b = ir.body
    for i in range
        x.passed[i] = true
        k = kind(b, i)
        if k === K_RETURN
            return false # TODO: do they all return the same?
        elseif k === K_EXIT || k === K_CONTINUE
            Y = target(b, i)
            p = MeetingPlace(Y, k === K_EXIT ? 0 : targetregion(b, i))
            (Y < from || Y == from && Y < first(range) && k === K_EXIT) || continue
            p in x.places || push!(x.places, p)
        elseif !doesnothing(k)
            # Behind a row that neither throws nor goes on there is `unreachable`. The function terminates, so no call gets there.
            has_flag(rowflag(ir, i), IR_FLAG_NOTHROW) || return false
        end
    end
    return true
end

###############
# effect free #
###############

"""
Which of the rows and arguments do not escape. The analysis of today, on the exported body: all that is asked of it is here,
in the fields and in the call of a row.
"""
struct ArgumentEscapes
    state::EscapeAnalysis.EscapeState
    value::Vector{Any} # row: what stands for it in the exported body
end
function ArgumentEscapes(interp::AbstractInterpreter, ir::UnifiedIR.IR)
    layout = UnifiedIR.layout(ir, true)
    code = export_ircode(ir, layout)
    state = EscapeAnalysis.analyze_escapes(code, length(code.argtypes), optimizer_lattice(interp), get_escape_cache(interp))
    return ArgumentEscapes(state, layout.value)
end
"Does the object of row `d` stay in this function? For an argument: does the function do nothing to let it escape?"
function staysinside(x::ArgumentEscapes, d::Int)
    v = x.value[d]
    isa(v, SSAValue) || isa(v, Argument) || return false
    return EscapeAnalysis.has_no_escape(EscapeAnalysis.ignore_argescape(x.state[v]))
end

"""
Do the rows in `s.pending` get only objects that are made here and stay here, or that cannot change? Then nobody can see what the
rows do to them. If the first thing that is neither is an argument, the best to say is `effect_free_if_argmem_only`: each row
has no effect if it only gets at memory that nobody else sees, so the function has none if that is so of it. What is asked first
decides that, so the order is that of today: row after row, and each operand with all that it is made of before the next one.
"""
function arelocal!(s::OptimizedEffects, escapes::ArgumentEscapes)
    ir = s.ir
    nargs = length(params(ir.body, 1))
    seen = zeros(Bool, nrows(ir.body))
    work = Operand[]
    for i in s.pending
        pushmade!(work, ir.body, i) || return false
        while !isempty(work)
            x = pop!(work)
            is_mutation_free_argtype(argextype(x, ir)) && continue
            isrow(x) || return false
            d = rowof(x)
            stays = staysinside(escapes, d)
            if d <= nargs
                s.effect_free_if_argmem_only = stays
                return false
            end
            stays || return false
            seen[d] && continue
            seen[d] = true
            mayreturnknown(ir.body, d) && return false
            pushmade!(work, ir.body, d) || return false
        end
    end
    return true
end
"""
Is row `i` an `invoke` that may return an object that others know, from a global, say? That the object does not escape here does not say
that it is new. A callee that gets at no memory but its own returns what it made, or what it was given. (Today's analysis does not ask.)
"""
function mayreturnknown(b::Body, i::Int)
    kind(b, i) === K_INVOKE || return false
    code = auxvalue(b, i)
    return !(isa(code, CodeInstance) && is_inaccessiblememonly(ipo_effects(code)))
end
"If row `i` is an `invoke` or a `new`, append its operands, the first one last."
function pushmade!(work::Vector{Operand}, b::Body, i::Int)
    kind(b, i) === K_INVOKE || kind(b, i) === K_NEW || return false
    for q in noperands(b, i):-1:1
        push!(work, operand(b, i, q))
    end
    return true
end
