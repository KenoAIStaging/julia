# This file is a part of Julia. License is MIT: https://julialang.org/license

# Constant evaluation of an optimized callee: `ir_abstract_constant_propagation` on `UnifiedIR`.
#
# All runs share the body. What a run finds out is in columns of its own, made when the first entry changes.
#
# The walk goes through the rows in order, because each row comes after what it uses, except for what a `continue`
# carries. All types that it starts with are right, only not as precise as they could be, and so are all in between:
# it can stop anywhere. Therefore the parameters of a loop take the old types of the values that come back, and the
# loop is walked again if these turned out narrower; `MAX_LOOP_WALKS` bounds that.
#
# A row is evaluated again if an operand has changed since the walk began that it belongs to; joins are evaluated in
# the first walk too.

###################
# the shared body #
###################

"""
    DecodedBody(edge::CodeInstance, mi::MethodInstance, inferred)

The optimized code of `edge` with an index of its joins. Nobody changes it once it is made.

The location `(line, 0, 0)` of a row is a statement of `ir.debuginfo`.

`fed[start[k]:start[k+1]-1]` are the rows that feed the parameters of region `r` for `k = 2r-1`, and the `out` rows of
the operation whose first region is `r` for `k = 2r`. In a body without operations both are empty.
"""
struct DecodedBody
    ir::UnifiedIR.IR
    fed::Vector{Int32}
    start::Vector{Int32}
    spec_info::SpecInfo
end
function DecodedBody(edge::CodeInstance, mi::MethodInstance, @nospecialize(inferred))
    src = isa(inferred, String) ? _uncompressed_ir(edge, inferred) : inferred::CodeInfo
    ir = import_ssa(src, mi)
    isa(mi.def, Method) && dropuntracked!(ir, mi, src.debuginfo)
    fed, start = joinindex(ir.body)
    return DecodedBody(ir, fed, start, SpecInfo(src))
end

joinkey(b::Body, f::Feed) = f.region != 0 ? 2 * f.region - 1 : 2 * first(regions(b, f.target))
function joinindex(b::Body)
    nr = nregions(b)
    nr == 1 && return Int32[], Int32[]
    start = zeros(Int32, 2 * nr + 2)
    for f in feeds(b)
        start[joinkey(b, f)+2] += Int32(1)
    end
    start[1] = start[2] = Int32(1)
    for k in 3:length(start)
        start[k] += start[k-1]
    end
    fed = Vector{Int32}(undef, start[end] - 1)
    # `start[k+1]` is the next free place of `k`; at the end it is where `k + 1` starts
    for f in feeds(b)
        k = joinkey(b, f)
        fed[start[k+1]] = f.row % Int32
        start[k+1] += Int32(1)
    end
    return fed, start
end
rowsfed(d::DecodedBody, k::Int) = Int(d.start[k]), Int(d.start[k+1]) - 1

"""
    decodedbody(interp, edge, mi, inferred)::Union{DecodedBody,Nothing}

From the cache of the interpreter, which lives as long as the inference that it was made for and belongs to one task, so it
needs neither a lock nor a limit. The `CodeInstance` is enough as key: `inferred` can be another object, but holds the same
code. `nothing` if the import refuses the code.
"""
function decodedbody(interp::AbstractInterpreter, edge::CodeInstance, mi::MethodInstance, @nospecialize(inferred))
    cache = get_inference_cache(interp)
    if isa(cache, InferenceCache) # a package may have another one
        d = get(cache.decoded, edge, nothing)
        d === nothing || return d::DecodedBody
    end
    d = try
        DecodedBody(edge, mi, inferred)
    catch e
        isa(e, UnifiedIR.ImportError) || rethrow()
        return nothing
    end
    isa(cache, InferenceCache) && (cache.decoded[edge] = d)
    return d
end

############
# a result #
############

"""
    EvaluatedBody

A `DecodedBody` and what a run found out about it, in place of the `IRCode` of a `SemiConcreteResult`. The inliner reads
it as it is; `semiconcrete_ircode` makes an `IRCode`.

`ir` has the shared `body`, and shares each of the columns `type`, `flag` and `info` in which nothing changed. So it must
not be changed either. A row can have a type `Union{}` although control gets there, see `readsundefined`.

`skip` is empty if nothing is dead. Otherwise `skip[i] != 0` says that the rows `i:skip[i]` do not run. That is an arm that
is not taken, a region of a loop that is not reached, without its parameters, or the rest of a region behind a row that
does not return or an operation that nothing leaves.
"""
struct EvaluatedBody <: AbstractEvaluatedBody
    decoded::DecodedBody
    ir::UnifiedIR.IR
    skip::Vector{Int32}
end

"What `ir_abstract_constant_propagation` returns, and what the result depends on."
struct Evaluation
    body::EvaluatedBody
    rettype::Any
    nothrow::Bool
    noub::Bool
    valid_worlds::WorldRange
    edges::Vector{Any} # without those in the call infos
end

#########
# a run #
#########

# How often the body of one loop is walked again. For `x = (x,)` the type becomes narrower with every walk, without an end,
# and can double its size each time. More than two walks find next to nothing.
const MAX_LOOP_WALKS = 2

# How much deeper the unions in the type of a join may nest than in the shared body (`unioncomplexity`).
const MAX_JOIN_NESTING = 4

mutable struct OpenOperation # an operation that the walk is inside of
    const row::Int
    const last::Int # its last row, `out` rows not included
    outer::Int32    # `since` of the walk around it; -1: not walked again yet
end

mutable struct Evaluator{I<:AbstractInterpreter}
    const interp::I
    const sv::IRInterpretationState{I}
    const decoded::DecodedBody
    type::Vector{Any}
    flag::Vector{UInt32}
    info::Vector{Any}
    skip::Vector{Int32}
    # The number of the walk in which the type of a row changed, or an `out` row lost one of its exits, 0 for never. For a row
    # without a value, such as an `exit`: the walk that found it to be dead.
    const changed::Vector{Int32}
    walk::Int32  # the number of the current walk
    since::Int32 # a row is evaluated again if an operand changed in a walk after this one
    const open::Vector{OpenOperation}
end

"""
    evaluatebody(interp, edge, mi, argtypes, inferred, worlds, parent)::Union{Nothing,Evaluation}

Evaluate the optimized code `inferred` of `edge` with arguments of the types `argtypes`, for a call in `parent`. The
counterpart of `IRInterpretationState(interp, edge, ...)` and `ir_abstract_constant_propagation`. `nothing` if there is no
code, or if the import refuses it.
"""
function evaluatebody(interp::AbstractInterpreter, edge::CodeInstance, mi::MethodInstance, argtypes::Vector{Any},
                      @nospecialize(inferred), worlds::WorldRange, parent::AbsIntState)
    @assert get_ci_mi(edge) === mi "method instance is not synced with code instance"
    isa(inferred, Union{String,CodeInfo}) || return nothing
    d = decodedbody(interp, edge, mi, inferred)
    d === nothing && return nothing
    return evaluatebody(interp, d, mi, argtypes, worlds, parent)
end
function evaluatebody(interp::AbstractInterpreter, d::DecodedBody, mi::MethodInstance, argtypes::Vector{Any},
                      worlds::WorldRange, parent::Union{Nothing,AbsIntState})
    𝕃 = optimizer_lattice(interp)
    argtypes = va_process_argtypes(𝕃, argtypes, UInt(d.spec_info.nargs), d.spec_info.isva, mi)
    sv = callstate(interp, d, mi, worlds)
    parent === nothing || assign_parentchild!(sv, parent)
    ir = d.ir
    r = Evaluator(interp, sv, d, ir.type, ir.flag, ir.info, Int32[], zeros(Int32, nrows(ir.body)),
        Int32(1), Int32(0), OpenOperation[])
    if isa(mi.def, Method)
        for p in 1:length(argtypes)
            t = widenslotwrapper(argtypes[p])
            ⊑(𝕃, ir.type[p], t) || newtype!(r, p, t)
        end
    end
    evaluaterows!(r)
    rt, nothrow, noub = conclude(r)
    if sv.frameid != 0
        callstack = sv.callstack
        @assert callstack[end] === sv && length(callstack) == sv.frameid
        pop!(callstack)
    end
    new = UnifiedIR.IR(ir.body, r.type, r.flag, r.info, ir.columns, ir.sptypes, sv.valid_worlds, ir.edges, ir.debuginfo, ir.meta)
    return Evaluation(EvaluatedBody(d, new, r.skip), rt, nothrow, noub, sv.valid_worlds, sv.edges)
end

# `abstract_call` and what it calls want an `AbsIntState`. This one has an `IRCode` of one statement, which stands for the
# row that is being evaluated: its flags, its call info, and its operands as arguments.
const ONEBLOCK = CFG(BasicBlock[BasicBlock(StmtRange(1, 1))], Int[]) # nobody changes these two
const ONELOCATION = DebugInfoStream(Int32[0, 0, 0])
function callstate(interp::AbstractInterpreter, d::DecodedBody, mi::MethodInstance, worlds::WorldRange)
    stmts = InstructionStream(Any[nothing], Any[Any], CallInfo[NoCallInfo()], ONELOCATION.codelocs, UInt32[IR_FLAG_NULL])
    ir = IRCode(stmts, ONEBLOCK, ONELOCATION, Any[], Expr[], d.ir.sptypes::Vector{VarState}, worlds)
    return IRInterpretationState(interp, d.spec_info, ir, mi, Any[], first(worlds), last(worlds))
end

# columns, copied at the first change

function newtype!(r::Evaluator, i::Int, @nospecialize(t))
    r.type === r.decoded.ir.type && (r.type = copy(r.type))
    r.type[i] = t
    r.changed[i] = r.walk
    return nothing
end
function newflag!(r::Evaluator, i::Int, flag::UInt32)
    r.flag[i] | flag == r.flag[i] && return nothing
    r.flag === r.decoded.ir.flag && (r.flag = copy(r.flag))
    r.flag[i] |= flag
    return nothing
end
function newinfo!(r::Evaluator, i::Int, info::CallInfo)
    if isempty(r.info)
        info === NoCallInfo() && return nothing
        r.info = Vector{Any}(undef, nrows(r.decoded.ir.body))
        fill!(r.info, nothing)
    elseif r.info === r.decoded.ir.info
        r.info = copy(r.info)
    end
    # The walk before this one can have found a type or a flag that is still in use, so the result depends on its calls too.
    old = r.info[i]
    old === nothing || add_edges!(r.sv.edges, old::CallInfo)
    r.info[i] = info === NoCallInfo() ? nothing : info
    return nothing
end

"The type `t` was found for row `i`. Is that news?"
function refinetype!(r::Evaluator, i::Int, @nospecialize(t))
    𝕃 = typeinf_lattice(r.interp)
    ⊑(𝕃, r.type[i], t) && return false
    # If neither contains the other, take the new one and not what they have in common: inference has types that do not
    # contain the value (`Box(typeof(x))` with an abstract `x`), and then that is too narrow. Only a handler keeps the old
    # type: inference looks at which `stash` can be current at a throw, the join does not.
    ishandlerparam(r, i) && !⊑(𝕃, t, r.type[i]) && return false
    newtype!(r, i, t)
    return true
end
function ishandlerparam(r::Evaluator, i::Int) # when it is evaluated, its operation is the innermost open one
    b = r.decoded.ir.body
    return kind(b, i) === K_PARAM && kind(b, r.open[end].row) === K_TRY
end

"The rows `i:j` do not run."
function skiprows!(r::Evaluator, i::Int, j::Int)
    i <= j || return nothing
    b = r.decoded.ir.body
    isempty(r.skip) && (r.skip = zeros(Int32, nrows(b)))
    r.skip[i] == 0 || return nothing
    r.skip[i] = j % Int32
    for k in i:j
        hasvalue(kind(b, k)) || r.changed[k] != 0 || (r.changed[k] = r.walk)
    end
    return nothing
end
# Only for rows without a value that are no operation.
isskipped(r::Evaluator, i::Int) = r.changed[i] != 0
"The first row of region `q` behind its parameters."
firstrow(b::Body, q::Int) = last(params(b, q)) + 1

############
# the walk #
############

function evaluaterows!(r::Evaluator)
    b = r.decoded.ir.body
    n = nrows(b)
    i = 1
    while true
        while !isempty(r.open) && i > r.open[end].last
            i = leaveoperation!(r, b, r.open[end], i)
        end
        i > n && break
        if !isempty(r.skip) && r.skip[i] != 0
            i = Int(r.skip[i]) + 1
            continue
        end
        k = kind(b, i)
        if k === K_PARAM
            q = regionof(b, i)
            q == 1 || joinparams!(r, b, q)
            i = firstrow(b, q)
            continue
        elseif isoperation(k)
            push!(r.open, OpenOperation(i, last(extent(b, i)), Int32(-1)))
            k === K_IF && choosearm!(r, b, i)
        elseif k !== K_OUT && !UnifiedIR.isterminator(k) && evaluaterow!(r, b, i, k)
            skiprows!(r, i + 1, terminator(b, regionof(b, i)))
        end
        i += 1
    end
    return nothing
end

function choosearm!(r::Evaluator, b::Body, i::Int)
    c = maybe_extract_const_bool(operandtype(r, b, operand(b, i, 1)))
    c === nothing && return nothing
    rows = regionrows(b, last(regions(b, i)) - (c ? 0 : 1)) # the arm that is not taken
    return skiprows!(r, first(rows), last(rows))
end

"Every region of the operation `o` was walked, and `i` is the next row. Where does the walk go on?"
function leaveoperation!(r::Evaluator, b::Body, o::OpenOperation, i::Int)
    X = o.row
    rs = regions(b, X)
    if kind(b, X) === K_ANYLOOP && walkagain!(r, b, o, rs)
        return X + 1
    end
    o.outer == -1 || (r.since = o.outer)
    pop!(r.open)
    # the exits
    lo, hi = rowsfed(r.decoded, 2 * first(rs))
    lo > hi && return i # nothing left it before
    lost = news = live = false
    for j in lo:hi
        f = Int(r.decoded.fed[j])
        if isskipped(r, f)
            lost |= r.changed[f] > r.since
        else
            live = true
            news = news || feedsnews(r, b, f)
        end
    end
    if !live
        skiprows!(r, i, terminator(b, regionof(b, X)))
        return i
    end
    ys = outs(b, X)
    (news || lost) && joinfeeds!(r, b, lo, hi, ys)
    # A result that lost an exit is news also if its type is the same: the optimizer puts constants into rows and leaves
    # their types, so what uses the result can be worth another look. As `update_phi!`.
    if lost
        for y in ys
            r.changed[y] = r.walk
        end
    end
    return i + length(ys)
end

"Does row `f` name a row whose type is news for the current walk?"
function namesnews(r::Evaluator, b::Body, f::Int)
    for x in operands(b, f)
        isrow(x) && r.changed[rowof(x)] > r.since && return true
    end
    return false
end
# In the first walk all that an exit or an operation hands over is news, although no operand has changed: the optimizer drops
# arms after inference, and does not look at the types again that inference found with them.
feedsnews(r::Evaluator, b::Body, f::Int) = r.since == 0 || namesnews(r, b, f)

"The rows `to` receive the values of the feeds `lo:hi` that are alive."
function joinfeeds!(r::Evaluator, b::Body, lo::Int, hi::Int, to::UnitRange{Int})
    𝕃 = typeinf_lattice(r.interp)
    refined = false
    state = lo <= hi && kind(b, Int(r.decoded.fed[lo])) === K_TRY ? jointstate(r, b, lo, hi, to) : nothing
    for k in 1:length(to)
        t = Union{}
        if state !== nothing
            t = state[k]
        else
            for j in lo:hi
                i = Int(r.decoded.fed[j])
                isoperation(kind(b, i)) || !isskipped(r, i) || continue
                x = operand(b, i, k)
                x === UNDEF || (t = tmerge(𝕃, t, operandtype(r, b, x)))
            end
        end
        # Inference has widened some joins so that types do not grow without a limit. Do not undo that without a limit,
        # one loop after the other: each level of unions inside of unions can double the time to compare two types.
        n = unioncomplexity(widenconst(t))
        n > MAX_JOIN_NESTING && n > MAX_JOIN_NESTING + unioncomplexity(widenconst(r.decoded.ir.type[to[k]])) && continue
        refined |= refinetype!(r, to[k], t)
    end
    return refined
end

"""
What the `try` and the rows `stash` that feed the handler with the parameters `to` give each of them. Each row names only some, so this goes row by row.
For a loop `joinfeeds!` goes column by column, since a later column has to see the new type of an earlier one.
"""
function jointstate(r::Evaluator, b::Body, lo::Int, hi::Int, to::UnitRange{Int})
    𝕃 = typeinf_lattice(r.interp)
    types = fill!(Vector{Any}(undef, length(to)), Union{})
    for j in lo:hi
        i = Int(r.decoded.fed[j])
        isoperation(kind(b, i)) || !isskipped(r, i) || continue
        f = feed(b, i)::Feed
        for k in 1:f.count
            x = value(b, f, k)
            x === UNDEF && continue
            q = binder(b, f, k) - first(to) + 1
            types[q] = tmerge(𝕃, types[q], operandtype(r, b, x))
        end
    end
    return types
end

"New types for the parameters of region `q`, if there is news about what feeds them. Did one change?"
function joinparams!(r::Evaluator, b::Body, q::Int)
    ps = params(b, q)
    ps = first(ps)+nsupplied(b, q):last(ps)
    isempty(ps) && return false
    lo, hi = rowsfed(r.decoded, 2q - 1)
    for j in lo:hi
        i = Int(r.decoded.fed[j])
        if !isoperation(kind(b, i)) && isskipped(r, i)
            r.changed[i] > r.since || continue
        else
            feedsnews(r, b, i) || continue
        end
        return joinfeeds!(r, b, lo, hi, ps)
    end
    return false
end

"""
All regions of the loop `o` were walked. Is there news for its parameters, so that it has to be walked again?
Then that walk is prepared.
"""
function walkagain!(r::Evaluator, b::Body, o::OpenOperation, rs::UnitRange{Int})
    X = o.row
    # A region that is only reached from regions that are not reached does not run. For a loop with one
    # region there is nothing to ask: the walk came through it.
    length(rs) > 1 && skipunreached!(r, b, rs)
    # The field `changed` of the loop itself counts the walks, also over several rounds of a loop around it.
    r.changed[X] >= MAX_LOOP_WALKS && return false
    r.walk += Int32(1)
    refined = false
    for q in rs
        isregionskipped(r, b, q) || (refined |= joinparams!(r, b, q))
    end
    refined || return false
    r.changed[X] += Int32(1)
    o.outer == -1 && (o.outer = r.since)
    r.since = r.walk - Int32(1)
    return true
end

isregionskipped(r::Evaluator, b::Body, q::Int) = !isempty(r.skip) && r.skip[firstrow(b, q)] == last(regionrows(b, q))

function skipunreached!(r::Evaluator, b::Body, rs::UnitRange{Int})
    reached = fill!(Vector{Bool}(undef, length(rs)), false)
    todo = Int[1]
    reached[1] = true
    while !isempty(todo)
        from = regionrows(b, rs[pop!(todo)])
        for k in 2:length(rs)
            reached[k] && continue
            lo, hi = rowsfed(r.decoded, 2 * rs[k] - 1)
            for j in lo:hi
                i = Int(r.decoded.fed[j])
                if i in from && !isskipped(r, i)
                    reached[k] = true
                    push!(todo, k)
                    break
                end
            end
        end
    end
    for k in 2:length(rs)
        reached[k] || skiprows!(r, firstrow(b, rs[k]), last(regionrows(b, rs[k])))
    end
    return nothing
end

##########
# a row  #
##########

const NOSTATEMENTSTATE = StatementState(nothing, false)

function operandtype(r::Evaluator, b::Body, x::Operand)
    if isrow(x)
        return r.type[rowof(x)]
    elseif isliteral(x)
        return Const(literal(b, x))
    elseif isglobal(x)
        return abstract_eval_special_value(r.interp, literal(b, x), NOSTATEMENTSTATE, r.sv).rt
    end
    return r.sv.sptypes[sparamof(x)].typ
end

function hasconstants(r::Evaluator, b::Body, i::Int)
    xs = operands(b, i)
    for k in 2:length(xs)
        isliteral(xs[k]) || is_const_argtype(operandtype(r, b, xs[k])) || return false
    end
    return true
end

"Evaluate row `i` again if there is reason to. Has it turned out that control does not go on after it?"
function evaluaterow!(r::Evaluator, b::Body, i::Int, k::Kind)
    r.type[i] === Union{} && return false # known before, or what follows is marked already
    # The first time also a row that the optimizer marked, and a call with constants only.
    news = namesnews(r, b, i) || r.since == 0 &&
        (has_flag(r.flag[i], IR_FLAG_REFINED) || k === K_CALL && hasconstants(r, b, i))
    news || return false
    t = reevaluate!(r, b, i, k)
    t === nothing && return false
    refinetype!(r, i, t)
    t === Union{} || return false
    k === K_REFINE && return !readsundefined(r, b, i)
    # Inference said that this row cannot throw, and now it seems to: then a type is wrong, for example that of a part of a
    # value that is not used here. (Or it does not end, which is worth nothing.)
    return !has_flag(r.decoded.ir.flag[i], IR_FLAG_NOTHROW)
end

"""
Does row `i` read a variable that is undefined on every way that is left? (A row that throws has ended its region, so nothing
else makes the type `Union{}`.) That does not say that control ends here: from `ifelse(c, x, y)` the optimizer makes another
one for a part of `x`, also where that part is undefined, and then the result is not used, or is that of `y`.
"""
function readsundefined(r::Evaluator, b::Body, i::Int)
    for x in operands(b, i)
        isrow(x) && r.type[rowof(x)] === Union{} && return true
    end
    return false
end

"The type of row `i`, or `nothing` if there is nothing to learn."
function reevaluate!(r::Evaluator, b::Body, i::Int, k::Kind)
    if k === K_REFINE
        T = widenconst(r.decoded.ir.type[i])
        return tmeet(typeinf_lattice(r.interp), operandtype(r, b, operand(b, i, 1)), T)
    elseif k === K_THROW_UNDEF_IF_NOT
        c = maybe_extract_const_bool(operandtype(r, b, operand(b, i, 1)))
        c === nothing && return nothing
        c && newflag!(r, i, IR_FLAG_NOTHROW)
        return c ? nothing : Union{}
    elseif readsundefined(r, b, i)
        return nothing
    elseif k === K_INVOKE
        t, nothrow, noub = evaluateinvoke!(r, b, i)
        nothrow && newflag!(r, i, IR_FLAG_NOTHROW)
        noub && newflag!(r, i, IR_FLAG_NOUB)
        return t
    elseif k === K_CALL
        argtypes = operandtypes(r, b, i)
        argtypes === nothing && return Union{}
        svecelements!(r, b, i, argtypes)
        beginstatement!(r, i)
        return endstatement!(r, i, abstract_call(r.interp, ArgInfo(nothing, argtypes), NOSTATEMENTSTATE, r.sv))
    elseif k === K_NEW || k === K_SPLATNEW || k === K_FOREIGNCALL || k === K_FOREIGNGLOBAL || k === K_SPARAM ||
           k === K_SPARAM_ISDEFINED || k === K_BOUNDSCHECK
        ex = statement!(r, b, i, k)
        beginstatement!(r, i)
        return endstatement!(r, i, abstract_eval_statement_expr(r.interp, ex, NOSTATEMENTSTATE, r.sv))
    end
    return nothing
end

"The types of the operands of row `i`; `nothing` if one throws, which only a global can."
function operandtypes(r::Evaluator, b::Body, i::Int)
    xs = operands(b, i)
    ts = Vector{Any}(undef, length(xs))
    for j in 1:length(xs)
        t = operandtype(r, b, xs[j])
        t === Union{} && return nothing
        ts[j] = t
    end
    return ts
end

# As `svec_apply_argtypes`: for a call that splats a `Core.svec`, the types of its elements.
function svecelements!(r::Evaluator, b::Body, i::Int, argtypes::Vector{Any})
    singleton_type(argtypes[1]) === Core._apply_iterate || return nothing
    xs = operands(b, i)
    for k in 4:length(xs)
        (isrow(xs[k]) && !isa(argtypes[k], Const)) || continue
        d = rowof(xs[k])
        kind(b, d) === K_CALL && singleton_type(operandtype(r, b, operand(b, d, 1))) === Core.svec || continue
        ts = Any[]
        for q in 2:noperands(b, d)
            push!(ts, operandtype(r, b, operand(b, d, q)))
        end
        argtypes[k] = tuple_tfunc(typeinf_lattice(r.interp), ts)
    end
    return nothing
end

"Row `i` as an `Expr` whose operands are arguments of the state, which gets their types."
function statement!(r::Evaluator, b::Body, i::Int, k::Kind)
    k === K_SPARAM && return Expr(:static_parameter, aux(b, i))
    k === K_SPARAM_ISDEFINED && return Expr(:isdefined, Expr(:static_parameter, aux(b, i)))
    k === K_BOUNDSCHECK && return Expr(:boundscheck)
    argtypes = empty!(r.sv.ir.argtypes)
    for x in operands(b, i)
        push!(argtypes, operandtype(r, b, x))
    end
    j = 0
    if k === K_NEW || k === K_SPLATNEW
        ex = Expr(k === K_NEW ? :new : :splatnew)
    else
        ex, j = fillholes(auxvalue(b, i)::Expr, 0)
    end
    for a in j+1:length(argtypes)
        push!(ex.args, Argument(a))
    end
    return ex
end
function fillholes(ex::Expr, j::Int) # descriptors nest two or three levels deep
    new = Expr(ex.head)
    for a in ex.args
        if a === HOLE
            a = Argument(j += 1)
        elseif isa(a, Expr)
            a, j = fillholes(a, j)
        end
        push!(new.args, a)
    end
    return new, j
end

# The state stands for row `i`, as in `reprocess_instruction!`, while the row is evaluated.
function beginstatement!(r::Evaluator, i::Int)
    stmts = r.sv.ir.stmts
    stmts.flag[1] = r.flag[i]
    stmts.info[1] = NoCallInfo()
    @assert isempty(r.sv.tasks)
    return nothing
end
"Run what was begun for row `i` to its end. Returns the type."
function endstatement!(r::Evaluator, i::Int, result::Union{Future{CallMeta},Future{RTEffects}})
    interp, sv = r.interp, r.sv
    reverse!(sv.tasks)
    while true
        if length(sv.callstack) > sv.frameid
            typeinf(interp, sv.callstack[sv.frameid+1])
        elseif !doworkloop(interp, sv)
            break
        end
    end
    @assert length(sv.callstack) == sv.frameid && isempty(sv.tasks)
    (; rt, effects) = result[]
    @assert !isa(rt, LimitedAccuracy)
    newflag!(r, i, flags_for_effects(effects))
    newinfo!(r, i, sv.ir.stmts.info[1])
    return rt
end

"As `abstract_eval_invoke_inst` and `concrete_eval_invoke`: the type or `nothing`, and whether the call has `nothrow` and `noub`."
function evaluateinvoke!(r::Evaluator, b::Body, i::Int)
    interp, sv = r.interp, r.sv
    world = get_inference_world(interp)
    code = auxvalue(b, i)
    if isa(code, MethodInstance)
        code = get(code_cache(interp), code, nothing)
        code === nothing && return nothing, false, false
    end
    code = code::CodeInstance
    update_valid_age!(sv, world, proof_worlds(code))
    add_inference_proof!(sv.edges, code)
    argtypes = operandtypes(r, b, i)
    argtypes === nothing && return Union{}, false, false
    concrete = concrete_eval_code(interp, code, argtypes, sv)
    if concrete !== nothing
        rt, (nothrow, noub) = concrete
        return rt, nothrow, noub
    end
    effects = decode_effects(code.ipo_purity_bits)
    mi = get_ci_mi(code)
    if !is_constprop_edge_recursed(mi, sv)
        x = evaluatebody(interp, code, mi, argtypes, ci_get_source(interp, code),
            WorldRange(code.min_world, code.max_world), sv)
        if x !== nothing
            update_valid_age!(sv, world, x.valid_worlds)
            proof = LocalInferenceProof(x.valid_worlds, Core.svec(addedges!(Any[], x)...))
            add_inference_proof!(sv.edges, proof)
            return x.rettype, x.nothrow, x.noub
        end
    end
    return nothing, is_nothrow(effects), is_noub(effects)
end

"Add what the result `x` depends on."
function addedges!(edges::Vector{Any}, x::Evaluation)
    for info in x.body.ir.info
        info === nothing || add_edges!(edges, info::CallInfo)
    end
    return append!(edges, x.edges)
end

##############
# the result #
##############

"The return type, and whether all rows that run have `nothrow` and `noub`."
function conclude(r::Evaluator)
    b = r.decoded.ir.body
    𝕃 = typeinf_lattice(r.interp)
    rt = Union{}
    nothrow = noub = true
    i = 1
    while i <= nrows(b)
        if !isempty(r.skip) && r.skip[i] != 0
            i = Int(r.skip[i]) + 1
            continue
        end
        k = kind(b, i)
        if k === K_RETURN
            rt = tmerge(𝕃, rt, operandtype(r, b, operand(b, i, 1)))
        elseif k === K_IF
            nothrow = nothrow && ⊑(𝕃, operandtype(r, b, operand(b, i, 1)), Bool)
        elseif k === K_THROW_UNDEF_IF_NOT
            nothrow &= has_flag(r.flag[i], IR_FLAG_NOTHROW)
        elseif !(UnifiedIR.isterminator(k) || isoperation(k) || isbinder(k) || k === K_STASH || k === K_NOP || k === K_REFINE)
            flag = r.flag[i]
            # An unused row that may go does nothing.
            if !has_flag(flag, IR_FLAG_UNUSED | IR_FLAGS_REMOVABLE)
                nothrow &= has_flag(flag, IR_FLAG_NOTHROW)
                noub &= has_flag(flag, IR_FLAG_NOUB)
            end
        end
        i += 1
    end
    return maybe_singleton_const(rt), nothrow, noub
end

"""
What `semi_concrete_eval_call` makes of an evaluation: `result` is the call without the knowledge about its arguments.
Without `regions` the body is an `IRCode`: a package reads it there, or is asked by its `src_inlining_policy`.
"""
function evaluated_call_result(result::MethodCallResult, edge::CodeInstance, proof::InferenceProof, x::Evaluation, regions::Bool)
    rt = x.rettype
    @assert !isa(rt, Union{Conditional,MustAlias})
    # as there: `const_prop_call` can do better, since it finds a `Conditional`
    isa(rt, Type) && hasintersect(rt, Bool) && return nothing
    effects = result.effects
    x.nothrow && (effects = Effects(effects; nothrow=true))
    x.noub && (effects = Effects(effects; noub=ALWAYS_TRUE))
    exct = refine_exception_type(result.exct, effects)
    edges = Any[]
    add_inference_proof!(edges, proof, edge)
    addedges!(edges, x)
    proof = LocalInferenceProof(x.valid_worlds, Core.svec(edges...))
    semiconcrete = SemiConcreteResult(edge, x.body, effects, x.body.decoded.spec_info; proof)
    if !regions
        try
            semiconcrete = SemiConcreteResult(edge, semiconcrete_ircode(semiconcrete), effects, semiconcrete.spec_info; proof)
        catch e
            countrefused(e) || rethrow()
            return nothing
        end
    end
    return ConstCallResult(rt, exct, semiconcrete, effects)
end

###############
# its readers #
###############

"""
    planactions(x::EvaluatedBody)::Vector{UInt8}

What a walk over the body has to do for the result, as in a `Plan`: leave out what does not run, and put the arm that is
taken in the place of an `if`. A row that has become a constant and may go is marked with `CALLBACK`, see `constantrow!`.
"""
function planactions(x::EvaluatedBody)
    ir, skip = x.ir, x.skip
    shared = x.decoded.ir.type
    types = ir.type
    b = ir.body
    action = UnifiedIR.NOACTIONS
    if !isempty(skip)
        action = zeros(UInt8, nrows(b))
        i = 1
        while i <= nrows(b)
            j = Int(skip[i])
            if j == 0
                i += 1
                continue
            end
            q = regionof(b, i)
            if i == first(regionrows(b, q)) && kind(b, owner(b, q)) === K_IF
                X = owner(b, q)
                action[X] = q == first(regions(b, X)) ? UnifiedIR.PUT2 : UnifiedIR.PUT1
            end
            for k in i:j
                action[k] = UnifiedIR.DROP
            end
            i = j + 1
        end
    end
    if types !== shared
        for i in 1:nrows(b)
            T = types[i]
            (isa(T, Const) && T !== shared[i]) || continue
            k = kind(b, i)
            hasvalue(k) && !isbinder(k) && has_flag(ir.flag[i], IR_FLAGS_REMOVABLE) && is_inlineable_constant(T.val) || continue
            isempty(action) && (action = zeros(UInt8, nrows(b)))
            action[i] === UnifiedIR.COPY && (action[i] = UnifiedIR.CALLBACK)
        end
    end
    return action
end
"In the walk over an `EvaluatedBody`: row `i`, which `planactions` marked, is a constant."
constantrow!(x::Rewrite, i::Int) = replacewith!(x, literalval!(x.b, (rowtype(x.old, i)::Const).val))

"The result as a body of its own."
function ownbody(x::EvaluatedBody)
    p = Plan(x.ir)
    p.action = planactions(x)
    return isempty(p.action) ? copy(x.ir) : first(rebuild(constantrow!, p))
end

"""
    semiconcrete_ircode(result::SemiConcreteResult)::IRCode

The body of the callee with what is known in this call, for the inliner on `IRCode` and for packages. A new one if the result comes
from `evaluatebody`, whose bodies are shared.
"""
function semiconcrete_ircode(result::SemiConcreteResult)
    x = result.ir
    isa(x, IRCode) && return x
    x = x::EvaluatedBody
    ir = export_ircode(ownbody(x))
    ir.debuginfo.def = get_ci_mi(result.edge)
    return ir
end
