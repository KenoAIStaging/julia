# This file is a part of Julia. License is MIT: https://julialang.org/license

# From the code of a method to a `Source`, which all frames of the method share.

using .UnifiedIR: Body, Feed, K_ANYLOOP, K_BLOCK, K_CONTINUE, K_EXIT, K_EXPR, K_EXT, K_EXTOP, K_GETGLOBAL, K_IF, K_INVOKE,
    K_INVOKE_MODIFY, K_LOOPINFO, K_NOP, K_REFINE, K_RETURN, K_SETGLOBAL, K_STASH, K_TRY, K_UNREACHABLE, Kind, aux,
    auxvalue, columnof, feed, isbinder, isoperation, kind, lastrow, location, nregions, nrows, operand, operands, owner,
    regionof, regionrows, regions, target, targetregion, uses

"""
    Source(src::CodeInfo, variables::Bool=false)::Source

Import lowered code. `src` is not changed, but the `Source` shares its constants and settings, and with `variables` it keeps `src` itself.
Throws an `ImportError` for code that the engine does not take: see `isaccepted`.
"""
function Source(src::CodeInfo, variables::Bool=false)
    nargs = Int(src.nargs)
    argtypes = Vector{Any}(undef, nargs)
    fill!(argtypes, Any)
    trace = variables ? UnifiedIR.Trace(length(src.code)) : nothing
    ir = UnifiedIR.import_slots(src, argtypes, nothing, trace)
    isaccepted(ir) || throw(UnifiedIR.ImportError("a row that inference on `UnifiedIR` does not take"))
    b = ir.body
    statementflags!(ir, src)
    cfg = segments(b)
    trys, handler_at = findhandlers(b)
    stashes = isempty(trys) ? NOSTASHES : stashstates(b, cfg, trys, handler_at)
    uses = rowuses(b)
    needed = lastneeds(b, uses, nargs)
    turn, segment = visitorder(b, cfg)
    return Source(ir, rowcode(ir, src, nargs), cfg, uses, assignedcalls(b, src), needed, longerneeds(uses, needed), trys, handler_at, stashes,
        turn, segment, trace === nothing ? nothing : Variables(src, trace))
end

"""
    isaccepted(ir::UnifiedIR.IR)::Bool

Can the engine infer this body? It refuses only what no lowering makes: unordered regions, operations of packages, a `try`
without handler, a row that only inference or the optimizer makes, `the_exception` outside of a handler.
"""
function isaccepted(ir::UnifiedIR.IR)
    b = ir.body
    UnifiedIR.hasunordered(b) && return false
    for i in 1:nrows(b)
        k = kind(b, i)
        if k === K_SETGLOBAL || k === K_REFINE || k === K_INVOKE || k === K_INVOKE_MODIFY || k === K_EXT || k === K_EXTOP
            return false
        elseif k === K_TRY
            length(regions(b, i)) == 2 || return false
        elseif k === K_EXPR
            (auxvalue(b, i)::Expr).head === :the_exception && return false
        end
    end
    return true
end

"""
Give each row the flags of the statement that it was made for. The import does that where a row *is* the statement. But
what a user says of a statement, like `@assume_effects :nothrow`, also counts for the loads and checks in its
arguments, which are rows of their own here, and what is said of a jump, like `:terminates_locally`, is needed at the `continue`.
"""
function statementflags!(ir::UnifiedIR.IR, src::CodeInfo)
    b = ir.body
    for i in 1:nrows(b)
        k = kind(b, i)
        (isbinder(k) || k === K_STASH) && continue
        s = Int(location(b, i)[1])
        s == 0 && continue
        if k === K_EXIT || k === K_CONTINUE
            # An edge can also be the end of a block without a jump. Then the flags are about something else.
            x = src.code[s]
            isa(x, GotoNode) || isa(x, GotoIfNot) || continue
        end
        ir.flag[i] |= src.ssaflags[s]
    end
    return nothing
end

"""
    segments(b::UnifiedIR.Body)::CFG

The segments in the shape of a `CFG`. A segment starts with the parameters of a region or the `out` rows after an
operation, and ends with the next operation or terminator, so each row is in one of them and their order is that of
the rows. The successors: of an operation its first region, of an `if` both arms (then, else), of a `try` its body and its
handler, as an `EnterNode` has; of an `exit` what follows the operation; of a `continue` the region.
"""
function segments(b::Body)
    n = nrows(b)
    # The rows of a region end where those of the next one, or what follows the operation, begin. So no
    # row has to be looked at.
    segment = zeros(Int32, n + 1)
    for r in 1:nregions(b)
        rows = regionrows(b, r)
        segment[first(rows)] = segment[last(rows)+1] = 1
    end
    nsegments = 0
    for i in 1:n
        nsegments += Int(segment[i])
        segment[i] = nsegments % Int32
    end
    blocks = Vector{BasicBlock}(undef, nsegments)
    index = Vector{Int}(undef, nsegments - 1)
    start = 1
    for i in 1:n
        if i == n || segment[i+1] != segment[i]
            blocks[segment[i]] = BasicBlock(StmtRange(start, i))
            i == n || (index[segment[i]] = i + 1)
            start = i + 1
        end
    end
    push!(blocks[1].preds, 0) # as `compute_basic_blocks` does
    for s in 1:nsegments
        i = last(blocks[s].stmts)
        k = kind(b, i)
        if k === K_EXIT
            segmentedge!(blocks, s, Int(segment[lastrow(b, target(b, i))+1]))
        elseif k === K_CONTINUE
            segmentedge!(blocks, s, Int(segment[first(regionrows(b, targetregion(b, i)))]))
        elseif isoperation(k)
            rs = regions(b, i)
            segmentedge!(blocks, s, s + 1)
            if k === K_IF || k === K_TRY
                t = Int(segment[first(regionrows(b, last(rs)))])
                k === K_TRY && push!(blocks[t].preds, 0)
                segmentedge!(blocks, s, t)
            end
        end
    end
    return CFG(blocks, index)
end

"""
    visitorder(b::UnifiedIR.Body, cfg::CFG)

In which order inference visits the segments that wait: that of their statements in the lowered code, not that of their rows. What follows a
`block` stands behind all that is nested in it, so in

    f(x) = ((x == 0 || p(x)) && return 1; g(f(x - 1)))

the last row is that of the first `return`. A call of a frame that has not returned anything yet has the type `Union{}`, and some of what
follows from that stays, as in the type of `f.(xs)`. Programs mostly have the case that ends a recursion first, and inference on
lowered code goes by that, too. The result: for each segment its turn, and for each turn the segment. The first segment has the first turn.
"""
function visitorder(b::Body, cfg::CFG)
    n = length(cfg.blocks)
    statements = Vector{Int32}(undef, n)
    statements[1] = 0 # inference starts there, wherever its statement is
    ordered = true
    statement = final = Int32(0)
    for s in 2:n
        at = location(b, first(cfg.blocks[s].stmts))[1]
        if at != 0 # or it was made for no statement, and goes with what is before it
            ordered &= at >= statement
            statement = at
            final = max(final, at)
        end
        statements[s] = statement
    end
    if ordered
        for s in 1:n
            statements[s] = s
        end
        return statements, statements
    end
    # For each statement, or none, a list of its segments
    heads = zeros(Int32, final + 1)
    next = Vector{Int32}(undef, n)
    for s in n:-1:1
        k = statements[s] + 1
        next[s] = heads[k]
        heads[k] = s
    end
    turn, segment = statements, Vector{Int32}(undef, n)
    t = 0
    for s in heads
        while s != 0
            t += 1
            segment[t] = s
            turn[s] = t
            s = next[s]
        end
    end
    return turn, segment
end

function segmentedge!(blocks::Vector{BasicBlock}, from::Int, to::Int)
    push!(blocks[from].succs, to)
    push!(blocks[to].preds, from)
    return nothing
end

"The `CodeInfo` of a `Source`: all that is not about statements is that of `src`."
function rowcode(ir::UnifiedIR.IR, src::CodeInfo, nargs::Int)
    b = ir.body
    n = nrows(b)
    # The functions of the export that make an `Expr` for a row ask this what stands for its operands.
    x = UnifiedIR.Layout(ir, false)
    for i in 1:n
        x.value[i] = i <= nargs ? SlotNumber(i) : SSAValue(i)
    end
    code = Vector{Any}(undef, n)
    locs = Vector{Int32}(undef, 3n)
    for i in 1:n
        code[i] = rowstatement(x, i)
        locs[3i-2], locs[3i-1], locs[3i] = location(b, i)
    end
    new = ccall(:jl_copy_code_info, Ref{CodeInfo}, (Any,), src)
    new.parent = nothing # that of a frame is its own
    new.code = code
    new.ssaflags = ir.flag
    new.ssavaluetypes = n
    new.slotnames = src.slotnames[1:nargs]
    new.slotflags = src.slotflags[1:nargs]
    new.debuginfo = UnifiedIR.debuginfo(ir.debuginfo, src.debuginfo, locs, n)
    return new
end

"""
    rowstatement(x::UnifiedIR.Layout, i::Int)

What `abstract_eval_basic_statement` and the overloads of `abstract_call` see for row `i`: the statement that lowered
code has, with `SlotNumber(k)` for argument `k` and `SSAValue(j)` for any other row `j`, as `x.value` has them. Rows with
regions and terminators are for readers only: the engine looks at their kind. They are `GotoIfNot(x, first row of the other arm)`,
`EnterNode(first row of the handler, scope)` (`update_exc_bestguess!` looks at it), `ReturnNode`, and `nothing`.
"""
function rowstatement(x::UnifiedIR.Layout, i::Int)
    b = x.ir.body
    k = kind(b, i)
    head = UnifiedIR.HEADS[k.id]
    if head !== nothing
        stmt = UnifiedIR.expr(x, i, head, UnifiedIR.auxkind(k) === UnifiedIR.AUX_LITERAL)
        k === UnifiedIR.K_CALL && UnifiedIR.quoteorder!(stmt.args, 1)
        return stmt
    elseif k === K_GETGLOBAL || k === K_LOOPINFO
        return auxvalue(b, i)
    elseif k === K_IF
        return GotoIfNot(UnifiedIR.argument(x, operand(b, i, 1)), first(regionrows(b, last(regions(b, i)))))
    elseif k === K_TRY
        handler = first(regionrows(b, last(regions(b, i))))
        scope = operand(b, i, 1)
        return scope === UnifiedIR.UNDEF ? EnterNode(handler) : EnterNode(handler, UnifiedIR.argument(x, scope))
    elseif k === K_RETURN
        return ReturnNode(UnifiedIR.argument(x, operand(b, i, 1)))
    elseif k === K_UNREACHABLE
        return ReturnNode()
    elseif k === UnifiedIR.K_FOREIGNCALL || k === UnifiedIR.K_FOREIGNGLOBAL || k === UnifiedIR.K_CFUNCTION || k === K_EXPR
        return UnifiedIR.filled(x, i)
    elseif k === UnifiedIR.K_SPARAM
        return Expr(:static_parameter, aux(b, i))
    elseif k === UnifiedIR.K_SPARAM_ISDEFINED
        return Expr(:isdefined, Expr(:static_parameter, aux(b, i)))
    elseif k === UnifiedIR.K_BOUNDSCHECK
        a = aux(b, i)
        return a == UnifiedIR.BOUNDSCHECK_INHERITED ? Expr(:boundscheck) : Expr(:boundscheck, a == UnifiedIR.BOUNDSCHECK_ON)
    end
    return nothing
end

"""
    rowuses(b::UnifiedIR.Body)::SSAUses

For each row the rows that name it as an operand, in order, the values of an `exit`, `continue`, `stash`, `try` or `loop`
included.
"""
function rowuses(b::Body)
    n = nrows(b)
    offsets = zeros(Int, n + 1)
    for i in 1:n, d in uses(b, i)
        offsets[d] += 1
    end
    # First where the uses of the row after it start; filling in from the last one turns that into their own start.
    start = 1
    for d in 1:n
        start += offsets[d]
        offsets[d] = start
    end
    offsets[n+1] = start
    data = Vector{Int}(undef, start - 1)
    for i in n:-1:1, d in uses(b, i)
        offsets[d] -= 1
        data[offsets[d]] = i
    end
    return SSAUses(offsets, data)
end

"For each row, whether it is a call whose value a variable gets: see `isassignedrow`."
function assignedcalls(b::Body, src::CodeInfo)
    assigned = zeros(Bool, nrows(b))
    for i in 1:nrows(b)
        kind(b, i) === UnifiedIR.K_CALL || continue
        s = Int(location(b, i)[1])
        assigned[i] = s != 0 && isexpr(src.code[s], :(=))
    end
    return assigned
end

"""
    lastneeds(b::UnifiedIR.Body, uses::SSAUses, nargs::Int)::Vector{Int32}

For each row the last one where its value can still be needed: its last user, or the end of the outermost loop that has this user but not the
row, since the user comes again in the next round. 0 if there is no user. A `return` needs all arguments: `update_bestguess!` looks at
what is known about them.
"""
function lastneeds(b::Body, uses::SSAUses, nargs::Int)
    around = zeros(Int32, nregions(b)) # the innermost loop around a region, or 0
    for r in 2:nregions(b)
        X = owner(b, r)
        around[r] = kind(b, X) === K_ANYLOOP ? X % Int32 : around[UnifiedIR.parent(b, r)]
    end
    needed = zeros(Int32, nrows(b))
    for i in 1:nrows(b)
        if i <= nargs
            needed[i] = typemax(Int32)
            continue
        end
        users = uses[i]
        isempty(users) && continue
        user = last(users)
        X = Int(around[regionof(b, user)])
        outermost = 0
        while X > i
            outermost = X
            X = Int(around[regionof(b, X)])
        end
        needed[i] = (outermost == 0 ? user : lastrow(b, outermost)) % Int32
    end
    return needed
end

"""
    longerneeds(uses::SSAUses, needed::Vector{Int32})::Vector{Int32}

For each entry `k` of `uses.data` the last one before it whose row is `needed` for longer, or 0. Whoever looks for the users that are needed
at some place steps over all that lies between if the row of `k` is not.
"""
function longerneeds(uses::SSAUses, needed::Vector{Int32})
    data = uses.data
    longer = Vector{Int32}(undef, length(data))
    start = 1
    for i in 1:length(needed)
        final = uses.offsets[i+1] - 1
        for k in start:final
            j = k - 1
            while j >= start && needed[data[j]] <= needed[data[k]]
                j = Int(longer[j])
            end
            longer[k] = (j < start ? 0 : j) % Int32
        end
        start = final + 1
    end
    return longer
end

# Exceptions

const NOTRYS = Int[]
const NOHANDLERS = Tuple{Int,Int}[]
"""
The `try`s, and for each row the numbers of the innermost `try` in whose body it stands and of the innermost one in whose
handler it stands: see `HandlerInfo`. Both are empty if there is no `try`.
"""
function findhandlers(b::Body)
    trys = NOTRYS
    for r in 2:nregions(b)
        T = owner(b, r)
        kind(b, T) === K_TRY && regionof(b, T + 1) == r || continue
        trys === NOTRYS && (trys = Int[])
        push!(trys, T)
    end
    trys === NOTRYS && return NOTRYS, NOHANDLERS
    # Regions are numbered in the order of their first rows, so `trys` is in order, and a region comes after the one around it.
    around = Vector{Tuple{Int,Int}}(undef, nregions(b))
    around[1] = (0, 0)
    j = 0
    for r in 2:nregions(b)
        T = owner(b, r)
        body, handler = around[UnifiedIR.parent(b, r)]
        if kind(b, T) === K_TRY
            if regionof(b, T + 1) == r
                j += 1
                around[r] = (j, handler)
            else
                around[r] = (body, numberoftry(trys, T))
            end
        else
            around[r] = (body, handler)
        end
    end
    handler_at = Vector{Tuple{Int,Int}}(undef, nrows(b))
    for i in 1:nrows(b)
        handler_at[i] = around[regionof(b, i)]
    end
    return trys, handler_at
end
"The number of the `try` in row `T`: its index in `trys`, which are sorted."
function numberoftry(trys::Vector{Int}, T::Int)
    lo, hi = 1, length(trys)
    while lo < hi
        m = (lo + hi) >>> 1
        trys[m] < T ? (lo = m + 1) : (hi = m)
    end
    return lo
end

const NOSTASHES = StashStates(StashNode[], Int32[], Int32[])

"""
    stashstates(b::UnifiedIR.Body, cfg::CFG, trys, handler_at)::StashStates

The part of rule 7 in environment.jl that needs no types. At each place there is for each `try` around it a tree of what its handler can get from
there. A `stash` puts its values in, which makes new nodes on the way to them and leaves all others as they are. Where control comes
together, trees are joined, and only where they differ. At the start of a region of a loop there is a join from the beginning for each
column that a `stash` in the loop sets, and each `continue` adds to it what it brings, so one walk in the order of the rows is enough.
Where a row can throw, what is known for the `try`s around the innermost one goes to the start of its handler. The row that is a `stash`
cannot throw.
"""
function stashstates(b::Body, cfg::CFG, trys::Vector{Int}, handler_at::Vector{Tuple{Int,Int}})
    x = StashWalk(b, cfg, trys, handler_at)
    for s in 1:length(cfg.blocks)
        x.entry[s] === nothing || stashwalk!(x, s)
    end
    return x.states
end

"The join at the start of a region of a loop, for column `column` of the `depth`-th `try` around it"
struct StashHeader
    depth::Int
    column::Int
    node::Int32
end

struct StashWalk
    body::Body
    cfg::CFG
    trys::Vector{Int}
    handler_at::Vector{Tuple{Int,Int}}
    stashes::Vector{Int}    # the rows
    depth::Vector{Int}      # for each `try`, how many there are around its body, with itself
    height::Vector{Int}     # of its trees: they have a place for each column, those that are not needed stay empty
    entry::Vector{Union{Nothing,Vector{Int32}}} # the trees where a segment starts, one for each `try` around it, the innermost one last
    from::Vector{Int}       # the `exit` that brought them, if no other one has yet, or 0
    headers::Vector{Union{Nothing,Vector{StashHeader}}} # for a segment that is the start of a region of a loop
    now::Vector{Int32}      # the trees for the current row
    around::Vector{Int}     # which `try`s these are
    states::StashStates
end
function StashWalk(b::Body, cfg::CFG, trys::Vector{Int}, handler_at::Vector{Tuple{Int,Int}})
    depth = Vector{Int}(undef, length(trys))
    height = zeros(Int, length(trys))
    for j in 1:length(trys)
        outer = handler_at[trys[j]][1]
        depth[j] = outer == 0 ? 1 : depth[outer] + 1
        count = (feed(b, trys[j])::Feed).count
        while 1 << height[j] < count
            height[j] += 1
        end
    end
    stashes = Int[]
    for i in 1:nrows(b)
        kind(b, i) === K_STASH && push!(stashes, i)
    end
    entry = Vector{Union{Nothing,Vector{Int32}}}(undef, length(cfg.blocks))
    fill!(entry, nothing)
    entry[1] = Int32[]
    headers = Vector{Union{Nothing,Vector{StashHeader}}}(undef, length(cfg.blocks))
    fill!(headers, nothing)
    states = StashStates(StashNode[], zeros(Int32, nrows(b)), zeros(Int32, length(trys)))
    return StashWalk(b, cfg, trys, handler_at, stashes, depth, height, entry, zeros(Int, length(cfg.blocks)), headers, Int32[], Int[], states)
end

function stashwalk!(x::StashWalk, s::Int)
    b, now, at = x.body, x.now, x.states.at
    rows = x.cfg.blocks[s].stmts
    append!(empty!(now), x.entry[s]::Vector{Int32})
    n = length(now)
    resize!(x.around, n)
    innermost = j = x.handler_at[first(rows)][1]
    for d in n:-1:1
        x.around[d] = j
        j = x.handler_at[x.trys[j]][1]
    end
    thrown = false # does the handler have what is known now for the `try`s around it?
    for i in rows
        k = kind(b, i)
        if k === K_STASH
            j = numberoftry(x.trys, target(b, i))
            d = x.depth[j]
            at[i] = node = stashvalues!(x, i)
            final = length(x.states.nodes)
            while 0 < node <= final
                now[d] = settree!(x, now[d], x.height[j], Int(x.states.nodes[node].b) - 1, node)
                node += Int32(1)
            end
            d < n && (thrown = false)
            continue
        elseif innermost != 0 && maythrow(k)
            at[i] = now[n]
            thrown || stashflow!(x, first(regionrows(b, last(regions(b, x.trys[innermost])))))
            thrown = true
        end
        if k === K_EXIT
            stashflow!(x, lastrow(b, target(b, i)) + 1, i)
        elseif k === K_CONTINUE
            stashcontinue!(x, first(regionrows(b, targetregion(b, i))))
        elseif k === K_ANYLOOP
            stashloop!(x, i)
            stashcontinue!(x, i + 1)
        elseif k === K_TRY
            # Its handler is only reached by what is thrown in its body.
            j = x.handler_at[i+1][1]
            x.states.start[j] = node = stashvalues!(x, i)
            push!(now, fulltree!(x, node, x.height[j], length(x.states.nodes) % Int32))
            stashflow!(x, i + 1)
        elseif isoperation(k)
            stashflow!(x, i + 1)
            k === K_IF && stashflow!(x, first(regionrows(b, last(regions(b, i)))))
        end
    end
    return nothing
end

"Types are not known here, so this is every kind but those that do nothing by themselves."
maythrow(k::Kind) = !(isbinder(k) || k === K_STASH || k === K_EXIT || k === K_CONTINUE || k === K_BLOCK || k === K_ANYLOOP ||
    k === K_UNREACHABLE || k === K_NOP)

stashnode!(x::StashWalk, row::Int, a::Integer, b::Integer) =
    (push!(x.states.nodes, StashNode(row % Int32, a % Int32, b % Int32)); length(x.states.nodes) % Int32)

"A node for each value of row `i`, a `stash` or `try`. Returns the first one, or 0."
function stashvalues!(x::StashWalk, i::Int)
    f = feed(x.body, i)::Feed
    node = length(x.states.nodes) + 1
    for k in 1:f.count
        stashnode!(x, i, k, columnof(x.body, f, k))
    end
    return (f.count == 0 ? 0 : node) % Int32
end

"The tree of the nodes from `node` to `last`, one for each column."
function fulltree!(x::StashWalk, node::Int32, height::Int, last::Int32)
    (node == 0 || node > last) && return Int32(0)
    height == 0 && return node
    a = fulltree!(x, node, height - 1, last)
    b = fulltree!(x, node + (Int32(1) << (height - 1)), height - 1, last)
    return stashnode!(x, 0, a, b)
end

"The tree with `leaf` in place `k`, counted from 0."
function settree!(x::StashWalk, tree::Int32, height::Int, k::Int, leaf::Int32)
    height == 0 && return leaf
    (; a, b) = x.states.nodes[tree]
    height -= 1
    if k >> height & 1 == 0
        a = settree!(x, a, height, k, leaf)
    else
        b = settree!(x, b, height, k, leaf)
    end
    return stashnode!(x, 0, a, b)
end

function treeleaf(x::StashWalk, tree::Int32, height::Int, k::Int)
    while height > 0
        height -= 1
        node = x.states.nodes[tree]
        tree = k >> height & 1 == 0 ? node.a : node.b
    end
    return tree
end

"What both say. It is `old` itself if `new` adds nothing. `new` comes with the `exit` in row `to` and `old` only with that in `from`, if they are not 0."
function jointrees!(x::StashWalk, old::Int32, new::Int32, height::Int, from::Int, to::Int)
    old == new && return old
    height == 0 && return joinleaves!(x, old, new, from, to)
    p, q = x.states.nodes[old], x.states.nodes[new]
    a = jointrees!(x, p.a, q.a, height - 1, from, to)
    b = jointrees!(x, p.b, q.b, height - 1, from, to)
    return a == p.a && b == p.b ? old : stashnode!(x, 0, a, b)
end

function joinleaves!(x::StashWalk, old::Int32, new::Int32, from::Int, to::Int)
    p = x.states.nodes[old]
    p.row == 0 && (p.a == new || p.b == new) && return old
    return stashnode!(x, 0, waitingnode!(x, new, to), waitingnode!(x, old, from))
end

"What `node` says, but only if the `exit` in row `i` is reached: the arm of an `if` that is never taken brings nothing."
function waitingnode!(x::StashWalk, node::Int32, i::Int)
    i == 0 && return node
    at = x.states.at
    return at[i] = stashnode!(x, -i, node, at[i])
end

"What is known now goes to the segment that starts with row `i`, for the `try`s that are around that one, too. If an `exit` brings it, that is row `from`."
function stashflow!(x::StashWalk, i::Int, from::Int=0)
    s = block_for_inst(x.cfg, i)
    j = x.handler_at[i][1]
    n = j == 0 ? 0 : x.depth[j]
    entry = x.entry[s]
    if entry === nothing
        x.entry[s] = x.now[1:n]
        x.from[s] = from
        return nothing
    end
    for d in 1:n
        entry[d] = jointrees!(x, entry[d], x.now[d], x.height[x.around[d]], x.from[s], from)
    end
    x.from[s] = 0 # what stays as it was has come with two of them
    return nothing
end

"The start of each region of the loop in row `X`: what is known now, with a join for each column that a `stash` in the loop sets."
function stashloop!(x::StashWalk, X::Int)
    b = x.body
    n = length(x.now)
    first_ = numberoftry(x.stashes, X) # the first `stash` behind `X`, if there is one
    last_ = length(x.stashes)
    known = StashHeader[] # of the region before this one: each has the same columns
    for r in regions(b, X)
        s = block_for_inst(x.cfg, first(regionrows(b, r)))
        isempty(x.cfg.blocks[s].preds) && continue # control never gets there
        entry = copy(x.now)
        headers = StashHeader[]
        old = length(x.states.nodes)
        for h in known
            node = stashnode!(x, 0, 0, 0)
            push!(headers, StashHeader(h.depth, h.column, node))
            entry[h.depth] = settree!(x, entry[h.depth], x.height[x.around[h.depth]], h.column - 1, node)
        end
        for q in first_:last_
            i = x.stashes[q]
            X < i <= lastrow(b, X) || break
            j = numberoftry(x.trys, target(b, i))
            d = x.depth[j]
            d <= n && x.around[d] == j || continue # a `try` in the loop
            f = feed(b, i)::Feed
            for k in 1:f.count
                c = columnof(b, f, k)
                treeleaf(x, entry[d], x.height[j], c - 1) > old && continue # it has one
                node = stashnode!(x, 0, 0, 0)
                push!(headers, StashHeader(d, c, node))
                entry[d] = settree!(x, entry[d], x.height[j], c - 1, node)
            end
        end
        x.entry[s] = entry
        x.headers[s] = known = headers
        last_ = 0 # the others need not look
    end
    return nothing
end

"What is known now goes to the start of a region of a loop, which is row `i`."
function stashcontinue!(x::StashWalk, i::Int)
    nodes = x.states.nodes
    for h in x.headers[block_for_inst(x.cfg, i)]::Vector{StashHeader}
        new = treeleaf(x, x.now[h.depth], x.height[x.around[h.depth]], h.column - 1)
        (; a, b) = nodes[h.node]
        (new == h.node || new == a || new == b) && continue
        if a == 0
            a = new
        else
            b = b == 0 ? new : stashnode!(x, 0, new, b)
        end
        nodes[h.node] = StashNode(Int32(0), a, b)
    end
    return nothing
end

#############
# the cache #
#############

"What the cache has for a method. It never changes, so whoever finds it can use it."
mutable struct CachedSource # mutable, so that it is one object and the table has a pointer to it
    const method::Method
    const code::Any # the `Method.source` that it was made of
    const source::Source
end

"""
The `Source`s that are kept. The `objectid` of a method says in which set of `SOURCE_WAYS` places it can stand, and the one that was used
last stands first in its set. So nobody waits and nothing has to be emptied: a new `Source` goes to the first place, the others move on by one,
and the last one is gone. A thread that does not find its method makes its own `Source`, and where two write at once a set can
lose one or have it twice. What is kept is bounded by the number of places. The table is made when it is first needed.
"""
mutable struct SourceCache
    @atomic table::Union{Nothing,AtomicMemory{Any}}
end
const SOURCE_CACHE = SourceCache(nothing)
const SOURCE_WAYS = 4
const SOURCE_PLACES = 4096 # a power of two
const SOURCE_PLACES_OUTPUT = 8192 # for a process that writes an image: it infers much more, and soon ends

"The table. A process that writes an image has one, too: `forgetsources!` takes it away before the image is written."
function sourcetable()
    table = @atomic :acquire SOURCE_CACHE.table
    table === nothing || return table
    n = generating_output() ? SOURCE_PLACES_OUTPUT : SOURCE_PLACES
    table = AtomicMemory{Any}(undef, n)
    for i in 1:n
        Base.setindex_atomic!(table, :monotonic, nothing, i)
    end
    old, success = @atomicreplace :acquire_release :acquire SOURCE_CACHE.table nothing => table
    return success ? table : old
end

"The place before the set of `def`"
sourceset(table::AtomicMemory{Any}, def::Method) = Int(objectid(def) & UInt(length(table) ÷ SOURCE_WAYS - 1)) * SOURCE_WAYS

"The `Source` that `table` has for `def`, made of `code` and, if they are asked for, with `variables`, or `nothing`"
function keptsource(table::AtomicMemory{Any}, def::Method, @nospecialize(code), variables::Bool=false)
    set = sourceset(table, def)
    for k in 1:SOURCE_WAYS
        cached = Base.getindex_atomic(table, :acquire, set + k)
        if isa(cached, CachedSource) && cached.method === def && cached.code === code &&
                !(variables && cached.source.variables === nothing)
            k == 1 || keepsource!(table, cached, k)
            return cached.source
        end
    end
    return nothing
end

"Put `new` first in its set. Those before place `k` move on by one, and what was there is gone."
function keepsource!(table::AtomicMemory{Any}, new::CachedSource, k::Int=SOURCE_WAYS)
    set = sourceset(table, new.method)
    for i in set+k:-1:set+2
        Base.setindex_atomic!(table, :release, Base.getindex_atomic(table, :acquire, i - 1), i)
    end
    Base.setindex_atomic!(table, :release, new, set + 1)
    return nothing
end

"""
Drop all that is kept, also the work space of the import. An image that has the compiler in it would hold on to it, and what is in an
image is never freed: even after a vector of the work space grows, its first memory would keep what an import put there for the whole session.
"""
function forgetsources!()
    @atomic :release SOURCE_CACHE.table = nothing
    @atomic :release UnifiedIR.SPARE_IMPORT.import_ = nothing
    return nothing
end

"""
    getsource(mi::MethodInstance, world::UInt, variables::Bool=false)::Union{Source,Nothing}

The `Source` for `mi`, or `nothing` if there is no code. With `variables` it has those; without, it can have them, too. Only that of
a method without generator is kept: what a generator makes depends on `mi` and on the world. The code comes from
`retrieve_code_info`, which also scans it for bindings, once per method.
"""
function getsource(mi::MethodInstance, world::UInt, variables::Bool=false)
    def = mi.def
    table = isa(def, Method) && !hasgenerator(def) && isdefined(def, :source) ? sourcetable() : nothing
    if table === nothing
        src = retrieve_code_info(mi, world)
        return src === nothing ? nothing : Source(src, variables)
    end
    def = def::Method
    code = def.source # before the import: if somebody replaces it meanwhile, the entry is not valid
    source = keptsource(table, def, code, variables)
    source === nothing || return source
    src = retrieve_code_info(mi, world)
    src === nothing && return nothing
    source = Source(src, variables)
    keepsource!(table, CachedSource(def, code, source))
    return source
end
