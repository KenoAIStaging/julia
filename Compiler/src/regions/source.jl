# This file is a part of Julia. License is MIT: https://julialang.org/license

# From the code of a method to a `Source`, which all frames of the method share.

using .UnifiedIR: Body, Feed, K_ANYLOOP, K_BLOCK, K_CONTINUE, K_EXIT, K_EXPR, K_EXT, K_EXTOP, K_GETGLOBAL, K_IF, K_INVOKE,
    K_INVOKE_MODIFY, K_LOOPINFO, K_NOP, K_REFINE, K_RETURN, K_SETGLOBAL, K_STASH, K_TRY, K_UNREACHABLE, KEEP, Kind, aux,
    auxvalue, feed, isbinder, isoperation, kind, lastrow, location, nregions, nrows, operand, operands, owner,
    regionof, regionrows, regions, target, targetregion, uses, value

@noinline notwritten(what::String) = throw(ErrorException(what))

"""
    Source(src::CodeInfo)::Source

Import lowered code. `src` is not changed, but the `Source` shares its constants and settings. Throws an `ImportError` for code
that the engine does not take: see `isaccepted`.
"""
function Source(src::CodeInfo)
    nargs = Int(src.nargs)
    argtypes = Vector{Any}(undef, nargs)
    fill!(argtypes, Any)
    ir = UnifiedIR.import_slots(src, argtypes, nothing)
    isaccepted(ir) || throw(UnifiedIR.ImportError("a row that inference on `UnifiedIR` does not take"))
    b = ir.body
    statementflags!(ir, src)
    cfg = segments(b)
    trys, handler_at = findhandlers(b)
    stashes = isempty(trys) ? NOSTASHES : stashstates(b, cfg)
    return Source(ir, rowcode(ir, src, nargs), cfg, rowuses(b), trys, handler_at, stashes)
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
what a user says of a statement, like `@assume_effects :nothrow`, today also counts for the loads and checks in its
arguments, which are rows of their own, and what is said of a jump, like `:terminates_locally`, is needed at the `continue`.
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

What `abstract_eval_basic_statement` and the overloads of `abstract_call` see for row `i`: the statement that today's
lowering has, with `SlotNumber(k)` for argument `k` and `SSAValue(j)` for any other row `j`, as `x.value` has them. Rows with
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
included. A `call` whose row has none is unused (`call_result_unused`).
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

const StashEntry = Tuple{Int32,Int32,Int32}
const StashState = Vector{StashEntry} # sorted, without duplicates, and never changed
const NOENTRIES = StashEntry[]
const NOSTASHES = StashStates(Int32[], Int32[1], NOENTRIES)

"""
    stashstates(b::UnifiedIR.Body, cfg::CFG)::StashStates

Rule 7 of the design, the part that needs no types. The state is a set of `(try, column, row)`. A `try` adds
`(try, k, try)` for each of its values; a `stash` replaces the entries of its `try` for each column that is not `KEEP`;
an edge out of a `try` drops the entries of that `try`; states are joined as sets at every join, and at the start of a loop
until nothing changes. Where a row can throw, the entries of the innermost `try` with a handler are what its handler can
get, and the entries of the `try`s around that one are joined into the state in which the handler starts. The row that is a
`stash` cannot throw.

Column `k` is value `k` of the `Feed` of the `try` or `stash`.
"""
function stashstates(b::Body, cfg::CFG)
    n = nrows(b)
    entry = Vector{Union{Nothing,StashState}}(undef, length(cfg.blocks))
    fill!(entry, nothing)
    entry[1] = NOENTRIES
    at = zeros(Int32, n)
    offsets = Int32[1]
    entries = StashEntry[]
    # Most segments have their final state after the first pass, since what comes before them stands before them. Only a
    # `continue` goes back.
    again = true
    while again
        again = false
        for s in 1:length(cfg.blocks)
            entry[s] === nothing || (again |= stashwalk!(entry, b, cfg, s, nothing, offsets, entries))
        end
    end
    for s in 1:length(cfg.blocks)
        entry[s] === nothing || stashwalk!(entry, b, cfg, s, at, offsets, entries)
    end
    return StashStates(at, offsets, entries)
end

"""
One walk over segment `s`. Returns whether the state at the start of a segment not after `s` has changed. With `at`, all states are
final, and it notes them.
"""
function stashwalk!(entry::Vector{Union{Nothing,StashState}}, b::Body, cfg::CFG, s::Int, at::Union{Nothing,Vector{Int32}},
                    offsets::Vector{Int32}, entries::StashState)
    state = entry[s]::StashState
    T = innermosttry(b, regionof(b, first(cfg.blocks[s].stmts)))
    thrown = nothing # the last state that went to the handler
    back = false
    for i in cfg.blocks[s].stmts
        k = kind(b, i)
        if k === K_STASH
            state = stashed(state, b, feed(b, i)::Feed)
            continue
        elseif T != 0 && maythrow(k)
            if thrown !== state
                thrown = state
                if at === nothing
                    back |= flowstate!(entry, b, cfg, s, state, first(regionrows(b, last(regions(b, T)))))
                elseif !isempty(state)
                    append!(entries, state)
                    push!(offsets, (length(entries) + 1) % Int32)
                end
            end
            at === nothing || isempty(state) || (at[i] = (length(offsets) - 1) % Int32)
        end
        at === nothing || continue
        if k === K_EXIT
            back |= flowstate!(entry, b, cfg, s, state, lastrow(b, target(b, i)) + 1)
        elseif k === K_CONTINUE
            back |= flowstate!(entry, b, cfg, s, state, first(regionrows(b, targetregion(b, i))))
        elseif isoperation(k)
            k === K_TRY && (state = stashed(state, b, feed(b, i)::Feed))
            # The handler of a `try` is only reached by what is thrown in its body.
            back |= flowstate!(entry, b, cfg, s, state, i + 1)
            k === K_IF && (back |= flowstate!(entry, b, cfg, s, state, first(regionrows(b, last(regions(b, i))))))
        end
    end
    return back
end

"Types are not known here, so this is every kind but those that do nothing by themselves."
maythrow(k::Kind) = !(isbinder(k) || k === K_STASH || k === K_EXIT || k === K_CONTINUE || k === K_BLOCK || k === K_ANYLOOP ||
    k === K_UNREACHABLE || k === K_NOP)

"The `try` in whose body region `r` stands, the innermost one, or 0."
function innermosttry(b::Body, r::Int)
    while r != 1
        T = owner(b, r)
        kind(b, T) === K_TRY && regionof(b, T + 1) == r && return T
        r = UnifiedIR.parent(b, r)
    end
    return 0
end

"The state goes from segment `s` to the one that starts with row `i`. Returns whether that changes a segment that the walk has passed."
function flowstate!(entry::Vector{Union{Nothing,StashState}}, b::Body, cfg::CFG, s::Int, state::StashState, i::Int)
    t = block_for_inst(cfg, i)
    new = within(state, b, i)
    old = entry[t]
    if old !== nothing
        new = joinstates(old, new)
        new === old && return false
    end
    entry[t] = new
    return t <= s
end

"The entries of the `try`s in whose body row `i` stands."
function within(state::StashState, b::Body, i::Int)
    keeps(e::StashEntry) = i in regionrows(b, regionof(b, Int(e[1]) + 1))
    all(keeps, state) && return state
    return filter(keeps, state)
end

"The state after a `try` or `stash`, which gives values to the columns that are not `KEEP`."
function stashed(state::StashState, b::Body, f::Feed)
    T = f.target % Int32
    new = StashEntry[]
    j = 1
    # what stands before the entries of `T`, then one entry or the old ones for each column, then the rest
    while j <= length(state) && state[j][1] < T
        push!(new, state[j])
        j += 1
    end
    for k in 1:f.count
        kept = value(b, f, k) === KEEP
        kept || push!(new, (T, k % Int32, f.row % Int32))
        while j <= length(state) && state[j][1] == T && state[j][2] == k
            kept && push!(new, state[j])
            j += 1
        end
    end
    while j <= length(state)
        push!(new, state[j])
        j += 1
    end
    return new
end

precedes(x::StashEntry, y::StashEntry) = x[1] != y[1] ? x[1] < y[1] : x[2] != y[2] ? x[2] < y[2] : x[3] < y[3]
"The union. It is `x` itself if `y` adds nothing."
function joinstates(x::StashState, y::StashState)
    x === y && return x
    i = 1
    for e in y
        while i <= length(x) && precedes(x[i], e)
            i += 1
        end
        i <= length(x) && x[i] === e || @goto union
    end
    return x
    @label union
    new = StashEntry[]
    i = j = 1
    while i <= length(x) || j <= length(y)
        if j > length(y) || i <= length(x) && !precedes(y[j], x[i])
            j <= length(y) && x[i] === y[j] && (j += 1)
            push!(new, x[i])
            i += 1
        else
            push!(new, y[j])
            j += 1
        end
    end
    return new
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
The `Source`s that are kept. Each method has one place in the table, found by its `objectid`, and takes it from the one that was there.
So nobody waits and nothing has to be emptied: a thread that finds another method there makes its own `Source`, and of two that
write the last one wins. What is kept is bounded by the number of places. The table is made when it is first needed.
"""
mutable struct SourceCache
    @atomic table::Union{Nothing,AtomicMemory{Any}}
end
const SOURCE_CACHE = SourceCache(nothing)
const SOURCE_PLACES = 1024 # a power of two

"The table, or `nothing` while an image is written, which would hold on to all that is in it."
function sourcetable()
    generating_output() && return nothing
    table = @atomic :acquire SOURCE_CACHE.table
    table === nothing || return table
    table = AtomicMemory{Any}(undef, SOURCE_PLACES)
    for i in 1:SOURCE_PLACES
        Base.setindex_atomic!(table, :monotonic, nothing, i)
    end
    old, success = @atomicreplace :acquire_release :acquire SOURCE_CACHE.table nothing => table
    return success ? table : old
end

"""
    getsource(mi::MethodInstance, world::UInt)::Union{Source,Nothing}

The `Source` for `mi`, or `nothing` if there is no code. Only that of a method without generator is kept: what a generator
makes depends on `mi` and on the world. The code comes from `retrieve_code_info`, which also scans it for bindings, once per method.
"""
function getsource(mi::MethodInstance, world::UInt)
    def = mi.def
    table = isa(def, Method) && !hasgenerator(def) && isdefined(def, :source) ? sourcetable() : nothing
    if table === nothing
        src = retrieve_code_info(mi, world)
        return src === nothing ? nothing : Source(src)
    end
    def = def::Method
    code = def.source # before the import: if somebody replaces it meanwhile, the entry is not valid
    place = Int(objectid(def) & UInt(SOURCE_PLACES - 1)) + 1
    cached = Base.getindex_atomic(table, :acquire, place)
    if isa(cached, CachedSource) && cached.method === def && cached.code === code
        return cached.source
    end
    src = retrieve_code_info(mi, world)
    src === nothing && return nothing
    source = Source(src)
    Base.setindex_atomic!(table, :release, CachedSource(def, code, source), place)
    return source
end
