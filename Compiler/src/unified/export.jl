# This file is a part of Julia. License is MIT: https://julialang.org/license

# From regions to statements with jumps: `CodeInfo` for code generation and storage, and
# through `layout` the statements of an `IRCode`.
#
# One walk over the rows appends the statements and lays out the blocks. The regions come in the
# order of the rows, so that each block comes after its immediate dominator. (Only the further
# regions of a `loop` come in the order in which something jumps to them.)
#
# A block starts with its first statement, not where control flow meets. Until then there is only
# a list of edges, `pending`, that lead to this place. If there is an `exit` before any statement,
# the edges lead on to its target. So no block is made that only jumps, but for one case: the
# statement after a branch, a `leave` or an `enter` has to be the one that comes next. The edge
# that depends on what comes next is `dangling`: once something else does, `settle!` gives it a
# jump.
#
# The ways to a `continue` of a loop come together in one block at the end of the loop, which holds the only
# jump back, as lowering and the passes on `IRCode` have it: the inliner takes each jump back for a loop, and
# LLVM knows a loop better that has one. If there is one way only, it jumps back from where it is.

"Thrown for a body that only makes sense to a package: with an unordered region, `ext` or `extop`."
struct ExportError <: Exception
    msg::String
end

struct Edge
    block::Int32 # the block that it leaves, but see `EDGE_LIST`
    row::Int32   # the row whose operands are the values that it carries
    next::Int32  # the next edge to the same place, or 0
    kind::UInt8
end
# What the end of the block says about the edge.
const EDGE_FALL = 0x00  # nothing: the block has no terminator
const EDGE_NEXT = 0x01  # the same, but there is a terminator: a branch whose condition holds, `enter`, `leave`
const EDGE_GOTO = 0x02
const EDGE_FALSE = 0x03 # a branch whose condition does not hold
const EDGE_CATCH = 0x04
const EDGE_LIST = 0x05  # `block` is the first edge of a list; `row` counts for all of them

mutable struct Layout
    ir::IR
    const byblock::Bool           # do jumps and phi nodes name blocks, not statements?
    # the result
    const code::Vector{Any}
    const type::Vector{Any}
    const flag::Vector{UInt32}
    const row::Vector{Int32}      # the row that each statement is made for
    const start::Vector{Int32}    # the first statement of each block
    # the place where the walk is
    open::Bool                    # is it in the last block? Otherwise ...
    pending::Int                  # ... these edges lead to it, 0 if none does
    dangling::Int                 # the edge that needs its target to come next, 0 if there is none
    handler::Int                  # the last block that starts a handler
    # what is known of the rows, regions and operations
    const value::Vector{Any}      # what stands for the value of a row; `UNSET` if it never has one
    const edges::Vector{Edge}
    const entry::Vector{Int32}    # region: the edges to its start; of a `loop` that is begun: those that lead back
    const after::Vector{Int32}    # first region of an operation: the edges to what follows it
    header::Vector{Int32}         # region of a `loop`: its block, or -1 if a `continue` will name it
    ready::Vector{Int32}          # first region of a `loop`: a region to lay out; such a region: another one
    source::Vector{Operand}       # parameter of a `loop`: the one value that it is given, or `SEVERAL` if it varies
    tryregion::Vector{Int32}      # region: the innermost region of a `try` that it is, or is in; empty if none
    passed::Vector{Int32}         # handler: its first row of `passobjects!`, 0 if it has none; empty if none has
    loopinfo::Vector{Int32}       # rows of this kind that still need a jump back
    const sparams::Vector{Any}    # what stands for a static parameter
    const incoming::Vector{Edge}  # the edges to the block that was started last; `next` is their number
    const stack::Vector{Tuple{Int,Int32}} # of `collect!`
end

function Layout(ir::IR, byblock::Bool)
    b = ir.body
    n, nr = nrows(b), nregions(b)
    x = Layout(ir, byblock, Any[], Any[], UInt32[], Int32[], Int32[1], true, 0, 0, 0,
        Vector{Any}(undef, n), Edge[], zeros(Int32, nr), zeros(Int32, nr), NOINTS, NOINTS,
        NOOPERANDS, NOINTS, NOINTS, NOINTS, Any[], Edge[], Tuple{Int,Int32}[])
    sizehint!(x.code, n)
    sizehint!(x.type, n)
    sizehint!(x.flag, n)
    sizehint!(x.row, n)
    return x
end

"""
    layout(ir, byblock)::Layout

The statements for a body, in `code`, `type`, `flag` and `row`, and in `start` where each block
starts. If `byblock`, jumps and phi nodes name blocks, as in `IRCode`; otherwise statements.
"""
function layout(ir::IR, byblock::Bool)
    b = ir.body
    hasunordered(b) && throw(ExportError("the body has an unordered region"))
    x = Layout(ir, byblock)
    prepare!(x)
    ps = params(b, 1)
    for k in 1:length(ps)
        x.value[ps[k]] = Argument(k)
    end
    for k in 1:length(x.sparams)
        x.sparams[k] === true || continue
        s = add!(x, 0, Expr(:static_parameter, k), sparamtype(ir, k))
        x.sparams[k] = SSAValue(s)
    end
    r = 1
    i = length(ps) + 1
    while true
        if !x.open && x.pending == 0
            i = terminator(b, r) # control does not get here
        elseif isoperation(kind(b, i))
            r = regionof(b, i + 1)
            operation!(x, i, kind(b, i), r)
            i = firstafterparams(b, r)
            continue
        elseif row!(x, i, kind(b, i))
            i += 1
            continue
        end
        # the end of region `r`
        r == 1 && return x
        X = owner(b, r)
        q = nextregion!(x, X, r)
        if q != 0
            r = q
            i = firstafterparams(b, r)
        else
            os = outs(b, X)
            join!(x, os, Int(x.after[regionof(b, X+1)]))
            r = parent(b, r)
            i = last(os) + 1
        end
    end
end

firstafterparams(b::Body, r::Int) = (q = b.regions[r]; Int(q.first) + nparams(q))

# What the walk has to know in advance.
function prepare!(x::Layout)
    b = x.ir.body
    hasloop = hastry = hashandler = false
    for r in 2:nregions(b)
        X = owner(b, r)
        k = kind(b, X)
        hasloop |= k === K_ANYLOOP
        if k === K_TRY
            hastry || (hastry = true; x.tryregion = zeros(Int32, nregions(b)))
            hashandler |= r != regionof(b, X + 1)
        end
        hastry && (x.tryregion[r] = k === K_TRY ? r % Int32 : x.tryregion[parent(b, r)])
    end
    for y in b.operands
        issparam(y) || continue
        while length(x.sparams) < sparamof(y)
            push!(x.sparams, nothing)
        end
        x.sparams[sparamof(y)] = true
    end
    hastry && findexceptions!(x)
    hashandler && passobjects!(x) # after this a handler inside another one does not name the exception of that one
    hasloop && findsources!(x)
    return nothing
end
"Set the `value` of each parameter that is used to `true`: `handler!` asks whether the exception is."
function findexceptions!(x::Layout)
    b = x.ir.body
    fill!(x.value, nothing)
    for y in b.operands
        isrow(y) && kind(b, rowof(y)) === K_PARAM && (x.value[rowof(y)] = true)
    end
    return nothing
end
"Which parameters of loops are given one value only, and which regions are entered by a `continue`?"
function findsources!(x::Layout)
    b = x.ir.body
    x.header = zeros(Int32, nregions(b))
    x.ready = zeros(Int32, nregions(b))
    x.source = fill!(Vector{Operand}(undef, nrows(b)), NOVALUE)
    for i in 1:nrows(b)
        k = kind(b, i)
        k === K_CONTINUE || k === K_ANYLOOP || continue
        f = feed(b, i)::Feed
        k === K_CONTINUE && (x.header[f.region] = Int32(-1))
        for j in 1:f.count
            p = binder(b, f, j)
            y = value(b, f, j)
            z = x.source[p]
            if z === NOVALUE
                y === rowval(p) || (x.source[p] = y)
            elseif !(y === rowval(p) || issame(b, y, z))
                x.source[p] = SEVERAL
            end
        end
    end
    for r in 2:nregions(b)
        x.header[r] == 0 && continue
        for p in params(b, r)
            y = x.source[p]
            y === NOVALUE || y === SEVERAL || losestype(x, p, y) && (x.source[p] = SEVERAL)
        end
    end
    return nothing
end

#####################################
# objects that only a handler needs #
#####################################

# A handler may use any value from before its `try`. Code generation then keeps the object that the
# value refers to alive until the function returns. But it clears the slot of a `PhiCNode` when the
# `try` is left (JuliaLang/julia#52533). So a value that neither the body nor what follows it uses goes
# through a `PhiCNode`. One that they use too stays alive anyway.
#
# `slot2reg` does it for each variable that a handler reads, also if the variable is set before a loop
# that repeats the `try`. That takes a phi node at the start of the loop, for the value from the
# handler. Not done here: such an object lives until the function returns.
#
# The body itself does not say this: to a pass, a part of the state that is always the same is that
# value. So it is decided here, by the uses that are left.

"An operation whose rows are visited, from the last to the first."
struct OpenOperation
    loop::Int32  # the innermost loop that it is, or is in; 0 if there is none
    used::Int32  # the length of `used` where the region ends that is visited ...
    other::Int32 # ... and that of `other` where the operation ends
end

"""
A `try`, a row from before it that its handler needs and its body does not, and that may refer to an object, and the last row to
which control gets only through the handler: that of the handler, or of the region around the `try` if the body never gets behind
the `try`. The last `try` comes first.
"""
function handleronly(ir::IR)
    b = ir.body
    found = NTuple{3,Int32}[]
    goeson = zeros(Bool, nrows(b)) # does the first region of the operation lead to what follows it?
    for i in 1:nrows(b)
        kind(b, i) === K_EXIT || continue
        X = target(b, i)
        i <= terminator(b, regionof(b, X + 1)) && (goeson[X] = true)
    end
    isused = zeros(Bool, nrows(b)) # may control get from here to a use of the row? But for the next round of a loop.
    used = Int32[]                 # the rows where this holds, in the order in which that was found
    other = Int32[]                # those that the later regions of the open operations use
    open = OpenOperation[]
    for i in nrows(b):-1:1
        k = kind(b, i)
        r = regionof(b, i)
        if isterminator(k) && r != 1
            X = owner(b, r)
            if r == nregions(b) || owner(b, r + 1) != X
                loop = kind(b, X) === K_ANYLOOP ? X % Int32 : isempty(open) ? Int32(0) : open[end].loop
                push!(open, OpenOperation(loop, length(used) % Int32, length(other) % Int32))
            else # the region behind this one ends: control does not get there from here
                q = open[end]
                n = kind(b, X) !== K_TRY || goeson[X] ? q.used : length(open) == 1 ? Int32(0) : open[end-1].used
                while length(used) > n
                    d = pop!(used)
                    isused[d] = false
                    d < X && push!(other, d)
                end
                open[end] = OpenOperation(q.loop, length(used) % Int32, q.other)
            end
        elseif isoperation(k)
            q = pop!(open)
            while length(other) > q.other
                d = pop!(other)
                isused[d] && continue
                # In a loop, the next round needs what was made before the loop.
                if k === K_TRY && (isempty(open) || d > open[end].loop) && mayrefer(ir.type[d])
                    push!(found, (i % Int32, d, (goeson[i] ? terminator(b, last(regions(b, i))) : terminator(b, r)) % Int32))
                end
                isused[d] = true
                push!(used, d)
            end
        end
        for d in uses(b, i)
            isused[d] && continue
            isused[d] = true
            push!(used, d % Int32)
        end
    end
    return found
end

"May a value of this type refer to an object? A constant does not keep one alive."
function mayrefer(@nospecialize(T))
    T isa Core.PartialStruct && (T = T.typ)
    T isa Type || return !(T isa Core.Const)
    return !(T === Union{} || isbitstype(T) || Base.isbitsunion(T))
end

"""
Give each handler a parameter for each object that its body does not need. These rows stand behind the body,
where the walk does not get: `try!` and `handler!` look for them. `aux` is the row with the value.
"""
function passobjects!(x::Layout)
    found = handleronly(x.ir)
    isempty(found) && return nothing
    ir = x.ir = copy(x.ir)
    b = ir.body
    x.passed = zeros(Int32, nregions(b))
    to = zeros(Int32, nrows(b)) # what stands for a row in this handler
    k = length(found)
    while k != 0
        T = Int(found[k][1])
        r = last(regions(b, T))
        behind = Int(found[k][3])
        x.passed[r] = (nrows(b) + 1) % Int32
        while k != 0 && found[k][1] == T
            d = Int(found[k][2])
            push!(b.stmts, Stmt(K_PARAM, r % Int32, Int32(0), Int32(0), d % Int32, location(b, T)))
            push!(ir.type, ir.type[d])
            push!(ir.flag, FLAGS_VALUE)
            isempty(ir.info) || push!(ir.info, nothing)
            push!(to, Int32(0))
            to[d] = nrows(b) % Int32
            k -= 1
        end
        for i in Int(b.regions[r].first):behind, j in 1:noperands(b, i)
            y = operand(b, i, j)
            isrow(y) && to[rowof(y)] != 0 && setoperand!(b, i, j, rowval(Int(to[rowof(y)])))
        end
        for l in k:-1:1 # a handler there takes it from here; one in the body needs none of these
            found[l][1] > behind && break
            d = to[found[l][2]]
            d == 0 || (found[l] = (found[l][1], d, found[l][3]))
        end
        for p in passedto(x, r)
            to[aux(b, p)] = 0
        end
    end
    resize!(x.value, nrows(b))
    return nothing
end
"The rows that `passobjects!` has added for handler `r`."
function passedto(x::Layout, r::Int)
    p = q = isempty(x.passed) ? 0 : Int(x.passed[r])
    p == 0 && return 1:0
    b = x.ir.body
    while q < nrows(b) && regionof(b, q + 1) == r
        q += 1
    end
    return p:q
end

istoken(@nospecialize(stmt)) = stmt isa Expr && stmt.head === :gc_preserve_begin

function sparamtype(ir::IR, k::Int)
    sptypes = ir.sptypes
    return sptypes isa Vector && k <= length(sptypes) ? sptypes[k].typ : Any
end

##############
# statements #
##############

"What stands for the operand `y` in a statement; `UNSET` if there is no value."
function value(x::Layout, y::Operand)
    if isrow(y)
        return x.value[rowof(y)]
    elseif isliteral(y)
        return quotemark(Base.quoted(literal(x.ir.body, y)))
    elseif isglobal(y)
        return literal(x.ir.body, y)
    elseif issparam(y)
        return x.sparams[sparamof(y)]
    end
    return UNSET
end
"The same where a value has to stand. If there is none, no execution gets here."
function argument(x::Layout, y::Operand)
    isliteral(y) && return Base.quoted(literal(x.ir.body, y))
    v = value(x, y)
    return v === UNSET ? nothing : v
end

"Append a statement for row `i`, or for none (0), and return its number."
function add!(x::Layout, i::Int, @nospecialize(stmt), @nospecialize(type=Any), flag::UInt32=UInt32(0))
    x.open || startblock!(x)
    push!(x.code, stmt)
    push!(x.type, type)
    push!(x.flag, flag)
    push!(x.row, i % Int32)
    return length(x.code)
end

@eval newexpr(head::Symbol, args::Vector{Any}) = $(Expr(:new, Expr, :head, :args))

"An `Expr` with the operands of row `i`, and before them `aux` if it is a literal."
function expr(x::Layout, i::Int, head::Symbol, withaux::Bool=false)
    b = x.ir.body
    xs = operands(b, i)
    k = withaux ? 1 : 0
    args = Vector{Any}(undef, k + length(xs))
    withaux && (args[1] = auxvalue(b, i))
    for y in xs
        k += 1
        args[k] = argument(x, y)
    end
    return newexpr(head, args)
end

"An order of `nothing` that a write to a global names stands there as `QuoteNode(nothing)`, see `optional_order_arg`."
function quoteorder!(args::Vector{Any}, callee::Int)
    length(args) >= callee + 3 || return nothing
    f = args[callee]
    isa(f, GlobalRef) && f.mod === Core || return nothing
    n = f.name === :setglobal_partition || f.name === :swapglobal_partition || f.name === :setglobalonce_partition ? 3 :
        f.name === :replaceglobal_partition || f.name === :modifyglobal_partition ? 4 : return nothing
    for k in callee+n:length(args)
        args[k] === nothing && (args[k] = QuoteNode(nothing))
    end
    return nothing
end

"The `Expr` in `aux` with the operands of row `i`, see `HOLE`."
function filled(x::Layout, i::Int)
    xs = operands(x.ir.body, i)
    ex, k = fillholes(x, auxvalue(x.ir.body, i)::Expr, xs, 0)
    while k < length(xs)
        k += 1
        push!(ex.args, argument(x, xs[k]))
    end
    return ex
end
function fillholes(x::Layout, ex::Expr, xs::Operands, k::Int)
    args = Vector{Any}(undef, length(ex.args))
    for j in 1:length(args)
        a = ex.args[j]
        if a === HOLE
            k += 1
            a = argument(x, xs[k])
        elseif a isa Expr
            a, k = fillholes(x, a, xs, k)
        end
        args[j] = a
    end
    return newexpr(ex.head, args), k
end

"Append the statement that stands for the value of row `i`."
function valuestmt!(x::Layout, i::Int, @nospecialize(stmt))
    x.value[i] = SSAValue(add!(x, i, stmt, rowtype(x.ir, i), rowflag(x.ir, i)))
    return nothing
end

"The statements for row `i`, which is no operation. Does control go on to the next row?"
function row!(x::Layout, i::Int, k::Kind)
    b = x.ir.body
    head = HEADS[k.id]
    if head !== nothing
        stmt = expr(x, i, head, auxkind(k) === AUX_LITERAL)
        k === K_CALL ? quoteorder!(stmt.args, 1) : k === K_INVOKE_MODIFY && quoteorder!(stmt.args, 2)
    elseif k === K_EXIT
        X = target(b, i)
        cross!(x, i, X)
        jump!(x, x.after, regionof(b, X + 1), i)
        return false
    elseif k === K_REFINE
        stmt = PiNode(argument(x, operand(b, i, 1)), rowtype(x.ir, i))
    elseif k === K_GETGLOBAL
        stmt = auxvalue(b, i)
    elseif k === K_CONTINUE
        continue!(x, i, targetregion(b, i))
        return false
    elseif k === K_RETURN || k === K_UNREACHABLE
        k === K_RETURN && cross!(x, i, 0)
        stmt = k === K_RETURN ? ReturnNode(argument(x, operand(b, i, 1))) : ReturnNode()
        add!(x, i, stmt, k === K_RETURN ? rowtype(x.ir, i) : Union{}, rowflag(x.ir, i))
        x.open = false
        return false
    elseif k === K_STASH
        f = feed(b, i)::Feed
        for j in 1:f.count
            upsilon!(x, i, value(b, f, j), binder(b, f, j))
        end
        return true
    elseif k === K_NOP
        return true
    elseif k === K_LOOPINFO
        x.loopinfo === NOINTS && (x.loopinfo = Int32[])
        push!(x.loopinfo, i % Int32)
        return true
    elseif k === K_FOREIGNCALL || k === K_FOREIGNGLOBAL || k === K_CFUNCTION || k === K_EXPR
        stmt = filled(x, i)
    elseif k === K_SPARAM
        stmt = Expr(:static_parameter, aux(b, i))
    elseif k === K_SPARAM_ISDEFINED
        stmt = Expr(:isdefined, Expr(:static_parameter, aux(b, i)))
    elseif k === K_BOUNDSCHECK
        a = aux(b, i)
        stmt = a == BOUNDSCHECK_INHERITED ? Expr(:boundscheck) : Expr(:boundscheck, a == BOUNDSCHECK_ON)
    else
        throw(ExportError("no statement stands for an operation of a package"))
    end
    valuestmt!(x, i, stmt)
    return true
end

"Append what makes `y` the value of the handler's parameter `p`."
function upsilon!(x::Layout, i::Int, y::Operand, p::Int)
    v = value(x, y)
    if v === UNSET
        s = add!(x, i, UpsilonNode(), Union{}, rowflag(x.ir, i))
    else
        type = isrow(y) ? rowtype(x.ir, rowof(y)) :
            isliteral(y) ? Core.Const(literal(x.ir.body, y)) : rowtype(x.ir, p)
        s = add!(x, i, UpsilonNode(v), type, rowflag(x.ir, i))
    end
    push!(x.value[p]::Vector{Any}, SSAValue(s))
    return nothing
end

##########
# blocks #
##########

"The number of the last block."
lastblock(x::Layout) = length(x.start)
"The last statement of block `p`, which has ended or is the last block."
laststmt(x::Layout, p::Int) = p < lastblock(x) ? Int(x.start[p+1]) - 1 : length(x.code)
isemptyblock(x::Layout) = length(x.code) < x.start[end]
"What a phi node says for an edge from block `p`, and a jump for one to `p`."
fromblock(x::Layout, p::Int) = x.byblock ? p : laststmt(x, p)
toblock(x::Layout, p::Int) = x.byblock ? p : Int(x.start[p])

function edge!(x::Layout, i::Int, kind::UInt8)
    push!(x.edges, Edge(lastblock(x) % Int32, i % Int32, Int32(0), kind))
    return length(x.edges)
end

"The last block ends here, and what comes next follows it: with `EDGE_FALL` or `EDGE_NEXT`."
function endblock!(x::Layout, i::Int, kind::UInt8)
    x.open = false
    x.pending = x.dangling = edge!(x, i, kind)
    return nothing
end

"Something else comes next than the target of the dangling edge: make it a jump."
function settle!(x::Layout)
    q = x.edges[x.dangling]
    # not after the terminator that there is, but in a block of its own
    q.kind === EDGE_NEXT && push!(x.start, (length(x.code) + 1) % Int32)
    x.edges[x.dangling] = Edge(lastblock(x) % Int32, q.row, q.next, EDGE_GOTO)
    x.dangling = 0
    x.open = true
    add!(x, Int(q.row), nothing, Any, FLAGS_JUMP) # `connect!` puts in the jump
    x.open = false
    return nothing
end

"The edge `q` leads to block `s`."
function connect!(x::Layout, q::Edge, s::Int)
    k = laststmt(x, Int(q.block))
    if q.kind === EDGE_GOTO
        x.code[k] = GotoNode(toblock(x, s))
    elseif q.kind === EDGE_FALSE
        x.code[k] = GotoIfNot(x.code[k], toblock(x, s))
    elseif q.kind === EDGE_CATCH
        x.code[k] = enternode(x, Int(q.row), toblock(x, s))
    end
    return nothing
end
function enternode(x::Layout, T::Int, dest::Int)
    scope = value(x, operand(x.ir.body, T, 1))
    return scope === UNSET ? EnterNode(dest) : EnterNode(dest, scope)
end

"Put the edges of the pending list into `x.incoming`, the last one first."
function collect!(x::Layout)
    empty!(x.incoming)
    e = x.pending
    row = Int32(0) # of the innermost list that carries values of its own
    while true
        if e == 0
            isempty(x.stack) && return nothing
            e, row = pop!(x.stack)
            continue
        end
        q = x.edges[e]
        i = row == 0 ? q.row : row
        if q.kind === EDGE_LIST
            q.next == 0 || push!(x.stack, (Int(q.next), row))
            e, row = Int(q.block), i
        else
            push!(x.incoming, Edge(q.block, i, e % Int32, q.kind))
            e = Int(q.next)
        end
    end
end

"The number of the dangling edge in `x.incoming`, 0 if it is not there."
function finddangling(x::Layout)
    x.dangling == 0 && return 0
    for j in 1:length(x.incoming)
        x.incoming[j].next == x.dangling && return j
    end
    return 0
end
function settle!(x::Layout, j::Int)
    q = x.incoming[j]
    settle!(x)
    x.incoming[j] = Edge(x.edges[q.next].block, q.row, q.next, EDGE_GOTO)
    return nothing
end

"""
The next statement is the first of a block to which the pending edges lead. Without `always`, the
last block goes on if it alone leads here. The first statements may be phi nodes for `x.incoming`.
"""
function startblock!(x::Layout, always::Bool=false)
    collect!(x)
    j = finddangling(x)
    if j != 0
        q = x.incoming[j]
        if q.kind === EDGE_NEXT
            for l in 1:length(x.incoming)
                p = x.incoming[l]
                if p.block == q.block && p.kind === EDGE_FALSE # both sides of the last branch
                    isbool(x.ir, operand(x.ir.body, Int(x.row[end]), 1)) && samevalues(x, Int(p.row), Int(q.row)) ?
                        dropbranch!(x, j, l) : settle!(x, j)
                    break
                end
            end
        end
    elseif x.dangling != 0
        settle!(x)
    end
    x.open = true
    x.pending = x.dangling = 0
    if !always && length(x.incoming) == 1 && x.incoming[1].kind === EDGE_FALL
        return nothing
    end
    isemptyblock(x) && add!(x, 0, nothing, Nothing, FLAGS_VALUE)
    push!(x.start, (length(x.code) + 1) % Int32)
    for q in x.incoming
        connect!(x, q, lastblock(x))
    end
    return nothing
end

function samevalues(x::Layout, i::Int, j::Int)
    b = x.ir.body
    for k in 1:noperands(b, i)
        value(x, operand(b, i, k)) === value(x, operand(b, j, k)) || return false
    end
    return true
end

"Is the value of `y` a `Bool`? Otherwise a branch on it throws, even if both sides are the same."
function isbool(ir::IR, y::Operand)
    T = isrow(y) ? rowtype(ir, rowof(y)) : isliteral(y) ? Core.Const(literal(ir.body, y)) : Any
    return T isa Core.Const ? T.val isa Bool : T isa Type && T <: Bool
end
"The last block ends in a branch, whose sides, the edges `j` and `l`, say the same: it is none."
function dropbranch!(x::Layout, j::Int, l::Int)
    pop!(x.code)
    pop!(x.type)
    pop!(x.flag)
    pop!(x.row)
    q = x.incoming[j]
    x.incoming[j] = Edge(q.block, q.row, q.next, EDGE_FALL)
    deleteat!(x.incoming, l)
    return nothing
end

"The rest of the region is a jump by row `i`: the edges to here go into the list of `r` instead."
function jump!(x::Layout, lists::Vector{Int32}, r::Int, i::Int)
    x.open && endblock!(x, i, EDGE_FALL)
    e = x.pending
    q = x.edges[e]
    if q.next == 0
        x.edges[e] = Edge(q.block, i % Int32, lists[r], q.kind)
    else
        push!(x.edges, Edge(e % Int32, i % Int32, lists[r], EDGE_LIST))
        e = length(x.edges)
    end
    lists[r] = e % Int32
    x.pending = 0
    return nothing
end

"Row `i` leaves each `try` that it is in, up to and including operation `X` (0: the function)."
function cross!(x::Layout, i::Int, X::Int)
    isempty(x.tryregion) && return nothing
    b = x.ir.body
    t = Int(x.tryregion[regionof(b, i)])
    tokens = nothing
    popped = 0
    while t != 0 && owner(b, t) >= X
        T = owner(b, t)
        if t == regionof(b, T + 1)
            tokens === nothing && (tokens = Any[])
            push!(tokens, x.value[T])
        else
            popped = T # the outermost one takes the exceptions of the others with it
        end
        t = Int(x.tryregion[parent(b, t)])
    end
    if tokens !== nothing
        add!(x, i, newexpr(:leave, tokens), Any, FLAG_NOUB)
        endblock!(x, i, EDGE_NEXT)
    end
    popped == 0 || add!(x, i, Expr(:pop_exception, x.value[popped]), Any, FLAGS_JUMP)
    return nothing
end

##############
# operations #
##############

"Begin operation `X`, whose first region is `r`, up to the first row of this region."
function operation!(x::Layout, X::Int, k::Kind, r::Int)
    if k === K_IF
        add!(x, X, argument(x, operand(x.ir.body, X, 1)), Any, rowflag(x.ir, X))
        x.entry[r+1] = edge!(x, X, EDGE_FALSE) % Int32
        endblock!(x, X, EDGE_NEXT)
    elseif k === K_ANYLOOP
        loop!(x, X, r)
    elseif k === K_TRY
        try!(x, X, r)
    elseif k !== K_BLOCK
        throw(ExportError("no statement stands for an operation of a package"))
    end
    return nothing
end

"The region of operation `X` that comes after `r`, begun, or 0 if that was the last."
function nextregion!(x::Layout, X::Int, r::Int)
    b = x.ir.body
    if kind(b, X) === K_ANYLOOP
        jumpback!(x, r)
        first = regionof(b, X + 1)
        q = Int(x.ready[first])
        q == 0 && return 0
        x.ready[first] = x.ready[q]
        x.pending = Int(x.entry[q])
        x.entry[q] = 0
        startblock!(x, true)
        x.header[q] = lastblock(x) % Int32
        loopparams!(x, params(b, q), 0)
        return q
    end
    r < nregions(b) && owner(b, r + 1) == X || return 0
    x.pending = Int(x.entry[r+1])
    kind(b, X) === K_TRY && handler!(x, r + 1)
    return r + 1
end

"What follows an operation with the results `os`, to which the edges `list` lead."
function join!(x::Layout, os::UnitRange{Int}, list::Int)
    x.pending = list
    list == 0 && return nothing
    b = x.ir.body
    phis = false
    for k in 1:length(os)
        v = agreed(x, list, k)
        if v === VARIES || losestype(x, os[k], operand(b, Int(x.edges[list].row), k))
            phis || startblock!(x, v !== VARIES)
            phis = true
            phi!(x, os[k], k, 0)
        else
            x.value[os[k]] = v
        end
    end
    return nothing
end

"What each edge of a list carries as its `k`-th value, or `VARIES`."
function agreed(x::Layout, e::Int, k::Int)
    b = x.ir.body
    y = operand(b, Int(x.edges[e].row), k)
    v = value(x, y)
    e = Int(x.edges[e].next)
    while e != 0
        z = operand(b, Int(x.edges[e].row), k)
        y === z || v === value(x, z) || return VARIES
        e = Int(x.edges[e].next)
    end
    return v
end

"""
Does the join `i` say more than the value `y` that all give it? Then it stays, as a phi node of the narrower type, also if
it has one edge only. That type may hold only where the join is used, because optimizers narrow it to what the uses need, so
it cannot be a `PiNode`.
"""
losestype(x::Layout, i::Int, y::Operand) = isrow(y) && saysmore(rowtype(x.ir, i), rowtype(x.ir, rowof(y)))

"A phi node for the binder `i`: the `k`-th operands of the rows of `x.incoming`, or of `row` if it is not 0."
phi!(x::Layout, i::Int, k::Int, row::Int) = valuestmt!(x, i, phinode(x, k, row))
function phinode(x::Layout, k::Int, row::Int)
    n = length(x.incoming)
    edges = Vector{Int32}(undef, n)
    values = Vector{Any}(undef, n)
    for j in 1:n
        q = x.incoming[n+1-j]
        edges[j] = fromblock(x, Int(q.block)) % Int32
        v = value(x, operand(x.ir.body, row == 0 ? Int(q.row) : row, k))
        v === UNSET || (values[j] = v)
    end
    return PhiNode(edges, values)
end

function loop!(x::Layout, X::Int, r::Int)
    b = x.ir.body
    ps = params(b, r)
    if x.header[r] != 0
        phis = false
        for p in ps
            phis |= x.source[p] === SEVERAL
        end
        # The loop around this one may start here too, and then one block is enough. But not if there
        # are phi nodes, and a block that starts a handler is entered from the `enter` only.
        if phis || !x.open || !isemptyblock(x) || x.handler == lastblock(x)
            x.open && endblock!(x, X, EDGE_FALL)
            startblock!(x, true)
        end
        x.header[r] = lastblock(x) % Int32
    end
    loopparams!(x, ps, X)
    return nothing
end

function loopparams!(x::Layout, ps::UnitRange{Int}, row::Int)
    for k in 1:length(ps)
        x.source[ps[k]] === SEVERAL && phi!(x, ps[k], k, row)
    end
    for p in ps
        y = x.source[p]
        y === SEVERAL && continue
        x.value[p] = value(x, y)
    end
    return nothing
end

function continue!(x::Layout, i::Int, r::Int)
    b = x.ir.body
    L = owner(b, r)
    cross!(x, i, L)
    if x.header[r] <= 0 && x.entry[r] == 0 # a region that comes later
        first = regionof(b, L + 1)
        x.ready[r] = x.ready[first]
        x.ready[first] = r % Int32
    end
    jump!(x, x.entry, r, i)
    # The end of a loop with several regions is not the place for this: region `r` need not reach it.
    x.header[r] > 0 && !isloop(b, L) && jumpback!(x, r)
    return nothing
end

"The edges to region `r` of a `loop`, which is laid out already, lead back to its start: from one place."
function jumpback!(x::Layout, r::Int)
    b = x.ir.body
    list = Int(x.entry[r])
    list == 0 && return nothing
    x.entry[r] = 0
    x.pending = list
    ps = params(b, r)
    L = owner(b, r)
    if x.edges[list].next != 0 || x.edges[list].kind === EDGE_LIST || hasloopinfo(x, L)
        startblock!(x)
        values = Any[]
        for k in 1:length(ps)
            x.source[ps[k]] === SEVERAL || continue
            v = agreed(x, list, k)
            push!(values, v === VARIES ? backphi!(x, ps[k], list, k) : v)
        end
        loopinfo!(x, L, Int(x.edges[list].row))
        add!(x, Int(x.edges[list].row), GotoNode(toblock(x, Int(x.header[r]))), Any, FLAGS_JUMP)
        x.open = false
        back!(x, ps, lastblock(x), values, 0)
    else
        collect!(x)
        finddangling(x) == 0 || settle!(x, 1)
        x.pending = 0
        q = x.incoming[1]
        connect!(x, q, Int(x.header[r]))
        back!(x, ps, Int(q.block), nothing, Int(q.row))
    end
    return nothing
end
"Block `p` leads back to the start of a loop with the parameters `ps`, with `values` for the phi nodes or the operands of `row`."
function back!(x::Layout, ps::UnitRange{Int}, p::Int, values::Union{Vector{Any},Nothing}, row::Int)
    n = 0
    for k in 1:length(ps)
        x.source[ps[k]] === SEVERAL || continue
        n += 1
        v = values === nothing ? value(x, operand(x.ir.body, row, k)) : values[n]
        phi = x.code[(x.value[ps[k]]::SSAValue).id]::PhiNode
        push!(phi.edges, fromblock(x, p) % Int32)
        v === UNSET ? resize!(phi.values, length(phi.values) + 1) : push!(phi.values, v)
    end
    return nothing
end
"A phi node for what the edges in `list`, those of `x.incoming`, give the parameter `p` of a loop as its `k`-th value."
function backphi!(x::Layout, p::Int, list::Int, k::Int)
    b = x.ir.body
    # that of the parameter holds for the value from before the loop too
    T = valuetype(x.ir, operand(b, Int(x.edges[list].row), k))
    e = Int(x.edges[list].next)
    while e != 0
        T === valuetype(x.ir, operand(b, Int(x.edges[e].row), k)) || (T = nothing; break)
        e = Int(x.edges[e].next)
    end
    T === nothing && (T = rowtype(x.ir, p))
    return SSAValue(add!(x, p, phinode(x, k, 0), T, rowflag(x.ir, p)))
end
"The type of an operand if it is a `Type` that has values, else `nothing`."
function valuetype(ir::IR, y::Operand)
    T = isrow(y) ? rowtype(ir, rowof(y)) : isliteral(y) ? typeof(literal(ir.body, y)) : nothing
    return T isa Type && T !== Union{} ? T : nothing
end

"Are there `loopinfo` rows of loop `L`?"
function hasloopinfo(x::Layout, L::Int)
    for i in x.loopinfo
        innermostloop(x.ir.body, regionof(x.ir.body, Int(i))) == L && return true
    end
    return false
end
"""
The `loopinfo` rows of loop `L` go right before a jump back: code generation gives them to the next one. They get the location of
that jump, `row`: with their own, the line would change twice more in each round, and coverage counts how often it changes.
"""
function loopinfo!(x::Layout, L::Int, row::Int)
    isempty(x.loopinfo) && return nothing
    b = x.ir.body
    rest = Int32[]
    for j in x.loopinfo
        i = Int(j)
        X = innermostloop(b, regionof(b, i))
        if X == L
            add!(x, row, auxvalue(b, i), rowtype(x.ir, i), rowflag(x.ir, i))
        elseif X != 0
            push!(rest, j)
        end
    end
    x.loopinfo = rest
    return nothing
end

function try!(x::Layout, X::Int, r::Int)
    b = x.ir.body
    q = r < nregions(b) && owner(b, r + 1) == X ? r + 1 : 0 # the handler
    if q != 0
        f = feed(b, X)::Feed
        for j in 1:f.count
            x.value[binder(b, f, j)] = Any[]
            upsilon!(x, X, value(b, f, j), binder(b, f, j))
        end
        for p in passedto(x, q)
            v = x.value[p] = x.value[aux(b, p)]
            # it can be a constant, or a token, after all
            (v isa SSAValue ? !istoken(x.code[v.id]) : v isa Argument) || continue
            x.value[p] = Any[]
            upsilon!(x, X, rowval(aux(b, p)), p)
        end
    end
    x.value[X] = SSAValue(add!(x, X, q == 0 ? enternode(x, X, 0) : nothing, Any, rowflag(x.ir, X)))
    q == 0 || (x.entry[q] = edge!(x, X, EDGE_CATCH) % Int32)
    endblock!(x, X, EDGE_NEXT)
    return nothing
end

function handler!(x::Layout, r::Int)
    startblock!(x, true)
    x.handler = lastblock(x)
    ps = params(x.ir.body, r)
    exception = first(ps)
    used = x.value[exception] === true
    for p in exception+1:last(ps)
        valuestmt!(x, p, PhiCNode(x.value[p]::Vector{Any}))
    end
    for p in passedto(x, r)
        x.value[p] isa Vector{Any} && valuestmt!(x, p, PhiCNode(x.value[p]::Vector{Any}))
    end
    used && valuestmt!(x, exception, Expr(:the_exception))
    return nothing
end

############
# CodeInfo #
############

"Three numbers per statement, what `DebugInfo` calls `codelocs`."
function codelocs(x::Layout)
    n = length(x.row)
    locs = Vector{Int32}(undef, 3n)
    for s in 1:n
        i = Int(x.row[s])
        loc = i == 0 ? NOLOC : location(x.ir.body, i)
        locs[3s-2], locs[3s-1], locs[3s] = loc
    end
    return locs
end

"""
    export_codeinfo(ir::IR, like::CodeInfo)::CodeInfo
    export_codeinfo(layout(ir, false), like)

The body `ir` as statements with jumps. `like` is left alone, and all that is not about statements
is taken from it: the names of the arguments, worlds, edges, settings.

The types are those of `ir`, which code generation accepts only if they are no `Const` and the like:
the caller widens them. The locations of the rows mean what they mean in `ir.debuginfo`, if that has
the fields of a `DebugInfoStream`. If it is a `DebugInfo`, or `nothing` for that of `like`, the first
number of a location is a statement there.

Throws an `ExportError` if there is an unordered region or an operation of a package.
"""
export_codeinfo(ir::IR, like::CodeInfo) = export_codeinfo(layout(ir, false), like)
export_codeinfo(x::Layout, like::CodeInfo) =
    # `copy` would copy the statements of `like` too
    export_codeinfo!(ccall(:jl_copy_code_info, Ref{CodeInfo}, (Any,), like), x)
"The same in place: `src` is changed, but not the vectors that it has."
export_codeinfo!(src::CodeInfo, ir::IR) = export_codeinfo!(src, layout(ir, false))
function export_codeinfo!(src::CodeInfo, x::Layout)
    ir = x.ir
    locs = codelocs(x)
    if ir.meta !== nothing
        for m in ir.meta
            push!(x.code, m)
            push!(x.type, Any)
            push!(x.flag, UInt32(0))
            push!(locs, Int32(1), Int32(0), Int32(0))
        end
    end
    src.code = x.code
    src.ssavaluetypes = x.type
    src.ssaflags = x.flag
    src.debuginfo = debuginfo(ir.debuginfo, src.debuginfo, locs, length(x.code))
    n = length(params(ir.body, 1))
    src.slotnames = src.slotnames[1:n]
    src.slotflags = src.slotflags[1:n]
    slottypes = src.slottypes
    if slottypes isa Vector{Any}
        src.slottypes = slottypes[1:n]
    end
    return src
end

function debuginfo(@nospecialize(di), like::DebugInfo, locs::Vector{Int32}, n::Int)
    if di === nothing || di isa DebugInfo
        linetable = di === nothing ? like : di
        def, edges, firstline = like.def, Core.svec(), Int32(0)
    else
        linetable = di.linetable
        def = di.def === nothing ? like.def : di.def
        edges, firstline = Core.svec(di.edges...), di.firstline
    end
    return DebugInfo(def, linetable, edges,
        ccall(:jl_compress_codelocs, Any, (Int32, Any, Int), firstline, locs, n)::String)
end
