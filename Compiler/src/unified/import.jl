# This file is a part of Julia. License is MIT: https://julialang.org/license

# From goto form to regions, without copying code or adding a variable.
#
# 1. `findnodes!`: the code is split into nodes, which are basic blocks, split further after
#    `leave` and `pop_exception`. Then follow the dominator tree and the loops (`cfg.jl`).
# 2. `findcontexts!`: around which code stand which `try` bodies and handlers.
# 3. `placenodes!`: where each node goes. In principle that is the region of its immediate
#    dominator `D`. If it has one incoming edge, it stands at that branch. Otherwise it *follows*:
#    the terminator of `D`, with all that is placed at its branches, goes into a `block`, whose
#    exits lead to it. A header with its loop is placed like one node. A loop with several headers
#    takes the terminator of `D` into its first region, instead of a `block`.
#    Two kinds of nodes are *hoisted* further out: code that has left a `try` must stand after it,
#    and the largest part that has left a loop follows it, as in the source.
# 4. `findvariables!`: of the variables that live from one node to another, where they are live.
#    A value that is defined in a region out of which its user was hoisted is such a variable too.
# 5. `walk!`: one walk over the regions, in the order of the rows. Variables become values on the
#    way. The state is the value of each variable and whether it is defined. *When a region
#    closes, each variable is again what it was when the operation began*. A log of the changes
#    does that, and says at each `exit` which variables the operation has to pass out: those that
#    changed since it began and are live at the target.
#
# The first three steps are in this file, the others in `importrows.jl`.

"Thrown for code that has no `IR`: control flow that no lowering makes, or damaged code."
struct ImportError <: Exception
    msg::String
end

"The code to import, and what is known of it."
struct Code
    stmts::Vector{Any}
    types::Vector{Any}      # empty: not inferred
    flags::Vector{UInt32}
    infos::Vector{Any}      # empty: none
    locs::Vector{Int32}     # three numbers per statement; empty: the number of the statement
    starts::Vector{Int}     # where the basic blocks start, and the end; empty: not known
    blocklabels::Bool       # do jumps name blocks, or statements?
    nslots::Int             # 0: the code has no variables, only arguments
    slotnames::Vector{Symbol}
    slottypes::Vector{Any}  # empty: not known
    sptypes::Any
    states::Any             # what inference knows of the variables, see `slotstate`, or `nothing`
    world::UInt             # in which the globals of inferred code are looked up: that of its inference, or of the caller
    marks::Vector{UInt8}    # what else is known of each statement: `MARK_DEAD` and so on; empty: nothing
end
const MARK_DEAD = 0x01    # control does not get to this statement
const MARK_THROWS = 0x02  # ... or not further
const MARK_COVERED = 0x04 # a `coverage` row comes before it
const NOMARKS = UInt8[]
const NOTYPES = Any[]
const NOSTARTS = Int[]
const NOCODE = Code(NOTYPES, NOTYPES, UInt32[], NOTYPES, NOINTS, NOSTARTS, false, 0, Symbol[], NOTYPES,
    nothing, nothing, UInt(0), NOMARKS)

# How a node ends
const END_JUMP = 0x00   # to `succ1`
const END_BRANCH = 0x01 # a `GotoIfNot`, to `succ1` if it is true
const END_ENTER = 0x02  # an `EnterNode`; `succ2` is the handler, if any
const END_RETURN = 0x03
const END_DEAD = 0x04   # control does not get there, or not further

"The nodes. Node 1 is empty, so the entry has no incoming edges."
struct Nodes
    first::Vector{Int32}    # the first statement of each, and the end
    ending::Vector{UInt8}
    of::Vector{Int32}       # of a statement
    block::Vector{Int32}    # the block that starts with the node, or 0; only for `states`
    phis::Vector{Int32}     # all `PhiNode`s and `PhiCNode`s
    firstphi::Vector{Int32} # those of node `v` are `phis[firstphi[v]:firstphi[v+1]-1]`
    phivalues::Vector{Int32} # see `findphivalues!`
    phioffset::Vector{Int32}
    marked::Vector{Int32}   # of a `loopinfo` statement: its loop, or 0, see `findmarkedloops!`
end

"The body of a `try`, or its handler, around some code."
struct Context
    enter::Int32   # the node that enters the `try`
    handler::Bool
end

"What has been left but still stands around the code: the nodes that enter. See `findcontexts!`."
struct Pending
    left::Vector{Int32}   # `try` bodies
    popped::Vector{Int32} # handlers
    early::Vector{Int32}  # handlers that have ended, but whose exception was not popped
end

"The handlers. All is empty if there is none; the vectors go by nodes, unless something else is said."
struct Handlers
    context::Vector{Int32}    # the innermost context where the node starts, or 0
    contexts::Vector{Context}
    tree::Forest              # the parent of a context is the one around it
    pendings::Vector{Pending}
    pendingof::Vector{Int32}  # where the node starts: its index in `pendings`, or 0 for nothing
    jumpsback::Vector{Bool}   # is it a handler whose `PhiCNode`s also merge jumps back to it?
    stashof::Vector{Int32}    # of an `UpsilonNode`: the statement of its `PhiCNode`
    initial::Vector{Int32}    # of a `PhiCNode`: the `UpsilonNode` before the `EnterNode`
    column::Vector{Int32}     # of a `PhiCNode`: which column of the state it is
    # of the node that enters, filled in by the walk
    row::Vector{Int32}        # the row of the `try`
    exception::Vector{Int32}  # the parameter for the exception
    stashes::Vector{Int32}    # the last stash of variables, in `jumps`
end

"""
A node that stands further out than in the region of its dominator. So values that are defined
between the anchor and the node are not visible to it, nor to what it dominates.
"""
struct Hoist
    node::Int32
    anchor::Int32 # the last node that is visible from here
end

"Where the nodes go. An *owner* is a node, or the number of nodes + a loop."
struct Places
    inline::Vector{Bool}         # does the node stand at the only branch to it?
    lastfollower::Vector{Int32}  # of an owner: the last node that follows it, or 0 ...
    previous::Vector{Int32}      # ... and of a node that follows one: the one before it, or 0
    hoists::Vector{Hoist}
    tree::Forest                 # the parent of a hoist is the one around it
    hoistof::Vector{Int32}       # the innermost hoist around the node, or 0
    size::Vector{Int32}          # how much code the node dominates
    largestexit::Vector{Int32}   # of a loop: the node that follows it because most code is there, or 0
    largestsize::Vector{Int32}
    loopanchor::Vector{Int32}    # of a loop: the last node that is visible to what follows it ...
    loophoist::Vector{Int32}     # ... and the hoist around that
end

# The types `Variables` and `Walk` are in this file for the sake of `Import`.

"A use or an assignment of a variable in a node."
struct Occurrence
    node::Int32
    next::Int32 # the next one of the same variable, or 0
    reset::Bool # a `NewvarNode`, which makes the variable undefined
end

"The variables: first those of the code, by slot number, then the values of the statements."
struct Variables
    column::Vector{Int32}         # of a variable: its column in `live`, or 0
    live::Vector{UInt64}          # a set of columns per node, of `words` words each
    list::Vector{Int32}           # of a column: its variable
    occurrences::Vector{Occurrence}
    lastuse::Vector{Int32}        # of a variable: the last of its uses in `occurrences` ...
    lastassignment::Vector{Int32} # ... and of its assignments
    loopassigns::Vector{Occurrence} # here with a variable in the place of the node
    loopassigned::Vector{Int32}   # of a loop: the last variable in `loopassigns` that it assigns
    assignedin::Vector{Int32}     # of a node: the last variable found to be assigned in it
    tokens::Vector{Int32}         # of a `gc_preserve_end` that names a variable: see `tokenof`
    before::Vector{Int32}         # see `findassignments!`
    after::Vector{Int32}
    work::Vector{Int32}           # nodes where a variable was found to be live
end

"What a variable is: its value, and whether it is defined: `DEFINED`, `UNDEFINED`, or an operand that is a `Bool`."
struct State
    value::Operand
    defined::Operand
end
const DEFINED = Operand(TAG_OTHER | 0x00000010)
const UNDEFINED = Operand(TAG_OTHER | 0x00000011)

"What a variable was before a change in the open region."
struct Change
    variable::Int32
    assigned::Bool # false: only found to be defined
    state::State
    previous::Int32 # the change before it, or 0
end

"What a variable is at an exit."
struct Passed
    variable::Int32
    state::State
end

"A variable that a `param` or `out` row receives. Does another one receive whether it is defined?"
struct Param
    variable::Int32
    both::Bool
end

"A row that leads to a node, or a `stash`, whose operands are known later."
struct Jump
    row::Int32
    next::Int32  # the next one that leads to the same node, or 0
    first::Int32 # its variables: `passed[first:last]`
    last::Int32
end

"What to do next in the walk, see `walk!`."
struct Task
    what::UInt8
    a::Int32
    b::Int32
    region::Int32 # close the open region first, and open this one unless it is `NOREGION`; 0: neither
end

struct Walk
    tasks::Vector{Task}
    value::Vector{Operand}        # of a variable
    defined::Vector{Operand}      # only of variables of the code
    known::Vector{Int32}          # the node for which `knownvalue` holds
    knownvalue::Vector{Operand}   # with the narrower type that the variable has in this node
    changes::Vector{Change}
    lastchange::Vector{Int32}     # of a variable
    opened::Vector{Int32}         # of each open region: the length of `changes` when it was opened
    # by nodes
    joinop::Vector{Int32}         # the operation whose exits lead to it ...
    joinchanges::Vector{Int32}    # ... and the length of `changes` when that began
    jumpsto::Vector{Int32}        # the last of the `jumps` to it
    firstparam::Vector{Int32}     # what a header receives: `params[firstparam[v]:lastparam[v]]`
    lastparam::Vector{Int32}
    # by loops
    region::Vector{Int32}         # its first region
    entry::Vector{NTuple{2,Int32}} # the node and successor by which it is entered, as in `takeedge!`
    # of a loop with several headers: what its first region holds, and the node behind it that it can exit to
    nest::Vector{NTuple{2,Int32}}
    exit::Vector{Int32}
    # the variables that are passed
    jumps::Vector{Jump}
    passed::Vector{Passed}
    params::Vector{Param}
    # of one join
    variables::Vector{Int32}
    place::Vector{Int32}          # of a variable: its index in `variables`, or 0
    states::Vector{State}         # what `variables` are at one of the exits ...
    common::Vector{State}         # ... and at all of them
    undefined::Vector{Bool}
    before::Vector{Int32}         # the number of parameters of a handler before those of a variable
    operands::Vector{Operand}
    phis::Vector{Int32}           # those that stay a join though only one edge leads to them
end

"Where control gets to the start of a node, which is statement `stmt`, variable `slot` is `state`, and somebody may read it."
struct Entry
    stmt::Int32
    slot::Int32
    state::State
end
"""
    Trace(n::Int)

What becomes of the `n` statements of the code and of its variables. An import writes that down if it is asked to, for whoever wants
to see the code itself with what is found out about the rows. Nothing in an `IR` depends on it.

- `first[s]:last[s]`: the rows that are made for statement `s`. If it needs none, `last[s]` is less and `first[s]` is the next row, which
  stands in the same region. Both are 0 if control never gets there.
- `value[s]`: the operand that is the value of the statement, `NOVALUE` if it has none.
- `entries`: what the variables are where the nodes start.
"""
struct Trace
    first::Vector{Int32}
    last::Vector{Int32}
    value::Vector{Operand}
    entries::Vector{Entry}
end
Trace(n::Int) = Trace(zeros(Int32, n), zeros(Int32, n), fill!(Vector{Operand}(undef, n), NOVALUE), Entry[])

"""
The code to import, and the state of the import. Most of it is work space, which `takeimport`
keeps from one import to the next: half of all bodies have only a few statements.
"""
mutable struct Import
    src::Code
    nargs::Int
    b::Builder              # what it makes is work space too, `exactcopy` is the result
    meta::Any               # `nothing`, or a `Vector{Expr}`
    const g::Graph
    const nodes::Nodes
    hastry::Bool
    hasloopinfo::Bool
    const handlers::Handlers
    const places::Places
    nlive::Int              # how many variables are live between nodes ...
    words::Int              # ... and how many words a set of them takes
    const vars::Variables
    searched::Int           # the variable that `vars.before` is about, or 0
    hastokens::Bool         # was there a `gc_preserve_begin`?
    node::Int               # whose statements are visited, or 0 if there is no control flow
    first::Int              # these are its statements
    last::Int
    const walk::Walk
    nothingliteral::Operand # `NOVALUE` until it is needed
    trace::Union{Nothing,Trace}
end

# An empty one of each type, so that the order of the fields does not matter
blank(::Type{T}) where {T} = T(Any[blank(S) for S in T.types]...)
blank(::Type{T}) where {T<:Union{Vector,Graph,Forest,Builder}} = T()
blank(::Type{T}) where {T<:Integer} = zero(T)
blank(::Type{Operand}) = NOVALUE
blank(::Type{Code}) = NOCODE
blank(::Type{Any}) = nothing
blank(::Type{Union{Nothing,Trace}}) = nothing

# One `Import` that nobody uses, or `nothing`. An import that finds none makes its own.
mutable struct SpareImport
    @atomic import_::Any
end
const SPARE_IMPORT = SpareImport(nothing)
takeimport() = (c = swapfield!(SPARE_IMPORT, :import_, nothing, :acquire_release); c isa Import ? c : blank(Import))
function giveimport(c::Import)
    # Some of these can be much larger than the code. Then they are not worth their memory.
    body = c.b.ir.body
    n = max(length(body.stmts), length(body.operands), length(c.vars.live), length(c.walk.passed),
        length(c.vars.loopassigns), length(c.nodes.phivalues))
    issmall = length(c.src.stmts) <= 2000 && n <= 10_000
    c.src = NOCODE
    c.trace = nothing
    empty!(c.b.ir)
    issmall && setfield!(SPARE_IMPORT, :import_, c, :release)
    return nothing
end

"""
    import_ssa(src::CodeInfo, argtypes, sptypes) -> IR

Import optimized code, which has no variables. `argtypes` are the types of its `src.nargs`
arguments, `sptypes` what is known of the static parameters. Neither `src` nor its expressions
are changed, and the `IR` shares nothing with them that it would change.

The location of a row is `(i, 0, 0)` for statement `i` of `src`, and `debuginfo` that of `src`.
"""
import_ssa(src::CodeInfo, argtypes::Vector{Any}, @nospecialize(sptypes)) = import_codeinfo(src, argtypes, sptypes, 0)

"""
    import_slots(src::CodeInfo, argtypes, sptypes, trace=nothing) -> IR

Import code with variables, as it is after lowering or after inference. The variables become
values. In code that is not inferred, types are `Any`, and every load of a global that is no constant
of `Core` is a row: such code does not depend on the world. A new `Trace` for the statements of `src` gets
what becomes of them.
"""
import_slots(src::CodeInfo, argtypes::Vector{Any}, @nospecialize(sptypes), trace::Union{Nothing,Trace}=nothing) =
    import_codeinfo(src, argtypes, sptypes, length(src.slotnames), trace)

function import_codeinfo(src::CodeInfo, argtypes::Vector{Any}, @nospecialize(sptypes), nslots::Int, trace::Union{Nothing,Trace}=nothing)
    types, slottypes = src.ssavaluetypes, src.slottypes
    types isa Vector{Any} || (types = NOTYPES)
    slottypes isa Vector{Any} && !isempty(types) || (slottypes = NOTYPES)
    ir = importcode(Code(src.code, types, src.ssaflags, NOTYPES, NOINTS, NOSTARTS, false, nslots, src.slotnames,
        slottypes, sptypes, nothing, Base.tls_world_age(), NOMARKS), argtypes, trace)
    ir.valid_worlds = src.min_world:src.max_world
    ir.edges = src.edges
    ir.debuginfo = src.debuginfo
    return ir
end

function importcode(src::Code, argtypes::Vector{Any}, trace::Union{Nothing,Trace}=nothing)
    n, nslots = length(src.stmts), src.nslots
    n == 0 && throw(ImportError("no code"))
    length(src.flags) == n && (isempty(src.types) || length(src.types) == n) &&
        (isempty(src.marks) || length(src.marks) == n) ||
        throw(ImportError("not one type and one flag for each statement"))
    c = takeimport()
    c.src = src
    c.nargs = length(argtypes)
    c.b = Builder(empty!(c.b.ir))
    c.meta = nothing
    c.trace = trace
    c.nlive = 0
    c.searched = 0
    c.hastokens = false
    c.nothingliteral = NOVALUE
    value = fill!(resize!(c.walk.value, nslots + n), NOVALUE)
    defined = fill!(resize!(c.walk.defined, nslots), UNDEFINED)
    for i in 1:nslots
        value[i] = UNDEF
    end
    for i in 1:length(argtypes)
        x = rowval(row!(c.b, K_PARAM, 0, argtypes[i], UInt32(0), nothing, NOLOC))
        if i <= nslots
            value[i] = x
            defined[i] = DEFINED
        end
    end
    if findnodes!(c)
        analyze!(c.g)
        c.hasloopinfo && findmarkedloops!(c)
        c.hastry && findcontexts!(c)
        isempty(c.nodes.phis) || findphivalues!(c)
        placenodes!(c)
        findvariables!(c)
        walk!(c)
    else # no control flow
        c.node, c.first, c.last = 0, 1, n
        laststatements!(c, 1, n)
    end
    ir = exactcopy(finish!(c.b))
    ir.sptypes = src.sptypes
    ir.meta = c.meta
    giveimport(c)
    return ir
end

"A copy of what the import made. Its vectors have not grown, so they are no larger than they need to be."
function exactcopy(ir::IR)
    b = ir.body
    body = Body(copy(b.stmts), copy(b.operands), copy(b.literals), copy(b.regions), false)
    return IR(body, copy(ir.type), copy(ir.flag), copy(ir.info), NOCOLUMNS, nothing, nothing, nothing, nothing, nothing)
end
function empty!(ir::IR)
    b = ir.body
    empty!(b.stmts)
    empty!(b.operands)
    empty!(b.literals)
    empty!(b.regions)
    empty!(ir.type)
    empty!(ir.flag)
    empty!(ir.info)
    return ir
end

isinferred(c::Import) = !isempty(c.src.types)
ismarked(c::Import, s::Int, mark::UInt8) = !isempty(c.src.marks) && c.src.marks[s] & mark != 0
iscovered(c::Import, s::Int) = ismarked(c, s, MARK_COVERED)
stmttype(c::Import, s::Int) = isinferred(c) ? c.src.types[s] : Any
function stmtloc(c::Import, s::Int)
    s == 0 && return NOLOC
    locs = c.src.locs
    isempty(locs) && return (s % Int32, Int32(0), Int32(0))
    return (locs[3s-2], locs[3s-1], locs[3s])
end

##############
# 1. the nodes
##############

"Statement `s`, which another one names."
stmtat(c::Import, s::Int) =
    1 <= s <= length(c.src.stmts) ? c.src.stmts[s] : throw(ImportError("a use of a statement that does not exist"))
isleave(@nospecialize(x)) = isa(x, Expr) && x.head === :leave
ispop(@nospecialize(x)) = isa(x, Expr) && x.head === :pop_exception
"Does a statement do nothing but leave a `try` or a handler, or jump?"
isleaving(@nospecialize(x)) = x === nothing || isa(x, GotoNode) || isleave(x) || ispop(x)

"The statements of node `v`."
stmts(c::Import, v::Int) = Int(c.nodes.first[v]):laststmt(c, v)
laststmt(c::Import, v::Int) = Int(c.nodes.first[v+1]) - 1
nodeof(c::Import, s::Int) = Int(c.nodes.of[s])
"The location of the first statement of node `v`."
nodeloc(c::Import, v::Int) = stmtloc(c, Int(c.nodes.first[v]))

# Returns false, and finds nothing, if the statements run from the first to the last.
function findnodes!(c::Import)
    findstarts!(c) || return false
    c.hastry && splitafterpops!(c)
    numbernodes!(c)
    findsuccessors!(c)
    return true
end

"Set `nodes.of` to 1 for each statement that begins a node, and find the phis. Is there any control flow?"
function findstarts!(c::Import)
    code, starts, byblock = c.src.stmts, c.src.starts, c.src.blocklabels
    n = length(code)
    begins = zeros!(c.nodes.of, n)
    phis = empty!(c.nodes.phis)
    begins[1] = 1
    for b in 1:length(starts)-1
        begins[starts[b]] = 1
    end
    split = length(starts) > 2
    phisfrom, lastphi = 1, 0 # only phis and deleted statements (`nothing`) from the one to the other
    c.hastry = c.hasloopinfo = false
    for s in 1:n
        x = code[s]
        if isa(x, Expr) # the usual case
            if x.head !== :leave
                x.head === :loopinfo && (c.hasloopinfo = true)
                continue
            end
        elseif isa(x, PhiNode)
            push!(phis, s)
            split = true
            byblock && continue
            k = s - 1
            while k > lastphi && code[k] === nothing
                k -= 1
            end
            k == lastphi || (phisfrom = k + 1)
            lastphi = s
            # An edge names the last statement of its block. If control falls through from there, nothing
            # else shows that a block begins behind it, see `basic_blocks_starts`.
            for e in x.edges
                phisfrom <= e + 1 <= s && (begins[e+1] = 1)
            end
            continue
        elseif isa(x, GotoIfNot)
            byblock || beginat!(begins, x.dest)
        elseif isa(x, GotoNode)
            byblock || beginat!(begins, x.label)
        elseif isa(x, ReturnNode)
            s == n && continue
        elseif isa(x, EnterNode)
            c.hastry = true
            byblock || x.catch_dest == 0 || beginat!(begins, x.catch_dest)
        else
            isa(x, PhiCNode) && push!(phis, s)
            continue
        end
        split = true
        s < n && (begins[s+1] = 1)
    end
    return split
end
function beginat!(begins::Vector{Int32}, label::Int)
    1 <= label <= length(begins) || throw(ImportError("a jump to a statement that does not exist"))
    begins[label] = 1
    return nothing
end
# Code after a `pop_exception` is in another context, unless it only goes on leaving.
function splitafterpops!(c::Import)
    begins = c.nodes.of
    n = length(begins)
    onlyleaving = true
    for s in n:-1:1
        s < n && begins[s+1] == 1 && (onlyleaving = true)
        x = c.src.stmts[s]
        if !isleaving(x)
            onlyleaving = false
        elseif !onlyleaving && ispop(x)
            begins[s+1] = 1
            onlyleaving = true
        end
        iscovered(c, s) && (onlyleaving = false) # the row for that comes before the statement
    end
    return nothing
end
"From where they begin, number the nodes."
function numbernodes!(c::Import)
    nodes, starts = c.nodes, c.src.starts
    of, phis = nodes.of, nodes.phis
    hasstates = c.src.states !== nothing
    push!(empty!(nodes.first), 1)
    push!(empty!(nodes.firstphi), 1)
    push!(empty!(nodes.block), 0)
    v = k = b = 1 # node, in `phis`, block
    for s in 1:length(of)
        if of[s] != 0
            v += 1
            push!(nodes.first, s)
            while k <= length(phis) && phis[k] < s
                k += 1
            end
            push!(nodes.firstphi, k)
            if hasstates
                while starts[b] < s
                    b += 1
                end
                push!(nodes.block, starts[b] == s ? b : 0)
            end
        end
        of[s] = v
    end
    push!(nodes.first, length(of) + 1)
    push!(nodes.firstphi, length(phis) + 1)
    c.g.n = v
    return nothing
end
"How each node ends, and where control goes from there."
function findsuccessors!(c::Import)
    g = c.g
    ending = zeros!(c.nodes.ending, g.n)
    succ1, succ2 = zeros!(g.succ1, g.n), zeros!(g.succ2, g.n)
    succ1[1] = 2
    for u in 2:g.n
        s = laststmt(c, u)
        x = c.src.stmts[s]
        next = u < g.n ? u + 1 : 0
        if ismarked(c, s, MARK_DEAD | MARK_THROWS)
            ending[u] = END_DEAD
        elseif isa(x, ReturnNode)
            ending[u] = isdefined(x, :val) ? END_RETURN : END_DEAD
        elseif isa(x, GotoNode)
            succ1[u] = nodeat(c, x.label)
        elseif isdead(c, s, x)
            ending[u] = END_DEAD
        elseif isa(x, GotoIfNot)
            cond = knowncondition(c, x.cond)
            dest = nodeat(c, x.dest)
            next == 0 && throw(ImportError("control flows off the end of the code"))
            if c.src.flags[s] & FLAG_NOTHROW != 0
                # Inference knows more than the type of the condition says, for example that `x` is no `Int`.
                cond = isdeadnode(c, dest) ? true : isdeadnode(c, next) ? false : cond
            end
            succ1[u] = cond === false ? dest : next
            if dest != next && cond === nothing # otherwise this only checks the condition
                ending[u] = END_BRANCH
                succ2[u] = dest
            end
        elseif next == 0
            ending[u] = END_DEAD
        else
            succ1[u] = next
            if isa(x, EnterNode)
                handler = x.catch_dest == 0 ? 0 : nodeat(c, x.catch_dest)
                if handler != 0 && (isdeadnode(c, handler) || isdeleted(c, c.src.stmts[c.nodes.first[handler]]))
                    handler = 0 # inference found that nothing throws
                end
                if handler != 0 || isdefined(x, :scope)
                    ending[u] = END_ENTER
                    succ2[u] = handler
                    handler == next && throw(ImportError("a `try` without a body"))
                end
            end
        end
    end
    return nothing
end
"""
Is it known in code with variables that a condition is always true, or always false? Otherwise `nothing`.
Then there is no branch, and what is assigned in a `while true` is assigned behind it.
"""
function knowncondition(c::Import, @nospecialize(x))
    c.src.nslots == 0 && return nothing # optimized code
    isa(x, Bool) && return x
    isa(x, SSAValue) && isinferred(c) || return nothing
    stmtat(c, x.id)
    t = c.src.types[x.id]
    return isa(t, Core.Const) && isa(t.val, Bool) ? t.val : nothing
end
"The node at the target of a jump."
function nodeat(c::Import, label::Int)
    c.src.blocklabels || return nodeof(c, label) # `beginat!` has checked it
    1 <= label < length(c.src.starts) || throw(ImportError("a jump to a block that does not exist"))
    return nodeof(c, c.src.starts[label])
end

"Is it marked that control does not get to node `v`?"
isdeadnode(c::Import, v::Int) = ismarked(c, Int(c.nodes.first[v]), MARK_DEAD)
"Has inference deleted this statement, because control does not get there? It does that in code with variables."
isdeleted(c::Import, @nospecialize(x)) = isa(x, Core.Const) && isinferred(c) && c.src.nslots != 0
# In such code there need not be an `unreachable` after a statement of type `Union{}`.
isdead(c::Import, s::Int, @nospecialize(x)) = isdeleted(c, x) ||
    isinferred(c) && c.src.nslots != 0 && c.src.types[s] === Union{} && (isa(x, Expr) || isa(x, GotoIfNot))

"The indices in `phis` of the `PhiNode`s and `PhiCNode`s of a node."
phisof(c::Import, v::Int) = Int(c.nodes.firstphi[v]):Int(c.nodes.firstphi[v+1])-1
"Does statement `s`, one of `phis`, get its value from the edges to its node `v`?"
mergesedges(c::Import, v::Int, s::Int) = isa(c.src.stmts[s], PhiNode) || c.hastry && c.handlers.jumpsback[v]

"The node from which an edge of a phi comes."
function edgefrom(c::Import, e::Int)
    0 <= e <= (c.src.blocklabels ? length(c.src.starts) - 1 : length(c.src.stmts)) ||
        throw(ImportError("a phi with an edge from nowhere"))
    return e == 0 ? 1 : nodeof(c, c.src.blocklabels ? c.src.starts[e+1] - 1 : e)
end
"Of the two edges that can leave node `u`, the number of the one to node `v`; 0 if there is none."
edgeto(g::Graph, u::Int, v::Int) = g.succ1[u] == v ? 2u - 1 : g.succ2[u] == v ? 2u : 0
"""
For each edge to a node with phis, find which of their values each phi takes. For phi `i` of `phis`
and edge `e`, see `edgeto`, this is `phivalues[phioffset[e]+i]`, or 0 if it takes none.
"""
function findphivalues!(c::Import)
    g, nodes = c.g, c.nodes
    values, offset = empty!(nodes.phivalues), resize!(nodes.phioffset, 2g.n)
    node = 0 # of the phi before
    for i in 1:length(nodes.phis)
        s = Int(nodes.phis[i])
        v = nodeof(c, s)
        isreachable(g, v) || continue
        if v != node
            node = v # and `i` is its first phi
            nphis = length(phisof(c, v))
            for e in edges(g, v)
                offset[edgeto(g, Int(g.source[e]), v)] = length(values) - i + 1
                for _ in 1:nphis
                    push!(values, 0)
                end
            end
        end
        x = c.src.stmts[s]
        isa(x, PhiNode) || continue
        for k in 1:length(x.edges)
            u = edgefrom(c, Int(x.edges[k]))
            e = edgeto(g, u, v)
            e == 0 || !isreachable(g, u) || (values[offset[e]+i] = k)
        end
    end
    return nothing
end
struct PhiValue
    x::Any      # or `UNSET`, or `FROMBODY`
    stmt::Int32 # the statement that has it
end
"""
What phi `i` of `phis`, which stands in node `v`, receives from node `u`. If the phi does not list
that edge, or lists it without a value, there is none: to code generation, both mean `undef`.
"""
function phivalue(c::Import, v::Int, i::Int, u::Int)
    nodes = c.nodes
    x = c.src.stmts[nodes.phis[i]]
    if isa(x, PhiNode)
        k = Int(nodes.phivalues[nodes.phioffset[edgeto(c.g, u, v)]+i])
        k != 0 && isassigned(x.values, k) || return PhiValue(UNSET, 0)
        return PhiValue(quotemark(x.values[k]), laststmt(c, u))
    end
    dominates(c.g, v, u) || return PhiValue(FROMBODY, 0)
    s = lastupsilon(c, x::PhiCNode, v, u)
    y = c.src.stmts[s]::UpsilonNode
    return PhiValue(isdefined(y, :val) ? quotemark(y.val) : UNSET, s)
end
"The last `UpsilonNode` of `x`, a `PhiCNode` in handler `h`, on the only way from `h` to the end of node `u`."
function lastupsilon(c::Import, x::PhiCNode, h::Int, u::Int)
    g = c.g
    while true
        last = 0
        for y in x.values
            isa(y, SSAValue) && isa(stmtat(c, y.id), UpsilonNode) && nodeof(c, y.id) == u && (last = max(last, y.id))
        end
        last == 0 || return last
        # It need not be in the node that jumps: an optimizer can put a block on the edge.
        es = edges(g, u)
        (u == h || length(es) != 1) && break
        d = Int(g.source[first(es)])
        c.nodes.ending[d] == END_ENTER && g.succ2[d] == u && break # the body can have set it as well
        u = d
    end
    throw(ImportError("a jump back to a handler does not set its state"))
end

"""
Find the loop of each `loopinfo`: the innermost one around it in the text of the code, where a loop goes from its header to the jump
back. That jump is there even if control never gets to it. Then there is no loop, and what is said about it must not become a part
of the next one around it.
"""
function findmarkedloops!(c::Import)
    code = c.src.stmts
    marked = zeros!(c.nodes.marked, length(code))
    jumps = NTuple{2,Int}[] # jumps back, and to where: all those around statement `s`, the innermost last
    for s in length(code):-1:1
        x = code[s]
        isdeleted(c, x) && (x = (x::Core.Const).val)
        if isa(x, GotoNode)
            to = c.src.blocklabels ? c.src.starts[x.label] : x.label
            to <= s && push!(jumps, (s, to))
        elseif isa(x, Expr) && x.head === :loopinfo
            while !isempty(jumps) && jumps[end][2] > s
                pop!(jumps)
            end
            isempty(jumps) || (marked[s] = repeatedby(c, nodeof(c, jumps[end][1])))
        end
    end
    return nothing
end
"The loop that ends with node `u`, which jumps back to its header, or 0."
function repeatedby(c::Import, u::Int)
    g = c.g
    isreachable(g, u) && c.nodes.ending[u] === END_JUMP || return 0
    h = Int(g.succ1[u])
    l = Int(g.headerof[h])
    l != 0 && !isirreducible(g, l) && dominates(g, h, u) || return 0
    for e in edges(g, h)
        v = Int(g.source[e])
        v > u && dominates(g, h, v) && return 0 # The loop goes on behind `u`: two with one header are one here.
    end
    return l
end

####################
# 2. handlers
####################

# In goto form, the handlers that are installed and the exceptions that are caught are two
# separate stacks, and lowering may leave an outer `try` before it pops an inner exception.
# - After `leave(outer)` other code can run before `pop_exception(inner)`. It must not run in the
#   body of the outer `try`, so the inner handler ends there too, and the pop has nothing left to do.
# - After `pop_exception(outer)`, before `leave(inner)`, only more leaving may stand. Until the
#   inner one is left, the context remains as it is.
isempty(p::Pending) = isempty(p.left) && isempty(p.popped) && isempty(p.early)
copy(p::Pending) = Pending(copy(p.left), copy(p.popped), copy(p.early))
issame(p::Pending, q::Pending) =
    issameset(p.left, q.left) && issameset(p.popped, q.popped) && issameset(p.early, q.early)
issameset(xs::Vector{Int32}, ys::Vector{Int32}) = length(xs) == length(ys) && all(in(ys), xs)
"Remove one `x`. Was there one?"
function remove!(xs::Vector{Int32}, x::Int32)
    for k in length(xs):-1:1
        xs[k] == x && return (deleteat!(xs, k); true)
    end
    return false
end

function findcontexts!(c::Import)
    g, h = c.g, c.handlers
    context = fill!(resize!(h.context, g.n), -1)
    context[1] = 0
    empty!(h.contexts)
    empty!(h.tree)
    push!(empty!(h.pendings), blank(Pending)) # nearly always the only one
    for v in (h.pendingof, h.row, h.exception, h.stashes)
        zeros!(v, g.n)
    end
    zeros!(h.jumpsback, g.n)
    zeros!(h.stashof, length(c.src.stmts))
    zeros!(h.initial, length(c.src.stmts))
    zeros!(h.column, length(c.src.stmts))
    for v_ in g.order
        v = Int(v_)
        x = context[v]
        now = copy(h.pendings[h.pendingof[v]+1])
        if !(isempty(now.left) && isempty(now.popped))
            for s in stmts(c, v)
                isleaving(c.src.stmts[s]) ||
                    throw(ImportError("code between a `pop_exception` and a `leave` that do not nest"))
            end
        end
        if c.nodes.ending[v] == END_ENTER
            enter!(h, now, v, Int(g.succ1[v]), false)
            if g.succ2[v] != 0
                enter!(h, now, v, Int(g.succ2[v]), true)
                findstate!(c, v, Int(g.succ2[v]))
            end
        else
            x = leave!(c, now, v, x)
            flow!(h, now, Int(g.succ1[v]), x)
            flow!(h, now, Int(g.succ2[v]), x)
        end
    end
    findinitial!(c)
    return nothing
end
"Control enters node `v` in context `x`, with `now` pending."
function flow!(h::Handlers, now::Pending, v::Int, x::Int32)
    v == 0 && return nothing
    if h.context[v] == -1
        h.context[v] = x
        if !isempty(now)
            push!(h.pendings, copy(now))
            h.pendingof[v] = length(h.pendings) - 1
        end
    elseif h.context[v] != x || !issame(now, h.pendings[h.pendingof[v]+1])
        throw(ImportError("a statement can be reached with different handlers"))
    end
    return nothing
end
function enter!(h::Handlers, now::Pending, v::Int, to::Int, handler::Bool)
    push!(h.contexts, Context(v, handler))
    x = length(h.contexts)
    resize!(h.tree, x)
    setparent!(h.tree, x, Int(h.context[v]))
    return flow!(h, now, to, x % Int32)
end
# The context after node `v`, which starts in context `x`
function leave!(c::Import, now::Pending, v::Int, x::Int32)
    h = c.handlers
    for s in stmts(c, v)
        y = c.src.stmts[s]
        isleave(y) || ispop(y) || continue
        for a in (y::Expr).args
            isa(a, SSAValue) && isa(stmtat(c, a.id), EnterNode) || continue
            E = c.nodes.of[a.id]
            c.nodes.ending[E] == END_ENTER || continue # it was not needed
            if isleave(y)
                push!(now.left, E)
                continue
            end
            E in now.early || popexception!(h, now, x, E)
            # this drops the exceptions that were caught later as well
            handler = Int(c.g.succ2[E])
            for k in length(now.early):-1:1
                F = now.early[k]
                (F == E || dominates(c.g, handler, Int(F))) && deleteat!(now.early, k)
            end
        end
    end
    while x != 0
        q = h.contexts[x]
        if remove!(q.handler ? now.popped : now.left, q.enter)
        elseif q.handler && endsearly(h, now, x)
            push!(now.early, q.enter)
        else
            break
        end
        x = h.tree.parent[x]
    end
    return x
end
"The exceptions of `E` and of the handlers inside of it are dropped, in context `x`."
function popexception!(h::Handlers, now::Pending, x::Int32, E::Int32)
    while x != 0
        q = h.contexts[x]
        if q.handler
            q.enter in now.popped || push!(now.popped, q.enter)
            q.enter == E && return nothing
        end
        x = h.tree.parent[x]
    end
    throw(ImportError("a `pop_exception` outside of its handler"))
end
"Is handler `x` in the body of a `try` that has been left?"
function endsearly(h::Handlers, now::Pending, x::Int32)
    while x != 0
        q = h.contexts[x]
        q.handler || return q.enter in now.left
        x = h.tree.parent[x]
    end
    return false
end

"Is node `u` in the body of the `try` that node `E` enters?"
function isinbody(c::Import, u::Int, E::Int)
    h = c.handlers
    body = Int(h.context[c.g.succ1[E]])
    d = depthof(h.tree, body)
    contextdepth(c, u) >= d || return false
    return outermost(x -> h.tree.depth[x] >= d, h.tree, Int(h.context[u])) == body
end
"How many bodies of `try`s and handlers are around the start of node `v`?"
contextdepth(c::Import, v::Int) = c.hastry ? depthof(c.handlers.tree, Int(c.handlers.context[v])) : 0
# The `PhiCNode`s of handler `v`
function findstate!(c::Import, E::Int, v::Int)
    g, h = c.g, c.handlers
    back = false
    for e in edges(g, v)
        u = Int(g.source[e])
        u == E && continue
        dominates(g, v, u) || throw(ImportError("a jump to a handler"))
        back = true
    end
    ncolumns = 0
    for k in phisof(c, v)
        s = c.nodes.phis[k]
        x = c.src.stmts[s]
        isa(x, PhiCNode) || continue
        h.column[s] = ncolumns += 1
        h.jumpsback[v] = back
        for a in x.values
            isa(a, SSAValue) && isa(stmtat(c, a.id), UpsilonNode) || continue
            h.stashof[a.id] == 0 || throw(ImportError("an `UpsilonNode` of two `PhiCNode`s"))
            h.stashof[a.id] = s
        end
    end
    return nothing
end
"The node that enters the `try` in whose handler the `PhiCNode` `phic` stands."
enterof(c::Import, phic::Int) = Int(c.handlers.contexts[c.handlers.context[nodeof(c, phic)]].enter)
# An `UpsilonNode` before the `EnterNode` gives the initial state: the last one, if there are several.
function findinitial!(c::Import)
    g, h = c.g, c.handlers
    for s in 1:length(h.stashof)
        phic = Int(h.stashof[s])
        u = nodeof(c, s)
        phic != 0 && isreachable(g, u) || continue
        E = enterof(c, phic)
        (isinbody(c, u, E) || dominates(g, nodeof(c, phic), u)) && continue
        dominates(g, u, E) && g.loopof[u] == g.loopof[E] ||
            throw(ImportError("an `UpsilonNode` neither in the body of the `try` nor before it"))
        t = Int(h.initial[phic])
        if t == 0 || (nodeof(c, t) == u ? t < s : dominates(g, nodeof(c, t), u))
            h.initial[phic] = s
        end
    end
    return nothing
end

###########
# 3. places
###########

# A loop is placed with all its headers. For a node that is no header, `l` is 0 and it is placed alone.
"How many nodes are placed together?"
ntogether(g::Graph, l::Int) = l == 0 ? 1 : Int(g.firstheader[l+1] - g.firstheader[l])
"The `k`-th of them, for the first one, `v`."
together(g::Graph, v::Int, l::Int, k::Int) = k == 1 ? v : Int(g.headers[g.firstheader[l]+k-1])

"""
Node `d` dominates node `u`. Was `u`, or a node on the way to it, hoisted out of the region in which
the values of `d` stand, so that they are not visible?
"""
function ishidden(c::Import, d::Int, u::Int)
    p = c.places
    function isbelow(x::Int)
        v = Int(p.hoists[x].node)
        return v != d && dominates(c.g, d, v)
    end
    x = Int(p.hoistof[u])
    x != 0 && isbelow(x) || return false
    return !dominates(c.g, d, Int(p.hoists[outermost(isbelow, p.tree, x)].anchor))
end
function hoist!(p::Places, v::Int, anchor::Int, around::Int)
    push!(p.hoists, Hoist(v, anchor))
    x = length(p.hoists)
    resize!(p.tree, x)
    setparent!(p.tree, x, around)
    p.hoistof[v] = x
    return nothing
end

"""
The outermost loop that control has left when it is at node `v`, but not at its dominator; 0 if there
is none. Only loops inside of the context of `v` count.
"""
@inline leftloop(c::Import, v::Int) = c.g.loopof[c.g.idom[v]] == 0 ? 0 : searchleftloop(c, v)
function searchleftloop(c::Import, v::Int)
    g = c.g
    l = Int(g.loopof[g.idom[v]])
    around = Int(g.headerof[v] == 0 ? g.loopof[v] : g.loops.parent[g.headerof[v]])
    l == around && return 0 # the usual case
    loopdepth, depth = depthof(g.loops, around), contextdepth(c, v)
    isleft(k::Int) = g.loops.depth[k] > loopdepth && contextdepth(c, firstheaderof(g, k)) >= depth
    return isleft(l) ? outermost(isleft, g.loops, l) : 0
end

# Is there nothing in node `v` but a `return` or a jump? Then it can stay in the `try` that it leaves.
function onlyleaves(c::Import, v::Int)
    for s in stmts(c, v)
        x = c.src.stmts[s]
        if isa(x, ReturnNode)
            if isdefined(x, :val)
                y = x.val
                (isa(y, SlotNumber) || isa(y, AnyBinding) || isa(y, Expr)) && return false # may throw
            end
        elseif !(x === nothing || isa(x, GotoNode))
            return false
        end
        iscovered(c, s) && return false
    end
    return true
end

function placenodes!(c::Import)
    g, p, context = c.g, c.places, c.handlers.context
    n, nloops = g.n, g.nloops
    zeros!(p.inline, n)
    zeros!(p.hoistof, n)
    zeros!(p.previous, n)
    zeros!(p.lastfollower, n + nloops)
    empty!(p.hoists)
    empty!(p.tree)
    nloops == 0 || findlargestexits!(c)
    resize!(p.loopanchor, nloops)
    resize!(p.loophoist, nloops)
    for k in 2:length(g.order) # A reverse postorder is an order of execution, but for jumps back.
        v = Int(g.order[k])
        l = Int(g.headerof[v])
        l != 0 && firstheaderof(g, l) != v && continue
        D = Int(g.idom[v])
        anchor = owner = D
        if c.hastry && context[v] != context[D] && contextdepth(c, v) <= contextdepth(c, D)
            if l == 0 && length(edges(g, v)) == 1 && onlyleaves(c, v)
                context[v] = context[D]
            else # it follows the outermost `try` that has been left
                anchor = owner = lefttry(c, D, v)
            end
        end
        around = Int(p.hoistof[anchor])
        left = leftloop(c, v)
        nedges = 0
        mustfollow = false
        if l == 0 && left == 0
            nedges = length(edges(g, v))
        else
            for j in 1:ntogether(g, l), e in edges(g, together(g, v, l, j))
                u = Int(g.source[e])
                l != 0 && isbelow(g, l, u) && continue # a jump back
                nedges += 1
                # was the code that leads here moved behind the loop?
                mustfollow = mustfollow || left != 0 && ishidden(c, anchor, u)
            end
        end
        if left != 0 && (mustfollow || p.largestexit[left] == v)
            h = firstheaderof(g, left)
            if owner == D || !dominates(g, anchor, h) || anchor == h # is the loop inside of what is left anyway?
                anchor, around = Int(p.loopanchor[left]), Int(p.loophoist[left])
                owner = n + left
            end
        end
        for j in 1:ntogether(g, l)
            w = together(g, v, l, j)
            owner == D ? (p.hoistof[w] = around) : hoist!(p, w, anchor, around)
        end
        if l != 0
            several = isirreducible(g, l)
            p.loopanchor[l] = several ? anchor : D
            p.loophoist[l] = several ? around : p.hoistof[v]
        end
        if owner == D && nedges == 1 && ntogether(g, l) == 1
            p.inline[v] = true
        else
            p.previous[v] = p.lastfollower[owner]
            p.lastfollower[owner] = v
        end
    end
    return nothing
end

"The node that enters the outermost `try` around `D` that does not stand around `v`."
function lefttry(c::Import, D::Int, v::Int)
    h = c.handlers
    x = h.context[D]
    E = 0
    while x != h.context[v]
        x == 0 && throw(ImportError("a `try` is left on some paths only"))
        E = Int(h.contexts[x].enter)
        x = h.tree.parent[x]
    end
    return E
end

# For each loop the largest part of the code that has left it, 0 if there is only a jump. Without
# this rule the code after a loop would stand inside of it, and that after `k` loops in `k` of them.
function findlargestexits!(c::Import)
    g, p = c.g, c.places
    size = zeros!(p.size, g.n) # without nodes that only jump
    best = zeros!(p.largestsize, g.nloops)
    zeros!(p.largestexit, g.nloops)
    for k in length(g.order):-1:2
        v = g.order[k]
        s = laststmt(c, Int(v))
        if !(c.nodes.first[v] == s && isa(c.src.stmts[s], GotoNode) && !iscovered(c, s))
            size[v] += Int32(1)
        end
        size[g.idom[v]] += size[v]
    end
    for k in 2:length(g.order)
        v = Int(g.order[k])
        left = leftloop(c, v)
        left == 0 && continue
        l = Int(g.headerof[v])
        l != 0 && firstheaderof(g, l) != v && continue
        total = 0
        for j in 1:ntogether(g, l)
            total += Int(size[together(g, v, l, j)])
        end
        if total > best[left]
            best[left] = total
            p.largestexit[left] = v
        end
    end
    return nothing
end
