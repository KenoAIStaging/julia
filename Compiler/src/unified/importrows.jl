# This file is a part of Julia. License is MIT: https://julialang.org/license

# The second half of the import, see `import.jl`: variables and rows.

##############
# 4. variables
##############

# A variable is named by its slot number, or by `nslots + s` for the value of statement `s`.

function islive(c::Import, v::Int, i::Int)
    vars = c.vars
    i <= length(vars.column) || return false
    j = Int(vars.column[i])
    return j != 0 && vars.live[(v-1)*c.words+(j-1)>>6+1] >> ((j - 1) & 63) & 1 != 0
end
"Returns whether column `j` was not live before."
function setlive!(c::Import, v::Int, j::Int)
    live = c.vars.live
    k = (v - 1) * c.words + (j - 1) >> 6 + 1
    bit = UInt64(1) << ((j - 1) & 63)
    live[k] & bit == 0 || return false
    live[k] |= bit
    return true
end

function findvariables!(c::Import)
    g, vars, w = c.g, c.vars, c.walk
    nslots = c.src.nslots
    hoisted = !isempty(c.places.hoists)
    nslots == 0 && !hoisted && return nothing
    n = nslots + (hoisted ? length(c.src.stmts) : 0)
    zeros!(vars.column, n)
    zeros!(vars.lastuse, n)
    zeros!(vars.lastassignment, n)
    empty!(vars.occurrences)
    empty!(vars.list)
    ends = empty!(vars.work)
    for v_ in g.order
        v = Int(v_)
        nslots == 0 && c.places.hoistof[v] == 0 && continue # all values that it uses are visible
        for s in stmts(c, v)
            x = c.src.stmts[s]
            if isa(x, NewvarNode)
                assigned!(c, v, slotid(c, x.slot), true)
            elseif isassignment(x)
                finduses!(c, v, argument(x, 2))
                assigned!(c, v, slotid(c, x.args[1]::SlotNumber), false)
            elseif isa(x, Expr) && x.head === :gc_preserve_end
                push!(ends, s)
            elseif !(isa(x, GotoIfNot) && isdecided(c, s, x))
                finduses!(c, v, x)
            end
        end
    end
    isempty(ends) || findtokens!(c, ends)
    for v in g.order
        findedgeuses!(c, Int(v))
    end
    c.nlive = length(vars.list)
    c.nlive == 0 && return nothing
    c.words = (c.nlive + 63) >> 6
    zeros!(vars.live, c.words * g.n)
    zeros!(vars.loopassigned, g.nloops)
    empty!(vars.loopassigns)
    assignedin = zeros!(vars.assignedin, g.n)
    work = empty!(vars.work)
    for j in 1:c.nlive
        i = Int(vars.list[j])
        k = vars.lastassignment[i]
        while k != 0
            q = vars.occurrences[k]
            assignedin[q.node] = j
            k = q.next
        end
        k = vars.lastuse[i]
        while k != 0
            q = vars.occurrences[k]
            setlive!(c, Int(q.node), j) && push!(work, q.node)
            k = q.next
        end
        while !isempty(work)
            for e in edges(g, Int(pop!(work)))
                u = Int(g.source[e])
                assignedin[u] != j && setlive!(c, u, j) && push!(work, u)
            end
        end
        g.nloops == 0 && continue
        k = vars.lastassignment[i]
        while k != 0
            q = vars.occurrences[k]
            assignedinloops!(c, Int(q.node), i, q.reset)
            k = q.next
        end
    end
    # for the walk
    zeros!(w.place, n)
    zeros!(w.lastchange, n)
    for x in (w.jumpsto, w.joinchanges, w.firstparam, w.lastparam)
        zeros!(x, g.n)
    end
    empty!(w.params)
    empty!(w.jumps)
    empty!(w.passed)
    return nothing
end

slotid(c::Import, x::SlotNumber) =
    1 <= x.id <= c.src.nslots ? x.id : throw(ImportError("a variable that does not exist"))
isassignment(@nospecialize(x)) = isa(x, Expr) && x.head === :(=) && isa(argument(x, 1), SlotNumber)
"The `k`-th argument of `x`, which has to have one."
argument(x::Expr, k::Int) = k <= length(x.args) ? x.args[k] : throw(ImportError("an expression with too few arguments"))

function assigned!(c::Import, v::Int, i::Int, reset::Bool)
    vars = c.vars
    k = vars.lastassignment[i]
    k != 0 && vars.occurrences[k].node == v && vars.occurrences[k].reset >= reset && return nothing
    push!(vars.occurrences, Occurrence(v, k, reset))
    vars.lastassignment[i] = length(vars.occurrences)
    return nothing
end
"Node `v` uses the value that variable `i` has where it starts."
function used!(c::Import, v::Int, i::Int)
    vars = c.vars
    k = vars.lastuse[i]
    k != 0 && vars.occurrences[k].node == v && return nothing
    if k == 0
        push!(vars.list, i)
        vars.column[i] = length(vars.list)
    end
    push!(vars.occurrences, Occurrence(v, k, false))
    vars.lastuse[i] = length(vars.occurrences)
    return nothing
end

"""
Did inference find that `x`, statement `s`, always goes the same way and does not throw? Then nobody reads its
condition. See also `findsuccessors!`.
"""
isdecided(c::Import, s::Int, x::GotoIfNot) = c.src.flags[s] & FLAG_NOTHROW != 0 &&
    (ismarked(c, s + 1, MARK_DEAD) || ismarked(c, x.dest, MARK_DEAD))

"Is an expression more than data: does it use the values that it names?"
usesvalues(head::Symbol) = !(head === :leave || head === :pop_exception || head === :gc_preserve_end ||
    head === :meta || istoplevel(head))
"Expressions that code generation leaves to the interpreter, with all that is in them."
istoplevel(head::Symbol) = head === :toplevel || head === :thunk || head === :module || head === :import ||
    head === :using || head === :export || head === :public || head === :global || head === :const ||
    head === :error || head === :incomplete

function finduses!(c::Import, v::Int, @nospecialize(x))
    if isa(x, SlotNumber)
        i = slotid(c, x)
        k = c.vars.lastassignment[i]
        k != 0 && c.vars.occurrences[k].node == v || used!(c, v, i)
    elseif isa(x, SSAValue)
        usesstatement!(c, v, x.id)
    elseif isa(x, Expr)
        usesvalues(x.head) || return nothing
        for a in x.args
            (isa(a, SSAValue) || isa(a, SlotNumber) || isa(a, Expr) || isa(a, PiNode)) && finduses!(c, v, a)
        end
    elseif isa(x, GotoIfNot)
        finduses!(c, v, x.cond)
    elseif isa(x, ReturnNode) || isa(x, UpsilonNode)
        isdefined(x, :val) && finduses!(c, v, x.val)
    elseif isa(x, PiNode)
        finduses!(c, v, x.val)
    elseif isa(x, EnterNode)
        isdefined(x, :scope) && finduses!(c, v, x.scope)
    end
    return nothing
end
# Only if `v` was hoisted out of a region that the value stands in
function usesstatement!(c::Import, v::Int, s::Int)
    c.places.hoistof[v] == 0 && return nothing
    stmtat(c, s)
    d = nodeof(c, s)
    if isreachable(c.g, d) && dominates(c.g, d, v) && ishidden(c, d, v)
        assigned!(c, d, c.src.nslots + s, false)
        used!(c, v, c.src.nslots + s)
    end
    return nothing
end

"For the `gc_preserve_end`s in statements `ends`, when all assignments are known: the uses, and `tokens`."
function findtokens!(c::Import, ends::Vector{Int32})
    tokens = zeros!(c.vars.tokens, length(c.src.stmts))
    for s_ in ends
        s = Int(s_)
        v = nodeof(c, s)
        d = tokenof(c, s, v, c.src.stmts[s]::Expr)
        tokens[s] = d
        d == 0 || usesstatement!(c, v, d)
    end
    return nothing
end
"""
Which statement makes the token that `x`, a `gc_preserve_end` in statement `s` of node `v`, ends? 0 if
that is not one and the same however control gets here: tokens are never merged. So a handler does not
end what the body of its `try` began. `v` is 0 if there is no control flow.
"""
function tokenof(c::Import, s::Int, v::Int, x::Expr)
    y = isempty(x.args) ? nothing : x.args[1]
    while true
        d = 0
        if isa(y, SSAValue)
            d = y.id
            stmtat(c, d)
        elseif isa(y, SlotNumber)
            d = assignmentbefore(c, s, v, slotid(c, y))
        end
        d == 0 && return 0
        u = v == 0 ? 0 : nodeof(c, d)
        (u == v ? d < s : isreachable(c.g, u) && dominates(c.g, u, v)) || return 0
        y = c.src.stmts[d]
        isassignment(y) && (y = argument(y::Expr, 2))
        isa(y, Expr) && return y.head === :gc_preserve_begin ? d : 0
        s, v = d, u # a copy
    end
end
"""
The assignment of variable `i` that statement `s` of node `v` sees, if it is only one. Otherwise 0, or
one that is not on every way to `s`.
"""
function assignmentbefore(c::Import, s::Int, v::Int, i::Int)
    d = lastassignment(c, (v == 0 ? 1 : Int(c.nodes.first[v])):s-1, i)
    (d != 0 || v == 0) && return d
    k = c.vars.lastassignment[i]
    k == 0 && return 0
    q = c.vars.occurrences[k]
    q.next == 0 && return lastassignment(c, stmts(c, Int(q.node)), i)
    c.searched == i || findassignments!(c, i)
    return max(Int(c.vars.before[v]), 0)
end
"""
Which assignment of variable `i` has control passed last when it gets to a node, and when it leaves it?
This is `before` and `after`, -1 if there can be several or none. `after` is 0 where nothing is assigned.
"""
function findassignments!(c::Import, i::Int)
    g, vars = c.g, c.vars
    c.searched = i
    before, after = zeros!(vars.before, g.n), zeros!(vars.after, g.n)
    k = vars.lastassignment[i]
    while k != 0
        q = vars.occurrences[k]
        after[q.node] = lastassignment(c, stmts(c, Int(q.node)), i)
        k = q.next
    end
    before[1] = -1
    changed = true
    while changed # 0: not known yet
        changed = false
        for v in g.order
            x = before[v]
            for e in edges(g, Int(v))
                x == -1 && break
                u = Int(g.source[e])
                y = c.nodes.ending[u] === END_ENTER && g.succ2[u] == v && isassignedinbody(c, i, u) ? Int32(-1) :
                    after[u] != 0 ? after[u] : before[u]
                x = y == 0 || x == y ? x : x == 0 ? y : Int32(-1)
            end
            changed |= x != before[v]
            before[v] = x
        end
    end
    return nothing
end
function lastassignment(c::Import, range::UnitRange{Int}, i::Int)
    for s in last(range):-1:first(range)
        x = c.src.stmts[s]
        y = isa(x, NewvarNode) ? x.slot : isassignment(x) ? (x::Expr).args[1] : nothing
        isa(y, SlotNumber) && y.id == i && return s
    end
    return 0
end
"Does the body of the `try` that node `E` enters assign variable `i`? Then its handler sees that."
function isassignedinbody(c::Import, i::Int, E::Int)
    k = c.vars.lastassignment[i]
    while k != 0
        q = c.vars.occurrences[k]
        isinbody(c, Int(q.node), E) && return true
        k = q.next
    end
    return false
end

# What phis take is used where the jump is. The initial state of a handler is used at the `EnterNode`.
function findedgeuses!(c::Import, v::Int)
    for i in phisof(c, v)
        s = Int(c.nodes.phis[i])
        mergesedges(c, v, s) || continue
        for e in edges(c.g, v)
            u = Int(c.g.source[e])
            c.src.nslots == 0 && c.places.hoistof[u] == 0 || finduses!(c, u, phivalue(c, v, i, u).x)
        end
    end
    if c.nodes.ending[v] == END_ENTER && c.g.succ2[v] != 0
        for i in phisof(c, Int(c.g.succ2[v]))
            s = c.handlers.initial[c.nodes.phis[i]]
            s == 0 || finduses!(c, v, c.src.stmts[s])
        end
    end
    return nothing
end

# An assignment in the body of a `try` also counts at the handler that receives the variable. The
# body itself need not be on a cycle: if it always throws, the jump back starts in the handler.
function assignedinloops!(c::Import, v::Int, i::Int, reset::Bool)
    assignedinloop!(c, Int(c.g.loopof[v]), i, reset)
    c.hastry || return nothing
    x = Int(c.handlers.context[v])
    while x != 0
        q = c.handlers.contexts[x]
        h = q.handler ? 0 : Int(c.g.succ2[q.enter])
        h != 0 && islive(c, h, i) && assignedinloop!(c, Int(c.g.loopof[h]), i, reset)
        x = Int(c.handlers.tree.parent[x])
    end
    return nothing
end
function assignedinloop!(c::Import, l::Int, i::Int, reset::Bool)
    assigns = c.vars.loopassigns
    while l != 0
        k = Int(c.vars.loopassigned[l])
        if k != 0 && assigns[k].node == i # the variable that was added last
            assigns[k].reset >= reset && return nothing
            assigns[k] = Occurrence(i, assigns[k].next, true)
        else
            push!(assigns, Occurrence(i, k, reset))
            c.vars.loopassigned[l] = length(assigns)
        end
        l = Int(c.g.loops.parent[l])
    end
    return nothing
end

"""
    slotstate(states, block, i) -> (type, maybe undefined), or `nothing`

What inference found out about variable `i` where a block starts. `states` is not `nothing`.
"""
function slotstate end
"""
    narrows(states, from, to)

Is it news that a value of type `from` has type `to`?
"""
narrows(::Nothing, @nospecialize(from), @nospecialize(to)) = from !== to

"The type of variable `i` where node `v` starts, and whether it can be undefined."
function variabletype(c::Import, v::Int, i::Int)
    src = c.src
    isinferred(c) || return Any, true
    i > src.nslots && return src.types[i-src.nslots], false
    if src.states !== nothing && c.nodes.block[v] != 0
        t = slotstate(src.states, Int(c.nodes.block[v]), i)
        t === nothing || return t::Tuple{Any,Bool}
    end
    return isempty(src.slottypes) ? Any : src.slottypes[i], true
end

###############
# 5. the walk #
###############

# Changes of variables

state(c::Import, i::Int) = State(c.walk.value[i], i <= c.src.nslots ? c.walk.defined[i] : DEFINED)
function setstate!(c::Import, i::Int, x::State)
    c.walk.value[i] = x.value
    i <= c.src.nslots && (c.walk.defined[i] = x.defined)
    return nothing
end
"`x` where a value has to stand: whether a variable is defined."
definedvalue!(c::Import, x::Operand) =
    x === DEFINED ? literalval!(c.b, true) : x === UNDEFINED ? literalval!(c.b, false) : x

"From here on, variable `i` is `x`. If not `assigned`, only `x.defined` is new."
function change!(c::Import, i::Int, x::State, assigned::Bool=true)
    w = c.walk
    if c.nlive != 0 && i <= length(c.vars.column) && c.vars.column[i] != 0 # it can be live between nodes
        k = w.lastchange[i]
        if k <= w.opened[end] # the first one in this region
            push!(w.changes, Change(i, assigned, state(c, i), k))
            w.lastchange[i] = length(w.changes)
        elseif assigned && !w.changes[k].assigned
            q = w.changes[k]
            w.changes[k] = Change(q.variable, true, q.state, q.previous)
        end
    end
    setstate!(c, i, x)
    return nothing
end
setvalue!(c::Import, s::Int, x::Operand) =
    c.nlive == 0 ? (c.walk.value[c.src.nslots+s] = x) : change!(c, c.src.nslots + s, State(x, DEFINED))
function openregion!(c::Import, r::Int)
    c.nlive == 0 || push!(c.walk.opened, length(c.walk.changes))
    open!(c.b, r)
    return nothing
end
function closeregion!(c::Import)
    close!(c.b)
    c.nlive == 0 && return nothing
    changes = c.walk.changes
    n = pop!(c.walk.opened)
    while length(changes) > n
        q = pop!(changes)
        setstate!(c, Int(q.variable), q.state)
        c.walk.lastchange[q.variable] = q.previous
    end
    return nothing
end

"Assign a variable of the code, also for the handlers around that need it."
function assign!(c::Import, s::Int, i::Int, x::State)
    change!(c, i, x)
    if c.src.states !== nothing && c.node != 0
        c.walk.known[i] = c.node
        c.walk.knownvalue[i] = x.value
    end
    c.hastry && c.nlive != 0 || return nothing
    h = c.handlers
    y = Int(h.context[c.node])
    while y != 0
        q = h.contexts[y]
        E = Int(q.enter)
        if !q.handler && c.g.succ2[E] != 0 && isreceived(c, Int(c.g.succ2[E]), i)
            row!(c.b, K_STASH, Int(h.row[E]), Any, FLAGS_VALUE, nothing, stmtloc(c, s))
            push!(c.walk.passed, Passed(i, x))
            recordjump!(c, h.stashes, E, length(c.walk.passed))
        end
        y = Int(h.tree.parent[y])
    end
    return nothing
end

"Does handler `h` need variable `i`? Not if inference has found that it is never defined there."
isreceived(c::Import, h::Int, i::Int) = islive(c, h, i) && variabletype(c, h, i)[1] !== Union{}

"The value of a variable of the code that statement `s` reads."
function readvariable!(c::Import, s::Int, i::Int)
    w = c.walk
    q = state(c, i)
    x, d = q.value, q.defined
    # With this flag, inference has found that a variable is defined that the code alone does not prove to be.
    if d === UNDEFINED || d !== DEFINED && !(isinferred(c) && c.src.flags[s] & FLAG_NOTHROW != 0)
        cond = definedvalue!(c, d)
        singlerow!(c, s, K_THROW_UNDEF_IF_NOT, literal!(c.b, c.src.slotnames[i]), cond, Facts(Nothing))
        d === UNDEFINED || change!(c, i, State(x, DEFINED), false)
    end
    x === UNDEF && return nothingvalue!(c) # control does not get here
    (c.src.states === nothing || c.node == 0 || !isrow(x)) && return x
    w.known[i] == c.node && return w.knownvalue[i]
    if islive(c, c.node, i)
        type, _ = variabletype(c, c.node, i)
        if type !== Union{} && narrows(c.src.states, c.b.ir.type[rowof(x)], type)
            x = singlerow!(c, s, K_REFINE, 0, x, Facts(type, FLAGS_VALUE))
        end
    end
    w.known[i] = c.node
    w.knownvalue[i] = x
    return x
end
function nothingvalue!(c::Import)
    c.nothingliteral === NOVALUE && (c.nothingliteral = literalval!(c.b, nothing))
    return c.nothingliteral
end

# Joins

"The last row leads to `lists[v]`, with the variables in `passed` from `first` on."
function recordjump!(c::Import, lists::Vector{Int32}, v::Int, first::Int)
    w = c.walk
    push!(w.jumps, Jump(nrows(c.b.ir.body), lists[v], first, length(w.passed)))
    lists[v] = length(w.jumps)
    return nothing
end
"The last row is an exit to node `v`, or a jump to one of several headers: record what it has to carry."
function passvariables!(c::Import, v::Int)
    w = c.walk
    first = length(w.passed) + 1
    for k in length(w.changes):-1:Int(w.joinchanges[v])+1
        i = Int(w.changes[k].variable)
        if w.changes[k].assigned && w.place[i] == 0 && islive(c, v, i)
            w.place[i] = 1
            push!(w.passed, Passed(i, state(c, i)))
        end
    end
    for k in first:length(w.passed)
        w.place[w.passed[k].variable] = 0
    end
    recordjump!(c, w.jumpsto, v, first)
    return nothing
end

"Add what the jumps in the list pass to `variables`, whose indices are in `place`."
function collectvariables!(c::Import, j::Int32)
    w = c.walk
    while j != 0
        q = w.jumps[j]
        for k in q.first:q.last
            collectvariable!(w, w.passed[k].variable)
        end
        j = q.next
    end
    return nothing
end
function collectvariable!(w::Walk, i::Int32)
    if w.place[i] == 0
        push!(w.variables, i)
        w.place[i] = length(w.variables)
    end
    return nothing
end
"Make `states` those of `variables` at a jump. What it does not pass is as it is now, before the operation."
function loadstates!(c::Import, q::Jump)
    w = c.walk
    resize!(w.states, length(w.variables))
    for k in 1:length(w.variables)
        w.states[k] = state(c, Int(w.variables[k]))
    end
    for k in q.first:q.last
        w.states[w.place[w.passed[k].variable]] = w.passed[k].state
    end
    return nothing
end
"Forget `variables`."
function dropvariables!(c::Import)
    for i in c.walk.variables
        c.walk.place[i] = 0
    end
    empty!(c.walk.variables)
    return nothing
end
function pushstate!(c::Import, x::State, both::Bool)
    push!(c.walk.operands, x.value)
    both && push!(c.walk.operands, definedvalue!(c, x.defined))
    return nothing
end
"Give each row in the list more operands: the states there of the variables in `params[range]`."
function passtojumps!(c::Import, j::Int32, range::UnitRange{Int})
    w = c.walk
    while j != 0
        q = w.jumps[j]
        loadstates!(c, q)
        append!(w.operands, operands(c.b.ir.body, Int(q.row)))
        for k in range
            pushstate!(c, w.states[w.place[w.params[k].variable]], w.params[k].both)
        end
        setoperands!(c.b, Int(q.row), w.operands)
        empty!(w.operands)
        j = q.next
    end
    return nothing
end

"After the rows for the phis of `v`: those for its variables, and what the exits of `X` give them."
function joinvariables!(c::Import, v::Int, X::Int)
    w = c.walk
    (c.nlive == 0 || w.jumpsto[v] == 0) && return nothing
    collectvariables!(c, w.jumpsto[v])
    n = length(w.variables)
    n == 0 && return nothing
    comparejumps!(c, w.jumpsto[v])
    first = length(w.params) + 1
    for k in 1:n
        i = Int(w.variables[k])
        x = w.common[k]
        type, maybe = variabletype(c, v, i)
        if x.defined === UNDEFINED || type === Union{} && i <= c.src.nslots
            w.common[k] = State(UNDEF, UNDEFINED) # the value of a statement is a row even if nothing uses it
            continue
        end
        both = maybe && x.defined !== DEFINED
        if both || x.value === SEVERAL || x.value === UNDEF || isrow(x.value) && rowof(x.value) > X
            push!(w.params, Param(i, both))
        else
            w.common[k] = State(x.value, DEFINED)
        end
    end
    range = first:length(w.params)
    isempty(range) || passtojumps!(c, w.jumpsto[v], range)
    j = first
    for k in 1:n
        i = w.variables[k]
        if j <= last(range) && w.params[j].variable == i
            bindvariable!(c, K_OUT, v, w.params[j], w.common[k].value)
            j += 1
        else
            change!(c, Int(i), w.common[k])
        end
    end
    resize!(w.params, first - 1)
    dropvariables!(c)
    return nothing
end
"Make `common` what each of `variables` is at all jumps in the list, with `SEVERAL` for what differs."
function comparejumps!(c::Import, j::Int32)
    w = c.walk
    loadstates!(c, w.jumps[j])
    common = append!(empty!(w.common), w.states)
    j = w.jumps[j].next
    while j != 0
        loadstates!(c, w.jumps[j])
        for k in 1:length(common)
            x, y = common[k], w.states[k]
            common[k] = State(x.value === NOVALUE || y.value === NOVALUE ? NOVALUE : # see `chooseparam!`
                issame(c.b.ir.body, x.value, y.value) ? x.value : SEVERAL,
                x.defined === y.defined ? x.defined : SEVERAL)
        end
        j = w.jumps[j].next
    end
    return nothing
end
"""
Append the `param` or `out` rows for a variable of node `v`, and give it their value. If that is always the row
`x`, they have the type of `x`, and `readvariable!` makes a `refine` of what inference knows more at this place. For
the type of a join is no promise, while this holds wherever control gets.
"""
function bindvariable!(c::Import, k::Kind, v::Int, p::Param, x::Operand=SEVERAL)
    type, _ = variabletype(c, v, Int(p.variable))
    if isrow(x) && c.src.states !== nothing && p.variable <= c.src.nslots
        S = c.b.ir.type[rowof(x)]
        type !== Union{} && narrows(c.src.states, S, type) && (type = S)
    end
    loc = nodeloc(c, v)
    x = rowval(row!(c.b, k, 0, type, FLAGS_VALUE, nothing, loc))
    defined = !p.both ? DEFINED : rowval(row!(c.b, k, 0, isinferred(c) ? Bool : Any, FLAGS_VALUE, nothing, loc))
    change!(c, Int(p.variable), State(x, defined))
    return nothing
end

# Loops

"Decide which variables header `h` receives, of those that are assigned in its loop."
function chooseparams!(c::Import, h::Int, l::Int)
    c.nlive == 0 && return nothing
    c.walk.firstparam[h] = length(c.walk.params) + 1
    k = Int(c.vars.loopassigned[l])
    while k != 0
        q = c.vars.loopassigns[k]
        chooseparam!(c, h, Int(q.node), q.reset || state(c, Int(q.node)).defined !== DEFINED)
        k = Int(q.next)
    end
    c.walk.lastparam[h] = length(c.walk.params)
    return nothing
end
function chooseparam!(c::Import, h::Int, i::Int, maybeundefined::Bool)
    if islive(c, h, i) && !istoken(c, i) # so the header has no value for a token
        _, maybe = variabletype(c, h, i)
        push!(c.walk.params, Param(i, maybe && maybeundefined))
    end
    return nothing
end
"Is variable `i` the token that a `gc_preserve_begin` makes? Only an `exit` can carry that."
function istoken(c::Import, i::Int)
    i > c.src.nslots || return false
    x = c.src.stmts[i-c.src.nslots]
    isassignment(x) && (x = (x::Expr).args[2])
    return isa(x, Expr) && x.head === :gc_preserve_begin
end
"The variables that header `h` receives, in `params`; empty if they are not chosen yet."
paramsof(c::Import, h::Int) =
    c.nlive == 0 || c.walk.firstparam[h] == 0 ? (1:0) : Int(c.walk.firstparam[h]):Int(c.walk.lastparam[h])
"The last row leads to header `h`, whose variables are chosen."
function passparams!(c::Import, h::Int)
    for k in paramsof(c, h)
        p = c.walk.params[k]
        x = state(c, Int(p.variable))
        operand!(c.b, x.value)
        p.both && operand!(c.b, definedvalue!(c, x.defined))
    end
    return nothing
end

"""
The first region of a loop with several headers is complete. A header also receives what changed
there before a jump to it, so only now it is known what the headers receive.
"""
function chooseheaderparams!(c::Import, l::Int)
    c.nlive == 0 && return nothing
    g, w = c.g, c.walk
    k = Int(c.vars.loopassigned[l])
    while k != 0
        collectvariable!(w, c.vars.loopassigns[k].node)
        k = Int(c.vars.loopassigns[k].next)
    end
    for m in headers(g, l)
        collectvariables!(c, w.jumpsto[g.headers[m]])
    end
    undefined = undefinednow!(c)
    k = Int(c.vars.loopassigned[l])
    while k != 0
        q = c.vars.loopassigns[k]
        q.reset && (undefined[w.place[q.node]] = true)
        k = Int(q.next)
    end
    for m in headers(g, l)
        maybeundefined!(w, w.jumpsto[g.headers[m]])
    end
    for m in headers(g, l)
        h = Int(g.headers[m])
        w.firstparam[h] = length(w.params) + 1
        for k in 1:length(w.variables)
            chooseparam!(c, h, Int(w.variables[k]), undefined[k])
        end
        w.lastparam[h] = length(w.params)
        passtojumps!(c, w.jumpsto[h], paramsof(c, h))
    end
    dropvariables!(c)
    return nothing
end
"Make `undefined` say which of `variables` need not be defined here."
function undefinednow!(c::Import)
    w = c.walk
    undefined = resize!(w.undefined, length(w.variables))
    for k in 1:length(undefined)
        undefined[k] = state(c, Int(w.variables[k])).defined !== DEFINED
    end
    return undefined
end
"Set `undefined` for each of `variables` that a jump in the list passes and that need not be defined there."
function maybeundefined!(w::Walk, j::Int32)
    while j != 0
        q = w.jumps[j]
        for k in q.first:q.last
            p = w.passed[k]
            p.state.defined === DEFINED || (w.undefined[w.place[p.variable]] = true)
        end
        j = q.next
    end
    return nothing
end

# Handlers

"""
The body of the `try` that node `E` enters is complete. Its state is what was assigned there and is
live at the handler: give the `try` the initial values, each `stash` one new value, and append the
parameters of the handler.
"""
function bindstate!(c::Import, E::Int)
    w = c.walk
    j = c.nlive == 0 ? Int32(0) : c.handlers.stashes[E]
    j == 0 && return nothing
    T = Int(c.handlers.row[E])
    h = Int(c.g.succ2[E])
    noperands(c.b.ir.body, T) == 1 || throw(ImportError("a `try` with both variables and `PhiCNode`s"))
    collectvariables!(c, j)
    n = length(w.variables)
    undefined = undefinednow!(c)
    maybeundefined!(w, j)
    push!(w.operands, operand(c.b.ir.body, T, 1))
    before = zeros!(w.before, n)
    for k in 1:n
        i = Int(w.variables[k])
        _, maybe = variabletype(c, h, i)
        undefined[k] = undefined[k] && maybe
        before[k] = length(w.operands) - 1
        pushstate!(c, state(c, i), undefined[k])
    end
    setoperands!(c.b, T, w.operands)
    while j != 0
        q = w.jumps[j]
        p = w.passed[q.first]
        k = w.place[p.variable]
        push!(empty!(w.operands), columnval(before[k] + 1), p.state.value)
        undefined[k] && push!(w.operands, columnval(before[k] + 2), definedvalue!(c, p.state.defined))
        setoperands!(c.b, Int(q.row), w.operands)
        j = q.next
    end
    empty!(w.operands)
    for k in 1:n
        bindvariable!(c, K_PARAM, h, Param(w.variables[k], undefined[k]))
    end
    dropvariables!(c)
    return nothing
end

# Regions

# What to do next in the walk
const DO_NODE = 0x00        # node
const DO_FOLLOW = 0x01      # node, after the operation whose exits lead to it
const DO_HEADER = 0x02      # node, which is a header, at the start of its region
const DO_EDGE = 0x03        # node and which successor: go there
const DO_NEST = 0x04        # owner and the last of its followers that are still to come
const DO_HANDLER = 0x05     # node that enters the `try`, at the start of its handler
const DO_HEADERS = 0x06     # loop with several headers, whose first region is complete
const DO_EXIT = 0x07        # operation
const DO_UNREACHABLE = 0x08
const NOREGION = -1

next!(c::Import, what::UInt8, a::Int=0, b::Int=0; region::Int=0) =
    (push!(c.walk.tasks, Task(what, a, b, region)); nothing)

function walk!(c::Import)
    g, w = c.g, c.walk
    zeros!(w.joinop, g.n)
    zeros!(w.region, g.nloops)
    zeros!(w.exit, g.nloops)
    fill!(resize!(w.entry, g.nloops), (Int32(0), Int32(0)))
    resize!(w.nest, g.nloops)
    empty!(w.changes)
    push!(empty!(w.opened), 0)
    if c.src.states !== nothing
        zeros!(w.known, c.src.nslots)
        resize!(w.knownvalue, c.src.nslots)
    end
    empty!(w.tasks)
    next!(c, DO_NODE, 1)
    while !isempty(w.tasks)
        t = pop!(w.tasks)
        a, b = Int(t.a), Int(t.b)
        if t.region != 0
            closeregion!(c)
            t.region == NOREGION || openregion!(c, Int(t.region))
        end
        if t.what === DO_NODE
            visitnode!(c, a)
        elseif t.what === DO_EDGE
            takeedge!(c, a, b)
        elseif t.what === DO_FOLLOW
            l = Int(g.headerof[a])
            bindphis!(c, a, K_OUT)
            joinvariables!(c, a, Int(w.joinop[a]))
            l == 0 ? visitnode!(c, a) : nest!(c, g.n + l)
        elseif t.what === DO_HEADER
            enterheader!(c, a)
        elseif t.what === DO_NEST
            nest!(c, a, b)
        elseif t.what === DO_HANDLER
            h = Int(g.succ2[a])
            c.handlers.exception[a] = row!(c.b, K_PARAM, 0, Any, FLAGS_VALUE, nothing, nodeloc(c, h))
            for i in phisof(c, h)
                s = Int(c.nodes.phis[i])
                isa(c.src.stmts[s], PhiCNode) && bindphi!(c, s, K_PARAM)
            end
            bindstate!(c, a)
            takeedge!(c, a, 2)
        elseif t.what === DO_HEADERS
            chooseheaderparams!(c, a)
            openregion!(c, Int(w.region[a]) + 1)
            enterheader!(c, firstheaderof(g, a))
        elseif t.what === DO_EXIT
            row!(c.b, K_EXIT, a)
        else
            row!(c.b, K_UNREACHABLE, 0, Union{})
        end
    end
    return nothing
end

"The statements of node `v` are visited, or one of its edges."
function setnode!(c::Import, v::Int)
    c.node, c.first, c.last = v, Int(c.nodes.first[v]), laststmt(c, v)
    return nothing
end
"The statements of node `v` and all that follows from its terminator."
function visitnode!(c::Import, v::Int)
    setnode!(c, v)
    c.trace === nothing || traceentry!(c, c.trace, v)
    lo, hi = c.first, c.last
    k = c.nodes.ending[v]
    if k === END_BRANCH || k === END_ENTER
        statements!(c, lo, hi - 1)
        iscovered(c, hi) && coverage!(c, hi)
        c.trace === nothing || k === END_BRANCH || lo == hi || traceenter!(c, c.trace, v)
        return nest!(c, v)
    elseif k === END_JUMP
        statements!(c, lo, hi)
        takeedge!(c, v, 1)
    else
        laststatements!(c, lo, hi)
    end
    return nothing
end
"The variables where node `v` starts, for `trace`."
function traceentry!(c::Import, trace::Trace, v::Int)
    for i in 1:c.src.nslots
        islive(c, v, i) && push!(trace.entries, Entry(c.first % Int32, i % Int32, state(c, i)))
    end
    return nothing
end
"The same where node `v` enters a `try`: in the lowered code a block starts there. Its body or the handler may read a variable that `v` assigns."
function traceenter!(c::Import, trace::Trace, v::Int)
    body, handler = Int(c.g.succ1[v]), Int(c.g.succ2[v])
    for i in 1:c.src.nslots
        islive(c, body, i) || handler != 0 && islive(c, handler, i) || continue
        push!(trace.entries, Entry(c.last % Int32, i % Int32, state(c, i)))
    end
    return nothing
end
"The rows from `first` to the last one are those of statement `s`, for `trace`."
function tracestatement!(c::Import, trace::Trace, s::Int, first::Int)
    trace.first[s] = first
    trace.last[s] = nrows(c.b.ir.body)
    trace.value[s] = c.walk.value[c.src.nslots+s]
    return nothing
end

"Header `v` at the start of its region."
function enterheader!(c::Import, v::Int)
    bindphis!(c, v, K_PARAM)
    for k in paramsof(c, v)
        bindvariable!(c, K_PARAM, v, c.walk.params[k])
    end
    return visitnode!(c, v)
end

"The operand for what phi `i` of node `v` receives from node `u`, see `phivalue`."
function phioperand!(c::Import, v::Int, i::Int, u::Int)
    y = phivalue(c, v, i, u)
    y.x === UNSET && return UNDEF
    y.x === FROMBODY && return c.walk.value[c.src.nslots+c.nodes.phis[i]]
    return operand!(c, Int(y.stmt), y.x)
end
"Put what the phis of node `v` receive from node `u` at the end of the table of operands, see `operands!`."
function phioperands!(c::Import, v::Int, u::Int)
    start = noperands(c)
    n = 0
    for i in phisof(c, v)
        s = Int(c.nodes.phis[i])
        mergesedges(c, v, s) || continue
        start = pushoperand!(c, start, n, phioperand!(c, v, i, u))
        n += 1
    end
    return start
end
function bindphi!(c::Import, s::Int, k::Kind)
    setvalue!(c, s, rowval(row!(c.b, k, 0, stmttype(c, s), c.src.flags[s], nothing, stmtloc(c, s))))
    return nothing
end
function bindphis!(c::Import, v::Int, k::Kind)
    for i in phisof(c, v)
        s = Int(c.nodes.phis[i])
        mergesedges(c, v, s) && bindphi!(c, s, k)
    end
    return nothing
end

"Control goes from node `u` to its successor `side`. That stands here if this is the only way to it."
function takeedge!(c::Import, u::Int, side::Int)
    g, w = c.g, c.walk
    v = Int(side == 1 ? g.succ1[u] : g.succ2[u])
    l = Int(g.headerof[v])
    setnode!(c, u)
    if c.places.inline[v] && !(l != 0 && dominates(g, v, u))
        if l != 0
            w.entry[l] = (u % Int32, side % Int32) # tuples cannot be converted before inference exists
            next!(c, DO_NEST, g.n + l, Int(c.places.lastfollower[g.n+l]))
        else
            isempty(phisof(c, v)) || onlyedge!(c, v, u)
            next!(c, DO_NODE, v)
        end
        return nothing
    end
    start = phioperands!(c, v, u)
    loc = stmtloc(c, c.last)
    if l != 0 && (isirreducible(g, l) || dominates(g, v, u))
        r = Int(w.region[l])
        if isirreducible(g, l) # the first region is no header
            hs = headers(g, l)
            r += 1 + subtree(g, g.headers, hs, v) - first(hs)
        end
        row!(c.b, K_CONTINUE, lastoperands(c, start), r, Any, UInt32(0), nothing, loc)
        if isirreducible(g, l) && c.nlive != 0 && w.firstparam[v] == 0
            passvariables!(c, v)
        else
            passparams!(c, v)
        end
    else
        w.joinop[v] == 0 && throw(ImportError("the code after a `try` or loop cannot be left there"))
        row!(c.b, K_EXIT, lastoperands(c, start), Int(w.joinop[v]), Any, UInt32(0), nothing, loc)
        c.nlive == 0 || passvariables!(c, v)
    end
    return nothing
end

"""
The phis of node `v`, to which only node `u` leads, are what they receive. If the type of a phi says
more, it is still a join, with one `exit`. For that type holds only where the value is used: an
optimizer narrows it to what the uses need. A `refine` is a promise that it holds wherever control
gets, so there is none.
"""
function onlyedge!(c::Import, v::Int, u::Int)
    start, n = noperands(c), 0
    joins = empty!(c.walk.phis)
    for i in phisof(c, v)
        s = Int(c.nodes.phis[i])
        mergesedges(c, v, s) || continue
        x = phioperand!(c, v, i, u)
        if x === UNDEF || isrow(x) && saysmore(stmttype(c, s), c.b.ir.type[rowof(x)])
            start = pushoperand!(c, start, n, x)
            n += 1
            push!(joins, s % Int32)
        else
            setvalue!(c, s, x)
        end
    end
    n == 0 && return nothing
    joinofone!(c, start, n, nodeloc(c, v))
    for s in joins
        bindphi!(c, Int(s), K_OUT)
    end
    return nothing
end
"A `block` that gives the `n` operands after the first `start` in the table to the `out` rows, which have to follow."
function joinofone!(c::Import, start::Int, n::Int, loc::NTuple{3,Int32})
    xs = Operands(c.b.ir.body.operands, start, n)
    X, rs = operation!(c.b, K_BLOCK, 1, 0, UInt32(0), loc)
    open!(c.b, first(rs))
    row!(c.b, K_EXIT, xs, X, Any, UInt32(0), nothing, loc)
    close!(c.b)
    return nothing
end

"The exits of operation `X`, which begins now, lead to node `v`, which comes after it."
function leadsto!(c::Import, X::Int, v::Int)
    c.walk.joinop[v] = X
    c.nlive == 0 || (c.walk.joinchanges[v] = length(c.walk.changes))
    return nothing
end

"""
The operation of owner `o`, that is the terminator of a node or a loop, with its followers up to
node `v`. Each follows a `block` with all that comes before it, but the first can follow the operation
itself. If a follower is a loop with several headers, all that comes before is in its first region.
"""
function nest!(c::Import, o::Int, v::Int=Int(c.places.lastfollower[o]))
    g, p, w = c.g, c.places, c.walk
    several(v::Int) = (l = Int(g.headerof[v]); l != 0 && isirreducible(g, l) ? l : 0)
    while v != 0
        u = Int(p.previous[v])
        l = several(v)
        if l != 0
            w.nest[l] = (o % Int32, u % Int32)
            o = g.n + l
            v = Int(p.lastfollower[o])
            continue
        end
        u == 0 && break
        next!(c, DO_FOLLOW, v; region=NOREGION)
        l = several(u)
        if l != 0 && p.lastfollower[g.n+l] == 0
            w.exit[l] = v # that loop holds all that comes before
        else
            X, rs = operation!(c.b, K_BLOCK, 1)
            leadsto!(c, X, v)
            openregion!(c, first(rs))
        end
        v = u
    end
    # the operation, and node `v` after it if there is one
    if o > g.n
        openloop!(c, o - g.n, v)
    elseif c.nodes.ending[o] === END_BRANCH
        openbranch!(c, o, v)
    else
        opentry!(c, o, v)
    end
    return nothing
end
"What comes after operation `X`: node `v`, or nothing if that is 0."
function follow!(c::Import, X::Int, v::Int)
    if v == 0
        next!(c, DO_UNREACHABLE; region=NOREGION)
    else
        leadsto!(c, X, v)
        next!(c, DO_FOLLOW, v; region=NOREGION)
    end
    return nothing
end

function openbranch!(c::Import, u::Int, v::Int)
    g = c.g
    s = laststmt(c, u)
    from = nrows(c.b.ir.body) + 1
    cond = operand!(c, s, (c.src.stmts[s]::GotoIfNot).cond)
    X, rs = operation!(c.b, K_IF, 2, 0, c.src.flags[s], stmtloc(c, s))
    c.trace === nothing || tracestatement!(c, c.trace, s, from)
    operand!(c.b, cond)
    if v != 0
        follow!(c, X, v)
        next!(c, DO_EDGE, u, 2; region=rs[2])
        openregion!(c, rs[1])
        return takeedge!(c, u, 1)
    end
    # Nothing joins the two sides. One goes into its arm: a side that only jumps, or the smaller
    # one. The other goes on after the `if`, so that guards and `elseif` do not nest.
    a, b, inline = Int(g.succ1[u]), Int(g.succ2[u]), c.places.inline
    inarm = !inline[a] ? 1 : !inline[b] ? 2 : domsize(g, a) <= domsize(g, b) ? 1 : 2
    next!(c, DO_EDGE, u, 3 - inarm; region=NOREGION)
    inarm == 2 ? next!(c, DO_EDGE, u, 2; region=rs[2]) : next!(c, DO_EXIT, X; region=rs[2])
    openregion!(c, rs[1])
    inarm == 1 ? takeedge!(c, u, 1) : row!(c.b, K_EXIT, X)
    return nothing
end
domsize(g::Graph, v::Int) = g.domlast[v] - g.domfirst[v]

function openloop!(c::Import, l::Int, v::Int)
    g, w = c.g, c.walk
    hs = headers(g, l)
    if isirreducible(g, l)
        X, rs = operation!(c.b, K_ANYLOOP, length(hs) + 1)
        w.region[l] = first(rs)
        w.exit[l] == 0 ? follow!(c, X, v) : leadsto!(c, X, Int(w.exit[l])) # `nest!` has said what follows
        for k in length(hs):-1:1
            h = Int(g.headers[hs[k]])
            leadsto!(c, X, h)
            k == 1 || next!(c, DO_HEADER, h; region=rs[k+1])
        end
        next!(c, DO_HEADERS, l; region=NOREGION)
        openregion!(c, rs[1])
        next!(c, DO_NEST, Int(w.nest[l][1]), Int(w.nest[l][2])) # a task, so that the depth of the stack is limited
        return nothing
    end
    h = Int(g.headers[first(hs)])
    chooseparams!(c, h, l)
    u, side = w.entry[l]
    if u != 0
        start = phioperands!(c, h, Int(u))
    else # the header follows an operation, whose `out` rows are its phis
        start = noperands(c)
        for i in phisof(c, h)
            s = Int(c.nodes.phis[i])
            mergesedges(c, h, s) && push!(c.b.ir.body.operands, c.walk.value[c.src.nslots+s])
        end
    end
    X, rs = operation!(c.b, K_ANYLOOP, 1, 0, UInt32(0), nodeloc(c, h), lastoperands(c, start))
    passparams!(c, h)
    w.region[l] = first(rs)
    follow!(c, X, v)
    openregion!(c, first(rs))
    return enterheader!(c, h)
end

function opentry!(c::Import, E::Int, v::Int)
    s = laststmt(c, E)
    x = c.src.stmts[s]::EnterNode
    h = Int(c.g.succ2[E])
    from = nrows(c.b.ir.body) + 1
    scope = isdefined(x, :scope) ? operand!(c, s, x.scope) : UNDEF
    start = noperands(c)
    push!(c.b.ir.body.operands, scope)
    n = 1
    for i in (h == 0 ? (1:0) : phisof(c, h))
        phic = Int(c.nodes.phis[i])
        isa(c.src.stmts[phic], PhiCNode) || continue
        t = Int(c.handlers.initial[phic])
        y = t == 0 ? nothing : c.src.stmts[t]::UpsilonNode
        z = y !== nothing && isdefined(y, :val) ? operand!(c, t, y.val) : UNDEF
        start = pushoperand!(c, start, n, z)
        n += 1
    end
    X, rs = operation!(c.b, K_TRY, h == 0 ? 1 : 2, 0, c.src.flags[s], stmtloc(c, s), lastoperands(c, start))
    c.trace === nothing || tracestatement!(c, c.trace, s, from)
    c.handlers.row[E] = X
    follow!(c, X, v)
    h == 0 || next!(c, DO_HANDLER, E; region=rs[2])
    openregion!(c, rs[1])
    return takeedge!(c, E, 1)
end

# Statements

"What is known of a statement, for the rows that are made for it."
struct Facts
    type::Any
    flag::UInt32
    info::Any
end
Facts(@nospecialize(type), flag::UInt32=UInt32(0)) = Facts(type, flag, nothing)
facts(c::Import, s::Int) = Facts(stmttype(c, s), c.src.flags[s], isempty(c.src.infos) ? nothing : c.src.infos[s])

"The statements of a node behind which control does not go on, up to the first that always throws."
function laststatements!(c::Import, lo::Int, hi::Int)
    s = lo
    while s < hi && !ismarked(c, s, MARK_DEAD | MARK_THROWS)
        s += 1
    end
    statements!(c, lo, ismarked(c, s, MARK_DEAD) ? s - 1 : s)
    if ismarked(c, s, MARK_DEAD | MARK_THROWS) || !isa(c.src.stmts[s], ReturnNode)
        row!(c.b, K_UNREACHABLE, 0, Union{}, FLAG_NOTHROW, nothing, stmtloc(c, s))
    end
    return nothing
end
"The row that counts that control gets to statement `s`."
coverage!(c::Import, s::Int) = row!(c.b, K_COVERAGE, 0, Nothing, UInt32(0), nothing, stmtloc(c, s))

function statements!(c::Import, lo::Int, hi::Int)
    code = c.src.stmts
    for s in lo:hi
        x = code[s]
        iscovered(c, s) && coverage!(c, s)
        from = c.trace === nothing ? 0 : nrows(c.b.ir.body) + 1
        if isa(x, Expr)
            y = x.head === :(=) ? assignment!(c, s, x) : expression!(c, s, x, facts(c, s))
            setvalue!(c, s, y === NOVALUE ? nothingvalue!(c) : y)
        elseif isa(x, ReturnNode)
            if isdefined(x, :val)
                singlerow!(c, s, K_RETURN, 0, operand!(c, s, x.val), Facts(stmttype(c, s), c.src.flags[s]))
            else
                row!(c.b, K_UNREACHABLE, 0, Union{}, c.src.flags[s], nothing, stmtloc(c, s))
            end
        elseif x === nothing
            setvalue!(c, s, nothingvalue!(c))
        elseif !(isa(x, GotoNode) || isa(x, PhiNode))
            otherstatement!(c, s, x)
        end
        c.trace === nothing || tracestatement!(c, c.trace, s, from)
    end
    return nothing
end

function otherstatement!(c::Import, s::Int, @nospecialize(x))
    if isa(x, PiNode)
        type = isinferred(c) ? c.src.types[s] : x.typ
        y = singlerow!(c, s, K_REFINE, 0, operand!(c, s, x.val), Facts(type, c.src.flags[s]))
    elseif isa(x, AnyBinding)
        y = getglobal!(c, s, x, facts(c, s))
    elseif isa(x, NewvarNode)
        return assign!(c, s, slotid(c, x.slot), State(UNDEF, UNDEFINED))
    elseif isa(x, UpsilonNode)
        return stash!(c, s, x)
    elseif isa(x, PhiCNode)
        c.walk.value[c.src.nslots+s] === NOVALUE || return nothing
        # Not in a handler, so there is nothing that could set it.
        push!(c.b.ir.body.operands, UNDEF)
        joinofone!(c, noperands(c) - 1, 1, stmtloc(c, s))
        return bindphi!(c, s, K_OUT)
    elseif isa(x, GotoIfNot) # both targets are the same, or one of them is never reached: this only checks the condition
        if ismarked(c, s, MARK_THROWS)
            args = Any[Core.typeassert, x.cond, Bool]
            valuerow!(c, s, K_CALL, 0, operands!(c, s, args), facts(c, s))
            return nothing
        end
        isdecided(c, s, x) && return nothing
        cond = operand!(c, s, x.cond)
        isbool(c.b.ir, cond) && return nothing
        X, rs = operation!(c.b, K_IF, 2, 0, c.src.flags[s], stmtloc(c, s))
        operand!(c.b, cond)
        for r in rs
            open!(c.b, r)
            row!(c.b, K_EXIT, X, Any, UInt32(0), nothing, stmtloc(c, s))
            close!(c.b)
        end
        return nothing
    elseif isa(x, EnterNode) || isa(x, LineNumberNode) || isdeleted(c, x)
        return nothing # dead code, a `try` in which nothing throws, or no code
    else # a value
        y = operand!(c, s, x)
        type = stmttype(c, s)
        if isrow(y) && isinferred(c) && type !== Union{} && narrows(c.src.states, c.b.ir.type[rowof(y)], type)
            y = singlerow!(c, s, K_REFINE, 0, y, Facts(type, c.src.flags[s]))
        end
    end
    setvalue!(c, s, y)
    return nothing
end

"The operand for `x`, which statement `s` uses. It can take rows to compute it, so ask before the row that uses it."
function operand!(c::Import, s::Int, @nospecialize(x))
    if isa(x, SSAValue)
        d = x.id
        1 <= d <= length(c.src.stmts) || throw(ImportError("a use of a statement that does not exist"))
        y = c.walk.value[c.src.nslots+d]
        if y !== NOVALUE && (c.first <= d <= c.last || dominates(c.g, nodeof(c, d), c.node))
            return notoken!(c, d, y)
        end
        # This is damaged code, unless nothing gets here: inference deletes statements that are dead.
        isdeleted(c, c.src.stmts[d]) || c.node != 0 && !isreachable(c.g, nodeof(c, d)) ||
            throw(ImportError("a use before the definition"))
        return nothingvalue!(c)
    elseif isa(x, Argument)
        1 <= x.n <= c.nargs || throw(ImportError("an argument that does not exist"))
        return rowval(x.n)
    elseif isa(x, GlobalRef)
        return globaloperand!(c, s, x)
    elseif isa(x, SlotNumber)
        return readvariable!(c, s, slotid(c, x))
    elseif isa(x, QuoteNode)
        return literalval!(c.b, x.value)
    elseif isa(x, Core.BindingPartition)
        return globalval!(c.b, x)
    elseif isa(x, Expr)
        x.head === :static_parameter && return sparam!(c, s, sparamindex(x))
        y = expression!(c, s, x, Facts(x.head === :boundscheck ? Bool : Any))
        return y === NOVALUE || x.head === :gc_preserve_begin ? nothingvalue!(c) : y
    elseif isa(x, PiNode)
        return singlerow!(c, s, K_REFINE, 0, operand!(c, s, x.val), Facts(x.typ, FLAGS_VALUE))
    elseif isa(x, Symbol) || isa(x, LineNumberNode) || isa(x, GotoNode) || isa(x, NewvarNode)
        throw(ImportError("a statement or name where a value has to stand"))
    end
    return literalval!(c.b, x)
end
"""
The value `x` of statement `s`, where any value can stand. A token is `nothing` there, as it is to the
interpreter and to code generation: only a `gc_preserve_end` that names it can do something with it.
"""
notoken!(c::Import, s::Int, x::Operand) = c.hastokens && istoken(c, c.src.nslots + s) ? nothingvalue!(c) : x

"""
Lowering writes the constants of `Core` and of top modules like `Base` where a value has to stand, and
those are operands. All else is a row: `verify_ir` does not allow it as an argument either, but code that
was made by hand has it. Code that is not inferred serves all worlds, and only `Core` is the same in all.
For other code the world of the compiler itself does not count: `Base` can have more names by now.
"""
function globaloperand!(c::Import, s::Int, x::GlobalRef)
    m = x.mod
    if isinferred(c)
        (m === Core || c.src.nslots == 0) && return globalval!(c.b, x)
    else
        m === Core || return getglobal!(c, s, x, Facts(Any))
    end
    part = Base.lookup_binding_partition(c.src.world, x)
    while Base.is_some_binding_imported(Base.binding_kind(part))
        part = Base.lookup_binding_partition(c.src.world, Base.partition_restriction(part)::Core.Binding)
    end
    kind = Base.binding_kind(part)
    Base.is_defined_const_binding(kind) && kind != Base.PARTITION_KIND_BACKDATED_CONST ||
        return getglobal!(c, s, x, Facts(Any))
    (m === Core || m === Core.Intrinsics || Base._topmod(m) === m) && return globalval!(c.b, x)
    return getglobal!(c, s, x, Facts(Core.Const(Base.partition_restriction(part)), FLAGS_VALUE))
end
getglobal!(c::Import, s::Int, @nospecialize(x), q::Facts) =
    valuerow!(c, s, K_GETGLOBAL, literal!(c.b, x), noperands(c), q)
function sparamindex(x::Expr)
    k = argument(x, 1)
    isa(k, Int) && k > 0 || throw(ImportError("a static parameter without its number"))
    return k
end
"A static parameter as an operand."
function sparam!(c::Import, s::Int, k::Int)
    type, flag = Any, UInt32(0)
    sptypes = c.src.sptypes
    if isinferred(c) && sptypes isa Vector && k <= length(sptypes)
        q = sptypes[k]
        type = q.typ
        isa(type, Core.Const) && return literalval!(c.b, type.val)
        q.undef || (flag = FLAGS_VALUE)
    end
    return valuerow!(c, s, K_SPARAM, k, noperands(c), Facts(type, flag))
end

# The operands of a row are put directly at the end of the table, after its first `start` operands, before
# the row is made. If one of them needs a row that has operands itself, those before it have to move.

noperands(c::Import) = length(c.b.ir.body.operands)
lastoperands(c::Import, start::Int) = (xs = c.b.ir.body.operands; Operands(xs, start, length(xs) - start))
"Add `x` to the `n` operands after the first `start` in the table. Returns where they start now."
@inline function pushoperand!(c::Import, start::Int, n::Int, x::Operand)
    xs = c.b.ir.body.operands
    length(xs) == start + n || (start = Int(pushoperands!(c.b.ir.body, Operands(xs, start, n))))
    push!(xs, x)
    return start
end
"The same for the values in `args` from the `from`-th on."
function operands!(c::Import, s::Int, args::Vector{Any}, from::Int=1, start::Int=noperands(c))
    n = noperands(c) - start - from + 1
    for k in from:length(args)
        start = pushoperand!(c, start, n + k - 1, operand!(c, s, args[k]))
    end
    return start
end
"Append a row with the operands after the first `start` in the table. Returns its value, or `NOVALUE` if it has none."
function valuerow!(c::Import, s::Int, k::Kind, aux::Int, start::Int, q::Facts)
    xs = lastoperands(c, start)
    p = kindinfo(k)
    p.minoperands <= length(xs) <= p.maxoperands || throw(ImportError("an expression with a wrong number of arguments"))
    i = row!(c.b, k, xs, aux, q.type, q.flag, q.info, stmtloc(c, s))
    return p.value ? rowval(i) : NOVALUE
end
singlerow!(c::Import, s::Int, k::Kind, aux::Int, x::Operand, q::Facts) =
    valuerow!(c, s, k, aux, (push!(c.b.ir.body.operands, x); noperands(c) - 1), q)

"An assignment. It has the value that is assigned."
function assignment!(c::Import, s::Int, x::Expr)
    to, from = argument(x, 1), argument(x, 2)
    isa(from, PhiNode) && throw(ImportError("a phi that is assigned to a variable"))
    q = facts(c, s)
    tovariable = isa(to, SlotNumber)
    # If a write to a global throws for sure, that does not mean that the value is never computed.
    y = isa(from, Expr) ? expression!(c, s, from, tovariable || q.type !== Union{} ? q : Facts(Any)) :
        tovariable && isa(from, AnyBinding) ? getglobal!(c, s, from, q) : operand!(c, s, from)
    y === NOVALUE && (y = nothingvalue!(c))
    if tovariable
        assign!(c, s, slotid(c, to), State(notoken!(c, s, y), DEFINED))
    elseif isa(to, GlobalRef) || isa(to, Core.BindingPartition)
        isa(from, Expr) && from.head === :gc_preserve_begin && (y = nothingvalue!(c))
        singlerow!(c, s, K_SETGLOBAL, literal!(c.b, to), y, isa(from, Expr) ? Facts(q.type) : q)
    else
        throw(ImportError("an assignment to something that is no variable"))
    end
    return y
end

"The rows for an expression, and their value, or `NOVALUE` if there is none."
function expression!(c::Import, s::Int, x::Expr, q::Facts)
    head, args = x.head, x.args
    if head === :call
        return valuerow!(c, s, K_CALL, 0, operands!(c, s, args), q)
    elseif head === :invoke || head === :invoke_modify
        callee = argument(x, 1)
        isa(callee, Union{CodeInstance,MethodInstance}) ||
            throw(ImportError("an `invoke` of something that cannot be invoked"))
        start = operands!(c, s, args, 2)
        return valuerow!(c, s, head === :invoke ? K_INVOKE : K_INVOKE_MODIFY, literal!(c.b, callee), start, q)
    elseif head === :boundscheck
        k = isempty(args) ? BOUNDSCHECK_INHERITED : args[1] === false ? BOUNDSCHECK_OFF : BOUNDSCHECK_ON
        return valuerow!(c, s, K_BOUNDSCHECK, k, noperands(c), q)
    elseif head === :foreigncall
        return partlyfixed!(c, s, K_FOREIGNCALL, x, 5, isaddress(argument(x, 1)) ? 1 : 0, q)
    elseif head === :static_parameter
        return valuerow!(c, s, K_SPARAM, sparamindex(x), noperands(c), q)
    elseif head === :leave || head === :pop_exception || head === :inbounds || head === :inline || head === :noinline
        return NOVALUE # said by the regions or in the flags
    elseif head === :gc_preserve_end
        d = c.node != 0 && !isempty(args) && isa(args[1], SlotNumber) ? Int(c.vars.tokens[s]) : tokenof(c, s, c.node, x)
        token = d == 0 ? NOVALUE : c.walk.value[c.src.nslots+d]
        # Without the end, the values are preserved for longer.
        token === NOVALUE || singlerow!(c, s, K_GC_PRESERVE_END, 0, token, q)
        return NOVALUE
    end
    k = kindof(head)
    k === K_GC_PRESERVE_BEGIN && (c.hastokens = true)
    if k !== K_EXPR
        return valuerow!(c, s, k, 0, operands!(c, s, args), q)
    end
    return otherexpression!(c, s, x, q)
end
function otherexpression!(c::Import, s::Int, x::Expr, q::Facts)
    head, args = x.head, x.args
    if head === :isdefined
        return definedquestion!(c, s, x, q)
    elseif head === :the_exception && (i = exceptionparam(c)) != 0
        isinferred(c) && c.b.ir.type[i] === Any && settype!(c.b.ir, i, q.type)
        return rowval(i)
    elseif head === :throw_undef_if_not
        return singlerow!(c, s, K_THROW_UNDEF_IF_NOT, literal!(c.b, argument(x, 1)), operand!(c, s, argument(x, 2)), q)
    elseif head === :foreignglobal
        return partlyfixed!(c, s, K_FOREIGNGLOBAL, x, length(args), isaddress(argument(x, 1)) ? 1 : 0, q)
    elseif head === :cfunction
        return partlyfixed!(c, s, K_CFUNCTION, x, length(args), 2, q)
    elseif head === :loopinfo
        return ismarking(c, s) ? valuerow!(c, s, K_LOOPINFO, literal!(c.b, x), noperands(c), q) : NOVALUE
    elseif head === :meta
        c.meta === nothing && (c.meta = Expr[])
        push!(c.meta::Vector{Expr}, x)
        return NOVALUE
    end
    # What has no kind of its own
    y = Expr(head)
    start, n = noperands(c), 0
    for a in args
        if a === HOLE || usesvalues(head) && (isa(a, SSAValue) || isa(a, SlotNumber) || isa(a, Argument) || isa(a, Expr) || isa(a, PiNode))
            start = pushoperand!(c, start, n, operand!(c, s, a))
            n += 1
            a = HOLE
        end
        push!(y.args, a)
    end
    return valuerow!(c, s, K_EXPR, literal!(c.b, y), start, q)
end

"Is the innermost `loop` around the next row the one that the `loopinfo` in statement `s` is about?"
function ismarking(c::Import, s::Int)
    l = c.hasloopinfo && c.node != 0 ? Int(c.nodes.marked[s]) : 0
    r = l == 0 ? 0 : Int(c.walk.region[l])
    return r != 0 && innermostloop(c.b.ir.body, c.b.region) == owner(c.b.ir.body, r)
end

"What a `foreigncall` calls: is it a value, and not a name in a `tuple`?"
isaddress(@nospecialize(x)) = !(isa(x, Expr) && x.head === :tuple)
"""
A row whose `aux` holds the first `n` arguments of `x`, but for the `k`-th, which becomes the first operand.
The others are further operands.
"""
function partlyfixed!(c::Import, s::Int, kind::Kind, x::Expr, n::Int, k::Int, q::Facts)
    y = Expr(x.head)
    for j in 1:n
        push!(y.args, j == k ? HOLE : argument(x, j))
    end
    start = noperands(c)
    if k != 0
        a = operand!(c, s, argument(x, k))
        start = pushoperand!(c, noperands(c), 0, a)
    end
    start = operands!(c, s, x.args, n + 1, start)
    return valuerow!(c, s, kind, literal!(c.b, y), start, q)
end

"`Expr(:isdefined, ...)`"
function definedquestion!(c::Import, s::Int, x::Expr, q::Facts)
    y = argument(x, 1)
    if isa(y, SlotNumber)
        return definedvalue!(c, c.walk.defined[slotid(c, y)])
    elseif isa(y, Argument)
        return literalval!(c.b, true)
    elseif isa(y, Expr) && y.head === :static_parameter
        return valuerow!(c, s, K_SPARAM_ISDEFINED, sparamindex(y), noperands(c), q)
    elseif isa(y, GlobalRef)
        args = Any[QuoteNode(Core.isdefinedglobal), QuoteNode(y.mod), QuoteNode(y.name)]
        length(x.args) > 1 && push!(args, QuoteNode(x.args[2]))
        return valuerow!(c, s, K_CALL, 0, operands!(c, s, args), q)
    end
    return valuerow!(c, s, K_EXPR, literal!(c.b, x), noperands(c), q)
end

"The parameter with the exception that was caught last, 0 if that was not in this body."
function exceptionparam(c::Import)
    h = c.handlers
    x = c.hastry && c.node != 0 ? Int(h.context[c.node]) : 0
    while x != 0
        h.contexts[x].handler && return Int(h.exception[h.contexts[x].enter])
        x = Int(h.tree.parent[x])
    end
    return 0
end

"An `UpsilonNode`: it sets one part of the state of a handler. Those before the `try` are its operands."
function stash!(c::Import, s::Int, x::UpsilonNode)
    phic = c.hastry ? Int(c.handlers.stashof[s]) : 0
    phic == 0 && return nothing
    E = enterof(c, phic)
    isinbody(c, c.node, E) || return nothing
    y = isdefined(x, :val) ? operand!(c, s, x.val) : UNDEF
    row!(c.b, K_STASH, Int(c.handlers.row[E]), stmttype(c, s), c.src.flags[s], nothing, stmtloc(c, s))
    operand!(c.b, columnval(Int(c.handlers.column[phic])))
    operand!(c.b, y)
    return nothing
end
