# This file is a part of Julia. License is MIT: https://julialang.org/license

# The control-flow graph of goto-form code: dominator tree and loops. All of it takes nearly
# linear time, and nothing recurses, because generated code can be deep.
#
# `ssair/domtree.jl` and `ssair/tarjan.jl` find dominators and irreducible components, but not the loops, and
# they work on `BasicBlock`s, which this module does not know and which the nodes of the import are not. Here all vectors
# are used again, so for the lowered code of 3,000 methods of Base this takes half the time of the two (2.5 against 5.4 ms),
# and allocates nothing.

"Make `v` a vector of `n` zeros. The memory stays from one use to the next."
zeros!(v::Vector{T}, n::Int) where {T} = fill!(resize!(v, n), zero(T))

"""
    Forest

The parents of some nodes, 0 for a root. Each node also knows an ancestor further up, its `jump`,
chosen so that a search among the ancestors takes logarithmic time (E. W. Myers, "An Applicative
Random-Access Stack").
"""
struct Forest
    parent::Vector{Int32}
    jump::Vector{Int32}
    depth::Vector{Int32} # 1 for a root
end
Forest() = Forest(Int32[], Int32[], Int32[])
function resize!(f::Forest, n::Int)
    resize!(f.parent, n)
    resize!(f.jump, n)
    resize!(f.depth, n)
    return f
end
empty!(f::Forest) = resize!(f, 0)
depthof(f::Forest, x::Int) = x == 0 ? 0 : Int(f.depth[x])
jumpof(f::Forest, x::Int) = x == 0 ? 0 : Int(f.jump[x])

"Make node `x` a child of `p`, which must have its own parent already."
function setparent!(f::Forest, x::Int, p::Int)
    j = jumpof(f, p)
    k = jumpof(f, j)
    f.parent[x] = p
    f.jump[x] = depthof(f, p) - depthof(f, j) == depthof(f, j) - depthof(f, k) ? k : p
    f.depth[x] = depthof(f, p) + 1
    return nothing
end

"""
The last node on the way up from `x` for which `ok` holds. It has to hold for `x`, and must not hold
for an ancestor of a node for which it does not.
"""
function outermost(ok::F, f::Forest, x::Int) where {F}
    while true
        y = Int(f.jump[x])
        if y == 0 || !ok(y)
            y = Int(f.parent[x])
            (y == 0 || !ok(y)) && return x
        end
        x = y
    end
end

"""
    Graph

A graph with the nodes `1:n`, entered at node 1. Each node has at most two successors, `succ1`
and `succ2`, which are 0 if there are none and differ otherwise. All else is computed from them,
and only for the nodes that can be reached.
"""
mutable struct Graph
    n::Int
    const succ1::Vector{Int32}
    const succ2::Vector{Int32}
    # `analyze!`
    const order::Vector{Int32}      # the nodes that can be reached, in reverse postorder
    const number::Vector{Int32}     # of a node: its place in `order`, 0 if it cannot be reached
    const firstedge::Vector{Int32}  # the edges into node `v` are `edges(g, v)` ...
    const source::Vector{Int32}     # ... and this is where they come from
    const back::Vector{NTuple{2,Int32}} # the edges that do not go forwards in `order`
    const idom::Vector{Int32}
    const domfirst::Vector{Int32}   # of a node: its number in a preorder of the dominator tree ...
    const domlast::Vector{Int32}    # ... and the largest number of a node that it dominates
    # `findloops!`
    nloops::Int                     # they are numbered in the order of their first headers
    const headers::Vector{Int32}    # the headers of loop `l` are `headers[firstheader[l]:firstheader[l+1]-1]`
    const firstheader::Vector{Int32}
    const loops::Forest             # the parent of a loop is the one around it
    const headerof::Vector{Int32}   # of a node: the loop whose header it is, or 0
    const loopof::Vector{Int32}     # of a node: the innermost loop around it, or 0
    # work space of the functions in this file
    const work::NTuple{7,Vector{Int32}}
end
Graph() = Graph(0, Int32[], Int32[], Int32[], Int32[], Int32[], Int32[], NTuple{2,Int32}[], Int32[], Int32[],
    Int32[], 0, Int32[], Int32[], Forest(), Int32[], Int32[],
    (Int32[], Int32[], Int32[], Int32[], Int32[], Int32[], Int32[]))

edges(g::Graph, v::Int) = Int(g.firstedge[v]):Int(g.firstedge[v+1])-1
isreachable(g::Graph, v::Int) = g.number[v] != 0
"Does every path from the entry to `v` go through `u`? Both can be reached."
dominates(g::Graph, u::Int, v::Int) = (x = g.domfirst[v]; g.domfirst[u] <= x && x <= g.domlast[u])

headers(g::Graph, l::Int) = Int(g.firstheader[l]):Int(g.firstheader[l+1])-1
"Has loop `l` several headers? Then it is irreducible control flow."
isirreducible(g::Graph, l::Int) = g.firstheader[l+1] - g.firstheader[l] > 1
"The first header of loop `l`, in the order of `order`. It comes before all else in the loop."
firstheaderof(g::Graph, l::Int) = Int(g.headers[g.firstheader[l]])

"Find `order`, the edges, the dominator tree and the loops."
function analyze!(g::Graph)
    vertex, parent, entered, semi, label, ancestor, path = g.work
    search!(g, vertex, parent, entered)
    connect!(g)
    # Semi-NCA, see L. Georgiadis, "Linear-Time Algorithms for Dominators and Related Problems". The nodes are
    # named by their numbers in the search. When `w` is visited, `ancestor` is a forest of the later ones.
    m = length(vertex)
    resize!(semi, m)
    resize!(label, m)
    resize!(ancestor, m)
    for w in 1:m
        label[w] = w
        ancestor[w] = parent[w]
    end
    for w in m:-1:2
        s = parent[w]
        for e in edges(g, Int(vertex[w]))
            u = entered[g.source[e]]
            s = min(s, u <= w ? u : semi[compress!(ancestor, label, semi, path, u, w)])
        end
        semi[w] = s
    end
    idom = zeros!(g.idom, g.n)
    for w in 2:m # `parent` becomes the immediate dominator
        d = parent[w]
        while d > semi[w]
            d = parent[d]
        end
        parent[w] = d
        idom[vertex[w]] = vertex[d]
    end
    dompreorder!(g)
    findloops!(g)
    return g
end

"""
Visit the nodes depth first. `vertex` has them in the order in which they are entered. Of the `w`-th one,
`parent[w]` is the number of the node from which it was entered; `entered` has the numbers by node.
"""
function search!(g::Graph, vertex::Vector{Int32}, parent::Vector{Int32}, entered::Vector{Int32})
    n, succ1, succ2 = g.n, g.succ1, g.succ2
    order = resize!(g.order, n)
    resize!(vertex, n)
    resize!(parent, n)
    zeros!(entered, n)
    vertex[1] = entered[1] = 1
    parent[1] = 0
    m, left = 1, n
    u, v = Int32(1), succ2[1]
    issecond = true # is `v` the second successor of `u`? It comes first, so that the first one follows `u` in `order`
    while true
        if v != 0 && entered[v] == 0
            m += 1
            vertex[m] = v
            entered[v] = m
            parent[m] = entered[u]
            u, v, issecond = v, succ2[v], true
        elseif issecond
            v, issecond = succ1[u], false
        else
            order[left] = u
            left -= 1
            p = parent[entered[u]]
            p == 0 && break
            w = vertex[p]
            u, v = w, succ2[w] == u ? succ1[w] : Int32(0)
        end
    end
    if left > 0
        copyto!(order, 1, order, left + 1, m)
        resize!(order, m)
        resize!(vertex, m)
    end
    number = zeros!(g.number, n)
    for k in 1:m
        number[order[k]] = k
    end
    return nothing
end

"Number the edges, sorted by target and then by source."
function connect!(g::Graph)
    n, succ1, succ2, order, number = g.n, g.succ1, g.succ2, g.order, g.number
    first = zeros!(g.firstedge, n + 2)
    empty!(g.back)
    for u in order, v in (succ1[u], succ2[u])
        v == 0 && continue
        first[v+2] += Int32(1)
        number[v] <= number[u] && push!(g.back, (u, v))
    end
    first[1] = first[2] = 1
    for v in 3:n+2
        first[v] += first[v-1]
    end
    source = resize!(g.source, Int(first[n+2]) - 1)
    for u in order, v in (succ1[u], succ2[u]) # `first[v+1]` counts up from the first edge of `v` to that of `v + 1`
        v == 0 && continue
        source[first[v+1]] = u
        first[v+1] += Int32(1)
    end
    return nothing
end

"""
The node with the least `semi` on the path from `v` up to the root of its tree, without that root. Only the
nodes after `w` have been put below their ancestors.
"""
function compress!(ancestor::Vector{Int32}, label::Vector{Int32}, semi::Vector{Int32}, path::Vector{Int32},
                   v::Int32, w::Int)
    while ancestor[v] > w
        push!(path, v)
        v = ancestor[v]
    end
    while !isempty(path)
        u = pop!(path)
        if semi[label[v]] < semi[label[u]]
            label[u] = label[v]
        end
        ancestor[u] = ancestor[v]
        v = u
    end
    return label[v]
end

# Children come in the order of `order`
function dompreorder!(g::Graph)
    order, idom = g.order, g.idom
    first = zeros!(g.domfirst, g.n)
    last = zeros!(g.domlast, g.n) # first the number of nodes below, then where the next child goes
    next = resize!(g.work[1], g.n)
    m = length(order)
    for k in m:-1:2
        v = order[k]
        last[idom[v]] += last[v] + Int32(1)
    end
    first[1] = 1
    last[1] += Int32(1)
    next[1] = 2
    for k in 2:m
        v = order[k]
        d = idom[v]
        i = first[v] = next[d]
        next[v] = i + Int32(1)
        i += last[v]
        last[v] = i
        next[d] = i + Int32(1)
    end
    return nothing
end

"""
    findloops!(g)

A loop is a strongly connected component of the graph of jumps between the subtrees below one
node of the dominator tree. It has several headers if none of them dominates the others. Every
edge belongs to only one of these graphs, that of the immediate dominator of its target.
"""
function findloops!(g::Graph)
    headerof = zeros!(g.headerof, g.n)
    zeros!(g.loopof, g.n)
    empty!(g.headers)
    push!(empty!(g.firstheader), 1)
    empty!(g.loops)
    g.nloops = 0
    isempty(g.back) && return nothing
    groups = irreducible = nothing
    for (u, v) in g.back
        if dominates(g, Int(v), Int(u))
            headerof[v] = -1
        else
            irreducible === nothing && (irreducible = zeros(Int32, g.n))
            irreducible[g.idom[v]] = -1
        end
    end
    irreducible === nothing || (groups = irreducibleloops!(g, irreducible))
    for v in g.order
        k = headerof[v]
        k < 0 || continue
        k == -1 ? push!(g.headers, v) : append!(g.headers, (groups::Vector{Vector{Int32}})[-k-1])
        l = g.nloops += 1
        push!(g.firstheader, length(g.headers) + 1)
        push!(g.loops.parent, 0)
        for j in headers(g, l)
            headerof[g.headers[j]] = g.loopof[g.headers[j]] = l
        end
    end
    loopmembers!(g)
    resize!(g.loops, g.nloops)
    for l in 1:g.nloops # outer loops first
        setparent!(g.loops, l, Int(g.loops.parent[l]))
    end
    return nothing
end

"Is node `u` in the subtree of a header of loop `l`?"
isbelow(g::Graph, l::Int, u::Int) =
    dominates(g, Int(g.headers[subtree(g, g.headers, headers(g, l), u)]), u)
"The last `k` in `range` such that `nodes[k]` is not after `u`. The nodes are sorted by `domfirst`."
function subtree(g::Graph, nodes::Vector{Int32}, range::UnitRange{Int}, u::Int)
    lo, hi = first(range), last(range)
    while lo < hi
        mid = (lo + hi + 1) >> 1
        if g.domfirst[nodes[mid]] <= g.domfirst[u]
            lo = mid
        else
            hi = mid - 1
        end
    end
    return lo
end

"""
The headers of each loop that has several, by Tarjan's algorithm on the children of each node with a -1 in
`index`. `headerof` becomes `-k - 1` for the `k`-th one. This is rare, so it allocates what it needs.
"""
function irreducibleloops!(g::Graph, index::Vector{Int32})
    groups = Vector{Int32}[]
    childrenof = Vector{Int32}[]
    for k in 2:length(g.order)
        v = g.order[k]
        d = g.idom[v]
        index[d] == 0 && continue
        if index[d] == -1
            push!(childrenof, Int32[])
            index[d] = length(childrenof)
        end
        push!(childrenof[index[d]], v)
    end
    for children in childrenof
        n = length(children)
        d = Int(g.idom[children[1]])
        # The jumps between the subtrees, backwards: the components are the same.
        from = Vector{Int32}[Int32[] for _ in 1:n]
        for i in 1:n, e in edges(g, Int(children[i]))
            u = Int(g.source[e])
            u == d && continue
            j = subtree(g, children, 1:n, u)
            j == i || push!(from[i], j)
        end
        number, low, component = zeros(Int32, n), zeros(Int32, n), zeros(Int32, n)
        stack, path = Int32[], Int32[]
        count = ncomponents = 0
        for root in 1:n
            number[root] == 0 && push!(path, root)
            while !isempty(path)
                i = Int(path[end])
                if number[i] == 0
                    number[i] = low[i] = count += 1
                    push!(stack, i)
                end
                if !isempty(from[i])
                    j = pop!(from[i])
                    if number[j] == 0
                        push!(path, j)
                    elseif component[j] == 0
                        low[i] = min(low[i], number[j])
                    end
                    continue
                end
                pop!(path)
                if !isempty(path)
                    low[path[end]] = min(low[path[end]], low[i])
                end
                low[i] == number[i] || continue
                ncomponents += 1
                while true
                    j = pop!(stack)
                    component[j] = ncomponents
                    j == i && break
                end
            end
        end
        members = Vector{Int32}[Int32[] for _ in 1:ncomponents]
        for i in 1:n
            push!(members[component[i]], children[i])
        end
        for hs in members
            length(hs) > 1 || continue
            push!(groups, hs)
            for h in hs
                g.headerof[h] = -length(groups) - 1
            end
        end
    end
    return groups
end

# Walk backwards from the jumps to the headers, inner loops first, as P. Havlak does. A loop that
# is found on the way is inside this one, and is left through its headers in one step.
function loopmembers!(g::Graph)
    around = resize!(g.work[1], g.nloops) # of a loop: one around it as far as is known, or itself, by path halving
    for l in 1:g.nloops
        around[l] = l
    end
    work = empty!(g.work[2])
    for l in g.nloops:-1:1
        for j in headers(g, l), e in edges(g, Int(g.headers[j]))
            u = Int(g.source[e])
            isbelow(g, l, u) && push!(work, u)
        end
        while !isempty(work)
            u = Int(pop!(work))
            m = Int(g.loopof[u])
            if m == 0
                g.loopof[u] = l
                pushsources!(work, g, u)
                continue
            end
            while around[m] != m
                around[m] = around[around[m]]
                m = Int(around[m])
            end
            m == l && continue
            around[m] = g.loops.parent[m] = l
            for j in headers(g, m)
                pushsources!(work, g, Int(g.headers[j]))
            end
        end
    end
    return nothing
end
function pushsources!(work::Vector{Int32}, g::Graph, v::Int)
    for e in edges(g, v)
        push!(work, g.source[e])
    end
    return nothing
end
