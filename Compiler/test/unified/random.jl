# This file is a part of Julia. License is MIT: https://julialang.org/license

# Random valid bodies with every construct, ordered and unordered, and damage to them.

struct Enclosing # an operation around the open region
    row::Int
    kind::Kind
    regions::UnitRange{Int}
    nparams::Vector{Int}
    nout::Int
    token::Operand  # what every `exit` carries in a further column, or `NOVALUE`
    nstate::Int     # -1: no `stash` is possible
    region::Int     # the one that is open
    exited::Base.RefValue{Bool}
end

mutable struct Generator
    const rng::Xoshiro
    const b::Builder
    const marks::Bool                       # make unordered regions?
    budget::Int
    const values::Vector{Operand}           # visible here, without tokens
    const tokens::Vector{Operand}           # the same in this activation, not across an unordered region
    const around::Vector{Enclosing}
    const pending::Vector{Tuple{Operand,Int}} # stand-ins, and the unordered region in which their row will be
end

chance(g::Generator, p) = rand(g.rng) < p
function anyvalue!(g::Generator)
    b = g.b
    chance(g, 0.05) && return sparamval(rand(g.rng, 1:2))
    chance(g, 0.05) && return globalval!(b, GlobalRef(Base, :pi))
    if chance(g, 0.2)
        r = b.region # a row that comes later
        while r != 0 && !(isunordered(b.ir.body, r) && chance(g, 0.7))
            r = parent(b.ir.body, r)
        end
        if r != 0
            s = standin!(b)
            push!(g.pending, (s, r))
            return s
        end
    end
    (isempty(g.values) || chance(g, 0.1)) && return literalval!(b, rand(g.rng, 1:9))
    return rand(g.rng, g.values)
end
maybeundef!(g::Generator) = chance(g, 0.1) ? UNDEF : anyvalue!(g)
value!(g::Generator, x::Operand) = (push!(g.values, x); x)

"The operations that the terminator of the open region may name, and whether it may return."
function reachable(g::Generator)
    body = g.b.ir.body
    xs = Enclosing[]
    r = g.b.region
    for e in Iterators.reverse(g.around)
        e.kind === K_EXTOP && return xs, true
        push!(xs, e)
        r = parent(body, r)
        isunordered(body, r) && r != 1 && return xs, false
        isunordered(body, r) && return xs, false
    end
    return xs, true
end

"The `try`s to which a row of the open region may `stash`."
function stashable(g::Generator)
    body = g.b.ir.body
    xs = Enclosing[]
    r = g.b.region
    for e in Iterators.reverse(g.around)
        (e.kind === K_EXTOP || isunordered(body, r)) && break
        e.kind === K_TRY && e.nstate >= 0 && e.region == first(e.regions) && push!(xs, e)
        r = parent(body, r)
    end
    return xs
end

function randomrow!(g::Generator)
    b = g.b
    x = rand(g.rng)
    ordered = !isunordered(b)
    if x < 0.4
        value!(g, emit!(b, K_CALL, literalval!(b, +), (anyvalue!(g) for _ in 1:rand(g.rng, 0:3))...; type=Int, flag=rand(g.rng, UInt32(0):UInt32(3))))
    elseif x < 0.5
        value!(g, emit!(b, K_EXT, anyvalue!(g); aux=literal!(b, Descriptor(:delay)), type=Any))
    elseif x < 0.52
        value!(g, emit!(b, K_FOREIGNCALL, anyvalue!(g), anyvalue!(g); aux=literal!(b, Expr(:foreigncall, Expr(:tuple, HOLE), HOLE))))
    elseif x < 0.55
        value!(g, emit!(b, K_REFINE, anyvalue!(g); type=Int8))
    elseif x < 0.6
        value!(g, emit!(b, K_GETGLOBAL; aux=literal!(b, GlobalRef(Main, :x)), type=Any))
    elseif x < 0.65
        emit!(b, K_THROW_UNDEF_IF_NOT, anyvalue!(g); aux=literal!(b, :v))
    elseif x < 0.7
        value!(g, emit!(b, K_SPARAM; aux=rand(g.rng, 1:3)))
    elseif x < 0.75
        value!(g, emit!(b, K_BOUNDSCHECK; aux=rand(g.rng, 0:2), type=Bool))
    elseif x < 0.77
        emit!(b, K_NOP)
    elseif x < 0.8 && ordered
        emit!(b, rand(g.rng, (K_ALIASSCOPE_BEGIN, K_ALIASSCOPE_END, K_COVERAGE, K_LATESTWORLD)))
    elseif x < 0.86 && ordered
        push!(g.tokens, emit!(b, K_GC_PRESERVE_BEGIN, anyvalue!(g)))
    elseif x < 0.92 && ordered && !isempty(g.tokens)
        emit!(b, K_GC_PRESERVE_END, rand(g.rng, g.tokens))
    elseif ordered
        ts = stashable(g)
        isempty(ts) && return
        t = rand(g.rng, ts)
        emit!(b, K_STASH, pairs_((chance(g, 0.4) ? nothing : maybeundef!(g) for _ in 1:t.nstate)...)...; aux=t.row)
    end
    return
end

function terminator!(g::Generator)
    b = g.b
    xs, mayreturn = reachable(g)
    loops = filter(e -> e.kind === K_ANYLOOP, xs)
    if !isempty(loops) && chance(g, 0.3)
        e = rand(g.rng, loops)
        k = rand(g.rng, eachindex(e.nparams))
        emit!(b, K_CONTINUE, (maybeundef!(g) for _ in 1:e.nparams[k])...; aux=e.regions[k])
    elseif !isempty(xs) && !(mayreturn && chance(g, 0.1))
        e = chance(g, 0.6) ? xs[1] : rand(g.rng, xs)
        vals = Operand[maybeundef!(g) for _ in 1:e.nout]
        e.token === NOVALUE || push!(vals, e.token)
        e.exited[] = true
        emit!(b, K_EXIT, vals...; aux=e.row)
    elseif isunordered(b) || chance(g, 0.7)
        emit!(b, K_RETURN, anyvalue!(g))
    else
        emit!(b, K_UNREACHABLE)
    end
    return
end

"The rows of the open region after its parameters, with its terminator."
function randomrows!(g::Generator, depth::Int)
    for _ in 1:rand(g.rng, 0:4)
        g.budget -= 1
        if depth > 0 && g.budget > 0 && chance(g, 0.45)
            randomop!(g, depth - 1) || return
        else
            randomrow!(g)
        end
    end
    terminator!(g)
    return
end

function randomregion!(g::Generator, e::Enclosing, k::Int, unordered::Bool, depth::Int)
    b = g.b
    r = e.regions[k]
    open!(b, r; unordered)
    nvalues = length(g.values)
    tokens = copy(g.tokens)
    # the end of a preserve does not stand inside an unordered region, or in another activation
    (unordered || e.kind === K_EXTOP) && empty!(g.tokens)
    push!(g.around, Enclosing(e.row, e.kind, e.regions, e.nparams, e.nout, e.token, e.nstate, r, e.exited))
    for _ in 1:e.nparams[k]
        value!(g, emit!(b, K_PARAM; type=Int))
    end
    randomrows!(g, depth)
    pop!(g.around)
    settlepending!(g, r)
    close!(b)
    resize!(g.values, nvalues)
    append!(empty!(g.tokens), tokens)
    return
end

"The stand-ins for rows of the region that ends here become such rows."
function settlepending!(g::Generator, r::Int)
    b = g.b
    body = b.ir.body
    any(p -> p[2] == r, g.pending) || return
    mine = [i for i in Int(body.regions[r].first):nrows(body) if regionof(body, i) == r && hasvalue(kind(body, i))]
    for (s, q) in g.pending
        q == r && fulfill!(b, s, isempty(mine) ? literalval!(b, 0) : rowval(rand(g.rng, mine)))
    end
    filter!(p -> p[2] != r, g.pending)
    return
end

"Append an operation. Returns whether control may get past it."
function randomop!(g::Generator, depth::Int)
    b = g.b
    k = rand(g.rng, (K_BLOCK, K_IF, K_IF, K_ANYLOOP, K_TRY, K_EXTOP))
    here = isunordered(b)
    nout = rand(g.rng, 0:2)
    token = !here && k !== K_EXTOP && !isempty(g.tokens) && chance(g, 0.4) ? rand(g.rng, g.tokens) : NOVALUE
    nstate = -1
    xs = Operand[]
    a = 0
    if k === K_BLOCK
        nparams = [0]
    elseif k === K_IF
        nparams = [0, 0]
        push!(xs, anyvalue!(g))
    elseif k === K_ANYLOOP
        nparams = rand(g.rng, 0:2, rand(g.rng, (1, 1, 2, 3)))
        append!(xs, [maybeundef!(g) for _ in 1:nparams[1]])
    elseif k === K_TRY
        push!(xs, chance(g, 0.7) ? UNDEF : anyvalue!(g))
        nparams = [0]
        if chance(g, 0.8)
            nstate = rand(g.rng, 0:2)
            append!(xs, [maybeundef!(g) for _ in 1:nstate])
            push!(nparams, 1 + nstate)
        end
    else
        nparams = rand(g.rng, 0:2, rand(g.rng, 1:2))
        append!(xs, [anyvalue!(g) for _ in 1:rand(g.rng, 0:2)])
        a = literal!(b, Descriptor(:closure))
    end
    X, rs = operation!(b, k, length(nparams), a)
    foreach(x -> operand!(b, x), xs)
    e = Enclosing(X, k, rs, nparams, nout, token, nstate, 0, Ref(false))
    for j in eachindex(nparams)
        unordered = g.marks && k !== K_ANYLOOP && chance(g, here ? 0.7 : 0.2)
        randomregion!(g, e, j, unordered, depth)
    end
    if !(e.exited[] || k === K_EXTOP || here)
        emit!(b, K_UNREACHABLE)
        return false
    end
    if e.exited[] || k === K_EXTOP || chance(g, 0.5)
        for _ in 1:nout
            value!(g, emit!(b, K_OUT; type=Int))
        end
        e.exited[] && token !== NOVALUE && push!(g.tokens, emit!(b, K_OUT; type=Any))
    end
    return true
end

function randombody(rng::Xoshiro, budget::Int; marks::Bool=false)
    unordered = marks && rand(rng) < 0.5
    g = Generator(rng, Builder(; unordered), marks, budget, Operand[], Operand[], Enclosing[], Tuple{Operand,Int}[])
    for T in (Bool, Int)
        value!(g, emit!(g.b, K_PARAM; type=T))
    end
    randomrows!(g, 8)
    settlepending!(g, 1)
    return finish!(g.b)
end

"Change one thing in the tables of a body, in most cases for the worse."
function damage!(rng::Xoshiro, ir::IR)
    b = ir.body
    n = nrows(b)
    nr = length(b.regions)
    i = rand(rng, 1:n)
    function change!(i; kind=b.stmts[i].kind, region=b.stmts[i].region, offset=b.stmts[i].offset,
                     noperands=b.stmts[i].noperands, aux=b.stmts[i].aux)
        b.stmts[i] = Stmt(kind, region, offset, noperands, aux, b.stmts[i].loc)
    end
    what = rand(rng, 1:14)
    if what == 1
        change!(i; kind=Kind(rand(rng, 0:length(KINDS)+1)))
    elseif what == 2
        change!(i; region=rand(rng, 0:nr+1))
    elseif what == 3
        change!(i; aux=rand(rng, -1:n))
    elseif what == 4
        change!(i; noperands=b.stmts[i].noperands + rand(rng, (-1, 1)))
    elseif what <= 7 && !isempty(b.operands)
        x = rand(rng) < 0.75 ? rowval(rand(rng, 0:n+1)) :
            rand(rng, (UNDEF, columnval(rand(rng, 0:3)), NOVALUE, sparamval(0), Operand(0xe0000001),
                Operand(0x40000000 + rand(rng, UInt32(0):UInt32(length(b.literals) + 1))),
                Operand(0x80000000 + rand(rng, UInt32(0):UInt32(length(b.literals) + 1)))))
        b.operands[rand(rng, eachindex(b.operands))] = x
    elseif what == 8
        rows = findall(s -> s.kind in (K_EXIT, K_CONTINUE, K_STASH), b.stmts)
        isempty(rows) || (j = rand(rng, rows); change!(j; aux=clamp(b.stmts[j].aux + rand(rng, -9:9), 0, n)))
    elseif what <= 10
        r = rand(rng, 1:nr)
        q = b.regions[r]
        f = Int32[q.owner, q.parent, q.first, q.last, q.nparams]
        f[rand(rng, 1:5)] += rand(rng, Int32[-1, 1])
        b.regions[r] = Region(f...)
    elseif what == 11
        j = rand(rng, 1:n)
        b.stmts[i], b.stmts[j] = b.stmts[j], b.stmts[i]
    elseif what == 12
        change!(i; offset=rand(rng, -1:length(b.operands)+1))
    elseif what == 13
        r = rand(rng, 1:nr)
        q = b.regions[r]
        b.regions[r] = Region(q.owner, q.parent, q.first, q.last, q.nparams ⊻ typemin(Int32))
        rand(rng) < 0.9 && (b.unordered = any(isunordered, b.regions))
    else
        # an operand that is a token, or was one
        rows = findall(s -> s.kind in (K_GC_PRESERVE_END, K_EXIT) && s.noperands > 0, b.stmts)
        tokens = findall(s -> s.kind in (K_GC_PRESERVE_BEGIN, K_OUT), b.stmts)
        if !isempty(rows) && !isempty(tokens)
            j = rand(rng, rows)
            k = b.stmts[j].offset + b.stmts[j].noperands
            k in eachindex(b.operands) && (b.operands[k] = rowval(rand(rng, tokens)))
        end
    end
    return
end
