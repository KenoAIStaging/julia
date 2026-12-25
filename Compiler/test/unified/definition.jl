# This file is a part of Julia. License is MIT: https://julialang.org/license

# What a valid body is, rule by rule, straight from the tables, without a thought about cost. It
# shares nothing with `verify` but the table of kinds.

struct Invalid <: Exception end

holes(@nospecialize x) = x === HOLE ? 1 : x isa Expr ? sum(holes, x.args; init=0) : 0

function isvalid(ir::IR)
    try
        checkdefinition(ir)
        return true
    catch e
        e isa Union{Invalid,BoundsError} || rethrow()
        return false
    end
end

function checkdefinition(ir::IR)
    b = ir.body
    S = b.stmts
    R = b.regions
    n = length(S)
    nr = length(R)
    must(x::Bool) = x || throw(Invalid())
    marked(r) = R[r].nparams < 0
    np(r) = Int(R[r].nparams & typemax(Int32))
    inside(r) = Int(R[r].first):Int(R[r].last)

    # the table of kinds
    must(n > 0 && length(ir.type) == n && length(ir.flag) == n && length(ir.info) in (0, n))
    for s in S
        must(1 <= s.kind.id <= length(KINDS))
        inf = kindinfo(s.kind)
        must(inf.minoperands <= s.noperands <= inf.maxoperands)
        must(s.offset >= 0 && s.offset + s.noperands <= length(b.operands))
        inf.aux == AUX_NONE && must(s.aux == 0)
        if inf.aux == AUX_LITERAL
            must(1 <= s.aux <= length(b.literals) && isa(b.literals[s.aux], inf.auxtype))
            if s.kind in (K_FOREIGNCALL, K_FOREIGNGLOBAL, K_CFUNCTION, K_EXPR)
                must(holes(b.literals[s.aux]) <= s.noperands)
            end
        elseif inf.aux == AUX_NUMBER
            must(s.kind === K_BOUNDSCHECK ? (s.aux in 0:2) : (s.aux >= 1))
        end
    end

    # The regions of an operation have consecutive numbers and follow it and each other.
    must(R[1].owner == 0 && R[1].parent == 0 && inside(1) == 1:n)
    must(b.unordered == any(marked, 1:nr))
    regionsof = [Int[] for _ in 1:n]
    for r in 2:nr
        must(1 <= R[r].owner <= n)
        push!(regionsof[R[r].owner], r)
    end
    for i in 1:n
        rs = regionsof[i]
        inf = kindinfo(S[i].kind)
        must(inf.minregions <= length(rs) <= inf.maxregions)
        isempty(rs) && continue
        must(rs == rs[1]:rs[end])
        next = i + 1
        for r in rs
            must(R[r].first == next && R[r].last >= next)
            next = R[r].last + 1
        end
        must(next <= n + 1)
    end
    # A row stands in the smallest region around it. Regions are nested, and numbers grow inwards.
    for r in 1:nr, q in 1:nr
        both = intersect(inside(r), inside(q))
        must(isempty(both) || both == inside(r) || both == inside(q))
    end
    at = zeros(Int, n)
    for i in 1:n
        around = filter(r -> i in inside(r), 1:nr)
        smallest = minimum(length ∘ inside, around)
        at[i] = maximum(filter(r -> length(inside(r)) == smallest, around))
        must(S[i].region == at[i])
    end
    for r in 2:nr
        must(R[r].parent == at[R[r].owner] && R[r].parent < r)
    end
    chain(r) = r == 0 ? Int[] : [r; chain(Int(R[r].parent))] # `r` and the regions around it

    # one terminator per region, at its end; parameters at its start
    for r in 1:nr
        mine = findall(==(r), at)
        must(filter(i -> kindinfo(S[i].kind).terminator, mine) == [R[r].last])
        must(filter(i -> S[i].kind === K_PARAM, mine) == R[r].first:R[r].first+np(r)-1)
    end
    for i in 1:n
        nps = np.(regionsof[i])
        k = S[i].kind
        k in (K_BLOCK, K_IF) && must(all(iszero, nps))
        k === K_ANYLOOP && must(nps[1] == S[i].noperands && !any(marked, regionsof[i]))
        k === K_TRY && must(nps == (length(nps) == 1 ? [0] : [0, S[i].noperands]))
        k === K_TRY && length(nps) == 1 && must(S[i].noperands == 1)
    end

    # what an operand may be
    ops(i) = b.operands[S[i].offset+1:S[i].offset+S[i].noperands]
    for i in 1:n, x in ops(i)
        k = S[i].kind
        if isrow(x)
            d = rowof(x)
            must(1 <= d <= n && kindinfo(S[d].kind).value)
            must(at[d] in chain(at[i]) && (d < i || marked(at[d])))
        elseif isliteral(x) || isglobal(x)
            index = Int(x.bits & 0x3fffffff)
            must(1 <= index <= length(b.literals))
            must(isliteral(x) || b.literals[index] isa Union{GlobalRef,Core.BindingPartition})
        elseif x === UNDEF
            must(k in (K_EXIT, K_CONTINUE, K_ANYLOOP, K_TRY, K_STASH))
        elseif iscolumn(x)
            must(k === K_STASH)
        else
            must(x.bits & 0xf0000000 == 0xd0000000 && x.bits & 0x0fffffff != 0)
        end
    end

    # The operations around row `i` up to the start of its activation, inside out, each with the
    # regions that a jump to it leaves.
    function around(i)
        xs = Tuple{Int,Vector{Int}}[]
        left = Int[]
        for r in chain(at[i])
            push!(left, r)
            X = Int(R[r].owner)
            (X == 0 || kindinfo(S[X].kind).activation) && break
            push!(xs, (X, copy(left)))
        end
        return xs, left
    end
    exitsto = [Int[] for _ in 1:n]
    for i in 1:n
        k = S[i].kind
        xs, all = around(i)
        k === K_RETURN && must(!any(marked, all[2:end]))
        k === K_UNREACHABLE && must(!marked(at[i]))
        kindinfo(k).positional && must(!marked(at[i]))
        k in (K_EXIT, K_CONTINUE, K_STASH) || continue
        k === K_CONTINUE && must(1 <= S[i].aux <= nr)
        X = Int(k === K_CONTINUE ? R[S[i].aux].owner : S[i].aux)
        j = findfirst(x -> x[1] == X, xs)
        must(j !== nothing)
        left = xs[j][2]
        # its own region may end here even if it is unordered; the others may not be cut short
        must(!any(marked, k === K_STASH ? left : left[2:end]))
        if k === K_EXIT
            push!(exitsto[X], i)
        elseif k === K_CONTINUE
            must(S[X].kind === K_ANYLOOP && np(S[i].aux) == S[i].noperands)
        else
            must(S[X].kind === K_TRY && length(regionsof[X]) == 2 && left[end] == regionsof[X][1])
            # pairs, whose first parts are different columns in order
            xs = ops(i)
            must(iseven(length(xs)) && !any(!iscolumn, xs[1:2:end]) && !any(iscolumn, xs[2:2:end]))
            must(allunique(xs[1:2:end]) && issorted(columnof.(xs[1:2:end])) && columnof.(xs[1:2:end]) ⊆ 1:np(regionsof[X][2])-1)
        end
    end

    # `out` rows
    source = zeros(Int, n) # of an `out` row: its operation
    column = zeros(Int, n)
    for X in 1:n
        isempty(regionsof[X]) && continue
        last = Int(R[regionsof[X][end]].last)
        nout = 0
        while last + nout < n && S[last+nout+1].kind === K_OUT
            nout += 1
            source[last+nout] = X
            column[last+nout] = nout
        end
        kindinfo(S[X].kind).activation && continue
        if !isempty(exitsto[X])
            must(all(i -> S[i].noperands == nout, exitsto[X]))
        elseif !marked(at[X])
            must(nout == 0 && S[last+1].kind === K_UNREACHABLE)
        end
    end
    must(all(i -> S[i].kind !== K_OUT || source[i] != 0 && at[i] == at[source[i]], 1:n))

    # tokens
    function token(x::Operand)
        isrow(x) || return 0
        d = rowof(x)
        S[d].kind === K_GC_PRESERVE_BEGIN && return d
        (S[d].kind === K_OUT && !isempty(exitsto[source[d]])) || return 0
        marked(at[d]) && return 0
        ts = unique(Int[token(ops(i)[column[d]]) for i in exitsto[source[d]]])
        must(length(ts) == 1)
        return ts[1]
    end
    activation(i) = around(i)[2][end]
    for i in 1:n
        k = S[i].kind
        k === K_OUT && token(rowval(i))
        for x in ops(i)
            t = token(x)
            k === K_GC_PRESERVE_END && must(t != 0)
            t == 0 && continue
            must(k in (K_GC_PRESERVE_END, K_EXIT))
            must(activation(i) == activation(rowof(x)))
            k === K_EXIT && must(!marked(at[S[i].aux]))
            k === K_GC_PRESERVE_END &&
                must(!any(marked, chain(at[i])[1:findfirst(==(at[rowof(x)]), chain(at[i]))-1]))
        end
    end
    return
end
