# This file is a part of Julia. License is MIT: https://julialang.org/license

# Making a body. Rows are appended in their final order, so the number of a row is final.

"""
    Builder(ir::IR=IR(); unordered=false)

Appends rows to the empty `ir`. The body is open at the start, and `finish!` closes it.

    b = Builder()
    n = row!(b, K_PARAM, 0, Int)
    X, rs = operation!(b, K_ANYLOOP, 1); operand!(b, rowval(n))
    open!(b, rs[1]); ...; close!(b)
    y = row!(b, K_OUT, 0, Int)
    ...
    ir = finish!(b)

`b.region` is the open region. What there is so far can be read, and changed in place, through
`b.ir` and `b.ir.body`. But the end of a region is known only when it is closed, so what depends
on it has to wait: `regionrows`, `rows`, `terminator`, `extent`, `outs`, `isvisible`, `isbefore`
and the `feed` of an `exit`. `regions` works from the first row inside the operation on; until
then there is what `operation!` returned.
"""
mutable struct Builder
    const ir::IR
    region::Int            # the open region, 0 when the body is finished
    unordered::Int         # the outermost open region that is unordered, 0 if there is none
    loc::NTuple{3,Int32}   # location of rows that are given none
    standins::Vector{Operand} # what each stands for; `NOVALUE`: not known yet
end
const EMPTYVIEW = Operands(Operand[], 0, 0)

function Builder(ir::IR=IR(); unordered::Bool=false)
    body = ir.body
    @assert isempty(body.stmts) && isempty(body.regions)
    push!(body.regions, Region(Int32(0), Int32(0), Int32(1), Int32(0),
        unordered ? UNORDERED_BIT : Int32(0)))
    body.unordered = unordered
    return Builder(ir, 1, unordered ? 1 : 0, NOLOC, NOOPERANDS)
end

"Is the open region unordered?"
isunordered(b::Builder) = isunordered(b.ir.body, b.region)

"""
    row!(b, kind, aux=0, type=Any, flag=0x00000000, info=nothing, loc=b.loc)::Int

Append a row of any kind that owns no regions, and return its number. Its operands follow with
`operand!`. For `AUX_LITERAL`, `aux` is `literal!(b, x)`; for `exit` and `stash` it is the row
of the operation, for `continue` the region.
"""
row!(b::Builder, k::Kind, aux::Int=0, @nospecialize(type=Any), flag::UInt32=UInt32(0),
     @nospecialize(info=nothing), loc::NTuple{3,Int32}=b.loc) =
    row!(b, k, EMPTYVIEW, aux, type, flag, info, loc)

"""
The same with the operands `xs`: a view of another vector, or of the last operands in that of the body,
which stay where they are.
"""
function row!(b::Builder, k::Kind, xs::Operands, aux::Int, @nospecialize(type), flag::UInt32,
              @nospecialize(info), loc::NTuple{3,Int32})
    ir = b.ir
    body = ir.body
    offset = xs.offset % Int32
    if xs.pool !== body.operands
        offset = pushoperands!(body, xs)
    end
    push!(body.stmts, Stmt(k, b.region % Int32, offset, length(xs) % Int32, aux % Int32, loc))
    push!(ir.type, type)
    push!(ir.flag, flag)
    i = length(body.stmts)
    if !isempty(ir.info)
        push!(ir.info, info)
    elseif info !== nothing
        setinfo!(ir, i, info)
    end
    for c in ir.columns
        push!(c.values, c.default)
    end
    if k === K_PARAM
        q = body.regions[b.region]
        body.regions[b.region] = Region(q.owner, q.parent, q.first, q.last, q.nparams + Int32(1))
    end
    return i
end

"Append an operand to the last row."
function operand!(b::Builder, x::Operand)
    body = b.ir.body
    i = length(body.stmts)
    s = body.stmts[i]
    offset = s.offset
    if Int(offset) + Int(s.noperands) != length(body.operands)
        # the operands of an earlier row were set since this row began
        offset = pushoperands!(body, operands(body, i))
    end
    push!(body.operands, x)
    body.stmts[i] = Stmt(s.kind, s.region, offset, s.noperands + Int32(1), s.aux, s.loc)
    return nothing
end

# Put `xs` at the end of the table and return the offset. `xs` may be a view of the table.
function pushoperands!(body::Body, xs)
    offset = length(body.operands) % Int32
    for x in xs
        push!(body.operands, x)
    end
    return offset
end

"""
    setoperands!(b, i, xs)

Give row `i`, of any kind, the operands `xs` instead of those it has. This is for what is known
only later: which values an `exit` or `stash` has to carry when its operation ends, those of a
`continue` when the region that it restarts begins, or the state of a `try` before its handler.
"""
function setoperands!(b::Builder, i::Int, xs)
    body = b.ir.body
    s = body.stmts[i]
    offset = pushoperands!(body, xs)
    n = length(body.operands) - Int(offset)
    body.stmts[i] = Stmt(s.kind, s.region, offset, n % Int32, s.aux, s.loc)
    return nothing
end

"""
    emit!(b, kind, operands...; aux=0, type=Any, flag=0x00000000, info=nothing, loc=b.loc)::Operand

`row!` with its operands, and the value of the row. For code that need not be fast.
"""
function emit!(b::Builder, k::Kind, xs::Operand...; aux::Int=0, @nospecialize(type=Any),
               flag::UInt32=UInt32(0), @nospecialize(info=nothing), loc::NTuple{3,Int32}=b.loc)
    i = row!(b, k, aux, type, flag, info, loc)
    for x in xs
        operand!(b, x)
    end
    return rowval(i)
end

"Add `x` to the literals. Returns the `aux` that names it."
function literal!(b::Builder, @nospecialize(x))
    push!(b.ir.body.literals, x)
    return length(b.ir.body.literals)
end
"An operand that is the object `x`."
literalval!(b::Builder, @nospecialize(x)) = Operand(literal!(b, x) % UInt32 | TAG_LITERAL)
"An operand that is the value of the constant global `x`, a `GlobalRef` or `BindingPartition`."
globalval!(b::Builder, x::AnyBinding) = Operand(literal!(b, x) % UInt32 | TAG_GLOBAL)

"""
    operation!(b, kind, n, aux=0, flag=0x00000000, loc=b.loc, xs=no operands) -> i, regions

Append an operation with `n` regions. Its operands follow with `operand!`, then each region, in
order, between `open!` and `close!`, then its `out` rows. The numbers of all its regions are
known from here on, so that a `continue` can name one that comes later.
"""
function operation!(b::Builder, k::Kind, n::Int, aux::Int=0, flag::UInt32=UInt32(0),
                    loc::NTuple{3,Int32}=b.loc, xs::Operands=EMPTYVIEW)
    @assert isoperation(k)
    i = row!(b, k, xs, aux, Any, flag, nothing, loc)
    regions = b.ir.body.regions
    r = length(regions)
    for _ in 1:n
        push!(regions, Region(i % Int32, b.region % Int32, Int32(0), Int32(0), Int32(0)))
    end
    return i, r+1:r+n
end

"The next row is the first of region `r`, which stands in the open region."
function open!(b::Builder, r::Int; unordered::Bool=false)
    body = b.ir.body
    q = body.regions[r]
    @assert q.parent == b.region && q.first == 0 "the region is not one to open here"
    body.regions[r] = Region(q.owner, q.parent, (length(body.stmts) + 1) % Int32, Int32(0),
        unordered ? UNORDERED_BIT : Int32(0))
    if unordered
        body.unordered = true
        b.unordered == 0 && (b.unordered = r)
    end
    b.region = r
    return nothing
end

"The last row was the last of the open region."
function close!(b::Builder)
    body = b.ir.body
    q = body.regions[b.region]
    body.regions[b.region] = Region(q.owner, q.parent, q.first, length(body.stmts) % Int32, q.nparams)
    b.unordered == b.region && (b.unordered = 0)
    b.region = Int(q.parent)
    return nothing
end

"Close the body, put the values in for stand-ins, and return the `IR`."
function finish!(b::Builder)
    @assert b.region == 1 "a region is still open"
    close!(b)
    isempty(b.standins) || settle!(b)
    return b.ir
end

#############
# stand-ins #
#############

"""
    standin!(b)::Operand

An operand for a row that comes later, to be known by `fulfill!` before `finish!`. Only in an
unordered region or inside of one: nowhere else can a row use a later one.
"""
function standin!(b::Builder)
    b.unordered == 0 && error("a row in an ordered region can only use earlier rows")
    b.standins === NOOPERANDS && (b.standins = Operand[])
    push!(b.standins, NOVALUE)
    return Operand(length(b.standins) % UInt32 | TAG_STANDIN)
end

"""
    fulfill!(b, s, x)

The stand-in `s` is the value `x`, which may be another stand-in. If that leads back to `s`
(`resolve(b, x) === s`), there is no such value and this throws.
"""
function fulfill!(b::Builder, s::Operand, x::Operand)
    k = index28(s)
    @assert isstandin(s) && b.standins[k] === NOVALUE
    x = resolve(b, x)
    x === s && error("a stand-in stands for itself")
    b.standins[k] = x
    return nothing
end

"What `x` stands for, as far as it is known: a stand-in only if nothing is known yet."
function resolve(b::Builder, x::Operand)
    isstandin(x) || return x
    y = x
    while isstandin(y)
        z = b.standins[index28(y)]
        z === NOVALUE && break
        y = z
    end
    while isstandin(x) && x !== y # so that long chains are followed once
        k = index28(x)
        x = b.standins[k]
        b.standins[k] = y
    end
    return y
end

function settle!(b::Builder)
    ir = b.ir
    pool = ir.body.operands
    for k in 1:length(pool)
        isstandin(pool[k]) || continue
        x = resolve(b, pool[k])
        isstandin(x) && error("a stand-in was never fulfilled")
        pool[k] = x
    end
    f = function (x::Operand)
        x = resolve(b, x)
        return isstandin(x) ? NOVALUE : x
    end
    for c in ir.columns
        c.remap === nothing && continue
        for i in 1:length(c.values)
            c.values[i] = c.remap(c.values[i], f)
        end
    end
    return nothing
end

######################
# copying statements #
######################

"""
    appendliterals!(b, body)::Int

Add all literals of another body. The result is the offset that `moved` and an `aux` that is a
literal need: the literal `k` of `body` is `k + offset` here.
"""
function appendliterals!(b::Builder, body::Body)
    offset = length(b.ir.body.literals)
    append!(b.ir.body.literals, body.literals)
    return offset
end
"The operand `x` of another body whose literals were added at `offset`. Not for rows."
function moved(x::Operand, offset::Int)
    return isliteral(x) || isglobal(x) ? Operand(x.bits + offset % UInt32) : x
end
