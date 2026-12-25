# This file is a part of Julia. License is MIT: https://julialang.org/license

# Changes in place, on a body that the caller owns: row numbers stay valid. What changes the
# structure is a walk that copies the body into a `Builder`.

"A copy that shares nothing but the objects in it."
copy(b::Body) = Body(copy(b.stmts), copy(b.operands), copy(b.literals), copy(b.regions), b.unordered)
function copy(ir::IR)
    columns = isempty(ir.columns) ? NOCOLUMNS : Column[copy(c) for c in ir.columns]
    return IR(copy(ir.body), copy(ir.type), copy(ir.flag), copy(ir.info), columns,
        ir.sptypes, ir.valid_worlds, ir.edges, ir.debuginfo, ir.meta)
end
copy(c::Column) = Column(c.name, copy(c.values), c.default, c.remap, c.derive, c.canreplace, c.uses)

"""
An `IR` without rows that is otherwise like `ir`: the same `sptypes` and so on, and the same
extra columns, without values. A walk that copies `ir` builds this. With a copy of the `literals`
of `ir`, their numbers stay valid.
"""
function emptycopy(ir::IR, literals::Vector{Any}=Any[])
    columns = isempty(ir.columns) ? NOCOLUMNS : Column[emptycolumn(c) for c in ir.columns]
    return IR(Body(Stmt[], Operand[], literals, Region[], false), Any[], UInt32[], Any[], columns,
        ir.sptypes, ir.valid_worlds, ir.edges, ir.debuginfo, ir.meta)
end

function setoperand!(b::Body, i::Int, k::Int, x::Operand)
    s = b.stmts[i]
    1 <= k <= s.noperands || throw(BoundsError(operands(b, i), k))
    b.operands[s.offset+k] = x
    return nothing
end
setoperand!(ir::IR, i::Int, k::Int, x::Operand) = setoperand!(ir.body, i, k, x)
settype!(ir::IR, i::Int, @nospecialize(type)) = (ir.type[i] = type; nothing)
setflag!(ir::IR, i::Int, flag::UInt32) = (ir.flag[i] = flag; nothing)
function setinfo!(ir::IR, i::Int, @nospecialize(info))
    if isempty(ir.info)
        info === nothing && return nothing
        for _ in 1:nrows(ir.body)
            push!(ir.info, nothing)
        end
    end
    ir.info[i] = info
    return nothing
end

"Add a literal to a finished body. Returns the `aux` that names it."
literal!(ir::IR, @nospecialize(x)) = (push!(ir.body.literals, x); length(ir.body.literals))
literalval!(ir::IR, @nospecialize(x)) = Operand(literal!(ir, x) % UInt32 | TAG_LITERAL)
globalval!(ir::IR, x::AnyBinding) = Operand(literal!(ir, x) % UInt32 | TAG_GLOBAL)

"May a row of this kind be replaced or deleted in place?"
isreplaceable(k::Kind) =
    !(isterminator(k) || isoperation(k) || isbinder(k) || k === K_STASH)

"""
    replacerow!(ir, i, kind, operands, aux=0)

Make row `i` another statement, with the same type, flags, info, location and extra columns:
change those with `settype!` and so on. Neither the old nor the new kind may be a terminator, a
binder, a `stash` or an operation. `operands` may be any iterator, also one over the operands that
the row has.
"""
function replacerow!(ir::IR, i::Int, k::Kind, xs, aux::Int=0)
    b = ir.body
    s = b.stmts[i]
    @assert isreplaceable(s.kind) && isreplaceable(k) "row cannot be replaced in place"
    # Not where the old ones are: `xs` may read those, in any order.
    offset = pushoperands!(b, xs)
    n = length(b.operands) - Int(offset)
    b.stmts[i] = Stmt(k, s.region, offset, n % Int32, aux % Int32, s.loc)
    return nothing
end

"Delete row `i`, which nothing may use: it becomes a `nop`, which the next rebuild drops."
function deleterow!(ir::IR, i::Int)
    replacerow!(ir, i, K_NOP, ())
    ir.type[i] = Any
    ir.flag[i] = UInt32(0)
    setinfo!(ir, i, nothing)
    for c in ir.columns
        c.values[i] = c.default
    end
    return nothing
end

"Give each row the default value of `c`, and add it to the columns."
function addcolumn!(ir::IR, c::Column)
    @assert column(ir, c.name) === nothing "there is a column with this name"
    c = emptycolumn(c)
    for _ in 1:nrows(ir.body)
        push!(c.values, c.default)
    end
    ir.columns = push!(copy(ir.columns), c)
    return c
end
