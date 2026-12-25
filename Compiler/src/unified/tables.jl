# This file is a part of Julia. License is MIT: https://julialang.org/license

# The tables of a body, and the functions that read them.
#
# Rows are numbered in region preorder: an operation, its regions, its `out` rows, then the
# rest of the region around it. Rows and regions are named by `Int`s.

############
# operands #
############

"""
    Operand

What a statement refers to: the value of another row, a literal, a constant global, a
defined static parameter, or `UNDEF` (no value on this path). An operand is a value; using it
has no effect and cannot throw. Only a `stash` has others: before each value the number of the
column that gets it, `columnval`.
"""
struct Operand
    bits::UInt32 # 2 bits tag, 30 bits index
end

const TAG_MASK = 0xc0000000
const TAG_ROW = 0x00000000
const TAG_LITERAL = 0x40000000
const TAG_GLOBAL = 0x80000000
const TAG_OTHER = 0xc0000000
const TAG_SPARAM = 0xd0000000 # these two are part of `TAG_OTHER`, with 28 bits index
const TAG_STANDIN = 0xe0000000
const TAG_COLUMN = 0xf0000000
const SUBTAG_MASK = 0xf0000000

const UNDEF = Operand(TAG_OTHER)
"Not a value: what a map from joins to their sources holds for one that gets several values. Never in a body."
const SEVERAL = Operand(TAG_OTHER | 0x00000001)
"Not a value: what a map from old to new rows holds for a row that is gone. Never in a body."
const NOVALUE = Operand(TAG_OTHER | 0x00000002)

"The value of row `i`."
rowval(i::Int) = Operand(UInt32(i))
"The static parameter `i`, which is known to be defined."
sparamval(i::Int) = Operand(UInt32(i) | TAG_SPARAM)
"The `k`-th column of the state of a `try`. Not a value: in a `stash` it says what the operand behind it is for."
columnval(k::Int) = Operand(UInt32(k) | TAG_COLUMN)

isrow(x::Operand) = x.bits & TAG_MASK === TAG_ROW
isliteral(x::Operand) = x.bits & TAG_MASK === TAG_LITERAL
isglobal(x::Operand) = x.bits & TAG_MASK === TAG_GLOBAL
issparam(x::Operand) = x.bits & SUBTAG_MASK === TAG_SPARAM
"Does `x` stand for a row that comes later? Only while a body is built, see `standin!`."
isstandin(x::Operand) = x.bits & SUBTAG_MASK === TAG_STANDIN
iscolumn(x::Operand) = x.bits & SUBTAG_MASK === TAG_COLUMN

index30(x::Operand) = Int(x.bits & ~TAG_MASK)
index28(x::Operand) = Int(x.bits & ~SUBTAG_MASK)

"The row that `x` names. Only for `isrow(x)`."
rowof(x::Operand) = index30(x)
"The number of the static parameter `x`. Only for `issparam(x)`."
sparamof(x::Operand) = index28(x)
"The number of the column that `x` names. Only for `iscolumn(x)`."
columnof(x::Operand) = index28(x)

#########
# kinds #
#########

"The kind of a statement: one of the constants `K_...`."
struct Kind
    id::UInt8
end

# What the field `aux` of a row means.
const AUX_NONE = 0x00
const AUX_LITERAL = 0x01 # index of a literal: `auxvalue`
const AUX_ROW = 0x02     # the row of an enclosing operation: `target`
const AUX_REGION = 0x03  # a region of an enclosing `loop`: `targetregion`
const AUX_NUMBER = 0x04  # a number, as it is

const ANY = typemax(Int32)
const ALL = typemax(Int32)

struct KindInfo
    name::Symbol
    minoperands::Int32
    maxoperands::Int32
    aux::UInt8
    auxtype::Any       # type of the literal, for `AUX_LITERAL`
    value::Bool        # does the row have a value?
    terminator::Bool   # does it end a region?
    minregions::Int32
    maxregions::Int32
    supplied1::Int32   # number of leading parameters of the first region ...
    supplied::Int32    # ... and of the others that the operation itself supplies
    deletable::Bool    # may a row without uses go, if its flags say so? (`false`: never)
    positional::Bool   # does it mean something by its place? Then not in an unordered region
    activation::Bool   # do its regions run in an activation of their own?
end

const KINDS = KindInfo[]

function defkind(name::Symbol, minoperands::Int, maxoperands, aux::UInt8, @nospecialize(auxtype),
                 value::Bool, deletable::Bool, positional::Bool)
    push!(KINDS, KindInfo(name, Int32(minoperands), Int32(maxoperands), aux, auxtype, value,
        false, Int32(0), Int32(0), Int32(0), Int32(0), deletable, positional, false))
    return Kind(UInt8(length(KINDS)))
end
function defterminator(name::Symbol, minoperands::Int, maxoperands, aux::UInt8)
    push!(KINDS, KindInfo(name, Int32(minoperands), Int32(maxoperands), aux, Any, false,
        true, Int32(0), Int32(0), Int32(0), Int32(0), false, false, false))
    return Kind(UInt8(length(KINDS)))
end
function defoperation(name::Symbol, minoperands::Int, maxoperands, aux::UInt8, minregions::Int,
                      maxregions, supplied1, supplied, activation::Bool)
    push!(KINDS, KindInfo(name, Int32(minoperands), Int32(maxoperands), aux, Any, false,
        false, Int32(minregions), Int32(maxregions), Int32(supplied1), Int32(supplied),
        false, false, activation))
    return Kind(UInt8(length(KINDS)))
end

const AnyBinding = Union{GlobalRef,Core.BindingPartition}

# binders                                       operands  aux                       value  deletable  positional
const K_PARAM              = defkind(:param,              0, 0,   AUX_NONE, Any,      true,  false, false)
const K_OUT                = defkind(:out,                0, 0,   AUX_NONE, Any,      true,  false, false)
# structure                                     operands  aux         regions  supplied  activation
const K_BLOCK              = defoperation(:block,         0, 0,   AUX_NONE,    1, 1,   0,   0,   false)
const K_IF                 = defoperation(:if,            1, 1,   AUX_NONE,    2, 2,   0,   0,   false)
"A `loop`, with any number of regions. A pass that handles only natural loops asks `isloop`."
const K_ANYLOOP            = defoperation(:loop,          0, ANY, AUX_NONE,    1, ANY, 0,   0,   false)
const K_TRY                = defoperation(:try,           1, ANY, AUX_NONE,    1, 2,   0,   1,   false)
"An operation of a package that owns regions. Its results are `out` rows."
const K_EXTOP              = defoperation(:ext,           0, ANY, AUX_LITERAL, 1, ANY, ALL, ALL, true)
# terminators
const K_EXIT               = defterminator(:exit,         0, ANY, AUX_ROW)
const K_CONTINUE           = defterminator(:continue,     0, ANY, AUX_REGION)
const K_RETURN             = defterminator(:return,       1, 1,   AUX_NONE)
const K_UNREACHABLE        = defterminator(:unreachable,  0, 0,   AUX_NONE)
# exception state                               operands  aux                       value  deletable  positional
const K_STASH              = defkind(:stash,              0, ANY, AUX_ROW, Any,       false, false, true)
# calls
const K_CALL               = defkind(:call,               1, ANY, AUX_NONE, Any,      true,  true,  false)
const K_INVOKE             = defkind(:invoke,             1, ANY, AUX_LITERAL, Union{CodeInstance,MethodInstance}, true, true, false)
const K_INVOKE_MODIFY      = defkind(:invoke_modify,      2, ANY, AUX_LITERAL, Union{CodeInstance,MethodInstance}, true, true, false)
const K_NEW                = defkind(:new,                1, ANY, AUX_NONE, Any,      true,  true,  false)
const K_SPLATNEW           = defkind(:splatnew,           2, 2,   AUX_NONE, Any,      true,  true,  false)
const K_FOREIGNCALL        = defkind(:foreigncall,        0, ANY, AUX_LITERAL, Any,   true,  true,  false)
const K_CFUNCTION          = defkind(:cfunction,          0, ANY, AUX_LITERAL, Any,   true,  true,  false)
const K_NEW_OPAQUE_CLOSURE = defkind(:new_opaque_closure, 5, ANY, AUX_NONE, Any,      true,  true,  false)
# values
const K_REFINE             = defkind(:refine,             1, 1,   AUX_NONE, Any,      true,  true,  false)
const K_GETGLOBAL          = defkind(:getglobal,          0, 0,   AUX_LITERAL, AnyBinding, true, true, false)
const K_SETGLOBAL          = defkind(:setglobal,          1, 1,   AUX_LITERAL, AnyBinding, false, true, false)
const K_SPARAM             = defkind(:sparam,             0, 0,   AUX_NUMBER, Any,    true,  true,  false)
const K_SPARAM_ISDEFINED   = defkind(:sparam_isdefined,   0, 0,   AUX_NUMBER, Any,    true,  true,  false)
const K_COPYAST            = defkind(:copyast,            1, 1,   AUX_NONE, Any,      true,  true,  false)
const K_FOREIGNGLOBAL      = defkind(:foreignglobal,      0, ANY, AUX_LITERAL, Any,   true,  true,  false)
# checks
const K_THROW_UNDEF_IF_NOT = defkind(:throw_undef_if_not, 1, 1,   AUX_LITERAL, Any,   false, true,  false)
"`boundscheck`; its `aux` is one of `BOUNDSCHECK_OFF`, `BOUNDSCHECK_ON`, `BOUNDSCHECK_INHERITED`."
const K_BOUNDSCHECK        = defkind(:boundscheck,        0, 0,   AUX_NUMBER, Any,    true,  true,  false)
# markers
const K_GC_PRESERVE_BEGIN  = defkind(:gc_preserve_begin,  0, ANY, AUX_NONE, Any,      true,  false, true)
const K_GC_PRESERVE_END    = defkind(:gc_preserve_end,    1, 1,   AUX_NONE, Any,      false, false, true)
const K_ALIASSCOPE_BEGIN   = defkind(:aliasscope_begin,   0, 0,   AUX_NONE, Any,      false, false, true)
const K_ALIASSCOPE_END     = defkind(:aliasscope_end,     0, 0,   AUX_NONE, Any,      false, false, true)
const K_LOOPINFO           = defkind(:loopinfo,           0, 0,   AUX_LITERAL, Any,   false, false, true)
const K_COVERAGE           = defkind(:coverage,           0, 0,   AUX_NONE, Any,      false, false, true)
const K_LATESTWORLD        = defkind(:latestworld,        0, 0,   AUX_NONE, Any,      false, false, true)
"An expression without a kind of its own, which only the interpreter runs. `aux` is the `Expr`, see `HOLE`."
const K_EXPR               = defkind(:expr,               0, ANY, AUX_LITERAL, Expr,  true,  false, true)
"A deleted row."
const K_NOP                = defkind(:nop,                0, 0,   AUX_NONE, Any,      false, true,  false)
# operations of packages, without regions
const K_EXT                = defkind(:ext,                0, ANY, AUX_LITERAL, Any,   true,  true,  false)

"""
In the `Expr` that is the `aux` of a `foreigncall`, `foreignglobal`, `cfunction` or `expr`: here
stands an operand. The first operands take the place of each `HOLE`, and the others follow after
the arguments that are there.
"""
struct Hole end
const HOLE = Hole()
function countholes(ex::Expr)
    n = 0
    for a in ex.args
        n += a === HOLE ? 1 : isa(a, Expr) ? countholes(a) : 0
    end
    return n
end

"""
What the import and the export put in the place of a value of the code when there is none. A type of
its own, because the compiler compiles itself: `UNDEF`, `SEVERAL` and the like can be constants of the
code. So can a `Mark`, but only in a `QuoteNode`, see `quotemark`.
"""
struct Mark
    id::UInt8
end
const UNSET = Mark(0x00)    # undefined
const FROMBODY = Mark(0x01) # what the body of a `try` hands to a `PhiCNode`
const VARIES = Mark(0x02)   # not the same on all edges
quotemark(@nospecialize(x)) = isa(x, Mark) ? QuoteNode(x) : x

# The flags of statements that only the regions say, or that the import adds. The same bits as in `optimize.jl`
const FLAG_NOTHROW = UInt32(1) << 5
const FLAG_NOUB = UInt32(1) << 10
"For jumps: consistent, does not throw, no undefined behavior. Without them the analysis of effects thinks that a jump may throw."
const FLAGS_JUMP = UInt32(1) << 3 | FLAG_NOTHROW | FLAG_NOUB
"For rows that only name a value: also effect free, and ends"
const FLAGS_VALUE = FLAGS_JUMP | UInt32(1) << 4 | UInt32(1) << 6

const BOUNDSCHECK_OFF = 0
const BOUNDSCHECK_ON = 1
const BOUNDSCHECK_INHERITED = 2

# The heads of the `Expr`s that a row of these kinds stands for: `aux` if it is a literal, then the operands.
const HEADS = Union{Nothing,Symbol}[nothing for _ in 1:length(KINDS)]
for k in (K_CALL, K_INVOKE, K_INVOKE_MODIFY, K_NEW, K_SPLATNEW, K_NEW_OPAQUE_CLOSURE, K_COPYAST,
          K_THROW_UNDEF_IF_NOT, K_GC_PRESERVE_BEGIN, K_GC_PRESERVE_END, K_LATESTWORLD)
    HEADS[k.id] = KINDS[k.id].name
end
HEADS[K_SETGLOBAL.id] = :(=)
HEADS[K_ALIASSCOPE_BEGIN.id] = :aliasscope
HEADS[K_ALIASSCOPE_END.id] = :popaliasscope
HEADS[K_COVERAGE.id] = :code_coverage_effect
"The kind for an `Expr` with this head, if its arguments are the operands. Otherwise `K_EXPR`."
function kindof(head::Symbol)
    for id in 1:length(HEADS)
        HEADS[id] === head && KINDS[id].aux === AUX_NONE && return Kind(UInt8(id))
    end
    return K_EXPR
end

kindinfo(k::Kind) = KINDS[k.id]
# Passes ask these of every row, so the answers for all kinds are the bits of a number.
kindbits(f) = (bits = UInt64(0); for id in 1:length(KINDS); f(KINDS[id]) && (bits |= UInt64(1) << id); end; bits)
@assert length(KINDS) < 64
isamong(k::Kind, bits::UInt64) = !iszero(bits >> (k.id % UInt64) & 1)
const HASVALUE = kindbits(x -> x.value)
const TERMINATORS = kindbits(x -> x.terminator)
const OPERATIONS = kindbits(x -> x.maxregions !== Int32(0))
const DELETABLE = kindbits(x -> x.deletable)
"Does a row of this kind have a value? (The results of an operation are its `out` rows.)"
hasvalue(k::Kind) = isamong(k, HASVALUE)
"Does a row of this kind end its region?"
isterminator(k::Kind) = isamong(k, TERMINATORS)
"Does a row of this kind own regions?"
isoperation(k::Kind) = isamong(k, OPERATIONS)
isbinder(k::Kind) = k === K_PARAM || k === K_OUT
"May a row of this kind go if nothing uses it? Then its flags decide; otherwise never."
isdeletable(k::Kind) = isamong(k, DELETABLE)
"Does such a row mean something by its place? Then it does not stand in an unordered region."
ispositional(k::Kind) = kindinfo(k).positional
"Do the regions of such an operation run in an activation of their own?"
isactivation(k::Kind) = kindinfo(k).activation
"What `aux` means for this kind: one of the constants `AUX_...`."
auxkind(k::Kind) = kindinfo(k).aux

##########
# tables #
##########

struct Stmt
    kind::Kind
    region::Int32
    offset::Int32 # its operands are `operands[offset+1:offset+noperands]`
    noperands::Int32
    aux::Int32
    loc::NTuple{3,Int32}
end

struct Region
    owner::Int32   # row of the operation, 0 for the body
    parent::Int32  # the region around it, 0 for the body
    first::Int32
    last::Int32
    nparams::Int32 # the sign bit is the mark "unordered"
end
const UNORDERED_BIT = typemin(Int32)

"""
    Body

A function body: statements, operands, literals and a tree of regions. Region 1 is the whole
body, and its parameters are the arguments. The regions of one operation have consecutive
numbers, larger than that of the region around it.
"""
mutable struct Body
    const stmts::Vector{Stmt}
    const operands::Vector{Operand}
    const literals::Vector{Any}
    const regions::Vector{Region}
    unordered::Bool # is any region marked?
end
Body() = Body(Stmt[], Operand[], Any[], Region[], false)

const NOLOC = (Int32(0), Int32(0), Int32(0))

"""
    Column(name, default; remap, derive, canreplace, uses)

Data of a package, one value per row, that Base's passes carry along. What is `nothing` below
is the default.

- `remap(value, f)`: a copy of `value` where each operand `x` that names a row is `f(x)`, which
  is `NOVALUE` if the row is gone. `nothing`: values name no rows. May be called repeatedly.
- `derive(value)`: the value of a new row that stands in the place of a row with `value`.
  `nothing`: such a row gets `default`.
- `canreplace(old, new)`: may the uses of a row with the value `old` name a row with `new`
  instead? `nothing`: always.
- `uses`: do the rows that a value names count as used by its row?

The value of row `i` is `c.values[i]`, to read and to set, for each column `c` in `ir.columns`.
"""
struct Column
    name::Symbol
    values::Vector{Any}
    default::Any
    remap::Any
    derive::Any
    canreplace::Any
    uses::Bool
end
Column(name::Symbol, @nospecialize(default); @nospecialize(remap=nothing), @nospecialize(derive=nothing),
       @nospecialize(canreplace=nothing), uses::Bool=false) =
    Column(name, Any[], default, remap, derive, canreplace, uses)
"The same column without values."
emptycolumn(c::Column) = Column(c.name, Any[], c.default, c.remap, c.derive, c.canreplace, c.uses)

"""
Is the type `T` of a join news about a value of type `S` that comes in? What only the lattice knows does not count: no
stored code can say it.
"""
function saysmore(@nospecialize(T), @nospecialize(S))
    T, S = typeonly(T), typeonly(S)
    return T !== Any && T !== Union{} && T !== S && !(S <: T)
end
"`Any` also stands for lattice elements of the inference that this module does not know."
typeonly(@nospecialize(T)) = T isa Type ? T : T isa Core.Const ? typeof(T.val) :
    T isa Core.PartialStruct ? T.typ : T isa Core.PartialOpaque ? T.typ : Any

const NOCOLUMNS = Column[] # shared by all bodies without columns
const NOINTS = Int32[]    # the same for vectors that are often not needed
const NOOPERANDS = Operand[]

"""
    IR

A `Body` and what one compilation knows about it: a type, flags and call info per row, and
the fields `sptypes`, `valid_worlds`, `edges`, `debuginfo` and `meta`, which this module only
carries along. The argument types are the types of the parameters of region 1.
"""
mutable struct IR
    const body::Body
    const type::Vector{Any}
    const flag::Vector{UInt32}
    const info::Vector{Any} # empty if there is none
    columns::Vector{Column}
    sptypes::Any
    valid_worlds::Any
    edges::Any
    debuginfo::Any
    meta::Any
end
IR(body::Body, type::Vector{Any}, flag::Vector{UInt32}) =
    IR(body, type, flag, Any[], NOCOLUMNS, nothing, nothing, nothing, nothing, nothing)
IR() = IR(Body(), Any[], UInt32[])

########
# rows #
########

nrows(b::Body) = length(b.stmts)
kind(b::Body, i::Int) = b.stmts[i].kind
"The region in which row `i` stands."
regionof(b::Body, i::Int) = Int(b.stmts[i].region)
"The three numbers that `debuginfo` gives a meaning."
location(b::Body, i::Int) = b.stmts[i].loc

struct Operands <: AbstractVector{Operand}
    pool::Vector{Operand}
    offset::Int
    length::Int
end
length(xs::Operands) = xs.length
size(xs::Operands) = (xs.length,)
isempty(xs::Operands) = xs.length == 0
function getindex(xs::Operands, k::Int)
    1 <= k <= xs.length || throw(BoundsError(xs, k))
    return xs.pool[xs.offset+k]
end
iterate(xs::Operands, k::Int=1) = k > xs.length ? nothing : (xs.pool[xs.offset+k], k + 1)

"All operands of row `i`, as a vector that shares memory with the body."
operands(b::Body, i::Int) = (s = b.stmts[i]; Operands(b.operands, Int(s.offset), Int(s.noperands)))
noperands(b::Body, i::Int) = Int(b.stmts[i].noperands)
operand(b::Body, i::Int, k::Int) = operands(b, i)[k]

"Do the operands `x` and `y` name the same value? `false` also if that is not known, of a global and a literal for example."
issame(b::Body, x::Operand, y::Operand) =
    x === y || (isliteral(x) && isliteral(y) || isglobal(x) && isglobal(y)) && literal(b, x) === literal(b, y)

struct Uses
    xs::Operands
end
function iterate(u::Uses, k::Int=1)
    while k <= u.xs.length
        x = u.xs.pool[u.xs.offset+k]
        k += 1
        isrow(x) && return (rowof(x), k)
    end
    return nothing
end
Base.IteratorSize(::Type{Uses}) = Base.SizeUnknown()
Base.eltype(::Type{Uses}) = Int

"The rows whose values row `i` uses, once per operand."
uses(b::Body, i::Int) = Uses(operands(b, i))

"The object that a literal or global operand stands for; for a global the `GlobalRef` or `BindingPartition`."
literal(b::Body, x::Operand) = b.literals[index30(x)]

"The field `aux` of row `i` as it is stored. Its meaning is `auxkind(kind(b, i))`."
aux(b::Body, i::Int) = Int(b.stmts[i].aux)
"The object in `aux`, for `AUX_LITERAL`: a code instance, a binding, a name, a descriptor."
auxvalue(b::Body, i::Int) = b.literals[b.stmts[i].aux]

"The operation that an `exit` leaves, that a `continue` restarts or whose state a `stash` sets."
function target(b::Body, i::Int)
    s = b.stmts[i]
    if s.kind === K_CONTINUE
        return Int(b.regions[s.aux].owner)
    end
    @assert auxkind(s.kind) === AUX_ROW "row has no target"
    return Int(s.aux)
end
"The region that a `continue` restarts."
function targetregion(b::Body, i::Int)
    @assert kind(b, i) === K_CONTINUE "not a `continue`"
    return aux(b, i)
end

###########
# regions #
###########

"The number of regions of the body, which are `1:nregions(b)`."
nregions(b::Body) = length(b.regions)

"""
    regions(b, i)::UnitRange{Int}

The regions of row `i`: empty if it is not an operation. The body of an `if`, `loop` or `try`
is entered at the first; the second arm of an `if` and the handler of a `try` come second.
"""
function regions(b::Body, i::Int)
    isoperation(kind(b, i)) || return 1:0
    r = q = regionof(b, i + 1)
    @assert b.regions[r].owner == i
    # The numbers are consecutive, so look for the last one by doubling the step, then halving it.
    # A loop can have many regions, and each of its exits asks for them.
    step = 1
    while q + step <= nregions(b) && b.regions[q+step].owner == i
        q += step
        step *= 2
    end
    while step > 1
        step >>= 1
        if q + step <= nregions(b) && b.regions[q+step].owner == i
            q += step
        end
    end
    return r:q
end

"The operation that owns region `r`, 0 for region 1."
owner(b::Body, r::Int) = Int(b.regions[r].owner)
"The region around region `r`, 0 for region 1."
parent(b::Body, r::Int) = Int(b.regions[r].parent)
"Which region of its operation is `r`? `^L.k` is the one where this is `k`."
regionnumber(b::Body, r::Int) = r == 1 ? 1 : r - regionof(b, owner(b, r) + 1) + 1

"All rows of region `r`, including those of the regions inside it."
regionrows(b::Body, r::Int) = (q = b.regions[r]; Int(q.first):Int(q.last))
"The last row of region `r`, which is its terminator."
terminator(b::Body, r::Int) = Int(b.regions[r].last)
"The `param` rows of region `r`, which are its first."
params(b::Body, r::Int) = (q = b.regions[r]; Int(q.first):Int(q.first)+nparams(q)-1)
nparams(q::Region) = Int(q.nparams & ~UNORDERED_BIT)
"Row `i` and all rows of its regions, without its `out` rows."
extent(b::Body, i::Int) = i:lastrow(b, i)
function lastrow(b::Body, i::Int)
    rs = regions(b, i)
    return isempty(rs) ? i : Int(b.regions[last(rs)].last)
end
"The `out` rows of operation `i`."
function outs(b::Body, i::Int)
    j = k = lastrow(b, i)
    if isoperation(kind(b, i))
        while k < nrows(b) && kind(b, k + 1) === K_OUT
            k += 1
        end
    end
    return j+1:k
end

"The operation whose result the `out` row `i` is. Takes time for each `out` row before it."
function outowner(b::Body, i::Int)
    @assert kind(b, i) === K_OUT "not an `out` row"
    while kind(b, i) === K_OUT
        i -= 1
    end
    return owner(b, regionof(b, i))
end

"""
How many parameters of region `r`, counted from the first, does the operation itself supply?
The others are fed by operands, see `feed`. For the body of a function and for a region that
is an activation of its own these are all, for a handler it is the exception.
"""
function nsupplied(b::Body, r::Int)
    q = b.regions[r]
    q.owner == 0 && return nparams(q)
    inf = kindinfo(kind(b, Int(q.owner)))
    n = r == 1 || b.regions[r-1].owner != q.owner ? inf.supplied1 : inf.supplied
    return n === ALL ? nparams(q) : Int(n)
end

struct RegionRows
    body::Body
    range::UnitRange{Int}
end
function iterate(x::RegionRows, i::Int=first(x.range))
    i > last(x.range) && return nothing
    return (i, lastrow(x.body, i) + 1)
end
Base.IteratorSize(::Type{RegionRows}) = Base.SizeUnknown()
Base.eltype(::Type{RegionRows}) = Int

"The rows that stand in region `r` itself, without those of the regions inside it."
rows(b::Body, r::Int) = RegionRows(b, regionrows(b, r))

"Is region `r` marked: does the position of its rows mean nothing?"
isunordered(q::Region) = q.nparams < 0
isunordered(b::Body, r::Int) = isunordered(b.regions[r])
"Is any region marked?"
hasunordered(b::Body) = b.unordered

"The region in whose activation row `i` runs: 1, or a region of an operation with `isactivation`."
function activation(b::Body, i::Int)
    r = regionof(b, i)
    while r != 1 && !isactivation(kind(b, owner(b, r)))
        r = parent(b, r)
    end
    return r
end

"""
    isloop(b, i)

Is row `i` a natural loop: a `loop` with one region? One with several stands for irreducible
control flow, and `kind(b, i) === K_ANYLOOP` finds both. A pass that has not thought of several
headers uses `isloop` and treats the other form as an operation that it does not know.
"""
isloop(b::Body, i::Int) = kind(b, i) === K_ANYLOOP && length(regions(b, i)) == 1
"The innermost `loop`, of any form, that region `r` is in; 0 if there is none."
function innermostloop(b::Body, r::Int)
    while r != 1
        X = owner(b, r)
        kind(b, X) === K_ANYLOOP && return X
        r = parent(b, r)
    end
    return 0
end

#########
# joins #
#########

"""
    Feed

A row that gives values to the `param` or `out` rows of an operation:

| row        | gives values to                                                            |
|:-----------|:---------------------------------------------------------------------------|
| `exit`     | the `out` rows of its target                                                |
| `continue` | the parameters of the region that it restarts                               |
| `loop`     | the parameters of its first region                                          |
| `try`      | the parameters of its handler, after the exception (the initial state)      |
| `stash`    | some of these (the new state; the others keep what they have)               |

- `row`: this row
- `target`: the operation
- `region`: the region whose parameters are fed, or 0 for the `out` rows
- `skip`: how many operands stand before the values, and are none of them
- `count`: the number of values
- `base`: the row before the first that is fed; column `c` is row `base + c`
- `pairs`: is it a `stash`? Its operands are pairs of a column and a value, the columns in increasing order. All
  others have a value for each column: value `k` is that of column `k`.
"""
struct Feed
    row::Int
    target::Int
    region::Int
    skip::Int
    count::Int
    base::Int
    pairs::Bool
end
"The `k`-th value."
value(b::Body, f::Feed, k::Int) = operand(b, f.row, f.pairs ? 2k : f.skip + k)
"The column that gets the `k`-th value."
columnof(b::Body, f::Feed, k::Int) = f.pairs ? columnof(operand(b, f.row, 2k - 1)) : k
"The `param` or `out` row that receives the `k`-th value."
binder(b::Body, f::Feed, k::Int) = f.base + columnof(b, f, k)
"Which operand of the `stash` in row `i` is the value of column `c`? 0 if it does not set that one."
function stashedvalue(b::Body, i::Int, c::Int)
    xs = operands(b, i)
    lo, hi = 1, length(xs) >> 1
    while lo < hi
        m = (lo + hi) >>> 1
        columnof(xs[2m-1]) < c ? (lo = m + 1) : (hi = m)
    end
    return lo == hi && columnof(xs[2lo-1]) == c ? 2lo : 0
end
"The value for column `c`, `NOVALUE` if this is a `stash` that does not set it."
function valuefor(b::Body, f::Feed, c::Int)
    f.pairs || return value(b, f, c)
    k = stashedvalue(b, f.row, c)
    return k == 0 ? NOVALUE : operand(b, f.row, k)
end

"The `Feed` of row `i`, or `nothing` if it is none."
function feed(b::Body, i::Int)
    k = kind(b, i)
    n = noperands(b, i)
    if k === K_EXIT
        X = target(b, i)
        return Feed(i, X, 0, 0, n, lastrow(b, X), false)
    elseif k === K_CONTINUE
        return paramfeed(b, i, target(b, i), targetregion(b, i), 0, n)
    elseif k === K_ANYLOOP
        return paramfeed(b, i, i, first(regions(b, i)), 0, n)
    elseif k === K_STASH
        T = target(b, i)
        r = last(regions(b, T))
        return Feed(i, T, r, 0, n >> 1, Int(b.regions[r].first) + nsupplied(b, r) - 1, true)
    elseif k === K_TRY
        rs = regions(b, i)
        length(rs) == 2 && return paramfeed(b, i, i, last(rs), 1, n - 1)
    end
    return nothing
end
paramfeed(b::Body, i::Int, X::Int, r::Int, skip::Int, n::Int) =
    Feed(i, X, r, skip, n, Int(b.regions[r].first) + nsupplied(b, r) - 1, false)

struct Feeds
    body::Body
    range::UnitRange{Int}
    target::Int # 0: any
end
function iterate(x::Feeds, i::Int=first(x.range))
    while i <= last(x.range)
        f = feed(x.body, i)
        i += 1
        if f !== nothing && (x.target == 0 || f.target == x.target)
            return (f, i)
        end
    end
    return nothing
end
Base.IteratorSize(::Type{Feeds}) = Base.SizeUnknown()
Base.eltype(::Type{Feeds}) = Feed

"""
    feeds(b)
    feeds(b, X)

All `Feed`s of the body, or those whose target is operation `X`, in the order of the rows. The
second form looks at all rows inside `X`: to visit the joins of many operations use the first.
"""
feeds(b::Body) = Feeds(b, 1:nrows(b), 0)
feeds(b::Body, X::Int) = Feeds(b, extent(b, X), X)

#########
# order #
#########

"""
    isvisible(b, d, i)

May an operand of row `i` name row `d`? `d` stands in the region of `i` or in one around it,
and before `i` unless that region is unordered. (Whether `d` has a value is another question.)
"""
function isvisible(b::Body, d::Int, i::Int)
    q = regionof(b, d)
    d < i || isunordered(b, q) || return false
    return i in regionrows(b, q)
end

"""
    isbefore(b, i, j)

Does the order of the rows put row `i` before row `j`? In a body without unordered regions this
is `i < j`. In general, it is false both ways if the two stand in an unordered region, or in
different operations of one. It says nothing of which one depends on the other. Passes ask this
instead of comparing row numbers.
"""
function isbefore(b::Body, i::Int, j::Int)
    i < j || return false
    b.unordered || return true
    # the innermost region that contains both, and what contains `i` there
    r = regionof(b, i)
    x = i
    while !(j in regionrows(b, r))
        x = owner(b, r)
        r = parent(b, r)
    end
    # `j` in the same operation: in another region of it, or `i` is the operation
    return !isunordered(b, r) || j in extent(b, x)
end

struct RowOrder
    n::Int
    rows::Vector{Int32} # empty: as they stand
end
length(x::RowOrder) = x.n
Base.eltype(::Type{RowOrder}) = Int
function iterate(x::RowOrder, k::Int=1)
    k > x.n && return nothing
    return (isempty(x.rows) ? k : Int(x.rows[k]), k + 1)
end
"""
    defsfirst(b)

All rows, such that each comes after the rows whose values it uses, after the operation around
it, and, for a `param` or `out` row, after the values that it is fed, but for those from a
`continue`. In a body without unordered regions, these are the rows as they stand; in others,
where rows need each other in a circle, one of them comes before what it needs.
"""
function defsfirst(b::Body)
    n = nrows(b)
    b.unordered || return RowOrder(n, NOINTS)
    # The feeds of each join as linked lists: by operation for `out`s, by region for `param`s. What
    # a `continue` carries comes from an earlier iteration.
    outhead = zeros(Int32, n)
    paramhead = zeros(Int32, length(b.regions))
    next = zeros(Int32, n)
    for i in n:-1:1
        f = feed(b, i)
        (f === nothing || kind(b, i) === K_CONTINUE) && continue
        if f.region == 0
            next[i] = outhead[f.target]
            outhead[f.target] = i % Int32
        else
            next[i] = paramhead[f.region]
            paramhead[f.region] = i % Int32
        end
    end
    ofout = zeros(Int32, n) # of an `out` row: the operation
    for i in 2:n
        if kind(b, i) === K_OUT
            ofout[i] = kind(b, i - 1) === K_OUT ? ofout[i-1] : owner(b, regionof(b, i - 1)) % Int32
        end
    end
    order = Int32[]
    sizehint!(order, n)
    seen = falses(n)
    stack = Int32[]  # rows whose definitions are being visited ...
    pos = Int32[]    # ... and where in the list of them we are: an operand, or a feeding row
    function visit!(i::Int)
        seen[i] && return
        seen[i] = true
        push!(stack, i % Int32)
        k = kind(b, i)
        r = regionof(b, i)
        if k === K_OUT
            push!(pos, outhead[ofout[i]])
        elseif k === K_PARAM
            push!(pos, paramhead[r])
        else
            push!(pos, Int32(1))
        end
        nothing
    end
    for s in 1:n
        visit!(s)
        while !isempty(stack)
            i = Int(stack[end])
            p = Int(pos[end])
            x = NOVALUE
            if isbinder(kind(b, i))
                if p != 0
                    pos[end] = next[p]
                    f = feed(b, p)::Feed
                    i > f.base && (x = valuefor(b, f, i - f.base))
                end
            elseif p <= noperands(b, i)
                pos[end] = (p + 1) % Int32
                x = operand(b, i, p)
            else
                p = 0
            end
            if p == 0
                X = kind(b, i) === K_OUT ? Int(ofout[i]) : owner(b, regionof(b, i))
                if X != 0 && !seen[X]
                    visit!(X)
                else
                    push!(order, pop!(stack))
                    pop!(pos)
                end
            elseif isrow(x)
                visit!(rowof(x))
            end
        end
    end
    return RowOrder(n, order)
end

###########
# columns #
###########

rowtype(ir::IR, i::Int) = ir.type[i]
rowflag(ir::IR, i::Int) = ir.flag[i]
"The call info of row `i`, or `nothing`."
rowinfo(ir::IR, i::Int) = isempty(ir.info) ? nothing : ir.info[i]

"The extra column with this name, or `nothing`."
function column(ir::IR, name::Symbol)
    for c in ir.columns
        c.name === name && return c
    end
    return nothing
end

"Calls `f(d)` for each row `d` that an extra column with the bit `uses` names in row `i`."
function columnuses(f, ir::IR, i::Int)
    for c in ir.columns
        c.uses && columnrows(f, c, i)
    end
    return nothing
end
function columnrows(f, c::Column, i::Int)
    c.remap === nothing && return nothing
    c.remap(c.values[i], function (x::Operand)
        isrow(x) && f(rowof(x))
        return x
    end)
    return nothing
end

"Do the extra columns allow that the uses of row `i` name row `j` instead?"
function canreplace(ir::IR, i::Int, j::Int)
    for c in ir.columns
        if c.canreplace !== nothing
            c.canreplace(c.values[i], c.values[j])::Bool || return false
        end
    end
    return true
end
