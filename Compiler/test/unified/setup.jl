# This file is a part of Julia. License is MIT: https://julialang.org/license

using Test, Random

include("../setup_Compiler.jl")

using .Compiler: UnifiedIR
using .UnifiedIR: AUX_LITERAL, AUX_NONE, AUX_NUMBER, AUX_REGION, AUX_ROW, Body, Builder, Column,
    Feed, HOLE, IR, KINDS, K_ALIASSCOPE_BEGIN, K_ALIASSCOPE_END, K_ANYLOOP, K_BLOCK,
    K_BOUNDSCHECK, K_CALL, K_CFUNCTION, K_CONTINUE, K_COPYAST, K_COVERAGE, K_EXIT, K_EXPR, K_EXT,
    K_EXTOP, K_FOREIGNCALL, K_FOREIGNGLOBAL, K_GC_PRESERVE_BEGIN, K_GC_PRESERVE_END, K_GETGLOBAL,
    K_IF, K_INVOKE, K_INVOKE_MODIFY, K_LATESTWORLD, K_LOOPINFO, K_NEW, K_NEW_OPAQUE_CLOSURE, K_NOP,
    K_OUT, K_PARAM, K_REFINE, K_RETURN, K_SETGLOBAL, K_SPARAM, K_SPARAM_ISDEFINED, K_SPLATNEW,
    K_STASH, K_THROW_UNDEF_IF_NOT, K_TRY, K_UNREACHABLE, Kind, NOLOC, NOVALUE, Operand, Operands,
    Problem, Region, Stmt, UNDEF, activation, addcolumn!, appendliterals!, aux, auxkind, auxvalue,
    binder, close!, column, columnof, columnuses, columnval, defsfirst, deleterow!, emit!, emptycopy, exact_text, extent, feed,
    feeds, finish!, fulfill!, globalval!, hasunordered, hasvalue, isactivation, isbefore, isbinder, iscolumn,
    isglobal, isliteral, isloop, isoperation, isrow, issparam, isstandin, isterminator, isunordered,
    isvisible, kind, kindinfo, literal, literal!, literalval!, location, moved, noperands, nregions,
    nrows, nsupplied, open!, operand, operand!, operands, operation!, outs, owner, params, parent,
    regionnumber, regionof, regionrows, regions, replacerow!, resolve, row!, rowflag, rowinfo,
    rowof, rows, rowtype, rowval, setflag!, setinfo!, setoperand!, setoperands!, settype!, sparamof,
    sparamval, standin!, stashedvalue, target, targetregion, terminator, uses, value, valuefor, verify

"""
    op!(b, kind, operands, fs...; unordered=false, aux=0) -> X

An operation with one region per function in `fs`, which is called with the operation and its
regions and appends the rows. `unordered`: one mark, or one for each region.
"""
function op!(b::Builder, k::Kind, xs, fs...; unordered=false, aux::Int=0)
    X, rs = operation!(b, k, length(fs), aux)
    foreach(x -> operand!(b, x), xs)
    for (j, f) in enumerate(fs)
        open!(b, rs[j]; unordered = unordered isa Bool ? unordered : unordered[j])
        f(X, rs)
        close!(b)
    end
    return X
end

"A body with a `Bool` and an `Int` parameter, whose other rows `f(b, c, n)` appends."
function body(f; unordered::Bool=false)
    b = Builder(; unordered)
    c = emit!(b, K_PARAM; type=Bool)
    n = emit!(b, K_PARAM; type=Int)
    f(b, c, n)
    return finish!(b)
end

"The operands of a `stash`, from one value for each column: `nothing` for one that keeps what it has."
pairs_(xs...) = Operand[y for (k, x) in enumerate(xs) if x !== nothing for y in (columnval(k), x)]

struct Descriptor
    name::Symbol
end

"Where the sources are. In the system image, the file of a method is relative to `base/`."
function pkgdir_unified()
    dir = dirname(String(first(methods(verify)).file))
    return isabspath(dir) ? dir : joinpath(Sys.BINDIR, Base.DATAROOTDIR, "julia", "Compiler", "src", "unified")
end
