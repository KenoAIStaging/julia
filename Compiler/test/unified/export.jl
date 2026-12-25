# This file is a part of Julia. License is MIT: https://julialang.org/license

include("setup.jl")
include("compile.jl")

using Base.ScopedValues: ScopedValue, Scope
using Core: Argument, SSAValue
using Core.IR
using .Compiler: export_codeinfo, export_ircode, inflate_ir, verify_ir
using .UnifiedIR: ExportError

"The statements for `ir`, after the checks that hold for every export."
function exported(ir::IR)
    @test isempty(verify(ir))
    src = export_codeinfo(ir, like(ir))
    n = length(src.code)
    @test n == length(src.ssavaluetypes) == length(src.ssaflags)
    # the same with jumps that name blocks
    new = export_ircode(ir)
    verify_ir(new)
    @test length(new.stmts) == n
    verify_ir(inflate_ir(src, Compiler.VarState[], new.argtypes))
    for (p, block) in enumerate(new.cfg.blocks)
        @test !isempty(block.stmts)
        for q in block.succs
            @test p in new.cfg.blocks[q].preds
        end
    end
    return src.code
end

"Compile the exported code of `ir`, whose first parameter is not used, and call it."
runs(ir::IR, args...) = compile(ir)(args...)

"A body with an unused, a `Bool` and an `Int` parameter, whose other rows `f(b, c, n)` appends."
function closurebody(f)
    b = Builder()
    emit!(b, K_PARAM)
    c = emit!(b, K_PARAM; type=Bool)
    n = emit!(b, K_PARAM; type=Int)
    f(b, c, n)
    return finish!(b)
end
op!(f::Function, b::Builder, k::Kind, xs) = op!(b, k, xs, f)
lit(b, @nospecialize(x)) = literalval!(b, x)
exits(xs...) = b -> (X, _) -> emit!(b, K_EXIT, xs...; aux=X)
heads(code, h::Symbol) = findall(x -> Meta.isexpr(x, h), code)

const _1, _2, _3 = Argument(1), Argument(2), Argument(3)

@testset "statements" begin
    g = GlobalRef(Base, :pi)
    order = GlobalRef(Core, :setglobal_partition)
    meta = Expr(:foreigncall, HOLE, Int, Core.svec(Int), 0, :ccall)
    add(b, k, xs...; aux=0) = emit!(b, k, xs...; aux, type=Any)
    # each kind with a statement of its own, and what it becomes
    cases = Any[
        ((b, x) -> add(b, K_CALL, lit(b, sin), x)) => Expr(:call, sin, _1),
        ((b, x) -> add(b, K_CALL, lit(b, :a), x)) => Expr(:call, QuoteNode(:a), _1),
        ((b, x) -> add(b, K_CALL, globalval!(b, g), x)) => Expr(:call, g, _1),
        # the optimizer writes the order `nothing` with a quote
        ((b, x) -> add(b, K_CALL, globalval!(b, order), x, lit(b, nothing), lit(b, nothing))) =>
            Expr(:call, order, _1, nothing, QuoteNode(nothing)),
        ((b, x) -> add(b, K_INVOKE, lit(b, sin), x; aux=literal!(b, :mi))) => Expr(:invoke, :mi, sin, _1),
        ((b, x) -> add(b, K_NEW, lit(b, Ref{Any}), x)) => Expr(:new, Ref{Any}, _1),
        ((b, x) -> add(b, K_SPLATNEW, lit(b, Ref{Any}), x)) => Expr(:splatnew, Ref{Any}, _1),
        ((b, x) -> add(b, K_REFINE, x)) => PiNode(_1, Any),
        ((b, x) -> add(b, K_GETGLOBAL; aux=literal!(b, g))) => g,
        ((b, x) -> add(b, K_SETGLOBAL, x; aux=literal!(b, g))) => Expr(:(=), g, _1),
        ((b, x) -> add(b, K_FOREIGNCALL, lit(b, :f), x; aux=literal!(b, meta))) =>
            Expr(:foreigncall, QuoteNode(:f), Int, Core.svec(Int), 0, :ccall, _1),
        ((b, x) -> add(b, K_FOREIGNGLOBAL; aux=literal!(b, Expr(:foreignglobal, QuoteNode(:f))))) =>
            Expr(:foreignglobal, QuoteNode(:f)),
        ((b, x) -> add(b, K_CFUNCTION, x; aux=literal!(b, Expr(:cfunction, Ptr{Cvoid}, HOLE, Int, Core.svec(), QuoteNode(:ccall))))) =>
            Expr(:cfunction, Ptr{Cvoid}, _1, Int, Core.svec(), QuoteNode(:ccall)),
        ((b, x) -> add(b, K_NEW_OPAQUE_CLOSURE, lit(b, Tuple{}), lit(b, Int), lit(b, Int), lit(b, true), x)) =>
            Expr(:new_opaque_closure, Tuple{}, Int, Int, true, _1),
        ((b, x) -> add(b, K_EXPR, x; aux=literal!(b, Expr(:method, Expr(:x, g, HOLE))))) => Expr(:method, Expr(:x, g, _1)),
        ((b, x) -> add(b, K_THROW_UNDEF_IF_NOT, x; aux=literal!(b, :v))) => Expr(:throw_undef_if_not, :v, _1),
        ((b, x) -> add(b, K_SPARAM; aux=2)) => Expr(:static_parameter, 2),
        ((b, x) -> add(b, K_SPARAM_ISDEFINED; aux=2)) => Expr(:isdefined, Expr(:static_parameter, 2)),
        ((b, x) -> add(b, K_BOUNDSCHECK; aux=UnifiedIR.BOUNDSCHECK_INHERITED)) => Expr(:boundscheck),
        ((b, x) -> add(b, K_BOUNDSCHECK; aux=UnifiedIR.BOUNDSCHECK_OFF)) => Expr(:boundscheck, false),
        ((b, x) -> add(b, K_COPYAST, x)) => Expr(:copyast, _1),
        ((b, x) -> add(b, K_ALIASSCOPE_BEGIN)) => Expr(:aliasscope),
        ((b, x) -> add(b, K_ALIASSCOPE_END)) => Expr(:popaliasscope),
        ((b, x) -> add(b, K_COVERAGE)) => Expr(:code_coverage_effect),
        ((b, x) -> add(b, K_LATESTWORLD)) => Expr(:latestworld),
    ]
    b = Builder()
    x = emit!(b, K_PARAM)
    for (add, _) in cases
        add(b, x)
        emit!(b, K_NOP) # stands for no statement
    end
    emit!(b, K_RETURN, x)
    src = export_codeinfo(finish!(b), TEMPLATE)
    @test src.code == Any[last.(cases); ReturnNode(_1)]
end

const LATERCONSTANT = 5
@testset "a constant that is not one in all worlds" begin
    world = Base.get_world_counter()
    partition = Base.lookup_binding_partition(world, convert(Core.Binding, GlobalRef(@__MODULE__, :LATERCONSTANT)))
    ir = closurebody() do b, c, n
        emit!(b, K_RETURN, emit!(b, K_CALL, lit(b, Base.add_int), n, globalval!(b, partition); type=Int))
    end
    @test exported(ir) == Any[Expr(:call, Base.add_int, _3, partition), ReturnNode(SSAValue(1))]
    @test runs(ir, true, 1) == 6
end

@testset "a value with another type further out" begin
    # A value of type `S` goes through a `block` whose result has the type `T`, with one `exit` or two. That type may hold only
    # where the result is used, so no `PiNode` says it. How many phi nodes with one value for all are there?
    nphi(first, S, T; withtry=false, nexits=2) = (code = exported(closurebody() do b, c, n
        withtry && op!(b, K_TRY, (UNDEF,), exits()(b), (T, _) -> (emit!(b, K_PARAM); emit!(b, K_EXIT; aux=T)))
        X, arms = operation!(b, K_IF, 2)
        operand!(b, c)
        for (r, x) in zip(arms, (first, nothing))
            open!(b, r)
            y = x === nothing ? emit!(b, K_CALL, literalval!(b, identity), n; type=S) : x
            emit!(b, K_EXIT, y; aux=X)
            close!(b)
        end
        x = emit!(b, K_OUT; type=S)
        Y, rs = operation!(b, K_BLOCK, 1)
        open!(b, rs[1])
        if nexits == 2
            Z, arms = operation!(b, K_IF, 2)
            operand!(b, c)
            open!(b, arms[1])
            emit!(b, K_CALL, literalval!(b, identity), n)
            emit!(b, K_EXIT, x; aux=Y)
            close!(b)
            open!(b, arms[2])
            emit!(b, K_EXIT; aux=Z)
            close!(b)
        end
        emit!(b, K_EXIT, x; aux=Y)
        close!(b)
        y = emit!(b, K_OUT; type=T)
        emit!(b, K_THROW_UNDEF_IF_NOT, c; aux=literal!(b, :y))
        emit!(b, K_RETURN, y)
    end); @test !any(x -> x isa PiNode, code); count(x -> x isa PhiNode && length(x.values) == 2 && x.values[1] === x.values[2], code))
    one = rowval(3) # the `Int` parameter
    for withtry in (false, true)
        @test nphi(one, Any, Int; withtry) == 1
        @test nphi(one, Any, Int; withtry, nexits=1) == 0
        @test nphi(one, Int, Any; withtry) == 0
        @test nphi(one, Core.Const(5), Int; withtry) == 0
        @test nphi(one, Int, Core.Const(5); withtry) == 0 # what only the lattice knows does not need one
    end
end

@testset "types, flags, info and locations" begin
    b = Builder()
    x = emit!(b, K_PARAM; type=Int)
    y = emit!(b, K_CALL, lit(b, -), x; type=Core.Const(3), flag=0x00000478, loc=(Int32(5), Int32(1), Int32(2)))
    emit!(b, K_RETURN, y; type=Any, loc=(Int32(6), Int32(0), Int32(0)))
    ir = finish!(b)
    setinfo!(ir, rowof(y), Compiler.MethodResultPure())
    new = export_ircode(ir)
    @test new.stmts.type == Any[Core.Const(3), Any]
    @test new.stmts.flag == UInt32[0x478, 0]
    @test new.stmts.info[1] === Compiler.MethodResultPure()
    @test new.stmts.info[2] === Compiler.NoCallInfo()
    @test new.stmts.line == Int32[5, 1, 2, 6, 0, 0]
    ir.meta = Expr[Expr(:meta, :inline)]
    before = copy(TEMPLATE.code)
    src = export_codeinfo(ir, TEMPLATE)
    @test src.code == Any[Expr(:call, -, _1), ReturnNode(SSAValue(1)), Expr(:meta, :inline)]
    @test src.ssavaluetypes == Any[Int, Any, Any] && src.ssaflags == UInt32[0x478, 0, 0]
    @test src.debuginfo.linetable === TEMPLATE.debuginfo
    @test Compiler.getdebugidx(src.debuginfo, 1) == (5, 1, 2)
    @test src !== TEMPLATE && TEMPLATE.code == before # `like` stays as it was
end

@testset "blocks begin only where something jumps to" begin
    # both sides go on with the same value: no branch is left
    ir = closurebody() do b, c, n
        X = op!(b, K_IF, (c,), exits(n)(b), exits(n)(b))
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Int))
    end
    @test exported(ir) == Any[ReturnNode(_3)]
    # ... but the condition may be no `Bool`
    ir = closurebody() do b, c, n
        op!(b, K_IF, (n,), exits()(b), exits()(b))
        emit!(b, K_RETURN, n)
    end
    @test exported(ir) == Any[GotoIfNot(_3, 3), GotoNode(3), ReturnNode(_3)]
    @test_throws TypeError(:if, Bool, 1) runs(ir, true, 1)
    # different values
    ir = closurebody() do b, c, n
        op!(b, K_IF, (c,), exits(n)(b), exits(lit(b, 0))(b))
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Int))
    end
    @test exported(ir) == Any[GotoIfNot(_2, 3), GotoNode(3), PhiNode(Int32[2, 1], Any[_3, 0]), ReturnNode(SSAValue(3))]
    @test runs(ir, true, 7) == 7 && runs(ir, false, 7) == 0
    # ... of which only the last one differs
    ir = closurebody() do b, c, n
        op!(b, K_IF, (c,), exits(n, lit(b, 1))(b), exits(n, lit(b, 2))(b))
        os = emit!(b, K_OUT; type=Int), emit!(b, K_OUT; type=Int)
        emit!(b, K_RETURN, emit!(b, K_CALL, lit(b, tuple), os...))
    end
    @test count(x -> x isa PhiNode, exported(ir)) == 1
    @test runs(ir, true, 7) == (7, 1) && runs(ir, false, 7) == (7, 2)
    # an exit of an exit goes to the last target at once; what follows an operation without exits is gone
    ir = closurebody() do b, c, n
        op!(b, K_BLOCK, ()) do X, _
            op!(b, K_BLOCK, ()) do Y, _
                op!(b, K_IF, (c,), (Z, _) -> emit!(b, K_EXIT; aux=Y), (Z, _) -> emit!(b, K_RETURN, n))
                emit!(b, K_UNREACHABLE)
            end
            emit!(b, K_EXIT; aux=X)
        end
        emit!(b, K_RETURN, c)
    end
    @test exported(ir) == Any[GotoIfNot(_2, 3), GotoNode(4), ReturnNode(_3), ReturnNode(_2)]
end

@testset "loops" begin
    # `n` steps down to 0; the parameter that always is the same value needs no phi node
    ir = closurebody() do b, c, n
        L = op!(b, K_ANYLOOP, (n, c)) do L, rs
            i = emit!(b, K_PARAM; type=Int)
            d = emit!(b, K_PARAM; type=Bool)
            z = emit!(b, K_CALL, lit(b, ===), i, lit(b, 0); type=Bool)
            op!(b, K_IF, (z,), (X, _) -> emit!(b, K_EXIT, d; aux=L), exits()(b))
            emit!(b, K_LOOPINFO; aux=literal!(b, Expr(:loopinfo, :ivdep)))
            j = emit!(b, K_CALL, lit(b, -), i, lit(b, 1); type=Int)
            emit!(b, K_CONTINUE, j, d; aux=rs[1])
        end
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Bool))
    end
    @test exported(ir) == Any[
        nothing, # a phi node must not stand in the first block
        PhiNode(Int32[1, 8], Any[_3, SSAValue(6)]),
        Expr(:call, ===, SSAValue(2), 0),
        GotoIfNot(SSAValue(3), 6),
        GotoNode(9),
        Expr(:call, -, SSAValue(2), 1),
        Expr(:loopinfo, :ivdep), # right before the jump back
        GotoNode(2),
        ReturnNode(_2)]
    @test runs(ir, false, 5) === false && runs(ir, true, 0) === true

    # It has the location of the jump and not its own: `--code-coverage-mode=count` counts how often the line changes.
    ir = closurebody() do b, c, n
        op!(b, K_ANYLOOP, ()) do L, rs
            emit!(b, K_LOOPINFO; aux=literal!(b, Expr(:loopinfo, :ivdep)), loc=(Int32(7), Int32(0), Int32(0)))
            op!(b, K_IF, (c,), (_, _) -> emit!(b, K_EXIT; aux=L), exits()(b))
            emit!(b, K_CONTINUE; aux=rs[1], loc=(Int32(5), Int32(0), Int32(0)))
        end
        emit!(b, K_RETURN, n)
    end
    ci = export_ircode(ir)
    at = only(i for i in 1:length(ci.stmts) if ci.stmts.stmt[i] == Expr(:loopinfo, :ivdep))
    @test ci.stmts.stmt[at+1] isa GotoNode
    @test ci.stmts.line[3at-2] == ci.stmts.line[3at+1] == 5

    # `loopinfo` is about its own loop, although a jump back of the inner one comes first
    ir = closurebody() do b, c, n
        op!(b, K_ANYLOOP, ()) do L, rs
            emit!(b, K_LOOPINFO; aux=literal!(b, Expr(:loopinfo, :outer)))
            op!(b, K_ANYLOOP, ()) do M, ss
                emit!(b, K_LOOPINFO; aux=literal!(b, Expr(:loopinfo, :inner)))
                op!(b, K_IF, (c,), (_, _) -> emit!(b, K_EXIT; aux=M), exits()(b))
                emit!(b, K_CONTINUE; aux=ss[1])
            end
            emit!(b, K_CONTINUE; aux=rs[1])
        end
        emit!(b, K_UNREACHABLE)
    end
    code = exported(ir)
    @test [code[i-1] for i in 2:length(code) if code[i] isa GotoNode && code[i].label < i] == [Expr(:loopinfo, :inner), Expr(:loopinfo, :outer)]
    @test length(heads(code, :loopinfo)) == 2

    # Two ways to go on jump back from one place. `n` counts down in steps of 1 or 2; `s` is `:odd` or `:even`.
    twoways(; differ=true, info=false) = closurebody() do b, c, n
        op!(b, K_ANYLOOP, (n, lit(b, nothing))) do L, rs
            i = emit!(b, K_PARAM; type=Int)
            s = emit!(b, K_PARAM; type=Union{Nothing,Int})
            info && emit!(b, K_LOOPINFO; aux=literal!(b, Expr(:loopinfo, :ivdep)))
            z = emit!(b, K_CALL, lit(b, <=), i, lit(b, 0); type=Bool)
            op!(b, K_IF, (z,), (_, _) -> emit!(b, K_EXIT, s; aux=L), exits()(b))
            j = emit!(b, K_CALL, lit(b, -), i, lit(b, 1); type=Int)
            op!(b, K_IF, (c,), (_, _) -> (emit!(b, K_CALL, lit(b, identity), i); emit!(b, K_CONTINUE, j, lit(b, 1); aux=rs[1])), exits()(b))
            emit!(b, K_CONTINUE, j, differ ? i : lit(b, 1); aux=rs[1])
        end
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Union{Nothing,Int}))
    end
    isback(code) = [i for i in eachindex(code) if (x = code[i]; x isa GotoNode ? x.label < i : x isa GotoIfNot && x.dest < i)]
    ir = twoways()
    @test exported(ir) == Any[
        nothing,
        PhiNode(Int32[1, 11], Any[_3, SSAValue(7)]),
        PhiNode(Int32[1, 11], Any[nothing, SSAValue(10)]),
        Expr(:call, <=, SSAValue(2), 0),
        GotoIfNot(SSAValue(4), 7),
        GotoNode(12),
        Expr(:call, -, SSAValue(2), 1),
        GotoIfNot(_2, 10),
        Expr(:call, identity, SSAValue(2)),
        PhiNode(Int32[9, 8], Any[1, SSAValue(2)]),
        GotoNode(2),
        ReturnNode(SSAValue(3))]
    # the phi node before the jump back does not have to allow for the value from before the loop
    @test export_ircode(ir).stmts.type[10] === Int
    @test runs(ir, true, 5) === 1 && runs(ir, false, 5) === 1 && runs(ir, false, 0) === nothing
    # without different values it needs no phi node, and `loopinfo` holds for both ways
    code = exported(twoways(; differ=false, info=true))
    @test count(x -> x isa PhiNode, code) == 2
    @test code[only(isback(code))-1] == Expr(:loopinfo, :ivdep)
    # a way back from the middle of the loop, whose end is a way out
    ir = closurebody() do b, c, n
        op!(b, K_ANYLOOP, (n,)) do L, rs
            i = emit!(b, K_PARAM; type=Int)
            emit!(b, K_LOOPINFO; aux=literal!(b, Expr(:loopinfo, :ivdep)))
            j = emit!(b, K_CALL, lit(b, -), i, lit(b, 1); type=Int)
            z = emit!(b, K_CALL, lit(b, <=), i, lit(b, 0); type=Bool)
            op!(b, K_IF, (z,), exits()(b), (_, _) -> emit!(b, K_CONTINUE, j; aux=rs[1]))
            emit!(b, K_EXIT, emit!(b, K_CALL, lit(b, +), j, n; type=Int); aux=L)
        end
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Int))
    end
    code = exported(ir)
    @test code[only(isback(code))-1] == Expr(:loopinfo, :ivdep)
    @test runs(ir, true, 3) == 2

    # both sides of a branch lead to the same `continue`, with no statement between them
    seen = Int[]
    ir = closurebody() do b, c, n
        op!(b, K_ANYLOOP, (n,)) do L, rs
            i = emit!(b, K_PARAM; type=Int)
            z = emit!(b, K_CALL, lit(b, <=), i, lit(b, 0); type=Bool)
            op!(b, K_IF, (z,), (_, _) -> emit!(b, K_EXIT, i; aux=L), exits()(b))
            j = emit!(b, K_CALL, lit(b, -), i, lit(b, 1); type=Int)
            op!(b, K_IF, (c,), (X, _) -> (emit!(b, K_CALL, lit(b, push!), lit(b, seen), i); emit!(b, K_EXIT; aux=X)), exits()(b))
            emit!(b, K_CONTINUE, j; aux=rs[1])
        end
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Int))
    end
    code = exported(ir)
    @test length(isback(code)) == 1
    @test runs(ir, false, 3) == 0 && isempty(seen) && runs(ir, true, 3) == 0 && seen == [3, 2, 1]
    # a next round without a value
    ir = closurebody() do b, c, n
        op!(b, K_ANYLOOP, (n, n)) do L, rs
            i, s = emit!(b, K_PARAM; type=Int), emit!(b, K_PARAM; type=Int)
            z = emit!(b, K_CALL, lit(b, <=), i, lit(b, 0); type=Bool)
            op!(b, K_IF, (z,), (_, _) -> emit!(b, K_EXIT, i; aux=L), exits()(b))
            emit!(b, K_CONTINUE, emit!(b, K_CALL, lit(b, -), i, lit(b, 1); type=Int), UNDEF; aux=rs[1])
        end
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Int))
    end
    phis = filter(x -> x isa PhiNode, exported(ir))
    @test [isassigned(x.values, k) for x in phis, k in 1:2] == [true true; true false]
    @test runs(ir, true, 3) == 0

    # two regions that jump to each other, entered at either one: `n` steps, and which region did the last
    ir = closurebody() do b, c, n
        L, rs = operation!(b, K_ANYLOOP, 3)
        operand!(b, n)
        open!(b, rs[1])
        m = emit!(b, K_PARAM; type=Int)
        op!(b, K_IF, (c,), (_, _) -> emit!(b, K_CONTINUE, m; aux=rs[2]), (_, _) -> emit!(b, K_CONTINUE, m; aux=rs[3]))
        emit!(b, K_UNREACHABLE)
        close!(b)
        for (r, other, name) in ((rs[2], rs[3], :a), (rs[3], rs[2], :b))
            open!(b, r)
            i = emit!(b, K_PARAM; type=Int)
            z = emit!(b, K_CALL, lit(b, ===), i, lit(b, 0); type=Bool)
            op!(b, K_IF, (z,), (_, _) -> emit!(b, K_EXIT, lit(b, name); aux=L), exits()(b))
            emit!(b, K_CONTINUE, emit!(b, K_CALL, lit(b, -), i, lit(b, 1); type=Int); aux=other)
            close!(b)
        end
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Symbol))
    end
    code = exported(ir)
    @test count(x -> x isa PhiNode, code) == 3
    @test [runs(ir, c, n) for c in (true, false), n in 0:2] == [:a :b :a; :b :a :b]
end

struct Failure <: Exception end
fail(x) = x > 2 ? throw(Failure()) : x

@testset "try with state" begin
    # the handler sees what the last `stash` before the exception left
    ir = closurebody() do b, c, n
        op!(b, K_TRY, (UNDEF, lit(b, :start), n),
            (T, _) -> begin
                emit!(b, K_CALL, lit(b, fail), n)
                emit!(b, K_STASH, columnval(1), lit(b, :middle); aux=T)
                m = emit!(b, K_CALL, lit(b, +), n, lit(b, 1); type=Int)
                emit!(b, K_CALL, lit(b, fail), m)
                emit!(b, K_EXIT, lit(b, :none), m; aux=T)
            end,
            (T, _) -> begin
                emit!(b, K_PARAM)
                s, k = emit!(b, K_PARAM; type=Symbol), emit!(b, K_PARAM; type=Int)
                emit!(b, K_EXIT, s, k; aux=T)
            end)
        os = emit!(b, K_OUT; type=Symbol), emit!(b, K_OUT; type=Int)
        emit!(b, K_RETURN, emit!(b, K_CALL, lit(b, tuple), os...; type=Tuple{Symbol,Int}))
    end
    code = exported(ir)
    @test length(heads(code, :leave)) == 1 && length(heads(code, :pop_exception)) == 1
    @test isempty(heads(code, :the_exception)) # nothing uses it
    @test count(x -> x isa UpsilonNode, code) == 3 && count(x -> x isa PhiCNode, code) == 2
    @test runs(ir, true, 1) == (:none, 2)
    @test runs(ir, true, 2) == (:middle, 2)
    @test runs(ir, true, 3) == (:start, 3)

    # state without a value where the `try` begins, with a flag that says so
    ir = closurebody() do b, c, n
        op!(b, K_TRY, (UNDEF, UNDEF, lit(b, false)),
            (T, _) -> begin
                emit!(b, K_CALL, lit(b, fail), n)
                emit!(b, K_STASH, pairs_(n, lit(b, true))...; aux=T)
                emit!(b, K_CALL, lit(b, throw), n)
                emit!(b, K_UNREACHABLE)
            end,
            (T, _) -> begin
                e, s, def = emit!(b, K_PARAM), emit!(b, K_PARAM; type=Int), emit!(b, K_PARAM; type=Bool)
                op!(b, K_IF, (def,), exits()(b), (_, _) -> emit!(b, K_RETURN, e))
                emit!(b, K_EXIT, s; aux=T)
            end)
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Int))
    end
    code = exported(ir)
    @test UpsilonNode() in code
    @test runs(ir, true, 2) === 2 && runs(ir, true, 3) === Failure()

    # a loop right at the start of a handler is not entered through the block of the handler
    ir = closurebody() do b, c, n
        op!(b, K_TRY, (UNDEF,), exits()(b), (T, _) -> begin
            emit!(b, K_PARAM)
            op!(b, K_ANYLOOP, ()) do L, rs
                op!(b, K_IF, (c,), (_, _) -> emit!(b, K_EXIT; aux=T), exits()(b))
                emit!(b, K_CONTINUE; aux=rs[1])
            end
            emit!(b, K_UNREACHABLE)
        end)
        emit!(b, K_RETURN, n)
    end
    exported(ir)
    blocks = export_ircode(ir).cfg.blocks
    @test only(b for b in blocks if 0 in b.preds[2:end]).preds == [1, 0]
end

const level = ScopedValue(0)

@testset "leaving several try at once" begin
    scope(k) = Scope(Core.current_scope(), level => k)
    seen() = (level[], length(current_exceptions()))
    # out of the scope 2, the `try` with a handler and the scope 1; or out of the inner `try`
    ir = closurebody() do b, c, n
        op!(b, K_TRY, (lit(b, scope(1)),)) do T1, _
            op!(b, K_TRY, (UNDEF,),
                (T2, _) -> begin
                    op!(b, K_TRY, (lit(b, scope(2)),)) do T3, _
                        op!(b, K_IF, (c,), (_, _) -> emit!(b, K_EXIT, n; aux=T1), exits()(b))
                        emit!(b, K_CALL, lit(b, fail), n)
                        emit!(b, K_EXIT; aux=T3)
                    end
                    emit!(b, K_RETURN, emit!(b, K_CALL, lit(b, seen)))
                end,
                (T2, _) -> begin
                    emit!(b, K_PARAM)
                    # the way out of a handler inside of a `try` pops the exceptions and leaves the scope
                    emit!(b, K_EXIT, emit!(b, K_CALL, lit(b, seen)); aux=T1)
                end)
            emit!(b, K_UNREACHABLE)
        end
        x = emit!(b, K_OUT)
        emit!(b, K_RETURN, emit!(b, K_CALL, lit(b, tuple), x, emit!(b, K_CALL, lit(b, seen))))
    end
    code = exported(ir)
    enters = findall(x -> x isa EnterNode, code)
    @test length(enters) == 3
    # all in one statement, the innermost first
    @test Expr(:leave, SSAValue.(reverse(enters))...) in code
    @test runs(ir, true, 5) == (5, (0, 0))
    @test runs(ir, false, 1) == (1, 0)
    @test runs(ir, false, 5) == ((1, 1), (0, 0))
end

@testset "undefined values and tokens" begin
    # an undefined value in a phi node is left out
    ir = closurebody() do b, c, n
        op!(b, K_IF, (c,), exits(n, c)(b), exits(UNDEF, c)(b))
        v, d = emit!(b, K_OUT; type=Int), emit!(b, K_OUT; type=Bool)
        emit!(b, K_THROW_UNDEF_IF_NOT, d; aux=literal!(b, :v))
        emit!(b, K_RETURN, v)
    end
    code = exported(ir)
    phi = only(x for x in code if x isa PhiNode)
    @test [isassigned(phi.values, k) for k in 1:2] == [phi.edges[k] != 1 for k in 1:2]
    @test runs(ir, true, 4) == 4
    @test_throws UndefVarError runs(ir, false, 4)

    # a token that leaves an operation is the statement that made it
    ir = closurebody() do b, c, n
        op!(b, K_BLOCK, ()) do X, _
            t = emit!(b, K_GC_PRESERVE_BEGIN, n)
            op!(b, K_IF, (c,), exits()(b), (_, _) -> emit!(b, K_EXIT, t; aux=X))
            emit!(b, K_CALL, lit(b, fail), n)
            emit!(b, K_EXIT, t; aux=X)
        end
        emit!(b, K_GC_PRESERVE_END, emit!(b, K_OUT))
        emit!(b, K_RETURN, n)
    end
    code = exported(ir)
    @test code[only(heads(code, :gc_preserve_end))] == Expr(:gc_preserve_end, SSAValue(only(heads(code, :gc_preserve_begin))))
    @test runs(ir, true, 1) == 1

    # a static parameter is read once
    b = Builder()
    emit!(b, K_PARAM)
    x = emit!(b, K_CALL, lit(b, tuple), sparamval(2), sparamval(2))
    emit!(b, K_RETURN, x)
    ir = finish!(b)
    @test export_codeinfo(ir, TEMPLATE).code == Any[
        Expr(:static_parameter, 2), Expr(:call, tuple, SSAValue(1), SSAValue(1)), ReturnNode(SSAValue(2))]
    ir.sptypes = Compiler.VarState[Compiler.VarState(Any, 0, false), Compiler.VarState(Int, 0, false)]
    @test export_ircode(ir).stmts.type[1] === Int
end

@testset "what cannot be exported" begin
    unordered = body(; unordered=true) do b, c, n
        emit!(b, K_RETURN, n)
    end
    @test_throws ExportError export_ircode(unordered)
    ir = closurebody() do b, c, n
        emit!(b, K_EXT; aux=literal!(b, Descriptor(:x)))
        emit!(b, K_RETURN, n)
    end
    @test_throws ExportError export_codeinfo(ir, like(ir))
end

@testset "deep and long bodies" begin
    n = 20_000
    b = Builder()
    x = emit!(b, K_PARAM)
    c = emit!(b, K_PARAM; type=Bool)
    ops = Any[]
    for _ in 1:n
        X, rs = operation!(b, K_IF, 2)
        operand!(b, c)
        open!(b, rs[1])
        push!(ops, (X, rs))
    end
    for (X, rs) in Iterators.reverse(ops)
        emit!(b, K_EXIT, x; aux=X)
        close!(b)
        open!(b, rs[2])
        emit!(b, K_EXIT, lit(b, 1); aux=X)
        close!(b)
        x = emit!(b, K_OUT)
    end
    emit!(b, K_RETURN, x)
    code = export_ircode(finish!(b)).stmts.stmt
    # all the ways out meet in one block after the innermost one: one phi node for each level
    @test count(x -> x isa GotoIfNot, code) == n
end
