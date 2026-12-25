# This file is a part of Julia. License is MIT: https://julialang.org/license

include("setup.jl")
include("random.jl")

"Greatest common divisor, with a `loop` and an `if`."
function gcdlike()
    b = Builder()
    emit!(b, K_PARAM; type=Core.Const(gcd))
    x = emit!(b, K_PARAM; type=Int)
    y = emit!(b, K_PARAM; type=Int)
    L, rs = operation!(b, K_ANYLOOP, 1)
    operand!(b, x)
    operand!(b, y)
    open!(b, rs[1])
    p = emit!(b, K_PARAM; type=Int)
    q = emit!(b, K_PARAM; type=Int)
    c = emit!(b, K_CALL, literalval!(b, ===), q, literalval!(b, 0); type=Bool)
    op!(b, K_IF, (c,), (X, _) -> emit!(b, K_EXIT, p; aux=L), (X, _) -> emit!(b, K_EXIT; aux=X))
    r = emit!(b, K_CALL, globalval!(b, GlobalRef(Base, :rem)), p, q; type=Int, flag=0x00000478)
    emit!(b, K_CONTINUE, q, r; aux=rs[1])
    close!(b)
    emit!(b, K_RETURN, emit!(b, K_OUT; type=Int))
    return finish!(b)
end
shown(ir::IR) = sprint(show, MIME"text/plain"(), ir)

@testset "operands" begin
    @test sizeof(Operand) == 4
    @test isrow(rowval(7)) && rowof(rowval(7)) == 7
    @test UnifiedIR.issparam(sparamval(3)) && sparamof(sparamval(3)) == 3
    @test iscolumn(columnval(3)) && columnof(columnval(3)) == 3
    for x in (UNDEF, columnval(1), NOVALUE, sparamval(1), rowval(1))
        @test !(isliteral(x) || isglobal(x) || isstandin(x))
    end
    @test !any(isrow, (UNDEF, columnval(1), NOVALUE, sparamval(1)))
    @test !any(iscolumn, (UNDEF, NOVALUE, sparamval(1), rowval(1)))
    b = Builder()
    x = literalval!(b, "a")
    g = globalval!(b, GlobalRef(Base, :sin))
    @test isliteral(x) && !isglobal(x) && literal(b.ir.body, x) == "a"
    @test isglobal(g) && !isliteral(g) && literal(b.ir.body, g) === GlobalRef(Base, :sin)
    same(x, y) = UnifiedIR.issame(b.ir.body, x, y)
    @test same(x, literalval!(b, "a")) && same(g, globalval!(b, GlobalRef(Base, :sin))) && same(rowval(1), rowval(1))
    @test !same(x, literalval!(b, "b")) && !same(g, globalval!(b, GlobalRef(Base, :cos))) && !same(g, literalval!(b, GlobalRef(Base, :sin)))
    @test moved(x, 5) === Operand(x.bits + 0x5) && moved(UNDEF, 5) === UNDEF && moved(rowval(3), 5) === rowval(3)
end

@testset "accessors" begin
    ir = gcdlike()
    b = ir.body
    @test isempty(verify(ir))
    @test nrows(b) == 14 && nregions(b) == 4
    @test kind(b, 4) === K_ANYLOOP && isoperation(kind(b, 4)) && isloop(b, 4)
    @test regions(b, 4) == 2:2 && regions(b, 8) == 3:4 && isempty(regions(b, 7))
    @test extent(b, 4) == 4:12 && extent(b, 8) == 8:10 && extent(b, 7) == 7:7
    @test outs(b, 4) == 13:13 && isempty(outs(b, 8)) && isempty(outs(b, 7))
    @test UnifiedIR.outowner(b, 13) == 4
    @test_throws AssertionError UnifiedIR.outowner(b, 12)
    @test params(b, 1) == 1:3 && params(b, 2) == 5:6 && isempty(params(b, 3))
    @test regionrows(b, 1) == 1:14 && regionrows(b, 2) == 5:12 && terminator(b, 2) == 12
    @test collect(rows(b, 1)) == [1:4; 13; 14] && collect(rows(b, 2)) == [5:8; 11; 12]
    @test owner(b, 3) == 8 && owner(b, 1) == 0 && parent(b, 3) == 2 && parent(b, 1) == 0
    @test regionnumber(b, 4) == 2 && regionnumber(b, 3) == 1 && regionnumber(b, 1) == 1
    @test regionof(b, 9) == 3
    @test target(b, 9) == 4 && target(b, 10) == 8 && target(b, 12) == 4 && targetregion(b, 12) == 2
    @test_throws AssertionError target(b, 7)
    @test_throws AssertionError targetregion(b, 9)
    @test operands(b, 4) == [rowval(2), rowval(3)] && operand(b, 11, 3) === rowval(6) && noperands(b, 10) == 0
    @test_throws BoundsError operand(b, 4, 3)
    @test collect(uses(b, 11)) == [5, 6] && isempty(collect(uses(b, 10)))
    @test nsupplied(b, 1) == 3 && nsupplied(b, 2) == 0
    @test UnifiedIR.activation(b, 9) == 1
    @test [hasvalue(kind(b, i)) for i in 1:14] == [1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0]
end

@testset "joins" begin
    b = gcdlike().body
    @test collect(feeds(b)) == [Feed(4, 4, 2, 0, 2, 4, false), Feed(9, 4, 0, 0, 1, 12, false), Feed(10, 8, 0, 0, 0, 10, false), Feed(12, 4, 2, 0, 2, 4, false)]
    @test [f.row for f in feeds(b, 4)] == [4, 9, 12] && [f.row for f in feeds(b, 8)] == [10]
    f = feed(b, 12)
    @test f.count == 2 && value(b, f, 2) === rowval(11) && binder(b, f, 2) == 6
    @test feed(b, 11) === nothing

    # a `try` with a scope and state: the exception is not fed
    ir = body() do b, c, n
        op!(b, K_TRY, (n, UNDEF, c), (T, _) -> (emit!(b, K_STASH, columnval(2), n; aux=T); emit!(b, K_EXIT, n; aux=T)),
            (T, _) -> (emit!(b, K_PARAM); x = emit!(b, K_PARAM; type=Int); emit!(b, K_PARAM; type=Bool); emit!(b, K_EXIT, x; aux=T)))
        emit!(b, K_OUT)
        op!(b, K_TRY, (n,), (T, _) -> emit!(b, K_RETURN, n)) # only a scope
        emit!(b, K_UNREACHABLE)
    end
    b = ir.body
    @test isempty(verify(ir))
    init, stash = feed(b, 3), feed(b, 4)
    @test (init.row, init.target, init.region, init.count) == (3, 3, 3, 2)
    @test value(b, init, 1) === UNDEF && value(b, init, 2) === rowval(1) && binder(b, init, 1) == 7
    # a `stash` carries only what it sets
    @test (stash.row, stash.target, stash.region, stash.count) == (4, 3, 3, 1)
    @test value(b, stash, 1) === rowval(2) && binder(b, stash, 1) == 8 && columnof(b, stash, 1) == 2
    @test valuefor(b, stash, 1) === NOVALUE && valuefor(b, stash, 2) === rowval(2) && valuefor(b, init, 2) === rowval(1)
    @test nsupplied(b, 3) == 1 && nsupplied(b, 2) == 0
    @test kind(b, 11) === K_TRY && feed(b, 11) === nothing

    # a loop with several regions
    ir = body() do b, c, n
        L, rs = operation!(b, K_ANYLOOP, 2)
        operand!(b, n)
        for r in rs
            open!(b, r)
            emit!(b, K_PARAM)
            emit!(b, K_CONTINUE, n; aux=rs[2])
            close!(b)
        end
        emit!(b, K_UNREACHABLE)
    end
    @test isempty(verify(ir)) && kind(ir.body, 3) === K_ANYLOOP && !isloop(ir.body, 3)
    @test [(f.row, f.region, binder(ir.body, f, 1)) for f in feeds(ir.body)] == [(3, 2, 4), (5, 3, 6), (7, 3, 6)]
    @test occursin("continue ^3.2 (%2)", shown(ir))

    # any number of regions, at the end of the table and not
    for n in 1:20, more in (false, true)
        ir = body() do b, c, _
            L, rs = operation!(b, K_ANYLOOP, n)
            for r in rs
                open!(b, r)
                emit!(b, K_EXIT, c; aux=L)
                close!(b)
            end
            emit!(b, K_OUT)
            more && op!(b, K_BLOCK, (), (X, _) -> emit!(b, K_RETURN, c))
            emit!(b, more ? K_UNREACHABLE : K_RETURN, (more ? () : (c,))...)
        end
        b = ir.body
        @test isempty(verify(ir))
        @test regions(b, 3) == 2:n+1 && nregions(b) == n + 1 + more && isloop(b, 3) == (n == 1)
        @test extent(b, 3) == 3:3+n && outs(b, 3) == 4+n:4+n
        @test [(f.row, binder(b, f, 1)) for f in feeds(b, 3) if f.region == 0] == [(3 + k, 4 + n) for k in 1:n]
    end

    # all parameters of an operation of a package are its own
    ir = body() do b, c, n
        op!(b, K_EXTOP, (c,), (X, _) -> (emit!(b, K_PARAM); emit!(b, K_PARAM); emit!(b, K_RETURN, n)); aux=literal!(b, Descriptor(:closure)))
        emit!(b, K_RETURN, n)
    end
    @test nsupplied(ir.body, 2) == 2 && UnifiedIR.activation(ir.body, 6) == 2 && UnifiedIR.activation(ir.body, 7) == 1
    @test isempty(feeds(ir.body) |> collect)
end

@testset "order" begin
    # by definition, from the unordered regions around both rows
    function before(b::Body, i, j)
        i < j || return false
        around(i) = (r = regionof(b, i); rs = [r]; while r != 1; r = parent(b, r); push!(rs, r); end; rs)
        r = first(intersect(around(i), around(j)))
        inside(i) = only(x for x in rows(b, r) if i in extent(b, x))
        return !isunordered(b, r) || inside(i) == inside(j)
    end
    ndiffer = 0
    for seed in 1:300
        rng = Xoshiro(seed)
        ir = randombody(rng, rand(rng, 3:20); marks=seed > 50)
        b = ir.body
        n = nrows(b)
        n > 80 && continue
        @test all(isbefore(b, i, j) == before(b, i, j) for i in 1:n, j in 1:n)
        ndiffer += count(before(b, i, j) != (i < j) for i in 1:n, j in 1:n)
        @test all(isvisible(b, d, i) for i in 1:n for d in uses(b, i))
        @test all(isvisible(b, d, i) == (regionof(b, d) in (r = regionof(b, i); rs = [r]; while r != 1; r = parent(b, r); push!(rs, r); end; rs) &&
            (d < i || isunordered(b, regionof(b, d)))) for i in 1:n, d in 1:n)

        order = collect(defsfirst(b))
        @test sort(order) == 1:n
        hasunordered(b) || @test order == 1:n
        # what each row needs, and what it needs indirectly
        needs = [Set(uses(b, i)) for i in 1:n]
        for i in 1:n
            X = owner(b, regionof(b, i))
            kind(b, i) === K_OUT && (X = only(x for x in 1:n if i in outs(b, x)))
            X == 0 || push!(needs[i], X)
        end
        for f in feeds(b), k in 1:f.count
            kind(b, f.row) === K_CONTINUE && continue
            isrow(value(b, f, k)) && push!(needs[binder(b, f, k)], rowof(value(b, f, k)))
        end
        reach = falses(n, n)
        for i in 1:n, d in needs[i]; reach[i, d] = true; end
        for k in 1:n, i in 1:n; reach[i, k] && (reach[i, :] .|= reach[k, :]); end
        at = invperm(order)
        @test all(at[d] < at[i] || reach[d, i] for i in 1:n for d in needs[i])
    end
    @test ndiffer > 1000

    # In an unordered region what feeds the parameters of a handler may be a later row: here row 10 for parameter 7, which
    # row 2 needs through the `out` row 9.
    b = Builder(; unordered=true)
    n = emit!(b, K_PARAM; type=Int)
    o, z = standin!(b), standin!(b)
    x = emit!(b, K_CALL, literalval!(b, -), o)
    op!(b, K_TRY, (UNDEF, n), function (T, _)
        emit!(b, K_STASH, columnval(1), z; aux=T)
        emit!(b, K_EXIT, n; aux=T)
    end, function (T, _)
        emit!(b, K_PARAM)
        emit!(b, K_EXIT, emit!(b, K_PARAM; type=Int); aux=T)
    end)
    fulfill!(b, o, emit!(b, K_OUT; type=Int))
    fulfill!(b, z, emit!(b, K_CALL, literalval!(b, -), n; type=Int))
    emit!(b, K_RETURN, x)
    ir = finish!(b)
    at = invperm(collect(defsfirst(ir.body)))
    @test isempty(verify(ir)) && at[10] < at[7] < at[9] < at[2]
end

@testset "what the type of a join says" begin
    says = UnifiedIR.saysmore
    @test says(Int, Any) && says(Int, Integer) && says(Tuple{Int}, Core.PartialStruct(Tuple{Any}, Any[Core.Const(1)]))
    @test !says(Any, Int) && !says(Union{}, Int) && !says(Int, Int) && !says(Integer, Int)
    # no stored code can say what only the lattice knows
    @test !says(Core.Const(1), Int) && says(Core.Const(1), Integer)
    @test !says(Core.PartialStruct(Tuple{Any}, Any[Core.Const(1)]), Tuple{Any}) && says(Core.PartialStruct(Tuple{Int}, Any[Core.Const(1)]), Tuple{Any})
end

@testset "a row with its operands" begin
    b = Builder()
    n = emit!(b, K_PARAM; type=Int)
    xs = [n, UNDEF, literalval!(b, 2)]
    for ys in (Operands(xs, 0, 3), Operands(xs, 1, 1), Operands(xs, 0, 0))
        i = row!(b, K_CALL, ys, 0, Int, UInt32(1), nothing, (Int32(4), Int32(0), Int32(0)))
        j = row!(b, K_CALL, 0, Int, UInt32(1), nothing, (Int32(4), Int32(0), Int32(0)))
        foreach(y -> operand!(b, y), ys)
        body = b.ir.body
        @test operands(body, i) == operands(body, j) == ys
        @test UnifiedIR.location(body, i) == UnifiedIR.location(body, j) && b.ir.type[i] == Int && b.ir.flag[i] == 1
    end
    i = row!(b, K_CALL, Operands(xs, 0, 2), 0, Int, UInt32(0), nothing, b.loc)
    operand!(b, n) # more can follow
    @test operands(b.ir.body, i) == [n, UNDEF, n]
end

@testset "expressions with places for operands" begin
    b = Builder()
    n = emit!(b, K_PARAM; type=Int)
    emit!(b, K_EXPR, n; aux=literal!(b, Expr(:method, GlobalRef(Main, :f), HOLE)))
    emit!(b, K_FOREIGNGLOBAL, n; aux=literal!(b, Expr(:foreignglobal, HOLE)))
    i = emit!(b, K_FOREIGNGLOBAL; aux=literal!(b, Expr(:foreignglobal, QuoteNode(:x))))
    emit!(b, K_RETURN, n)
    ir = finish!(b)
    @test isempty(verify(ir))
    @test occursin("expr", shown(ir))
    @test UnifiedIR.hasvalue(K_EXPR)
    b = Builder()
    emit!(b, K_EXPR; aux=literal!(b, 1)) # not an `Expr`
    emit!(b, K_UNREACHABLE)
    @test length(verify(finish!(b))) == 1
end

@testset "operands that come later" begin
    # What a builder does that finds variables while it goes: only when an operation or region
    # ends does it know which values the rows before have to carry.
    b = Builder()
    c = emit!(b, K_PARAM; type=Bool)
    n = emit!(b, K_PARAM; type=Int)
    X, arms = operation!(b, K_IF, 2)
    operand!(b, c)
    open!(b, arms[1])
    x = emit!(b, K_REFINE, n)
    e1 = row!(b, K_EXIT, X)
    close!(b)
    open!(b, arms[2])
    e2 = row!(b, K_EXIT, X)
    operand!(b, c)
    setoperands!(b, e1, (x, c))
    operand!(b, n) # the last row still gets its operands
    close!(b)
    setoperands!(b, e2, Iterators.reverse(operands(b.ir.body, e2)))
    y = emit!(b, K_OUT)
    emit!(b, K_OUT)
    # the parameters of the second header are known when the first region ends
    L, rs = operation!(b, K_ANYLOOP, 2)
    open!(b, rs[1])
    c1 = row!(b, K_CONTINUE, rs[2])
    close!(b)
    setoperands!(b, c1, [y])
    open!(b, rs[2])
    z = emit!(b, K_PARAM)
    # the state of a `try` is known when its body ends
    T, ts = operation!(b, K_TRY, 2)
    operand!(b, UNDEF)
    open!(b, ts[1])
    s = row!(b, K_STASH, T)
    emit!(b, K_CONTINUE, z; aux=rs[2])
    close!(b)
    setoperands!(b, T, (UNDEF, z))
    setoperands!(b, s, (columnval(1), n))
    open!(b, ts[2])
    emit!(b, K_PARAM)
    emit!(b, K_RETURN, emit!(b, K_PARAM))
    close!(b)
    emit!(b, K_UNREACHABLE)
    close!(b)
    k = row!(b, K_UNREACHABLE)
    setoperands!(b, k, (c,)) # too many ...
    setoperands!(b, k, ())   # ... and none
    ir = finish!(b)
    b = ir.body
    @test isempty(verify(ir))
    @test operands(b, X) == [c] && operands(b, e1) == [x, c] && operands(b, e2) == [n, c]
    @test operands(b, c1) == [y] && operands(b, T) == [UNDEF, z] && operands(b, s) == [columnval(1), n]
    @test [kind(b, i) for i in (X, e1, e2, c1, T, s)] == [K_IF, K_EXIT, K_EXIT, K_CONTINUE, K_TRY, K_STASH]
    @test target(b, e1) == target(b, e2) == X && targetregion(b, c1) == rs[2] && target(b, s) == T

    # a change in place between a row and its operands
    b = Builder()
    n = emit!(b, K_PARAM)
    x = row!(b, K_CALL)
    operand!(b, literalval!(b, +))
    operand!(b, n)
    row!(b, K_RETURN)
    replacerow!(b.ir, x, K_CALL, (literalval!(b, -), n, n))
    operand!(b, rowval(x))
    ir = finish!(b)
    @test isempty(verify(ir)) && noperands(ir.body, x) == 3 && operands(ir.body, 3) == [rowval(x)]
end

@testset "stand-ins" begin
    b = Builder(; unordered=true)
    n = emit!(b, K_PARAM; type=Int)
    s, t = standin!(b), standin!(b)
    x = emit!(b, K_CALL, literalval!(b, +), s, t)
    @test isstandin(s) && resolve(b, s) === s && resolve(b, n) === n
    fulfill!(b, s, t) # a chain
    @test resolve(b, s) === t
    @test_throws ErrorException fulfill!(b, t, s) # would stand for itself
    y = emit!(b, K_EXT, x; aux=literal!(b, Descriptor(:delay)))
    fulfill!(b, t, y)
    @test resolve(b, s) === y === resolve(b, t)
    emit!(b, K_RETURN, x)
    ir = finish!(b)
    @test isempty(verify(ir))
    @test collect(uses(ir.body, 2)) == [3, 3]

    b = Builder(; unordered=true)
    emit!(b, K_RETURN, standin!(b))
    @test_throws ErrorException finish!(b)
    b = Builder()
    @test_throws ErrorException standin!(b)
    # in an ordered region inside of an unordered one
    ir = body(; unordered=true) do b, c, n
        s = standin!(b)
        op!(b, K_BLOCK, (), (X, _) -> emit!(b, K_EXIT, emit!(b, K_REFINE, standin!(b)); aux=X))
        fulfill!(b, Operand(s.bits + 0x1), s)
        o = emit!(b, K_OUT)
        fulfill!(b, s, emit!(b, K_REFINE, n))
        emit!(b, K_RETURN, o)
    end
    @test isempty(verify(ir)) && collect(uses(ir.body, 4)) == [7]
    # only while an unordered region is open, however deep
    b = Builder()
    possible() = try standin!(b); true catch; false end
    nested!(unordered) = open!(b, only(operation!(b, K_BLOCK, 1)[2]); unordered)
    marks = [false, true, false, true, false]
    for k in 1:5
        nested!(marks[k])
        @test possible() == (k >= 2)
    end
    for k in 5:-1:1
        @test possible() == (k >= 2)
        close!(b)
    end
    @test !possible()
    nested!(true)
    @test possible()
    # a chain that is long
    b = Builder(; unordered=true)
    ss = [standin!(b) for _ in 1:10^5]
    for i in 1:10^5-1; fulfill!(b, ss[i], ss[i+1]); end
    fulfill!(b, ss[end], literalval!(b, 1))
    @test all(s -> isliteral(resolve(b, s)), ss)
end

@testset "info, and changes in place" begin
    ir = gcdlike()
    @test isempty(ir.info) && UnifiedIR.rowinfo(ir, 3) === nothing
    copied = copy(ir)
    before = exact_text(ir)
    setoperand!(copied, 11, 2, literalval!(copied, 4))
    settype!(copied, 11, Int8)
    setflag!(copied, 11, 0x00000001)
    setinfo!(copied, 11, :info)
    @test UnifiedIR.rowinfo(copied, 11) === :info && UnifiedIR.rowinfo(copied, 1) === nothing
    @test isempty(verify(copied))
    replacerow!(copied, 7, K_CALL, (literalval!(copied, ===), rowval(5), rowval(6), rowval(5), rowval(6))) # longer
    @test noperands(copied.body, 7) == 5 && noperands(copied.body, 11) == 3
    @test operands(copied.body, 8) == [rowval(7)] && operands(copied.body, 9) == [rowval(5)]
    replacerow!(copied, 7, K_CALL, Iterators.reverse(operands(copied.body, 7))) # from its own operands
    @test operands(copied.body, 7)[1:4] == [rowval(6), rowval(5), rowval(6), rowval(5)]
    @test literal(copied.body, operand(copied.body, 7, 5)) === (===)
    replacerow!(copied, 7, K_REFINE, (rowval(6),)) # shorter
    @test operands(copied.body, 7) == [rowval(6)] && rowtype(copied, 7) === Bool
    replacerow!(copied, 7, K_INVOKE, operands(copied.body, 11), literal!(copied, first(methods(gcd)).specializations isa Any ? Base.method_instance(gcd, (Int, Int)) : 0))
    @test auxvalue(copied.body, 7) isa Core.MethodInstance
    @test isempty(verify(copied))
    setoperand!(copied, 4, 2, UNDEF)
    deleterow!(copied, 11)
    @test kind(copied.body, 11) === K_NOP && rowtype(copied, 11) === Any && rowflag(copied, 11) == 0 && rowinfo(copied, 11) === nothing
    @test [p.row for p in verify(copied)] == [12] # which uses it
    @test exact_text(ir) == before # nothing was shared
    for i in (1, 4, 8, 9, 12, 13, 14)
        @test_throws AssertionError deleterow!(copied, i)
        @test_throws AssertionError replacerow!(copied, i, K_REFINE, (rowval(1),))
    end
    @test_throws AssertionError replacerow!(copied, 7, K_RETURN, (rowval(1),))
    @test_throws BoundsError setoperand!(copied, 9, 2, UNDEF) # where the operands of the next row are

    b = Builder() # info that comes late, and then more rows
    emit!(b, K_PARAM)
    emit!(b, K_NOP; info=1)
    emit!(b, K_NOP; info=2)
    emit!(b, K_UNREACHABLE)
    @test finish!(b).info == [nothing, 1, 2, nothing]
end

@testset "extra columns" begin
    remap(v, f) = Operand[f(x) for x in v]
    ir = gcdlike()
    @test isempty(ir.columns) && column(ir, :clock) === nothing
    c = addcolumn!(ir, Column(:clock, Operand[]; remap, uses=true, canreplace = (a, b) -> a == b))
    @test column(ir, :clock) === c && length(c.values) == 14
    @test_throws AssertionError addcolumn!(ir, Column(:clock, 0))
    c.values[7] = Operand[rowval(6), rowval(5)]
    found = Int[]
    columnuses(d -> push!(found, d), ir, 7)
    @test found == [6, 5]
    @test UnifiedIR.canreplace(ir, 5, 6) && !UnifiedIR.canreplace(ir, 7, 6)
    @test isempty(verify(ir))
    @test isempty(gcdlike().columns)
    # a deleted row names no others any more
    new = copy(ir)
    new.columns[1].values[9] = Operand[rowval(7)]
    deleterow!(new, 7)
    @test new.columns[1].values[7] == Operand[] && c.values[7] == [rowval(6), rowval(5)]
    columnuses(d -> error("a deleted row uses another"), new, 7)
    # new rows get the default, and stand-ins in values are replaced
    new = emptycopy(ir)
    @test nrows(new.body) == 0 && isempty(new.columns[1].values) && length(c.values) == 14
    b = Builder(new; unordered=true)
    s = standin!(b)
    emit!(b, K_NOP)
    new.columns[1].values[1] = Operand[s]
    x = emit!(b, K_GETGLOBAL; aux=literal!(b, GlobalRef(Main, :x)))
    fulfill!(b, s, x)
    emit!(b, K_RETURN, x)
    finish!(b)
    @test new.columns[1].values == [Operand[x], Operand[], Operand[]]
    @test isempty(verify(new))
end

@testset "printer" begin
    @test replace(shown(gcdlike()), "Core.Const" => "Const") == """
        func(%1::Const(gcd), %2::Int$(Sys.WORD_SIZE), %3::Int$(Sys.WORD_SIZE)) {
          loop ^4 (%2, %3) {
            param %5::Int$(Sys.WORD_SIZE), %6::Int$(Sys.WORD_SIZE)
            %7 = call ===(%6, 0)::Bool
            if ^8 %7 {
              exit ^4 (%5)
            } else {
              exit ^8
            }
            %11 = call @Base.rem(%5, %6)::Int$(Sys.WORD_SIZE)  [flag=0x478]
            continue ^4 (%6, %11)
          }
          out %13::Int$(Sys.WORD_SIZE)
          return %13
        }
        """
    ir = body(; unordered=true) do b, c, n
        s = standin!(b)
        x = emit!(b, K_EXT, s, sparamval(1); aux=literal!(b, :delay), type=Union{})
        op!(b, K_IF, (c,), (X, _) -> emit!(b, K_EXIT, x; aux=X), (X, _) -> emit!(b, K_EXIT, UNDEF; aux=X); unordered=[true, false])
        o = emit!(b, K_OUT; flag=0x00000001)
        fulfill!(b, s, o)
        emit!(b, K_THROW_UNDEF_IF_NOT, c; aux=literal!(b, :x), type=Union{})
        op!(b, K_EXTOP, (n,), (X, _) -> (emit!(b, K_PARAM); emit!(b, K_RETURN, n)), (X, _) -> emit!(b, K_RETURN, n); aux=literal!(b, :closure))
        emit!(b, K_OUT)
        op!(b, K_TRY, (UNDEF, n), (X, _) -> (emit!(b, K_STASH; aux=X); emit!(b, K_STASH, columnval(1), sparamval(2); aux=X); emit!(b, K_BOUNDSCHECK; aux=2); emit!(b, K_GETGLOBAL; aux=literal!(b, GlobalRef(Main, :x))); emit!(b, K_EXIT; aux=X)),
            (X, _) -> (emit!(b, K_PARAM); emit!(b, K_PARAM); emit!(b, K_EXIT; aux=X)))
        emit!(b, K_RETURN, o)
    end
    addcolumn!(ir, Column(:clock, nothing)).values[3] = rowval(1)
    @test isempty(verify(ir))
    @test shown(ir) == """
        func(%1::Bool, %2::Int$(Sys.WORD_SIZE)) unordered {
          %3 = ext :delay(%7, \$1)::Union{}  [clock=%1]
          if ^4 %1 unordered {
            exit ^4 (%3)
          } else {
            exit ^4 (undef)
          }
          out %7::Any  [flag=0x1]
          throw_undef_if_not %1 :x::Union{}
          ext ^9 :closure (%2) {
            param %10::Any
            return %2
          } also {
            return %2
          }
          out %13::Any
          try ^14 (undef, %2) {
            stash ^14
            stash ^14 (1: \$2)
            %17 = boundscheck inherited::Any
            %18 = getglobal @Main.x::Any
            exit ^14
          } catch {
            param %20::Any, %21::Any
            exit ^14
          }
          return %7
        }
        """
    # A literal shows its type, and one sees where it ends.
    ir = body() do b, c, n
        x = emit!(b, K_CALL, literalval!(b, tuple), (literalval!(b, x) for x in (1, Int8(1), 0x01, 1.0f0, QuoteNode(:x), GlobalRef(Base, :sin)))...)
        emit!(b, K_EXT; aux=literal!(b, :none))
        emit!(b, K_SETGLOBAL, x; aux=literal!(b, GlobalRef(Main, :x)))
        emit!(b, K_RETURN, x)
    end
    @test shown(ir) == """
        func(%1::Bool, %2::Int$(Sys.WORD_SIZE)) {
          %3 = call tuple(1, Int8(1), 0x01, 1.0f0, QuoteNode(:x), GlobalRef(Base, :sin))::Any
          %4 = ext :none()::Any
          setglobal @Main.x %3
          return %3
        }
        """
    # Different bodies have different exact texts, up to the numbers of literals. Text and objects
    # give back everything that belongs to rows; the parser of the test suite does the rest.
    ir = gcdlike()
    text, objects = exact_text(ir)
    @test occursin("%7 = call &", text) && any(x -> x === ===, objects) && GlobalRef(Base, :rem) in objects
    for change! in (x -> setflag!(x, 7, 0x00000002), x -> settype!(x, 7, Any), x -> setinfo!(x, 9, :a), x -> setoperand!(x, 9, 1, rowval(6)),
                    x -> settype!(x, 9, Union{}), x -> addcolumn!(x, Column(:c, 0)).values[8] = 1, x -> setflag!(x, 1, 0x00000001), x -> setflag!(x, 4, 0x00000001),
                    x -> setinfo!(x, 4, :a), x -> (s = x.body.stmts[3]; x.body.stmts[3] = Stmt(s.kind, s.region, s.offset, s.noperands, s.aux, (Int32(1), Int32(0), Int32(0)))))
        other = copy(ir)
        change!(other)
        @test exact_text(other) != (text, objects)
        @test occursin("loc=", exact_text(other)[1]) == (UnifiedIR.location(other.body, 3) !== UnifiedIR.NOLOC)
        @test isempty(verify(other))
    end
    # damaged bodies and parts of bodies
    @test sprint(show, ir) == "IR with 14 rows and 4 regions"
    @test sprint(show, [K_ANYLOOP, K_EXTOP, K_CALL]) |> x -> occursin("K_ANYLOOP, K_EXTOP, K_CALL", replace(x, "Main." => ""))
    @test sprint(show, sparamval(2)) == "\$2" && sprint(show, literalval!(Builder(), 1)) == "literal(1)"
    @test shown(IR()) == "func: no rows\n"
    ir.body.operands[1] = rowval(9)
    @test_throws ArgumentError UnifiedIR.check(ir, IOBuffer())
    @test UnifiedIR.check(gcdlike()) isa IR
end

@testset "no recursion on depth" begin
    # 20,000 nested blocks, a jump out of all of them, and one step out of each
    for unordered in (false, true)
        b = Builder(; unordered)
        n = emit!(b, K_PARAM; type=Int)
        depth = 20_000
        rows = Int[]
        for _ in 1:depth
            X, rs = operation!(b, K_BLOCK, 1)
            push!(rows, X)
            open!(b, rs[1]; unordered)
        end
        for X in reverse(rows)
            emit!(b, K_EXIT, n; aux=X)
            close!(b)
            n = emit!(b, K_OUT; type=Int)
        end
        emit!(b, K_RETURN, n)
        ir = finish!(b)
        @test isempty(verify(ir))
        @test length(collect(defsfirst(ir.body))) == nrows(ir.body)
        @test count(_ -> true, feeds(ir.body)) == depth
        @test sizeof(shown(ir)) > depth
        @test nrows(copy(ir).body) == 3depth + 2
    end
end

@testset "the module needs nothing from Compiler" begin
    file = joinpath(pkgdir_unified(), "UnifiedIR.jl")
    alone = Module(:Alone)
    Base.include(alone, file)
    U = alone.UnifiedIR
    @test U !== UnifiedIR
    @test parentmodule(U) === alone && isdefined(U, :print_ir)
    b = @invokelatest U.Builder()
    x = @invokelatest U.emit!(b, U.K_PARAM)
    @invokelatest U.emit!(b, U.K_RETURN, x)
    ir = @invokelatest U.finish!(b)
    @test isempty(@invokelatest U.verify(ir))
    @test (@invokelatest sprint(show, MIME"text/plain"(), ir)) == "func(%1::Any) {\n  return %1\n}\n"
end
