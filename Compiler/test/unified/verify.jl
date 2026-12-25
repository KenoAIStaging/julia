# This file is a part of Julia. License is MIT: https://julialang.org/license

include("setup.jl")
include("random.jl")
include("definition.jl")

const SEEN = Set{String}() # every message that a test provoked
messages(ir::IR) = (ps = verify(ir); foreach(p -> push!(SEEN, p.message), ps); ps)

"`f(b, c, n, true)` makes a body with one fault, on which `verify` gives `message`; with `false` it is right."
function rule(f, message::String; unordered::Bool=false, alsofine::Bool=false)
    wrong = body((b, c, n) -> f(b, c, n, true); unordered)
    ps = messages(wrong)
    @test any(p -> p.message == message, ps)
    @test !isvalid(wrong)
    right = body((b, c, n) -> f(b, c, n, false); unordered)
    @test isempty(messages(right))
    @test isvalid(right)
    return ps
end
"The same for a fault that no builder makes: `f(ir)` damages a valid body."
function damaged(f, message::String, ir::IR=example())
    @test isempty(messages(ir))
    ir = copy(ir)
    f(ir)
    @test any(p -> p.message == message, messages(ir))
    @test !isvalid(ir)
end

lit(b, x) = literalval!(b, x)
call!(b, xs...) = emit!(b, K_CALL, lit(b, +), xs...; type=Int)
ret!(b, x) = emit!(b, K_RETURN, x)
exit!(b, X, xs...) = emit!(b, K_EXIT, xs...; aux=X)
out!(b) = emit!(b, K_OUT; type=Int)
unreachable!(b) = emit!(b, K_UNREACHABLE)

# if, loop, try with state, a token
example() = body() do b, c, n
    t = emit!(b, K_GC_PRESERVE_BEGIN, n)
    op!(b, K_ANYLOOP, (n,), function (L, rs)
        i = emit!(b, K_PARAM; type=Int)
        op!(b, K_IF, (c,), (X, _) -> exit!(b, L, i), (X, _) -> exit!(b, X))
        op!(b, K_TRY, (UNDEF, i), function (T, _)
            j = call!(b, i)
            emit!(b, K_STASH, columnval(1), j; aux=T)
            exit!(b, T, j)
        end, function (T, _)
            emit!(b, K_PARAM)
            exit!(b, T, emit!(b, K_PARAM; type=Int))
        end)
        emit!(b, K_CONTINUE, out!(b); aux=rs[1])
    end)
    o = out!(b)
    emit!(b, K_GC_PRESERVE_END, t)
    ret!(b, o)
end

@testset "tables" begin
    damaged(ir -> pop!(ir.flag), "a column has the wrong length")
    damaged(ir -> empty!(ir.body.regions), "region 1 is not the whole body")
    @test !isempty(messages(IR()))
    damaged(ir -> ir.body.unordered = true, "`unordered` does not say whether a region is marked")
    stmt!(ir, i; kind=ir.body.stmts[i].kind, region=ir.body.stmts[i].region, offset=ir.body.stmts[i].offset, noperands=ir.body.stmts[i].noperands, aux=ir.body.stmts[i].aux) =
        ir.body.stmts[i] = Stmt(kind, region, offset, noperands, aux, ir.body.stmts[i].loc)
    region!(ir, r; owner=ir.body.regions[r].owner, parent=ir.body.regions[r].parent, first=ir.body.regions[r].first, last=ir.body.regions[r].last, nparams=ir.body.regions[r].nparams) =
        ir.body.regions[r] = Region(owner, parent, first, last, nparams)
    damaged(ir -> stmt!(ir, 3; kind=Kind(0xff)), "unknown kind")
    damaged(ir -> stmt!(ir, 3; region=2), "is not marked as a row of the region it is in")
    damaged(ir -> stmt!(ir, 3; offset=1000), "the operands are not in the table")
    damaged(ir -> stmt!(ir, 3; aux=1), "`aux` has no meaning here")
    damaged(ir -> stmt!(ir, 4; region=0), "is not marked as a row of the region it is in")
    damaged(ir -> stmt!(ir, 5; region=3), "the next row is not in its first region")
    damaged(ir -> region!(ir, 3; last=8), "the region that should start here does not fit its place")
    damaged(ir -> region!(ir, 2; last=ir.body.regions[2].last + 1), "the last row of the region is not a terminator")
    damaged(ir -> region!(ir, 2; nparams=2), "the region has another number of parameters than it says")
    damaged(ir -> push!(ir.body.regions, Region(0, 0, 0, 0, 0)), "there are regions that no operation owns")
    damaged(ir -> stmt!(ir, nrows(ir.body); kind=K_ANYLOOP), "the next row is not in its first region")
end

@testset "structure" begin
    rule("comes after the terminator of its region") do b, c, n, bad
        bad && ret!(b, n)
        ret!(b, n)
    end
    rule("the last row of the region is not a terminator") do b, c, n, bad
        op!(b, K_BLOCK, (), (X, _) -> (exit!(b, X); bad && call!(b)))
        ret!(b, n)
    end
    rule("`param` is not at the start of its region") do b, c, n, bad
        op!(b, K_ANYLOOP, (n,), (X, _) -> (bad && call!(b); emit!(b, K_PARAM); exit!(b, X)))
        ret!(b, n)
    end
    rule("`out` does not follow the regions of an operation") do b, c, n, bad
        op!(b, K_BLOCK, (), (X, _) -> exit!(b, X, n))
        out!(b)
        bad && (call!(b); out!(b))
        ret!(b, n)
    end
    rule("has another number of `out` rows than its exits carry values") do b, c, n, bad
        op!(b, K_BLOCK, (), (X, _) -> exit!(b, X, n))
        bad || out!(b)
        ret!(b, n)
    end
    rule("has `out` rows, but is never exited") do b, c, n, bad
        op!(b, K_BLOCK, (), (X, _) -> unreachable!(b))
        bad && out!(b)
        unreachable!(b)
    end
    rule("is never exited, but not followed by `unreachable`") do b, c, n, bad
        op!(b, K_BLOCK, (), (X, _) -> unreachable!(b))
        bad ? ret!(b, n) : unreachable!(b)
    end
    rule("has a wrong number of regions") do b, c, n, bad
        op!(b, K_BLOCK, (), fill((X, _) -> exit!(b, X), bad ? 2 : 1)...)
        ret!(b, n)
    end
    rule("has a wrong number of regions") do b, c, n, bad
        op!(b, K_IF, (c,), fill((X, _) -> exit!(b, X), bad ? 1 : 2)...)
        ret!(b, n)
    end
    rule("a region has the wrong number of parameters") do b, c, n, bad
        op!(b, K_BLOCK, (), (X, _) -> (bad && emit!(b, K_PARAM); exit!(b, X)))
        ret!(b, n)
    end
    rule("a region has the wrong number of parameters") do b, c, n, bad
        op!(b, K_ANYLOOP, bad ? () : (n,), (X, _) -> (emit!(b, K_PARAM); exit!(b, X)))
        ret!(b, n)
    end
    rule("a region has the wrong number of parameters") do b, c, n, bad
        # the exception, and one state variable
        op!(b, K_TRY, (UNDEF, n), (X, _) -> exit!(b, X), (X, _) -> (emit!(b, K_PARAM); bad || emit!(b, K_PARAM); exit!(b, X)))
        ret!(b, n)
    end
    rule("has state, but no handler") do b, c, n, bad
        op!(b, K_TRY, bad ? (n, n) : (n,), (X, _) -> exit!(b, X))
        ret!(b, n)
    end
end

@testset "targets" begin
    rule("the target is not around it") do b, c, n, bad
        X = op!(b, K_BLOCK, (), (X, _) -> exit!(b, X))
        op!(b, K_BLOCK, (), (Y, _) -> exit!(b, bad ? X : Y))
        ret!(b, n)
    end
    rule("the target is not a region") do b, c, n, bad
        op!(b, K_ANYLOOP, (), (X, rs) -> emit!(b, K_CONTINUE; aux=bad ? 100 : rs[1]))
        unreachable!(b)
    end
    rule("carries another number of values than an earlier `exit` of the same operation") do b, c, n, bad
        op!(b, K_IF, (c,), (X, _) -> exit!(b, X, n), (X, _) -> bad ? exit!(b, X) : exit!(b, X, n))
        out!(b)
        ret!(b, n)
    end
    rule("`continue` to an operation that is not a `loop`") do b, c, n, bad
        op!(b, bad ? K_BLOCK : K_ANYLOOP, (), (X, rs) -> emit!(b, K_CONTINUE; aux=rs[1]))
        unreachable!(b)
    end
    rule("carries another number of values than the region has parameters") do b, c, n, bad
        op!(b, K_ANYLOOP, (), (X, rs) -> emit!(b, K_CONTINUE, (bad ? () : (n,))...; aux=rs[2]),
            (X, rs) -> (emit!(b, K_PARAM); exit!(b, X)))
        ret!(b, n)
    end
    rule("`stash` to an operation that is not a `try`") do b, c, n, bad
        op!(b, K_BLOCK, (), function (X, _)
            op!(b, K_TRY, (UNDEF, n), (T, _) -> (emit!(b, K_STASH, columnval(1), n; aux=bad ? X : T); exit!(b, T)),
                (T, _) -> (emit!(b, K_PARAM); emit!(b, K_PARAM); exit!(b, T)))
            exit!(b, X)
        end)
        ret!(b, n)
    end
    rule("`stash` is not in the body of its `try`") do b, c, n, bad
        op!(b, K_TRY, (UNDEF, n), (T, _) -> (bad || emit!(b, K_STASH, columnval(1), n; aux=T); exit!(b, T)),
            (T, _) -> (emit!(b, K_PARAM); emit!(b, K_PARAM); bad && emit!(b, K_STASH, columnval(1), n; aux=T); exit!(b, T)))
        ret!(b, n)
    end
    rule("`stash` to a `try` without a handler") do b, c, n, bad
        op!(b, K_TRY, (n,), (T, _) -> (bad && emit!(b, K_STASH; aux=T); exit!(b, T)))
        ret!(b, n)
    end
    # what a `stash` says about three columns
    pairsrule(message, good, bad_) = rule(message) do b, c, n, bad
        op!(b, K_TRY, (UNDEF, n, n, n), (T, _) -> (emit!(b, K_STASH, (bad ? bad_ : good)(n)...; aux=T); exit!(b, T)),
            (T, _) -> (foreach(_ -> emit!(b, K_PARAM), 1:4); exit!(b, T)))
        ret!(b, n)
    end
    c1, c2, c3 = columnval(1), columnval(2), columnval(3)
    pairsrule("the `try` has no such column", n -> (c1, n, c3, n), n -> (c1, n, columnval(4), n))
    pairsrule("the columns do not increase", n -> (c2, n), n -> (columnval(0), n))
    pairsrule("the columns do not increase", n -> (c1, n, c2, UNDEF), n -> (c2, n, c1, UNDEF))
    pairsrule("the columns do not increase", n -> (c1, n, c2, n), n -> (c2, n, c2, n))
    pairsrule("expected a pair of a column and a value", n -> (c1, n), n -> (n, n))
    pairsrule("expected a pair of a column and a value", n -> (c1, n), n -> (n, c1))
    pairsrule("expected a pair of a column and a value", n -> (c1, n), n -> (c1, c2))
    pairsrule("has a column without a value, or a value without a column", n -> (), n -> (c1,))
    pairsrule("has a column without a value, or a value without a column", n -> (c1, n, c2, n), n -> (c1, n, c2))
end

@testset "operands" begin
    rule("operand is not visible here") do b, c, n, bad
        x = Ref(n) # a value of the first arm in the second
        op!(b, K_IF, (c,), (X, _) -> (x[] = call!(b, n); exit!(b, X)), (X, _) -> (call!(b, bad ? x[] : n); exit!(b, X)))
        ret!(b, n)
    end
    rule("operand is not visible here") do b, c, n, bad
        x = Ref(n) # a value of the body of a `try` in the handler
        op!(b, K_TRY, (UNDEF,), (X, _) -> (x[] = call!(b, n); exit!(b, X)), (X, _) -> (emit!(b, K_PARAM); call!(b, bad ? x[] : n); exit!(b, X)))
        ret!(b, n)
    end
    rule("operand is not visible here") do b, c, n, bad
        x = Ref(n) # a value of a region after it
        op!(b, K_BLOCK, (), (X, _) -> (x[] = call!(b, n); exit!(b, X)))
        ret!(b, bad ? x[] : n)
    end
    for d in 0:1 # the row itself, a later one
        rule("operand is not an earlier row") do b, c, n, bad
            call!(b, bad ? rowval(3 + d) : n)
            call!(b, n)
            ret!(b, n)
        end
    end
    rule("operand is a row without a value") do b, c, n, bad
        X = op!(b, K_BLOCK, (), (X, _) -> exit!(b, X))
        ret!(b, bad ? rowval(X) : n)
    end
    rule("operand is not a row") do b, c, n, bad
        ret!(b, bad ? rowval(100) : n)
    end
    damaged(ir -> (s = ir.body.stmts[3]; ir.body.stmts[3] = Stmt(s.kind, 0, s.offset, s.noperands, s.aux, s.loc)), "operand is a row in no region")
    rule("operand is not a literal") do b, c, n, bad
        ret!(b, bad ? Operand(0x40000005) : lit(b, 1))
    end
    rule("operand is not a global") do b, c, n, bad
        lit(b, 1)
        ret!(b, bad ? Operand(0x80000001) : globalval!(b, GlobalRef(Base, :pi)))
    end
    rule("operand is not a static parameter") do b, c, n, bad
        ret!(b, sparamval(bad ? 0 : 1))
    end
    for x in (NOVALUE, Operand(0xe0000001))
        rule("operand is not a value") do b, c, n, bad
            X = op!(b, K_BLOCK, (), (X, _) -> exit!(b, X, bad ? x : UNDEF))
            ret!(b, out!(b))
        end
        b = Builder()
        emit!(b, K_RETURN, NOVALUE)
        @test !isempty(messages(finish!(b)))
    end
end

@testset "`undef` and columns" begin
    rule("`undef` is no operand here") do b, c, n, bad
        op!(b, K_ANYLOOP, (UNDEF,), function (X, rs)
            emit!(b, K_PARAM)
            op!(b, K_IF, (c,), (Y, _) -> emit!(b, K_CONTINUE, UNDEF; aux=rs[1]), (Y, _) -> exit!(b, X, UNDEF))
            unreachable!(b)
        end)
        out!(b)
        ret!(b, bad ? UNDEF : n)
    end
    rule("the number of a column is no operand here") do b, c, n, bad
        op!(b, K_TRY, (UNDEF, bad ? columnval(1) : UNDEF), (T, _) -> (emit!(b, K_STASH; aux=T); exit!(b, T)),
            (T, _) -> (emit!(b, K_PARAM); emit!(b, K_PARAM); exit!(b, T)))
        ret!(b, n)
    end
end

@testset "kinds" begin
    rule("has a wrong number of operands") do b, c, n, bad
        emit!(b, K_REFINE, (bad ? (n, n) : (n,))...)
        ret!(b, n)
    end
    rule("has a wrong number of operands") do b, c, n, bad
        bad ? emit!(b, K_CALL) : call!(b)
        ret!(b, n)
    end
    rule("`aux` is not a literal") do b, c, n, bad
        emit!(b, K_EXT; aux=bad ? 7 : literal!(b, nothing))
        ret!(b, n)
    end
    rule("`aux` is a literal of the wrong type") do b, c, n, bad
        emit!(b, K_GETGLOBAL; aux=literal!(b, bad ? :x : GlobalRef(Main, :x)))
        ret!(b, n)
    end
    rule("has fewer operands than its `aux` has places for them") do b, c, n, bad
        emit!(b, K_FOREIGNCALL, n; aux=literal!(b, Expr(:foreigncall, Expr(:tuple, HOLE), bad ? HOLE : Int)))
        ret!(b, n)
    end
    rule("`aux` is out of range") do b, c, n, bad
        emit!(b, K_BOUNDSCHECK; aux=bad ? 3 : 2)
        ret!(b, n)
    end
    rule("`aux` is out of range") do b, c, n, bad
        emit!(b, K_SPARAM; aux=bad ? 0 : 1)
        ret!(b, n)
    end
end

@testset "activations" begin
    closure!(b, f) = op!(b, K_EXTOP, (), (X, _) -> f(X); aux=literal!(b, Descriptor(:closure)))
    # control goes on after it, and it sets its `out` rows
    @test isempty(messages(body((b, c, n) -> (closure!(b, X -> (emit!(b, K_PARAM); ret!(b, n))); x = out!(b); out!(b); ret!(b, x)))))
    rule("`exit` to an operation whose regions are activations of their own") do b, c, n, bad
        closure!(b, X -> bad ? exit!(b, X) : ret!(b, n))
        ret!(b, n)
    end
    crossing = "the target is outside of the activation"
    rule(crossing) do b, c, n, bad
        op!(b, K_BLOCK, (), (X, _) -> (closure!(b, Y -> bad ? exit!(b, X) : ret!(b, n)); exit!(b, X)))
        ret!(b, n)
    end
    rule(crossing) do b, c, n, bad
        op!(b, K_ANYLOOP, (), (X, rs) -> (closure!(b, Y -> bad ? emit!(b, K_CONTINUE; aux=rs[1]) : ret!(b, n)); emit!(b, K_CONTINUE; aux=rs[1])))
        unreachable!(b)
    end
    rule(crossing) do b, c, n, bad
        op!(b, K_TRY, (UNDEF, n), (T, _) -> (closure!(b, Y -> (bad && emit!(b, K_STASH, columnval(1), n; aux=T); ret!(b, n))); exit!(b, T)),
            (T, _) -> (emit!(b, K_PARAM); emit!(b, K_PARAM); exit!(b, T)))
        ret!(b, n)
    end
    rule("uses a token of another activation") do b, c, n, bad
        t = emit!(b, K_GC_PRESERVE_BEGIN, n)
        closure!(b, Y -> (bad || (t = emit!(b, K_GC_PRESERVE_BEGIN, n)); emit!(b, K_GC_PRESERVE_END, t); ret!(b, n)))
        ret!(b, n)
    end
end

@testset "tokens" begin
    begin!(b, n) = emit!(b, K_GC_PRESERVE_BEGIN, n)
    end!(b, t) = emit!(b, K_GC_PRESERVE_END, t)
    rule("operand is not a token") do b, c, n, bad
        t = begin!(b, n)
        end!(b, bad ? n : t)
        ret!(b, n)
    end
    rule("a token is no operand here") do b, c, n, bad
        t = begin!(b, n)
        call!(b, bad ? t : n)
        ret!(b, n)
    end
    rule("a token is no operand here") do b, c, n, bad
        t = begin!(b, n)
        op!(b, K_ANYLOOP, (bad ? t : n,), (X, _) -> (emit!(b, K_PARAM); exit!(b, X)))
        ret!(b, n)
    end
    # through two operations; each `exit` has to carry the same one
    carries = "carries another token than an earlier `exit`, or none"
    for other in (:token, :value, :undef)
        rule(carries) do b, c, n, bad
            t = begin!(b, n)
            s = other === :token ? begin!(b, n) : other === :value ? n : UNDEF
            op!(b, K_BLOCK, (), (X, _) -> exit!(b, X, t))
            u = out!(b)
            op!(b, K_IF, (c,), (X, _) -> exit!(b, X, bad ? s : t), (X, _) -> exit!(b, X, u))
            v = out!(b)
            bad || end!(b, v)
            ret!(b, n)
        end
    end
    rule("carries a token into an unordered region"; unordered=true) do b, c, n, bad
        op!(b, K_BLOCK, (), (X, _) -> (t = begin!(b, n); exit!(b, X, bad ? t : n)))
        out!(b)
        ret!(b, n)
    end
    rule("ends a preserve that began outside of an unordered region") do b, c, n, bad
        t = begin!(b, n)
        op!(b, K_BLOCK, (), function (X, _)
            op!(b, K_BLOCK, (), (Y, _) -> (end!(b, t); exit!(b, Y)))
            exit!(b, X)
        end; unordered=bad)
        ret!(b, n)
    end
end

@testset "unordered regions" begin
    # a later row, and a cycle
    later(b, c, n) = (s = standin!(b); x = call!(b, s); fulfill!(b, s, call!(b, x)); ret!(b, x))
    @test isempty(messages(body(later; unordered=true)))
    ir = body(later; unordered=true)
    q = ir.body.regions[1]
    ir.body.regions[1] = Region(q.owner, q.parent, q.first, q.last, 2)
    ir.body.unordered = false
    @test [(p.row, p.message) for p in messages(ir)] == [(3, "operand is not an earlier row")]
    ir = body(later; unordered=true) # that later row is damaged
    ir.body.stmts[4] = Stmt(Kind(0xff), 1, 0, 0, 0, UnifiedIR.NOLOC)
    @test (3, "operand is not a row") in [(p.row, p.message) for p in messages(ir)]
    # the `out` row of an `if` inside of it
    ir = body(; unordered=true) do b, c, n
        o = standin!(b)
        op!(b, K_IF, (c,), (X, _) -> exit!(b, X, call!(b, o)), (X, _) -> exit!(b, X, n); unordered=true)
        fulfill!(b, o, out!(b))
        ret!(b, o)
    end
    @test isempty(messages(ir)) && isvalid(ir)
    # `out` rows without an `exit`, and rows after them
    ir = body(; unordered=true) do b, c, n
        op!(b, K_BLOCK, (), (X, _) -> unreachable!(b))
        ret!(b, out!(b))
    end
    @test isempty(messages(ir)) && isvalid(ir)

    rule("the region of a `loop` is unordered") do b, c, n, bad
        op!(b, K_ANYLOOP, (), (X, rs) -> emit!(b, K_CONTINUE; aux=rs[1]); unordered=bad)
        unreachable!(b)
    end
    rule("ends an unordered region") do b, c, n, bad
        op!(b, K_IF, (c,), (X, _) -> unreachable!(b), (X, _) -> exit!(b, X); unordered=[bad, true])
        ret!(b, n)
    end
    place = "means something by its place, but is in an unordered region"
    for k in (K_GC_PRESERVE_BEGIN, K_ALIASSCOPE_BEGIN, K_ALIASSCOPE_END, K_LOOPINFO, K_COVERAGE, K_LATESTWORLD)
        rule(place) do b, c, n, bad
            op!(b, K_BLOCK, (), (X, _) -> (emit!(b, k; aux=k === K_LOOPINFO ? literal!(b, :ivdep) : 0); exit!(b, X)); unordered=bad)
            ret!(b, n)
        end
    end
    # the `nop` that `deleterow!` leaves may stand anywhere
    @test isempty(messages(body((b, c, n) -> (emit!(b, K_NOP); ret!(b, n)); unordered=true)))
    crossing = "crosses the boundary of an unordered region"
    for outer in (:return, :exit, :continue)
        rule(crossing) do b, c, n, bad
            op!(b, K_ANYLOOP, (), function (L, rs)
                op!(b, K_BLOCK, (), function (X, _)
                    op!(b, K_BLOCK, (), (Y, _) -> outer === :return ? ret!(b, n) :
                        outer === :exit ? exit!(b, L) : emit!(b, K_CONTINUE; aux=rs[1]); unordered=true)
                    # here a region that ends with a jump out of `X` is left by its own terminator
                    isunordered(b) ? exit!(b, X) : unreachable!(b)
                end; unordered=bad)
                bad ? exit!(b, L) : unreachable!(b)
            end)
            outer === :exit || bad ? ret!(b, n) : unreachable!(b)
        end
    end
    rule(crossing) do b, c, n, bad
        op!(b, K_TRY, (UNDEF, n), function (T, _)
            op!(b, K_BLOCK, (), function (X, _)
                op!(b, K_BLOCK, (), (Y, _) -> (emit!(b, K_STASH, columnval(1), n; aux=T); exit!(b, Y)))
                exit!(b, X)
            end; unordered=bad)
            exit!(b, T)
        end, (T, _) -> (emit!(b, K_PARAM); emit!(b, K_PARAM); exit!(b, T)))
        ret!(b, n)
    end
end

@testset "extra columns" begin
    remap(d, f) = d === nothing ? nothing : f(d)
    ir = example()
    c = addcolumn!(ir, Column(:clock, nothing; remap, uses=true))
    c.values[4] = rowval(1)
    @test isempty(messages(ir))
    c.values[4] = rowval(5) # inside of row 4
    @test only(messages(ir)) === Problem(4, "an extra column uses a row that is not visible", 5)
    c.values[4] = rowval(4)
    @test only(messages(ir)) === Problem(4, "an extra column names a row without a value", 4)
    push!(c.values, nothing)
    @test only(messages(ir)).message == "an extra column has the wrong length"
    ir = example()
    addcolumn!(ir, Column(:note, rowval(5); remap)) # not a use, so it need not be visible
    @test isempty(messages(ir))
end

@testset "random bodies, and damaged ones, against the definition" begin
    valid = invalid = 0
    kinds = Set{Kind}()
    for seed in 1:3000
        rng = Xoshiro(seed)
        ir = randombody(rng, rand(rng, 3:30); marks=isodd(seed))
        nrows(ir.body) > 150 && continue
        problems = messages(ir)
        if !(isempty(problems) && isvalid(ir))
            @test isempty(problems) && isvalid(ir)
            break
        end
        foreach(s -> push!(kinds, s.kind), ir.body.stmts)
        for _ in 1:4
            bad = copy(ir)
            foreach(_ -> damage!(rng, bad), 1:rand(rng, (1, 1, 1, 2)))
            v = isvalid(bad)
            v ? (valid += 1) : (invalid += 1)
            if isempty(messages(bad)) != v
                @test (seed, isempty(messages(bad))) == (seed, v)
            end
        end
    end
    @test valid > 500 && invalid > 5000 # the damage is worth something
    @test length(kinds) >= 25
end

# Every message in the source was seen above.
@testset "no check is untested" begin
    source = read(joinpath(pkgdir_unified(), "verify.jl"), String)
    all = Set(m[1] for m in eachmatch(r"(?:Problem\([^\"]*|return )\"([^\"]+)\"", source))
    @test length(all) > 50
    @test isempty(setdiff(all, SEEN))
end
