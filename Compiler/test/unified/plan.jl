# This file is a part of Julia. License is MIT: https://julialang.org/license

include("setup.jl")
include("parser.jl")
include("interpreter.jl")
include("programs.jl")
include("random.jl")
include("compile.jl")

using .UnifiedIR: Plan, PlanError, action, binderjoin, callback!, columnuses, copyrow!, cut!, cutafter!, drophandler!, drop!, feeder,
    columnfeed, forward!, insertafter!, insertrow!, insertstash!, isadded, isdropped, joincolumn!, nfeeders, newvalue, outjoin, outowner, paramjoin, putregion!,
    rebuild, replacewith!, setfeed!, splicebody!, stashesof

shown(ir::IR) = sprint(show, MIME"text/plain"(), ir)

"`rebuild`, and what must hold for each: a valid body, and nothing happened to the old one."
function applied(f, p::Plan)
    before = copy(p.ir)
    new, map = rebuild(f, p)
    @test difference(p.ir, before) === nothing
    @test !any(isstandin, map)
    @test isempty(verify(new))
    return new, map
end
applied(p::Plan) = applied(nothing, p)
"The plan that `change!(p)` makes for one text gives the other."
function gives(change!, before::String, after::String; f=nothing, code=false)
    ir = parse_ir(before)
    p = Plan(ir)
    change!(p)
    new, _ = applied(f, p)
    d = difference(new, parse_ir(after); code)
    d === nothing || println(shown(new), d)
    return d === nothing
end
"The only row, or the `n`-th, of this kind."
row(ir::IR, k::Kind, n::Int=1) = [i for i in 1:nrows(ir.body) if kind(ir.body, i) === k][n]
row(p::Plan, k::Kind, n::Int=1) = row(p.ir, k, n)
"A plan that changes nothing, but is applied."
everything(ir::IR) = (p = Plan(ir); UnifiedIR.setaction!(p, 1, 0x00); p)

@testset "an empty plan" begin
    ir = parse_ir("func(%x) {\n return %x\n}")
    p = Plan(ir)
    @test isempty(p)
    new, map = rebuild(p)
    @test new === ir && isempty(map) && newvalue(map, rowval(1)) === rowval(1)
    for seed in 1:400
        rng = Xoshiro(seed)
        ir = isodd(seed) ? randombody(rng, rand(rng, 3:30); marks = seed > 100) : randomprogram(rng, rand(rng, 5:60); marks = seed > 100)
        for i in 1:nrows(ir.body)
            rand(rng) < 0.1 && setinfo!(ir, i, :info)
            rand(rng) < 0.5 && setflag!(ir, i, rand(rng, UInt32))
            isoperation(kind(ir.body, i)) || rand(rng) < 0.5 || settype!(ir, i, Core.Const(i))
        end
        new, map = applied(everything(ir))
        nops = count(i -> kind(ir.body, i) === K_NOP, 1:nrows(ir.body))
        @test nrows(new.body) == nrows(ir.body) - nops
        nops == 0 || continue
        @test difference(ir, new) === nothing
        @test map == rowval.(1:nrows(ir.body))
    end
end

@testset "rows" begin
    @test gives("""
        func(%x::Int) {
          %a = call +(%x, 1)::Int
          %b = refine %a::Int
          %c = call *(%b, %b)::Int
          nop
          return %c
        }""", """
        func(%x::Int) {
          %a = call +(%x, 1)::Int
          %n = call -(%a, 7)::Int [flag=0x8]
          %c = call *(%n, %n)::Int
          call println(3)
          return 3 [flag=0x10000]
        }""") do p
        a, b = rowval(2), row(p, K_REFINE)
        n = insertrow!(p, 4, K_CALL, (literalval!(p, -), a, literalval!(p, 7)), Int, 0x00000008)
        gone = insertrow!(p, 4, K_CALL, (literalval!(p, error),))
        drop!(p, rowof(gone))
        insertrow!(p, 6, K_CALL, (literalval!(p, println), rowval(4)))
        @test rowtype(p, rowof(n)) === Int && operands(p, rowof(n))[2] === a
        @test forward!(p, b, n) && !forward!(p, rowof(n), rowval(b))
        drop!(p, b)
        @test forward!(p, 4, literalval!(p, 3)) && resolve(p, rowval(b)) === n
    end
    ir = parse_ir("func(%x) {\n %a = call sin(%x)\n return %a\n}")
    p = Plan(ir)
    drop!(p, 2)
    @test_throws PlanError rebuild(p)
    # behind one of several parameters or `out` rows is behind all of them
    @test gives("func(%x, %y) {\n block ^B {\n exit ^B (%x, %y)\n }\n out %a, %b\n return %b\n}",
        "func(%x, %y) {\n call sin(%x)\n block ^B {\n exit ^B (%x, %y)\n }\n out %a, %b\n call cos(%a)\n return %b\n}") do p
        insertafter!(p, 1, K_CALL, (literalval!(p, sin), rowval(1)))
        insertafter!(p, 5, K_CALL, (literalval!(p, cos), rowval(5)))
    end
    # a long chain, made from its end
    n = 100_000
    ir = body((b, c, x) -> (foreach(_ -> (x = emit!(b, K_REFINE, x)), 1:n); emit!(b, K_RETURN, x)))
    p = Plan(ir)
    for i in reverse(3:n+2)
        forward!(p, i, operand(ir.body, i, 1))
        drop!(p, i)
    end
    new, map = applied(p)
    @test nrows(new.body) == 3 && all(==(rowval(2)), map[2:n+2])
end

@testset "a region takes the place of its operation" begin
    flat(p) = putregion!(p, row(p, K_IF), 1)
    # its rows stand there, and the values it leaves with are used directly
    @test gives(flat, """
        func(%c::Bool, %x) {
          if ^X %c {
            %a = call +(%x, 1)::Int
            exit ^X (%a, %x, 5)
          } else {
            exit ^X (1, 2, 3)
          }
          out %p::Int, %q, %r::Int
          return %q
        }""", """
        func(%c::Bool, %x) {
          %a = call +(%x, 1)::Int
          return %x
        }""")
    # The type of the join says more than the value does. That is no promise, so no `refine` says it: a `block` with one source.
    narrower(change!, after) = gives(p -> (flat(p); change!(p)), "func(%c::Bool, %x) {\n if %c {\n exit (%x, %x)\n } else {\n exit (1, 2)\n }\n out %p, %q::Int\n %r = call tuple(%p, %q)\n return %r\n}", after)
    @test narrower(p -> nothing, "func(%c::Bool, %x) {\n block [flag=0x478] {\n exit (%x, %x)\n }\n out %p, %q::Int\n %r = call tuple(%p, %q)\n return %r\n}")
    @test narrower(p -> (forward!(p, row(p, K_OUT, 2), rowval(2)); drop!(p, row(p, K_OUT, 2))), "func(%c::Bool, %x) {\n %r = call tuple(%x, %x)\n return %r\n}")
    # an earlier exit: a `block`
    twoexits = """
        func(%c::Bool, %d::Bool) {
          if ^X %c {
            if ^Y %d {
              exit ^X (1)
            } else {
              exit ^Y
            }
            exit ^X (2)
          } else {
            exit ^X (3)
          }
          out %r::Int
          return %r
        }"""
    @test gives(flat, twoexits, """
        func(%c::Bool, %d::Bool) {
          block ^X [flag=0x478] {
            if ^Y %d {
              exit ^X (1)
            } else {
              exit ^Y
            }
            exit ^X (2)
          }
          out %r::Int
          return %r
        }"""; code=true)
    @test gives(p -> (flat(p); putregion!(p, row(p, K_IF, 2), 2)), twoexits, "func(%c::Bool, %d::Bool) {\n return 2\n}")
    # Then the first exit stands at the end, but there is a second one that is not reached: a `block` that is not needed.
    ir = parse_ir(twoexits)
    p = Plan(ir)
    flat(p)
    putregion!(p, row(p, K_IF, 2), 1)
    new, _ = applied(p)
    @test kind(new.body, 3) === K_BLOCK && nrows(new.body) == 6
    # `undef` leaves it
    @test gives(p -> putregion!(p, row(p, K_IF), 2), """
        func(%c::Bool) {
          if ^X %c {
            exit ^X (1, true)
          } else {
            exit ^X (undef, false)
          }
          out %v::Int, %d::Bool
          throw_undef_if_not %d :v
          return %v
        }""", """
        func(%c::Bool) {
          block ^X [flag=0x478] {
            exit ^X (undef, false)
          }
          out %v::Int, %d::Bool
          throw_undef_if_not %d :v
          return %v
        }"""; code=true)
    # nothing exits: what comes after goes, and so on outwards
    @test gives(p -> putregion!(p, row(p, K_IF), 1), """
        func(%c::Bool) {
          block ^B {
            if ^X %c {
              return 1
            } else {
              exit ^X
            }
            call println(2)
            exit ^B (3)
          }
          out %r
          return %r
        }""", """
        func(%c::Bool) {
          block ^B {
            return 1
          }
          unreachable::Union{} [flag=0x478]
        }"""; code=true)
end

@testset "loops" begin
    once = """
        func(%n::Int) {
          loop ^L (%n, INIT) {
            param %i::Int, %s::Int
            loopinfo Expr(:loopinfo)
            %t = call +(%i, 1)::Int
            exit ^L (%t)
          }
          out %r::Int
          return %r
        }"""
    @test gives(p -> putregion!(p, row(p, K_ANYLOOP), 1), replace(once, "INIT" => "2"), """
        func(%n::Int) {
          %t = call +(%n, 1)::Int
          return %t
        }""")
    # A parameter that is `undef` at first: still a loop, unless the parameter goes
    ir = parse_ir(replace(once, "INIT" => "undef"))
    p = Plan(ir)
    putregion!(p, row(p, K_ANYLOOP), 1)
    @test difference(applied(p)[1], ir) === nothing
    p = Plan(ir)
    putregion!(p, row(p, K_ANYLOOP), 1)
    drop!(p, last(params(ir.body, 2)))
    @test nrows(applied(p)[1].body) == 3
    # what is said about this loop does not become a part of the one around it
    ir = parse_ir("func() {\n loop ^O {\n loopinfo 1\n loop ^L {\n loopinfo 2\n exit ^L\n }\n continue ^O\n }\n unreachable\n}")
    p = Plan(ir)
    putregion!(p, row(p, K_ANYLOOP, 2), 1)
    new, _ = applied(p)
    @test nrows(new.body) == 4 && auxvalue(new.body, 2) == 1
    # a `continue` in it: the plan is wrong
    ir = parse_ir("func() {\n loop {\n continue\n }\n unreachable\n}")
    p = Plan(ir)
    putregion!(p, 1, 1)
    @test_throws PlanError rebuild(p)
end

@testset "handlers, state and stashes" begin
    text = """
        func(%f, %x::Int) {
          try ^T (undef, 1, 2) {
            stash ^T (1: %x)
            %a = call %f(%x)::Int
            stash ^T (2: %a)
            %b = call %f(%a)::Int
            exit ^T (%b)
          } catch {
            param %e, %h::Int, %g::Int
            %s = call +(%h, %g)::Int
            exit ^T (%s)
          }
          out %r::Int
          return %r
        }"""
    @test gives(p -> drophandler!(p, row(p, K_TRY)), text, """
        func(%f, %x::Int) {
          %a = call %f(%x)::Int
          %b = call %f(%a)::Int
          return %b
        }""")
    scoped = replace(text, "undef" => "%f")
    @test gives(p -> drophandler!(p, row(p, K_TRY)), scoped, """
        func(%f, %x::Int) {
          try ^T (%f) {
            %a = call %f(%x)::Int
            %b = call %f(%a)::Int
            exit ^T (%b)
          }
          out %r::Int
          return %r
        }""")
    # one state goes, one comes, and a `stash` that is inserted names some of them
    @test gives(text, """
        func(%f, %x::Int) {
          try ^T (undef, 2, 0) {
            stash ^T (2: 9) [flag=0x478]
            %a = call %f(%x)::Int
            stash ^T (1: %a)
            stash ^T (1: %x, 2: 8) [flag=0x478]
            %b = call %f(%a)::Int
            exit ^T (%b)
          } catch {
            param %e, %g::Int, %n::Int [flag=0x478]
            %s = call +(%n, %g)::Int
            exit ^T (%s)
          }
          out %r::Int
          return %r
        }"""; code=true) do p
        b = p.ir.body
        T = row(p, K_TRY)
        r = last(regions(b, T))
        e, h, g = params(b, r)
        j = paramjoin(p, r)
        n = joincolumn!(p, j, Int)
        @test [feeder(p, j, k) for k in 1:nfeeders(p, j)] == [T] # the `stash`es are none
        @test stashesof(p, e) == [] && stashesof(p, h) == [T + 1] && stashesof(p, g) == [T + 3]
        setfeed!(p, n, 1, literalval!(p, 0))
        insertstash!(p, T + 2, T, n, literalval!(p, 9))
        forward!(p, h, n)
        drop!(p, h)
        insertstash!(p, T + 4, T, n, literalval!(p, 8), rowval(g), rowval(2))
        @test_throws AssertionError insertstash!(p, T + 4, T, n, literalval!(p, 8), rowval(g), rowval(2), n, rowval(2))
        @test_throws AssertionError drop!(p, e)
    end
    # every other column goes and as many come; a `stash` names the new ones in any order, with old ones between them, and gets them sorted
    n = 9
    ir = parse_ir("""
        func(%f, %x::Int) {
          try ^T (undef, $(join(1:n, ", "))) {
            stash ^T ($(join(("$k: %x" for k in 1:n), ", ")))
            %a = call %f(%x)::Int
            stash ^T (4: %a)
            %b = call %f(%a)::Int
            exit ^T (%b)
          } catch {
            param %e, $(join(("%h$k::Int" for k in 1:n), ", "))
            %s = call %f($(join(("%h$k" for k in 1:2:n), ", ")))::Int
            exit ^T (%s)
          }
          out %r::Int
          return %r
        }""")
    b = ir.body
    T = row(ir, K_TRY)
    p = Plan(ir)
    old = params(b, last(regions(b, T)))[2:end]
    @test all(d -> stashesof(p, d) == (d == old[4] ? [T + 1, T + 3] : [T + 1]), old)
    new = [joincolumn!(p, paramjoin(p, last(regions(b, T))), Int) for _ in 1:n]
    foreach(k -> setfeed!(p, new[k], 1, literalval!(p, 10k)), 1:n)
    pairs = [(new[k], literalval!(p, 100k)) for k in (7, 2, 9, 1, 4)]
    insertstash!(p, T + 4, T, pairs[1]..., pairs[2]..., rowval(old[3]), literalval!(p, 5), pairs[3]..., pairs[4]..., rowval(old[2]), literalval!(p, 6), pairs[5]...)
    insertstash!(p, T + 4, T, rowval(old[2]), literalval!(p, 6)) # nothing is left of this one
    foreach(k -> drop!(p, old[k]), 2:2:n)
    @test difference(first(applied(nothing, p)), parse_ir("""
        func(%f, %x::Int) {
          try ^T (undef, 1, 3, 5, 7, 9, 10, 20, 30, 40, 50, 60, 70, 80, 90) {
            stash ^T (1: %x, 2: %x, 3: %x, 4: %x, 5: %x)
            %a = call %f(%x)::Int
            stash ^T (2: 5, 6: 100, 7: 200, 9: 400, 12: 700, 14: 900) [flag=0x478]
            %b = call %f(%a)::Int
            exit ^T (%b)
          } catch {
            param %e, %h1::Int, %h3::Int, %h5::Int, %h7::Int, %h9::Int
            $(join(("param %n$k::Int [flag=0x478]" for k in 1:n), "\n"))
            %s = call %f(%h1, %h3, %h5, %h7, %h9)::Int
            exit ^T (%s)
          }
          out %r::Int
          return %r
        }"""); code=true) === nothing
end

@testset "columns of joins" begin
    ir = parse_ir("""
        func(%n::Int) {
          loop ^L (%n, 0) {
            param %i::Int, %u::Int
            %c = call ===(%i, 0)::Bool
            if ^X %c {
              exit ^L (%u)
            } else {
              exit ^X (%i)
            }
            out %k::Int
            %j = call -(%k, 1)::Int
            %v = call +(%u, %k)::Int
            continue ^L (%j, %v)
          }
          out %r::Int
          return %r
        }""")
    b = ir.body
    L = row(ir, K_ANYLOOP)
    X = row(ir, K_IF)
    p = Plan(ir)
    # %u leaves, a product comes in its place, and leaves the loop beside the number of steps
    m = joincolumn!(p, paramjoin(p, first(regions(b, L))), Int)
    steps = joincolumn!(p, paramjoin(p, first(regions(b, L))), Int)
    i, u = params(b, first(regions(b, L)))
    k = only(outs(b, X))
    back = row(ir, K_CONTINUE)
    setfeed!(p, m, 1, literalval!(p, 1))
    setfeed!(p, steps, 1, literalval!(p, 0))
    setfeed!(p, m, 2, insertrow!(p, back, K_CALL, (literalval!(p, *), m, rowval(k)), Int))
    setfeed!(p, steps, 2, insertrow!(p, back, K_CALL, (literalval!(p, +), steps, literalval!(p, 1)), Int))
    @test nfeeders(p, outjoin(p, L)) == 1
    o1, o2 = joincolumn!(p, outjoin(p, L), Int), joincolumn!(p, outjoin(p, L), Int)
    setfeed!(p, o1, 1, m)
    setfeed!(p, o2, 1, steps)
    drop!(p, u)
    drop!(p, back - 1) # %v
    r = only(outs(b, L))
    drop!(p, r)
    forward!(p, r, insertrow!(p, nrows(b), K_CALL, (literalval!(p, tuple), o1, o2)))
    new, map = applied(p)
    @test interpret(new, Any[5]).value == (120, 5)
    @test rowtype(new, rowof(map[rowof(m)])) === Int && kind(new.body, rowof(map[rowof(o2)])) === K_OUT
    # the new columns also when the operation is dissolved
    p = Plan(parse_ir("func(%x) {\n loop ^L {\n %a = call sin(%x)\n exit ^L\n }\n call println(1)\n return 0\n}"))
    putregion!(p, 2, 1)
    c = joincolumn!(p, paramjoin(p, 2), Any)
    setfeed!(p, c, 1, rowval(1))
    d = joincolumn!(p, outjoin(p, 2), Float64)
    setfeed!(p, d, 1, c)
    e = insertrow!(p, 6, K_CALL, (literalval!(p, cos), d))
    new, map = applied(p)
    @test nrows(new.body) == 5 && operands(new.body, 4)[2] === rowval(1)
end

@testset "callbacks and callees" begin
    text = """
        func(%x::Int) {
          block ^B {
            %a = call abs(%x)::Int
            call sin(%a)
            exit ^B (%a)
          }
          out %r::Int
          return %r
        }"""
    ir = parse_ir(text)
    a = row(ir, K_CALL)
    with(f) = (p = Plan(ir); callback!(p, a); applied(f, p)[1])
    @test difference(with((w, i) -> copyrow!(w)), ir) === nothing
    new = with((w, i) -> replacewith!(w, emit!(w.b, K_CALL, literalval!(w.b, -), w[operand(ir.body, i, 2)]; type=Int)))
    @test interpret(new, Any[4]).value == -4
    new = with((w, i) -> (emit!(w.b, K_CALL, literalval!(w.b, error); type=Union{}); cut!(w)))
    @test nrows(new.body) == 5 && kind(new.body, 5) === K_UNREACHABLE

    x = rowval(1)
    splice(text; kw...) = with() do w, i
        v = splicebody!(w, parse_ir(text), [w[x]]; type=Int, loc=(Int32(7), Int32(8), Int32(9)), kw...)
        v === NOVALUE || replacewith!(w, v)
    end
    # one return at the end: nothing around it
    new = splice("func(%y::Int) {\n %z = call *(%y, 3)::Int\n return %z\n}")
    @test nrows(new.body) == nrows(ir.body) && interpret(new, Any[4]).value == 12
    @test location(new.body, 3)[1:2] == (7, 8)
    # several
    callee = """
        func(%y::Int) {
          loop ^L (%y) {
            param %i::Int
            %c = call <(%i, 100)::Bool
            if %c {
              exit
            } else {
              return %i
            }
            %d = call ===(%i, 7)::Bool
            if %d {
              return -1
            } else {
              exit
            }
            %n = call *(%i, 2)::Int
            continue (%n)
          }
          unreachable
        }"""
    new = splice(callee)
    @test [interpret(new, Any[k]).value for k in (3, 7, 200)] == [192, -1, 200]
    @test kind(new.body, 3) === K_BLOCK
    # none
    new = splice("func(%y::Int) {\n call error(\"no\")::Union{}\n unreachable\n}")
    @test nrows(new.body) == 5 && interpret(new, Any[1]).kind === :threw
    # static parameters and what else depends on the call
    seen = Kind[]
    context = (w, i) -> begin
        push!(seen, kind(w.old.body, i))
        kind(w.old.body, i) === K_SPARAM ? replacewith!(w, literalval!(w.b, 1000)) : copyrow!(w)
    end
    b = Builder()
    y = emit!(b, K_PARAM; type=Int)
    s = emit!(b, K_SPARAM; aux=2)
    c = emit!(b, K_BOUNDSCHECK; aux=1, type=Bool)
    emit!(b, K_RETURN, emit!(b, K_CALL, literalval!(b, +), y, s, sparamval(1), c; type=Int))
    generic = finish!(b)
    new = with() do w, i
        replacewith!(w, splicebody!(w, generic, [w[x]]; sparams=[literalval!(w.b, 100)], context))
    end
    @test interpret(new, Any[1]).value == 1102 && seen == [K_SPARAM, K_BOUNDSCHECK]
    # several callees behind tests, all of whose returns leave one `block`; the walk over the callee is used again
    new = with() do w, i
        b = w.b
        S, rs = operation!(b, K_BLOCK, 1)
        open!(b, only(rs))
        for (n, text) in ((1, callee), (2, "func(%y::Int) {\n return 5\n}"), (3, "func(%y::Int) {\n call error(1)\n unreachable\n}"))
            t = emit!(b, K_CALL, literalval!(b, ===), w[x], literalval!(b, n); type=Bool)
            Y, (yes, no) = operation!(b, K_IF, 2)
            operand!(b, t)
            open!(b, yes)
            @test splicebody!(w, parse_ir(text), [w[x]]; target=S) === (n == 3 ? NOVALUE : UNDEF)
            close!(b)
            open!(b, no)
            emit!(b, K_EXIT; aux=Y)
            close!(b)
        end
        emit!(b, K_EXIT, literalval!(b, 0); aux=S)
        close!(b)
        replacewith!(w, emit!(b, K_OUT; type=Int))
    end
    @test [interpret(new, Any[k]).value for k in (1, 2, 4)] == [128, 5, 0] && interpret(new, Any[3]).kind === :threw
    # a `return` of an operation of a package is not one of the callee; three regions, after a callee with two
    package = body() do b, c, n
        op!(b, K_IF, (c,), (X, _) -> emit!(b, K_RETURN, n), (X, _) -> emit!(b, K_EXIT; aux=X))
        op!(b, K_EXTOP, (n,), (X, _) -> emit!(b, K_RETURN, literalval!(b, 5)); aux=literal!(b, Descriptor(:later)))
        emit!(b, K_OUT)
        emit!(b, K_RETURN, literalval!(b, 0))
    end
    threeheaders = body() do b, c, n
        L = op!(b, K_ANYLOOP, (), (L, rs) -> emit!(b, K_CONTINUE; aux=rs[2]), (L, rs) -> emit!(b, K_CONTINUE; aux=rs[3]), (L, rs) -> emit!(b, K_EXIT, n; aux=L))
        emit!(b, K_RETURN, emit!(b, K_OUT; type=Int))
    end
    new = with() do w, i
        v = splicebody!(w, package, [literalval!(w.b, true), w[x]])
        replacewith!(w, splicebody!(w, threeheaders, [literalval!(w.b, true), v]))
    end
    @test auxvalue(new.body, row(new, K_EXTOP)) === Descriptor(:later)
    @test_throws AssertionError drop!(Plan(package), row(package, K_OUT))
    @test count(s -> s.kind === K_RETURN, new.body.stmts) == 2 && count(s -> s.kind === K_CONTINUE, new.body.stmts) == 2
    # a callback for an operation chooses a region
    ir2 = parse_ir("func(%c::Bool) {\n if ^X %c {\n exit ^X (1)\n } else {\n exit ^X (2)\n }\n out %r::Int\n return %r\n}")
    p = Plan(ir2)
    callback!(p, 2)
    new, _ = applied((w, i) -> putregion!(w, 2), p)
    @test nrows(new.body) == 2 && interpret(new, Any[true]).value == 2
    p = Plan(ir2)
    callback!(p, 2)
    @test difference(applied(Returns(nothing), p)[1], ir2) === nothing
end

@testset "callees with plans of their own" begin
    # the callees one after the other, each with what a function writes into its plan
    function spliced(callees...; kws...)
        p = Plan(parse_ir("func(%x::Int) {\n %a = call abs(%x)::Int\n return %a\n}"))
        callback!(p, 2)
        new, _ = applied(p) do w, i
            v = w[rowval(1)]
            for (text, change!) in callees
                q = Plan(parse_ir(text))
                change!(q)
                v = splicebody!(w, q.ir, [v]; type=Int, q.action, kws...)
                v === NOVALUE && return
            end
            replacewith!(w, v)
        end
        return new
    end
    first!(p) = putregion!(p, row(p, K_IF), 1)
    second!(p) = putregion!(p, row(p, K_IF), 2)
    # The second arm that stays has two exits, not one as in the callee before.
    one = """
        func(%x::Int) {
          %c = call <(%x, 3)::Bool
          if ^A %c {
            exit ^A (%x)
          } else {
            exit ^A (2)
          }
          out %o::Int
          return %o
        }"""
    two = """
        func(%x::Int) {
          %c = call <(%x, 3)::Bool
          if ^A %c {
            if ^B %c {
              exit ^A (%x)
            } else {
              exit ^B
            }
            exit ^A (5)
          } else {
            exit ^A (2)
          }
          out %o::Int
          return %o
        }"""
    new = spliced((one, first!), (two, first!))
    @test [interpret(new, Any[x]).value for x in (1, 7)] == [1, 5]
    # Without its handler a `try` has no state, whatever was in the callee before.
    handler = """
        func(%x::Int) {
          try ^T (undef, %x) {
            %a = call +(%x, 1)::Int
            stash ^T (1: %a)
            exit ^T (%a)
          } catch {
            param %e, %s::Int
            exit ^T (%s)
          }
          out %o::Int
          return %o
        }"""
    new = spliced((two, Returns(nothing)), (handler, p -> drophandler!(p, row(p, K_TRY))))
    @test isempty([i for i in 1:nrows(new.body) if kind(new.body, i) === K_STASH]) && interpret(new, Any[1]).value == 2
    # The only `return` goes with an arm, or is behind a call that never returns.
    arm = """
        func(%x::Int) {
          %c = call <(%x, 3)::Bool
          if ^A %c {
            return %x
          } else {
            exit ^A
          }
          call error(1)::Union{}
          unreachable
        }"""
    behind = "func(%x::Int) {\n call error(1)::Union{}\n block ^B {\n return %x\n }\n unreachable\n}"
    for callee in ((arm, second!), (behind, p -> cutafter!(p, 2)))
        new = spliced(callee)
        @test kind(new.body, nrows(new.body)) === K_UNREACHABLE && interpret(new, Any[1]).kind === :threw
    end
    # What a row means that control does not get past depends on the call, too.
    context(w, i) = replacewith!(w, emit!(w.b, K_CALL, literalval!(w.b, error), literalval!(w.b, "no")))
    new = spliced(("func(%x::Int) {\n %p = sparam 1\n return %x\n}", p -> cutafter!(p, 2)); context)
    @test [kind(new.body, i) for i in 1:nrows(new.body)] == [K_PARAM, K_CALL, K_UNREACHABLE]
end

@testset "unordered regions" begin
    text = """
        func(%x::Int) unordered {
          %a = call +(%o, 1)::Int
          block ^B unordered {
            %u = call *(%v, 2)::Int
            %v = call -(%x, %w)::Int
            exit ^B (%u)
          }
          out %o::Int
          %w = refine %x::Int
          return %a
        }"""
    # `%a` uses a later row, so do the rows in the block, and its rows go into a region with the same mark
    @test gives(text, """
        func(%x::Int) unordered {
          %a = call +(%u, 1)::Int
          %u = call *(%v, 2)::Int
          %v = call -(%x, %x)::Int
          return %a
        }""") do p
        putregion!(p, row(p, K_BLOCK), 1)
        forward!(p, row(p, K_REFINE), rowval(1))
        drop!(p, row(p, K_REFINE))
    end
    # with another mark it stays
    ir = parse_ir(replace(text, "block ^B unordered" => "block ^B", "%v, 2" => "%x, 2"))
    p = Plan(ir)
    putregion!(p, row(p, K_BLOCK), 1)
    @test kind(applied(p)[1].body, 3) === K_BLOCK
    # nothing is left of `%o` but itself
    @test gives(p -> putregion!(p, row(p, K_BLOCK), 1), """
        func() unordered {
          block ^B unordered {
            exit ^B (%o)
          }
          out %o::Int
          return %o
        }""", """
        func() unordered {
          %o = refine %o::Int [flag=0x478]
          return %o
        }""")
    # nothing is cut
    ir = parse_ir("func(%x) unordered {\n %a = call error(%x)\n call println(%b)\n %b = call sin(%x)\n return %b\n}")
    p = Plan(ir)
    callback!(p, 2)
    new, _ = applied((w, i) -> (copyrow!(w); cut!(w)), p)
    @test difference(new, ir) === nothing
    p = Plan(ir)
    drop!(p, 4)
    @test_throws Exception rebuild(p)
end

@testset "extra columns" begin
    clock = Column(:clock, 0; derive = v -> v isa Operand ? v : -v, canreplace = (old, new) -> old === new,
        remap = (v, f) -> v isa Operand ? f(v) : v)
    text = """
        func(%x::Int) {
          %a = call +(%x, 1)::Int
          block ^B {
            %b = call *(%a, 2)::Int
            exit ^B (%b)
          }
          out %o::Int
          %c = refine %o::Int
          return %c
        }"""
    function clocked(values...)
        ir = parse_ir(text)
        c = addcolumn!(ir, clock)
        foreach(((i, v),) -> c.values[i] = v, values)
        return ir
    end
    clocks(ir) = ir.columns[1].values
    # new rows get what `derive` makes of the row in whose place they stand; values that name rows follow them
    ir = clocked(2 => 5, 4 => rowval(2), 7 => rowval(4))
    p = Plan(ir)
    insertrow!(p, 2, K_CALL, (literalval!(p, sin), rowval(1)))
    insertrow!(p, 7, K_CALL, (literalval!(p, sin), rowval(1)))
    new, _ = applied(p)
    @test clocks(new) == [0, -5, 5, 0, rowval(3), 0, 0, rowval(5), rowval(5), 0]
    # a use is moved only if the column allows it
    p = Plan(ir)
    @test !forward!(p, 7, rowval(6)) && forward!(p, 7, literalval!(p, 1))
    # nor do rows leave an operation with another value
    p = Plan(ir)
    putregion!(p, 3, 1)
    @test kind(applied(p)[1].body, 3) === K_BLOCK
    p = Plan(clocked(4 => 3, 3 => 3))
    putregion!(p, 3, 1)
    drop!(p, 7)
    @test forward!(p, 7, rowval(6))
    new, _ = applied(p)
    @test nrows(new.body) == 4 && clocks(new) == [0, 0, 3, 0]
    # a value that names a row that is gone
    ir = clocked(2 => rowval(7))
    p = Plan(ir)
    forward!(p, 7, literalval!(p, 1))
    drop!(p, 7)
    new, map = applied(p)
    @test literal(new.body, clocks(new)[2]) === 1 && literal(new.body, map[7]) === 1
end

# Random plans that leave the meaning as it is.

"A body that does what the call in row `i` does, in some more complicated way, and what it is to be given for its parameters."
function randomcallee(rng::Xoshiro, ir::IR, i::Int)
    b = Builder()
    literal!(b, :unused)
    xs = [emit!(b, K_PARAM; type = isrow(x) ? rowtype(ir, rowof(x)) : Any) for x in operands(ir.body, i)]
    T = rowtype(ir, i)
    docall() = emit!(b, K_CALL, xs...; type=T, flag=rowflag(ir, i))
    lit(x) = literalval!(b, x)
    how = rand(rng, 1:4)
    if how == 1
        x = docall()
        emit!(b, T === Union{} ? K_UNREACHABLE : K_RETURN, (T === Union{} ? () : (x,))...)
    elseif how == 2 # in one of two arms, from inside a `try`
        c = emit!(b, K_CALL, lit(===), lit(1), lit(rand(rng, 1:2)); type=Bool)
        op!(b, K_IF, (c,), (X, _) -> emit!(b, K_RETURN, docall()), (X, _) -> emit!(b, K_EXIT; aux=X))
        op!(b, K_TRY, (UNDEF, lit(3)), (X, _) -> emit!(b, K_EXIT; aux=X),
            (X, _) -> (emit!(b, K_PARAM); emit!(b, K_RETURN, emit!(b, K_PARAM; type=Int))))
        emit!(b, K_RETURN, docall())
    elseif how == 3 # after a loop that runs three times
        op!(b, K_ANYLOOP, (lit(3),), function (L, rs)
            n = emit!(b, K_PARAM; type=Int)
            c = emit!(b, K_CALL, lit(===), n, lit(0); type=Bool)
            op!(b, K_IF, (c,), (X, _) -> emit!(b, K_RETURN, docall()), (X, _) -> emit!(b, K_EXIT; aux=X))
            emit!(b, K_CONTINUE, emit!(b, K_CALL, lit(-), n, lit(1); type=Int); aux=first(rs))
        end)
        emit!(b, K_UNREACHABLE)
    else # through an `out`
        op!(b, K_BLOCK, (), (X, _) -> emit!(b, K_EXIT, docall(); aux=X))
        emit!(b, K_RETURN, emit!(b, K_OUT; type=T))
    end
    return finish!(b)
end

"Change as much as can be changed. `ir` gets other operands, so it is a copy."
function harmless!(rng::Xoshiro, ir::IR)
    chance(x) = rand(rng) < x
    b = ir.body
    p = Plan(ir; le = (S, T) -> Compiler.:⊑(Compiler.SimpleInferenceLattice.instance, S, T))
    n = nrows(b)
    continued = Set(targetregion(b, i) for i in 1:n if kind(b, i) === K_CONTINUE)
    copies = Dict{Int,Operand}() # `param` or `out` row => the new column that takes its place
    counts = Dict{Symbol,Int}()
    done!(what) = (counts[what] = get(counts, what, 0) + 1; true)
    # columns of joins change places
    for X in 1:n
        k = kind(b, X)
        isoperation(k) || continue
        joins = Any[(outjoin(p, X), outs(b, X))]
        k === K_ANYLOOP && append!(joins, [(paramjoin(p, r), params(b, r)) for r in regions(b, X)])
        k === K_TRY && length(regions(b, X)) == 2 && push!(joins, (r = last(regions(b, X)); (paramjoin(p, r), params(b, r)[2:end])))
        for (j, columns) in joins, d in columns
            chance(0.3) || continue
            c = joincolumn!(p, j, rowtype(ir, d))
            for q in 1:nfeeders(p, j)
                f = feed(b, feeder(p, j, q))
                setfeed!(p, c, q, value(b, f, d - f.base))
            end
            forward!(p, d, c) || error("not forwarded")
            drop!(p, d)
            copies[d] = c
            done!(:column)
        end
        chance(0.6) && if k === K_BLOCK || k === K_TRY && length(regions(b, X)) == 1 && operand(b, X, 1) === UNDEF ||
                k === K_ANYLOOP && isdisjoint(continued, regions(b, X))
            putregion!(p, X, 1)
            done!(:region)
        end
    end
    for i in 1:n
        k = kind(b, i)
        ordered = !isunordered(b, regionof(b, i))
        if k === K_STASH && (chance(0.5) || any(d -> haskey(copies, d), (binder(b, f, q) for f in (feed(b, i),) for q in 1:f.count)))
            # an old one says nothing of a new column
            T = target(b, i)
            pairs = Operand[]
            f = feed(b, i)
            for q in shuffle(rng, 1:f.count)
                d = binder(b, f, q)
                push!(pairs, get(copies, d, rowval(d)), value(b, f, q))
            end
            insertstash!(p, i, T, pairs...)
            drop!(p, i)
            done!(:stash)
        elseif k === K_CALL && chance(0.3)
            # another row makes one of the operands
            q = rand(rng, 1:noperands(b, i))
            x = operand(b, i, q)
            T = isrow(x) ? rowtype(ir, rowof(x)) : Any
            y = chance(0.5) ? insertrow!(p, i, K_REFINE, (x,), T, UnifiedIR.FLAGS_VALUE) :
                insertrow!(p, i, K_CALL, (literalval!(p, identity), x), T, UnifiedIR.FLAGS_VALUE)
            if chance(0.5) && isrow(x)
                # An inserted row is replaced again.
                z = insertrow!(p, i, K_REFINE, (y,), T, UnifiedIR.FLAGS_VALUE)
                forward!(p, rowof(z), y) && drop!(p, rowof(z))
                y = z
            end
            setoperand!(ir, i, q, y)
            kind(p, rowof(y)) === K_CALL && chance(0.5) && (callback!(p, rowof(y)); done!(:insertedcallback))
            done!(:insert)
        elseif k === K_CALL && chance(0.4)
            callback!(p, i)
            done!(:callback)
        elseif k === K_REFINE && forward!(p, i, operand(b, i, 1))
            drop!(p, i)
        end
    end
    f = function (w, i)
        x = rand(rng)
        if x < 0.3 || isunordered(w.b)
            copyrow!(w)
        elseif x < 0.5
            replacewith!(w, emit!(w.b, K_CALL, (w[y] for y in operands(p, i))...; type=rowtype(p, i), flag=rowflag(p, i)))
        elseif isadded(p, i)
            # `identity`
            callee = parse_ir("func(%f, %x) {\n return %x\n}")
            replacewith!(w, splicebody!(w, callee, Operand[w[y] for y in operands(p, i)]))
        else
            v = splicebody!(w, randomcallee(rng, ir, i), Operand[w[y] for y in operands(b, i)]; type=rowtype(ir, i))
            v === NOVALUE || replacewith!(w, v)
            done!(v === NOVALUE ? :noreturn : :callee)
        end
    end
    return p, f, counts
end
sorted(out::Outcome) = sort!(map(string, out.events))

@testset "a region whose own exit is gone" begin
    # The one `exit` that is left stands deeper: the `block` must not dissolve.
    inner = "if %c {\n return 1\n} else {\n exit ^A\n}\nunreachable\n"
    before = "func(%f, %c::Bool) {\nblock ^A {\nblock ^B {\nif true {\n$inner} else {\n exit\n}\nexit ^B\n}\nexit ^A\n}\nreturn 2\n}"
    after = "func(%f, %c::Bool) {\nblock ^A {\nblock ^B {\n$inner}\nunreachable::Union{} [flag=0x478]\n}\nreturn 2\n}"
    @test gives(before, after) do p
        cutafter!(p, row(p, K_BLOCK, 2))
        putregion!(p, row(p, K_IF), 1)
        putregion!(p, row(p, K_BLOCK), 1)
    end
end

@testset "what the extra columns name" begin
    clock(uses) = Column(:clock, nothing; remap=(v, f) -> v === nothing ? nothing : map(f, v), derive=identity, uses)
    for uses in (true, false)
        ir = parse_ir("func(%f, %x::Int) {\n%a = call identity(%x)::Int\nreturn %a\n}"; columns=[clock(uses)])
        ir.columns[1].values[3] = (rowval(2), rowval(1))
        p = Plan(ir)
        d = rowof(insertrow!(p, 3, K_REFINE, (rowval(2),), Int))
        found = Operand[]
        columnuses(x -> push!(found, x), p, 4)
        @test isempty(found)
        columnuses(x -> push!(found, x), p, 3)
        columnuses(x -> push!(found, x), p, d)
        @test found == (uses ? [rowval(2), rowval(1), rowval(2), rowval(1)] : [])
    end
end

@testset "random plans keep the meaning" begin
    total = Dict{Symbol,Int}()
    nclean = 0
    for seed in 1:600
        rng = Xoshiro(seed)
        marks = seed % 3 == 0
        old = randomprogram(rng, rand(rng, 5:60); marks, self=true)
        args = Any[nothing, rand(rng, 0:9), rand(rng, 0:9)]
        out = interpret(old, args)
        p, f, counts = harmless!(rng, copy(old))
        new, _ = applied(f, p)
        mergewith!(+, total, counts)
        isempty(verify(new)) || (println("seed ", seed); break)
        now = interpret(new, args)
        if !marks
            d = difference(out, now)
            @test d === nothing
            d === nothing || (println("seed ", seed, ": ", d); break)
            if seed % 4 == 0
                g = compile(new)
                @test difference(out, outcome(() -> g(args[2], args[3]))) === nothing
            end
        elseif out.kind === :returned && !any(e -> any(x -> x isa Exception, e), out.events)
            nclean += 1
            @test now.kind === :returned && samevalue(out.value, now.value) && sorted(out) == sorted(now)
        end
    end
    @test nclean > 100
    @test all(k -> get(total, k, 0) > 100, (:column, :region, :stash, :insert, :insertedcallback, :callback, :callee)) && total[:noreturn] > 0
end

"Any plan that a pass may write for a random body, whatever it means then."
function anyplan(rng::Xoshiro, ir::IR)
    chance(x) = rand(rng) < x
    b = ir.body
    p = Plan(ir)
    n = nrows(b)
    continued = Set(targetregion(b, i) for i in 1:n if kind(b, i) === K_CONTINUE)
    istoken(d) = kind(b, d) === K_GC_PRESERVE_BEGIN || kind(b, d) === K_OUT && rowtype(ir, d) === Any
    for i in 1:n
        k = kind(b, i)
        if isoperation(k)
            x = rand(rng)
            if x < 0.15 && !any(istoken, outs(b, i))
                foreach(o -> forward!(p, o, literalval!(p, 1)), outs(b, i))
                drop!(p, i)
            elseif x < 0.5 && k !== K_EXTOP && !(k === K_ANYLOOP && any(in(continued), regions(b, i)))
                putregion!(p, i, k === K_IF ? rand(rng, 1:2) : 1)
            elseif x < 0.7 && k === K_TRY
                drophandler!(p, i)
            elseif k === K_IF && x < 0.8
                callback!(p, i)
            end
            if k !== K_EXTOP && chance(0.3)
                c = joincolumn!(p, outjoin(p, i), Int8)
                foreach(q -> chance(0.5) && setfeed!(p, c, q, literalval!(p, q)), 1:nfeeders(p, outjoin(p, i)))
            end
            if chance(0.2)
                x = insertrow!(p, i, K_CALL, (literalval!(p, sin), literalval!(p, 1)))
                chance(0.5) && callback!(p, rowof(x))
            end
        elseif isbinder(k)
            supplied = k === K_PARAM && i - first(params(b, regionof(b, i))) < nsupplied(b, regionof(b, i))
            supplied || istoken(i) || k === K_OUT && kind(b, outowner(b, i)) === K_EXTOP || !chance(0.3) ||
                (forward!(p, i, literalval!(p, 2)); drop!(p, i))
        elseif hasvalue(k) && !istoken(i) && chance(0.2)
            x = noperands(b, i) > 0 ? operand(b, i, rand(rng, 1:noperands(b, i))) : literalval!(p, 4)
            forward!(p, i, x) && chance(0.5) && drop!(p, i)
        elseif !isterminator(k) && k !== K_STASH && chance(0.1) && k !== K_GC_PRESERVE_BEGIN
            callback!(p, i)
        elseif !isterminator(k) && k !== K_STASH && !isdropped(p, i) && chance(0.03)
            cutafter!(p, i)
        end
    end
    return p
end

@testset "random plans give valid bodies" begin
    nsmaller = 0
    for seed in 1:1500
        rng = Xoshiro(seed)
        ir = randombody(rng, rand(rng, 3:30); marks=isodd(seed))
        p = anyplan(rng, ir)
        new, map = applied(p) do w, i
            isoperation(kind(p, i)) ? putregion!(w, rand(rng, 1:2)) : (copyrow!(w); rand(rng) < 0.1 && cut!(w))
        end
        nsmaller += nrows(new.body) < nrows(ir.body)
        isempty(verify(new)) || (println("seed ", seed, "\n", shown(ir), shown(new)); break)
        # A row for which the plan says nothing is copied, unless it cannot be reached.
        @test all(1:nrows(ir.body)) do i
            (action(p, i) !== 0x00 || resolve(p, rowval(i)) !== rowval(i)) && return true
            k = kind(ir.body, i)
            j = isempty(map) ? rowval(i) : map[i]
            return j === NOVALUE || isbinder(k) || isrow(j) && kind(new.body, rowof(j)) === k
        end
    end
    @test nsmaller > 500
end

@testset "rows of both sorts" begin
    text = """
        func(%f, %x::Int) {
          %a = call sin(%x)::Float64
          block ^X {
            %b = call cos(%x)::Float64
            exit ^X (%b)
          }
          out %o::Float64
          return %o
        }"""
    ir = parse_ir(text)
    b = ir.body
    p = Plan(ir)
    n = insertrow!(p, 4, K_CALL, (literalval!(p, tan), rowval(2)), Float64, 0x00000008)
    for d in (3, rowof(n))
        @test isadded(p, d) == (d != 3) && kind(p, d) === K_CALL && rowtype(p, d) === Float64 && operand(p, d, 2) === rowval(2)
        settype!(p, d, Any); setflag!(p, d, 0x00000010); setinfo!(p, d, :info)
        setoperand!(p, d, 2, literalval!(p, 5))
        @test rowtype(p, d) === Any && rowflag(p, d) === 0x00000010 && rowinfo(p, d) === :info
        @test literal(p, operand(p, d, 2)) === 5
        @test_throws BoundsError setoperand!(p, d, 3, UNDEF)
        replacerow!(p, d, K_GETGLOBAL, (), literal!(p, GlobalRef(Base, :pi)))
        @test kind(p, d) === K_GETGLOBAL && noperands(p, d) == 0 && auxvalue(p, d) == GlobalRef(Base, :pi) && rowtype(p, d) === Any
    end
    @test binderjoin(p, 7) == (outjoin(p, 4), 1) && binderjoin(p, 2) == (0, 0)
    @test columnfeed(p, 7, 1) === rowval(5)
    c = joincolumn!(p, outjoin(p, 4), Int)
    setfeed!(p, c, 1, literalval!(p, 9))
    setfeed!(p, rowval(7), 1, n)
    @test binderjoin(p, rowof(c)) == (outjoin(p, 4), 0) && literal(p, columnfeed(p, rowof(c), 1)) === 9 && columnfeed(p, 7, 1) === n
    @test forward!(p, rowof(n), rowval(3)) && columnfeed(p, 7, 1) === rowval(3)
    # what is visible where
    p = Plan(parse_ir(text))
    n = insertrow!(p, 5, K_CALL, (literalval!(p, tan), rowval(2)), Float64)
    c = joincolumn!(p, outjoin(p, 4), Int)
    see(x) = [i for i in 1:8 if isvisible(p, x, i)]
    @test see(rowval(3)) == 4:8 && see(rowval(5)) == [6] && see(rowval(7)) == [8] && see(n) == [5, 6] && see(c) == [7, 8]
    @test see(literalval!(p, 1)) == 1:8 && isempty(see(UNDEF))
    # behind a row, an operation, an `out` row, a parameter
    @test gives("func(%f, %x) {\n %a = call sin(%x)\n block ^X {\n  exit ^X (%a)\n }\n out %o\n return %o\n}", """
        func(%f, %x) {
          call println(2)
          %a = call sin(%x)
          call println(3)
          block ^X {
            exit ^X (%a)
          }
          out %o
          call println(4)
          call println(6)
          return %o
        }""") do p
        foreach(i -> insertafter!(p, i, K_CALL, (literalval!(p, println), literalval!(p, i))), (2, 3, 4, 6))
    end
    # inside an unordered region a new row takes the clock of the row that it belongs to
    ir = parse_ir("func unordered {\n param %x\n %a = call sin(%x)\n %b = call cos(%a)\n return %b\n}")
    clock = addcolumn!(ir, Column(:clock, 0; derive=identity))
    clock.values[2] = 7
    p = Plan(ir)
    insertafter!(p, 2, K_CALL, (literalval!(p, println), rowval(2)))
    @test sort(ir.columns[1].values) == [0, 0, 0, 7] && sort(applied(p)[1].columns[1].values) == [0, 0, 0, 7, 7]
end

@testset "where control ends" begin
    text = """
        func(%f, %c::Bool) {
          if ^X %c {
            %a = call error(1)::Union{}
            exit ^X (%a)
          } else {
            %b = call sin(2)
            exit ^X (%b)
          }
          out %o
          return %o
        }"""
    # in one arm: the join has one source left
    @test gives(p -> cutafter!(p, 4), text, """
        func(%f, %c::Bool) {
          if ^X %c {
            %a = call error(1)::Union{}
            unreachable::Union{} [flag=0x478]
          } else {
            %b = call sin(2)
            exit ^X (%b)
          }
          out %o
          return %o
        }""")
    # in both: what is behind the operation goes too, whether or not the plan says so
    after = """
        func(%f, %c::Bool) {
          if ^X %c {
            %a = call error(1)::Union{}
            unreachable::Union{} [flag=0x478]
          } else {
            %b = call sin(2)
            unreachable::Union{} [flag=0x478]
          }
          unreachable::Union{} [flag=0x478]
        }"""
    @test gives(p -> (cutafter!(p, 4); cutafter!(p, 6)), text, after)
    @test gives(p -> (cutafter!(p, 4); cutafter!(p, 6); cutafter!(p, 3); @test(isdropped(p, 9))), text, after)
    # an exit in dead rows does not count: the arm stands without a `block`
    @test gives("func(%f) {\n block ^X {\n  call error(1)\n  exit ^X\n }\n return 1\n}",
        "func(%f) {\n call error(1)\n unreachable::Union{} [flag=0x478]\n}") do p
        cutafter!(p, 3); putregion!(p, 2, 1)
    end
    # and so does the other one that is left: no `block` for it either
    @test gives("""
        func(%f, %c::Bool) {
          block ^X {
            if ^Y %c {
              call error(1)
              exit ^X
            } else {
              exit ^Y
            }
            call sin(2)
            exit ^X
          }
          return 1
        }""", """
        func(%f, %c::Bool) {
          if ^Y %c {
            call error(1)
            unreachable::Union{} [flag=0x478]
          } else {
            exit ^Y
          }
          call sin(2)
          return 1
        }""") do p
        cutafter!(p, 5); putregion!(p, 3, 1)
    end
    # a callback for a new row ends the region
    n = 0
    @test gives("func(%f) {\n %x = call sin(1)\n return %x\n}", "func(%f) {\n %x = call sin(1)\n call error(2)\n unreachable::Union{} [flag=0x478]\n}";
        f = (w, d) -> (n = d; copyrow!(w); cut!(w))) do p
        callback!(p, rowof(insertrow!(p, 3, K_CALL, (literalval!(p, error), literalval!(p, 2)))))
        insertrow!(p, 3, K_CALL, (literalval!(p, println),))
    end
    @test n == 4
    # so does one for an operation, which is not copied then
    @test gives(p -> callback!(p, 3), text, "func(%f, %c::Bool) {\n unreachable::Union{} [flag=0x478]\n}"; f = (w, i) -> cut!(w))
    # not in an unordered region
    ir = parse_ir("func unordered {\n param %x\n %a = call error(%x)\n return %x\n}")
    p = Plan(ir)
    cutafter!(p, 2)
    @test isempty(p)
end

@testset "a new column that nobody needs after all" begin
    text = """
        func(%f, %c::Bool) {
          if ^X %c {
            exit ^X (1)
          } else {
            exit ^X (2)
          }
          out %o
          return %o
        }"""
    @test gives(text, text) do p
        j, _ = binderjoin(p, 6)
        c = joincolumn!(p, j, Int)
        for q in 1:nfeeders(p, j)
            setfeed!(p, c, q, literalval!(p, q))
        end
        drop!(p, rowof(c))
    end
end

@testset "a row that learns more is marked" begin
    ir = parse_ir("func(%f, %x::Int) {\n %a = refine %x::Any\n %b = call sin(%a)\n %c = call cos(%x)\n return %b\n}")
    p = Plan(ir; le = <:)
    forward!(p, 3, rowval(2)); drop!(p, 3)
    new, _ = applied(p)
    @test [rowflag(new, i) & UnifiedIR.FLAG_REFINED != 0 for i in 3:4] == [true, false]
    p = Plan(ir; le = <:)
    settype!(ir, 3, Int)
    forward!(p, 3, rowval(2)); drop!(p, 3)
    @test rowflag(applied(p)[1], 3) == 0
    # a constant, be it a literal, a global or a static parameter, says more than any type but that of a constant
    for constant in (p -> literalval!(p, 1), p -> globalval!(p, GlobalRef(Core, :Int)), p -> sparamval(1)), T in (Int, Core.Const(1))
        ir = parse_ir("func(%f, %x::Int) {\n %a = refine %x\n %b = call sin(%a)\n return %b\n}")
        p = Plan(ir; le = <:)
        settype!(ir, 3, T)
        forward!(p, 3, constant(p)); drop!(p, 3)
        @test (rowflag(applied(p)[1], 3) & UnifiedIR.FLAG_REFINED != 0) == (T === Int)
    end
end

@testset "no recursion on the depth" begin
    n = 20_000
    b = Builder()
    x = emit!(b, K_PARAM; type=Int)
    rows = Int[]
    for _ in 1:n
        X, rs = operation!(b, K_BLOCK, 1)
        open!(b, only(rs))
        push!(rows, X)
    end
    for X in reverse(rows)
        emit!(b, K_EXIT, x; aux=X)
        close!(b)
        x = emit!(b, K_OUT; type=Int)
    end
    emit!(b, K_RETURN, x)
    ir = finish!(b)
    @test difference(applied(everything(ir))[1], ir) === nothing
    p = Plan(ir)
    foreach(X -> putregion!(p, X, 1), rows)
    @test nrows(applied(p)[1].body) == 2
end
