# This file is a part of Julia. License is MIT: https://julialang.org/license

# Mutable objects and finalizers.

include("passlib.jl")

using .Compiler: IR_FLAG_NOTHROW, effectflags, finalizers!, iscallto, mutable!
using .UnifiedIR: drop!, feeder, forward!, insertrow!, isactivation, isunordered, isvisible, joincolumn!, nfeeders, outjoin, setfeed!

"`mutable!`, with the flags that inference would give to the calls of builtins."
function objects!(p, state)
    for i in 1:nrows(p.ir.body)
        kind(p, i) in (K_CALL, K_NEW) && setflag!(p, i, rowflag(p, i) | effectflags(state.lattice, p, i))
    end
    mutable!(p, state)
end

const REF = Base.RefValue{Int}
"Some things that a pass knows nothing about."
mutable struct Three
    a::Int
    const c::Int
    b::Any
    Three(a, c) = new(a, c)
end
maybeint(x::Int) = (event(:maybeint, x); x % 4 == 0 ? "s$x" : x)
touch(o::Three) = (o.a += 1; o.b = o.a; event(:touch, o.a); o.a)
touch(o::Base.RefValue{Int}) = (o.x += 1; event(:touch, o.x); o.x)

"""
    withobjects(rng, ir; throws=false, nobjects, nuses) -> IR

A random program with more objects in it, which are read, written and tested anywhere where they can be seen, and behind the
operations that they leave by every way out. `throws`: some of the values do not fit into the fields.
"""
function withobjects(rng::Xoshiro, ir::IR; throws::Bool=false, nobjects::Int=rand(rng, 1:3), nuses::Int=rand(rng, 3:20))
    p = Plan(copy(ir))
    b = ir.body
    here = [i for i in 1:nrows(b) if !isbinder(kind(b, i))] # new rows can stand before these
    # what has a value for certain
    ints = Operand[rowval(i) for i in 2:nrows(b) if kind(b, i) === K_CALL && rowtype(ir, i) === Int || kind(b, i) === K_PARAM && regionof(b, i) == 1]
    call!(i, f, xs...; type=Int) = insertrow!(p, i, K_CALL, (literalval!(p, f), xs...), type)
    name!(s) = literalval!(p, s)
    value!(i) = (xs = filter(x -> isvisible(p, x, i), ints); isempty(xs) || rand(rng) < 0.3 ? literalval!(p, rand(rng, 1:9)) : rand(rng, xs))
    stored!(i) = throws && rand(rng) < 0.25 ? call!(i, maybeint, value!(i); type=Any) : value!(i)
    for _ in 1:nobjects
        i = rand(rng) < 0.5 ? rand(rng, here) : first(here)
        T = rand(rng, (Three, Three, Base.RefValue{Int}))
        o = insertrow!(p, i, K_NEW, (literalval!(p, T), stored!(i), (T === Three ? (stored!(i),) : ())...), T)
        names = [o]
        r = regionof(b, i)
        while r != 1 && rand(rng) < 0.8
            X = owner(b, r)
            isactivation(kind(b, X)) && break
            q = outjoin(p, X)
            nfeeders(p, q) > 0 && all(e -> isvisible(p, last(names), feeder(p, q, e)), 1:nfeeders(p, q)) || break
            c = joincolumn!(p, q, T)
            foreach(e -> setfeed!(p, c, e, last(names)), 1:nfeeders(p, q))
            push!(names, c)
            r = regionof(b, X)
        end
        visible(j) = filter(x -> isvisible(p, x, j), names)
        places = sort!(rand(rng, filter(j -> j >= i && !isempty(visible(j)), here), nuses))
        secret = rand(rng) < 0.85
        for j in places
            x = rand(rng, visible(j))
            rand(rng) < 0.2 && (x = insertrow!(p, j, K_REFINE, (x,), T))
            what = rand(rng)
            field = T === Three ? (rand(rng) < 0.5 ? :a : :b) : :x
            if what < 0.4
                call!(j, setfield!, x, name!(field), stored!(j); type=throws ? Any : Int)
            elseif what < 0.55
                push!(ints, call!(j, mix, call!(j, getfield, x, name!(field === :b ? :a : field)), value!(j)))
                call!(j, setfield!, x, name!(field), ints[end])
            elseif what < 0.6 && T === Three
                call!(j, event, call!(j, isdefined, x, name!(:b); type=Bool); type=Nothing)
            elseif what < 0.65 && !secret
                push!(ints, call!(j, touch, x))
            else
                rand(rng) < 0.1 && T === Three && (field = :c)
                y = call!(j, getfield, x, name!(field); type=field === :b ? Any : Int)
                field === :b || push!(ints, y)
                rand(rng) < 0.7 && call!(j, note, y)
            end
        end
    end
    return first(Compiler.UnifiedIR.rebuild(p))
end

"`mutable!` on random programs with many objects. Returns how many ran, in how many reads went, and how many reads of how many."
function objectruns(pass!, seeds; native::Int=4, size=5:60, throws::Bool=false)
    nrun = nchanged = before = after = 0
    for seed in seeds
        rng = Xoshiro(seed)
        ir = withobjects(rng, randomprogram(rng, rand(rng, size); self=true); throws)
        args = Any[nothing, rand(rng, 0:9), rand(rng, 0:9)]
        function wrong(ir)
            new = try
                runpass(pass!, ir)
            catch e
                return sprint(showerror, e)
            end
            # A write that only stays for its check has a flag that is not true for the interpreter.
            throws && foreach(i -> setflag!(new, i, rowflag(new, i) & ~Compiler.IR_FLAG_EFFECT_FREE), 1:nrows(new.body))
            return sameruns(ir, new, (args,); native=!throws && seed % native == 0)
        end
        d = wrong(ir)
        @test d === nothing
        if d !== nothing
            small = shrink(x -> (e = wrong(x); e !== nothing && !startswith(e, "the test")), ir)
            println("seed ", seed, ": ", wrong(small), "\n", shown(small), "\nbecomes\n", try shown(runpass(pass!, small)) catch; "nothing" end)
            break
        end
        m, n = countreads(ir), countreads(runpass(pass!, ir))
        nrun += 1
        nchanged += n < m
        before += m
        after += n
    end
    return (; run=nrun, changed=nchanged, before, after)
end

"""
    unorderedobjects(rng, ir) -> IR, or nothing

The same for a body with unordered regions: each object stands in one, and all that uses it in one ordered region below,
or it is only read, anywhere.
"""
function unorderedobjects(rng::Xoshiro, ir::IR)
    p = Plan(copy(ir))
    b = ir.body
    marked = filter(r -> isunordered(b, r), 1:nregions(b))
    isempty(marked) && return nothing
    call!(i, f, xs...; type=Int) = insertrow!(p, i, K_CALL, (literalval!(p, f), xs...), type)
    for _ in 1:3
        home = rand(rng, marked)
        inhome = [i for i in regionrows(b, home) if !isbinder(kind(b, i)) && Compiler.UnifiedIR.activation(b, i) == Compiler.UnifiedIR.activation(b, terminator(b, home))]
        o = insertrow!(p, rand(rng, filter(i -> regionof(b, i) == home, inhome)), K_NEW, (literalval!(p, REF), literalval!(p, rand(rng, 1:9))), REF)
        # an ordered region in it, and what is ordered with it
        below = unique!([regionof(b, i) for i in inhome if !isunordered(b, regionof(b, i))])
        writes = !isempty(below) && rand(rng) < 0.7
        places = inhome
        if writes
            top = rand(rng, below)
            function ordered(i)
                r = regionof(b, i)
                while r != top
                    (isunordered(b, r) || r == home) && return false
                    r = Compiler.UnifiedIR.parent(b, r)
                end
                return true
            end
            places = filter(ordered, inhome)
        end
        for j in sort!(rand(rng, places, rand(rng, 2:10)))
            if writes && rand(rng) < 0.5
                call!(j, setfield!, o, literalval!(p, :x), literalval!(p, rand(rng, 10:99)))
            else
                call!(j, note, call!(j, getfield, o, literalval!(p, :x)))
            end
        end
    end
    return first(Compiler.UnifiedIR.rebuild(p))
end
countreads(ir) = count(i -> kind(ir.body, i) === K_CALL && operand(ir.body, i, 1) |> x -> isliteral(x) && literal(ir.body, x) === getfield, 1:nrows(ir.body))
"The pass on such programs. Events may come in another order, and only runs without an exception count."
function unorderedruns(pass!, seeds)
    nrun = before = after = 0
    sorted(out) = sort!(map(string, out.events))
    for seed in seeds
        rng = Xoshiro(seed)
        ir = unorderedobjects(rng, randomprogram(rng, rand(rng, 10:60); marks=true, self=true))
        ir === nothing && continue
        args = Any[nothing, rand(rng, 0:9), rand(rng, 0:9)]
        out = interpret(ir, args)
        out.kind === :returned && !any(e -> any(x -> x isa Exception, e), out.events) || continue
        new = runpass(pass!, ir)
        now = interpret(new, args)
        ok = now.kind === :returned && samevalue(out.value, now.value) && sorted(out) == sorted(now)
        @test ok
        ok || (println("seed ", seed, "\n", shown(ir), "\nbecomes\n", shown(new)); break)
        nrun += 1
        before += countreads(ir)
        after += countreads(new)
    end
    return (; run=nrun, before, after)
end

mutable struct Atomic
    @atomic a::Int
end
const ANYREF = Base.RefValue{Any}
"`objects!` turns the one text into the other. Without `after`, it changes nothing."
objectsturn(before, after=before; kw...) = turns(objects!, before, after; kw...)
"The same behaviour for these arguments, and `reads` calls of `getfield` are left, `writes` of `setfield!`."
function left(before::String, reads::Int, writes::Int, arguments...; native::Bool=true, foreign=nothing)
    ir = parse_ir(before)
    new = runpass(objects!, ir)
    d = foreign === nothing ? sameruns(ir, new, arguments; native) : nothing
    calls(f) = count(d -> Compiler.iscallto(Plan(new), d, f), 1:nrows(new.body))
    ok = d === nothing && calls(getfield) == reads && calls(setfield!) == writes
    ok || println(shown(new), "\n", d)
    return ok
end

@testset "in a line" begin
    @test objectsturn("""
        func(%f, %x::Int, %y::Int) {
          %o = new REF(%x)::REF
          %a = call getfield(%o, :x)::Int
          %b = call setfield!(%o, :x, %y)::Int
          %p = refine %o::REF
          %c = call getfield(%p, 1, true)::Int
          %d = call isdefined(%o, :x)::Bool
          %e = call tuple(%a, %b, %c, %d)
          return %e
        }""", """
        func(%f, %x::Int, %y::Int) {
          %o = new REF(%x)::REF
          %p = refine %o::REF
          %e = call tuple(%x, %y, %y, true)
          return %e
        }"""; types=true)
    # the type of the read is not lost, and a write that may throw stays
    @test objectsturn("""
        func(%f, %x::Any) {
          %o = new ANYREF(%x)::ANYREF
          %a = call getfield(%o, :x)::Int
          return %a
        }""", """
        func(%f, %x::Any) {
          %o = new ANYREF(%x)::ANYREF
          %a = refine %x::Int
          return %a
        }"""; types=true)
    ir = runpass(objects!, parse_ir("""
        func(%f, %x::Any) {
          %o = new REF(1)::REF
          call setfield!(%o, :x, %x)::Int
          %a = call getfield(%o, :x)::Int
          return %a
        }"""))
    @test kind.((ir.body,), 3:6) == [K_NEW, K_CALL, K_REFINE, K_RETURN]
    @test rowflag(ir, 4) & (IR_FLAG_NOTHROW | Compiler.IR_FLAG_EFFECT_FREE) == Compiler.IR_FLAG_EFFECT_FREE
    # no other kinds of accesses
    line(row, T="REF", new="new REF(%x)") = "func(%f, %x::Int, %y::Any) {\n %o = $new::$T\n $row\n %r = call getfield(%o, 1)::Int\n return %r\n}"
    for row in ("call event(%o)", "%a = call getfield(%o, %y)", "call setfield!(%o, 2, 1)", "call setfield!(%o, :x, %y, %y)", "call getfield(%o, :x, :monotonic)",
                "%a = call isdefined(%o, :x, :acquire)", "%a = call isdefined(%o, :x, true)",
                "%a = call getfield(%o, :x, :not_atomic, %y)::Int", "%a = call getfield(%o, :x, :not_atomic, 1)::Int", "%a = call getfield(%o, :x, true, :not_atomic)::Int",
                "call swapfield!(%o, :x, 1)", "call setfield!(%o, :x, 1, :release)", "call typeassert(%o, Int)", "call setfield!(%y, :x, %o)")
        @test objectsturn(line(row))
    end
    @test objectsturn("func(%f) {\n %o = new ANYREF(1)::ANYREF\n call setfield!(%o, :x, %o)\n %r = call getfield(%o, :x)\n return %r\n}")
    @test objectsturn("func(%f) {\n %o = new REF(1)::REF\n return %o\n}")
    @test objectsturn(line("call setfield!(%o, :c, 3)", "Three", "new Three(%x, 2)")) # `const`
    @test objectsturn(line("nop", "Atomic", "new Atomic(%x)") |> t -> replace(t, "nop\n" => "\n"))
    @test objectsturn(line("%a = call setfield!(%o, :x, 5, :not_atomic)::Int"), "func(%f, %x::Int, %y::Any) {\n %o = new REF(%x)::REF\n return 5\n}")
    @test objectsturn(line("%a = call getfield(%o, :x, :not_atomic, true)::Int\n call event(%a)"), "func(%f, %x::Int, %y::Any) {\n %o = new REF(%x)::REF\n call event(%x)\n return %x\n}")
end

@testset "arms, loops and rounds" begin
    @test objectsturn("""
        func(%f, %c::Bool, %x::Int) {
          %o = new REF(1)::REF
          if ^X %c {
            call setfield!(%o, :x, %x)::Int
            exit ^X
          } else {
            %a = call getfield(%o, :x)::Int
            call note(%a)
            exit ^X
          }
          %r = call getfield(%o, :x)::Int
          return %r
        }""", """
        func(%f, %c::Bool, %x::Int) {
          %o = new REF(1)::REF
          if ^X %c {
            exit ^X (%x)
          } else {
            call note(1)
            exit ^X (1)
          }
          out %r::Int
          return %r
        }"""; types=true)
    # The read stands before the write, and sees that of the round before.
    @test objectsturn("""
        func(%f, %n::Int) {
          %o = new REF(0)::REF
          loop ^L (%n) {
            param %i::Int
            %a = call getfield(%o, :x)::Int
            %b = call mix(%a, %i)::Int
            call setfield!(%o, :x, %b)::Int
            %c = call test(%i)::Bool
            if ^X %c {
              exit ^L
            } else {
              exit ^X
            }
            %j = call -(%i, 1)::Int
            continue ^L (%j)
          }
          %r = call getfield(%o, :x)::Int
          return %r
        }""", """
        func(%f, %n::Int) {
          %o = new REF(0)::REF
          loop ^L (%n, 0) {
            param %i::Int, %a::Int
            %b = call mix(%a, %i)::Int
            %c = call test(%i)::Bool
            if ^X %c {
              exit ^L (%b)
            } else {
              exit ^X
            }
            %j = call -(%i, 1)::Int
            continue ^L (%j, %b)
          }
          out %r::Int
          return %r
        }"""; types=true)
    # an object for each round, which is not that of the round before
    each = """
        func(%f, %n::Int) {
          loop ^L (%n, 0) {
            param %i::Int, %s::Int
            %o = new REF(%s)::REF
            %a = call getfield(%o, :x)::Int
            call setfield!(%o, :x, %i)::Int
            %t = call mix(%a, %i)::Int
            %c = call >(%i, 0)::Bool
            if ^X %c {
              %j = call -(%i, 1)::Int
              continue ^L (%j, %t)
            } else {
              exit ^X
            }
            %r = call getfield(%o, :x)::Int
            %u = call mix(%r, %t)::Int
            return %u
          }
          unreachable
        }"""
    @test left(each, 0, 0, Any[nothing, 0], Any[nothing, 3])
    # only the inner loop writes, and the object lives through two regions of the outer one
    nested = """
        func(%f, %n::Int) {
          %o = new REF(5)::REF
          loop ^L (%n) {
            param %i::Int
            %a = call getfield(%o, :x)::Int
            call note(%a)
            continue ^L.2 (%i, 2)
          } also {
            param %k::Int, %m::Int
            loop ^M (%m) {
              param %q::Int
              %b = call getfield(%o, :x)::Int
              %d = call mix(%b, %q)::Int
              %c = call >(%q, 0)::Bool
              if ^X %c {
                call setfield!(%o, :x, %d)::Int
                %p = call -(%q, 1)::Int
                continue ^M (%p)
              } else {
                exit ^M
              }
              unreachable
            }
            %e = call >(%k, 0)::Bool
            if ^Y %e {
              %j = call -(%k, 1)::Int
              continue ^L (%j)
            } else {
              exit ^L
            }
            unreachable
          }
          %r = call getfield(%o, :x)::Int
          return %r
        }"""
    @test left(nested, 0, 0, Any[nothing, 0], Any[nothing, 2])
    # nothing writes in the loop: no column
    ir = runpass(objects!, parse_ir(replace(nested, "call setfield!(%o, :x, %d)::Int" => "call note(%d)")))
    @test length(params(ir.body, first(regions(ir.body, 4)))) == 1
    # a type that only some of the sources have
    ir = runpass(objects!, parse_ir("""
        func(%f, %c::Bool, %x::Int) {
          %o = new ANYREF(nothing)::ANYREF
          if ^X %c {
            call setfield!(%o, :x, %x)::Int
            exit ^X
          } else {
            exit ^X
          }
          %r = call getfield(%o, :x)::Any
          return %r
        }"""))
    @test only(rowtype(ir, i) for i in 1:nrows(ir.body) if kind(ir.body, i) === K_OUT) === Union{Nothing,Int}
end

@testset "what a handler sees" begin
    program(before, inbody, inhandler, end_) = """
        func(%f, %x::Int) {
          %o = new REF(1)::REF
          $before
          try ^T (undef) {
            $inbody
            %u = call mayfail(%x)::Int
            exit ^T (%u)
          } catch {
            param %e
            $inhandler
          }
          out %v::Int
          $end_
          return %v
        }"""
    write(x) = "call setfield!(%o, :x, $x)::Int"
    read = "%i = call getfield(%o, :x)::Int\n call note(%i)"
    after = "%a = call getfield(%o, :x)::Int\n call note(%a)"
    args = (Any[nothing, 3], Any[nothing, 4])
    @test left(program(write(2), replace(read, "%i" => "%g"), "$read\n exit (0)", after), 0, 0, args...)
    @test left(program("", write(2), "$read\n exit (0)", ""), 1, 1, args...)       # read in the handler
    @test left(program("", write(2), "exit (0)", after), 1, 1, args...)             # behind it
    @test left(program("", write(2), "return 0", after), 0, 0, args...)             # it does not get there
    @test left(program("", write(2), "$(write(3))\n exit (0)", after), 0, 0, args...) # and there it is written again
    @test left(program("", "", "$(write(3))\n $read\n exit (0)", after), 0, 0, args...)
    @test left(program("", "try ^S (undef) {\n $(write(2))\n call mayfail(%x)\n exit ^S\n } catch {\n param %d\n $(write(4))\n call mayfail(%x)\n exit ^S\n }",
        "$read\n exit (0)", ""), 1, 2, args...)
    # an object of the body itself
    @test left(replace(program("", "%o = new REF(%x)::REF\n $(write(7))\n $read", "exit (0)", ""), "%o = new REF(1)::REF\n" => ""), 0, 0, args...)
    # a loop in the handler goes round the `try`
    @test left("""
        func(%f, %n::Int) {
          %o = new REF(1)::REF
          loop ^L (%n) {
            param %i::Int
            %a = call getfield(%o, :x)::Int
            call note(%a)
            try ^T (undef) {
              call setfield!(%o, :x, %i)::Int
              call mayfail(%i)
              return %a
            } catch {
              param %e
              %j = call +(%i, 1)::Int
              continue ^L (%j)
            }
            unreachable
          }
          unreachable
        }""", 1, 1, Any[nothing, 0], Any[nothing, 1])
end

@testset "fields without a value" begin
    @test objectsturn("""
        func(%f, %x::Int) {
          %o = new Three(%x, 2)::Three
          %a = call isdefined(%o, :b)::Bool
          %c = call isdefined(%o, :c)::Bool
          call setfield!(%o, :b, %x)::Int
          %b = call isdefined(%o, :b)::Bool
          %r = call getfield(%o, :b)::Any
          %t = call tuple(%a, %b, %c, %r)
          return %t
        }""", """
        func(%f, %x::Int) {
          %o = new Three(%x, 2)::Three
          %a = call isdefined(%o, :b)::Bool
          call setfield!(%o, :b, %x)::Int
          %t = call tuple(%a, true, true, %x)
          return %t
        }""") # what is not known keeps all writes
    maybe(rows) = """
        func(%f, %n::Int, %c::Bool) {
          %o = new Three(7, 8)::Three
          loop ^L (%n) {
            param %i::Int
            if ^X %c {
              call setfield!(%o, :b, %i)::Int
              exit ^X
            } else {
              exit ^X
            }
            %d = call >(%i, 0)::Bool
            if ^Y %d {
              %j = call -(%i, 1)::Int
              continue ^L (%j)
            } else {
              exit ^L
            }
            unreachable
          }
          $rows
          return %r
        }"""
    args = (Any[nothing, 1, true], Any[nothing, 1, false])
    @test left(maybe("%r = call getfield(%o, :b)"), 1, 1, args...)
    @test left(maybe("%r = call isdefined(%o, :b)::Bool"), 0, 1, args...)
    @test left(maybe("%r = call getfield(%o, :a)::Int\n call note(%r)"), 0, 0, args...)
    # A handler, or what is behind it, need not know which value it is.
    caught(new, inhandler, end_) = """
        func(%f, %x::Int) {
          %o = $new
          try ^T (undef) {
            call setfield!(%o, :x, 2)::Int
            call mayfail(%x)
            call setfield!(%o, :x, %x)::Int
            exit ^T
          } catch {
            param %e
            $inhandler
            exit ^T
          }
          $end_
        }"""
    args = (Any[nothing, 3], Any[nothing, 4])
    @test left(caught("new REF(1)::REF", "%a = call isdefined(%o, :x)::Bool\n call note(%a)", "%r = call isdefined(%o, :x)::Bool\n return %r"), 0, 0, args...)
    @test left(caught("new ANYREF()::ANYREF", "", "%r = call isdefined(%o, :x)::Bool\n return %r"), 0, 2, args...)
    args = (Any[nothing, 1, true], Any[nothing, 1, false])
    @test left(replace(maybe("%r = call getfield(%o, :b)"), "exit ^X\n    }\n    %d" => "call setfield!(%o, :b, 5)::Int\n exit ^X\n }\n %d"), 0, 0, args...)
end

@testset "rows that nobody needs" begin
    # The value of a read decides nothing. It is there nevertheless, and `new` leaves the field undefined: who takes the
    # write away has to take the read away too.
    text(use) = """
        func(%f, %x::Int, %c::Bool) {
          %o = new Three(%x, 2)::Three
          %s = call setfield!(%o, :b, %x)::Int
          call event(%s)
          $use
          if ^X %i {
            exit ^X
          } else {
            exit ^X
          }
          return nothing
        }"""
    args = (Any[nothing, 3, true], Any[nothing, 3, false])
    @test left(text("%a = call getfield(%o, :b)::Any\n %i = call isa(%a, Int)::Bool"), 0, 0, args...)
    # The read cannot be followed to the object, so that has to keep its value.
    @test left(text("%q = call Core.ifelse(%c, %o, %o)::Three\n %a = call getfield(%q, :b)::Any\n %i = call isa(%a, Int)::Bool"), 1, 1, args...)
    # Rows that nobody names are no uses.
    @test left(text("%t = call tuple(%o, 1)\n %q = call tuple(%t)\n %b = call getfield(%o, :b)::Any\n %i = call ===(%x, 3)::Bool"), 0, 0, args...)
    # nor parameters of a loop that only the next round gets
    state(use) = """
        func(%f, %n::Int) {
          %o = new REF(%n)::REF
          loop ^L (%n, %o, 0) {
            param %i::Int, %q::REF, %s::Int
            %p = new REF(%i)::REF
            call setfield!(%p, :x, 3)::Int
            %a = call getfield(%p, :x)::Int
            %c = call >(%i, 0)::Bool
            if ^X %c {
              %j = call -(%i, 1)::Int
              continue ^L (%j, %p, %s)
            } else {
              exit ^L (%a)
            }
            unreachable
          }
          out %r::Int
          $use
          %b = call getfield(%o, :x)::Int
          %t = call tuple(%r, %b)
          return %t
        }"""
    @test left(state(""), 0, 0, Any[nothing, 2])
    ir = parse_ir(state(""))
    @test length(params(runpass(objects!, ir).body, 2)) == 1
    c = addcolumn!(ir, Column(:who, UNDEF; remap=(x, f) -> f(x), uses=true))
    c.values[9] = rowval(6) # the column names `%q`
    @test length(params(runpass(objects!, ir).body, 2)) == 2
    never = "func(%f, %c::Bool) {\n %o = new Three(1, 2)::Three\n call setfield!(%o, :a, 5)::Int\n %a = call getfield(%o, :b)::Any\n %r = call getfield(%o, :a)::Int\n return %r\n}"
    @test left(never, 2, 1, Any[nothing, true]) # this one throws
    ir = parse_ir(never)
    setflag!(ir, 5, Compiler.IR_FLAGS_REMOVABLE) # and this one, it is said, never does
    @test nrows(runpass(objects!, ir).body) == 4
end

const STRLEN = Expr(:foreigncall, :(tuple(:strlen)), Csize_t, Core.svec(Ptr{UInt8}), 0, :(:ccall))
@testset "a call keeps the object alive" begin
    text(before, xs, after="") = "func(%f, %p::Ptr{UInt8}, %x::Any, %y::String, %n::Int) {\n $before\n %r = foreigncall STRLEN (%p, $xs)::Csize_t\n $after\n return %r\n}"
    @test objectsturn(text("%o = new ANYREF(%x)::ANYREF\n call setfield!(%o, :x, %y)::String", "%o, %x"),
        text("%o = new ANYREF(%x)::ANYREF", "%x, %y"))
    # nothing to preserve: no value yet, or one that is not on the heap
    @test objectsturn(text("%o = new Three(%n, 1)::Three", "%o"), text("%o = new Three(%n, 1)::Three", "%x") |> t -> replace(t, "(%p, %x)" => "(%p)"))
    @test objectsturn(text("%o = new Three(%n, 1)::Three\n call setfield!(%o, :b, %n)::Int", "%o"), replace(text("%o = new Three(%n, 1)::Three", ""), "(%p, )" => "(%p)"))
    # the pointer that is passed is another use
    @test objectsturn("func(%f) {\n %o = new REF(1)::REF\n %r = foreigncall STRLEN (%o)::Csize_t\n %a = call getfield(%o, :x)::Int\n return %a\n}")
    # A test that is not answered needs the object itself.
    @test objectsturn(text("%o = new Three(%n, 1)::Three\n %a = call isdefined(%o, :b)::Bool\n call event(%a)\n call setfield!(%o, :b, %x)", "%o"))
end

@testset "who uses the object" begin
    # another activation runs any number of times
    @test objectsturn("""
        func(%f, %n::Int) {
          %o = new REF(1)::REF
          ext ^E :closure () {
            %a = call getfield(%o, :x)::Int
            call setfield!(%o, :x, 2)::Int
            return %a
          }
          out %c
          %r = call getfield(%o, :x)::Int
          return %r
        }""")
    through(use) = """
        func(%f, %c::Bool) {
          %o = new REF(1)::REF
          if ^X %c {
            exit ^X (%o)
          } else {
            exit ^X (nothing)
          }
          out %q::Union{Nothing,REF}
          $use
          %r = call getfield(%o, :x)::Int
          return %r
        }"""
    @test objectsturn(through("call event(%q)"))
    @test left(through(""), 0, 0; native=false) # nobody uses the `out`
    @test left(through("%b = call isa(%q, Int)::Bool\n if ^Y %b {\n exit ^Y\n } else {\n exit ^Y\n }"), 1, 0; native=false)
    # the next round has it
    @test left("""
        func(%f, %n::Int) {
          %o = new REF(1)::REF
          loop ^L (%n, %o) {
            param %i::Int, %q::REF
            %a = call getfield(%q, :x)::Int
            call note(%a)
            %c = call >(%i, 0)::Bool
            if ^X %c {
              exit ^X
            } else {
              exit ^L
            }
            %p = new REF(5)::REF
            call setfield!(%p, :x, %i)::Int
            %j = call -(%i, 1)::Int
            continue ^L (%j, %p)
          }
          return 0
        }""", 1, 1, Any[nothing, 2])
    # an extra column names it, and forbids that a value stands for another
    ir = parse_ir("func(%f, %x::Int) {\n %o = new REF(%x)::REF\n %p = call note(1)::Int\n %a = call getfield(%o, :x)::Int\n call setfield!(%o, :x, 2)::Int\n return %a\n}")
    named = copy(ir)
    c = addcolumn!(named, Column(:who, UNDEF; remap=(x, f) -> f(x), uses=true))
    c.values[4] = rowval(3)
    @test nrows(runpass(objects!, named).body) == nrows(ir.body)
    # or names what only the column needs
    named = parse_ir("func(%f, %x::Int) {\n %o = new REF(%x)::REF\n %t = call tuple(%o)\n %a = call getfield(%o, :x)::Int\n call setfield!(%o, :x, 2)::Int\n return %a\n}")
    @test nrows(runpass(objects!, named).body) == nrows(named.body) - 3
    c = addcolumn!(named, Column(:who, UNDEF; remap=(x, f) -> f(x), uses=true))
    c.values[5] = rowval(4)
    @test nrows(runpass(objects!, named).body) == nrows(named.body)
    colored = copy(ir)
    c = addcolumn!(colored, Column(:color, 0; canreplace=(old, new) -> old == new))
    c.values[2] = 1
    new = runpass(objects!, colored)
    @test nrows(new.body) == nrows(ir.body) && sameruns(ir, new, (Any[nothing, 3],)) === nothing
    c.values[5] = 1
    @test nrows(runpass(objects!, colored).body) == nrows(ir.body) - 2
    # no new column at a join that the read may not name, or that may not name what feeds it
    ir = parse_ir("func(%f, %x::Int, %c::Bool) {\n %o = new REF(%x)::REF\n if ^X %c {\n call setfield!(%o, :x, 2)::Int\n exit ^X\n } else {\n exit ^X\n }\n %a = call getfield(%o, :x)::Int\n return %a\n}")
    for (row, turns) in ((9, false), (2, false), (3, true))
        colored = copy(ir)
        addcolumn!(colored, Column(:color, 0; canreplace=(old, new) -> old == new)).values[row] = 1
        @test (difference(plain(runpass(objects!, colored)), plain(colored); code=true) !== nothing) == turns
    end
end

@testset "behind the operation that made the object" begin
    @test objectsturn("""
        func(%f, %n::Int) {
          loop ^L (%n) {
            param %i::Int
            %o = new REF(%i)::REF
            %c = call >(%i, 5)::Bool
            if ^X %c {
              call setfield!(%o, :x, %n)::Int
              exit ^L (%o)
            } else {
              exit ^X
            }
            %j = call +(%i, 1)::Int
            continue ^L (%j)
          }
          out %q::REF
          %a = call getfield(%q, :x)::Int
          %b = call +(%a, 1)::Int
          call setfield!(%q, :x, %b)::Int
          %r = call getfield(%q, :x)::Int
          return %r
        }""", """
        func(%f, %n::Int) {
          loop ^L (%n) {
            param %i::Int
            %o = new REF(%i)::REF
            %c = call >(%i, 5)::Bool
            if ^X %c {
              exit ^L (%o, %n)
            } else {
              exit ^X
            }
            %j = call +(%i, 1)::Int
            continue ^L (%j)
          }
          out %q::REF, %a::Int
          %b = call +(%a, 1)::Int
          return %b
        }"""; types=true)
    arms(first, second, rest="", more="") = """
        func(%f, %c::Bool, %x::Int) {
          $more
          block ^B {
            %o = new Three(%x, 2)::Three
            if ^X %c {
              $first
            } else {
              $second
            }
            unreachable
          }
          out %q::Three
          $rest
          %r = call getfield(%q, :a)::Int
          call setfield!(%q, :a, 8)::Int
          %s = call getfield(%q, :a)::Int
          %t = call tuple(%r, %s)
          return %t
        }"""
    write(x) = "call setfield!(%o, :a, $x)::Int"
    args = (Any[nothing, true, 3], Any[nothing, false, 3])
    @test left(arms("$(write(5))\n exit ^B (%o)", "return 0"), 0, 0, args...)
    @test left(arms("$(write(5))\n exit ^B (%o)", "%p = refine %o::Three\n exit ^B (%p)"), 0, 0, args...) # the same by both
    @test left(arms("$(write(5))\n exit ^B (%o)", "%p = new Three(1, 2)::Three\n call setfield!(%p, :a, 6)\n exit ^B (%p)"), 2, 3, args...)
    @test left(arms("$(write(5))\n exit ^B (%o)", "exit ^B (%p)", "", "%p = new Three(1, 2)::Three"), 2, 2, args...)
    @test left(arms("exit ^B (%p)", "$(write(5))\n exit ^B (%o)", "", "%p = call identity(%f)::Three"), 2, 2; native=false)
    @test left(arms("$(write(5))\n exit ^B (%o)", "exit ^B (undef)"), 2, 2, args[1]; native=false)
    @test left(arms("exit ^B (%o)", "exit ^B (%o)", "call event(%q)"), 2, 1, args...; native=false)
    # a field that has a value on one way only; that stays, and with it the writes
    @test left(arms("call setfield!(%o, :b, 5)::Int\n exit ^B (%o)", "exit ^B (%o)", "%d = call isdefined(%q, :b)::Bool\n call event(%d)"), 0, 2, args...)
    @test left(arms("call setfield!(%o, :b, 5)::Int\n exit ^B (%o)", "return 0", "%d = call isdefined(%q, :b)::Bool\n call event(%d)"), 0, 0, args...)
    # through two operations, and preserved there
    twice = """
        func(%f, %c::Bool, %x::Int, %p::Ptr{UInt8}) {
          block ^A {
            try ^T (undef) {
              %o = new ANYREF(%x)::ANYREF
              call mayfail(%x)
              exit ^T (%o)
            } catch {
              param %e
              return 0
            }
            out %q::ANYREF
            call setfield!(%q, :x, "a")::String
            exit ^A (%q)
          }
          out %s::ANYREF
          foreigncall STRLEN (%p, %s)::Csize_t
          %r = call getfield(%s, :x)::Any
          return %r
        }"""
    ir = runpass(objects!, parse_ir(twice))
    n = only(i for i in 1:nrows(ir.body) if kind(ir.body, i) === K_FOREIGNCALL)
    @test noperands(ir.body, n) == 2 && operand(ir.body, n, 2) === operand(ir.body, nrows(ir.body), 1)
    @test left(replace(twice, r"foreigncall.*" => ""), 0, 0, Any[nothing, true, 3, Ptr{UInt8}(0)], Any[nothing, true, 4, Ptr{UInt8}(0)])
end

@testset "unordered regions" begin
    # Nobody writes: the order means nothing. `isdefined` would lose who waits for whom.
    @test objectsturn("func unordered {\n param %f, %x::Int\n %a = call getfield(%o, :x)::Int\n %b = call note(%a)::Int\n %o = new REF(%x)::REF\n return %b\n}",
        "func unordered {\n param %f, %x::Int\n %b = call note(%x)::Int\n %o = new REF(%x)::REF\n return %b\n}")
    @test objectsturn("func unordered {\n param %f, %x::Int\n %a = call isdefined(%o, :x)::Bool\n %o = new REF(%x)::REF\n return %a\n}")
    @test objectsturn("func unordered {\n param %f, %x::Any\n %a = call getfield(%o, :x)::Int\n %o = new REF(%x)::REF\n return %a\n}") # may throw
    @test objectsturn("func unordered {\n param %f, %x::Int\n %a = call getfield(%o, :x)::Int\n call setfield!(%o, :x, 5)::Int\n %o = new REF(%x)::REF\n return %a\n}")
    # all in one ordered region
    block(mark) = """
        func unordered {
          param %f, %x::Int
          block ^B $mark {
            %a = call getfield(%o, :x)::Int
            %s = call setfield!(%o, :x, 5)::Int
            %b = call getfield(%o, :x)::Int
            %t = call tuple(%a, %b)
            exit ^B (%t)
          }
          out %r
          %o = new REF(%x)::REF
          return %r
        }"""
    @test objectsturn(block(""), "func unordered {\n param %f, %x::Int\n block ^B {\n %t = call tuple(%x, 5)\n exit ^B (%t)\n }\n out %r\n %o = new REF(%x)::REF\n return %r\n}")
    @test objectsturn(block("unordered"))
end

# A finalizer is called with an event. `CALL`: the inliner knows only its effects.
@inline finalized(o) = (isfinalized(getfield(o, 1)); nothing) # one region
@noinline isfinalized(x) = event(:finalized, x)
@noinline handedon(o) = o
const FEFFECTS = Compiler.Effects(Compiler.EFFECTS_TOTAL; effect_free=Compiler.ALWAYS_FALSE)
"Call `pass!`, after the calls of `Core.finalizer` got the info of the inliner, and those of builtins and events their flags."
function finalizers(p, state, pass! = mutable!; effects=FEFFECTS)
    for i in 1:nrows(p.ir.body)
        kind(p, i) === K_INVOKE && setflag!(p, i, IR_FLAG_NOTHROW)
        kind(p, i) === K_CALL || continue
        setflag!(p, i, rowflag(p, i) | effectflags(state.lattice, p, i))
        f = Compiler.singletonof(p, operand(p, i, 1))
        f === Core.finalizer && noperands(p, i) == 3 && setinfo!(p, i, Compiler.FinalizerInfo(Compiler.NoCallInfo(), effects))
        (f === event || f === note || f === mix || f === test || f === Core.finalizer) && setflag!(p, i, rowflag(p, i) | IR_FLAG_NOTHROW)
    end
    pass!(p, state)
end
"First `mutable!`, then `finalizers!`: do they make this body?"
function finalizersturn(before, after=before; objects=Any[], effects=FEFFECTS)
    state = passstate(; inlining=true)
    first = exact_text(plain(runpass((p, s) -> finalizers(p, s; effects), parse_ir(before; objects); state)))
    new, want = plain(runpass((p, s) -> finalizers(p, s, finalizers!; effects), parse_ir(first[1]; objects=first[2]); state)), plain(parse_ir(after; objects))
    return difference(new, want; code=true) === nothing || (println(shown(new)); false)
end

@testset "finalizers" begin
    line(rows, end_="return %x") = "func(%f, %x::Int, %c::Bool) {\n %o = new REF(%x)::REF\n $rows\n $end_\n}"
    register = "call Core.finalizer(finalized, %o)"
    run = "call finalized(%o)::Nothing"
    write(x) = "call setfield!(%o, :x, $x)::Int"
    inarm(rows, more="") = "if ^X %c {\n $rows\n exit ^X\n } else {\n exit ^X\n }\n $more"
    @test finalizersturn(line(register), line(run))
    @test finalizersturn(line("$register\n call note(1)\n $(write(2))\n call note(2)"), line("call note(1)\n $(write(2))\n $run\n call note(2)"))
    @test finalizersturn(line("$(write(3))\n $register\n $(inarm(write(2)))"), line("$(write(3))\n $(inarm(write(2)))\n $run"))
    # behind the last read, although that goes
    @test finalizersturn(line("$register\n call note(1)\n %r = call getfield(%o, :x)::Int\n call note(%r)"), line("call note(1)\n $run\n call note(%x)"))
    @test finalizersturn(line("$register\n call mayfail(%x)\n %r = call getfield(%o, :x)::Int\n call note(%r)"), line("$register\n call mayfail(%x)\n call note(%x)"))
    # behind the operation that makes the object it has another name
    outside(rows, more) = "func(%f, %x::Int, %c::Bool) {\n block ^B {\n %o = new REF(%x)::REF\n $rows\n exit ^B (%o)\n }\n out %r::REF\n $more\n return %x\n}"
    @test finalizersturn(outside(register, "call setfield!(%r, :x, 2)::Int"), outside("", "call setfield!(%r, :x, 2)::Int\n call finalized(%r)::Nothing"))
    @test finalizersturn(outside(register, "call event(%r)"))
    # the arms, the registration in one of them
    @test finalizersturn(line(inarm("$register\n $(write(2))")), line(inarm("$(write(2))\n $run")))
    @test finalizersturn(line(inarm(register, write(2)))) # else it would run without being registered
    # one that may throw, or ask in which task it runs
    @test finalizersturn(line(register); effects=Compiler.Effects(FEFFECTS; nothrow=false))
    @test finalizersturn(line(register); effects=Compiler.Effects(FEFFECTS; notaskstate=false))
    # not known, several, one that is seen elsewhere, a loop between
    @test finalizersturn(line("call Core.finalizer(finalized, %o, 7)"))
    @test finalizersturn(line("$register\n $register"))
    @test finalizersturn(line("$register\n call event(%o)"))
    @test finalizersturn(line(register, "return %o"))
    @test finalizersturn(line("loop ^L (%x) {\n param %i::Int\n $register\n $(write(2))\n %d = call test(%i)::Bool\n if ^Y %d {\n continue ^L (1)\n } else {\n exit ^L\n }\n unreachable\n }"))
    # ways out: a throw, `return`, an exit that goes further
    @test finalizersturn(line("$register\n call mayfail(%x)\n $(write(2))"))
    @test finalizersturn(line("$register\n if ^X %x {\n exit ^X\n } else {\n exit ^X\n }\n $(write(2))"))
    @test finalizersturn(line("$register\n if ^X %c {\n return 0\n } else {\n exit ^X\n }\n $(write(2))"))
    @test finalizersturn(line("$register\n if ^X %c {\n $(write(1))\n return 0\n } else {\n return 1\n }", "unreachable"))
    out = "block ^B {\n $register\n if ^X %c {\n exit ^B\n } else {\n exit ^X\n }\n $(write(2))\n exit ^B\n }"
    @test finalizersturn(line(out))
    @test finalizersturn(line("block ^B {\n if ^X %c {\n exit ^B\n } else {\n exit ^X\n }\n $register\n $(write(2))\n exit ^B\n }"),
        line("block ^B {\n if ^X %c {\n exit ^B\n } else {\n exit ^X\n }\n $(write(2))\n $run\n exit ^B\n }"))
    # Registered in an inlined callee that returns in several places: all of them come behind the registration.
    callee(before, first) = line("""
        block ^B {
          $before
          %d = call getfield(%o, :x)::Int
          $register
          if ^X %c {
            $first
          } else {
            exit ^X
          }
          exit ^B (2)
        }
        out %v::Int
        $(write("%v"))""")
    called(before, first) = replace(callee(before, first), "$register\n" => "\n", write("%v") => write("%v") * "\n $run", "%d = call getfield(%o, :x)::Int" => "")
    @test finalizersturn(callee("", "exit ^B (1)"), called("", "exit ^B (1)"))
    early(rows) = "if ^Y %c {\n $rows\n } else {\n exit ^Y\n }"
    stays(x) = finalizersturn(x, replace(x, "%d = call getfield(%o, :x)::Int" => ""))
    @test stays(callee(early("exit ^B (0)"), "exit ^B (1)")) # one comes before it
    @test finalizersturn(callee(early("return 0"), "exit ^B (1)"), called(early("return 0"), "exit ^B (1)"))
    @test stays(callee("", "return 0"))
    @test stays(callee("", "call mayfail(%x)\n exit ^B (1)"))
    # made and registered there, and used behind it, where it has another name
    made(rows, end_="exit ^L (%o)", after="") = """
        func(%f, %x::Int, %c::Bool) {
          loop ^L () {
            %o = new REF(%x)::REF
            $rows
            if ^X %c {
              exit ^L (%o)
            } else {
              exit ^X
            }
            $end_
          }
          out %q::REF
          call setfield!(%q, :x, 2)::Int
          $after
          return %x
        }"""
    leaves = "if ^Y %c {\n return 1\n } else {\n exit ^Y\n }"
    @test finalizersturn(made("$leaves\n $register"), made(leaves, "exit ^L (%o)", "call finalized(%q)::Nothing"))
    @test finalizersturn(made(register, "continue ^L")) # in a round that goes on, it would not run
    @test finalizersturn(made("%g = getglobal @finalized\n call Core.finalizer(%g, %o)")) # what is called stands inside
    # what the inliner has found out
    @test finalizersturn(line("call Core.finalizer(finalized, %o, nothing)\n $(write(2))"), line(write(2)))
    fin = Core.Compiler.specialize_method(Base._which(Tuple{typeof(finalized),REF}))
    precompile(finalized, (REF,))
    ci = fin.cache
    for inlined in (false, true)
        ir = parse_ir(line("call Core.finalizer(finalized, %o, $inlined, &1)\n $(write(2))"); objects=Any[ci])
        state = passstate(; inlining=true)
        p = Plan(ir, state)
        foreach(i -> kind(p, i) === K_CALL && setflag!(p, i, effectflags(state.lattice, p, i)), 1:nrows(ir.body))
        @test mutable!(p, state) == inlined # Is there a call to put in?
        @test length(state.todo) == inlined
        @test any(e -> e === ci, state.inlining.edges) == inlined
        new = applyplan(p, state)
        @test isempty(verify(new)) && (inlined || kind(new.body, nrows(new.body) - 1) === K_INVOKE)
    end
    # calls that are not known to pass, and that the plan puts there: `%o` is finalized between the uses of `%o2`
    two(more) = parse_ir(line("%o2 = new REF(%x)::REF\n call Core.finalizer(finalized, %o, false, &1)\n call Core.finalizer(finalized, %o2, false, &1)\n call note(1)\n $more"); objects=Any[ci])
    ninvokes(more) = (new = runpass(finalizers, two(more); state=passstate(; inlining=true)); count(i -> kind(new.body, i) === K_INVOKE, 1:nrows(new.body)))
    @test ninvokes("$(write(2))\n call setfield!(%o2, :x, 2)::Int") == 1
    @test ninvokes("call setfield!(%o2, :x, 2)::Int\n $(write(2))") == 2
    # only what escape analysis knows about: the object is preserved until the end of the region
    kept(rows) = line("$register\n %t = gc_preserve_begin (%o)\n $rows")
    @test finalizersturn(kept("call note(1)\n gc_preserve_end %t"), line("%t = gc_preserve_begin (%o)\n call note(1)\n gc_preserve_end %t\n $run"))
    @test finalizersturn(kept("call note(1)")) # the end is not known
    # a way out of the loop on which the object stays preserved, and one behind the end
    leave = "if ^X %c {\n exit ^L\n } else {\n exit ^X\n }"
    rounds(rows) = "loop ^L {\n %t = gc_preserve_begin (%o)\n $rows\n continue ^L\n }"
    @test finalizersturn(line("$register\n $(rounds("$leave\n gc_preserve_end %t"))\n call note(1)"))
    @test finalizersturn(line("$register\n $(rounds("gc_preserve_end %t\n $leave"))\n call note(1)"),
        line("$(rounds("gc_preserve_end %t\n $leave"))\n $run\n call note(1)"))
    @test finalizersturn(line("$register\n if ^X %c {\n exit ^X (%o)\n } else {\n exit ^X (nothing)\n }\n out %q::Union{Nothing,REF}\n call event(%q)"))
    # The object of one round is alive in the next one, before that makes its own ...
    round(first, rows, start="", next="") = """
        func(%f, %x::Int) {
          %h = new ANYREF(%x)::ANYREF
          %a = new REF(%x)::REF
          loop ^L ($start) {
            $first
            %o = new REF(%x)::REF
            $rows
            %d = call test(%x)::Bool
            if ^X %d {
              return %x
            } else {
              exit ^X
            }
            continue ^L ($next)
          }
          unreachable
        }"""
    preserved(x) = "%t = gc_preserve_begin ($x)\n call note(1)\n gc_preserve_end %t"
    @test finalizersturn(round(preserved("%h"), "$register\n call setfield!(%h, :x, %o)::REF")) # ... because something still holds it
    @test finalizersturn(round("", "$register\n $(preserved("%h"))\n call setfield!(%h, :x, %o)::REF"))
    @test finalizersturn(round("", "$register\n $(preserved("%o"))"), round("", "$(preserved("%o"))\n $run"))
    precompile(handedon, (REF,))
    # ... or because another value may be the object. Only escape analysis knows what the callee returns.
    objects = Any[calledinstance(handedon, (REF,)).cache]
    @test finalizersturn(round("param %p::REF\n %n = call getfield(%p, :x)::Int\n call note(%n)", "$register\n %q = invoke &1 handedon(%o)::REF", "%a", "%q"); objects)
    # writes stay for the finalizer, the reads go
    @test objectsturn(line("call Core.finalizer(finalized, %o, nothing)\n $(write(2))\n %r = call getfield(%o, :x)::Int", "return %r"),
        line("call Core.finalizer(finalized, %o, nothing)\n $(write(2))", "return 2"))
end

mutable struct Finite
    x::Int
    dead::Bool
end
mutable struct Holder
    o::Any
end
finish(o::Finite) = (event(o.dead ? :twice : :finished); o.dead = true; nothing)
register(f, o) = event(:registered)
function used(xs...)
    for x in xs
        x isa Holder && (x = x.o)
        x isa Finite && x.dead && event(:late)
    end
end
"""
A random program with objects that have a finalizer. They are read and written, also under other names, preserved, and put into
one of two objects from the start of the program, out of which they are read and which are preserved too.
"""
function withfinalizers(rng::Xoshiro, ir::IR)
    p = Plan(copy(ir))
    b = ir.body
    here = [i for i in 1:nrows(b) if !isbinder(kind(b, i))]
    lit(x) = literalval!(p, x)
    call!(i, f, xs...; type=Int) = insertrow!(p, i, K_CALL, (lit(f), xs...), type)
    holders = [insertrow!(p, here[1], K_NEW, (lit(Holder), lit(nothing)), Holder) for _ in 1:2]
    h = call!(here[1], Core.ifelse, call!(here[1], test, lit(1); type=Bool), holders...; type=Holder)
    inloops = filter(i -> regionof(b, i) != 1 && kind(b, owner(b, regionof(b, i))) === K_ANYLOOP, here)
    for _ in 1:2
        i = rand(rng, isempty(inloops) || rand(rng, Bool) ? here : inloops)
        names = [insertrow!(p, i, K_NEW, (lit(Finite), lit(rand(rng, 1:9)), lit(false)), Finite)]
        r = regionof(b, i)
        while r != 1 && rand(rng) < 0.5 && !isactivation(kind(b, owner(b, r)))
            q = outjoin(p, owner(b, r))
            nfeeders(p, q) > 0 && all(e -> isvisible(p, last(names), feeder(p, q, e)), 1:nfeeders(p, q)) || break
            c = joincolumn!(p, q, Finite)
            foreach(e -> setfeed!(p, c, e, last(names)), 1:nfeeders(p, q))
            push!(names, c)
            r = regionof(b, owner(b, r))
        end
        visible(j) = filter(x -> isvisible(p, x, j), names)
        places = sort!(rand(rng, filter(j -> j >= i && !isempty(visible(j)), here), rand(rng, 2:5)))
        registered = rand(rng, places[1:2])
        for j in places
            x = rand(rng, visible(j))
            j == registered && call!(j, Core.finalizer, lit(finish), x; type=Nothing)
            what = rand(rng)
            if what < 0.3
                call!(j, setfield!, x, lit(:x), lit(rand(rng, 1:9)))
            elseif what < 0.5
                call!(j, setfield!, h, lit(:o), x; type=Finite)
            elseif what < 0.8
                j = rand(rng, filter(k -> isvisible(p, x, k), here)) # also before what comes in this round
                t = insertrow!(p, j, K_GC_PRESERVE_BEGIN, (rand(rng, (x, h)),), Any)
                call!(j, note, lit(1))
                insertrow!(p, j, K_GC_PRESERVE_END, (t,), Nothing)
            else
                y = what < 0.9 ? x : call!(j, getfield, h, lit(:o); type=Any)
                z = call!(j, Core.ifelse, call!(j, isa, y, lit(Finite); type=Bool), y, x; type=Any)
                call!(j, note, call!(j, getfield, insertrow!(p, j, K_REFINE, (z,), Finite), lit(:x)))
            end
        end
    end
    return first(UnifiedIR.rebuild(p))
end
"With events for each registration, and for each use of an object that is finalized already."
function watched(ir::IR)
    p = Plan(copy(ir))
    b = p.ir.body
    for i in 1:nrows(b)
        if kind(b, i) === K_GC_PRESERVE_END
            insertrow!(p, i, K_CALL, (literalval!(p, used), operands(b, rowof(operand(b, i, 1)))...), Nothing)
        elseif iscallto(p, i, Core.finalizer)
            setoperand!(p, i, 1, literalval!(p, register))
        elseif (iscallto(p, i, getfield) || iscallto(p, i, setfield!)) && Compiler.widenconst(Compiler.argextype(operand(b, i, 2), p)) === Finite
            insertrow!(p, i, K_CALL, (literalval!(p, used), operand(b, i, 2)), Nothing)
        end
    end
    return first(UnifiedIR.rebuild(p))
end
"Is the finalizer called or registered as often as it was registered, but never too early, on random programs? How many were called?"
function finalizerruns(seeds)
    early = 0
    state = passstate(; inlining=true)
    for seed in seeds
        rng = Xoshiro(seed)
        ir = withfinalizers(rng, randomprogram(rng, rand(rng, 3:35); self=true))
        args = Any[nothing, rand(rng, 0:9), rand(rng, 0:9)]
        new = runpass((p, s) -> finalizers(p, s, finalizers!), runpass(finalizers, ir; state); state)
        out, now = interpret(watched(ir), deepcopy(args)), interpret(watched(new), deepcopy(args))
        n(out, what) = count(==((what,)), out.events)
        rest(out) = filter(e -> !(e in ((:registered,), (:finished,))), out.events)
        ok = out.kind === now.kind && samevalue(out.value, now.value) && rest(out) == rest(now) &&
            n(out, :registered) == n(now, :registered) + n(now, :finished)
        @test ok
        ok || (println("seed ", seed, "\n", shown(ir), "\nbecomes\n", shown(new), "\n", out, "\n", now); break)
        early += n(now, :finished)
    end
    return early
end

@testset "random programs" begin
    out = randomruns(objects!, 1:100)
    @test out.run == 100
    out = objectruns(objects!, 1:100)
    @test out.run == 100 && out.changed > 40
    out = objectruns(objects!, 1:100; throws=true)
    @test out.run == 100 && out.changed > 40
    out = unorderedruns(objects!, 1:200)
    @test out.run > 60 && 4out.after < out.before
    @test finalizerruns(1:400) > 20
end
