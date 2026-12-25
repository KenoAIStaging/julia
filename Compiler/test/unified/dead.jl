# This file is a part of Julia. License is MIT: https://julialang.org/license

# Dead code, constant branches, narrowing of joins.

include("passlib.jl")

using .Compiler: Const, IR_FLAG_NOTHROW, IR_FLAG_REFINED, IR_FLAG_UNUSED, IR_FLAGS_EFFECTS, IR_FLAGS_REMOVABLE, dead!
using .UnifiedIR: action, callback!, cutafter!, drop!, feeds, forward!, insertrow!, insertstash!, isdropped, joincolumn!, outjoin, setfeed!

const PURE = IR_FLAGS_REMOVABLE
const FREE = IR_FLAGS_EFFECTS # also consistent
const BIG = Const(Base.RefValue{Any}(zeros(1000)))
const typeassert_ = typeassert

"`dead!` makes `after` of `before`, both the rows after `func`, and has nothing left to do then (`done`). `run`: arguments for which they are compared."
function kills(before::String, after::String; head="(%f, %c::Bool, %d::Bool, %x::Int, %y::Any)", run=(), done::Bool=true, kw...)
    before, after = "func$head {\n$before\n}", "func$head {\n$after\n}"
    ok = turns(dead!, before, after; kw...)
    p = Plan(copy(parse_ir(after)), passstate())
    dead!(p, passstate())
    isempty(p) == done || (ok = false; println("not finished: ", shown(first(UnifiedIR.rebuild(p)))))
    for args in run
        ir = parse_ir(before)
        d = sameruns(ir, runpass(dead!, ir), (Any[nothing, args...],))
        d === nothing || (ok = false; println(d))
    end
    return ok
end
stays(text::String; kw...) = kills(text, text; kw...)
const ALL = [(c, d, x, 5) for c in (true, false) for d in (true, false) for x in (0, 3)]

@testset "rows" begin
    # unused: a chain, but not what has an effect, and not what never returns
    @test kills("""
        %a = call mix(%x, 1)::Int [flag=PURE]
        %b = call mix(%a, %a)::Int [flag=PURE]
        %n = call note(%x)::Int [flag=IR_FLAG_NOTHROW]
        nop
        return %x""", """
        %n = call note(%x)::Int [flag=IR_FLAG_NOTHROW]
        return %x"""; run=ALL)
    @test stays("%a = call fail(%x)::Union{} [flag=PURE | IR_FLAG_UNUSED]\nunreachable"; flags=true)
    @test stays("%a = gc_preserve_begin (%x) [flag=PURE | IR_FLAG_UNUSED]\nreturn 1"; flags=true)
    # the flag `UNUSED` follows the uses
    @test kills("""
        %a = call note(%x)::Int [flag=IR_FLAG_UNUSED]
        %b = call note(%a)::Int
        %c1 = call mix(%x, 1)::Int [flag=PURE | IR_FLAG_UNUSED]
        return %c1""", """
        %a = call note(%x)::Int
        %b = call note(%a)::Int [flag=IR_FLAG_UNUSED]
        %c1 = call mix(%x, 1)::Int [flag=PURE]
        return %c1"""; flags=true)
    # a constant type: the uses name the constant, and the row stays if it does something
    @test kills("""
        %a = call mix(1, 2)::Const(7) [flag=PURE]
        %b = call note(8)::Const(9)
        %z = call note(8)::Const(9)
        %e = call mix(%a, %b)::Int
        return %e""", """
        %b = call note(8)::Const(9) [flag=IR_FLAG_UNUSED]
        %z = call note(8)::Const(9) [flag=IR_FLAG_UNUSED]
        %e = call mix(7, 9)::Int
        return %e"""; flags=true)
    @test stays("%b = call note(8)::Const(9)\nreturn 1")
    @test stays("%a = call identity(1)::BIG\nreturn %a")
    # users of a value that is known better now are marked
    @test kills("%a = call mix(1, 2)::Int [flag=PURE]\n%b = refine %a::Const(7) [flag=PURE]\n%e = call mix(%b, 1)::Int\nreturn %e",
        "%e = call mix(7, 1)::Int\nreturn %e")
    # globals that cannot change
    @test kills("""
        %g = getglobal @Core.typeof [flag=FREE]
        %h = getglobal @Core.typeof
        %t = call %g(%h)
        return %t""", """
        %h = getglobal @Core.typeof
        %t = call @Core.typeof(%h)
        return %t""")
    @test stays("%g = getglobal @Base.gcd [flag=FREE]\n%t = call %g(%x, 2)\nreturn %t")
    partition = Base.lookup_binding_partition(Base.get_world_counter(), GlobalRef(@__MODULE__, :PURE))
    ir = parse_ir("func {\n %g = getglobal @&1::UInt32 [flag=FREE]\n return %g\n}"; objects=Any[partition])
    new = runpass(dead!, ir)
    @test nrows(new.body) == 1 && isglobal(operand(new.body, 1, 1)) && literal(new.body, operand(new.body, 1, 1)) === partition
end

@testset "checks that say nothing" begin
    @test kills("""
        %a = call @Core.typeassert(%x, @Core.Int64)::Int
        %b = call typeassert(%a, Integer)::Int
        %r = refine %b::Int
        %s = refine %r::Integer
        throw_undef_if_not true :v
        return %s""", "return %x"; run=ALL)
    # what the assertion says more than its operand is kept, and an assertion that can fail
    @test kills("%z = call note(%x)::Int\n%a = call typeassert(%z, Int)::Const(3)\nreturn %a", "%z = call note(%x)::Int\nreturn 3")
    @test kills("%z = call typeassert_(%y, Any)::Integer\nreturn %z", "%z = refine %y::Integer\nreturn %z")
    @test stays("%a = call typeassert(%y, Int)::Int\nreturn %a")
    @test stays("%T = call note(%x)::Type{<:Integer}\n%a = call typeassert(%x, %T)::Int\nreturn %a")
    @test stays("%r = refine %y::Int\nreturn %r")
    @test stays("throw_undef_if_not %c :v\nreturn 1")
    # they fail for sure
    @test kills("""
        %a = call note(%x)::Int
        throw_undef_if_not false :v
        %b = call note(%x)::Int
        return %a""", """
        %a = call note(%x)::Int
        throw_undef_if_not false :v
        unreachable"""; run=ALL)
    # a `refine` does not end anything
    @test stays("%r = refine %y::Union{}\n%a = call note(%r)::Int\nreturn %a")
end

@testset "branches" begin
    branch(c) = """
        if $c {
          %a = call note(1)::Int
          exit (%a, %x)
        } else {
          %b = call note(2)::Int
          exit (%b, 7)
        }
        out %p::Int, %q::Int
        %r = call mix(%p, %q)::Int
        return %r"""
    @test kills(branch("true"), "%a = call note(1)::Int\n%r = call mix(%a, %x)::Int\nreturn %r"; run=ALL)
    @test kills(branch("false"), "%b = call note(2)::Int\n%r = call mix(%b, 7)::Int\nreturn %r"; run=ALL)
    @test kills("%z = call ===(1, 1)::Const(true) [flag=PURE]\n" * branch("%z"), "%a = call note(1)::Int\n%r = call mix(%a, %x)::Int\nreturn %r")
    @test stays(branch("%c"); run=ALL)
    # it throws a `TypeError`
    @test stays(branch("1"); run=ALL)
    # arms without anything in them: the condition may still throw
    empty(c) = "if $c {\nexit\n} else {\nexit\n}\nreturn 1"
    @test kills(empty("%c"), "return 1"; run=ALL)
    @test stays(empty("%y"); run=ALL)
    # a branch in an arm that is not reached does not count as an exit
    @test kills("""
        block ^B {
          if true {
            %a = call note(1)::Int
            exit
          } else {
            exit ^B (3)
          }
          exit ^B (4)
        }
        out %o::Int
        return %o""", "%a = call note(1)::Int\nreturn 4"; run=ALL)
end

@testset "where control ends" begin
    @test kills("""
        block ^B {
          if %c {
            %a = call fail(1)::Union{}
            %b = call note(2)::Int
            exit
          } else {
            return 5
          }
          exit ^B (3)
        }
        out %o::Int
        %e = call note(%o)::Int
        return %e""", """
        if %c {
          %a = call fail(1)::Union{}
          unreachable
        } else {
          return 5
        }
        unreachable"""; run=ALL)
    # a `param` of type `Union{}` ends nothing
    @test stays("""
        loop ^L (undef, false) {
          param %v::Union{}, %i::Bool
          %n = call note(1)::Int
          throw_undef_if_not %i :v
          %m = call note(%v)::Int
          if %c {
            exit ^L
          } else {
            continue ^L (%v, %d)
          }
          unreachable
        }
        return 1""")
end

@testset "joins" begin
    # one value from all sides
    @test kills("""
        if %c {
          %a = call note(1)::Int
          exit (%x, 1, %x, 2)
        } else {
          exit (%x, 1, undef, 3)
        }
        out %p::Int, %q::Int, %r::Int, %s::Int
        %e = call mix(%p, %q)::Int
        %g = call mix(%r, %s)::Int
        %h = call mix(%e, %g)::Int
        return %h""", """
        if %c {
          %a = call note(1)::Int
          exit (2)
        } else {
          exit (3)
        }
        out %s::Int
        %e = call mix(%x, 1)::Int
        %g = call mix(%x, %s)::Int
        %h = call mix(%e, %g)::Int
        return %h"""; run=ALL[1:4])
    @test kills("if %c {\n exit (@Base.Int8)\n} else {\n exit (@Base.Int8)\n}\nout %p\nreturn %p", "return @Base.Int8"; run=ALL[1:2])
    # The join says more about it. That may hold only where it is used, so it is no `refine`: the join stays.
    @test kills("""
        if %c {
          %a = refine %y::Int [flag=PURE]
          %n = call note(1)::Int
          exit (%y)
        } else {
          exit (%y)
        }
        out %p::Int
        return %p""", """
        if %c {
          %n = call note(1)::Int
          exit (%y)
        } else {
          exit (%y)
        }
        out %p::Int
        return %p"""; types=true)
    # also where one of them brings none
    @test kills("if %c {\nexit (%y, 1)\n} else {\nexit (undef, 2)\n}\nout %p::Int, %q::Int\nif %c {\nexit (%p)\n} else {\nexit (%q)\n}\nout %r::Int\nreturn %r",
        "if %c {\nexit (%y, 1)\n} else {\nexit (undef, 2)\n}\nout %p::Int, %q::Int\nif %c {\nexit (%p)\n} else {\nexit (%q)\n}\nout %r::Int\nreturn %r"; types=true)
    # If only one is left, it takes the place of the join as it is, but not of one that says more. It may be missing.
    maybe(rest, b="%b") = """
        if ^X %c {
          exit (%y)
        } else {
          if %d {
            exit ^X (5)
          } else {
            exit ^X (undef)
          }
          unreachable
        }
        out %a::Any
        $rest
        if %c {
          %r = call note($b)::Int
          exit (%r)
        } else {
          exit (0)
        }
        out %q::Int
        return %q"""
    @test stays(maybe("if %d {\n%n = call note(3)::Int\nexit (%a)\n} else {\nexit (%a)\n}\nout %b::Int"); run=ALL)
    @test stays(maybe("block {\n%n = call note(3)::Int\nexit (%a)\n}\nout %b::Int"); run=ALL, types=true)
    @test kills(maybe("block {\n%n = call note(3)::Int\nexit (%a)\n}\nout %b::Any"), maybe("%n = call note(3)::Int", "%a"); run=ALL)
    @test kills(maybe("loop ^L {\n%n = call note(3)::Int\nexit ^L (%a)\n}\nout %b::Any"), maybe("%n = call note(3)::Int", "%a"); run=ALL)
    @test kills(maybe("loop ^L {\n%n = call note(3)::Int\nexit ^L (%a)\n}\nout %b::Int"),
        maybe("block {\n%n = call note(3)::Int\nexit (%a)\n}\nout %b::Int"); run=ALL, types=true)
    @test kills(maybe("if true {\n%n = call note(3)::Int\nexit (%a)\n} else {\nexit (5)\n}\nout %b::Int"),
        maybe("block {\n%n = call note(3)::Int\nexit (%a)\n}\nout %b::Int"); run=ALL, types=true)
    # What only the lattice knows does not keep it, and neither does a result that nobody needs.
    @test kills("block {\n%n = call note(3)::Int\nexit (%y, %x)\n}\nout %p::Int, %q::Const(3)\n%r = call note(%q)::Int\nreturn %r",
        "%n = call note(3)::Int\n%r = call note(%x)::Int\nreturn %r"; types=true)
    @test kills(maybe("loop ^L (%a) {\nparam %p::Int\nif %d {\n%n = call note(3)::Int\nexit ^L (%p)\n} else {\nexit ^L (7)\n}\nunreachable\n}\nout %b::Int"),
        maybe("block ^L {\nif %d {\n%n = call note(3)::Int\nexit ^L (%a)\n} else {\nexit ^L (7)\n}\nunreachable\n}\nout %b::Int"); run=ALL)
    # also if another join is narrowed
    other = """
        %s = call note(%x)::String
        if %c {
          exit (%x)
        } else {
          exit (%s)
        }
        out %u::Union{Int,String}
        if %c {
          %w = refine %u::Int
          %t = call note(%w)::Int
          exit
        } else {
          exit
        }
        """
    @test kills(other * maybe("block {\n%n = call note(3)::Int\nexit (%a)\n}\nout %b::Any"),
        replace(other, "exit (%s)" => "exit (undef)") * maybe("%n = call note(3)::Int", "%a"); done=false)
    # one that comes round a loop
    @test stays("""
        loop ^L (%x, true, %y) {
          param %i::Int, %h::Bool, %v::Any
          %z = call ===(%i, 0)::Bool [flag=PURE]
          if %z {
            exit ^L
          } else {
            exit
          }
          if %d {
            %n = call note(3)::Int
            exit (%v)
          } else {
            exit (%v)
          }
          out %b::Int
          if %h {
            %r = call note(%b)::Int
            exit
          } else {
            exit
          }
          %j = call -(%i, 1)::Int [flag=PURE]
          if %c {
            continue ^L (%j, false, 5)
          } else {
            continue ^L (%j, false, undef)
          }
          unreachable
        }
        return 1"""; run=ALL)
    # one value, made inside
    @test stays("""
        block ^B {
          if %c {
            %a = call note(1)::Int
            exit ^B (%a)
          } else {
            %b = call fail(1)::Union{}
            unreachable
          }
          unreachable
        }
        out %p::Int
        return %p"""; run=ALL)
end

@testset "loops" begin
    # `%k` never changes, `%u` and `%v` only feed each other
    @test kills("""
        loop ^L (%x, 7, 1, 2) {
          param %i::Int, %k::Int, %u::Int, %v::Int
          %z = call ===(%i, 0)::Bool [flag=PURE]
          if %z {
            exit ^L (%k)
          } else {
            exit
          }
          %n = call note(%k)::Int
          %j = call -(%i, 1)::Int [flag=PURE]
          %w = call mix(%v, 1)::Int [flag=PURE]
          continue ^L (%j, %k, %w, %u)
        }
        out %o::Int
        return %o""", """
        loop ^L (%x) {
          param %i::Int
          %z = call ===(%i, 0)::Bool [flag=PURE]
          if %z {
            exit ^L
          } else {
            exit
          }
          %n = call note(7)::Int
          %j = call -(%i, 1)::Int [flag=PURE]
          continue ^L (%j)
        }
        return 7"""; run=ALL)
    # a value that is needed only in the next round, and stands in an operation without other effects
    @test stays("""
        loop ^L (%x, 1) {
          param %i::Int, %s::Int
          %z = call ===(%i, 0)::Bool [flag=PURE]
          if %z {
            exit ^L (%s)
          } else {
            exit
          }
          %j = call -(%i, 1)::Int [flag=PURE]
          if %d {
            %a = call mix(%s, 3)::Int [flag=PURE]
            exit (%a)
          } else {
            exit (4)
          }
          out %t::Int
          continue ^L (%j, %t)
        }
        out %o::Int
        return %o"""; run=ALL)
    # it runs once
    once(x) = """
        loop ^L ($x) {
          param %i::Int
          if %c {
            %n = call note(1)::Int
            exit ^L (%n)
          } else {
            exit
          }
          throw_undef_if_not %d :i
          exit ^L (%i)
        }
        out %o::Int
        return %o"""
    @test kills(once("%x"), replace(once("%x"), "loop ^L (%x)" => "block ^L", "param %i::Int\n" => "", "%i" => "%x"); run=ALL)
    @test stays(once("undef"))
    # so does one with several regions of which only the first is reached
    @test kills("""
        loop ^L (%x) {
          param %i::Int
          %n = call note(%i)::Int
          exit ^L (%n)
        } also {
          param %j::Int
          %m = call note(%j)::Int
          continue ^L.2 (%m)
        }
        out %o::Int
        return %o""", "%n = call note(%x)::Int\nreturn %n"; run=ALL)
end

@testset "whole operations" begin
    inner(rows) = "if %c {\n$rows\nexit (1)\n} else {\nexit (2)\n}\nout %o::Int\nreturn %x"
    @test kills(inner("%a = call mix(%x, 2)::Int [flag=PURE]\nif %d {\nexit\n} else {\nexit\n}"), "return %x"; run=ALL)
    # an effect inside, at any depth
    @test kills(inner("if %d {\n%a = call note(3)::Int\nexit\n} else {\nexit\n}"), """
        if %c {
          if %d {
            %a = call note(3)::Int
            exit
          } else {
            exit
          }
          exit
        } else {
          exit
        }
        return %x"""; run=ALL)
    # an early return
    @test kills(inner("if %d {\nreturn 9\n} else {\nexit\n}"), replace(inner("if %d {\nreturn 9\n} else {\nexit\n}"),
        "exit (1)" => "exit", "exit (2)" => "exit", "out %o::Int\n" => ""); run=ALL)
    # the innermost leaves the outermost: nobody but these two notices, and then neither do they
    @test kills("""
        block ^A {
          block ^B {
            if %c {
              exit ^A (1)
            } else {
              exit ^B
            }
            unreachable
          }
          exit ^A (2)
        }
        out %o::Int
        return %x""", "return %x"; run=ALL)
    middle = "block ^A {\nblock ^B {\nif %c {\nexit ^A\n} else {\nif %d {\nreturn 5\n} else {\nexit ^B\n}\nunreachable\n}\nunreachable\n}\nexit ^A\n}\nreturn %x"
    @test stays(middle; run=ALL)
    # a loop that may not end, with nothing else in it, and what is around it
    endless = "loop ^L (%x) {\nparam %i::Int\n%z = call ===(%i, 0)::Bool [flag=PURE]\nif %z {\nexit ^L\n} else {\nexit\n}\n%j = call -(%i, 1)::Int [flag=PURE]\ncontinue ^L (%j)\n}"
    @test kills(inner(endless), replace(inner(endless), "exit (1)" => "exit", "exit (2)" => "exit", "out %o::Int\n" => ""); run=ALL)
    # a loop that does nothing is not restarted from what is around it
    @test kills("loop ^L {\nloop ^M {\nexit ^M (1)\n}\nout %o::Int\nif %c {\nexit ^L\n} else {\nexit ^L\n}\nunreachable\n}\nreturn 1", "return 1"; run=ALL)
end

@testset "handlers" begin
    # a `stash` is all that is in the arm
    stash = """
        try ^T (undef, %x) {
          if %c {
            stash ^T (1: 5)
            exit
          } else {
            exit
          }
          %a = call mayfail(3)::Int
          exit ^T (1)
        } catch {
          param %e, %s::Int
          %n = call note(%s)::Int
          exit ^T (%n)
        }
        out %o::Int
        return %o"""
    @test stays(stash; run=ALL)
    # the state has one value
    @test kills(replace(stash, "stash ^T (1: 5)" => "stash ^T (1: %x)\n%m = call note(1)::Int"), """
        try ^T (undef) {
          if %c {
            %m = call note(1)::Int
            exit
          } else {
            exit
          }
          %a = call mayfail(3)::Int
          exit ^T (1)
        } catch {
          param %e
          %n = call note(%x)::Int
          exit ^T (%n)
        }
        out %o::Int
        return %o"""; run=ALL)
    # nobody needs the state, nor what only the `stash` needs
    @test kills(replace(stash, "stash ^T (1: 5)" => "%m = call mix(%x, 1)::Int [flag=PURE]\nstash ^T (1: %m)", "note(%s)" => "note(1)"),
        replace(stash, "stash ^T (1: 5)\n" => "\n", "(undef, %x)" => "(undef)", ", %s::Int" => "", "note(%s)" => "note(1)"); run=ALL, done=false)
    # nothing in the body throws
    quiet(scope) = """
        try ^T ($scope, 7) {
          stash ^T (1: 8)
          %a = call note(1)::Int [flag=IR_FLAG_NOTHROW]
          exit ^T (%a)
        } catch {
          param %e, %s::Int
          %n = call note(%s)::Int
          exit ^T (%n)
        }
        out %o::Int
        return %o"""
    @test kills(quiet("undef"), "%a = call note(1)::Int [flag=IR_FLAG_NOTHROW]\nreturn %a"; run=ALL)
    @test kills(quiet("%y"), "try ^T (%y) {\n%a = call note(1)::Int [flag=IR_FLAG_NOTHROW]\nexit ^T (%a)\n}\nout %o::Int\nreturn %o")
    # what throws in a handler gets to the next one
    @test stays("""
        try ^T (undef) {
          try ^S (undef) {
            %a = call mayfail(3)::Int
            exit ^S
          } catch {
            param %e
            %b = call mayfail(0)::Int
            exit ^S
          }
          exit ^T
        } catch {
          param %g
          %h = call note(1)::Int
          exit ^T
        }
        return 1"""; run=ALL)
    # a condition that is no `Bool` throws
    @test stays("try ^T (undef) {\nif %y {\nexit\n} else {\nexit\n}\nexit ^T (1)\n} catch {\nparam %g\nexit ^T (2)\n}\nout %o::Int\nreturn %o"; run=ALL)
end

@testset "joins of a union" begin
    union(a, b, T, use) = """
        %a = call note(%x)::$a
        %b = call note(%x)::$b
        if %c {
          exit (%a)
        } else {
          exit (%b)
        }
        out %o::$T
        if %c {
          $use
          exit (%r)
        } else {
          exit (1)
        }
        out %e::Int
        return %e"""
    narrowed(before, a, b, T1, T2) = kills(before, replace(before, "exit ($a)" => "exit (undef)", "out %o::$T1" => "out %o::$T2"); types=true, done=false) # then the join has only one source
    @test narrowed(union("Int", "String", "Union{Int,String}", "%r = refine %o::Int"), "%b", "", "Union{Int,String}", "Int")
    # any other use needs all of it
    @test stays(union("Int", "String", "Union{Int,String}", "%r = refine %o::Int\n%z = call note(%o)::Int"))
    # a source that may be of another type than the uses need: it keeps its type in the join
    U = "Union{Int,String,Nothing}"
    @test narrowed(union("Union{Int,Nothing}", "String", U, "%r = refine %o::Int"), "%b", "", U, "Union{Int,Nothing}")
    # a new column of a join needs all of it too
    ir = parse_ir("func(%f, %c::Bool, %x::Int, %y::Any) {\n" * union("Int", "String", "Union{Int,String}", "%r = refine %o::Int") * "\n}")
    p = Plan(ir, passstate())
    X = findlast(i -> kind(ir.body, i) === K_IF, 1:nrows(ir.body))
    o = findfirst(i -> kind(ir.body, i) === K_OUT, 1:nrows(ir.body))
    c = joincolumn!(p, outjoin(p, X), Any)
    foreach(q -> setfeed!(p, c, q, rowval(o)), 1:2)
    setoperand!(p, nrows(ir.body), 1, c)
    dead!(p, passstate())
    new = Compiler.applyplan(p, passstate())
    @test rowtype(new, findfirst(i -> kind(new.body, i) === K_OUT, 1:nrows(new.body))) == Union{Int,String}
    # only a join needs it, and that one only a part
    @test kills("""
        %a = call note(%x)::Int
        %b = call note(%x)::String
        if %c {
          exit (%a)
        } else {
          exit (%b)
        }
        out %o::Union{Int,String}
        if %c {
          exit (%o)
        } else {
          exit (7)
        }
        out %e::Int
        return %e""", """
        %a = call note(%x)::Int [flag=0]
        %b = call note(%x)::String [flag=IR_FLAG_UNUSED]
        if %c {
          exit (%a)
        } else {
          exit (undef)
        }
        out %o::Int [flag=IR_FLAG_REFINED]
        if %c {
          exit (%o)
        } else {
          exit (7)
        }
        out %e::Int
        return %e"""; types=true, flags=true, done=false)
    # the parameter of a handler: a `stash` in the body may give it what cannot be needed, or the start
    handler(start, first, second, T) = """
        %a = call note(%x)::Int
        %b = call note(%x)::String
        %h = call note(%x)::Int
        try ^T (undef, 0, $start) {
          stash ^T (1: 1, 2: $first)
          %u = call mayfail(%x)::Int
          stash ^T (2: $second)
          %w = call mayfail(%x)::Int
          exit ^T (%w)
        } catch {
          param %e, %n::Int, %s::$T
          %r = refine %s::Int
          %z = call mix(%r, %n)::Int
          exit ^T (%z)
        }
        out %o::Int
        return %o"""
    @test kills(handler("%a", "%b", "%h", "Union{Int,String}"), handler("%a", "undef", "%h", "Int"); types=true, done=false)
    @test kills(handler("%a", "%h", "%b", "Union{Int,String}"), handler("%a", "%h", "undef", "Int"); types=true, done=false)
    @test kills(handler("%b", "%a", "%h", "Union{Int,String}"), handler("undef", "%a", "%h", "Int"); types=true, done=false)
end

@testset "a plan with changes" begin
    before = """func(%f, %c::Bool, %x::Int) {
        %a = call note(%x)::Int
        try ^T (undef, %a, 1) {
          %b = call mayfail(%x)::Int
          exit ^T (%b)
        } catch {
          param %e, %s::Int, %t::Int
          exit ^T (%s)
        }
        out %o::Int
        return %o
    }"""
    ir = parse_ir(before)
    p = Plan(ir, passstate())
    # rows and a `stash` that are inserted
    n = insertrow!(p, 6, K_CALL, (literalval!(p, mix), rowval(4), rowval(3)), Int, PURE)
    gone = insertrow!(p, 6, K_CALL, (literalval!(p, mix), n, rowval(3)), Int, PURE)
    insertstash!(p, 6, 5, rowval(9), n, rowval(10), rowval(3))
    dead!(p, passstate())
    @test isdropped(p, rowof(gone)) && !isdropped(p, rowof(n))
    new = Compiler.applyplan(p, passstate())
    @test difference(plain(new), plain(parse_ir("""func(%f, %c::Bool, %x::Int) {
        %a = call note(%x)::Int
        try ^T (undef, %a) {
          %n = call mix(%a, %x)::Int
          stash ^T (1: %n)
          %b = call mayfail(%x)::Int
          exit ^T (%b)
        } catch {
          param %e, %s::Int
          exit ^T (%s)
        }
        out %o::Int
        return %o
    }""")); code=true) === nothing
    # rows at one place use each other, in a body without operations
    ir = parse_ir("func(%f, %x::Int) {\n%r = call note(%x)::Int\nreturn %r\n}")
    p = Plan(ir, passstate())
    a = insertrow!(p, 4, K_CALL, (literalval!(p, mix), rowval(2), literalval!(p, 1)), Int, PURE)
    b = insertrow!(p, 4, K_CALL, (literalval!(p, mix), a, literalval!(p, 2)), Int, PURE)
    insertrow!(p, 4, K_CALL, (literalval!(p, mix), b, b), Int, PURE)
    setoperand!(p, 4, 1, b)
    dead!(p, passstate())
    @test difference(plain(Compiler.applyplan(p, passstate())),
        plain(parse_ir("func(%f, %x::Int) {\n%r = call note(%x)::Int\n%a = call mix(%x, 1)::Int\n%b = call mix(%a, 2)::Int\nreturn %b\n}")); code=true) === nothing
    # an assertion that cannot fail, and whose uses name its operand already; and one that can
    for (T, n) in (("Integer", 4), ("Bool", 5))
        ir = parse_ir("func(%f, %x::Int) {\n%a = call typeassert(%x, $T)::Int\n%n = call note(%a)::Int\nreturn %n\n}")
        p = Plan(ir, passstate())
        @test forward!(p, 3, rowval(2))
        dead!(p, passstate())
        @test nrows(Compiler.applyplan(p, passstate()).body) == n
    end
    # `%s` is found to be needed long after the inserted `stash` was visited: from the top of the loop, through its next round
    text(arg) = """func(%f, %c::Bool, %x::Int) {
        loop ^L (1) {
          param %w::Int
          try ^T (undef, 1) {
            %n = call mix(%w, 2)::Int [flag=PURE]
            $arg
            %b = call mayfail(%w)::Int
            exit ^T (%b)
          } catch {
            param %e, %s::Int
            if %c {
              %a = call mix(%s, 1)::Int [flag=PURE]
              exit (%a)
            } else {
              exit (4)
            }
            out %t::Int
            exit ^T (%t)
          }
          out %o::Int
          continue ^L (%o)
        }
        unreachable
    }"""
    ir = parse_ir(text("nop"))
    p = Plan(ir, passstate())
    insertstash!(p, 8, 6, rowval(12), rowval(7))
    dead!(p, passstate())
    @test difference(plain(Compiler.applyplan(p, passstate())), plain(parse_ir(text("stash ^T (1: %n)"))); code=true) === nothing
    # only the column that is added is used: of an `if`, ...
    text = (out, result) -> """func(%f, %c::Bool, %x::Int) {
        if %c {
          exit ($(out[1]))
        } else {
          exit ($(out[2]))
        }
        out %o::Int
        %r = call note(%x)::Int
        return $result
    }"""
    p = Plan(parse_ir(text((1, 2), "%r")), passstate())
    new = joincolumn!(p, outjoin(p, 4), Int)
    foreach(q -> setfeed!(p, new, q, literalval!(p, q + 4)), 1:2)
    setoperand!(p, 9, 1, new)
    dead!(p, passstate())
    @test difference(plain(Compiler.applyplan(p, passstate())), plain(parse_ir(text((5, 6), "%o"))); code=true) === nothing
    # ... and of the state of a handler. The `stash` goes if it leaves that column as it is.
    text = (first, stash, used) -> """func(%f, %c::Bool, %x::Int) {
        try ^T (undef, $first) {
          $stash
          %a = call mayfail(%x)::Int
          exit ^T (%a)
        } catch {
          param %e, %s::Int
          %n = call note($used)::Int
          exit ^T (%n)
        }
        out %o::Int
        return %o
    }"""
    for (value, stash) in ((6, "stash ^T (1: 6)"), (nothing, ""))
        ir = parse_ir(text(3, "stash ^T (1: 5)", 0))
        p = Plan(ir, passstate())
        new = joincolumn!(p, regionof(ir.body, 8), Int)
        setfeed!(p, new, 1, literalval!(p, 1))
        value === nothing || insertstash!(p, 5, 4, new, literalval!(p, value))
        setoperand!(p, 10, 2, new)
        dead!(p, passstate())
        @test difference(plain(Compiler.applyplan(p, passstate())), plain(parse_ir(text(1, stash, "%s"))); code=true) === nothing
    end
    # A new column that nobody needs goes, and what only that needed.
    p = Plan(parse_ir("func(%f, %x::Int) {\nblock ^X {\n%a = call mix(%x, 1)::Int [flag=PURE]\n%b = call note(1)::Int\nexit ^X\n}\nreturn 1\n}"), passstate())
    setfeed!(p, joincolumn!(p, outjoin(p, 3), Int), 1, rowval(4))
    dead!(p, passstate())
    b = Compiler.applyplan(p, passstate()).body
    @test count(i -> kind(b, i) === K_CALL, 1:nrows(b)) == 1
    # Nobody knows what a callback will make of an operation.
    p = Plan(parse_ir("func(%f, %c::Bool) {\ntry ^T (undef) {\nif ^X %c {\nexit ^X\n} else {\nexit ^X\n}\nexit ^T\n} catch {\nparam %e\nexit ^T\n}\nreturn 1\n}"), passstate())
    callback!(p, 4)
    dead!(p, passstate())
    asked = Int[]
    new, _ = UnifiedIR.rebuild((w, i) -> (push!(asked, i); nothing), p)
    @test asked == [4] && nrows(new.body) == nrows(p.ir.body)
    # what only rows behind a cut need
    ir = parse_ir("func(%f, %x::Int) {\n%a = call mix(%x, 1)::Int [flag=PURE]\n%b = call note(%x)::Int\n%d = call note(%a)::Int\nreturn %d\n}")
    p = Plan(ir, passstate())
    cutafter!(p, 4)
    dead!(p, passstate())
    @test nrows(Compiler.applyplan(p, passstate()).body) == 4
end

@testset "extra columns" begin
    # row 2 is named only by the column of the call
    column(uses) = Column(:clock, nothing; remap=(v, f) -> v === nothing ? nothing : f(v), uses)
    for uses in (true, false)
        ir = parse_ir("func(%f, %x::Int) {\n%k = call mix(%x, 1)::Int [flag=PURE]\n%a = call note(%x)::Int\nreturn %a\n}"; columns=[column(uses)])
        ir.columns[1].values[4] = rowval(3)
        new = runpass(dead!, ir)
        @test nrows(new.body) == 4 + uses
        @test new.columns[1].values[3+uses] === (uses ? rowval(3) : NOVALUE)
    end
end

@testset "extra columns of rows without operands" begin
    clock = Column(:clock, nothing; remap=(v, f) -> v === nothing ? nothing : f(v), uses=true)
    "Row `i` has row `d` in its column. How many rows of the body `dead!` leaves, and whether the column still names one."
    function named(text, i, d)
        ir = parse_ir(text; columns=[clock])
        ir.columns[1].values[i] = rowval(d)
        isempty(verify(ir)) || error("the test is wrong")
        new = runpass(dead!, ir)
        return nrows(new.body), count(x -> x isa Operand, new.columns[1].values), NOVALUE in new.columns[1].values
    end
    # an argument that nobody uses, the exception, what an operation of a package supplies and gives
    @test named("func(%f, %u::Int, %x::Int) unordered {\n%k = call mix(%x, 1)::Int [flag=PURE]\nreturn 1\n}", 2, 4) == (5, 1, false)
    try_ = "func(%f, %x::Int) {\n%k = call mix(%x, 1)::Int [flag=PURE]\ntry (undef) {\n%a = call mayfail(%x)::Int\nexit\n} catch {\nparam %e\nexit\n}\nreturn 1\n}"
    @test named(try_, 7, 3) == (9, 1, false)
    ext(flag) = "func(%f, %x::Int) {\n%k = call mix(%x, 1)::Int [flag=PURE]\next :op (%x) [flag=$flag] {\nparam %p\nreturn %p\n}\nout %o\nreturn 1\n}"
    @test named(ext("0"), 5, 3) == (8, 1, false)
    @test named(ext("0"), 7, 3) == (8, 1, false)
    @test named(ext("PURE"), 7, 3) == (3, 0, false) # but not if that goes
    # the column of an `out` names the one before it, which would be replaced by a `refine` behind both
    pair = "func(%f, %c::Bool, %x::Any) {\nif %c {\n%n = call note(1)::Int\nexit (%x, 1)\n} else {\nexit (%x, 2)\n}\nout %a::Int, %b::Int\n%r = call mix(%a, %b)::Int\nreturn %r\n}"
    @test named(pair, 9, 8) == (11, 1, false)
    # the column of an `out` names a join of a `Union`, all of it
    ir = parse_ir("func(%f, %c::Bool) {\nif %c {\nexit (1)\n} else {\nexit (\"a\")\n}\nout %o::Union{Int,String}\nif %c {\n%r = refine %o::Int\nexit (%r)\n} else {\nexit (2)\n}\nout %q::Int\nreturn %q\n}"; columns=[clock])
    o, q = findall(i -> kind(ir.body, i) === K_OUT, 1:nrows(ir.body))
    @test rowtype(runpass(dead!, ir), o) === Const(1)
    ir.columns[1].values[q] = rowval(o)
    @test rowtype(runpass(dead!, ir), o) == Union{Int,String}
end

@testset "unordered regions" begin
    keeps(rows) = kills(rows, rows; head="(%f, %c::Bool, %x::Int) unordered")
    # The type of a value does not make it a constant: someone may wait for it.
    @test keeps("%a = call note(%x)::Const(1)\n%b = call note(%a)::Int\nreturn %b")
    @test keeps("%a = call mix(%x, 1)::Const(true) [flag=PURE]\nif %a unordered {\n%b = call note(1)::Int\nexit\n} else unordered {\nexit\n}\nreturn 1")
    @test keeps("%a = call note(%x)::Const(true)\nthrow_undef_if_not %a :v\nreturn 1")
    # A literal does.
    @test kills("if true unordered {\n%b = call note(1)::Int\nexit (%b)\n} else unordered {\nexit (2)\n}\nout %o::Int\nreturn %o",
        "%b = call note(1)::Int\nreturn %b"; head="(%f, %c::Bool, %x::Int) unordered")
    # The ordered rows of a `block` stay together.
    @test keeps("if %c unordered {\nblock {\n%a = call note(1)::Int\n%b = call note(2)::Int\nexit\n}\nexit\n} else {\nexit\n}\nreturn 1")
    # So do those of a `try`, ordered or not.
    quiet(mark) = "try (undef) $mark{\n%a = call note(1)::Int [flag=IR_FLAG_NOTHROW]\n%b = call note(2)::Int [flag=IR_FLAG_NOTHROW]\nexit\n} catch unordered {\nparam %e\nexit\n}\nreturn 1"
    @test keeps(quiet("unordered "))
    @test kills(quiet(""), "block {\n%a = call note(1)::Int [flag=IR_FLAG_NOTHROW]\n%b = call note(2)::Int [flag=IR_FLAG_NOTHROW]\nexit\n}\nreturn 1"; head="(%f, %c::Bool, %x::Int) unordered")
    # An `out` waits for what is inside, though all exits agree.
    @test keeps("if %c unordered {\n%b = call note(1)::Int\nexit (3)\n} else unordered {\nexit (3)\n}\nout %o::Int\n%e = call note(%o)::Int\nreturn %e")
    # Nothing ends, and a source of type `Union{}` stays.
    @test keeps("%a = call fail(%x)::Union{}\n%b = call note(%x)::Int\nreturn %b")
    @test keeps("%a = call fail(%x)::Union{}\nif %c unordered {\nexit (%a)\n} else unordered {\nexit (1.5)\n}\nout %o::Union{Int,Float64}\n%r = refine %o::Int\nreturn %r")
    # Uses come before what they use, also in an operation that seemed to be idle.
    @test keeps("%b = call note(%o)::Int\n%k = call mix(%x, 1)::Int [flag=PURE]\nif %c unordered {\n%a = call mix(%k, 1)::Int [flag=PURE]\nexit (%a)\n} else unordered {\nexit (2)\n}\nout %o::Int\nreturn %b")
    @test keeps("%b = call mix(%a, 1)::Int [flag=PURE]\n%n = call note(%b)::Int\n%a = call mix(%x, 1)::Int [flag=PURE]\nreturn %n")
    # A circle that nobody needs goes.
    @test kills("%a = ext :delay(%b, 0)::Int [flag=PURE]\n%b = call mix(%a, 1)::Int [flag=PURE]\nreturn %x", "return %x"; head="(%f, %c::Bool, %x::Int) unordered")
    @test kills("%a = refine %b::Int\n%b = refine %a::Int\n%n = call note(%a)::Int\nreturn %n", "%a = refine %a::Int\n%n = call note(%a)::Int\nreturn %n"; head="(%f, %c::Bool, %x::Int) unordered")
end

@testset "random programs" begin
    out = randomruns(dead!, 1:150)
    @test out.run == 150 && out.changed > 100
    out = randomruns(dead!, 1:150; marks=true)
    @test out.run == 150 && out.changed > 100
end

# `randomprogram` knows few types, and its calls never have all flags to go. So give the rows types and flags that are true
# for the arguments of the test, by a run in the interpreter.

"What the rows were when `ir` ran: numbers, `Bool`s, strings and `nothing`."
function seenvalues(ir::IR, args::Vector{Any})
    io = IOBuffer()
    out = interpret(ir, args; trace=io)
    out.kind in (:returned, :threw) || error("the test is wrong: ", out)
    seen = [Any[] for _ in 1:nrows(ir.body)]
    # Were all values of these sorts? If there was none at all, `dead!` may put something of another type there.
    known = trues(nrows(ir.body))
    for line in eachline(seekstart(io))
        m = match(r"^%(\d+) = (.*)$", line)
        i, text = parse(Int, m[1]), m[2]
        v = occursin(r"^(-?\d+|true|false|\"\w*\")$", text) ? Meta.parse(text) : text == "nothing" ? nothing : (known[i] = false; continue)
        v in seen[i] || push!(seen[i], v)
    end
    return seen, known
end
"The same program, but most of the values that may be missing are strings or `nothing`, and what uses them has a `refine`."
function withunions(rng, ir::IR)
    p = Plan(copy(ir), passstate())
    ir, b = p.ir, p.ir.body
    maybe = falses(nrows(b))
    fs = [(f, k) for f in feeds(b) for k in 1:f.count]
    more = true
    while more
        more = false
        for (f, k) in fs
            x = value(b, f, k)
            (maybe[binder(b, f, k)] || !(x === UNDEF || isrow(x) && maybe[rowof(x)])) && continue
            more = maybe[binder(b, f, k)] = true
        end
    end
    for (f, k) in fs
        value(b, f, k) === UNDEF && rand(rng) < 0.85 && setoperand!(ir, f.row, f.pairs ? 2k : f.skip + k, literalval!(ir, rand(rng, ("s", nothing))))
    end
    for i in 1:nrows(b)
        maybe[i] && settype!(ir, i, Any)
        (isbinder(kind(b, i)) || feed(b, i) !== nothing) && continue
        for q in 1:noperands(b, i)
            x = operand(b, i, q)
            isrow(x) && maybe[rowof(x)] && setoperand!(p, i, q, insertrow!(p, i, K_REFINE, (x,), Int, FREE))
        end
    end
    return first(UnifiedIR.rebuild(p))
end
function withtypes(rng, ir::IR, args::Vector{Any}; marks::Bool)
    ir = withunions(rng, ir)
    b = ir.body
    for i in 1:nrows(b)
        kind(b, i) === K_CALL && literal(b, operand(b, i, 1)) in (mix, test, >, -) && setflag!(ir, i, FREE)
    end
    seen, known = seenvalues(ir, args)
    share = rand(rng, (0.1, 0.5, 1.0))
    for i in 1:nrows(b)
        k, vs = kind(b, i), seen[i]
        isjoin = isbinder(k) && rowtype(ir, i) === Any
        hasvalue(k) && known[i] && (isjoin || rand(rng) < share) || continue
        if isjoin && all(v -> v isa Union{Int,String,Nothing}, vs) && rand(rng) < 0.8
            settype!(ir, i, Union{Int,String,Nothing})
        elseif isempty(vs) # it was never reached, or threw
            !marks && k === K_CALL && rowflag(ir, i) & PURE != PURE && settype!(ir, i, Union{})
        elseif length(vs) == 1 && rand(rng, Bool)
            settype!(ir, i, Const(only(vs)))
        else
            settype!(ir, i, Union{map(typeof, vs)...})
        end
    end
    return ir
end
"Other passes put rows before some that use a value: chains, of which some are not needed."
function addchains!(rng, p::Plan)
    b = p.ir.body
    for i in 1:nrows(b)
        kind(b, i) === K_CALL && rand(rng) < 0.3 || continue
        x = operand(b, i, noperands(b, i))
        isrow(x) && rowtype(p, rowof(x)) isa Type || continue
        for _ in 1:rand(rng, 1:3)
            x = insertrow!(p, i, K_CALL, (literalval!(p, identity), x), rowtype(p, rowof(x)), FREE)
        end
        rand(rng, Bool) && setoperand!(p, i, noperands(b, i), x)
    end
end

@testset "random programs with types" begin
    gone = unions = narrowed = 0
    for marks in (false, true), seed in 1:200
        rng = Xoshiro(seed)
        args = Any[nothing, rand(rng, 0:9), rand(rng, 0:9)]
        ir = withtypes(rng, randomprogram(rng, rand(rng, 5:120); marks, self=true), args; marks)
        function pass!(p, state)
            seed % 3 == 0 && addchains!(Xoshiro(seed), p)
            dead!(p, state)
        end
        new = runpass(pass!, ir)
        gone += nrows(new.body) < nrows(ir.body)
        unions += any(i -> isbinder(kind(ir.body, i)) && rowtype(ir, i) isa Union, 4:nrows(ir.body))
        narrowed += any(i -> isbinder(kind(new.body, i)) && rowflag(new, i) & IR_FLAG_REFINED != 0, 1:nrows(new.body))
        if !marks
            d = sameruns(ir, new, (args,); native=seed % 4 == 0)
        else
            out, now = interpret(ir, args), interpret(new, args)
            (out.kind === :returned && !any(e -> any(x -> x isa Exception, e), out.events)) || continue
            d = now.kind === :returned && samevalue(out.value, now.value) &&
                sort!(map(string, out.events)) == sort!(map(string, now.events)) ? nothing : "$out and then $now"
        end
        @test d === nothing
        d === nothing || (println("seed ", seed, " marks ", marks, ": ", d); break)
    end
    @test gone > 350 && unions > 100 && narrowed > 10
end

# whole functions, whose code goes through no other new pass
early(x) = (x > 3 && return -x; y = x isa Int ? 1 : error("no"); y + x)
unionjoin(x) = (y = x > 0 ? x : nothing; y === nothing ? 0 : y + 1)
function guarded(xs)
    s = 0
    for x in xs
        s += try; x === nothing ? 1 : parse(Int, x); catch e; e isa ArgumentError ? -1 : rethrow(); end
    end
    return s
end
@testset "functions" begin
    for (f, args...) in Any[(early, 5), (early, 1), (unionjoin, 3), (unionjoin, -3), (guarded, ["1", "x", "3"]), (guarded, [nothing, "2"]),
            (gcd, 12, 18), (div, 1, 0), (sort, [3, 1, 2]), (string, 1, "a", 2.5), (parse, Int, "12x"), (sprint, show, [1, 2])]
        d = withpasses(() -> sourceruns(f, args...); inline=:today, sroa=:today, globals=:today, dead=:new)
        @test d === nothing
    end
end
