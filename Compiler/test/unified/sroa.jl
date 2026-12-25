# This file is a part of Julia. License is MIT: https://julialang.org/license

# Fields of what does not change, comparisons, `ifelse`, `KeyValue`.

include("passlib.jl")

using .Compiler: sroa!, iscallto
using Core.OptimizedGenerics: KeyValue

struct Two
    a::Any
    b::Any
    Two(a) = new(a)
    Two(a, b) = new(a, b)
end
struct Inline # a read of `y` never throws
    x::Any
    y::Union{Nothing,Int}
end
struct Some2{T}
    x::Any
    y::T
    Some2{T}(x) where {T} = new{T}(x)
end
struct Within{T} # `y` may have no value
    x::Any
    y::T
    Within{T}(x) where {T} = new{T}(x)
end
mutable struct Cell
    x::Any
end
include("objectprograms.jl")
const EMPTY = Two(1)

"""
    becomes(before, after, args...; types=false, objects)

`sroa!` makes `after` of `before`, and what it makes runs the same for each of `args`, tuples with the arguments behind the function.
"""
function becomes(before::String, after::String, args...; types::Bool=false, objects::Vector=Any[], native::Bool=true)
    ir = parse_ir(before; objects)
    new = runpass(sroa!, ir)
    a, b = types ? (new, parse_ir(after; objects)) : (plain(new), plain(parse_ir(after; objects)))
    types && (a = plain(a); b = plain(b))
    d = difference(a, b; code=!types)
    d === nothing || println(shown(new), d)
    r = isempty(args) ? nothing : sameruns(ir, new, map(x -> Any[nothing, x...], args); native)
    r === nothing || println(shown(new), r)
    return d === nothing && r === nothing
end
stays(text, args...; kws...) = becomes(text, text, args...; kws...)
"How many calls of `f` does the pass leave in the text?"
left(f, text::String; objects=Any[]) = (ir = runpass(sroa!, parse_ir(text; objects)); count(i -> iscallto(Plan(ir), i, f), 1:nrows(ir.body)))

@testset "fields" begin
    @test becomes("""
        func(%f, %x::Int, %y::Any) {
          %a = call tuple(%x, %y)::Tuple{Int,Any}
          %b = call getfield(%a, 1)::Int
          %c = call getfield(%a, 2, true)::Any
          %d = call tuple(%c, %b)::Tuple{Any,Int}
          return %d
        }""", """
        func(%f, %x::Int, %y::Any) {
          %a = call tuple(%x, %y)::Tuple{Int,Any}
          %d = call tuple(%y, %x)::Tuple{Any,Int}
          return %d
        }""", (1, 2))
    # an element of a constant that is read out of something
    @test becomes("""
        func(%f, %x::Any) {
          %a = call getfield(%x, 1)::Core.Const((7, 8))
          %b = call getfield(%a, 2)::Int
          return %b
        }""", """
        func(%f, %x::Any) {
          %a = call getfield(%x, 1)::Core.Const((7, 8))
          return 8
        }""", (((7, 8),),))
    # It is not known whether a tuple of unknown length has a second element.
    for (T, S) in ("Tuple" => "Tuple{Any,Any}", "NamedTuple" => "@NamedTuple{a::Any,b::Any}")
        @test left(getfield, "func(%f, %T::Any, %x::Any) {\n %a = new %T(%x)::$T\n %b = refine %a::$S\n %c = call getfield(%b, 2)::Any\n return %c\n}") == 1
    end
    # objects in objects, seen through a `refine`, and what the reader knows stays known
    @test becomes("""
        func(%f, %x::Any) {
          %a = call tuple(%x)::Tuple{Any}
          %b = new Two(%a, 1)::Two
          %c = call getfield(%b, :a)::Tuple{Any}
          %d = refine %c::Tuple{Int}
          %e = call getfield(%d, 1)::Int
          return %e
        }""", """
        func(%f, %x::Any) {
          %a = call tuple(%x)::Tuple{Any}
          %b = new Two(%a, 1)::Two
          %d = refine %a::Tuple{Int}
          %r = refine %x::Int
          return %r
        }""", (1,); types=true)
    # constants
    @test becomes("""
        func(%f) {
          %a = call getfield((5, "s"), 1)::Int
          %b = call getfield(EMPTY, :a)::Any
          %c = call tuple(%a, %b)::Tuple{Int,Any}
          return %c
        }""", "func(%f) {\n %c = call tuple(5, 1)::Tuple{Int,Any}\n return %c\n}", ())
    # atomic orders, objects that change, fields that are not known, and those that do not exist
    @test stays("""
        func(%f, %x::Any, %n::Int) {
          %a = call tuple(%x, 1)::Tuple{Any,Int}
          %b = call getfield(%a, %n)::Any
          %c = new Cell(%x)::Cell
          %d = call getfield(%c, :x)::Any
          %e = call getfield(%x, 1)::Any
          %g = call getfield(EMPTY, :b)::Any
          return %b
        }""", ((3, 4), 2,))
    @test stays("func(%f, %x::Any) {\n %a = call tuple(%x)::Tuple{Any}\n %b = call getfield(%a, 1, :acquire)::Any\n return %b\n}")
    # the order, whether to check the bounds, or both, in this order
    for (rest, n) in (":not_atomic" => 0, "%c" => 0, ":not_atomic, %c" => 0, ":not_atomic, %x" => 1, ":not_atomic, :not_atomic" => 1, "%c, :not_atomic" => 1, ":acquire, true" => 1)
        @test left(getfield, "func(%f, %x::Any, %c::Bool) {\n %a = call tuple(%x)::Tuple{Any}\n %b = call getfield(%a, 1, $rest)::Any\n return %b\n}") == n
    end
    @test stays("func(%f, %x::Any) {\n %a = call tuple(%x)::Tuple{Any}\n %b = call getfield(%a, 2)::Union{}\n unreachable\n}")
    # what a closure holds
    closure = "%o = new_opaque_closure (Tuple{}, Int, Int, true, nothing, %x, %y)::Core.OpaqueClosure{Tuple{},Int}"
    @test becomes("""
        func(%f, %x::Int, %y::Int) {
          $closure
          %a = call getfield(%o, :captures)::Tuple{Int,Int}
          %b = call getfield(%a, 2)::Int
          return %b
        }""", "func(%f, %x::Int, %y::Int) {\n $closure\n %a = call getfield(%o, :captures)::Tuple{Int,Int}\n return %y\n}")
end

# two values and none for the field, which is read in two places
const twice = """
    func(%f, %c::Bool, %e::Bool, %x::Any) {
      if ^X %c {
        %a = new Two(%x)::Two
        exit (%a)
      } else {
        if ^Y %e {
          %b = new Two(1, %x)::Two
          exit ^X (%b)
        } else {
          %b2 = new Two(1, 2)::Two
          exit ^X (%b2)
        }
        unreachable
      }
      out %o::Two
      if ^Z %e {
        %d = call getfield(%o, :b)::Any
        exit (%d)
      } else {
        %g = call getfield(%o, :b)::Any
        exit (%g)
      }
      out %h::Any
      return %h
    }"""
@testset "fields without a value" begin
    @test becomes("""
        func(%f, %x::Any) {
          %a = new Two(%x)::Two
          %b = call getfield(%a, :b)::Any
          %c = call note(%b)
          return %c
        }""", """
        func(%f, %x::Any) {
          %a = new Two(%x)::Two
          throw_undef_if_not false :(var"##getfield##")
          unreachable
        }""", (1,))
    text = """
        func(%f, %c::Bool, %x::Any) {
          if ^X %c {
            %a = new Two(%x)::Two
            exit (%a)
          } else {
            %b = new Two(1, %x)::Two
            exit (%b)
          }
          out %o::Two
          %d = call getfield(%o, :b)::Int
          %e = call note(%d)::Int
          return %e
        }"""
    # one source with a value is enough where that is visible
    @test becomes(text, """
        func(%f, %c::Bool, %x::Any) {
          if ^X %c {
            %a = new Two(%x)::Two
            exit (%a, false)
          } else {
            %b = new Two(1, %x)::Two
            exit (%b, true)
          }
          out %o::Two, %isdef::Bool
          throw_undef_if_not %isdef :(var"##getfield##")::Nothing
          %d = refine %x::Int
          %e = call note(%d)::Int
          return %e
        }""", (true, 5), (false, 5); types=true)
    # all sources without a value
    @test becomes(replace(text, "Two(1, %x)" => "Two(1)"), """
        func(%f, %c::Bool, %x::Any) {
          if ^X %c {
            %a = new Two(%x)::Two
            exit (%a)
          } else {
            %b = new Two(1)::Two
            exit (%b)
          }
          out %o::Two
          throw_undef_if_not false :(var"##getfield##")
          unreachable
        }""", (true, 5), (false, 5))
    # each of two reads is checked, with a column for the value and without one
    for text in (twice, replace(twice, "Two(1, 2)" => "Two(1, %x)"))
        ir = parse_ir(text)
        new = runpass(sroa!, ir)
        @test count(i -> kind(new.body, i) === K_THROW_UNDEF_IF_NOT, 1:nrows(new.body)) == 2 && left(getfield, text) == 0
        @test sameruns(ir, new, [Any[nothing, c, e, 5] for c in (true, false) for e in (true, false)]) === nothing
    end
    # A field that is stored in the object without a reference has some value. Its type need not be a `DataType`.
    for T in (Int, Type{Union{}}, Union{Nothing,Int})
        S = Within{T}
        ir = parse_ir("func(%f, %x::Any) {\n %a = new &1(%x)::&1\n %b = call getfield(%a, :y)::&2\n return %b\n}"; objects=Any[S, T])
        new = runpass(sroa!, ir)
        @test count(i -> kind(new.body, i) === K_THROW_UNDEF_IF_NOT, 1:nrows(new.body)) == 0
    end
    ir = runpass(sroa!, parse_ir("func(%f, %x::Any) {\n %a = new &1(%x)::&1\n %b = call getfield(%a, :y)::Any\n return %b\n}"; objects=Any[Within{Any}]))
    @test count(i -> kind(ir.body, i) === K_THROW_UNDEF_IF_NOT, 1:nrows(ir.body)) == 1
    # through an `ifelse` too
    @test becomes("""
        func(%f, %c::Bool, %x::Any) {
          %a = new Two(%x)::Two
          %b = new Two(1, %x)::Two
          %o = call Core.ifelse(%c, %a, %b)::Two
          %d = call getfield(%o, :b)::Any
          return %d
        }""", """
        func(%f, %c::Bool, %x::Any) {
          %a = new Two(%x)::Two
          %b = new Two(1, %x)::Two
          %o = call Core.ifelse(%c, %a, %b)::Two
          %isdef = call Core.ifelse(%c, false, true)::Bool
          throw_undef_if_not %isdef :(var"##getfield##")::Nothing
          return %x
        }""", (true, 5), (false, 5))
    # but an `ifelse` has no operand without a value
    @test stays("""
        func(%f, %c::Bool, %e::Bool, %x::Any) {
          %a = new Two(%x)::Two
          %b = new Two(1, %x)::Two
          %d = new Two(1, 2)::Two
          %o = call Core.ifelse(%c, %a, %b)::Two
          %p = call Core.ifelse(%e, %o, %d)::Two
          %r = call getfield(%p, :b)::Any
          return %r
        }""", (true, true, 5), (false, true, 5), (true, false, 5))
    # never undefined, or not known
    for new in ("new Inline(%x)::Inline", "new %T(%x)::(Some2{T} where T)")
        @test stays("func(%f, %x::Any, %T::Any) {\n %a = $new\n %b = call getfield(%a, 2)::Any\n return %b\n}")
    end
end

# `if` with two sources for the object `%o`
sources(a, b, T, rest; arms="") = """
    func(%f, %c::Bool, %x::Any, %y::Int) {
      if ^X %c {
        %a = $a
        exit (%a)
      } else {
        %b = $b
        exit (%b)
      }
      out %o::$T
      $rest
    }"""
@testset "joins" begin
    @test becomes(sources("call tuple(%x, 1)::Tuple{Any,Int}", "call tuple(%y, 2)::Tuple{Int,Int}", "Tuple{Any,Int}",
        "%d = call getfield(%o, 1)::Any\n %e = call getfield(%o, 1)::Any\n %g = call getfield(%o, 2)::Int\n %h = call tuple(%d, %e, %g)::Tuple{Any,Any,Int}\n return %h"), """
        func(%f, %c::Bool, %x::Any, %y::Int) {
          if ^X %c {
            %a = call tuple(%x, 1)::Tuple{Any,Int}
            exit (%a, %x, 1)
          } else {
            %b = call tuple(%y, 2)::Tuple{Int,Int}
            exit (%b, %y, 2)
          }
          out %o::Tuple{Any,Int}, %p::Any, %q::Int
          %h = call tuple(%p, %p, %q)::Tuple{Any,Any,Int}
          return %h
        }""", (true, "s", 3), (false, "s", 3); types=true)
    # the same value on all ways needs no join
    @test becomes(sources("call tuple(%x, 1)::Tuple{Any,Int}", "new Two(%x, 2)::Two", "Any",
        "%p = refine %o::Tuple{Any,Int}\n %d = call getfield(%p, 1)::Any\n return %d"),
        sources("call tuple(%x, 1)::Tuple{Any,Int}", "new Two(%x, 2)::Two", "Any", "%p = refine %o::Tuple{Any,Int}\n return %x"),
        [true, "s", 3])
    # each arm knows more about it
    split = """
        func(%f, %x::Union{Nothing,Int}) {
          %c = call isa(%x, Nothing)::Bool
          if ^X %c {
            %a = refine %x::Nothing
            %b = new Two(1, %a)::Two
            exit (%b)
          } else {
            %d = refine %x::Int
            %e = new Two(1, %d)::Two
            exit (%e)
          }
          out %o::Two
          %g = call getfield(%o, :b)::Union{Nothing,Int}
          return %g
        }"""
    @test becomes(split, replace(split, r" *%g = .*\n" => "", "return %g" => "return %x"), (nothing,), (3,); types=true)
    # the same in an inner `if`, whose value the outer one does not see
    @test becomes("""
        func(%f, %x::Any, %c::Bool) {
          if ^O %c {
            %z0 = call note(%x)::Any
            %z = refine %z0::Union{Nothing,Int}
            %c1 = call isa(%z, Nothing)::Bool
            if ^X %c1 {
              %a = refine %z::Nothing
              %b = new Two(1, %a)::Two
              exit (%b)
            } else {
              %d = refine %z::Int
              %e = new Two(1, %d)::Two
              exit (%e)
            }
            out %o::Two
            exit ^O (%o)
          } else {
            %n = new Two(1, 2)::Two
            exit (%n)
          }
          out %p::Two
          %g = call getfield(%p, :b)::Union{Nothing,Int}
          return %g
        }""", """
        func(%f, %x::Any, %c::Bool) {
          if ^O %c {
            %z0 = call note(%x)::Any
            %z = refine %z0::Union{Nothing,Int}
            %c1 = call isa(%z, Nothing)::Bool
            if ^X %c1 {
              %a = refine %z::Nothing
              %b = new Two(1, %a)::Two
              exit (%b)
            } else {
              %d = refine %z::Int
              %e = new Two(1, %d)::Two
              exit (%e)
            }
            out %o::Two
            exit ^O (%o, %z)
          } else {
            %n = new Two(1, 2)::Two
            exit (%n, 2)
          }
          out %p::Two, %g::Union{Nothing,Int}
          return %g
        }""", (1, true), (1, false); types=true)
    # not if the inner arms differ, or if their value has a type that says less
    inner(z, a, b, c, d) = """
        func(%f, %x::Int, %c::Bool) {
          if ^O %c {
            %n = new Two(1, %x)::Two
            exit (%n$d)
          } else {
            %z = call note(%x)::$z
            %c1 = call isa(%z, Nothing)::Bool
            if ^X %c1 {
              %a = refine $a::Nothing
              %b = new Two(1, %a)::Two
              exit (%b$(c == "" ? "" : ", %a"))
            } else {
              %d = refine $b::Int
              %e1 = new Two(1, %d)::Two
              exit (%e1$(c == "" ? "" : ", %d"))
            }
            out %o::Two$(c == "" ? "" : ", %v::Union{Nothing,Int}")
            exit ^O (%o$c)
          }
          out %p::Two$(d == "" ? "" : ", %g::Union{Nothing,Int}")
          $(d == "" ? "%g = call getfield(%p, :b)::Any" : "")
          return %g
        }"""
    for (z, a, b) in (("Any", "%z", "%z"), ("Union{Nothing,Int}", "nothing", "%z"))
        @test becomes(inner(z, a, b, "", ""), inner(z, a, b, ", %v", ", %x"), (7, true), (7, false); types=true)
    end
    # a source that the type rules out, and one that cannot be read
    text(T) = sources("call tuple(%x, 1)::Tuple{Any,Int}", "call note(%x)::Any", "Any", "%p = refine %o::Tuple{Any,Int}\n %d = call getfield(%p, 2)::Int\n return %d")
    @test stays(text("Any"), (true, 2, 3))
    @test becomes(replace(text("Int"), "call note(%x)::Any" => "call note(%x)::Int"), """
        func(%f, %c::Bool, %x::Any, %y::Int) {
          if ^X %c {
            %a = call tuple(%x, 1)::Tuple{Any,Int}
            exit (%a)
          } else {
            %b = call note(%x)::Int
            exit (%b)
          }
          out %o::Any
          %p = refine %o::Tuple{Any,Int}
          return 1
        }""", (true, 2, 3))
end

# Of two joins on the way of a read, one has an answer. A read of that one alone gets it, also later.
@testset "a join beside one without an answer" begin
    join(name, x, y) = "if ^X$name %c {\n %a$name = call tuple($x)::Tuple{Any}\n exit ^X$name (%a$name)\n } else {\n exit ^X$name ($y)\n }\n out %o$name::Tuple{Any}\n"
    t = """
        func(%f, %c::Bool, %t::Tuple{Any}, %x::Any) {
          %u = call tuple(%c)::Tuple{Any}
          $(join(1, "%x", "%u"))
          $(join(2, "%x", "%t"))
          if ^Z %c {
            exit ^Z (%o1)
          } else {
            exit ^Z (%o2)
          }
          out %o3::Tuple{Any}
          %d = call getfield(%o3, 1)::Any
          %e = call getfield(%o1, 1)::Any
          %g = call getfield(%o2, 1)::Any
          %r = call tuple(%d, %e, %g)::Tuple{Any,Any,Any}
          return %r
        }"""
    @test left(getfield, t) == 2
    ir = parse_ir(t)
    @test sameruns(ir, runpass(sroa!, ir), [Any[nothing, c, (1,), 2] for c in (true, false)]) === nothing
end

@testset "a join without an answer is asked once" begin
    # Otherwise n reads behind n joins take n^2 steps.
    text = """
        func(%f, %c::Bool, %x::Any, %y::Any) {
          %a = call tuple(%x)::Tuple{Any}
          %b = call tuple(%y)::Tuple{Any}
          CHOICE
          if ^X %c {
            exit ^X (%o)
          } else {
            exit ^X (nothing)
          }
          out %q::Union{Nothing,Tuple{Any}}
          %p = refine %q::Tuple{Any}
          %r = call getfield(%p, 1)::Any
          return %r
        }"""
    function isremembered(ir)
        p, i = Plan(ir, passstate()), findlast(i -> iscallto(Plan(ir), i, getfield), 1:nrows(ir.body))
        s = Compiler.FieldScan(p, passstate().lattice, false, nothing, false, false, false)
        q, T = Compiler.Question(Compiler.FIELD, 1, nothing), Tuple{Any}
        @test Compiler.ask!(s, q, operand(p, i, 2), T, i) === NOVALUE
        return Compiler.known(s.walk, q, Compiler.definition(p, operand(p, i, 2)), T) != 0
    end
    ir = parse_ir(replace(text, "CHOICE" => "%o = call Core.ifelse(%c, %a, %b)::Tuple{Any}"))
    @test isremembered(ir) # the answer would be an `ifelse` with an operand that is undefined
    ir = parse_ir(replace(text, "CHOICE" => "if ^Y %c {\nexit ^Y (%a)\n} else {\nexit ^Y (%b)\n}\nout %o::Tuple{Any}"))
    @test left(getfield, exact_text(ir)[1]; objects=exact_text(ir)[2]) == 0
    colors = addcolumn!(ir, Column(:color, 0; canreplace=(old, new) -> old == new))
    colors.values[Compiler.UnifiedIR.outs(ir.body, 7)] .= 1 # no new column can stand beside `%o`
    @test isremembered(ir)
end

@testset "a join that is not reached from everywhere" begin
    @test left(getfield, """
        func(%f, %c::Bool, %x::Int, %t::Tuple{Int}) {
          if ^X %c {
            %a = new Two(1)::Two
            %b = call getfield(%a, :b)::Any
            exit ^X (%t)
          } else {
            %d = call tuple(%x)::Tuple{Int}
            exit ^X (%d)
          }
          out %o::Tuple{Int}
          %e = call getfield(%o, 1)::Int
          return %e
        }""") == 0
end

@testset "one join, read as two types" begin
    # What is known for `Tuple{Any,Int}` says nothing about a `Two` in the same place.
    text = """
        func(%f, %c::Bool, %x::Any, %y::Int) {
          if ^X %c {
            %a = call tuple(%x, 1)::Tuple{Any,Int}
            exit (%a)
          } else {
            %b = new Two(%y, 2)::Two
            exit (%b)
          }
          out %o::Any
          if ^Y %c {
            %p = refine %o::Tuple{Any,Int}
            %d = call getfield(%p, 1)::Any
            exit (%d)
          } else {
            %q = refine %o::Two
            %e = call getfield(%q, 1)::Any
            exit (%e)
          }
          out %h::Any
          return %h
        }"""
    @test becomes(text, replace(text, r" *%d = .*\n" => "", r" *%e = .*\n" => "", "(%d)" => "(%x)", "(%e)" => "(%y)"), (true, "s", 3), (false, "s", 3))
    # the same where each type has two sources, so that there are columns
    two(a, b) = "if ^Z %e {\n %a = $a\n exit ^X (%a)\n } else {\n %b = $b\n exit ^X (%b)\n }\n unreachable"
    text = """
        func(%f, %c::Bool, %e::Bool, %x::Any, %y::Int) {
          if ^X %c {
            $(two("call tuple(%x, 1)::Tuple{Any,Int}", "call tuple(%y, 2)::Tuple{Int,Int}"))
          } else {
            $(replace(two("new Two(%y, 2)::Two", "new Two(%x, 2)::Two"), "%a" => "%g", "%b" => "%h", "^Z" => "^V"))
          }
          out %o::Any
          if ^Y %c {
            %p = refine %o::Tuple{Any,Int}
            %d = call getfield(%p, 1)::Any
            exit (%d)
          } else {
            %q = refine %o::Two
            %r = call getfield(%q, 1)::Any
            exit (%r)
          }
          out %z::Any
          return %z
        }"""
    ir = parse_ir(text)
    @test left(getfield, text) == 0
    @test sameruns(ir, runpass(sroa!, ir), [Any[nothing, c, e, "s", 3] for c in (true, false) for e in (true, false)]) === nothing
end

@testset "is there work for `mutable!`?" begin
    work(rows) = (st = passstate(); sroa!(Plan(parse_ir("func(%f, %x::Any, %y::Cell) {\n $rows\n return nothing\n}"), st), st))
    new = "%a = new Cell(%x)::Cell"
    @test work("$new\n %b = call getfield(%a, :x)::Any") && work("$new\n %b = call setfield!(%a, :x, 1)::Any")
    @test !work(new) && !work("%b = call getfield(%y, :x)::Any") && !work("%a = new Two(%x)::Two\n %b = call getfield(%a, :a)::Any")
end

@testset "unordered bodies" begin
    f(rows) = "func(%f, %x::Any, %y::Int) unordered {\n $rows\n %r = call note(%b)::Int\n return %r\n}"
    @test left(getfield, f("%a = call tuple(%x, %y)::Tuple{Any,Int}\n %b = call getfield(%a, 2)::Int")) == 0
    # The read waits for a `new` that may throw, and one that finds no value throws at another time.
    @test left(getfield, f("%a = new Some{Int}(%x)::Some{Int}\n %b = call getfield(%a, 1)::Int")) == 1
    @test left(getfield, f("%a = new Two(%x)::Two  [flag=$(Compiler.IR_FLAG_NOTHROW)]\n %b = call getfield(%a, 2)::Any")) == 1
    @test left(getfield, f("%a = new Two(%x)::Two  [flag=$(Compiler.IR_FLAG_NOTHROW)]\n %b = call getfield(%a, 1)::Any")) == 0
    # so does one that waits for its type
    @test left(getfield, f("%T = call note(%y)::Core.Const(Two)\n %a = new %T(%x)::Two  [flag=$(Compiler.IR_FLAG_NOTHROW)]\n %b = call getfield(%a, 1)::Any")) == 1
    ex = Expr(:foreigncall, HOLE, Cvoid, Core.svec(), 0, QuoteNode(:ccall))
    for (T, kept) in ("Two" => "%x", "%T" => "%a")
        t(kept) = "func(%f, %p::Ptr{Cvoid}, %x::Any, %y::Int) unordered {\n %T = call note(%y)::Core.Const(Two)\n %a = new $T(%x)::Two  [flag=$(Compiler.IR_FLAG_NOTHROW)]\n" *
            " %r = foreigncall &1 (%p, $kept)::Nothing\n return %r\n}"
        @test becomes(t("%a"), t(kept); objects=Any[ex])
    end
end

@testset "loops" begin
    # the value of the last iteration is not that of this one
    before = """
        func(%f, %n::Int, %x::Int) {
          %a = call tuple(%x)::Tuple{Int}
          loop ^L (%n, %a) {
            param %i::Int, %p::Tuple{Int}
            %b = call note(%i)::Int
            %d = call getfield(%p, 1)::Int
            %e = call note(%d)::Int
            %q = call tuple(%b)::Tuple{Int}
            %c = call ===(%i, 0)::Bool
            if ^X %c {
              exit ^L (%e)
            } else {
              %j = call -(%i, 1)::Int
              continue ^L (%j, %q)
            }
            unreachable
          }
          out %o::Int
          return %o
        }"""
    after = replace(before, "param %i::Int, %p::Tuple{Int}" => "param %i::Int, %p::Tuple{Int}, %d::Int", "(%n, %a)" => "(%n, %a, %x)",
        "(%j, %q)" => "(%j, %q, %b)", r"\n *%d = .*" => "")
    @test becomes(before, after, (3, 9); types=true)
    # nor one that stands before the read
    moved = replace(before, r"\n *%q = .*" => "", "%d = call" => "%q = call tuple(%b)::Tuple{Int}\n %d = call")
    @test becomes(moved, replace(after, r"\n *%q = .*" => "", "%e = call" => "%q = call tuple(%b)::Tuple{Int}\n %e = call"), (3, 9))
    # an outer value may take the place of the parameter, a parameter of the same loop may not
    outer = replace(before, "%q = call tuple(%b)" => "%q = call tuple(%x)")
    @test becomes(outer, replace(outer, r"\n *%d = .*" => "", "note(%d)" => "note(%x)"), (3, 9))
    own = replace(before, "%q = call tuple(%b)" => "%q = call tuple(%i)")
    @test becomes(own, replace(after, "%q = call tuple(%b)" => "%q = call tuple(%i)", "(%j, %q, %b)" => "(%j, %q, %i)"), (3, 9))
    # the field goes round
    round = replace(before, "%q = call tuple(%b)" => "%q = call tuple(%d)")
    @test becomes(round, replace(after, "%q = call tuple(%b)" => "%q = call tuple(%d)", "(%j, %q, %b)" => "(%j, %q, %d)"), (3, 9))
    # a loop with two regions: each has a column, and the first one is also fed by the operation
    @test becomes("""
        func(%f, %n::Int, %x::Any) {
          %a = call tuple(%x)::Tuple{Any}
          loop ^L (%n, %a) {
            param %i::Int, %p::Tuple{Any}
            continue ^L.2 (%i, %p)
          } also {
            param %k::Int, %q::Tuple{Any}
            %d = call getfield(%q, 1)::Any
            %e = call note(%d)::Int
            %c = call ===(%k, 0)::Bool
            if ^X %c {
              exit ^L (%e)
            } else {
              %j = call -(%k, 1)::Int
              %r = call tuple(%e)::Tuple{Int}
              continue ^L (%j, %r)
            }
            unreachable
          }
          out %o::Int
          return %o
        }""", """
        func(%f, %n::Int, %x::Any) {
          %a = call tuple(%x)::Tuple{Any}
          loop ^L (%n, %a, %x) {
            param %i::Int, %p::Tuple{Any}, %p1::Any
            continue ^L.2 (%i, %p, %p1)
          } also {
            param %k::Int, %q::Tuple{Any}, %d::Any
            %e = call note(%d)::Int
            %c = call ===(%k, 0)::Bool
            if ^X %c {
              exit ^L (%e)
            } else {
              %j = call -(%k, 1)::Int
              %r = call tuple(%e)::Tuple{Int}
              continue ^L (%j, %r, %e)
            }
            unreachable
          }
          out %o::Int
          return %o
        }""", (2, "abc"))
    # what a handler is given comes from a `stash`
    @test stays("""
        func(%f, %x::Int) {
          %a = call tuple(%x)::Tuple{Int}
          try ^T (undef, %a) {
            %b = call mayfail(%x)::Int
            exit ^T (%b)
          } catch {
            param %exc, %p::Tuple{Int}
            %d = call getfield(%p, 1)::Int
            exit ^T (%d)
          }
          out %o::Int
          return %o
        }""", (3,), (4,))
end

@testset "comparisons" begin
    U = "Union{Nothing,Int}"
    for (cmp, a, b) in (("===(%o, nothing)", false, true), ("===(nothing, %o)", false, true), ("isa(%o, Int)", true, false))
        @test becomes("""
            func(%f, %c::Bool, %x::Int) {
              if ^X %c {
                exit (%x)
              } else {
                exit (nothing)
              }
              out %o::$U
              %d = call $cmp::Bool
              return %d
            }""", """
            func(%f, %c::Bool, %x::Int) {
              if ^X %c {
                exit (%x, $a)
              } else {
                exit (nothing, $b)
              }
              out %o::$U, %d::Bool
              return %d
            }""", (true, 1), (false, 1))
        @test becomes("func(%f, %c::Bool, %x::Int) {\n %o = call Core.ifelse(%c, %x, nothing)::$U\n %d = call $cmp::Bool\n return %d\n}",
            "func(%f, %c::Bool, %x::Int) {\n %o = call Core.ifelse(%c, %x, nothing)::$U\n %d = call Core.ifelse(%c, $a, $b)::Bool\n return %d\n}",
            (true, 1), (false, 1))
    end
    @test left(isdefined, sources("call tuple(%y)::Tuple{Int}", "refine nothing::Nothing", "Union{Nothing,Tuple{Int}}", "%d = call isdefined(%o, 1)::Bool\n return %d")) == 0
    # by the types alone, also for what SROA has made better
    @test becomes(sources("new Two(%y, 1)::Two", "new Two(2.5, 1)::Two", "Two", "%d = call getfield(%o, :a)::Any\n %e = call ===(%d, \"s\")::Bool\n return %e"), """
        func(%f, %c::Bool, %x::Any, %y::Int) {
          if ^X %c {
            %a = new Two(%y, 1)::Two
            exit (%a, %y)
          } else {
            %b = new Two(2.5, 1)::Two
            exit (%b, 2.5)
          }
          out %o::Two, %d::Union{Float64,Int}
          return false
        }""", (true, "s", 1), (false, "s", 1); types=true)
    # not if it throws, if a source does not say, or if it is not a `Union`
    @test stays("func(%f, %c::Bool, %x::Int, %y::Any) {\n %o = call Core.ifelse(%c, %x, nothing)::$U\n %d = call isa(%o, %y)::Bool\n return %d\n}", (true, 1, Int), (true, 1, 1))
    @test stays("func(%f, %c::Bool, %x::Any) {\n %o = call Core.ifelse(%c, %x, nothing)::Union{Nothing,Int,Any}\n %d = call ===(%o, nothing)::Bool\n return %d\n}", (true, nothing))
    # the comparison is one of its own sources
    @test becomes("""
        func(%f, %n::Int) {
          loop ^L (%n, 1) {
            param %i::Int, %z::Union{Bool,Int}
            %d = call isa(%z, Int)::Bool
            %c = call ===(%i, 0)::Bool
            if ^X %c {
              exit ^L (%d)
            } else {
              %j = call -(%i, 1)::Int
              continue ^L (%j, %d)
            }
            unreachable
          }
          out %o::Bool
          return %o
        }""", """
        func(%f, %n::Int) {
          loop ^L (%n, 1, true) {
            param %i::Int, %z::Union{Bool,Int}, %d::Bool
            %c = call ===(%i, 0)::Bool
            if ^X %c {
              exit ^L (%d)
            } else {
              %j = call -(%i, 1)::Int
              continue ^L (%j, %d, false)
            }
            unreachable
          }
          out %o::Bool
          return %o
        }""", (0,), (1,), (2,))
end

@testset "`ifelse`, `typeassert` and other calls" begin
    f(c, x, y; C="Bool") = "func(%f, %c::$C, %x::Int, %y::Int) {\n %d = call Core.ifelse($c, $x, $y)::Int\n return %d\n}"
    done(x) = "func(%f, %c::Bool, %x::Int, %y::Int) {\n return $x\n}"
    @test becomes(f("true", "%x", "%y"), done("%x"), (true, 1, 2)) && becomes(f("false", "%x", "%y"), done("%y"), (true, 1, 2))
    @test becomes(f("%c", "%x", "%x"), done("%x"), (true, 1, 2))
    @test stays(f("%c", "%x", "%y"), (true, 1, 2)) && stays(f("%c", "%x", "%x"; C="Any"), (true, 1, 2), (0, 1, 2)) && stays(f("1", "%x", "%x"), (true, 1, 2))
    # objects through an `ifelse`, and through one that is new
    @test becomes("""
        func(%f, %c::Bool, %x::Int, %y::Any) {
          %a = call tuple(%x)::Tuple{Int}
          %b = call tuple(%y)::Tuple{Any}
          %p = call tuple(%a)::Tuple{Tuple{Int}}
          %q = call tuple(%b)::Tuple{Tuple{Any}}
          %o = call Core.ifelse(%c, %p, %q)::Union{Tuple{Tuple{Int}},Tuple{Tuple{Any}}}
          %d = call getfield(%o, 1)::Tuple{Any}
          %e = call getfield(%d, 1)::Any
          return %e
        }""", """
        func(%f, %c::Bool, %x::Int, %y::Any) {
          %a = call tuple(%x)::Tuple{Int}
          %b = call tuple(%y)::Tuple{Any}
          %p = call tuple(%a)::Tuple{Tuple{Int}}
          %q = call tuple(%b)::Tuple{Tuple{Any}}
          %o = call Core.ifelse(%c, %p, %q)::Union{Tuple{Tuple{Int}},Tuple{Tuple{Any}}}
          %d = call Core.ifelse(%c, %a, %b)::Tuple{Any}
          %e = call Core.ifelse(%c, %x, %y)::Any
          return %e
        }""", (true, 1, 2), (false, 1, 2))
    # one side is ruled out
    @test left(getfield, "func(%f, %c::Bool, %x::Int) {\n %a = call tuple(%x)::Tuple{Int}\n %o = call Core.ifelse(%c, %a, nothing)::Union{Nothing,Tuple{Int}}\n %p = refine %o::Tuple{Int}\n %d = call getfield(%p, 1)::Int\n return %d\n}") == 0
    # the same if the other side is a join
    for xs in ("%o, nothing", "nothing, %o")
        @test left(getfield, """
            func(%f, %c::Bool, %x::Int, %y::Int) {
              if ^X %c {
                %a = call tuple(%x)::Tuple{Int}
                exit ^X (%a)
              } else {
                %b = call tuple(%y)::Tuple{Int}
                exit ^X (%b)
              }
              out %o::Tuple{Int}
              %q = call Core.ifelse(%c, $xs)::Union{Nothing,Tuple{Int}}
              %p = refine %q::Tuple{Int}
              %d = call getfield(%p, 1)::Int
              return %d
            }""") == 0
    end
    # the call stays to throw
    @test becomes("func(%f, %x::Any) {\n %a = call typeassert(%x, Int)::Int\n %b = call note(%a)::Int\n return %b\n}",
        "func(%f, %x::Any) {\n %a = call typeassert(%x, Int)::Int\n %r = refine %x::Int\n %b = call note(%r)::Int\n return %b\n}", (1,), ("s",); types=true)
    @test becomes("""
        func(%f, %x::Int) {
          %v = call Core.svec(%x, 7)::Core.SimpleVector
          %a = call Core._svec_ref(%v, 2)::Any
          %b = call Core._svec_ref(Core.svec(3, 4), 1)::Any
          %d = call Core._svec_ref(%v, %x)::Any
          %c = call tuple(%a, %b)::Tuple{Any,Any}
          return %c
        }""", """
        func(%f, %x::Int) {
          %v = call Core.svec(%x, 7)::Core.SimpleVector
          %d = call Core._svec_ref(%v, %x)::Any
          %c = call tuple(7, 3)::Tuple{Any,Any}
          return %c
        }""", (1,))
    # tuples that are splatted
    @test becomes("""
        func(%f, %x::Int, %t::Tuple{Int,Any}, %v::Vector{Any}, %w::Tuple{Vararg{Int}}) {
          %a = call tuple(%x, 7)::Tuple{Int,Int}
          %b = call Core._apply_iterate(iterate, tuple, %a, %t, %v, %w)::Any
          return %b
        }""", """
        func(%f, %x::Int, %t::Tuple{Int,Any}, %v::Vector{Any}, %w::Tuple{Vararg{Int}}) {
          %a = call tuple(%x, 7)::Tuple{Int,Int}
          %1 = call Core.svec(%x, 7)::Core.SimpleVector
          %2 = call getfield(%t, 1)::Int
          %3 = call getfield(%t, 2)::Any
          %4 = call Core.svec(%2, %3)::Core.SimpleVector
          %b = call Core._apply_iterate(iterate, tuple, %1, %4, %v, %w)::Any
          return %b
        }""", (1, (2, "s"), Any[3], (4, 5)); types=true)
    # flags that the operands now allow
    ir = runpass(sroa!, parse_ir("func(%f, %x::Int) {\n %a = call tuple(%x)::Tuple{Int}\n %b = call getfield(%a, 1)::Any\n %c = new Some{Int}(%b)::Some{Int}\n return %c\n}"))
    @test Compiler.has_flag(rowflag(ir, 4), Compiler.IR_FLAGS_REMOVABLE)
end

struct Pair2{A,B}
    x::Any
end
const PairInt{B} = Pair2{Int,B}
static1(::Some{T}) where {T} = T
static2(::Type{Some{T}}) where {T} = T
static3(::Pair2{A,B}) where {A,B} = A
static4(::Pair2{T,T}) where {T} = T
static5(::Some{T}, ::Some{T}) where {T} = T
static6(::Some{Vector{T}}) where {T} = T
static7(::Vararg{Some{T}}) where {T} = T
static8(::Type{Pair2{Int,B}}) where {B} = B
static9(::Pair2{T,Any}) where {T} = T
"Is there still a static parameter that `_compute_sparams` finds?"
function asksmethod(ir::IR)
    p = Plan(ir)
    isfound(x) = isrow(x) && iscallto(p, rowof(x), Core._compute_sparams)
    return any(i -> iscallto(p, i, Core._svec_ref) && isfound(operand(ir.body, i, 2)), 1:nrows(ir.body))
end
@testset "static parameters" begin
    text(f, C, args) = """
        func(%f, %t::DataType, %x::Any) {
          %T = call Core.apply_type($C, %t)::Any
          %o = new %T(%x)::Any
          %s = call Core._compute_sparams(&1, $f, $args)::Core.SimpleVector
          %r = call Core._svec_ref(%s, 1)::Any
          return %r
        }"""
    for (f, C, args, known) in ((static1, "Some", "%o", true), (static2, "Some", "%T", true),
                                (static8, "PairInt", "%T", true),
                                (static9, "PairInt", "%o", false),      # `%t` is the other parameter
                                (static3, "PairInt", "%o", false),      # two of them
                                (static4, "PairInt", "%o", false),      # is it `%t`, or the equal type in the other place?
                                (static5, "Some", "%o, %o", false),
                                (static6, "Some", "%o", false),         # the element type of `%t`
                                (static7, "Some", "%o", false))
        t = text(f, C, args)
        objects = Any[only(methods(f))]
        ir = parse_ir(t; objects)
        @test asksmethod(runpass(sroa!, ir)) == !known
        x = f === static6 ? Vector{Int} : f === static9 ? Any : Int
        @test sameruns(ir, runpass(sroa!, ir), (Any[nothing, x, f === static6 ? [1] : 1],)) === nothing
    end
end

struct Bounded{A,B<:A} end
const BoundedVector{S} = Bounded{S,Vector}
const Once{S} = Tuple{S}
const Twice{S} = Tuple{S,Vector{S}}
const Missing{S} = Tuple{S,Union{S,B}} where B
equal1(::Val{T}) where {T} = T
equal2(::Type{Array{T}}) where {T} = T
equal3(::Type{Twice{T}}) where {T} = T
equal4(::Type{Once{T}}) where {T>:(Tuple{S} where S)} = T
equal5(::Bounded{T}) where {T} = T
equal6(::Type{Tuple{T,Any}}) where {T} = T
equal7(::Type{Array{T,N} where N}) where {T} = T
equal8(::Type{Bounded{T}}) where {T} = T
unknown8(@nospecialize(x)) = equal8(Bounded{x})
@testset "a type parameter that is only equal" begin
    text(f, C, x, args) = """
        func(%f, %t::$x) {
          %T = call Core.apply_type($C, %t)::Any
          %o = new %T()::Any
          %s = call Core._compute_sparams(&1, $f, $args)::Core.SimpleVector
          %r = call Core._svec_ref(%s, 1)::Any
          return %r
        }"""
    W = Union{S1,S2} where {S1<:Int,S2<:Int} # `Val{W}` is `Val{Int}`, because that is there already
    @test W !== Int && Val{W} === Val{Int} && equal1(Val{W}()) === Int
    for (f, C, x, args, found, t) in ((equal1, "Val", "Any", "%o", true, W), (equal1, "Val", "Any", "%o", true, 1),
                                      (equal2, "Array", "Any", "%T", true, W), (equal7, "Array", "Any", "%T", true, W),
                                      (equal1, "Val", "Int", "%o", true, 1),
                                      (equal3, "Twice", "Any", "%T", false, Type),
                                      (equal4, "Once", "Any", "%T", false, Tuple{Any}),
                                      (equal5, "BoundedVector", "Any", "%o", false, Union{Vector{T},T} where T>:Int),
                                      (equal6, "Missing", "Any", "%T", false, Any))
        before = text(f, C, x, args)
        args == "%T" && (before = replace(before, r".* = new .*\n" => ""))
        ir = parse_ir(before; objects=Any[only(methods(f))])
        new = runpass(sroa!, ir)
        @test asksmethod(new) == !found
        @test sameruns(ir, new, (Any[nothing, t],)) === nothing
        # It is the object that a call finds, not only an equal one.
        P = Core.apply_type(getglobal(@__MODULE__, Symbol(C)), t)
        want = Base.invokelatest(f, args == "%T" ? P : P.instance)
        @test interpret(new, Any[nothing, t]).value === want
        x == "Int" && @test left(Core._svec_ref, before; objects=Any[only(methods(f))]) == 0 # what is no type is the same object
    end
    # The bound of the parameter that `Bounded{T}` leaves out names `T`. `_compute_sparams` answers with a marker then, so the value has
    # to come from the type.
    ir = parse_ir("""
        func(%f, %t::Any) {
          %T = call Core.apply_type(Bounded, %t)::Any
          %s = call Core._compute_sparams(&1, equal8, %T)::Core.SimpleVector
          %r = call Core._svec_ref(%s, 1)::Any
          return %r
        }"""; objects=Any[only(methods(equal8))])
    new = runpass(sroa!, ir)
    @test !asksmethod(new)
    for t in (Vector, Int, AbstractArray, NTuple{2})
        @test interpret(new, Any[nothing, t]).value === t
        @test Base.invokelatest(unknown8, t) === t
    end
end

@testset "what a foreigncall preserves" begin
    ex = Expr(:foreigncall, HOLE, Cvoid, Core.svec(Any), 0, QuoteNode(:ccall))
    f(rows, preserved) = "func(%f, %p::Ptr{Cvoid}, %x::Any, %y::Any) {\n $rows\n %r = foreigncall &1 (%p, %x, $preserved)::Nothing\n return %r\n}"
    objects = Any[ex]
    t = "%a = call tuple(%x, 1, %y)::Tuple{Any,Int,Any}"
    n = "%b = new Some{Any}(%y)::Some{Any}"
    m = "%c = new Cell(%y)::Cell"
    i = "%d = call tuple(1)::Tuple{Int}"
    @test becomes(f("$t\n$n", "%a, %y, %b"), f("$t\n$n", "%x, %y, %y, %y"); objects)
    @test stays(f(m, "%c"); objects)
    @test stays(f(i, "%d"); objects)
    @test becomes(f("$t\n$i", "%a, %d"), f("$t\n$i", "%x, %y"); objects)
end

@testset "the scope" begin
    text(scope) = """
        func(%f, %x::Any) {
          try ^A (%x) {
            try ^B ($scope) {
              try ^C (undef) {
                %a = call Core.current_scope()::Any
                %b = call mayfail(%a)::Int
                exit ^C
              } catch {
                param %exc
                exit ^C
              }
              exit ^B
            } catch {
              param %exc2
              %c = call Core.current_scope()::Any
              %d = call note(%c)::Int
              exit ^B
            }
            exit ^A
          }
          %e = call Core.current_scope()::Any
          return %e
        }"""
    without(t, a, c) = replace(t, r" *%a = .*\n" => "", r" *%c = .*\n" => "", "mayfail(%a)" => "mayfail($a)", "note(%c)" => "note($c)")
    for (scope, a) in ("undef" => "%x", "5" => "5")
        @test becomes(text(scope), without(text(scope), a, "%x"), (3,))
    end
end

const Dict1 = Base.PersistentDict{Symbol,Int}
@testset "`KeyValue`" begin
    instance(f, types...) = calledinstance(f, types)
    objects = Any[instance(KeyValue.set, Type{Dict1}, Nothing, Symbol, Int), instance(KeyValue.set, Dict1, Symbol, Int), instance(KeyValue.get, Dict1, Symbol)]
    text(key, get="invoke &3 KeyValue.get(%b, $key)"; set="invoke &2 KeyValue.set(%a, :b, 2)", k="%k") = """
        func(%f, %k::Symbol, %x::Int) {
          %a = invoke &1 KeyValue.set(Dict1, nothing, $k, %x)::Dict1
          %b = $set::Dict1
          %c = $get::Union{Nothing,Some{Int}}
          %d = refine %c::Some{Int}
          %e = call getfield(%d, :value)::Int
          return %e
        }"""
    gets(t) = left(getfield, t; objects)
    @test gets(text(":b")) == 0 && gets(text(":a"; k=":a")) == 0
    @test becomes(text(":b"), replace(text(":b", "new Some{Int}(2)"; ), "%d = refine %c::Some{Int}" => "%d = refine %c::Some{Int}", r" *%e = .*\n" => "", "return %e" => "return 2",
        "new Some{Int}(2)::Union{Nothing,Some{Int}}" => "new Some{Int}(2)::Some{Int}"), (:a, 1); objects, types=true, native=false)
    @test gets(text(":b", "call KeyValue.get(%b, :b)")) == 0
    # it is not known whether the keys are equal: right for `k === :b` too
    for key in ("%k", ":a")
        @test gets(text(key)) == 1
    end
    ir = parse_ir(text("%k"); objects)
    @test sameruns(ir, runpass(sroa!, ir), (Any[nothing, :b, 1], Any[nothing, :c, 1]); native=false) === nothing
    # a deleted key, a set that is a dynamic call
    @test gets(text(":b"; set="call KeyValue.set(%a, :b)")) == 1
    @test gets(text(":b"; set="call KeyValue.set(%a, :b, 2)")) == 0
    # a value that only fits into the `Some{Int}` once it is converted
    @test gets(text(":b"; set="call KeyValue.set(%a, :b, 2.0)")) == 1
    # The same behind a join, where the other side does have an answer
    joined(key) = """
        func(%f, %c::Bool, %k::Symbol) {
          if ^X %c {
            %a = invoke &1 KeyValue.set(Dict1, nothing, :a, 1)::Dict1
            %b = invoke &2 KeyValue.set(%a, $key, 2)::Dict1
            exit ^X (%b)
          } else {
            %e = invoke &1 KeyValue.set(Dict1, nothing, :a, 5)::Dict1
            exit ^X (%e)
          }
          out %d::Dict1
          %g = invoke &3 KeyValue.get(%d, :a)::Union{Nothing,Some{Int}}
          %s = refine %g::Some{Int}
          %v = call getfield(%s, :value)::Int
          return %v
        }"""
    for (key, n) in ("%k" => 1, ":b" => 0, ":a" => 0)
        @test gets(joined(key)) == n
        ir = parse_ir(joined(key); objects)
        @test sameruns(ir, runpass(sroa!, ir), (Any[nothing, true, :a], Any[nothing, true, :b], Any[nothing, false, :a]); native=false) === nothing
    end
    # In a loop, the key that was set in the last iteration is not that of this one. The first one has no collection.
    loop(key) = """
        func(%f, %ks::Tuple{Symbol,Symbol,Symbol}, %k0::Symbol) {
          loop ^L (undef, 1, 0) {
            param %d::Dict1, %i::Int, %n::Int
            %k = call getfield(%ks, %i)::Symbol
            %known = call identity(:a)::Core.Const(:a)
            %isfirst = call ===(%i, 1)::Bool
            if ^X %isfirst {
              exit ^X (0)
            } else {
              %g = invoke &3 KeyValue.get(%d, $key)::Union{Nothing,Some{Int}}
              %has = call isa(%g, Some{Int})::Bool
              %m = call note(%has)::Int
              exit ^X (%m)
            }
            out %o::Int
            %e = invoke &1 KeyValue.set(Dict1, nothing, $key, %i)::Dict1
            %j = call Core.Intrinsics.add_int(%i, 1)::Int
            %islast = call ===(%i, 3)::Bool
            if ^Y %islast {
              return %o
            } else {
              continue ^L (%e, %j, %o)
            }
            unreachable
          }
          unreachable
        }"""
    args = Any[Any[nothing, ks, :a] for ks in ((:a, :b, :c), (:a, :a, :a))]
    for (key, left) in ("%k" => 1, "%known" => 0, "%k0" => 0, ":a" => 0)
        ir = parse_ir(loop(key); objects)
        new = runpass(sroa!, ir)
        @test count(i -> kind(new.body, i) === K_INVOKE && auxvalue(new.body, i) === objects[3], 1:nrows(new.body)) == left
        @test sameruns(ir, new, args; native=false) === nothing
    end
end
function seenbefore(ks)
    local d
    n = 0
    for i in 1:length(ks)
        k = ks[i]
        i > 1 && (n += haskey(d, k))
        d = Base.PersistentDict(i > 1 ? d : EMPTYDICT, k, i)
    end
    return n
end
const EMPTYDICT = Base.PersistentDict{Int,Int}()
@testset "`PersistentDict` in a loop" begin
    @test seenbefore([1, 2, 3, 4]) == 0
    @test withpasses(() -> sourceruns(seenbefore, [1, 2, 3, 4]); inline=:today, sroa=:new) === nothing
end

@testset "random programs" begin
    out = randomruns(sroa!, 1:60)
    @test out.run == 60
    out = randomruns(sroa!, 1:60; marks=true)
    @test out.run == 60
    seeds = @isdefined(SEEDS) ? SEEDS : 1:200
    for marks in (false, true)
        out = objectruns(sroa!, seeds; marks)
        @test out.changed > length(seeds) / 2
    end
end
