# This file is a part of Julia. License is MIT: https://julialang.org/license

# Programs with unordered regions written by hand, one for each thing that a pass can get wrong or has
# to achieve. What must not happen says the judge; `want` is what has to be left: the number of calls of a function, or
# of rows of a kind. All have the parameters of `HEADER`. SROA and dead code run until nothing changes.

struct Example
    name::String
    want::Vector{Pair{Any,Int}}
    text::String
    columns::Vector{Column}
    seeds::Int       # 0: it is not run, because it waits for itself, does not end, or calls what does not exist
end
const EXAMPLES = Example[]
example(name, text, want...; columns=Column[], run=true) = push!(EXAMPLES, Example(name, collect(Pair{Any,Int}, want), text, columns, run ? 3 : 0))
const HEADER = "func(%c::Bool, %d::Bool, %n::Int, %k::Int, %m::Cell) unordered {\n"
const ORDERED = replace(HEADER, " unordered" => "")

"Sequences of ticks: all conditions; and values for which `risky` and `strict` throw, in `%n`, in `%k`, in both."
function inputs(ticks)
    return function ()
        global counter = 5
        cell = Cell(4, nothing, 1)
        return [(x..., cell) for x in ticks]
    end
end
const TICKS = [inputs([(true, true, 1, 2), (false, true, 4, 5), (true, false, 5, 1), (false, false, 2, 4), (true, true, 7, 8)]),
    inputs([(true, true, 3, 2)]), inputs([(false, true, 1, 1), (true, false, 4, 3)]), inputs([(false, true, 3, 6)]), inputs([(true, true, 6, 3)])]

#######################
# what SROA has to do #
#######################

example("a tuple through a guard", HEADER * """
    %x = call getfield(%o, 1)
    %t = call getfield(%o, 2)
    if %c unordered {
      %e = call emit(:a, %n)
      %f = call tick(:b, %n)
      %p = call tuple(%e, %f)
      exit (%p)
    } else unordered {
      exit ((7, nothing))
    }
    out %o
    call tick(:c, %t, %x)
    return %x
  }""", tuple => 0, getfield => 0, :out => 2)
example("guards that pass each other's tuples", HEADER * """
    if %c unordered {
      %1 = call getfield(%r, 1)
      %2 = call tuple(%1, %k)
      exit (%2)
    } else unordered {
      exit ((1, 2))
    }
    out %l::Tuple{Int,Int}
    if %c unordered {
      exit ((3, 4))
    } else unordered {
      %3 = call getfield(%l, 2)
      %4 = call tuple(%3, %n)
      exit (%4)
    }
    out %r::Tuple{Int,Int}
    %5 = call getfield(%l, 1)
    %6 = call getfield(%r, 1)
    %z = call mix(%5, %6)
    return %z
  }""", tuple => 0, getfield => 0)
example("a chain of guards, each reads the struct and passes it on", HEADER * "%a0 = call tuple(%n, %k)\n" * join("""
    if $(isodd(k) ? "%c" : "%d") unordered {
      %x$k = call getfield(%a$(k-1), 1)
      %e$k = call emit(:e$k, %x$k)
      exit (%a$(k-1))
    } else unordered {
      %t$k = call tuple(%k, %e0)
      exit (%t$k)
    }
    out %a$k::Tuple{Int,Int}
    """ for k in 1:12) * """
    %e0 = call emit(:e0, %n)
    %r = call getfield(%a12, 1)
    return %r
  }""", tuple => 0, getfield => 0)
example("two reads of a union, each knows another part of its type", HEADER * """
    if %c unordered {
      %1 = call tuple(%n, nothing)
      exit (%1)
    } else unordered {
      %2 = call tuple(%k, true)
      exit (%2)
    }
    out %o
    if %c unordered {
      %3 = refine %o::Tuple{Int,Nothing}
      %4 = call getfield(%3, 1)
      exit (%4)
    } else unordered {
      %5 = refine %o::Tuple{Int,Bool}
      %6 = call getfield(%5, 1)
      exit (%6)
    }
    out %r
    return %r
  }""", tuple => 0, getfield => 0)
example("a union, used whole by an earlier row and in part by a later one", HEADER * """
    call tick(:a, %o)
    if %c unordered {
      exit (%n)
    } else unordered {
      exit (nothing)
    }
    out %o
    if %c unordered {
      %x = refine %o::Int
      call tick(:b, %x)
      exit
    } else unordered {
      exit
    }
    return %n
  }""", tick => 2)
example("a tuple in a tuple, through guards", HEADER * """
    if %c unordered {
      %1 = call tuple(%n, nothing)
      %2 = call tuple(%1, %k)
      exit (%2)
    } else unordered {
      %3 = call tuple(%k, nothing)
      %4 = call tuple(%3, %n)
      exit (%4)
    }
    out %o
    if %d unordered {
      %5 = call getfield(%o, 1)
      exit (%5)
    } else unordered {
      exit ((3, nothing))
    }
    out %p
    %r = call getfield(%p, 1)
    return %r
  }""", tuple => 0, getfield => 0)
example("SROA stops at an operation of a package", HEADER * """
    %s = ext delay(%t, (5, true))
    %x = call getfield(%s, 1)
    %b = call getfield(%s, 2)
    %y = call mix(%x, %n)
    %t = call tuple(%y, %c)
    call tick(:a, %b)
    return %x
  }""", tuple => 1, getfield => 2, delay => 1)

#########################################
# rule 3: a value and what it waits for #
#########################################

token(body) = HEADER * "%t = call tick(:first, %n)\n" * body * "\ncall tick(:second, %v)\nreturn %n\n}"
const SECOND = tick => 2
example("`===` by type", token("%v = call ===(%t, nothing)"), SECOND)
example("`isa` by type", token("%v = call isa(%t, Nothing)"), SECOND)
example("`ifelse` with a condition that is known by its type", token("%y = call yes(:y, %k)::Core.Const(true)\n%v = call Core.ifelse(%y, 1, 2)"), SECOND)
example("the condition of `ifelse`", token("%e = call ===(%t, nothing)\n%v = call Core.ifelse(%e, 1, 1)"), SECOND)
example("a field of a value that is known by its type", token("%b = call both(:b, 3)::Core.Const((3, nothing))\n%v = call getfield(%b, 2)"), SECOND)
example("the same, from a row that has no effect itself", token("%b = ext after((3, nothing), %t)\n%v = call getfield(%b, 2)"), SECOND)
example("a test through a join", token("""
    if %c unordered {
      exit (nothing)
    } else unordered {
      %b = call both(:b, %k)
      exit (%b)
    }
    out %o
    %v = call ===(%o, %t)"""), SECOND)
example("all exits agree, the condition waits", token("""
    %s = call ===(%t, nothing)
    if %s unordered {
      exit (1)
    } else unordered {
      exit (1)
    }
    out %v"""), SECOND)
example("all exits agree, an arm with an order has an effect", HEADER * """
    if %d unordered {
      exit (%c)
    } else {
      call tick(:first, %n)
      exit (%c)
    }
    out %v
    call tick(:second, %v)
    return %n
  }""", SECOND)
example("a block hands on what came from outside", HEADER * """
    block {
      call tick(:first, %n)
      exit (%c, %n)
    }
    out %v, %w
    call tick(:second, %v)
    call tick(:third, %w)
    return %n
  }""", tick => 3, :block => 1)
example("an `if` whose condition is known by its type", token("""
    %y = call yes(:y, %k)::Core.Const(true)
    if %y unordered {
      %v1 = call emit(:in, %k)
      exit (%v1)
    } else unordered {
      exit (1)
    }
    out %v"""), SECOND, :if => 1)
example("the same without `out` rows", HEADER * """
    %t = call tick(:first, %n)
    %s = call ===(%t, nothing)
    if %s unordered {
      call tick(:second, %k)
      exit
    } else unordered {
      exit
    }
    return %n
  }""", SECOND)
example("a source that never comes", token("""
    if %c unordered {
      %b = call risky(:b, 3)::Union{}
      exit (%b)
    } else unordered {
      %p = call tuple(%k, nothing)
      exit (%p)
    }
    out %o::Tuple{Int,Nothing}
    %v = call getfield(%o, 1)"""), SECOND)
example("which field it is", token("""
    %w = call Core.ifelse(%y, 1, 2)
    %y = call yes(:y, %k)::Core.Const(true)
    %p = call tuple(%n, %k)
    %v = call getfield(%p, %w)::Int"""), SECOND)
example("which type a check is for", token("""
    %T = call pairtype_token(:y, %k)::Core.Const(Tuple{Int,Nothing})
    %p = call tuple(%k, nothing)
    %q = call typeassert(%p, %T)::Tuple{Int,Nothing} [flag=0x478]
    %v = call getfield(%q, 1)"""), SECOND)
example("which type is made", token("""
    %T = call part_token(:y, %k)::Core.Const(Part)
    %p = new %T(%k, 1)::Part [flag=0x478]
    %v = call getfield(%p, 1)"""), SECOND)
example("which field of a mutable object it is", HEADER * """
    %y = call yes(:y, 1)::Core.Const(true)
    %i = call Core.ifelse(%y, 1, 2)
    %o = new Plain(%n, nothing)
    %v = call getfield(%o, %i)::Int
    call tick(:b, %v)
    return %n
  }""", tick => 1, yes => 1, getfield => 1)
example("which type a mutable object has", HEADER * """
    %T = call plain_token(:y, 1)::Core.Const(Plain)
    %o = new %T(%n, nothing)
    %v = call getfield(%o, :a)
    call tick(:b, %v)
    return %n
  }""", tick => 1, plain_token => 1, :new => 1)
example("whether a read of a mutable object checks its bounds", HEADER * """
    %y = call yes(:y, 1)
    %o = new Plain(%n, nothing)
    %v = call getfield(%o, :a, %y)
    call tick(:b, %v)
    return %n
  }""", tick => 1, yes => 1, getfield => 1)
example("which function reads a mutable object", HEADER * """
    %f = call getter_token(:y, 1)::Core.Const(getfield)
    %o = new Plain(%n, nothing)
    %v = call %f(%o, :a)::Int [flag=0x478]
    call tick(:b, %v)
    return %n
  }""", tick => 1, getter_token => 1, :new => 1)
example("a check of a token that holds", HEADER * """
    %a = call tick(:a, %n)
    %t = call typeassert(%a, Nothing) [flag=0x1]
    call tick(:b, %t)
    return %n
  }""", tick => 2, typeassert => 0)
example("a `foreigncall` waits for a token that it keeps", HEADER * """
    %a = call tick(:a, %n)
    %o = new Plain(%n, %a)
    %r = foreigncall SAFEPOINT (%o)::Nothing
    call tick(:b, %r)
    return %n
  }""", tick => 2, :new => 0)
example("the same in an ordered block that writes it", HEADER * """
    %a = call tick(:a, %n)
    block {
      %o = new Plain(%n, nothing)
      call setfield!(%o, :b, %a)
      %r = foreigncall SAFEPOINT (%o)::Nothing
      exit
    }
    return %n
  }""", tick => 1, :new => 0, setfield! => 0)
example("it waits for what the object was made of, also after a write", HEADER * """
    %a = call tick(:a, %n)
    block {
      %o = new Plain(%n, %a)
      call setfield!(%o, :b, nothing)
      foreigncall SAFEPOINT (%o)::Nothing
      exit
    }
    return %n
  }""", tick => 1, :new => 0, setfield! => 0)
example("which function it is", token("""
    %f = call getter_token(:y, %k)::Core.Const(getfield)
    %p = call tuple(%n, %k)
    %v = call %f(%p, 1)::Int [flag=0x478]"""), SECOND)
example("which function made what is read", token("""
    %f = call tuple_token(:y, %k)::Core.Const(tuple)
    %p = call %f(%n, %k)::Tuple{Int,Int} [flag=0x478]
    %v = call getfield(%p, 1)"""), SECOND, getfield => 1)
example("which element of an `svec`", token("""
    %i = call one_token(:y, %k)::Core.Const(1)
    %p = call Core.svec(%n, %k)
    %v = call Core._svec_ref(%p, %i)::Int"""), SECOND, Core._svec_ref => 1)
example("which side of an `ifelse` it is, where the type says it", token("""
    %y = call yes(:y, %k)::Core.Const(true)
    %p = call tuple(%n, %k)
    %i = call Core.ifelse(%y, %p, 3)::Tuple{Int,Int}
    %v = call getfield(%i, 1)"""), SECOND, getfield => 1)
example("which type a value has that comes through a join", token("""
    if %c unordered {
      %u = call tick(:u, %k)
      exit (%u)
    } else unordered {
      exit (3)
    }
    out %o
    %v = call isa(%o, Nothing)"""), tick => 3, isa => 1)
example("a write of an object by the name that it has outside, stored before all else", HEADER * """
    block ^B unordered {
      block {
        call setfield!(%o, :a, 7)
        %x = call getfield(%p, :a)
        exit (%x)
      }
      out %y
      call tick(:a, %y)
      %p = new Plain(%n, nothing)
      exit ^B (%p)
    }
    out %o
    return %n
  }""", tick => 1, setfield! => 0, getfield => 0, :new => 0)
example("a `foreigncall` waits for a token that was written into what it keeps", HEADER * """
    %a = call tick(:a, %n)
    %b = call tick(:b, %n)
    block {
      %o = new Plain(%n, %b)
      call setfield!(%o, :b, %a)
      foreigncall SAFEPOINT (%o)::Nothing
      call tick(:c, 1)
      exit
    }
    return %n
  }""", tick => 3, :new => 0, setfield! => 0)
example("which field of an object is written", HEADER * """
    %y = call yes(:y, 1)::Core.Const(true)
    %f = call Core.ifelse(%y, 1, 2)
    %o = new Plain(%n, nothing)
    block {
      call setfield!(%o, %f, 7)::Int
      %x = call getfield(%o, :a)
      exit (%x)
    }
    out %v
    call tick(:b, %v)
    return %n
  }""", tick => 1, yes => 1, setfield! => 1, getfield => 1)
example("which type an object has that a `foreigncall` keeps", HEADER * """
    %a = call tick(:a, %n)
    %T = call part_token(:T, %k)::Core.Const(Part)
    %o = new %T(%n, %a)
    %r = foreigncall SAFEPOINT (%o)::Nothing
    call tick(:b, %r)
    return %n
  }""", tick => 2, :new => 1)
example("an object that may fail and that a `foreigncall` keeps", HEADER * """
    %a = call tick(:a, %n)
    %v = call Core.ifelse(%c, %n, :no)::Union{Int,Symbol}
    %o = new Pair{Int,Nothing}(%v, %a)
    %r = foreigncall SAFEPOINT (%o)::Nothing
    call tick(:b, %r)
    return %n
  }""", tick => 2, :new => 1)
example("a `try` around unordered rows is a step, also if nothing throws", HEADER * """
    %t = call tick(:a, %n)
    try (undef) unordered {
      call setfield!(%m, :a, %n)
      call setfield!(%m, :b, %t)
      exit
    } catch unordered {
      param %e
      exit
    }
    return %n
  }""", :try => 1, tick => 1, setfield! => 2)
example("a step waits for a check that holds", HEADER * """
    %y = call yes(:y, %k)::Core.Const(true)
    block {
      throw_undef_if_not %y :x
      call tick(:a, %n)
      exit
    }
    return %n
  }""", yes => 1, tick => 1)
example("which type `isa` asks for", token("""
    %T = call typeof_token(:y, %k)::Core.Const(Int)
    if %c unordered {
      exit (3)
    } else unordered {
      exit (nothing)
    }
    out %o
    %v = call isa(%o, %T)"""), SECOND, isa => 1)
example("whether a read checks its bounds", token("""
    %y = call yes(:y, %k)::Core.Const(true)
    %p = call tuple(%n, %k)
    %v = call getfield(%p, 1, %y)::Int [flag=0x478]"""), SECOND)
example("a token through a loop", token("""
    block ^B {
      loop (0, %t) {
        param %i::Int, %u
        %j = call mix(%i, 1)
        %q = call Core.Intrinsics.slt_int(%i, 2)
        if %q {
          continue (%j, %u)
        } else {
          exit ^B (%u)
        }
        unreachable
      }
      unreachable
    }
    out %v"""), SECOND)

# Only a part of a value counts, so these may lose the order. A pass has to be able to do it.
example("another field of a tuple", token("%p = call tuple(%k, %t)\n%v = call getfield(%p, 1)"), tuple => 0, getfield => 0)
example("another element of an `svec`", token("%p = call Core.svec(%k, %t)\n%v = call Core._svec_ref(%p, 1)::Int"), Core.svec => 0)
example("the side that a constant condition drops", token("%v = call Core.ifelse(true, %k, %t)"), Core.ifelse => 0)
example("a guard with a constant condition", HEADER * """
    if true unordered {
      %1 = call emit(:a, %x)
      exit (%1)
    } else unordered {
      %2 = call emit(:b, %n)
      exit (%2)
    }
    out %o
    %x = call mix(%n, %k)
    return %o
  }""", :if => 0, :block => 0, emit => 1)
example("each guard decides the one that is stored before it", HEADER * join("""
    if $(k == 1 ? "true" : "%c$(k-1)") unordered {
      exit (true)
    } else unordered {
      exit (false)
    }
    out %c$k
    """ for k in 4:-1:1) * """
    call tick(:a, %c4)
    return %n
  }""", :if => 0, :out => 0)
example("`after` keeps what `ifelse` would drop", token("%w = call Core.ifelse(true, %k, %t)\n%v = ext after(%w, %k, %t)"), SECOND, after => 1)

#################
# rules 4 and 5 #
#################

example("an order through a read that nobody needs", HEADER * """
    %w = call setfield!(%m, :a, %k)
    %o = ext after(%m, %w)
    %r = call getfield(%o, :a)
    call tick(:a, %n)
    return %n
  }""", getfield => 0, tick => 1, setfield! => 1)
example("a step waits for a dead row in it", HEADER * """
    %t = call risky(:t, %n)
    block {
      %o = new Cell(%t, nothing, 1)
      call tick(:a, %k)
      exit
    }
    return %k
  }""", :new => 0, tick => 1)
example("a step waits for what its effects need, all of it", HEADER * """
    %t = call tick(:t, %n)
    %u = call tick(:u, %n)
    block {
      call tick(:a, %t)
      call tick(:b, %u)
      call tick(:c, %k)
      exit
    }
    return %k
  }""", tick => 5, :block => 1)
example("a step that ignores its token", HEADER * """
    %t = call setfield!(%m, :a, %k)
    block {
      ext hold(%t)
      %r = call getfield(%m, :a)
      exit (%r)
    }
    out %v
    return %v
  }""", hold => 1)
example("a step hands on the value that was read, not the one that it writes", HEADER * """
    %r = call getfield(%m, :a)
    block {
      ext hold(%r)
      call setfield!(%m, :a, %k)
      exit (%r)
    }
    out %v
    return %v
  }""", hold => 1, setfield! => 1, getfield => 1)
example("a loop is one step", HEADER * """
    %t = call tick(:t, %n)
    loop ^L (0, %t) {
      param %i::Int, %u
      call tick(:in, %i, %u)
      %j = call Core.Intrinsics.add_int(%i, 1)
      %q = call Core.Intrinsics.slt_int(%i, 2)
      if %q {
        continue (%j, %u)
      } else {
        exit ^L
      }
      unreachable
    }
    call tick(:out, %n)
    return %n
  }""", tick => 3, :loop => 1)
example("a loop waits for what it starts with, though nobody reads it", HEADER * """
    %a = call tick(:a, %n)
    %b = call emit(:b, %n)
    %p = call tuple(%b, 1)
    loop ^L (0, %a, %p) {
      param %i::Int, %t, %q::Tuple{Int,Int}
      call tick(:in, %i)
      %j = call Core.Intrinsics.add_int(%i, 1)
      %w = call Core.Intrinsics.slt_int(%i, 2)
      if %w {
        continue (%j, %t, (0, 0))
      } else {
        exit ^L
      }
      unreachable
    }
    return %n
  }""", tick => 2, emit => 1, :loop => 1)
example("also if it never repeats", HEADER * """
    %a = call tick(:a, %n)
    loop ^L (0, %a, %n) {
      param %i::Int, %t, %k2::Int
      call tick(:in, %i)
      exit ^L
    }
    return %n
  }""", tick => 2, :loop => 1)
example("a loop that never repeats and starts with what is there goes", HEADER * """
    loop ^L (0, %n) {
      param %i::Int, %x::Int
      call tick(:in, %i, %x)
      exit ^L
    }
    return %n
  }""", tick => 1, :loop => 0)
example("a `try` waits for what its handler gets, though nobody reads it", HEADER * """
    %a = call tick(:a, %n)
    %b = call emit(:b, %n)
    try (undef, %a) {
      call risky(:r, %k)
      exit
    } catch {
      param %e, %s
      call tick(:h, 1)
      exit
    }
    try (undef, %b) {
      call tick(:in, 1) [flag=0x460]
      exit
    } catch {
      param %f, %u::Int
      exit
    }
    return %n
  }""", tick => 3, emit => 1, :try => 2)
example("what comes out of a loop waits for all that is in it", HEADER * """
    loop ^L (0, %k) {
      param %i::Int, %u
      call tick(:in, %i)
      %j = call Core.Intrinsics.add_int(%i, 1)
      %q = call Core.Intrinsics.slt_int(%i, 2)
      if %q {
        continue (%j, %u)
      } else {
        exit ^L (%u)
      }
      unreachable
    }
    out %v
    call tick(:out, %v)
    return %v
  }""", tick => 2, :out => 1)
example("a step in a guard in a step", HEADER * """
    %t = call tick(:t, %n)
    block {
      call tick(:a, %n)
      if %c unordered {
        block {
          call tick(:b, %n)
          call tick(:c, %t)
          exit
        }
        call tick(:d, %n)
        exit
      } else {
        exit
      }
      call tick(:e, %n)
      exit
    }
    return %k
  }""", tick => 6, :block => 2)

##########
# memory #
##########

example("a read, then a write that waits for a test of what was read", HEADER * """
    %r = call getfield(%m, :b)
    %s = call ===(%r, nothing)
    %o = ext after(%m, %s)
    %w = call setfield!(%o, :a, %k)
    return %w
  }""", setfield! => 1, getfield => 1)
example("a write, then an effect that waits for what the write returns", HEADER * """
    %w = call setfield!(%m, :b, nothing)
    %s = call ===(%w, nothing)
    call tick(:a, %s, %m)
    return %k
  }""", setfield! => 1, tick => 1)
example("an ordered block that reads, equal exits", HEADER * """
    block {
      %r = call getfield(%m, :b)
      exit (%r, %c)
    }
    out %u, %v
    %o = ext after(%m, %u)
    call setfield!(%o, :b, nothing)
    call tick(:a, %v)
    return %n
  }""", setfield! => 1)
example("`invoke` of a function that reads", HEADER * """
    %r = invoke Base.method_instance(looked, (Cell,)) looked(%m)
    %s = call ===(%r, nothing)
    %o = ext after(%m, %s)
    call setfield!(%o, :a, %k)
    return %n
  }""", :invoke => 1, setfield! => 1)
example("`invoke` whose value nobody needs", HEADER * """
    %r = invoke Base.method_instance(looked, (Cell,)) looked(%m)
    %o = ext after(%m, %n)
    call setfield!(%o, :a, %k)
    return %n
  }""", :invoke => 0, setfield! => 1)
example("a global that changes", HEADER * """
    block {
      %g = getglobal @counter::Int
      %i = call isa(%g, Int)
      exit (%g, %i)
    }
    out %v, %u
    block {
      ext hold(%u)
      setglobal @counter %k
      exit
    }
    call tick(:a, %v)
    return %v
  }""", :getglobal => 1, :setglobal => 1, hold => 1)
example("a global that does not change", HEADER * """
    %g = getglobal @SEVEN
    %s = call ===(%g, 7)
    call tick(:a, %s)
    return %g
  }""", tick => 1)
example("a global and a write to it in one region", HEADER * """
    %t = call tick(:t, %n)
    %g = getglobal @counter::Int
    %s = call isa(%g, Int)
    %x = ext after(%k, %s)
    setglobal @counter %x
    call tick(:u, %t)
    return %g
  }""", :getglobal => 1, :setglobal => 1)
example("atomic fields", HEADER * """
    %r = call getfield(%m, :z, :acquire)
    %s = call isa(%r, Int)
    %o = ext after(%m, %s)
    %w = call setfield!(%o, :z, %k, :release)
    %u = call isa(%w, Int)
    %q = ext after(%m, %u)
    %y = call modifyfield!(%q, :z, +, 1, :acquire_release)
    %z = call getfield(%y, 2)::Int
    return %z
  }""", getfield => 2, setfield! => 1, modifyfield! => 1)
example("an atomic object that nobody else sees", HEADER * """
    %t = call tick(:t, %n)
    block {
      %o = new Cell(%n, nothing, %k)
      call setfield!(%o, :z, 5, :release)
      %r = call getfield(%o, :z, :acquire)
      exit (%r)
    }
    out %v
    call tick(:a, %v)
    return %v
  }""", tick => 2)
example("an operation of a package that reads memory", HEADER * """
    %r = ext looked(%m)
    %s = call ===(%r, nothing)
    %o = ext after(%m, %s)
    call setfield!(%o, :a, %k)
    return %n
  }""", looked => 1, setfield! => 1)
example("the same, and nobody needs its value", HEADER * """
    %r = ext looked(%m)
    call tick(:a, %n)
    return %n
  }""", looked => 1, tick => 1)

#######################
# objects of the body #
#######################

example("an object of one ordered block", HEADER * """
    call tick(:a, %v)
    block {
      %o = new Plain(%n, nothing)
      call setfield!(%o, :a, %k)
      %r = call getfield(%o, :a)
      exit (%r)
    }
    out %v
    return %v
  }""", :new => 0, setfield! => 0, getfield => 0)
example("made outside of the block that writes it", HEADER * """
    %o = new Plain(%n, nothing)
    block {
      %r = call getfield(%o, :a)
      call setfield!(%o, :a, %k)
      %s = call getfield(%o, :a)
      %x = call mix(%r, %s)
      exit (%x)
    }
    out %v
    return %v
  }""", :new => 0, setfield! => 0, getfield => 0)
example("written and read by rows without an order", HEADER * """
    %o = new Plain(%n, nothing)
    %w = call setfield!(%o, :a, %k)
    %p = ext after(%o, %w)
    %r = call getfield(%p, :a)
    return %r
  }""", :new => 1, setfield! => 1, getfield => 1)
example("written in one step and read in another", HEADER * """
    %o = new Plain(%n, nothing)
    block {
      call setfield!(%o, :a, %k)
      exit (true)
    }
    out %w
    block {
      ext hold(%w)
      %r = call getfield(%o, :a)
      exit (%r)
    }
    out %v
    return %v
  }""", hold => 1)
example("read in a step that is stored before the one that writes", HEADER * """
    block {
      ext hold(%w)
      %r = call getfield(%o, :a)
      exit (%r)
    }
    out %v
    block {
      call setfield!(%o, :a, %k)
      exit (true)
    }
    out %w
    %o = new Plain(%n, nothing)
    return %v
  }""", hold => 1)
example("written and read in an arm, stored the other way round", HEADER * """
    %o = new Plain(%n, nothing)
    if %c unordered {
      %p = ext after(%o, %w)
      %r = call getfield(%o, %f)
      %f = ext after(1, %w)
      %w = call setfield!(%o, :a, %k)
      exit (%r)
    } else unordered {
      exit (0)
    }
    out %v
    return %v
  }""")
example("written in a step, and in an unordered region of it, the other way round", HEADER * """
    block {
      %o = new Plain(%n, nothing)
      call setfield!(%o, :a, %k)
      block unordered {
        %w = call setfield!(%o, :a, %v)
        %v = call mix(%r, 1)
        %r = call getfield(%o, :a)
        exit (%w)
      }
      out %x
      exit (%x)
    }
    out %z
    return %z
  }""", :new => 1, setfield! => 2, getfield => 1)
example("an object in a loop, and a jump over two levels", HEADER * """
    %t = call tick(:t, %n)
    block ^B {
      %o = new Plain(%n, nothing)
      loop ^L (0) {
        param %i::Int
        %b = call getfield(%o, :b)
        call tick(:in, %b, %i)
        call setfield!(%o, :b, %t)
        call setfield!(%o, :a, %i)
        if %c {
          %a = call getfield(%o, :a)
          exit ^B (%a)
        } else {
          exit
        }
        call tick(:more, %i)
        %j = call Core.Intrinsics.add_int(%i, 1)
        %q = call Core.Intrinsics.slt_int(%i, 2)
        if %q {
          continue ^L (%j)
        } else {
          exit ^L
        }
        unreachable
      }
      %r = call getfield(%o, :a)
      exit ^B (%r)
    }
    out %v
    call tick(:z, %v)
    return %v
  }""", tick => 4, :new => 0, setfield! => 0, getfield => 0, :loop => 1)
example("a write that may throw", HEADER * """
    %a = call Core.ifelse(%c, %n, :no)::Union{Int,Symbol}
    block {
      %o = new Plain(%n, nothing)
      call setfield!(%o, :a, %a)::Int
      %r = call getfield(%o, :a)
      exit (%r)
    }
    out %v
    call tick(:b, %v)
    return %n
  }""", tick => 1, setfield! => 1)
example("two arms of a guard in one step", HEADER * """
    block {
      %o = new Plain(%n, nothing)
      if %c unordered {
        call setfield!(%o, :a, %k)
        exit
      } else unordered {
        call setfield!(%o, :a, 9)
        exit
      }
      %r = call getfield(%o, :a)
      exit (%r)
    }
    out %v
    return %v
  }""", :new => 1, setfield! => 2, getfield => 1)
example("never written, read anywhere", HEADER * """
    %r = call getfield(%o, :a)
    %o = new Plain(%e, nothing)
    %e = call emit(:a, %n)
    return %r
  }""", :new => 0, getfield => 0)
example("an object that waits for an effect, a test of its field", HEADER * """
    %t = call tick(:t, %n)
    block {
      %o = new Plain(%n, %t)
      %i = call isdefined(%o, :b)
      call tick(:a, %i)
      exit
    }
    return %n
  }""", tick => 2)

###########################
# fields that are missing #
###########################

missing_(region, use) = HEADER * """
    %t = call tick(:t, %n)
    if %c unordered {
      %1 = new Part(%n)
      exit (%1)
    } else unordered {
      %2 = new Part(%n, %t)
      exit (%2)
    }
    out %o
    $use
    return %n
  }"""
example("a read of a field that may be missing guards what follows", missing_("", """
    %b = call getfield(%o, :b)::Any
    call tick(:a, %b)"""), tick => 2)
example("the same in an ordered block, whose object waits", missing_("", """
    block {
      %b = call getfield(%o, :b)::Any
      call tick(:a, %k)
      exit
    }"""), tick => 2)
example("the same in a `try`", missing_("", """
    try (undef) {
      %b = call getfield(%o, :b)::Any
      exit (1)
    } catch {
      param %e
      exit (2)
    }
    out %x
    call tick(:a, %x)"""), tick => 2, :try => 1)
example("a missing field of an object that waits for an effect", HEADER * """
    %e1 = call emit(:e, %n)
    try (undef) {
      if %c unordered {
        %1 = new Part(%e1)
        exit (%1)
      } else unordered {
        %2 = new Part(8, 5)
        exit (%2)
      }
      out %o
      %b = call getfield(%o, :b)::Any
      exit (1)
    } catch {
      param %e
      exit (2)
    }
    out %x
    call tick(:a, %x)
    return %n
  }""", tick => 1, getfield => 1)

const FAR = 130 # from there on the prototype's SROA uses the answer to one read for another
example("two reads far away from where the fields are made", ORDERED * "%p0 = new Part(%n)\n" * join("""
    if $(isodd(k) ? "%d" : "%c") {
      exit (%p$(k-1))
    } else {
      %x$k = call mix(%k, $k)
      %n$k = new Part(%n, %x$k)
      exit (%n$k)
    }
    out %p$k
    """ for k in 1:2FAR) * """
    %r = call getfield(%p$FAR, :b)::Any
    %s = call getfield(%p$(2FAR), :b)::Any
    call tick(:a, %r)
    call tick(:b, %s)
    return %k
  }""", getfield => 0, :throw_undef_if_not => 2, :new => 0)

####################
# throws and `try` #
####################

example("nothing is cut after a row that throws", HEADER * """
    %b = call risky(:b, 3)::Union{}
    call tick(:a, %n)
    return %n
  }""", risky => 1, tick => 1)
example("an effect waits for a check", HEADER * """
    %s = call strict(%n)
    %i = call isa(%s, Int)
    call tick(:a, %i)
    call tick(:b, %n)
    return %n
  }""", strict => 1, tick => 2)
example("a check whose value nobody needs", HEADER * """
    call strict(%n)
    call tick(:b, %n)
    return %n
  }""", strict => 1, tick => 1)
for (name, T) in ("a `new` that may fail" => "Pair{Int,Nothing}", "a mutable `new` that may fail" => "Plain")
    example(name, HEADER * """
        %v = call Core.ifelse(%c, %n, :no)::Union{Int,Symbol}
        %q = new $T(%v, nothing)
        %x = call getfield(%q, 2)
        call tick(:a, %x)
        return %n
      }""", tick => 1, :new => 1)
end
example("`typeassert` that may fail", HEADER * """
    %v = call Core.ifelse(%c, %n, :no)::Union{Int,Symbol}
    %x = call typeassert(%v, Int)
    %p = call tuple(%x, nothing)
    %y = call getfield(%p, 2)
    call tick(:a, %y)
    %z = call isa(%x, Int)
    call tick(:b, %z)
    return %n
  }""", tick => 2, tuple => 0)
example("a check on the way to a field", HEADER * """
    %u = call tuple(%n, nothing)
    if %c unordered {
      exit (%u)
    } else unordered {
      exit (:no)
    }
    out %v
    %x = call typeassert(%v, Tuple{Int,Nothing})
    %y = call getfield(%x, 2)
    call tick(:a, %y)
    return %n
  }""", typeassert => 1, tick => 1)
example("a `try` is one step, and its handler waits", HEADER * """
    %t = call tick(:t, %n)
    try (undef, 0) {
      call tick(:a, %n)
      %r = call risky(:r, %k)
      stash (1: %r)
      call strict(%n)
      exit (%c)
    } catch {
      param %e, %s::Int
      call tick(:h, %t, %s)
      exit (%c)
    }
    out %v
    call tick(:z, %v)
    return %n
  }""", tick => 4, :try => 1)
example("the scope of a `try` and of its handler", HEADER * """
    %a = call tick(:a, %n)
    try (%a) {
      if %c unordered {
        %s = call Core.current_scope()
        %i = call ===(%s, nothing)
        call tick(:b, %i)
        exit
      } else unordered {
        exit
      }
      call risky(:r, %k)
      exit
    } catch {
      param %e
      %u = call Core.current_scope()
      %j = call ===(%u, nothing)
      call tick(:h, %j)
      exit
    }
    return %n
  }""", tick => 3, Core.current_scope => 1)
example("a side that is never taken throws, in front of a `try`", HEADER * """
    %s = call strict(%n)
    try (undef) {
      %x = call Core.ifelse(false, %s, 0)
      call tick(:a, %x)
      exit
    } catch unordered {
      param %e
      exit
    }
    return %k
  }""", tick => 1, Core.ifelse => 0)
example("a `try` with an unordered region", HEADER * """
    %t = call tick(:t, %n)
    try (undef) unordered {
      %r = call risky(:r, %k)
      %i = call isa(%r, Int)
      call tick(:a, %i)
      call tick(:b, %t)
      exit (1)
    } catch unordered {
      param %e
      %x = call isa(%e, Failure)
      call tick(:h, %x)
      exit (2)
    }
    out %v
    call tick(:z, %v)
    return %v
  }""", tick => 5, :try => 1)
example("an operation of a package with a region", HEADER * """
    %t = call tick(:t, %n)
    %i = call ===(%t, nothing)
    ext once(%i) {
      %p = call tuple(%n, nothing)
      %u = call getfield(%p, 1)
      call tick(:a, %u)
      %x = call emit(:b, %k)
      return %x
    }
    out %v::Int
    %j = call isa(%v, Int)
    call tick(:z, %j)
    return %v
  }""", tick => 3, emit => 1, once => 1)
example("one that runs its unordered region twice", HEADER * """
    %o = new Plain(%n, nothing)
    ext twice(%k) unordered {
      param %x::Int
      %a = call getfield(%o, :a)
      %i = call isa(%a, Int)
      %e = ext after(%x, %i)
      %b = call emit(:b, %e)
      %s = ext after(%o, %b)
      call setfield!(%s, :a, %b)
      %p = call tuple(%a, %b)
      %y = call getfield(%p, 1)
      %z = call mix(%x, %y)
      return %z
    }
    out %v::Int
    %q = ext after(%o, %v)
    %w = call getfield(%q, :a)
    %r = call mix(%v, %w)
    return %r
  }""", emit => 1, setfield! => 1, twice => 1)
example("one that runs its region twice, in which an object changes", HEADER * """
    block {
      %o = new Plain(%n, nothing)
      ext twice(%k) {
        param %x::Int
        %a = call getfield(%o, :a)
        %b = call emit(:b, %a)
        call setfield!(%o, :a, %b)
        return %x
      }
      out %v::Int
      %w = call getfield(%o, :a)
      exit (%w)
    }
    out %r
    return %r
  }""", emit => 1, setfield! => 1, getfield => 2, :new => 1)
example("a loop with an unordered region in it", HEADER * """
    %t = call tick(:t, %n)
    loop ^L (0, 0) {
      param %i::Int, %s::Int
      block unordered {
        %p = call tuple(%y, %q)
        %q = call tick(:a, %i)
        %y = call emit(:b, %s)
        %z = call ===(%q, nothing)
        call tick(:c, %z)
        exit (%p)
      }
      out %o
      %x = call getfield(%o, 1)
      %j = call Core.Intrinsics.add_int(%i, 1)
      %w = call Core.Intrinsics.slt_int(%i, 2)
      if %w {
        continue (%j, %x)
      } else {
        exit ^L (%x, %t)
      }
      unreachable
    }
    out %v, %u
    call tick(:z, %u)
    return %v
  }""", tuple => 0, getfield => 0, tick => 4)

#############
# dead code #
#############

example("a dead circle, and what feeds it", HEADER * """
    %1 = ext delay(%2, 0)
    %2 = call mix(%1, %3)
    %3 = call mix(%n, %k)
    %4 = call emit(:a, %n)
    return %4
  }""", delay => 0, mix => 0, emit => 1)
example("a dead `delay` that is fed by an effect", HEADER * """
    %1 = ext delay(%2, %3)
    %2 = call emit(:a, %n)
    %3 = call mix(%n, %k)
    return %n
  }""", delay => 0, mix => 0, emit => 1)
example("dead results of a guard, and a dead guard", HEADER * """
    if %c unordered {
      %1 = call mix(%n, 1)
      %2 = call emit(:a, %n)
      exit (%1, %2)
    } else unordered {
      exit (%k, %n)
    }
    out %o, %p
    if %d unordered {
      exit (%o)
    } else unordered {
      exit (2)
    }
    out %q
    return %p
  }""", :out => 1, mix => 0, :if => 1)
example("effects under a guard stay there", HEADER * """
    if %c unordered {
      if %d unordered {
        call tick(:a, %n)
        exit
      } else unordered {
        exit
      }
      exit
    } else unordered {
      exit
    }
    return %n
  }""", :if => 2, tick => 1)
example("two states that are equal are not one", HEADER * """
    %1 = ext delay(%n, 0)
    %2 = ext delay(%n, 0)
    %3 = call mix(%1, %2)
    return %3
  }""", delay => 2)
example("rows after a loop without an exit still run", HEADER * """
    %z = call mix(%n, 1)
    loop {
      call strict(3)::Union{}
      unreachable
    }
    call tick(:a, %n)
    return %n
  }""", tick => 1, strict => 1, mix => 0)
example("an unordered block in an ordered region does not dissolve", HEADER * """
    block {
      block unordered {
        %a = call emit(:a, %b)
        %b = call emit(:b, %n)
        exit (%a)
      }
      out %x
      exit (%x)
    }
    out %v
    return %v
  }""", emit => 2)

###########################
# lines for any dead code #
###########################

example("the arm that is taken never ends", ORDERED * """
    if %d {
      if true {
        call risky(:a, 3)::Union{}
        unreachable
      } else {
        exit (%k)
      }
      out %x
      %y = call emit(:b, %x)
      exit (%y)
    } else {
      exit (%n)
    }
    out %v
    return %v
  }""", emit => 0, :if => 1)
example("an `if` is needed after all, by the head of the loop around it", ORDERED * """
    loop ^L (%n, 0) {
      param %u::Int, %i::Int
      call emit(:a, %u)
      if %c {
        %1 = call mix(%i, 2)
        exit (%1)
      } else {
        exit (%k)
      }
      out %w
      %j = call Core.Intrinsics.add_int(%i, 1)
      %q = call Core.Intrinsics.slt_int(%j, 3)
      if %q {
        continue ^L (%w, %j)
      } else {
        exit ^L
      }
      unreachable
    }
    return %n
  }""", :if => 2, mix => 1)
example("the first row belongs to an `if` that is needed after all", """
  func unordered {
    %1 = call mix(%9, 1)
    %2 = call emit(:a, %6)
    if %8 unordered {
      %4 = call mix(%1, 2)
      exit (%4)
    } else unordered {
      exit (%1)
    }
    out %6
    %7 = call emit(:b, 1)
    %8 = call test(%7)
    %9 = call mix(3, 4)
    return %2
  }""", mix => 3, :if => 1; run=false)
example("a `stash` is not removable, whatever its flags say", ORDERED * """
    try ^T (undef, 0) {
      %a = call emit(:a, %n)
      if %c {
        stash ^T (1: %a) [flag=0x478]
        exit
      } else {
        exit
      }
      call risky(:b, 3)
      exit ^T (1)
    } catch {
      param %e, %s::Int
      exit (%s)
    }
    out %v
    return %v
  }""", :stash => 1)
example("a loop that may not end, in an `if` that does nothing", ORDERED * """
    if %d {
      loop ^L (0) {
        param %i::Int
        %j = call Core.Intrinsics.add_int(%i, 1)
        if %c {
          continue ^L (%j)
        } else {
          exit ^L
        }
        unreachable
      }
      exit
    } else {
      exit
    }
    return %n
  }""", :loop => 1; run=false)
example("an operation that is dead twice", ORDERED * """
    block {
      call emit(:a, 0)
      exit (true)
    }
    out %b
    block {
      if ^I true {
        if %b {
          exit
        } else {
          exit ^I
        }
        exit ^I
      } else {
        exit
      }
      exit
    }
    block {
      %o = new Plain(8, nothing)
      %x = call getfield(%o, :a)
      exit
    }
    return %n
  }""", :if => 0, :new => 0)
example("what a `foreigncall` keeps, of tuples that contain each other", HEADER * """
    %1 = call tuple(%2, %3)::Tuple{Any,String}
    %2 = call tuple(%1, "t")::Tuple{Any,String}
    %3 = call string(%n)
    foreigncall Expr(:foreigncall, QuoteNode(:f), Nothing, Core.svec(), 0, :ccall, HOLE) (%1)
    return %n
  }""", string => 1; run=false)

###########
# circles #
###########

example("a tuple that contains its own field", HEADER * """
    %p = call tuple(%x, %n)::Tuple{Int,Int}
    %x = call getfield(%p, 1)::Int
    %y = call getfield(%p, 2)
    %z = call emit(:a, %y)
    return %z
  }""", tuple => 0, getfield => 0, emit => 1; run=false)
example("the same, and the field is used", HEADER * """
    %p = call tuple(%x, %n)::Tuple{Int,Int}
    %x = call getfield(%p, 1)::Int
    %z = call emit(:a, %x)
    return %z
  }""", emit => 1; run=false)
example("renames in a circle", HEADER * """
    %1 = refine %2::Tuple{Int,Int}
    %2 = refine %3::Tuple{Int,Int}
    %3 = refine %1::Tuple{Int,Int}
    %4 = call getfield(%3, 1)::Int
    %5 = call emit(:a, %4)
    return %n
  }""", emit => 1; run=false)
example("renames in a circle, behind a guard", HEADER * """
    if %c unordered {
      exit (%2)
    } else unordered {
      exit ((3, 4))
    }
    out %o::Tuple{Int,Int}
    %2 = refine %3::Tuple{Int,Int}
    %3 = refine %2::Tuple{Int,Int}
    %4 = call getfield(%o, 1)::Int
    %5 = call emit(:a, %4)
    return %n
  }""", emit => 1; run=false)
example("a block that passes its own result", HEADER * """
    block unordered {
      exit (%o)
    }
    out %o::Int
    %5 = call emit(:a, %o)
    return %n
  }""", emit => 1; run=false)

###########
# columns #
###########

const CLOCK = [clockcolumn()]
example("a field that the clock forbids to forward, and the end", HEADER * """
    if %d [clock=on(%c, true)] unordered {
      exit ((3, true))
    } else unordered {
      exit ((4, false))
    }
    out %o [clock=on(%c, true)]
    block [clock=on(%c, true)] {
      %x = call getfield(%o, 1)
      call tick(:a, %x)
      exit
    }
    return %n
  }""", getfield => 1, tick => 1; columns=CLOCK)
example("clocks in a column: `merge`", HEADER * """
    %p = call tuple(%n, %t) [clock=on(%c, true)]
    %t = call tick(:a, %n) [clock=on(%c, true)]
    %q = call tuple(%k, %u) [clock=on(%c, false)]
    %u = call tick(:b, %k) [clock=on(%c, false)]
    %x = call getfield(%p, 1) [clock=on(%c, true)]
    %o = ext merge(%c, %x, %k)
    call tick(:c, %o)
    return %o
  }""", tuple => 0, getfield => 0, merge => 1, tick => 3; columns=CLOCK)
example("the clock of a dead row dies with it, that of a live one does not", HEADER * """
    %1 = call ===(%n, 1)
    %2 = call ===(%k, 1)
    %3 = call mix(%n, %k) [clock=on(%1, true)]
    call tick(:a, %n) [clock=on(%2, true)]
    return %n
  }""", (===) => 1, mix => 0; columns=CLOCK)
example("a block with a clock stays around rows that have none", HEADER * """
    block [clock=on(%c, true)] unordered {
      call emit(:a, %n)
      exit
    }
    return %n
  }""", :block => 1, emit => 1; columns=CLOCK)
example("so does the arm of an `if` with a clock when it is known which one runs", HEADER * """
    if true [clock=on(%c, true)] unordered {
      call emit(:a, %n)
      exit
    } else unordered {
      exit
    }
    return %n
  }""", :if => 0, :block => 1, emit => 1; columns=CLOCK)
example("a clock on a clock, and state that runs on it", HEADER * """
    %x = ext delay(%y, 0) [clock=on(%b, true, on(%c, true))]
    %y = call mix(%x, %z) [clock=on(%b, true, on(%c, true))]
    %z = call getfield(%p, 1) [clock=on(%c, true)]
    %p = call tuple(%n, %b) [clock=on(%c, true)]
    %b = call test(%n) [clock=on(%c, true)]
    call tick(:a, %y) [clock=on(%b, true, on(%c, true))]
    return %n
  }""", tuple => 0, getfield => 0, delay => 1, tick => 1; columns=CLOCK)
const SIDE = [Column(:side, 0; canreplace = ==, derive=identity)]
example("a column that forbids to replace", HEADER * """
    %p = call tuple(%n, %x) [side=1]
    %x = call mix(%n, %k) [side=1]
    %y = call getfield(%p, 2) [side=2]
    call tick(:a, %y) [side=2]
    return %n
  }""", tick => 1, getfield => 1; columns=SIDE)
# the same by a value in one arm, and by the place where the `out` would be
for (name, read, value, n) in (("nothing", 1, 1, 0), ("a source", 1, 2, 1), ("the new `out`", 2, 1, 1))
    example("a column forbids $name behind a join", HEADER * """
        if %c [side=1] unordered {
          %x = call mix(%n, %k) [side=$value]
          %p = call tuple(%x, 1) [side=1]
          exit (%p)
        } else unordered {
          exit ((7, 1))
        }
        out %o [side=1]
        %y = call getfield(%o, 1) [side=$read]
        call tick(:a, %y) [side=$read]
        return %n
      }""", tick => 1, getfield => n; columns=SIDE)
end
for side in (1, 2)
    example("a column $(side == 1 ? "allows" : "forbids") to name the parts of what is kept", HEADER * """
        %x = ext after(%m, %c) [side=$side]
        %p = call tuple(%x, 1) [side=1]
        foreigncall SAFEPOINT (%p)::Nothing [side=1]
        return %n
      }""", tuple => side - 1; columns=SIDE)
    example("a column $(side == 1 ? "allows" : "forbids") to name the parts of an argument", HEADER * """
        %x = call mix(%n, %k) [side=$side]
        %p = call tuple(%x, 1) [side=1]
        %y = call Core._apply_iterate(Base.iterate, mix, %p)::Int [side=1]
        call tick(:a, %y) [side=1]
        return %n
      }""", tick => 1, tuple => side - 1; columns=SIDE)
    example("a column $(side == 1 ? "allows" : "forbids") to name the fields of an object that is kept", HEADER * """
        %a = call tick(:a, %n) [side=$side]
        block [side=1] {
          %o = new Plain(3, nothing) [side=1]
          call setfield!(%o, :b, %a) [side=1]
          foreigncall SAFEPOINT (%o)::Nothing [side=1]
          exit
        }
        return %n
      }""", tick => 1, :new => side - 1; columns=SIDE)
end

for side in (1, 2)
    example("a column $(side == 1 ? "allows" : "forbids") to name what an object that is kept was made of", HEADER * """
        %a = call tick(:a, %n) [side=$side]
        %o = new Plain(3, %a) [side=1]
        foreigncall SAFEPOINT (%o)::Nothing [side=1]
        return %n
      }""", tick => 1, :new => side - 1; columns=SIDE)
    # as for a tuple: the value is in the new `out` then
    example("a column $(side == 1 ? "allows" : "forbids") a value that is written in one arm", HEADER * """
        %x = call mix(%n, %k) [side=$side]
        block [side=1] {
          %o = new Plain(3, nothing) [side=1]
          if %c [side=1] {
            call setfield!(%o, :a, %x) [side=1]
            exit [side=1]
          } else {
            exit [side=1]
          }
          %y = call getfield(%o, :a) [side=1]
          call tick(:a, %y) [side=1]
          exit [side=1]
        }
        return %n
      }""", tick => 1, :new => side - 1, setfield! => side - 1, getfield => side - 1; columns=SIDE)
    # the place of an `out` may say something else than that row
    example("a column $(side == 1 ? "allows" : "forbids") the new `out` behind another one", HEADER * """
        %x = call mix(%n, %k) [side=1]
        %p = call tuple(%x, 1) [side=1]
        if %c [side=$side] unordered {
          exit (%p) [side=1]
        } else unordered {
          exit ((1, 2)) [side=1]
        }
        out %o::Tuple{Int,Int} [side=1]
        if %d [side=1] unordered {
          exit (%o) [side=1]
        } else unordered {
          exit ((3, 4)) [side=1]
        }
        out %q::Tuple{Int,Int} [side=1]
        %w = call getfield(%q, 1) [side=1]
        call tick(:a, %w) [side=1]
        return %n
      }""", tick => 1, getfield => side - 1; columns=SIDE)
end

example("a column forbids the new `out` behind another one, which is there already", HEADER * """
    %x = call mix(%n, %k) [side=1]
    %p = call tuple(%x, 1) [side=1]
    if %c [side=2] unordered {
      exit (%p) [side=1]
    } else unordered {
      exit ((1, 2)) [side=1]
    }
    out %o::Tuple{Int,Int} [side=1]
    %v = call getfield(%o, 1) [side=2]
    call tick(:a, %v) [side=2]
    if %d [side=1] unordered {
      exit (%o) [side=1]
    } else unordered {
      exit ((3, 4)) [side=1]
    }
    out %q::Tuple{Int,Int} [side=1]
    %w = call getfield(%q, 1) [side=1]
    call tick(:b, %w) [side=1]
    return %n
  }""", tick => 2, getfield => 1; columns=SIDE)

##########################################
# after the public documentation of Dyad #
##########################################

# A discrete PI controller with a saturated output, and its state in one struct. Each output has a flag that says if it is there.
example("Dyad: a PI controller on a clock, clocks as `if`", HEADER * """
    if %c unordered {
      %state = ext delay(%next, (0, 0))
      %integral = call getfield(%state, 1)
      %last = call getfield(%state, 2)
      %reading = call emit(:sensor, %n)
      %error = call Core.Intrinsics.sub_int(%k, %reading)
      %sum = call Core.Intrinsics.add_int(%integral, %error)
      %raw = call mix(%sum, %last)
      %high = call Core.Intrinsics.slt_int(100, %raw)
      %command = call Core.ifelse(%high, 100, %raw)
      %next = call tuple(%sum, %command)
      %sent = call tick(:actuator, %command)
      call tick(:log, %sent, %command)
      %out = call tuple(true, %command)
      exit (%out)
    } else unordered {
      exit ((false, 0))
    }
    out %o
    %present = call getfield(%o, 1)
    %value = call getfield(%o, 2)
    if %present unordered {
      call tick(:display, %value)
      exit
    } else unordered {
      exit
    }
    return %present
  }""", tuple => 1, delay => 1, tick => 3, emit => 1, getfield => 2)
# Two independent clocks; the slow one reads the fast one through `Latest`, which holds the last value and has an initial one.
example("Dyad: `Latest` between two clocks, clocks in a column", HEADER * """
    %x = ext delay(%y, 0) [clock=on(%c, true)]
    %y = call Core.Intrinsics.add_int(%x, %n) [clock=on(%c, true)]
    %held = ext delay(%latest, 7)
    %latest = ext merge(%c, %y, %held)
    %z = ext delay(%w, %latest) [clock=on(%d, true)]
    %pair = call tuple(%latest, %z) [clock=on(%d, true)]
    %1 = call getfield(%pair, 1) [clock=on(%d, true)]
    %2 = call getfield(%pair, 2) [clock=on(%d, true)]
    %w = call mix(%1, %2) [clock=on(%d, true)]
    call tick(:fast, %y) [clock=on(%c, true)]
    call tick(:slow, %w) [clock=on(%d, true)]
    %unused = call Core.ifelse(%d, 1, 1)
    return %latest
  }""", tuple => 0, getfield => 0, merge => 1, delay => 3, tick => 2, Core.ifelse => 0; columns=CLOCK)
# External functions, ordered with a token: open the device in the first tick, sample, read twice, write. A parameter that is zero
# "still leaves a same-tick dependency".
example("Dyad: external functions and a dependency token", HEADER * """
    %first = ext delay(false, true)
    if %first unordered {
      %opened = call tick(:open)
      exit (%opened)
    } else unordered {
      exit (nothing)
    }
    out %device
    %sampled = call both(:latch, %n)
    block {
      ext hold(%device, %token)
      %a = call look(%m)
      %b = call look(%m)
      %ab = call tuple(%a, %b, %token)
      exit (%ab)
    }
    out %readings
    %token = call getfield(%sampled, 2)
    %shoulder = call getfield(%readings, 1)
    %elbow = call getfield(%readings, 2)
    %angle = call mix(%shoulder, %elbow)
    %gain = call Core.Intrinsics.mul_int(%angle, 0)
    %target = ext after(%m, %gain)
    %written = call setfield!(%target, :a, %k)
    %done = call isa(%written, Int)
    call tick(:close, %done)
    return %angle
  }""", tuple => 0, tick => 2, look => 2, hold => 1, setfield! => 1)
