# This file is a part of Julia. License is MIT: https://julialang.org/license

include("setup.jl")
include("parser.jl")
include("interpreter.jl")
include("programs.jl")
include("native.jl")

shown(ir::IR) = sprint(show, MIME"text/plain"(), ir)
runtext(text::String, args...; kw...) = interpret(parse_ir(text), Any[args...]; kw...)
"In the interpreter, and as Julia code: the same must come out."
function both(text::String, args...)
    ir = parse_ir(text)
    out = interpret(ir, Any[args...])
    @test difference(out, runnative(ir, Any[args...])) === nothing
    return out
end
is(out::Outcome, kind::Symbol, @nospecialize(value)) = out.kind === kind && samevalue(out.value, value)
events(out::Outcome) = [length(e) == 1 ? only(e) : e for e in out.events]

global counter = 0

@testset "control flow" begin
    gcdtext = """
        func(%x::Int, %y::Int) {
          loop ^L (%x, %y) {
            param %p::Int, %q::Int
            %c = call ===(%q, 0)::Bool
            if %c {
              exit ^L (%p)
            } else {
              exit
            }
            %r = call rem(%p, %q)::Int
            continue (%q, %r)
          }
          out %z::Int
          return %z
        }"""
    @test all(is(both(gcdtext, x, y), :returned, gcd(x, y)) for x in 0:12, y in 0:12)
    # two headers, each of which enters the other: even or odd, from either side
    twoheads = """
        func(%n::Int, %c::Bool) {
          loop ^L () {
            if %c {
              continue ^L.2 (%n)
            } else {
              continue ^L.3 (%n, 7)
            }
            unreachable
          } also {
            param %i::Int
            %z = call ===(%i, 0)::Bool
            if %z {
              exit ^L (:even)
            } else {
              %j = call -(%i, 1)::Int
              continue ^L.3 (%j, undef)
            }
            unreachable
          } also {
            param %i3::Int, %u::Int
            %z3 = call ===(%i3, 0)::Bool
            if %z3 {
              exit ^L (:odd)
            } else {
              %j3 = call -(%i3, 1)::Int
              continue ^L.2 (%j3)
            }
            unreachable
          }
          out %r::Symbol
          return %r
        }"""
    @test [both(twoheads, n, c).value for n in 0:3, c in (true, false)] == [:even :odd; :odd :even; :even :odd; :odd :even]
    @test both(gcdtext, 1, 0).row == 0
    # values change places at once, and nothing is left of an earlier iteration
    @test is(both("""
        func(%n::Int) {
          loop (1, 2, %n) {
            param %a, %b, %i::Int
            call event(%a)
            %c = call ===(%i, 0)::Bool
            if %c {
              return %a
            } else {
              %j = call -(%i, 1)
              continue (%b, %a, %j)
            }
            unreachable
          }
          unreachable
        }""", 3), :returned, 2)
    out = runtext("func(%x) {\n if %x {\n return 1\n } else {\n return 2\n }\n unreachable\n}", 5)
    @test is(out, :threw, TypeError(:if, Bool, 5))
    out = runtext("func() {\n loop {\n continue\n }\n unreachable\n}"; limit=50)
    @test out.kind === :limit
    # as deep as real code gets
    depth = 1000
    text = string("func(%x) {\n", ("block ^b$i {\ntry (undef) {\n" for i in 1:depth)..., "call event(%x)\nexit ^b1\n",
        ("} catch {\nparam %e$i\nreturn 0\n}\nunreachable\n}\n" * (i == 1 ? "" : "unreachable\n") for i in depth:-1:1)..., "return %x\n}")
    @test is(runtext(text, 3), :returned, 3)
end

@testset "exceptions, state and scope" begin
    # a variable `h` that is assigned in the body and used in the handler
    text = """
        func(%a::Int, %use) {
          try ^T (undef, undef, false) {
            %b = call mayfail(%a)::Int
            stash ^T (1: %b, 2: true)
            %r = call %use(%b)::Int
            exit ^T (%r)
          } catch {
            param %exc, %h, %hdef::Bool
            call event(%exc)
            throw_undef_if_not %hdef :b
            %m = call +(%h, 100)::Int
            exit ^T (%m)
          }
          out %z::Int
          return %z
        }"""
    @test is(both(text, 1, identity), :returned, 2)
    @test is(both(text, 1, fail), :returned, 102)
    out = both(text, 3, identity)
    @test out.kind === :threw && out.value isa UndefVarError && out.value.var === :b
    @test events(out) == [(:mayfail, 3), Failure(3)]
    # An array that is thrown is one value.
    @test is(both("""
        func(%a) {
          try ^T (undef, 7) {
            call throw(%a)::Union{}
            unreachable
          } catch {
            param %exc, %h
            return %h
          }
          unreachable
        }""", [1, 2]), :returned, 7)
    # a `stash` of one of two values, a second activation of the same `try`, and a jump out of the handler
    @test events(both("""
        func() {
          loop ^L (0) {
            param %i::Int
            try ^T (undef, :a, %i) {
              stash ^T (1: :b)
              %c = call ===(%i, 1)::Bool
              if ^X %c {
                exit ^X
              } else {
                stash ^T (2: :c)
                exit ^X
              }
              call fail(%i)::Union{}
              unreachable
            } catch {
              param %e, %x, %y
              %n = call ncaught()
              call event(%x, %y)
              %j = call +(%i, 1)::Int
              %d = call ===(%i, 2)::Bool
              if %d {
                return 0
              } else {
                continue ^L (%j)
              }
              unreachable
            }
            unreachable
          }
          unreachable
        }""")) == [(:caught, 1), (:b, :c), (:caught, 1), (:b, 1), (:caught, 1), (:b, :c)]
    # the stack of exceptions, and what a handler throws
    @test events(both("""
        func() {
          try ^A (undef) {
            call fail(1)::Union{}
            unreachable
          } catch {
            param %e
            try ^B (undef) {
              call rethrow()::Union{}
              unreachable
            } catch {
              param %f
              call event(%f)
              call ncaught()
              try ^C (undef) {
                call fail(2)::Union{}
                unreachable
              } catch {
                param %g
                call ncaught()
                exit ^B
              }
              unreachable
            }
            call ncaught()
            exit ^A
          }
          call ncaught()
          return 0
        }""")) == [Failure(1), (:caught, 1), (:caught, 2), (:caught, 1), (:caught, 0)]
    # a scope holds in the body and not in the handler; a `try` without a handler catches nothing
    out = both("""
        func() {
          %s = call newscope(1)
          %t = call newscope(2)
          try (%s) {
            call inscopenow()
            try ^T (%t) {
              call inscopenow()
              call fail(7)::Union{}
              unreachable
            }
            unreachable
          } catch {
            param %e
            call inscopenow()
            return %e
          }
          unreachable
        }""")
    @test is(out, :returned, Failure(7)) && events(out) == [(:scope, 1), (:scope, 2), (:scope, -1)]
    # an object that is changed in the body and read in the handler
    @test is(both("""
        func() {
          %r = new Base.RefValue{Int}(7)::Base.RefValue{Int}
          try (undef) {
            call setfield!(%r, :x, 21)
            call fail(0)::Union{}
            unreachable
          } catch {
            param %e
            %v = call getfield(%r, :x)::Int
            return %v
          }
          unreachable
        }"""), :returned, 21)
    # the interpreter's own errors are not caught by the program, and do not look like its own
    @test runtext("func() {\n try (undef) {\n unreachable\n } catch {\n param %e\n return 0\n }\n unreachable\n}").kind === :invalid
    closed = IOBuffer()
    close(closed)
    @test_throws ArgumentError runtext("func() {\n try (undef) {\n %x = refine 1\n return %x\n } catch {\n param %e\n return 0\n }\n unreachable\n}"; trace=closed)
end

@testset "rules that a program can break" begin
    broken(out, row, message) = out.kind === :invalid && out.row == row && occursin(message, out.value)
    maybe = """
        func(%c::Bool) {
          if %c {
            exit (1, true)
          } else {
            exit (undef, false)
          }
          out %v::Int, %d::Bool
          block ^B {
            exit (%v)     # to hand it on is allowed
          }
          out %w::Int
          throw_undef_if_not %d :v
          return %w
        }"""
    @test is(runtext(maybe, true), :returned, 1)
    @test runtext(maybe, false).value isa UndefVarError
    @test broken(runtext(replace(maybe, "throw_undef_if_not %d :v" => "nop"), false), 11, "undefined value")
    @test broken(runtext("func() {\n try (undef, 1) {\n stash (1: undef)\n call fail(1)\n unreachable\n } catch {\n param %e, %x\n return %x\n }\n unreachable\n}"), 7, "undefined value")
    @test broken(runtext("func() {\n unreachable\n}"), 1, "reached `unreachable`")
    @test broken(runtext("func(%x) {\n throw_undef_if_not %x :x\n return %x\n}", 1), 2, "not a `Bool`")
    @test broken(runtext("func() {\n return \$1\n}"; sparams=Any[TypeVar(:T)]), 1, "not defined")

    for (row, args, message) in (("call fail(%x)  [flag=NOTHROW]", (1,), "is `nothrow`, but threw"),
                                 ("call note(%x)  [flag=EFFECT_FREE]", (1,), "had an effect"),
                                 ("call push!(%x, 1)  [flag=EFFECT_FREE]", ([1],), "had an effect"),
                                 ("call setindex!(%x, 3)  [flag=EFFECT_FREE]", (Ref(1),), "had an effect"),
                                 ("setglobal @counter %x  [flag=EFFECT_FREE]", (1,), "sets a global"),
                                 ("call identity(%x)::Int8", (1,), "not of the type Int8"),
                                 ("call identity(%x)::Core.Const(2)", (1,), "not of the type"),
                                 ("call identity(%x)::Union{}", (1,), "not of the type Union{}"),
                                 ("call tuple(%x, 2)::Core.PartialStruct(Tuple{Int,Int}, Any[Int, Core.Const(3)])", (1,), "not of the type"),
                                 ("call tuple(%x, (2, 3))::Core.PartialStruct(Tuple{Int,Any}, Any[Int, Core.PartialStruct(Tuple{Int,Int}, Any[Int, Core.Const(4)])])", (1,), "not of the type"),
                                 ("new Base.RefValue{Any}()::Core.PartialStruct(Base.RefValue{Any}, Union{Nothing,Bool}[false], Any[Int])", (1,), "not of the type"),
                                 ("new Base.RefValue{Any}(%x)::Core.PartialStruct(Base.RefValue{Any}, Union{Nothing,Bool}[true], Any[Union{}])", (1,), "not of the type"),
                                 ("throw_undef_if_not true :x::Union{}", (1,), "does not get past"),
                                 ("getglobal @counter::String", (1,), "not of the type String"))
        text = "func(%x) {\n $row\n return 0\n}"
        @test broken(runtext(text, deepcopy(args)...), 2, message)
        @test runtext(text, deepcopy(args)...; check=false).kind === (occursin("fail", row) ? :threw : :returned)
    end
    ir = parse_ir("func(%x::Int) {\n if %x {\n return 1\n } else {\n return 2\n }\n unreachable\n}")
    setflag!(ir, 2, NOTHROW)
    @test broken(interpret(ir, Any[1]), 2, "is `nothrow`") && interpret(ir, Any[1]; check=false).kind === :threw
    @test broken(runtext("func(%x::Int) {\n return %x\n}", "a"), 1, "not of the type")
    # these keep their promises
    @test runtext("func(%x) {\n call getindex(%x)::Int  [flag=NOTHROW | EFFECT_FREE]\n return 0\n}", Ref(1)).kind === :returned
    @test runtext("func(%x) {\n call tuple(%x, 2, 3)::Core.PartialStruct(Tuple{Int,Vararg{Int}}, Any[Core.Const(1), Vararg{Int}])\n return 0\n}", 1).kind === :returned
    @test runtext("func(%x) {\n new Base.RefValue{Any}()::Core.PartialStruct(Base.RefValue{Any}, Union{Nothing,Bool}[nothing], Any[Int])\n return 0\n}", 1).kind === :returned
end

@testset "rows" begin
    value(row; kw...) = (out = runtext("func(%n::Int) {\n %x = $row\n return %x\n}", 5; kw...); out.kind === :returned ? out.value : out)
    @test value("new Pair{Int,Any}(%n, 2)") === Pair{Int,Any}(5, 2)
    @test value("new Pair{Int,Any}(%n, 2)::Pair{Int,Any}") === Pair{Int,Any}(5, 2)
    @test !isdefined(value("new Base.RefValue{Any}()"), :x)
    @test value("splatnew Pair{Int,Any}((3, 4))") === Pair{Int,Any}(3, 4)
    @test value("getglobal @Base.pi") === pi && value("refine @Base.pi") === pi
    @test value("getglobal @thereisnosuchname").value isa UndefVarError
    @test value("sparam 2"; sparams=Any[1, Int]) === Int && value("refine \$2"; sparams=Any[1, Int]) === Int
    @test value("sparam 1"; sparams=Any[TypeVar(:T)]).value isa UndefVarError
    @test value("sparam 1").kind === value("refine \$1").kind === :unsupported
    @test value("sparam_isdefined 1"; sparams=Any[TypeVar(:T)]) === false && value("sparam_isdefined 1"; sparams=Any[1]) === true
    @test value("boundscheck on") && !value("boundscheck off") && value("boundscheck inherited") && !value("boundscheck inherited"; boundscheck=false)
    ex = :(a + b)
    copied = interpret(parse_ir("func(%e) {\n %x = copyast %e\n return %x\n}"), Any[ex]).value
    @test copied == ex && copied !== ex
    mi = only(Base.method_instances(convert, (Type{Int}, Int8), Base.get_world_counter())) # no dispatch tuple
    out = interpret(parse_ir("func() {\n %x = invoke &1 convert(Int, Int8(3))\n return %x\n}"; objects=Any[mi]), Any[])
    @test is(out, :returned, 3)
    out = interpret(parse_ir("func(%r) {\n %x = invoke_modify &1 modifyfield!(%r, :x, +, 1)\n return %x\n}"; objects=Any[mi]), Any[Ref(1)])
    @test is(out, :returned, 1 => 2)
    @test is(runtext("func() {\n throw_undef_if_not false Symbol(\"##getfield##\")\n return 0\n}"), :threw, UndefRefError())
    out = runtext("func() {\n setglobal @counter 41\n %x = getglobal @counter\n return %x\n}")
    @test is(out, :returned, 41) && counter == 41

    # what cannot be interpreted is said, or done by the caller
    for row in ("foreigncall (:clock, Int)()", "cfunction :f()", "foreignglobal :environ ()", "expr Expr(:global, :x) ()", "new_opaque_closure (Tuple{}, Int, Int, true, nothing)", "ext :f()")
        @test value(row).kind === :unsupported
    end
    foreign(k, d, xs) = (k, d, xs...)
    @test value("foreigncall :abs(%n)"; foreign) === (K_FOREIGNCALL, :abs, 5)
    @test value("foreignglobal :environ ()"; foreign) === (K_FOREIGNGLOBAL, :environ)
    strlen(p) = ccall(:strlen, Csize_t, (Ptr{UInt8},), p)
    x = only(x for x in only(code_lowered(strlen)).code if Meta.isexpr(x, :foreigncall))
    text = "func(%p, %root) {\n %x = foreigncall &1 (%p, %root)::Csize_t\n return %x\n}"
    ir = parse_ir(text; objects=Any[Expr(:foreigncall, x.args[1:5]...)])
    str = "abcd"
    @test is(interpret(ir, Any[pointer(str), str]; foreign=compiled()), :returned, Csize_t(4))
    ir = parse_ir(replace(text, "Csize_t" => "Int"); objects=Any[Expr(:call, +, HOLE, 1)]) # any expression
    @test is(interpret(ir, Any[2, 3]; foreign=compiled()), :returned, 6)

    # a method that is defined while the program runs is there only after `latestworld`
    for marker in ("nop", "latestworld")
        name = gensym(:f)
        f = Core.eval(@__MODULE__, :(function $name end))
        define() = Core.eval(@__MODULE__, :($name() = 1))
        out = runtext("func(%f, %define) {\n call %define()\n $marker\n %x = call %f()\n return %x\n}", f, define)
        @test marker == "nop" ? out.value isa MethodError : is(out, :returned, 1)
    end
end

@testset "operations of packages" begin
    held = Any[]
    function ext(d, xs, regions)
        d === :twice && return (regions[1](xs[1]) + regions[1](xs[1] + 1), length(regions))
        d === :keep && (push!(held, regions[1]); return ())
        return d === :add ? sum(xs) : throw(Failure(0))
    end
    text = """
        func(%n::Int) {
          %m = ext :add(%n, 1)::Int
          loop ^L (0) {
            param %i::Int
            ext ^E :twice (%i) {
              param %j::Int
              %k = call +(%j, %m)::Int
              %c = call >(%k, 100)::Bool
              if %c {
                return 0          # of the region, not of the body
              } else {
                exit
              }
              return %k
            }
            out %t::Int, %one::Int
            ext :keep () {
              return %i
            }
            %stop = call >(%i, 1)::Bool
            if %stop {
              exit ^L (%t)
            } else {
              %next = call +(%i, 1)::Int
              continue ^L (%next)
            }
            unreachable
          }
          out %r::Int
          try (undef) {
            ext :fail()
            unreachable
          } catch {
            param %e
            return %r
          }
          unreachable
        }"""
    @test is(runtext(text, 5; ext), :returned, 2 + 6 + 3 + 6)
    @test [f() for f in held] == [0, 1, 2] # each holds the values of its own iteration
    @test is(runtext(replace(text, "exit ^L (%t)" => "exit ^L (%one)"), 5; ext), :returned, 1)
end

@testset "unordered regions" begin
    # any order that the uses allow, and all of them
    text = """
        func(%n::Int) unordered {
          %z = call tuple(%x, %y)
          %y = call note(%w)::Int
          %x = call note(1)::Int
          %w = call note(%n)::Int
          return %z
        }"""
    outs = [runtext(text, 2; seed) for seed in 1:50]
    @test all(is(o, :returned, (1, 2)) for o in outs)
    @test Set(events.(outs)) == Set([[1, 2, 2], [2, 1, 2], [2, 2, 1]])
    @test events(runtext(text, 2; seed=3)) == events(runtext(text, 2; seed=3))

    # Without delay, the example of an `if` whose arm uses what comes out of it: one `out` goes
    # into the row that makes the other.
    text = """
        func(%c::Bool) unordered {
          if %c unordered {
            %y = call +(%a, 1)::Int
            %x = call note(20)::Int
            exit (%x, %y)
          } else {
            %u = call note(%late)::Int
            exit (%u, undef)
          }
          out %a::Int, %b::Int
          %late = call note(5)::Int
          block unordered {
            %d = call note(%a)::Int
            exit (%d)
          }
          out %e::Int
          return %e
        }"""
    @test all(is(runtext(text, true; seed), :returned, 20) && is(runtext(text, false; seed), :returned, 5) for seed in 1:20)
    @test all(count(==((20,)), runtext(text, true; seed).events) == 2 for seed in 1:20)

    # an ordered operation is one step, after everything that it uses
    text = """
        func() unordered {
          block {
            call event(:a)
            call event(%x)
            exit (1)
          }
          out %o::Int
          %x = call note(2)::Int
          call event(:between)
          try (undef) {
            call event(:c)
            call fail(%x)::Union{}
            unreachable
          } catch {
            param %e
            call event(%e)
            exit
          }
          return %o
        }"""
    for seed in 1:50
        es = events(runtext(text; seed))
        a, c = findfirst(==(:a), es), findfirst(==(:c), es)
        @test es[a+1] == 2 && es[c+1] == Failure(2) && findfirst(==(2), es) < min(a, c) && length(es) == 6
    end
    # in a loop it runs anew each time, and ends in a `continue`
    @test events(runtext("""
        func(%n::Int) {
          loop ^L (%n) {
            param %i::Int
            %c = call ===(%i, 0)::Bool
            if %c {
              return 0
            } else unordered {
              %k = call -(%j, 1)::Int
              %j = call note(%i)::Int
              continue ^L (%k)
            }
            unreachable
          }
          unreachable
        }""", 3)) == [3, 2, 1]
    # rows that need each other
    out = runtext("func() unordered {\n %x = refine %y\n %y = refine %x\n %z = refine 1\n return %z\n}")
    @test out.kind === :invalid && occursin("wait for each other: [1, 2]", out.value)
end

@testset "comparing" begin
    @test samevalue(Ref(1), Ref(1)) && !samevalue(Ref(1), Ref(2)) && !samevalue(Ref(1), Ref{Any}(1)) && !samevalue(1, 0x01)
    @test samevalue([Any[1], Failure(1)], [Any[1], Failure(1)]) && !samevalue(Any[1], Any[2]) && !samevalue(0.0, -0.0)
    @test samevalue(big(2)^70, big(2)^70) && samevalue(UndefVarError(:x), UndefVarError(:x)) && !samevalue(UndefVarError(:x), UndefVarError(:y))
    x, y = Any[1], Any[1]; push!(x, x); push!(y, y)
    @test samevalue(x, y)
    made(kind, value, events...) = Outcome(kind, value, 0, Any[events...])
    @test difference(made(:returned, 1, (1,)), made(:returned, 1, (1,))) === nothing
    @test occursin("and then 2", difference(made(:returned, 1), made(:returned, 2)))
    @test occursin("event 1 is", difference(made(:returned, 1, (1,)), made(:returned, 1, (2,))))
    @test occursin("0 events, and then 1", difference(made(:returned, 1), made(:returned, 1, (1,))))
    @test occursin("and then threw", difference(made(:returned, 1), made(:threw, 1)))
    @test occursin("and then invalid", difference(made(:threw, 1), made(:invalid, "")))
    @test difference(made(:invalid, ""), made(:returned, 1)) === nothing # nothing can be said
end

arguments(rng::Xoshiro) = Any[rand(rng, 0:9), rand(rng, 0:9)]

@testset "random programs, and Julia" begin
    for seed in 1:250
        rng = Xoshiro(seed)
        ir = randomprogram(rng, rand(rng, 5:60))
        args = arguments(rng)
        @test isempty(verify(ir))
        out = interpret(ir, args)
        d = difference(out, runnative(ir, args))
        @test out.kind in (:returned, :threw) && d === nothing
        d === nothing || println(shown(shrink(x -> difference(interpret(x, args), runnative(x, args)) !== nothing, ir)), d)
    end
end

# a run that means something for each order: no exception, after which it is open what else ran
clean(out::Outcome) = out.kind === :returned && !any(e -> any(x -> x isa Exception, e), out.events)
sorted(out::Outcome) = sort!(map(string, out.events))

@testset "copies" begin
    norders = nclean = 0
    for seed in 1:600
        rng = Xoshiro(seed)
        marks = isodd(seed)
        ir = randomprogram(rng, rand(rng, 5:60); marks)
        args = arguments(rng)
        out = interpret(ir, args)
        @test out.kind in (:returned, :threw)
        new = copybody(ir)
        @test isempty(verify(new)) && difference(ir, new) === nothing && exact_text(ir) == exact_text(new)
        @test difference(out, interpret(new, args)) === nothing
        marks || continue
        # The order of rows in the body and the order in which they run change nothing but the
        # order of the events.
        other = interpret(shufflebody(rng, ir), args; seed)
        clean(out) || continue
        nclean += 1
        @test other.kind === :returned && samevalue(out.value, other.value) && sorted(out) == sorted(other)
        norders += other.events != out.events
    end
    @test nclean > 150 && norders > 50
    # extra columns come along
    remap(v, f) = v isa Operand ? f(v) : v
    ir = parse_ir("func(%x) unordered {\n %a = refine %b [clock=%b]\n %b = refine %x [clock=3]\n return %a\n}"; columns=[Column(:clock, 0; remap)])
    new = copybody(ir; order=reverse)
    @test difference(copybody(ir), ir) === nothing && column(new, :clock).values == [0, 3, rowval(2), 0]
end

@testset "a small body that shows the failure" begin
    args = Any[1, 2]
    fails(x) = (out = interpret(x, args); out.kind in (:returned, :threw) && any(e -> e[1] === :scope, out.events))
    seed = findfirst(s -> fails(randomprogram(Xoshiro(s), 60)) && nrows(randomprogram(Xoshiro(s), 60).body) > 150, 1:500)
    ir = shrink(fails, randomprogram(Xoshiro(seed), 60))
    @test isempty(verify(ir)) && fails(ir) && nrows(ir.body) < 30
end

# The page is in the source tree, but not where Julia is installed.
const PAGE = joinpath(@__DIR__, "..", "..", "..", "doc", "src", "devdocs", "unifiedir.md")

global LIMIT::Int = 3
overlimit(x::Int) = abs(x) + LIMIT
"The interpreter of the page sees another `LIMIT`, and the numbers that it writes down are those of the calls."
function useinterpreter()
    interp = MyInterpreter(Base.get_world_counter(), Compiler.InferenceCache(), Dict(), Dict(GlobalRef(@__MODULE__, :LIMIT) => 0.5))
    mi = Base.method_instance(overlimit, (Int,))
    @test Compiler.InferenceState(Compiler.InferenceResult(mi), :no, interp).regions !== nothing
    src = Compiler.typeinf_code(interp, mi, false)
    @test src.rettype === Float64
    found = sort!([s => rt for ((m, s), rt) in interp.calls if m === mi]; by=first)
    @test map(first, found) == findall(x -> Meta.isexpr(x, :call), src.code) && map(last, found) == [Int, Float64]
    @test Base.infer_return_type(overlimit, (Int,)) === Int && overlimit(-1) == 4
end

isfile(PAGE) && @testset "examples in the documentation" begin
    blocks = [(m[1], String(m[2])) for m in eachmatch(r"^```(\w+)\n(.*?)^```"ms, read(PAGE, String))]
    texts = [s for (what, s) in blocks if what == "text"]
    @test length(texts) == 3 && count(b -> b[1] == "julia", blocks) == 6
    for text in texts
        text = replace(text, "Int64" => string(Int))
        @test shown(parse_ir(text; exact=true)) == text
    end
    @test is(runtext(texts[1], 12, 18), :returned, 6)
    @test is(runtext(texts[2], () -> 3, fail), :returned, (Failure(3), 3)) && runtext(texts[2], error, fail).value isa UndefVarError
    @test is(runtext(texts[3], true, 4), :returned, -7) && is(runtext(texts[3], false, 4), :returned, -3)
    for (what, code) in blocks
        what == "julia" && Base.include_string(@__MODULE__, code, "unifiedir.md")
    end
    Base.invokelatest(useinterpreter)
end

###################
# wrong on purpose #
###################

# Each changes one thing in a body, as a pass with a mistake would, or returns `nothing`.
pick(rng, ir, f) = (is = [i for i in 1:nrows(ir.body) if f(i)]; isempty(is) ? nothing : rand(rng, is))
function dropstash(rng, ir)
    i = pick(rng, ir, i -> kind(ir.body, i) === K_STASH && noperands(ir.body, i) > 0)
    i === nothing && return nothing
    new = copy(ir)
    s = new.body.stmts[i]
    new.body.stmts[i] = Stmt(s.kind, s.region, s.offset, Int32(0), s.aux, s.loc)
    return new
end
function swaparms(rng, ir)
    i = pick(rng, ir, i -> kind(ir.body, i) === K_IF)
    return i === nothing ? nothing : copybody(ir; swap = ==(i))
end
function loseexitvalue(rng, ir)
    b = ir.body
    i = pick(rng, ir, i -> kind(b, i) === K_EXIT && any(isrow, operands(b, i)))
    i === nothing && return nothing
    k = rand(rng, [k for k in 1:noperands(b, i) if isrow(operand(b, i, k))])
    new = copy(ir)
    setoperand!(new, i, k, UNDEF)
    return isempty(verify(new)) ? new : nothing # it was a token
end
function wrongregion(rng, ir)
    b = ir.body
    n(r) = length(params(b, r))
    others(i) = [r for r in regions(b, target(b, i)) if r != targetregion(b, i)]
    i = pick(rng, ir, i -> kind(b, i) === K_CONTINUE && !isempty(others(i)))
    i === nothing && return nothing
    new = copy(ir)
    r = rand(rng, others(i))
    s = b.stmts[i]
    # the same values as far as they go
    xs = Operand[k <= noperands(b, i) ? operand(b, i, k) : literalval!(new, rowtype(ir, params(b, r)[k]) === Bool ? false : 0) for k in 1:n(r)]
    append!(new.body.operands, xs)
    new.body.stmts[i] = Stmt(s.kind, s.region, Int32(length(new.body.operands) - length(xs)), Int32(length(xs)), Int32(r), s.loc)
    return new
end

@testset "controls: each mistake is noticed" begin
    for mistake in (dropstash, swaparms, loseexitvalue, wrongregion)
        made = noticed = 0
        for seed in 1:1500
            rng = Xoshiro(seed)
            ir = randomprogram(rng, rand(rng, 5:60))
            new = mistake(rng, ir)
            new === nothing && continue
            made += 1
            isempty(verify(new)) || error("the verifier sees it")
            noticed += any(_ -> (args = arguments(rng); difference(interpret(ir, args; check=false), interpret(new, args; check=false)) !== nothing), 1:3)
        end
        @test noticed > made ÷ 40 # often the row is not reached, or the value is not used
    end
end
