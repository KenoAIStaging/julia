# This file is a part of Julia. License is MIT: https://julialang.org/license

# Escape analysis on `UnifiedIR`. What is right comes from three places: the expectations of `EscapeAnalysis.jl`, runs of
# random programs in which each object is followed, and texts with what a person says about them.

module EscapeTests

using Test
include("passlib.jl")
const EA = Compiler.EscapeAnalysis
include("escapelib.jl")
include("escapeprograms.jl")

const 𝕃 = optimizer_lattice(NativeInterpreter())
analyze(ir::IR, cache) = EA.analyze_escapes(ir, 𝕃, cache)

mutable struct Pair_; a::Any; b::Any; end
mutable struct Single; a::Any; end
const LITERAL = Single(nothing)
nocache(_) = false
two(a, b) = nothing
more(a, bs...) = nothing

function escapes(text::String; objects=Any[], columns=Symbol[], cache=nocache)
    ir = parse_ir(text; objects, columns, mod=@__MODULE__)
    for i in 1:nrows(ir.body) # only what has the type `Union{}` throws
        kind(ir.body, i) in (K_NEW, K_SPLATNEW, K_CALL) && rowtype(ir, i) !== Union{} && setflag!(ir, i, NOTHROW)
    end
    return ir, analyze(ir, cache)
end
"Says the analysis that the object of row `i` is of this body and stays in it?"
inside(ir::IR, e, i::Int) = EA.staysinside(e, ir, i)
"The `n`th row of kind `k`"
nth(ir::IR, k::Kind, n::Int=1) = filter(i -> kind(ir.body, i) === k, 1:nrows(ir.body))[n]
info(e, i::Int) = EA.ignore_argescape(e[rowval(i)])
stays(e, i::Int) = EA.has_no_escape(info(e, i))
isreturned(e, i::Int) = EA.has_return_escape(info(e, i))
isall(e, i::Int) = EA.has_all_escape(e[rowval(i)])
isaliased(i::Int, j::Int, e) = EA.isaliased(i, j, e.state)

@testset "joins and regions" begin
    ir, e = escapes("""
        func(%f, %c::Bool) {
          %o = new Single(1)::Single
          %u = new Single(2)::Single
          if ^X %c {
            exit ^X (%o)
          } else {
            %v = new Single(3)::Single
            exit ^X (%v)
          }
          out %r::Single
          call getfield(%u, :a)
          return %r
        }""")
    o, u, v = nth(ir, K_NEW, 1), nth(ir, K_NEW, 2), nth(ir, K_NEW, 3)
    @test isreturned(e, o) && isreturned(e, v) && stays(e, u) && !isall(e, o)
    @test isaliased(o, nth(ir, K_OUT), e) && isaliased(v, nth(ir, K_OUT), e) && !isaliased(u, o, e)
    @test nth(ir, K_CALL) in e[rowval(u)].Liveness && !(nth(ir, K_CALL) in e[rowval(o)].Liveness)

    # through the parameter of a loop, a field, and out again
    ir, e = escapes("""
        func(%f, %c::Bool) {
          %s = new Single(1)::Single
          %u = new Single(1)::Single
          loop ^L (%s) {
            param %p::Single
            %n = new Single(2)::Single
            call setfield!(%n, :a, %p)
            if ^X %c {
              continue ^L (%n)
            } else {
              %g = call getfield(%p, :a)
              exit ^L (%g)
            }
            unreachable
          }
          out %r
          return %r
        }""")
    @test isreturned(e, nth(ir, K_NEW, 1)) && stays(e, nth(ir, K_NEW, 2)) && isreturned(e, nth(ir, K_NEW, 3))

    # The state of a handler, and what is thrown to it
    body(stash, thrown="1") = """
        func(%f, %c::Bool) {
          %o = new Single(1)::Single
          %u = new Single(2)::Single
          try ^T (undef, 0) {
            $stash
            call throw($thrown)::Union{}
            unreachable
          } catch {
            param %e, %s
            return %s
          }
          unreachable
        }"""
    ir, e = escapes(body("stash ^T (%o)"))
    @test isreturned(e, nth(ir, K_NEW, 1)) && !isall(e, nth(ir, K_NEW, 1)) && stays(e, nth(ir, K_NEW, 2))
    ir, e = escapes(body("stash ^T (keep)"))
    @test stays(e, nth(ir, K_NEW, 1))
    ir, e = escapes(body("nop", "%o"))
    @test isall(e, nth(ir, K_NEW, 1)) && stays(e, nth(ir, K_NEW, 2))
    # The exception may come from elsewhere, and so be known elsewhere.
    ir, e = escapes("""
        func(%f) {
          %o = new Single(1)::Single
          try ^T (undef) {
            call throw(1)::Union{}
            unreachable
          } catch {
            param %e
            call setfield!(%e, :a, %o)
            exit ^T
          }
          return 1
        }""")
    @test isall(e, 2)
    # not to a handler
    ir, e = escapes("func(%f) {\n %o = new Single(1)::Single\n call throw(%o)::Union{}\n unreachable\n}")
    @test EA.has_thrown_escape(e[rowval(2)], 3) && !isall(e, 2)
    # what a `try` gives all that it calls as scope
    ir, e = escapes("func(%f) {\n %o = new Single(1)::Single\n try ^T (%o) {\n exit ^T\n }\n return 1\n}")
    @test isall(e, 2)
end

@testset "objects of others" begin
    stored(before) = """
        func(%f, %c::Bool, %p::Ptr{Any}) {
          %o = new Single(1)::Single
          $before
          call setfield!(%x, :a, %o)
          return 1
        }"""
    of(before; kw...) = ((ir, e) = escapes(stored(before); kw...); e[rowval(nth(ir, K_NEW))])
    @test EA.has_no_escape(of("%x = new Single(1)::Single")) # the control
    @test EA.has_all_escape(of("%x = call Core.ifelse(%c, LITERAL, LITERAL)::Single"))
    @test EA.has_all_escape(of("%x = refine LITERAL::Single"))
    @test EA.has_all_escape(of("%x = foreigncall &1 (%p)::Single";
        objects=Any[Expr(:foreigncall, Expr(:tuple, QuoteNode(:jl_value_ptr)), Any, Core.svec(Ptr{Cvoid}), 0, QuoteNode(:ccall))]))
    @test EA.has_all_escape(of("%x = call Core.Intrinsics.pointerref(%p, 1, 1)"))
    # by another name; either of the two may be the root of the set
    @test EA.has_all_escape(of("%q = call Core.Intrinsics.pointerref(%p, 1, 1)\n block ^A {\n exit ^A (%q)\n }\n out %x::Single"))
    @test EA.has_all_escape(of("%n = new Single(2)::Single\n %m = refine %n::Single\n %k = refine %m::Single\n" *
        "%q = call Core.Intrinsics.pointerref(%p, 1, 1)\n %x = call Core.ifelse(%c, %k, %q)::Single"))
    # what an operation of a package gives, and one without regions
    @test EA.has_all_escape(of("ext ^E :closure () {\n param %self\n return LITERAL\n }\n out %x::Single"))
    @test EA.has_all_escape(of("%x = ext :thing ()::Single"))

    # No escape, and still not only here
    ir, e = escapes("""
        func(%f, %a::Single, %p::Ptr{Any}) {
          %o = new Single(LITERAL)::Single
          %x = call Core.Intrinsics.pointerref(%p, 1, 1)
          %r = call getfield(%o, :a)
          %u = new Single(1)::Single
          %s = refine %u::Single
          return 1
        }""")
    @test all(i -> stays(e, i), 2:8) && filter(i -> inside(ir, e, i), 2:8) == [2, 3, 4, 7, 8]
    @test EA.has_all_escape(of("%x = refine 1\n call Core.Intrinsics.pointerset(%p, %o, 1, 1)"))
end

@testset "fields" begin
    # `splatnew` takes the fields of a tuple, of which each may be the one that is read
    ir, e = escapes("""
        func(%f) {
          %o = new Single(1)::Single
          %u = new Single(1)::Single
          %t = call tuple(1, %o)::Tuple{Int,Single}
          %n = splatnew Pair_(%t)::Pair_
          %r = call getfield(%n, :b)
          return %r
        }""")
    @test isreturned(e, 2) && stays(e, 3)
    # Two types meet, and one of them has fewer fields.
    ir, e = escapes("""
        func(%f, %c::Bool) {
          %o = new Single(1)::Single
          %n = new Pair_(1, %o)::Pair_
          %m = new Single(2)::Single
          if ^X %c {
            exit ^X (%n)
          } else {
            exit ^X (%m)
          }
          out %r::Union{Pair_,Single}
          %x = call getfield(%r, :b)
          return %x
        }""")
    @test isreturned(e, 3)
    # The same without a look at the fields
    ir, e = escapes("""
        func(%f, %c::Bool) {
          %o = new Single(1)::Single
          %n = new Pair_(1, %o)::Pair_
          %m = new Single(2)::Single
          %r = call Core.ifelse(%c, %n, %m)
          return %r
        }""")
    @test isreturned(e, 3)
    # Which field is known: the other stays.
    ir, e = escapes("""
        func(%f, %c::Bool) {
          %o = new Single(1)::Single
          %u = new Single(1)::Single
          %n = new Pair_(%u, %o)::Pair_
          %x = call getfield(%n, :b)
          return %x
        }""")
    @test isreturned(e, 3) && stays(e, 4) && stays(e, 5)
end

@testset "calls" begin
    # The function of a finalizer is called at any time, the object is no escape.
    ir, e = escapes("func(%f) {\n %o = new Single(1)::Single\n %u = new Single(1)::Single\n call Core.finalizer(%o, %u)\n return 1\n}")
    @test isall(e, 2) && stays(e, 3)
    # An object is alive from the first to the last of a pair, also if the token goes through the end of an operation.
    ir, e = escapes("""
        func(%f) {
          %o = new Single(1)::Single
          block ^B {
            %t = gc_preserve_begin (%o)
            exit ^B (%t)
          }
          out %s
          gc_preserve_end %s
          return 1
        }""")
    @test stays(e, 2) && nth(ir, K_GC_PRESERVE_BEGIN) in e[rowval(2)].Liveness && nth(ir, K_GC_PRESERVE_END) in e[rowval(2)].Liveness
    # What nobody has said anything about
    ir, e = escapes("""
        func(%f) {
          %o = new Single(1)::Single
          %u = new Single(1)::Single
          %v = new Single(1)::Single
          ext ^E :closure (%o) {
            param %self
            %w = call getfield(%u, :a)
            return %w
          }
          call getfield(%v, :a)
          return 1
        }""")
    @test isall(e, 2) && isall(e, 3) && stays(e, 4)
    # A copy leads to the same objects.
    ir, e = escapes("func(%f) {\n %o = new Single(1)::Single\n %t = call tuple(%o)::Tuple{Single}\n %r = copyast %t\n return %r\n}")
    @test isreturned(e, 2) && nth(ir, K_COPYAST) in e[rowval(3)].Liveness
end

@testset "calls that have a cache" begin
    call(T, after="return 1", args="%o, %u"; flag=0) = """
        func(%f) {
          %o = new Single(1)::Single
          %u = new Single(1)::Single
          %v = new Single(1)::Single
          %r = invoke &1 %f($args)::$T [flag=$flag]
          $after
        }"""
    # `today`: as the analysis of `IRCode` writes it
    callee(text; today=false) = (e = escapes(text)[2]; known = EA.ArgEscapeCache(today ? e.state : e); _ -> known)
    objects = Any[Base.method_instance(two, (Single, Single))]
    # Nothing is known of it: what it gets may be anywhere afterwards, and so may what it returns.
    ir, e = escapes(call("Single", "call setfield!(%r, :a, %v)\n return 1"; flag=NOTHROW); objects)
    @test isall(e, 2) && isall(e, 3) && isall(e, 4) && !inside(ir, e, 5)
    # It is known that it has no effect. It may throw what it gets, or return it.
    harmless(_) = true
    ir, e = escapes(call("Nothing"); objects, cache=harmless)
    @test all(i -> EA.has_thrown_escape(e[rowval(i)], 5) && !isreturned(e, i) && 5 in e[rowval(i)].Liveness, 2:3) && stays(e, 4)
    ir, e = escapes(call("Nothing"; flag=NOTHROW); objects, cache=harmless)
    @test all(i -> stays(e, i) && 5 in e[rowval(i)].Liveness, 2:3)
    ir, e = escapes(call("Single", "return %r"; flag=NOTHROW); objects, cache=harmless)
    @test isreturned(e, 2) && isreturned(e, 3) && stays(e, 4)
    # A `SimpleVector` has no identity, but what is in it does.
    ir, e = escapes(call("Core.SimpleVector", "return %r"; flag=NOTHROW); objects, cache=harmless)
    @test isreturned(e, 2) && isreturned(e, 3) && stays(e, 4)
    # It gets at nothing else: so what it returns is new, or it is an argument.
    stored = "call setfield!(%r, :a, %v)\n return 1"
    ir, e = escapes(call("Single", stored; flag=NOTHROW); objects, cache=harmless)
    @test stays(e, 4) && inside(ir, e, 5)
    ir, e = escapes(call("Single", stored, "%o, LITERAL"; flag=NOTHROW); objects, cache=harmless)
    @test isall(e, 4) && !inside(ir, e, 5)
    ir, e = escapes(call("Single", stored, "Single, 1"; flag=NOTHROW); objects, cache=harmless)
    @test stays(e, 4) && inside(ir, e, 5)
    # An argument may be in a field of it. (A literal is called: nothing is known of the fields of `%f`.)
    ir, e = escapes(replace(call("Single", "%x = call getfield(%r, :a)\n return %x"; flag=NOTHROW), "%f(%o" => "two(%o"); objects, cache=harmless)
    @test isreturned(e, 2) && isreturned(e, 3) && stays(e, 4)
    # With a cache that only says something of the arguments, it may be known elsewhere: that is no escape of its arguments, but one of what is stored there.
    nothing_ = callee("func(%f, %a::Single, %b::Single) {\n return 1\n}")
    ir, e = escapes(call("Single", "call setfield!(%r, :a, %v)\n return 1"); objects, cache=nothing_)
    @test isall(e, 4) && stays(e, 2) && stays(e, 3) && 5 in e[rowval(2)].Liveness
    # An argument that escapes everywhere may be what it returns.
    keeps = callee("func(%f, %a::Single, %b::Single) {\n call %f(%a)\n return %a\n}")
    ir, e = escapes(call("Single"); objects, cache=keeps)
    @test isall(e, 2) && isall(e, 5) && stays(e, 3)
    # It stores one argument in another, behind an object of its own.
    stores = callee("func(%f, %a::Single, %b::Single) {\n %n = new Single(%b)::Single\n call setfield!(%a, :a, %n)\n return 1\n}")
    ir, e = escapes(call("Nothing", "return %o"); objects, cache=stores)
    @test isreturned(e, 3) && !isall(e, 3) && stays(e, 4)
    # into an object of others
    ir, e = escapes(replace(call("Nothing", "return 1", "%g, %u"), "%v = new Single(1)" => "%g = foreigncall &2 (0)");
        objects=push!(copy(objects), Expr(:foreigncall, Expr(:tuple, QuoteNode(:jl_value_ptr)), Any, Core.svec(Int), 0, QuoteNode(:ccall))), cache=stores)
    @test isall(e, 3) && stays(e, 2)
    # It stores what others have in an argument, and we store something there.
    after = "%x = call getfield(%o, :a)::Single\n call setfield!(%x, :a, %v)\n return 1"
    fills = "func(%f, %a::Single, %b::Single) {\n call setfield!(%a, :a, LITERAL)\n return 1\n}"
    ir, e = escapes(call("Nothing", after); objects, cache=callee(fills))
    @test isall(e, 4) && stays(e, 3) && inside(ir, e, 3) && !inside(ir, e, 6)
    ir, e = escapes(call("Nothing", after); objects, cache=nothing_)
    @test stays(e, 4) && inside(ir, e, 6)
    # A cache that does not say it
    ir, e = escapes(call("Nothing", after); objects, cache=callee("func(%f, %a::Single, %b::Single) {\n return 1\n}"; today=true))
    @test isall(e, 4) && stays(e, 3)
    # Which of the arguments that have no name of their own was it?
    last_ = callee("func(%f, %a::Single, %b::Tuple{Single,Single}) {\n %x = call getfield(%b, 2)::Single\n call setfield!(%a, :a, %x)\n return 1\n}")
    ir, e = escapes(call("Nothing", "return %o", "%o, %u, %v"); objects=Any[Base.method_instance(more, (Single, Single, Single))], cache=last_)
    @test isreturned(e, 4) && isreturned(e, 3)
    ir, e = escapes(call("Nothing", "return %o", "%o, 1, %v"); objects=Any[Base.method_instance(more, (Single, Int, Single))], cache=last_)
    @test isreturned(e, 4) && stays(e, 3)
    # It stores one of them in another.
    among = callee("func(%f, %a::Single, %b::Tuple{Single,Single}) {\n %x = call getfield(%b, 1)::Single\n %y = call getfield(%b, 2)::Single\n call setfield!(%x, :a, %y)\n return 1\n}")
    ir, e = escapes(call("Nothing", "return %u", "%o, %u, %v"); objects=Any[Base.method_instance(more, (Single, Single, Single))], cache=among)
    @test isreturned(e, 4) && isreturned(e, 3) && stays(e, 2)
end

# The type of a join promises nothing: here a row that says `Int` gives an object.
@testset "types of joins" begin
    text(T) = """
        func(%f, %c::Bool) {
          %o = new Single(1)::Single
          block ^A {
            exit ^A (%o)
          }
          out %x::$T
          block ^B {
            exit ^B (%x)
          }
          out %y::$T
          return %y
        }"""
    @test isreturned(escapes(text("Any"))[2], 3) && isreturned(escapes(text("Int"))[2], 3)
end

# What the analysis says of a program has to be true in each run of it: which objects others can get at in the end, which
# rows did something with them, which rows are the same object.
@testset "random programs" begin
    cache = LibraryCache(analyze)
    wrong, kept, rows = String[], 0, 0
    for seed in 1:400
        rng = Xoshiro(seed)
        EVERYCACHE[] = seed % 3 == 0
        ir = cellprogram(rng, rand(rng, 4:20); marks=seed % 4 == 0)
        isempty(verify(ir)) || continue
        e = analyze(ir, cache)
        kept += count(i -> hasvalue(kind(ir.body, i)) && stays(e, i), 1:nrows(ir.body))
        rows += nrows(ir.body)
        for s in 1:3
            k, w = wrongclaims(ir, e; seed=s)
            k in (:returned, :threw, :limit) || push!(w, "no run: $k")
            isempty(w) || push!(wrong, "seed $seed: $(first(w))")
        end
    end
    foreach(println, first(wrong, 3))
    @test isempty(wrong)
    @test rows > 10_000 && kept > rows ÷ 5 # else it says nothing
end

end # module

# The same questions as for `IRCode`
withenv("JULIA_TEST_UNIFIED_ESCAPE" => "1") do
    @testset "EscapeAnalysis.jl" include("../EscapeAnalysis.jl")
end
