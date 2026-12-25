# This file is a part of Julia. License is MIT: https://julialang.org/license

# Constant evaluation on a shared body. What is right comes from the reference interpreter, from this session's compiler,
# and from today's evaluation of the same body as an `IRCode`.

include("passlib.jl")

using .Compiler: Const, DecodedBody, EvaluatedBody, SemiConcreteResult, WorldRange, evaluatebody, ownbody
const 𝕃 = Compiler.typeinf_lattice(NativeInterpreter())
le(@nospecialize(a), @nospecialize(b)) = Compiler.:(⊑)(𝕃, a, b)

"`ir`, a body for the parameters of `mi`, as the evaluation wants it."
decoded(ir::IR) = DecodedBody(ir, Compiler.joinindex(ir.body)..., Compiler.SpecInfo(length(params(ir.body, 1)), false, false, nothing))
"What the shared body holds."
function contents(d::DecodedBody)
    b = d.ir.body
    return (copy(b.stmts), copy(b.operands), copy(b.literals), copy(b.regions), copy(d.ir.type), copy(d.ir.flag), copy(d.ir.info), copy(d.fed), copy(d.start))
end
same(a, b) = all(map((x, y) -> length(x) == length(y) && all(((p, q),) -> p === q, zip(x, y)), a, b))
evaluated(d::DecodedBody, mi::Core.MethodInstance, argtypes::Vector{Any}) =
    evaluatebody(NativeInterpreter(), d, mi, argtypes, WorldRange(1, typemax(UInt)), nothing)

"How many rows a body of its own has less, at the least: of each stretch of dead rows an `unreachable` can stay."
function deadrows(skip::Vector{Int32})
    n, i = 0, 1
    while i <= length(skip)
        skip[i] == 0 && (i += 1; continue)
        n += skip[i] - i
        i = skip[i] + 1
    end
    return n
end

twoints(x::Int, y::Int) = x
@testset "random programs" begin
    mi = calledinstance(twoints, (Int, Int))
    nconst = ndead = nworse = nloops = nrefused = 0
    for seed in 1:600
        rng = Xoshiro(seed)
        ir = randomprogram(rng, rand(rng, 5:60); self=true)
        ir.sptypes = Compiler.VarState[]
        ir.debuginfo = Core.DebugInfo(:none)
        foreach(i -> kind(ir.body, i) === K_CALL && setflag!(ir, i, rowflag(ir, i) | Compiler.effectflags(𝕃, ir, i)), 1:nrows(ir.body))
        d = decoded(ir)
        before = contents(d)
        for known in ((true, false), (false, true), (true, true))
            args = Any[twoints, rand(rng, 0:9), rand(rng, 0:9)]
            argtypes = Any[Const(twoints), (known[k] ? Const(args[k+1]) : Int for k in 1:2)...]
            x = evaluated(d, mi, copy(argtypes))
            new = ownbody(x.body)
            new.sptypes = nothing
            wrong = isempty(verify(new)) ? sameruns(ir, new, (args,); native=seed % 5 == 0) : "not valid: $(first(verify(new)))"
            out = interpret(ir, deepcopy(args))
            wrong === nothing && out.kind === :returned && !le(Const(out.value), x.rettype) && (wrong = "$(out.value) is not in $(x.rettype)")
            wrong === nothing && out.kind === :threw && x.nothrow && (wrong = "it throws")
            wrong === nothing && nrows(new.body) > nrows(ir.body) - deadrows(x.body.skip) && (wrong = "dead rows are left")
            @test wrong === nothing
            wrong === nothing || println("seed ", seed, ", ", argtypes, ": ", wrong)
            nconst += x.rettype isa Const
            ndead += !isempty(x.body.skip)
            # today's evaluation of the same body
            code = export_ircode(ir)
            irsv = Compiler.IRInterpretationState(NativeInterpreter(), d.spec_info, code, mi, copy(argtypes), UInt(1), typemax(UInt))
            rettype = try
                first(Compiler.ir_abstract_constant_propagation(NativeInterpreter(), irsv))
            catch e
                e isa Union{AssertionError,UndefRefError} || rethrow()
                nrefused += 1 # a row that throws in front of a `try`, or an undefined value
                Any
            end
            nworse += !le(x.rettype, rettype)
        end
        nloops += any(i -> kind(ir.body, i) === K_ANYLOOP, 1:nrows(ir.body))
        @test same(before, contents(d))
    end
    @test nconst > 50 && ndead > 300 && nloops > 200
    # Not everything has to be found, but not less than today in more than a few.
    @test nworse <= 2
    @test nrefused <= 40
end

@testset "types that nest too deep" begin
    # Several loops, each of which puts a union into a tuple in a union, make types that take hours to compare. So a join
    # does not get such a type, unless inference has found one there.
    ir = parse_ir("""
        func(%1::Any, %2::Any, %3::Bool) {
          if ^4 %3 {
            exit ^4 (%2)
          } else {
            exit ^4 (%2)
          }
          out %7::Any
          return %7
        }""")
    ir.sptypes = Compiler.VarState[]
    ir.debuginfo = Core.DebugInfo(:none)
    mi = calledinstance((x, y::Bool) -> x, (Any, Bool))
    T = Int
    for n in 1:8
        T = Union{Int,Tuple{T}}
        rettype = evaluated(decoded(ir), mi, Any[Any, T, Bool]).rettype
        @test rettype === (Compiler.unioncomplexity(T) <= Compiler.MAX_JOIN_NESTING ? T : Any)
    end
    @test Compiler.unioncomplexity(T) > Compiler.MAX_JOIN_NESTING
end

@testset "a call that reads an undefined value" begin
    # The optimizer makes such calls, for a part of a value that is not used there. They do not end control.
    ir = parse_ir("""
        func(%1::Any, %2::Bool, %3::Int) {
          if ^4 %2 {
            exit ^4 (undef)
          } else {
            exit ^4 (%3)
          }
          out %7::Int
          %8 = call ifelse(%2, %7, 1)::Int
          if ^9 %2 {
            return %3
          } else {
            return %8
          }
          unreachable
        }""")
    ir.sptypes = Compiler.VarState[]
    ir.debuginfo = Core.DebugInfo(:none)
    mi = calledinstance((c::Bool, x::Int) -> x, (Bool, Int))
    @test evaluated(decoded(ir), mi, Any[Any, Const(true), Int]).rettype === Int
    @test evaluated(decoded(ir), mi, Any[Any, Const(false), Const(5)]).rettype === Const(1)
    # nor does a `refine` of such a value
    ir = parse_ir("""
        func(%1::Any, %2::Bool, %3::Int) {
          if ^4 %2 {
            exit ^4 (undef)
          } else {
            exit ^4 (%3)
          }
          out %7::Int
          %8 = refine %7::Int
          return %3
        }""")
    ir.sptypes = Compiler.VarState[]
    ir.debuginfo = Core.DebugInfo(:none)
    @test evaluated(decoded(ir), mi, Any[Any, Const(true), Int]).rettype === Int
end

@testset "a join that lost an exit" begin
    # A pass has put the 1 into the tuple and left its type. What uses the join is looked at again, and that finds it.
    ir = parse_ir("""
        func(%1::Any, %2::Bool, %3::Any) {
          if ^4 %2 {
            exit ^4 (%3)
          } else {
            exit ^4 (2)
          }
          out %7::Any
          %8 = call tuple(1, %7)::Tuple{Int,Any}
          return %8
        }""")
    ir.sptypes = Compiler.VarState[]
    ir.debuginfo = Core.DebugInfo(:none)
    mi = calledinstance((c::Bool, x) -> x, (Bool, Any))
    @test evaluated(decoded(ir), mi, Any[Any, Const(true), Any]).rettype == Compiler.PartialStruct(𝕃, Tuple{Int,Any}, Any[Const(1), Any])
end

##############
# real calls #
##############

module Evaluated
import ..Compiler
@noinline seen(@nospecialize(x...)) = (Main.event(x...); x[1])
Base.@assume_effects :foldable @noinline odd(y::Int) = isodd(y) ? throw(DomainError(y)) : y
# one arm
Base.@assume_effects :foldable @inline pick(c::Bool, t::NTuple{3,Int}, i::Int) = c ? t[1] : t[i] + odd(i)
picks(t::NTuple{3,Int}, i::Int) = pick(true, t, i)
# several returns, of which one is left; none is left
Base.@assume_effects :foldable @inline function returns(n::Int, y::Int)
    n == 1 && return y
    y > 3 && n == 2 && return "a"
    n == 3 && throw(DomainError(y))
    return (y, odd(n))
end
returns1(y::Int) = returns(1, y)
returns2(y::Int) = returns(2, y)
returns3(y::Int) = (y > 2 && returns(3, y); y)
returns4(y::Int) = returns(4, y)
# control does not get past a row in the middle of a region
Base.@assume_effects :foldable @inline function stops(n::Int, y::Int)
    a = y > 4 ? odd(n) : y
    return a + (y > 1 ? 1 : odd(y))
end
stops1(y::Int) = stops(1, y)
# a loop with several headers, two of which jump only to each other when `c` holds
Base.@assume_effects :foldable @inline function headers(c::Bool, y::Int)
    n = 0
    c || @goto left
    @label top
    n += 1
    n > y && return 0
    c || @goto right
    @goto top
    @label left
    n += 1
    n > 20 && return "left"
    y & n == 1 && @goto top
    @label right
    n += 1
    n > 20 && return "right"
    @goto left
end
headers1(y::Int) = headers(true, y)
headers2(y::Int) = headers(false, y)
# the parameters of a handler come from the stashes that are alive
Base.@assume_effects :foldable @inline function handler(c::Bool, y::Int)
    v = 0
    try
        c || (v = "s")
        odd(y)
        v = c ? 2.5 : "t"
        odd(y + 1)
    catch
        return v
    end
    return nothing
end
handler1(y::Int) = handler(true, y)
handler2(y::Int) = handler(false, y)
# types that get narrower with each walk, without an end
Base.@assume_effects :foldable @inline function deeper(c::Bool, y::Int)
    x = c ? 1 : "s"
    for i in 1:y; x = (x,); end
    return x
end
deeper1(y::Int) = deeper(true, y)
# What comes back to the start of a loop, and is returned there, is known only after the first walk.
Base.@assume_effects :foldable @inline function comesback(c::Bool, n::Int)
    v = nothing
    while n > 0
        n % 7 == 3 && return v
        v = c ? 1.5 : "a"
        n -= 1
    end
    return v
end
comesback1(y::Int) = comesback(true, y)
# an evaluation in an evaluation
Base.@assume_effects :foldable inner(c::Bool, x::Int) = c ? x + 1 : "s"
Base.@assume_effects :foldable @inline outer(c::Bool, x::Int) = ((@noinline inner(c, x)), x)
outer1(y::Int) = outer(true, y)
# The part "is `v` an `Int`" of `ifelse(c2, v, 1)` is undefined where `v` is a type, and read there by an `ifelse` of its own.
struct Box{T}; v::T; end
struct Two; a; b::Int; end
Base.@assume_effects :foldable @inline function undefined(c1::Bool, c2::Bool, k::Int, y::Int)
    v = c1 ? 2 : (y, nothing)
    w = getfield((v, y, 1.5), k > 2 ? 1 : 2)
    if w isa Tuple
        v = v
    else
        w = Box(v)
        v = typeof(v)
    end
    v = Core.ifelse(c2, v, 1)
    n = 0
    while v isa Int && n < 4
        n += 1
        y > 3 && (w = v)
        w = Two(w, k)
    end
    return (n, y, w)
end
undefined1(y::Int) = undefined(true, true, 4, y)
# inference says `Box{T} where T<:(Type{<:...})` for the `Box{DataType}`, which excludes the right type
Base.@assume_effects :foldable @inline function excluded(c::Bool, y::Int, z::Tuple)
    x = c ? (y, 1) : z
    return (Box(typeof(x)), y)
end
excluded1(y::Int) = excluded(true, y, Base.inferencebarrier(())::Tuple)
# a static parameter, a splat, varargs, and bounds
Base.@assume_effects :foldable @inline sparam(::Type{T}, x::S, xs...) where {T,S} = (T, S, length(xs), tuple(x, xs...)...)
sparams(y::Int) = sparam(Float64, y, 1, y)
Base.@assume_effects :foldable Base.@propagate_inbounds bounds(c::Bool, t::NTuple{3,Int}, i::Int) = c ? t[i] : 0
bounds1(y::Int) = bounds(true, (1, 2, y), y)
end
const CALLS = (:returns1, :returns2, :returns3, :returns4, :stops1, :headers1, :headers2, :handler1, :handler2, :deeper1, :comesback1, :outer1, :undefined1, :excluded1, :sparams, :bounds1)

"""
What `f(y)` does, from its lowered code: only what it calls is optimized. In a build without the passes on `UnifiedIR`, the
native `f` can be wrong, since `irinterp` loses what a `try` body assigns (`handler1`).
"""
function wanted(@nospecialize(f), y::Int)
    m = only(methods(f))
    ir = UnifiedIR.import_slots(Base.uncompressed_ir(m), Any[Any for _ in 1:m.nargs], Core.svec())
    return interpret(ir, Any[f, y]; foreign=compiled())
end

"The results of constant evaluations in the call infos of the inferred `f(::types...)`."
function results(@nospecialize(f), @nospecialize(types))
    found = SemiConcreteResult[]
    interp = nativeinterpreter(true)
    frame = Compiler.typeinf_frame(interp, calledinstance(f, types), false)
    find(x) = x isa SemiConcreteResult ? push!(found, x) :
        x isa Union{Compiler.CallInfo,Vector} ? foreach(find, x isa Vector ? x : Any[getfield(x, k) for k in 1:nfields(x) if isdefined(x, k)]) : nothing
    foreach(find, frame.stmt_info)
    return found, interp
end

@testset "real calls: $name" for name in CALLS
    f = getglobal(Evaluated, name)
    found, _ = results(f, (Int,))
    @test !isempty(found)
    @test all(x -> x.ir isa EvaluatedBody, found)
    for x in found
        Compiler.verify_ir(Compiler.semiconcrete_ircode(x))
    end
    for y in (-1, 0, 1, 2, 3, 4, 5, 9)
        # Today's inliner in `sourceruns` is not asked: the passes that work on `UnifiedIR` get the results, as in a build.
        want = wanted(f, y)
        opt = Compiler.OptimizationState(Compiler.typeinf_frame(nativeinterpreter(true), calledinstance(f, (Int,)), false), nativeinterpreter(true))
        for ir in (Compiler.unified_passes(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt),)
            @test isempty(verify(ir))
            @test difference(want, interpret(ir, Any[f, y]; foreign=compiled())) === nothing
            usesself(ir) || @test difference(want, outcome(() -> compile(ir)(y))) === nothing
        end
    end
end

@testset "what is found" begin
    only1(f, types=(Int,)) = first(results(f, types)[1])
    rettype(x) = (ir = Compiler.semiconcrete_ircode(x); Compiler.compute_ir_rettype(ir))
    x = only1(Evaluated.picks, (NTuple{3,Int}, Int))
    @test x.effects.nothrow && x.effects.noub === Compiler.ALWAYS_TRUE && !isempty(x.ir.skip)
    @test rettype(only1(Evaluated.headers1)) === Int
    @test rettype(only1(Evaluated.handler1)) == Union{Nothing,Int,Float64}
    @test rettype(only1(Evaluated.comesback1)) == Union{Nothing,Float64}
    @test rettype(only1(Evaluated.outer1)) === Tuple{Int,Int}
    # nothing is left of the call but its value
    ir = Compiler.typeinf_ircode(nativeinterpreter(true), calledinstance(Evaluated.returns1, (Int,)), nothing)[1]
    @test all(x -> x === nothing || x isa Core.ReturnNode, ir.stmts.stmt)
    # the bodies stay with the interpreter
    found, interp = results(Evaluated.outer1, (Int,))
    @test haskey(interp.inf_cache.decoded, found[1].edge) && found[1].ir.decoded === interp.inf_cache.decoded[found[1].edge]
end

###################################################
# what a result promises, and what it depends on  #
###################################################

module Promised
Base.@assume_effects :foldable @noinline odd(y::Int) = y > 2 ? throw(DomainError(y)) : y
# The evaluation of `check` in `inside` has an error that depends on `y`.
Base.@assume_effects :foldable @noinline check(c::Bool, y::Int) = ((c ? odd(y) : 0); (c, y))
Base.@assume_effects :foldable @inline inside(c::Bool, y::Int) = (check(c, y); y)
inside1(y::Int) = inside(true, y)
# only one arm runs
Base.@assume_effects :foldable @inline onearm(c::Bool, y::Int) = c ? (y + 1, y) : (gcd(y, 3), y)
onearm1(y::Int) = onearm(true, y)
# an `if` whose condition is no `Bool`
Base.@assume_effects :foldable @inline nobool(c::Bool, k, y::Int) = ((c ? k : true) ? nothing : nothing; y)
nobool1(y::Int) = nobool(true, 1, y)
# a row that is only right if it checks the bounds, in the callee itself and in one that is evaluated in it
Base.@propagate_inbounds at(c::Bool, t::NTuple{3,Int}, i::Int) = c ? t[i] : 0
at1(y::Int) = at(true, (1, 2, 3), y)
Base.@propagate_inbounds atnested(c::Bool, t::NTuple{3,Int}, i::Int) = ((@noinline at(c, t, i)), i)
atnested1(y::Int) = atnested(true, (1, 2, 3), y)
# `many` has more methods than inference looks at if it only knows `Any`, so only the evaluation finds the one for `Int`.
for T in (Int, String, Symbol, Float64, Tuple)
    @eval Base.@assume_effects :foldable @noinline many(x::$T) = x
end
Base.@nospecializeinfer Base.@assume_effects :foldable @inline direct(c::Bool, @nospecialize(x)) = c ? (many(x), 1) : 2
direct1(y::Int) = direct(true, y)
# Two of each: once `below` is in the global cache it has no code there, since it is not inlined.
for k in 1:2
    below, nested = Symbol(:below, k), Symbol(:nested, k)
    @eval Base.@nospecializeinfer Base.@assume_effects :foldable @noinline $below(c::Bool, @nospecialize(x)) = c ? (many(x), 1) : 2
    @eval Base.@nospecializeinfer Base.@assume_effects :foldable @inline $nested(c::Bool, @nospecialize(x)) = ($below(c, x), c)
end
callnested1(y::Int) = nested1(true, y)
# The first walk of the loop asks for `many(::Union{Int,String})`, the second one only for `many(::Int)`.
Base.@nospecializeinfer Base.@assume_effects :foldable @inline function twice(c::Bool, @nospecialize(g), k::Int, n::Int)
    v = 1
    w = nothing
    for _ in 1:n
        w = (c ? many : g)(v)
        v = c ? 2 : k > 3 ? "a" : 3
    end
    return (w, n)
end
twice1(y::Int) = twice(true, sin, y, y)
# calls itself with an argument that stays the same
Base.@assume_effects :foldable @noinline deep(k::Int, n::Int) = n <= 0 ? k : deep(k, n - 1) + 1
Base.@assume_effects :foldable @inline recursive(k::Int, n::Int) = (deep(k, n), n)
recursive1(y::Int) = recursive(7, y)
Base.@assume_effects :foldable @noinline later(k::Int, y::Int) = y > k ? throw(DomainError(y)) : y
Base.@assume_effects :foldable @inline calllater(k::Int, y::Int) = (later(k, y), y)
calllater1(y::Int) = calllater(2, y)
# the elements of a `Core.svec` that is splatted
Base.@assume_effects :foldable @inline svec(c::Bool, x::Int, @nospecialize(f)) = (c ? tuple : f)(Core.svec(x, c)...)
svec1(y::Int, @nospecialize(z)) = svec(true, y, z)
# That the result says something about `x` is only found by inference with constants. The evaluation leaves that to it.
Base.@constprop :aggressive Base.@assume_effects :foldable isvalue(c::Bool, @nospecialize(x)) = c ? x isa Int : c
isvalue1(@nospecialize(x)) = isvalue(true, x) ? x : 0
end

@testset "what does not run is not inlined" begin
    ir = optimized(Promised.onearm1, (Int,), Compiler.STAGE_INLINING)
    @test !any(i -> kind(ir.body, i) in (K_IF, K_INVOKE), 1:nrows(ir.body))
    @test Promised.onearm1(4) == (5, 4)
end

"Is there an edge to the method `f(::T)` below `e`?"
hasedge(@nospecialize(e), f::Symbol, @nospecialize(T)) =
    e isa Compiler.LocalInferenceProof ? any(e -> hasedge(e, f, T), e.edges) :
    e isa Core.CodeInstance ? hasedge(Compiler.get_ci_mi(e), f, T) :
    e isa Core.MethodInstance && e.def.name === f && fieldtype(e.def.sig, 2) === T

@testset "what a result promises" begin
    evaluation(f, types=(Int,)) = only(results(f, types)[1])
    for f in (Promised.inside1, Promised.nobool1)
        x = evaluation(f)
        @test x.ir isa EvaluatedBody && !x.effects.nothrow
        @test_throws Exception Base.invokelatest(f, 3)
    end
    for f in (Promised.at1, Promised.atnested1)
        x = evaluation(f)
        @test x.ir isa EvaluatedBody && x.effects.noub === Compiler.NOUB_IF_NOINBOUNDS
    end
    # An evaluation without an end would end the process.
    @test evaluation(Promised.recursive1).ir isa EvaluatedBody
    @test Base.infer_return_type(Promised.svec1, (Int, Any); interp=nativeinterpreter(true)) === Tuple{Int,Bool}
    @test isempty(filter(x -> x.ir isa EvaluatedBody, results(Promised.isvalue1, (Any,))[1]))
    @test Base.infer_return_type(Promised.isvalue1, (Any,); interp=nativeinterpreter(true)) === Int
end

@testset "what a result depends on" begin
    # If one of the methods that only the evaluation found is replaced, the caller has to be compiled again.
    for f in (Promised.direct1, Promised.callnested1)
        x = only(results(f, (Int,))[1])
        @test hasedge(x.proof, :many, Int)
    end
    x = only(results(Promised.callnested1, (Int,))[1])
    @test hasedge(x.proof, :below1, Bool)
    # also what a loop only asked in its first walk
    x = only(results(Promised.twice1, (Int,))[1])
    @test hasedge(x.proof, :many, Int) && hasedge(x.proof, :many, String)
    # The method can be younger than the code of the callee.
    Core.eval(Promised, :(Base.@assume_effects :foldable @noinline many(x::Float32) = x))
    young = only(methods(Promised.many, (Float32,))).primary_world
    Core.eval(Promised, :(direct2(y::Float32) = direct(true, y)))
    Core.eval(Promised, :(callnested2(y::Float32) = nested2(true, y)))
    for f in (Promised.direct2, Promised.callnested2)
        x = only(results(f, (Float32,))[1])
        @test x.edge.min_world < young && first(x.proof.valid_worlds) >= young
    end
    # The code of `later` is in the global cache without its body, so the evaluation has to take the result as it is.
    x = only(results(Promised.calllater1, (Int,))[1])
    ir = x.ir.decoded.ir
    code = UnifiedIR.auxvalue(ir.body, only(filter(i -> kind(ir.body, i) === UnifiedIR.K_INVOKE, 1:nrows(ir.body))))::Core.CodeInstance
    argtypes = Any[Const(Promised.calllater), Const(2), Int]
    @test 1 < code.min_world <= first(evaluated(x.ir.decoded, Compiler.get_ci_mi(x.edge), argtypes).valid_worlds)
end

@testset "a package that asks today's inliner" begin
    # The interpreter evaluates on `UnifiedIR`, but this inliner puts `IRCode` together.
    for name in CALLS
        f = getglobal(Evaluated, name)
        interp = nativeinterpreter(true)
        opt = Compiler.OptimizationState(Compiler.typeinf_frame(interp, calledinstance(f, (Int,)), false), interp)
        ir = Compiler.compact!(Compiler.slot2reg(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt))
        ir = Compiler.compact!(Compiler.ssa_inlining_pass!(ir, opt.inlining, false))
        Compiler.verify_ir(ir)
        new = import_ircode(ir)
        for y in (0, 1, 2, 5)
            @test difference(wanted(f, y), interpret(new, Any[f, y]; foreign=compiled())) === nothing
        end
    end
end

include("../newinterp.jl")
@newinterp PolicyInterpreter
const ASKED = Any[]
function Compiler.src_inlining_policy(interp::PolicyInterpreter, @nospecialize(src), @nospecialize(info::Compiler.CallInfo), stmt_flag::UInt32)
    push!(ASKED, typeof(src))
    return @invoke Compiler.src_inlining_policy(interp::Compiler.AbstractInterpreter, src::Any, info::Compiler.CallInfo, stmt_flag::UInt32)
end
@testset "the policy of a package is asked about an `IRCode`, $(on ? "UnifiedIR" : "IRCode")" for on in (true, false)
    empty!(ASKED)
    for name in CALLS
        # `irinterp` puts a constant in the place of an `UpsilonNode`, and `verify_ir` finds that.
        !on && name === :handler1 && Compiler.is_asserts() && continue
        Base.code_ircode(getglobal(Evaluated, name), (Int,); interp=PolicyInterpreter(; opt_params=Compiler.OptimizationParams(; unified=on)))
    end
    @test count(==(Compiler.IRCode), ASKED) > length(CALLS) ÷ 2
    @test !any(T -> T <: Compiler.AbstractEvaluatedBody, ASKED)
end
