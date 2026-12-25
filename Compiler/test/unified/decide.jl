# This file is a part of Julia. License is MIT: https://julialang.org/license

# What to inline.

include("passlib.jl")

using .Compiler: Const, decide!
include("decisions.jl")

const state = passstate(; inlining=true)
becomes(before::String, after::String; options...) = turns(decide!, before, after; state=passstate(; inlining=true), options...)
stays(text::String; options...) = becomes(text, text; options...)
func(args::String, rows::String...) = string("func(%f", isempty(args) ? "" : ", ", args, ") {\n", join(rows, "\n"), "\n}")

@testset "calls that are something simpler" begin
    # the constant that inference found
    pure(call, flag="") = func("%x::Int", " %a = call $call::Core.Const(3) $flag", " %b = call note(%a)::Any", " return %b")
    folded = func("%x::Int", " %b = call note(3)::Any", " return %b")
    @test becomes(pure("Core.sizeof(%x)", "[flag=0x20]"), folded)
    @test becomes(pure("typeof(%x)"), folded)
    @test becomes(pure("@Core.Intrinsics.add_int(%x, 1)", "[flag=0x20]"), folded)
    @test stays(pure("@Core.Intrinsics.checked_sdiv_int(%x, 1)")) # may throw
    @test stays(pure("getfield(%x, 1)"))
    @test becomes(pure("getfield(%x, 1)", "[flag=0x20]"), folded)
    @test stays(pure("identity(%x)", "[flag=0x20]"))               # nothing known of the call
    # a constant that is quoted in an `Expr`, here not
    @test becomes(func("%x::Int", " %a = call typeof(%x)::Core.Const(:s)", " return %a"), func("%x::Int", " return :s"))
    # one of the arguments
    arg(call, T="Any") = func("%c::Bool, %x, %y", " %a = call $call::$T", " %b = call note(%a)::Any", " return %b")
    is(x) = func("%c::Bool, %x, %y", " %b = call note($x)::Any", " return %b")
    @test becomes(arg("Core.ifelse(true, %x, %y)"), is("%x")) && becomes(arg("Core.ifelse(false, %x, %y)"), is("%y"))
    @test becomes(arg("Core.ifelse(%c, %x, %x)"), is("%x")) && becomes(arg("Core.ifelse(%c, 1.5, 1.5)"), is("1.5"))
    @test stays(arg("Core.ifelse(%c, %x, %y)")) && stays(arg("Core.ifelse(%x, %y, %y)")) # the last one may throw
    @test becomes(arg("Core.compilerbarrier(:conditional, %x)"), is("%x")) && stays(arg("Core.compilerbarrier(:type, %x)"))
    @test becomes(arg("typeassert(%c, Bool)", "Bool"), is("%c")) && stays(arg("typeassert(%x, Bool)", "Bool"))
    # a type that says more than that of the argument is kept
    @test becomes(arg("Core.ifelse(true, %x, %y)", "Int"),
        func("%c::Bool, %x, %y", " %r = refine %x::Int", " %b = call note(%r)::Any", " return %b"); types=false)
    # what inference knows of a task
    @test becomes(func("%t::Task", " %a = call Core.task_result_type(%t)::Type{Int}", " return %a"), func("%t::Task", " return Int"))
end

@testset "functions whose body is written down here" begin
    f = func("%x, %y, %v::TypeVar, %s::Symbol", " %a = call @Core.:(!==)(%x, %y)::Bool", " return %a")
    @test becomes(f, func("%x, %y, %v::TypeVar, %s::Symbol", " %e = call @Core.:(===)(%x, %y)::Bool",
        " %a = call @Core.Intrinsics.not_int(%e)::Bool", " return %a"))
    g(args...) = func("%x, %y, %v::TypeVar, %s::Symbol", args..., " return %a")
    @test becomes(g(" %a = call @Core.:(!==)(%x, %y)::Core.Const(true)"), func("%x, %y, %v::TypeVar, %s::Symbol", " return true"))
    @test becomes(g(" %a = call @Core.:(>:)(%x, %y)::Bool"), g(" %a = call @Core.:(<:)(%y, %x)::Bool"))
    @test becomes(g(" %a = call TypeVar(%s)::TypeVar"), g(" %a = call @Core._typevar(%s, Union{}, Any)::TypeVar"))
    @test becomes(g(" %a = call TypeVar(%s, %x)::TypeVar"), g(" %a = call @Core._typevar(%s, Union{}, %x)::TypeVar"))
    @test becomes(g(" %a = call TypeVar(%s, %x, %y)::TypeVar"), g(" %a = call @Core._typevar(%s, %x, %y)::TypeVar"))
    @test stays(g(" %a = call TypeVar(%x)::TypeVar"))
    ir = runpass(decide!, parse_ir(g(" %a = call UnionAll(%v, %x)::Any")); state)
    @test kind(ir.body, 6) === K_FOREIGNCALL && collect(operands(ir.body, 6)) == [rowval(4), rowval(2)]
    @test_throws TypeError compile(ir)(1, 2, TypeVar(:T), :s)
    v = TypeVar(:T)
    @test compile(ir)(Vector{v}, 2, v, :s) == Vector
end

@testset "arguments one by one" begin
    f(rows...) = func("%t::Tuple{Int,String}, %v::Tuple{Vararg{Int}}, %n::@NamedTuple{a::Int}, %x", rows..., " return %a")
    @test becomes(f(" %a = call Core._apply_iterate(iterate, note, %t, (1, 2), %n)::Any"),
        f(" %1 = call @Core.getfield(%t, 1)::Int", " %2 = call @Core.getfield(%t, 2)::String",
          " %3 = call @Core.getfield(%n, 1)::Int", " %a = call note(%1, %2, 1, 2, %3)::Any"))
    @test becomes(f(" %a = call Core._apply_iterate(iterate, note)::Any"), f(" %a = call note()::Any"))
    # one that is no tuple, or a tuple of unknown length: nothing changes
    @test stays(f(" %a = call Core._apply_iterate(iterate, note, %t, %x)::Any")) && stays(f(" %a = call Core._apply_iterate(iterate, note, %v)::Any"))
    # the arguments of `tuple` are a tuple already
    @test becomes(f(" %a = call Core._apply_iterate(iterate, tuple, (), %v, ())::Tuple{Vararg{Int}}"), func("%t::Tuple{Int,String}, %v::Tuple{Vararg{Int}}, %n::@NamedTuple{a::Int}, %x", " return %v"))
    @test stays(f(" %a = call Core._apply_iterate(iterate, tuple, %v, %v)::Tuple{Vararg{Int}}"))
    # If a column forbids to take the tuple itself, a new one is made of its elements.
    ir = parse_ir(func("%t::Tuple{Int,String}", " %a = call Core._apply_iterate(iterate, tuple, %t)::Tuple{Int,String}", " return %a"))
    @test operand(runpass(decide!, ir; state).body, 3, 1) == rowval(2)
    addcolumn!(ir, Column(:clock, 0; canreplace=(old, new) -> old === new, derive=identity)).values[3] = 1
    new = runpass(decide!, ir; state)
    @test new.columns[1].values[3:5] == [1, 1, 1]
    empty!(new.columns)
    @test difference(plain(new), parse_ir(func("%t::Tuple{Int,String}", " %1 = call @Core.getfield(%t, 1)::Int", " %2 = call @Core.getfield(%t, 2)::String",
        " %a = call tuple(%1, %2)::Tuple{Int,String}", " return %a"))) === nothing
    # a call of a call
    nested = parse_ir(f(" %p = call tuple(iterate, note, %t)::Core.PartialStruct(Compiler.fallback_lattice, Tuple{typeof(iterate),typeof(note),Tuple{Int,String}}, Any[Core.Const(iterate), Core.Const(note), Tuple{Int,String}])",
        " %a = call Core._apply_iterate(iterate, Core._apply_iterate, %p)::Any"))
    new = runpass(decide!, nested; state)
    d = findlast(i -> kind(new.body, i) === K_CALL, 1:nrows(new.body))
    @test literal(new.body, operand(new.body, d, 1)) === note && noperands(new.body, d) == 3
    # as many elements as the parameters allow, and one more
    long(n) = parse_ir(func("%t::NTuple{$n,Int}", " %a = call Core._apply_iterate(iterate, note, %t)::Any", " return %a"))
    @test nrows(runpass(decide!, long(32); state).body) == 36 && nrows(runpass(decide!, long(33); state).body) == 4
    # `splatnew`
    s(rows...) = func("%T::Core.Const(Pair{Int,String}), %t::Tuple{Int,String}, %u::Tuple{Int}", rows..., " return %a")
    @test becomes(s(" %a = splatnew %T(%t)::Pair{Int,String}"),
        s(" %1 = call @Core.getfield(%t, 1)::Int", " %2 = call @Core.getfield(%t, 2)::String", " %a = new %T(%1, %2)::Pair{Int,String}"))
    @test stays(s(" %a = splatnew %T(%u)::Pair{Int,String}"))
end

@testset "flags" begin
    text(flags...) = """
        func(%f, %c::Bool, %x, %t::Tuple{Int,String}) {
          %a = call getfield(%t, 1)::Int [flag=$(flags[1])]
          if %c {
            %b = call Core.sizeof(%x)::Int [flag=$(flags[2])]
            exit
          } else {
            exit
          }
          %d = refine %x::Int [flag=$(flags[3])]
          %e = boundscheck inherited::Bool [flag=$(flags[4])]
          %g = call note(%a, %d, %e)::Any
          return %d
        }"""
    ir = runpass(decide!, parse_ir(text(0, 0, 0, 0)); state)
    flag(k, n=1) = rowflag(ir, findall(i -> kind(ir.body, i) === k, 1:nrows(ir.body))[n])
    (; IR_FLAG_CONSISTENT, IR_FLAG_NOTHROW, IR_FLAGS_REMOVABLE, IR_FLAG_NOUB) = Compiler
    @test flag(K_CALL) & (IR_FLAG_CONSISTENT | IR_FLAGS_REMOVABLE) == IR_FLAG_CONSISTENT | IR_FLAGS_REMOVABLE
    @test flag(K_CALL, 2) & IR_FLAG_NOTHROW == 0 && flag(K_CALL, 3) == 0
    @test flag(K_IF) == IR_FLAG_CONSISTENT | IR_FLAG_NOTHROW | IR_FLAG_NOUB
    @test flag(K_REFINE) == IR_FLAG_CONSISTENT | IR_FLAGS_REMOVABLE | IR_FLAG_NOUB
    @test flag(K_BOUNDSCHECK) == IR_FLAGS_REMOVABLE | IR_FLAG_NOUB
    # a bit that is there stays
    ir = runpass(decide!, parse_ir(text(0x40000000, 0, 0, 0)); state)
    @test flag(K_CALL) & 0x40000000 != 0
end

######################
# with inferred code #
######################

struct Pt; a::Int; b::Float64; Pt(t::Tuple) = new(t...); end
mutable struct Cell{T}; @atomic x::T; end
@noinline opaque(x) = Base.inferencebarrier(x)
@noinline far(x) = (Base.donotdelete(x); x)
@inline near(x) = far(x) + 1
two(x::Int) = far(x) + 1; two(x::Float64) = far(x) * 2; two(x::String) = far(x)
some3(x::Int) = 1; some3(x::Float64) = 2; some3(x::Vector) = length(x); some3(x::Symbol) = 4
some3(x::Integer) = 5
few(x::Int) = 1; few(x::Float64) = 2.0
amb(x::Int, y) = 1; amb(x, y::Int) = 2
withtype(::Type{T}, x) where {T} = x isa T ? T : far(T)
unmatched(x::Union{Nothing,T}) where {T} = far(1) # `T` has no value for `nothing`
fold(n) = n <= 1 ? 1 : n * fold(n - 1)
Base.@assume_effects :foldable small(n) = (s = 0; for i in 1:n; s += i; end; s)
Base.@assume_effects :foldable huge(n) = ntuple(identity, Val(n))
Base.@assume_effects :foldable @noinline thrower(n) = n > 3 ? throw(ArgumentError("large")) : n
finnothing(x) = nothing
finbig(x) = (Core.println(Core.stdout, "gone"); nothing)
const COUNT = Ref(0)
Base.@assume_effects :nothrow :notaskstate @inline fininline(x) = (COUNT[] += 1; nothing)
Base.@assume_effects :nothrow :notaskstate @noinline fincall(x) = (COUNT[] += 1; nothing)
mutable struct Obj; x::Int; end
struct Once; x::Int; end
Base.iterate(o::Once) = (o.x, nothing)
Base.iterate(::Once, ::Nothing) = nothing
# `T` is not known in a call with any `Vector`, so there is neither a body to inline nor code to invoke. The effects are known.
# (Effects that nobody asked for, as in the call info: they are known where a constant was propagated.)
Base.@constprop :aggressive Base.@assume_effects :total @noinline quiet(x::Vector{T}, c) where {T} = c ? length(x) : 0
Base.@constprop :aggressive Base.@assume_effects :nothrow @noinline loud(x, c) = c ? (COUNT[] += x) : 0

callnear(x::Int) = near(x)
callnoinline(x::Int) = @noinline near(x)
callinline(x::Int) = @inline far(x)
callbounds(v::Vector{Int}) = @inbounds v[1]
callsplit(x::Union{Int,Float64,String}) = two(x)
callpartly(x) = some3(x)
callnone(x::Union{Int,String}) = few(x)
callambiguous(x, y) = amb(x, y)
callnever(x::String) = few(x)
callconst() = small(10) + fold(5)
callhuge() = huge(100)
callthrow() = thrower(10)
callinvoke(x::Int) = invoke(some3, Tuple{Integer}, x)
callinvokenear(x::Int) = invoke(near, Tuple{Any}, x)
callinvokeconst() = invoke(small, Tuple{Any}, 3)
callinvokelate(x) = invoke(some3, Tuple{Integer}, x)
callmodify(c::Cell{Int}) = @atomic c.x + 1
callmodifycall(c::Cell{Int}, f) = modifyfield!(c, :x, f, 1, :sequentially_consistent)
calltask(x) = Core._task(() -> far(x), 0)
callclosure(x::Int) = (f = Base.Experimental.@opaque (y::Int) -> far(x) + y; f(2))
callclosurearg(x) = (Base.Experimental.@opaque (y::Int, z) -> y)(x, x)
callclosureresult(x) = (Base.Experimental.@opaque Tuple{Any}->Int (y) -> y)(x)
callclosurebound(x::Int) = Base.Experimental.@opaque Tuple{Int}->_ (y) -> x + y
callsplat(xs::Tuple{Int,Float64}, y::Vector{Int}) = tuple(xs..., 1, y...)
callsplatpair(p::Pair{Int,String}) = tuple(1, p...)
callsplatunion(p::Union{Tuple{Int},Tuple{Int,Int}}) = +(p...)
callsplatsplit(t::Tuple{Union{Int,Float64}}) = two(t...)
callkw(x::Int) = sort([x, 1]; rev=true)
callsparam(x::Union{Int,String}) = withtype(Int, x)
callunmatched(x::Nothing) = unmatched(x)
calldynamic(f, x) = f(x)
callreturntype(x::Int) = Base._return_type(near, Tuple{typeof(x)})
calltypes(@nospecialize(a), @nospecialize(b)) = (a >: b, a !== b)
callfin(f, o::Obj) = Core.finalizer(f, o)
callloud(x::Int) = loud(x, true)
callquiet(x::Vector) = quiet(x, true)
callsplatonce(x::Once) = tuple(1, x...)
callsplatnoinline(x::Once) = @noinline tuple(1, x...)
calltypename(@nospecialize(x)) = Base.typename(x)
callcode(x) = invoke(far, FARCODE, x)
calltry(x) = try; two(x::Union{Int,String}); catch e; e isa TypeError ? 1 : near(2); end
callloop(xs) = (s = 0; for x in xs; s += two(x)::Int; end; s)
far(1); const FARCODE = Base.method_instance(far, (Int,)).cache

"What `decide!` says about the calls in `f(::types...)`: the names of the callees to inline, the cases of splits, and what is an `invoke` now."
function decided(@nospecialize(f), @nospecialize(types))
    ir, inlining = beforeinlining(calledinstance(f, types))
    state = PassState(optimizer_lattice(inlining.interp), inlining)
    p = Plan(copy(ir), state)
    decide!(p, state)
    m(c) = (c isa Core.CodeInstance ? Compiler.get_ci_mi(c) : c)::Core.MethodInstance
    name(x) = x isa InlineCallee ? x.mi.def.name : x isa InvokeCase ? (:invoke, m(x.invoke).def.name) : (:constant, x.val)
    inlined = Symbol[item.mi.def.name for (_, item) in state.todo if item isa InlineCallee]
    split = Any[(Any[name(c.item) for c in item.cases], item.handled_all_cases, item.fully_covered) for (_, item) in state.todo if item isa UnionSplit]
    now = [d for d in 1:UnifiedIR.nnumbers(p) if !UnifiedIR.isdropped(p, d) && !any(x -> x[1] == d, state.todo)]
    invoked = Any[m(UnifiedIR.auxvalue(p, d)).def.name for d in now if kind(p, d) === K_INVOKE]
    called = Any[(g = Compiler.singletonof(p, operand(p, d, 1)); g === nothing ? :unknown : nameof(g)) for d in now if kind(p, d) === K_CALL && !(Compiler.singletonof(p, operand(p, d, 1)) in (getfield, tuple))]
    return (; inlined, split, invoked, called)
end

const S = Union{Int,Float64,String}
none(; inlined=[], split=[], invoked=[], called=[]) = (; inlined, split, invoked, called)
# What a person expects from reading the functions above.
const EXPECTED = Any[
    (callnear, (Int,), none(inlined=[:near])),
    (callnoinline, (Int,), none(invoked=[:near])),
    (callinline, (Int,), none(inlined=[:far])),
    (callbounds, (Vector{Int},), none(inlined=[:getindex])),
    (callsplit, (S,), none(split=[([:two, :two, :two], true, true)])),
    (callpartly, (Any,), none(called=[:some3])),
    (callnone, (Union{Int,String},), none(split=[([(:constant, 1)], true, false)])),
    (callambiguous, (Any, Any), none(called=[:amb])),
    (callnever, (String,), none(split=[([], true, false)])),
    (callconst, (), none(inlined=[:fold, :+])), # `small(10)` is known
    (callhuge, (), none(inlined=[:huge])),      # known too, but too large to stand in the code
    (callinvoke, (Int,), none()),               # 5
    (callinvokenear, (Int,), none(inlined=[:near])),
    (callinvokeconst, (), none()),
    (callinvokelate, (Any,), none(called=[:invoke])),
    (callcode, (Int,), none(invoked=[:far])),
    (callcode, (Any,), none(called=[:invoke])), # throws unless `x` is an `Int`
    (callclosure, (Int,), none(inlined=[Symbol("opaque closure")])),
    # What a call of a closure checks is checked before and behind the body: here the first argument, and the result.
    (callclosurearg, (Int,), none(inlined=[Symbol("opaque closure")])),
    (callclosurearg, (Any,), none(inlined=[Symbol("opaque closure")], called=[:typeassert])),
    (callclosurearg, (String,), none(called=[:unknown])), # always throws
    (callclosureresult, (Int,), none(inlined=[Symbol("opaque closure")])),
    (callclosureresult, (Any,), none(inlined=[Symbol("opaque closure")], called=[:typeassert])),
    (callsplat, (Tuple{Int,Float64}, Vector{Int}), none(called=[:_apply_iterate])),
    (callsplatpair, (Pair{Int,String},), none(inlined=[:iterate, :iterate, :iterate])),
    (callsplatunion, (Union{Tuple{Int},Tuple{Int,Int}},), none(called=[:_apply_iterate])),
    (callsplatsplit, (Tuple{Union{Int,Float64}},), none(split=[([:two, :two], true, true)])),
    (Pt, (Tuple{Int,Float64},), none()),
    (callsparam, (Union{Int,String},), none(split=[([(:constant, Int), :withtype], true, true)])),
    (callunmatched, (Nothing,), none(inlined=[:unmatched])),
    (callquiet, (Vector,), none(called=[:quiet])),
    (callloud, (Int,), none(invoked=[:loud])),
    (callsplatonce, (Once,), none(inlined=[:iterate])), # the second one is known to give `nothing`
    (callsplatnoinline, (Once,), none(invoked=[:iterate])),
    (calltypename, (Any,), none(called=[:typename])),
    (calltypename, (DataType,), none(inlined=[:typename])),
    (calltypename, (Type{Int},), none()),
    (calldynamic, (Any, Any), none(called=[:unknown])),
    (callreturntype, (Int,), none()),
    (calltypes, (Any, Any), none(called=[:<:, :not_int, :(===)])),
    (calltry, (Union{Int,String},), none(split=[([:two, :two], true, true)])),
    (callloop, (Vector{Union{Int,Float64}},), none(inlined=[:iterate, :+, :iterate], split=[([:two, :two], true, true)],
        called=[:(===), :not_int, :typeassert, :(===), :not_int])),
]
@testset "what a person expects" begin
    for (f, types, expected) in EXPECTED
        now = decided(f, types)
        @test now == expected
        now == expected || println(f, types, ": ", now)
    end
end

"The rows of kind `k` after `decide!`, with their operands, and the edges."
function after(k::Kind, @nospecialize(f), @nospecialize(types); clearflags::Bool=false)
    ir, inlining = beforeinlining(calledinstance(f, types))
    clearflags && (ir = plain(ir)) # what inference knows of the effects
    state = PassState(optimizer_lattice(inlining.interp), inlining)
    p = Plan(copy(ir), state)
    decide!(p, state)
    rows = [(d, Any[(x = operand(p, d, q); isliteral(x) ? literal(p, x) : x) for q in 1:noperands(p, d)]) for d in 1:UnifiedIR.nnumbers(p) if !UnifiedIR.isdropped(p, d) && kind(p, d) === k]
    return p, rows, inlining.edges
end

@testset "effects of what is not inlined" begin
    p, rows, _ = after(K_CALL, callquiet, (Vector,); clearflags=true)
    @test Compiler.has_flag(rowflag(p, only(rows)[1]), Compiler.IR_FLAGS_REMOVABLE | Compiler.IR_FLAG_CONSISTENT)
    p, rows, _ = after(K_INVOKE, callloud, (Int,); clearflags=true)
    flag = rowflag(p, only(rows)[1])
    @test Compiler.has_flag(flag, Compiler.IR_FLAG_NOTHROW) && !Compiler.has_flag(flag, Compiler.IR_FLAG_EFFECT_FREE)
    # a call without effects whose value is too large to stand in the code
    ir = parse_ir(func("%x", " %a = call note(%x)::Core.Const(zeros(1000)) [info=Compiler.MethodResultPure()]", " %b = call note(%x)::Core.Const(2) [info=Compiler.MethodResultPure()]", " return %b"))
    new = runpass(decide!, ir; state)
    @test nrows(new.body) == 4 && rowflag(new, 3) == Compiler.IR_FLAGS_REMOVABLE && literal(new.body, operand(new.body, 4, 1)) === 2
end
@testset "a second time" begin
    # A call that is an `invoke` already, as packages have them when they run the pass again
    ir, inlining = beforeinlining(calledinstance(callnear, (Int,)))
    d = only(i for i in 1:nrows(ir.body) if kind(ir.body, i) === K_CALL)
    code = Base.method_instance(near, (Int,))
    replacerow!(ir, d, K_INVOKE, operands(ir.body, d), literal!(ir, code))
    r = decisions(ir, inlining)
    @test isempty(r.differences) && r.inlined == 1
    setflag!(ir, d, rowflag(ir, d) | Compiler.IR_FLAG_NOINLINE)
    r = decisions(ir, inlining)
    @test isempty(r.differences) && r.inlined == 0
    # What the first run has made stays as it is.
    for (f, types, k, n) in ((callthrow, (), K_INVOKE, 2), (callfin, (typeof(fincall), Obj), K_CALL, 5), (callfin, (typeof(fininline), Obj), K_CALL, 5))
        ir, inlining = beforeinlining(calledinstance(f, types))
        s = PassState(optimizer_lattice(inlining.interp), inlining)
        ir = runpass(decide!, ir; state=s)
        r = decisions(ir, inlining)
        @test isempty(r.differences) && r.inlined == 0
        again = runpass(decide!, ir; state=s)
        @test noperands(again.body, only(i for i in 1:nrows(again.body) if kind(again.body, i) === k)) == n
    end
end
@testset "code for a builtin to call" begin
    p, rows, _ = after(K_INVOKE_MODIFY, callmodifycall, (Cell{Int}, typeof(+)))
    @test length(rows) == 1 && UnifiedIR.auxvalue(p, rows[1][1]) isa Core.CodeInstance && length(rows[1][2]) == 6
    p, rows, _ = after(K_CALL, calltask, (Int,))
    @test any(((_, xs),) -> length(xs) == 4 && xs[3] === 0 && xs[4] isa Core.CodeInstance, rows)
    # The runtime takes no `MethodInstance`: in a world without code for the task the call stays.
    ir, inlining = beforeinlining(calledinstance(calltask, (Int,)))
    s = PassState(optimizer_lattice(inlining.interp), Compiler.InliningState(Any[], NativeInterpreter(UInt(1)), inlining.opt_cache, true))
    ir = runpass(decide!, ir; state=s)
    @test only(noperands(ir.body, i) for i in 1:nrows(ir.body) if Compiler.iscallto(Plan(ir), i, Core._task)) == 3
    p, rows, _ = after(K_NEW_OPAQUE_CLOSURE, callclosurebound, (Int,))
    @test length(rows) == 1 && rows[1][2][2] === Union{} && rows[1][2][3] === Int
end
@testset "finalizers" begin
    ends(f) = (r = after(K_CALL, callfin, (typeof(f), Obj)); (map(last, r[2]), r[3]))
    rows, edges = ends(finnothing) # it need not run, and only as long as it is this method
    @test isempty(rows) && any(x -> x isa Core.CodeInstance && x.def.def.name === :finnothing, edges)
    rows, _ = ends(fininline)
    @test length(only(rows)) == 5 && only(rows)[4] === true && only(rows)[5].def.def.name === :fininline
    rows, _ = ends(fincall)
    @test length(only(rows)) == 5 && only(rows)[4] === false && only(rows)[5].def.def.name === :fincall
    rows, _ = ends(finbig)
    @test length(only(rows)) == 3
end
@testset "`params.inlining == false`" begin
    # Then no body is inlined and nothing written down here is used. What is known of a call still counts.
    interp = NativeInterpreter(; opt_params=Compiler.OptimizationParams(; inlining=false))
    ir = parse_ir(func("%x, %t::Tuple{Int}", " %a = call @Core.:(!==)(%x, 1)::Bool", " %b = call Core._apply_iterate(iterate, note, %t)::Any", " return %a"))
    state = PassState(optimizer_lattice(interp), Compiler.InliningState(Any[], interp, IdDict{Core.MethodInstance,Core.CodeInstance}(), true))
    new = runpass(decide!, ir; state)
    @test difference(plain(new), parse_ir(func("%x, %t::Tuple{Int}", " %a = call @Core.:(!==)(%x, 1)::Bool",
        " %1 = call @Core.getfield(%t, 1)::Int", " %b = call note(%1)::Any", " return %a"))) === nothing
end

@testset "the same as today" begin
    more = Any[(callmodify, (Cell{Int},)), (callkw, (Int,)), (callloop, (Vector{Any},)), (callfin, (typeof(fininline), Obj)), (callfin, (typeof(finnothing), Obj)),
        (callfin, (typeof(fincall), Obj)), (callfin, (typeof(finbig), Obj)), (calltask, (Int,)), (callmodifycall, (Cell{Int}, typeof(+))), (callclosurebound, (Int,)), (Pt, (Tuple{Int},)),
        (gcd, (Int, Int)), (sort, (Vector{Int},)), (string, (Int, String, Float64)), (join, (Vector{String}, String)), (sprint, (typeof(show), Vector{Int})), (parse, (Type{Int}, String)), (Dict, (Pair{Int,Int}, Pair{Int,Int}))]
    for (f, types) in vcat(more, EXPECTED)
        r = decisions(beforeinlining(calledinstance(f, types))...)
        @test isempty(r.differences)
        isempty(r.differences) || foreach(x -> println(f, types, " ", x), r.differences)
    end
    # The comparison sees what a mistake would change.
    x = () -> beforeinlining(calledinstance(callloop, (Vector{Any},)))
    calls(p) = [d for d in 1:nrows(p.ir.body) if kind(p, d) === K_CALL]
    for (what, also) in ("statement" => (p, _) -> setoperand!(p, last(calls(p)), 2, literalval!(p, 7)), "flag" => (p, _) -> setflag!(p, first(calls(p)), 0x40000000),
            "item" => (_, s) -> pop!(s.todo), "edges" => (_, s) -> push!(s.inlining.edges, nothing), "info" => (p, _) -> setinfo!(p, last(calls(p)), Compiler.MethodResultPure()))
        @test any(startswith(what), decisions(x()...; also).differences)
    end
end

"""
Functions that call each other in the ways that `decide!` rewrites. They are inferred, never run. Only what can surely be iterated
is splatted: for other unions the code of the compiler that runs this is wrong, and inference may run what is constant.
"""
function randomcallers(r)
    pick(xs...) = rand(r, xs)
    type() = pick("Int", "Float64", "String", "Integer", "Any", "Union{Int,String}", "Symbol", "Vector{Int}")
    many(vs) = pick("t", "t", "It(2)", "($(pick(vs...)), 1)", "(1 => $(pick(vs...)))", "()")
    function call(vs, fs, d)
        d == 0 && return rand(r) < 0.7 ? pick(vs...) : pick("1", "2.5", ":a", "nothing", "true", "Int", "[1, 2]")
        x, y, v = call(vs, fs, d - 1), call(vs, fs, d - 1), pick(vs...)
        f = pick(fs...)
        return pick("$f($x, $(many(vs)))", "$f($x, $(many(vs)))", "$f($x, $(many(vs)))", "(@noinline $f($x, t))", "(@inline $f($x, t))",
            "$f($x, $(many(vs))...)", "$f($(many(vs))...)", "note($(many(vs))..., $x, $(many(vs))...)", "tuple($(many(vs))..., $(many(vs))...)", "tuple(()..., $(many(vs))...)",
            "invoke($f, Tuple{$(type()),Any}, $x, t)", "Core._apply_iterate(iterate, Core._apply_iterate, (iterate, $f), ($x, $(many(vs))))",
            "Core.ifelse($(pick("true", "false", v)), $x, $v)", "($x !== $y)", "($(pick(type(), v)) >: $(pick(type(), "typeof($v)")))", "($x::$(type()))", "($x isa $(type()))",
            "(Base.inferencebarrier($x)::Union{Int,String})", "Sn(($x, $y))", "Sn($(many(vs)))", "(try; $x; catch; $y; end)",
            "(Base.Experimental.@opaque((z::Int) -> $f(z, t)))($x)", "modifyfield!(Mu($v), :x, $f, $x, :sequentially_consistent)", "Core._task(() -> $f($x, t), 0)",
            "Core.finalizer($(pick("z -> nothing", "z -> (GONE[] += 1; nothing)", "note")), Mu($v))", "Core.compilerbarrier($(pick(":type", ":conditional")), $x)",
            "Base._return_type($f, Tuple{typeof($v),Any})", "TypeVar(:X, $v)", "$x + $y")
    end
    out = ["struct It; n::Int; end; Base.iterate(i::It, s=0) = s >= i.n ? nothing : (s, s + 1)", "struct Sn; a::Int; b::Any; Sn(t) = new(t...); end",
        "mutable struct Mu; @atomic x::Any; end; const GONE = Ref(0); @noinline note(xs...) = Base.inferencebarrier(xs)"]
    fs = ["note"]
    for k in 1:4
        for T in unique((type(), type(), "Any"))
            body = "y = $(call(("x",), fs, 1)); $(call(("x", "y"), fs, 2))"
            push!(out, "$(pick("", "", "@noinline ", "@inline "))function f$k(x::$T, t::$(pick("Any", "Tuple{Int,String}", "Tuple", "Union{Tuple{},Pair{Int,Int}}", "It"))); $body; end")
        end
        push!(fs, "f$k")
    end
    return join(out, "\n")
end
"The sums of `decisions` over the functions of one random program, and the first difference."
function comparecallers(m::Module, seed)
    sums, first = zeros(Int, 4), nothing
    for f in (m.f1, m.f2, m.f3, m.f4), x in (Int, String, Union{Int,String}, Any), t in (Tuple{Int,String}, Tuple{}, m.It)
        hasmethod(f, (x, t)) || continue
        b = beforeinlining(calledinstance(f, (x, t)))
        b === nothing && continue
        r = decisions(b...)
        sums .+= (1, r.inlined, r.split, r.inserted)
        first === nothing && !isempty(r.differences) && (first = (seed, f, x, t, r.differences[1]))
    end
    return sums, first
end
@testset "random functions that call each other" begin
    sums = zeros(Int, 4)
    for seed in 1:25
        m = Module(:Callers)
        Base.include_string(m, randomcallers(Xoshiro(seed)))
        n, first = Base.invokelatest(comparecallers, m, seed)
        sums .+= n
        @test first === nothing
        first === nothing || println(randomcallers(Xoshiro(seed)), "\n", first)
    end
    @test all(sums .> 100)
end

@testset "what the code does" begin
    for (f, args...) in Any[(callnear, 3), (callnoinline, 3), (callbounds, [4, 5]), (callsplit, 2.5), (callsplit, "a"), (callnone, "a"), (callnone, 1), (callnever, "a"), (callconst,), (callinvokenear, 1),
            (callinvokelate, 1), (callinvokelate, "a"), (callmodify, Cell{Int}(1)), (callmodifycall, Cell{Int}(1), +), (callsplat, (1, 2.0), [3]), (callsplatpair, 1 => "a"), (callsplatonce, Once(3)), (callsplatnoinline, Once(3)), (callsplatunion, (1, 2)),
            (callsplatsplit, (2.5,)), (Pt, (1, 2.0)), (Pt, (1,)), (callkw, 3), (callsparam, "a"), (callsparam, 1), (callreturntype, 1), (calltypes, Integer, Int), (calltypes, 1, 2), (calltry, "a"), (callloop, Any[1, 2.0]),
            (callcode, 1), (callcode, "a"), (gcd, 12, 18), (div, 1, 0), (string, 1, "a", 2.5), (join, ["a", "b"], ","), (sort, [3, 1, 2])]
        d = withpasses(() -> sourceruns(f, args...); inline=:new)
        @test d === nothing
        d === nothing || println(f, args, ": ", d)
    end
end
