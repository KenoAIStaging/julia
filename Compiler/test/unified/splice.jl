# This file is a part of Julia. License is MIT: https://julialang.org/license

# Bodies of callees in the place of calls.

include("splicelib.jl")

using .Compiler: Const, ConstantCase, EFFECTS_TOTAL, EFFECTS_UNKNOWN, IR_FLAG_INBOUNDS, InlineCallee, InliningCase, InvokeCase,
    NoCallInfo, UnionSplit, inline_row!, inlinecallee

##############
# hand-made  #
##############

"A function that does what `ir` does, whose first parameter is the function: what a call has to do before anything is inlined."
struct Interpreted
    ir::IR
    isva::Bool
    sparams::Vector{Any}
end
Interpreted(ir::IR, isva::Bool=false) = Interpreted(ir, isva, Any[])
function (f::Interpreted)(args...)
    n = length(params(f.ir.body, 1)) - 1
    f.isva && (args = (args[1:n-1]..., args[n:end]))
    m = Machine(f.ir; f.sparams, foreign=compiled())
    return result(m, runregion!(m, 1, Any[f, args...]))
end

plainmethod(args...) = nothing
"The body of the text as the callee of a call that is to be inlined, of a method like that of `mi`."
function calleeof(text::Union{String,IR}, mi::Core.MethodInstance=calledinstance(plainmethod, ()); isva::Bool=false)
    ir = text isa IR ? text : parse_ir(text)
    return InlineCallee(mi, ir, length(params(ir.body, 1)), isva, Core.DebugInfo(:none))
end
"Pass that inlines `item` at row `d`, or at the only call of `f`."
function inlining(item, f=nothing)
    return function (p, state)
        d = findfirst(d -> kind(p, d) in (K_CALL, K_INVOKE) && (x = operand(p, d, 1);
            f === nothing ? isrow(x) && rowof(x) == 1 : isliteral(x) && literal(p, x) === f), 1:nrows(p.ir.body))
        inline_row!(p, state, d, item)
    end
end
const CALLER = "func(%f, %x::Int, %y::Int) {\n %z = call %f(%x, %y)::Int\n %w = call mix(%z, 1)::Int\n return %w\n}"
inliningstate(; bounds::Bool=false) =
    (s = passstate(; inlining=true); PassState(s.lattice, s.inlining, nothing, bounds))
"Does the call of `%f` in `caller` become the body `after`, types included?"
function inlines(callee, after; caller=CALLER, state=inliningstate())
    new, want = plain(runpass(inlining(callee), parse_ir(caller); state)), parse_ir(after)
    d = difference(new, want; code=true)
    if d === nothing && (i = findfirst(i -> rowtype(new, i) != rowtype(want, i), 1:nrows(new.body))) !== nothing
        d = "the type of row $i"
    end
    d === nothing || println(shown(new), d)
    return d === nothing
end

@testset "one body" begin
    # the same rows, and the value of the only `return`
    @test inlines(calleeof("func(%f, %a::Int, %b::Int) {\n %c = call mix(%b, %a)::Int\n return %c\n}"),
        "func(%f, %x::Int, %y::Int) {\n %z = call mix(%y, %x)::Int\n %w = call mix(%z, 1)::Int\n return %w\n}")
    # nothing but an argument, or a constant
    @test inlines(calleeof("func(%f, %a::Int, %b::Int) {\n return %b\n}"),
        "func(%f, %x::Int, %y::Int) {\n %w = call mix(%y, 1)::Int\n return %w\n}")
    @test inlines(calleeof("func(%f, %a::Int, %b::Int) {\n return 7\n}"),
        "func(%f, %x::Int, %y::Int) {\n %w = call mix(7, 1)::Int\n return %w\n}")
    # several returns leave a `block`, whose `out` has the type of the call
    @test inlines(calleeof("""
        func(%f, %a::Int, %b::Int) {
          %c = call test(%a)::Bool
          if %c {
            return %a
          } else {
            exit
          }
          return %b
        }"""), """
        func(%f, %x::Int, %y::Int) {
          block ^B {
            %c = call test(%x)::Bool
            if ^X %c {
              exit ^B (%x)
            } else {
              exit ^X
            }
            exit ^B (%y)
          }
          out %z::Int
          %w = call mix(%z, 1)::Int
          return %w
        }""")
    # one that never returns
    @test inlines(calleeof("func(%f, %a::Int, %b::Int) {\n %c = call fail(%b)::Union{}\n unreachable\n}"),
        "func(%f, %x::Int, %y::Int) {\n %z = call fail(%y)::Union{}\n unreachable\n}")
    # an endless loop with the only `return` inside, and the value of a `try`
    @test inlines(calleeof("""
        func(%f, %a::Int, %b::Int) {
          loop ^L (%a) {
            param %i::Int
            %c = call test(%i)::Bool
            if ^X %c {
              return %i
            } else {
              exit ^X
            }
            %j = call mix(%i, %b)::Int
            continue ^L (%j)
          }
          unreachable
        }"""), """
        func(%f, %x::Int, %y::Int) {
          block ^B {
            loop ^L (%x) {
              param %i::Int
              %c = call test(%i)::Bool
              if ^X %c {
                exit ^B (%i)
              } else {
                exit ^X
              }
              %j = call mix(%i, %y)::Int
              continue ^L (%j)
            }
            unreachable
          }
          out %z::Int
          %w = call mix(%z, 1)::Int
          return %w
        }""")
end

@testset "arguments" begin
    va = "func(%f, %a::Int, %r::Tuple) {\n %c = call note(%r)::Int\n return %c\n}"
    @test inlines(calleeof(va; isva=true),
        "func(%f, %x::Int, %y::Int) {\n %r = call tuple(%y)::Tuple{Int}\n %z = call note(%r)::Int\n %w = call mix(%z, 1)::Int\n return %w\n}")
    @test inlines(calleeof(va; isva=true), "func(%f, %x::Int) {\n %r = call tuple()::Core.Const(())\n %z = call note(%r)::Int\n return %z\n}";
        caller="func(%f, %x::Int) {\n %z = call %f(%x)::Int\n return %z\n}")
    # the vararg part is all there is, the function included
    @test inlines(calleeof("func(%r::Tuple) {\n %c = call note(%r)::Int\n return %c\n}"; isva=true),
        "func(%f, %x::Int) {\n %r = call tuple(%f, %x)::Tuple{Any, Int}\n %z = call note(%r)::Int\n return %z\n}";
        caller="func(%f, %x::Int) {\n %z = call %f(%x)::Int\n return %z\n}")
    # `invoke` names its target in `aux`, not in the operands
    ir = parse_ir("func(%f, %x::Int, %y::Int) {\n %z = call %f(%x, %y)::Int\n return %z\n}")
    replacerow!(ir, 4, K_INVOKE, collect(operands(ir.body, 4)), literal!(ir, calledinstance(mix, (Int, Int))))
    new = runpass(inlining(calleeof(va; isva=true)), ir; state=inliningstate())
    @test difference(plain(new), plain(parse_ir("func(%f, %x::Int, %y::Int) {\n %r = call tuple(%y)::Tuple{Int}\n %z = call note(%r)::Int\n return %z\n}"));
        code=true) === nothing
    # an opaque closure: its body sees the captures
    oc = Base.Experimental.@opaque (x::Int) -> x
    mi = Core.Compiler.specialize_method(oc.source, Tuple{Tuple{},Int}, Core.svec())
    @test inlines(calleeof("func(%c::Tuple{Int}, %a::Int) {\n %z = call mix(%a, 1)::Int\n return %z\n}", mi),
        "func(%f, %x::Int) {\n %c = call getfield(%f, :captures)::Tuple{Int}\n %z = call mix(%x, 1)::Int\n return %z\n}";
        caller="func(%f, %x::Int) {\n %z = call %f(%x)::Int\n return %z\n}")
end

@testset "bounds checks" begin
    callee(what) = calleeof("func(%f, %a::Int, %b::Int) {\n %c = boundscheck $what::Bool\n %d = call note(%c)::Int\n return %d\n}")
    caller(flag) = "func(%f, %x::Int, %y::Int) {\n %z = call %f(%x, %y)::Int [flag=$flag]\n return %z\n}"
    after(what) = "func(%f, %x::Int, %y::Int) {\n %c = boundscheck $what::Bool\n %z = call note(%c)::Int\n return %z\n}"
    for (what, inbounds, propagates, want) in (("inherited", false, false, "on"), ("inherited", false, true, "inherited"),
            ("inherited", true, false, "off"), ("inherited", true, true, "off"), ("on", true, true, "on"), ("off", false, false, "off"))
        flag = inbounds ? IR_FLAG_INBOUNDS : 0x00000000
        @test inlines(callee(what), after(want); caller=caller(repr(flag)), state=inliningstate(; bounds=propagates))
        # The same for each case of a split: here one with a test and one without.
        atype = Tuple{Any,Union{Int,Symbol},Int}
        split = UnionSplit(true, true, atype, [InliningCase(Tuple{Any,T,Int}, callee(what)) for T in (Int, Symbol)])
        new = runpass(inlining(split), parse_ir(caller(repr(flag))); state=inliningstate(; bounds=propagates))
        @test [aux(new.body, i) for i in 1:nrows(new.body) if kind(new.body, i) === K_BOUNDSCHECK] ==
            fill(aux(parse_ir(after(want)).body, 4), 2)
    end
    # a check that is now fixed keeps its flags
    ir = callee("inherited").ir
    setflag!(ir, 4, Compiler.IR_FLAGS_REMOVABLE)
    @test rowflag(runpass(inlining(calleeof(ir)), parse_ir(caller("0x0")); state=inliningstate()), 4) == Compiler.IR_FLAGS_REMOVABLE
end

# Static parameters: known; free, defined or not at run time; and what a call into C says of its types.
withparam(x::Vector{T}) where {T} = T
maybeparam(x::Union{Vector{T},Int}) where {T} = T
withlength(x::NTuple{N,Any}, y::Vararg{Any,M}) where {N,M} = M
numberparam(x::Vector{T}) where {T<:Number} = T
partlyknown(x::Ref{S}) where {S} = S
"The method instance of the only method of `f` for argument types that may leave a static parameter open."
function openinstance(f, T)
    m = only(methods(f))
    ti, env = ccall(:jl_type_intersection_with_env, Any, (Any, Any), Tuple{typeof(f),T.parameters...}, m.sig)::Core.SimpleVector
    return Core.Compiler.specialize_method(m, ti, env)
end
@testset "static parameters" begin
    known = calledinstance(withparam, (Vector{Int},))
    caller = "func(%f, %x::Any) {\n %z = call %f(%x)::Any\n return %z\n}"
    get = "func(%f, %x::Any) {\n %t = sparam 1::Any\n return %t\n}"
    ask = "func(%f, %x::Any) {\n %t = sparam_isdefined 1::Bool\n return %t\n}"
    @test inlines(calleeof(get, known), "func(%f, %x::Any) {\n return Int\n}"; caller)
    @test inlines(calleeof(ask, known), "func(%f, %x::Any) {\n return true\n}"; caller)
    # open, but every call that gets here gives it a value
    mi = openinstance(withparam, Tuple{Vector})
    @test mi.sparam_vals[1] isa Core.SimpleVector
    values = "%v = call Core._compute_sparams($(repr(mi.def.sig)), %f, %x)::Core.SimpleVector\n"
    isopen(ir) = [literal(ir.body, operand(ir.body, i, 1)) for i in 1:nrows(ir.body) if kind(ir.body, i) === K_CALL]
    new = runpass(inlining(calleeof(get, mi)), parse_ir(caller); state=inliningstate())
    @test isopen(new) == [Core._compute_sparams, Core._svec_ref] && nrows(new.body) == 5
    @test interpret(new, Any[withparam, [1.5]]).value === Float64
    @test Compiler.has_flag(rowflag(new, 3), Compiler.IR_FLAGS_REMOVABLE)
    new = runpass(inlining(calleeof(ask, mi)), parse_ir(caller); state=inliningstate())
    @test interpret(new, Any[withparam, [1.5]]).value === true
    # may have none
    mi = openinstance(maybeparam, Tuple{Union{Vector,Int}})
    @test mi.sparam_vals[1] isa Core.SimpleVector && !mi.sparam_vals[1][2]
    for (x, isdef) in (([1.5], true), (3, false))
        new = runpass(inlining(calleeof(ask, mi)), parse_ir(caller); state=inliningstate())
        @test interpret(new, Any[maybeparam, x]).value === isdef
        new = runpass(inlining(calleeof(get, mi)), parse_ir(caller); state=inliningstate())
        out = interpret(new, Any[maybeparam, x])
        @test isdef ? out.value === Float64 : out.value == UndefVarError(:T, :local)
        # not checked again
        sure = parse_ir(get)
        setflag!(sure, 3, Compiler.IR_FLAG_NOTHROW)
        new = runpass(inlining(calleeof(sure, mi)), parse_ir(caller); state=inliningstate())
        @test !any(i -> kind(new.body, i) === K_THROW_UNDEF_IF_NOT, 1:nrows(new.body))
    end
    # The arguments are those of the call, not what the body sees.
    mi = openinstance(withlength, Tuple{Tuple{Int,Int},Vararg{Any}})
    callee = calleeof("func(%f, %x::Any, %r::Tuple) {\n %t = sparam 2::Int\n return %t\n}", mi; isva=true)
    new = runpass(inlining(callee), parse_ir("func(%f, %x::Any, %y::Any) {\n %z = call %f(%x, %y, 5, 6)::Any\n return %z\n}"); state=inliningstate())
    @test interpret(new, Any[withlength, (1, 2), 3]).value === 3
    # what inference knows of one that is always there
    mi = openinstance(numberparam, Tuple{Vector{<:Number}})
    @test mi.sparam_vals[1] isa Core.SimpleVector
    new = runpass(inlining(calleeof(get, mi)), parse_ir(caller); state=inliningstate())
    @test Compiler.widenconst(rowtype(new, 4)) == Type{<:Number}
    # a value in which a variable is free is not the one at run time
    T = TypeVar(:T)
    mi = Core.Compiler.specialize_method(only(methods(partlyknown)), Tuple{typeof(partlyknown),Ref{Vector{T}} where T}, Core.svec(Vector{T}))
    @test Compiler.has_free_typevars(mi.sparam_vals[1])
    new = runpass(inlining(calleeof(get, mi)), parse_ir(caller); state=inliningstate())
    @test interpret(new, Any[partlyknown, Ref([1.5])]).value === Vector{Float64}
end

@testset "locations" begin
    ir = parse_ir("func(%f, %x::Int, %y::Int) {\n %a = call note(%x)::Int\n %z = call %f(%a, %y)::Int\n %w = call mix(%z, 1)::Int\n return %w\n}")
    b = ir.body
    for i in 1:nrows(b)
        s = b.stmts[i]
        b.stmts[i] = Stmt(s.kind, s.region, s.offset, s.noperands, s.aux, (10i % Int32, Int32(0), Int32(0)))
    end
    ir.debuginfo = Compiler.DebugInfoStream(Int32[])
    text = "func(%f, %a::Int, %r::Tuple) {\n %c = call test(%a)::Bool\n if ^X %c {\n return %a\n } else {\n exit ^X\n }\n return 5\n}"
    callee = calleeof(text; isva=true)
    foreach(1:nrows(callee.ir.body)) do i
        s = callee.ir.body.stmts[i]
        callee.ir.body.stmts[i] = Stmt(s.kind, s.region, s.offset, s.noperands, s.aux, (i % Int32, Int32(0), Int32(0)))
    end
    f = findfirst(i -> kind(b, i) === K_CALL && isrow(operand(b, i, 1)), 1:nrows(b))
    new = runpass((p, state) -> inline_row!(p, state, f, callee), ir; state=inliningstate())
    at(k) = [location(new.body, i) for i in 1:nrows(new.body) if kind(new.body, i) === k]
    # the tuple; the rows of the callee; what is there for the call as a whole; and what comes after it
    @test at(K_CALL) == [(40, 0, 0), (50, 1, 0), (50, 1, 4), (60, 0, 0)]
    @test at(K_IF) == [(50, 1, 5)] && at(K_EXIT) == [(50, 1, 6), (50, 1, 7), (50, 1, 8)]
    @test at(K_BLOCK) == at(K_OUT) == [(50, 0, 0)] && at(K_RETURN) == [(70, 0, 0)]
    # the table of the old body stays as it is, and a callee is in it only once
    @test new.debuginfo.edges == [callee.debuginfo] && isempty(ir.debuginfo.edges)
    again = runpass((p, state) -> foreach(d -> kind(p, d) === K_CALL && noperands(p, d) == 3 && inline_row!(p, state, d, callee), 1:nrows(p.ir.body)),
        ir; state=inliningstate())
    @test again.debuginfo.edges == [callee.debuginfo]
end

@testset "types of calls into C" begin
    mi = calledinstance(withparam, (Vector{Int32},))
    T = mi.def.sig.var
    ir = parse_ir("func(%f, %x::Any) {\n %z = call note(%x)::Any\n return %z\n}")
    exs = [Expr(:foreigncall, HOLE, Ref{T}, Core.svec(Ptr{T}, Int), 0, QuoteNode(:ccall)),
        Expr(:cfunction, Ptr{Cvoid}, HOLE, T, Core.svec(T, Int), QuoteNode(:ccall))]
    wants = [Expr(:foreigncall, HOLE, Ref{Int32}, Core.svec(Ptr{Int32}, Int), 0, QuoteNode(:ccall)),
        Expr(:cfunction, Ptr{Cvoid}, HOLE, Int32, Core.svec(Int32, Int), QuoteNode(:ccall))]
    for (ex, want) in zip(exs, wants)
        callee = copy(ir)
        xs = [rowval(2) for _ in 1:UnifiedIR.countholes(ex)]
        k = ex.head === :foreigncall ? K_FOREIGNCALL : K_CFUNCTION
        replacerow!(callee, 3, k, xs, literal!(callee, ex))
        before = copy(ex.args)
        new = runpass(inlining(calleeof(callee, mi)), parse_ir("func(%f, %x::Any) {\n %z = call %f(%x)::Any\n return %z\n}"); state=inliningstate())
        @test auxvalue(new.body, 3) == want && collect(operands(new.body, 3)) == xs
        @test all(splat(===), zip(ex.args, before)) && auxvalue(callee.body, 3) === ex
        # type, flags and info are those of the row
        settype!(callee, 3, Ref{Int32})
        setflag!(callee, 3, Compiler.IR_FLAG_NOTHROW)
        setinfo!(callee, 3, NoCallInfo())
        new = runpass(inlining(calleeof(callee, mi)), parse_ir("func(%f, %x::Any) {\n %z = call %f(%x)::Any\n return %z\n}"); state=inliningstate())
        @test (rowtype(new, 3), rowflag(new, 3), rowinfo(new, 3)) == (Ref{Int32}, Compiler.IR_FLAG_NOTHROW, NoCallInfo())
        # A parameter that is open stays in the types.
        new = runpass(inlining(calleeof(callee, openinstance(withparam, Tuple{Vector}))),
            parse_ir("func(%f, %x::Any) {\n %z = call %f(%x)::Any\n return %z\n}"); state=inliningstate())
        @test auxvalue(new.body, only(i for i in 1:nrows(new.body) if kind(new.body, i) === k)) === ex
    end
end

@testset "splits" begin
    f = plainmethod
    atype = Tuple{typeof(f),Union{Int,Symbol,Nothing},Any}
    caller = "func(%f, %x::Union{Int,Symbol,Nothing}, %y::Any) {\n %z = call %f(%x, %y)::Union{Int,QuoteNode}\n return %z\n}"
    one = InliningCase(Tuple{typeof(f),Int,Any}, calleeof("func(%f, %a::Int, %b::Any) {\n %c = call mix(%a, 1)::Int\n return %c\n}"))
    two = InliningCase(Tuple{typeof(f),Symbol,String}, ConstantCase(QuoteNode(QuoteNode(:q))))
    fail_ = InliningCase(Tuple{typeof(f),Nothing,Any}, calleeof("func(%f, %a::Nothing, %b::Any) {\n %c = call fail(4)::Union{}\n unreachable\n}"))
    target = calledinstance(note, (Any,))
    invoked = InliningCase(Tuple{typeof(f),Symbol,Any}, InvokeCase(target, EFFECTS_TOTAL, NoCallInfo()))
    # the last case needs no test if there is no other
    @test inlines(UnionSplit(true, true, atype, [one, two, fail_]), """
        func(%f, %x::Union{Int,Symbol,Nothing}, %y::Any) {
          block ^B {
            %1 = call isa(%x, Int)::Bool
            if ^X %1 {
              %2 = refine %x::Int
              %3 = call mix(%2, 1)::Int
              exit ^B (%3)
            } else {
              exit ^X
            }
            %4 = call isa(%x, Symbol)::Bool
            %5 = call isa(%y, String)::Bool
            %6 = call Core.Intrinsics.and_int(%4, %5)::Bool
            if ^Y %6 {
              exit ^B (QuoteNode(:q))
            } else {
              exit ^Y
            }
            %7 = refine %x::Nothing
            %8 = call fail(4)::Union{}
            unreachable
          }
          out %z::Union{Int,QuoteNode}
          return %z
        }"""; caller)
    # not all are covered: the call as it was, or an error
    split(all, cases...) = UnionSplit(all, false, atype, InliningCase[cases...])
    ir = runpass(inlining(split(false, invoked)), parse_ir(caller); state=inliningstate())
    ks = [kind(ir.body, i) for i in 1:nrows(ir.body)]
    @test ks[4:end] == [K_BLOCK, K_CALL, K_IF, K_REFINE, K_INVOKE, K_EXIT, K_EXIT, K_CALL, K_EXIT, K_OUT, K_RETURN]
    @test auxvalue(ir.body, 8) === target && collect(operands(ir.body, 8)) == [rowval(1), rowval(7), rowval(3)]
    @test rowflag(ir, 8) == Compiler.flags_for_effects(EFFECTS_TOTAL)
    @test collect(operands(ir.body, 11)) == [rowval(1), rowval(2), rowval(3)] && rowinfo(ir, 11) === nothing
    ir = runpass(inlining(split(true, invoked)), parse_ir(caller); state=inliningstate())
    ks = [kind(ir.body, i) for i in 1:nrows(ir.body)]
    @test ks[4:end] == [K_BLOCK, K_CALL, K_IF, K_REFINE, K_INVOKE, K_EXIT, K_EXIT, K_CALL, K_UNREACHABLE, K_OUT, K_RETURN]
    @test literal(ir.body, operand(ir.body, 11, 1)) === Core.throw_methoderror && rowtype(ir, 11) === Union{}
    # All are covered, but not all cases are here: the last one that is here needs its test.
    ir = runpass(inlining(UnionSplit(false, true, atype, [invoked])), parse_ir(caller); state=inliningstate())
    @test [kind(ir.body, i) for i in 5:nrows(ir.body)] == [K_CALL, K_IF, K_REFINE, K_INVOKE, K_EXIT, K_EXIT, K_CALL, K_EXIT, K_OUT, K_RETURN]
    # no case at all is always an error, and no case that returns ends the region too
    for (item, n) in ((split(true), 3), (UnionSplit(true, true, atype, [InliningCase(atype, fail_.item)]), 3))
        ir = runpass(inlining(item), parse_ir(caller); state=inliningstate())
        @test kind(ir.body, nrows(ir.body)) === K_UNREACHABLE && !any(i -> kind(ir.body, i) in (K_RETURN, K_OUT), 1:nrows(ir.body))
    end
    # A case that needs no test is the last one that can run.
    ir = runpass(inlining(split(false, InliningCase(atype, one.item), invoked)), parse_ir(caller); state=inliningstate())
    @test !any(i -> kind(ir.body, i) in (K_IF, K_INVOKE), 1:nrows(ir.body))
    # The arguments can have better types than those by which the cases were chosen: they count for the tests and what comes after them.
    info = Compiler.MethodResultPure()
    general = InliningCase(Tuple{typeof(f),Symbol,AbstractVector}, InvokeCase(target, EFFECTS_TOTAL, info))
    ir = parse_ir("func(%f, %x::Symbol, %y::Vector{Int}) {\n %z = call %f(%x, %y)::Union{Int,QuoteNode}\n return %z\n}")
    ir = runpass(inlining(split(false, general)), ir; state=inliningstate())
    ks = [kind(ir.body, i) for i in 1:nrows(ir.body)]
    @test ks[5:11] == [K_CALL, K_CALL, K_CALL, K_IF, K_REFINE, K_REFINE, K_INVOKE]
    @test [rowtype(ir, i) for i in (5, 6, 7, 9, 10)] == [Const(true), Const(true), Bool, Symbol, Vector{Int}]
    @test rowinfo(ir, 11) === info
end

@testset "extra columns" begin
    # What a column says of an argument need not hold for the call.
    clock(canreplace) = (ir = parse_ir(CALLER);
        c = UnifiedIR.addcolumn!(ir, UnifiedIR.Column(:clock, 0; derive=identity, canreplace));
        foreach(i -> c.values[i] = 10i, 1:nrows(ir.body)); ir)
    second = calleeof("func(%f, %a::Int, %b::Int) {\n return %b\n}")
    new = runpass(inlining(second), clock(==); state=inliningstate())
    @test kind(new.body, 4) === K_REFINE && collect(operands(new.body, 4)) == [rowval(3)] && rowtype(new, 4) === Int
    @test operand(new.body, 5, 2) == rowval(4) && new.columns[1].values == 10:10:60
    # nothing more if there is no such rule, or if the value is made in the place of the call
    @test nrows(runpass(inlining(second), clock(nothing); state=inliningstate()).body) == 5
    one = calleeof("func(%f, %a::Int, %b::Int) {\n %c = call mix(%b, %a)::Int\n return %c\n}")
    new = runpass(inlining(one), clock(==); state=inliningstate())
    @test nrows(new.body) == 6 && new.columns[1].values == 10:10:60
end

##########
# random #
##########

# What another program can call: with parameters of these types, the last one of a `Tuple` type if it takes varargs.
function randomcallee(rng::Xoshiro, size::Int, types::Vector{Any})
    p = Programmer(rng, Builder(), false, size, [], [], [], [], [])
    emit!(p.b, K_PARAM)
    xs = [emit!(p.b, K_PARAM; type=T) for T in types]
    foreach((x, T) -> newint!(p, T === Int ? x : call!(p, note, x)), xs, types)
    programrows!(p, 8)
    return finish!(p.b)
end
choose(x::Int) = x % 4 == 0 ? :four : x % 4 == 1 ? nothing : x % 4 == 2 ? 2.5 : x
const CHOICES = Any[Int, Symbol, Nothing, Float64]

"Calls one of several bodies, by the type of the first argument. A `nothing` among them is no method."
struct Dispatching
    bodies::Vector{Any}
end
function (f::Dispatching)(x, y)
    g = f.bodies[findfirst(T -> x isa T, CHOICES)]
    g === nothing && throw(MethodError(f, (x, y)))
    return g(x, y)
end

"""
A random program some of whose calls go to random bodies, and the pass that inlines them. What is right is what the
interpreter does if the callee is run by another interpreter.
"""
function withcallees(seed::Int)
    rng = Xoshiro(seed)
    ir = randomprogram(rng, rand(rng, 5:40); self=true)
    items = Pair{Int,Any}[]
    b = ir.body
    literalmix = [i for i in 1:nrows(b) if kind(b, i) === K_CALL && (x = operand(b, i, 1); isliteral(x) && literal(b, x) === mix)]
    chosen = [d for d in literalmix if rand(rng) < 0.7]
    choices = Pair{Int,Operand}[]
    for d in first(chosen, 4)
        x, y = operand(b, d, 2), operand(b, d, 3)
        setflag!(ir, d, 0x00000000)
        if rand(rng) < 0.6
            isva = rand(rng) < 0.3
            body = randomcallee(rng, rand(rng, 3:25), isva ? Any[Int, Tuple{Int}] : Any[Int, Int])
            setoperand!(ir, d, 1, literalval!(ir, Interpreted(body, isva)))
            push!(items, d => calleeof(body; isva))
        else
            bodies = Any[rand(rng) < 0.85 ? randomcallee(rng, rand(rng, 3:15), Any[T, Int]) : nothing for T in CHOICES]
            f = Dispatching(Any[g === nothing ? nothing : Interpreted(g) for g in bodies])
            handled = rand(rng) < 0.5 # otherwise some of them are left to the call
            atype = Tuple{Dispatching,Union{Int,Symbol,Nothing,Float64},Int}
            cases = InliningCase[]
            for k in randperm(rng, 4)
                bodies[k] === nothing || !handled && rand(rng) < 0.4 && continue
                bodies[k] === nothing && continue
                push!(cases, InliningCase(Tuple{Dispatching,CHOICES[k],Int}, calleeof(bodies[k])))
            end
            covered = handled && !any(isnothing, bodies)
            setoperand!(ir, d, 1, literalval!(ir, f))
            push!(choices, d => x)
            push!(items, d => UnionSplit(handled, covered, atype, cases))
        end
    end
    p = Plan(ir) # the values that are split
    for (d, x) in choices
        u = UnifiedIR.insertrow!(p, d, K_CALL, (literalval!(ir, choose), x), Union{Int,Symbol,Nothing,Float64})
        setoperand!(ir, d, 2, u)
    end
    new, map = UnifiedIR.rebuild(p)
    items = Pair{Int,Any}[(isempty(map) ? d : rowof(map[d])) => item for (d, item) in items if isempty(map) || map[d] !== NOVALUE]
    return new, items
end
inlineall(items) = (p, state) -> foreach(((d, item),) -> inline_row!(p, state, d, item), items)

"How many of the programs had something to inline, returned and threw. Prints the first that goes wrong."
function randomcalls(seeds; native::Int=4)
    n = returned = threw = 0
    for seed in seeds
        ir, items = withcallees(seed)
        @test isempty(verify(ir))
        isempty(items) && continue
        before = [exact_text(item.ir) for (_, item) in items if item isa InlineCallee]
        rng = Xoshiro(seed)
        args = Any[nothing, rand(rng, 0:9), rand(rng, 0:9)]
        out = interpret(ir, args)
        d = if out.kind in (:returned, :threw)
            new = runpass(inlineall(items), ir; state=inliningstate())
            sameruns(ir, new, (args,); native=seed % native == 0)
        end
        @test d === nothing
        # callees are shared
        @test before == [exact_text(item.ir) for (_, item) in items if item isa InlineCallee]
        if d !== nothing
            println("seed ", seed, ": ", d)
            break
        end
        n += 1
        returned += out.kind === :returned
        threw += out.kind === :threw
    end
    return (; n, returned, threw)
end
const RANDOMCALLS = parse(Int, get(ENV, "UNIFIED_SPLICE_PROGRAMS", "150"))
@testset "random programs" begin
    out = randomcalls(1:RANDOMCALLS)
    @test out.returned > RANDOMCALLS ÷ 4 && out.threw > 0
    RANDOMCALLS > 150 && println(out)
end

#############
# functions #
#############

@testset "where callees come from" begin
    interp = NativeInterpreter()
    code(x::Core.CodeInfo) = (copy(x.code), copy(x.ssavaluetypes), copy(x.ssaflags), x.debuginfo)
    code(x::Compiler.IRCode) = (copy(x.stmts.stmt), copy(x.stmts.type), copy(x.stmts.flag), copy(x.stmts.line), copy(x.argtypes), x.debuginfo.def)
    nstored = 0
    for (f, args...) in FUNCTIONS
        mi = calledinstance(f, Base.typesof(args...))
        opt = inferred(mi)
        ir = Compiler.run_passes_ipo_safe(opt.src, opt)
        ir.debuginfo.def = :unknown
        before = code(ir)
        a = inlinecallee(mi, ir)
        @test code(ir) == before
        src = copy(opt.src)
        Compiler.ir_to_codeinf!(src, Compiler.copy(ir))
        before = code(src)
        b = inlinecallee(mi, src)
        @test code(src) == before
        @test (a.mi, a.nargs, a.isva) == (b.mi, b.nargs, b.isva) == (mi, Int(mi.def.nargs), mi.def.isva)
        # The same rows with the same lines. The regions can be others that do the same.
        function known(c)
            body = c.ir.body
            line(i) = Compiler.IRShow.buildLineInfoNode(c.debuginfo, mi, Int(location(body, i)[1]))
            return sort!([(location(body, i)[1], string(kind(body, i)), noperands(body, i), string(line(i)))
                for i in 1:nrows(body) if !(kind(body, i) in (K_BLOCK, K_IF, K_EXIT, K_OUT))])
        end
        @test isempty(verify(a.ir)) && isempty(verify(b.ir))
        @test length(params(a.ir.body, 1)) == length(params(b.ir.body, 1)) == a.nargs
        @test known(a) == known(b)
        # what is stored
        ci = Core.Compiler.typeinf_ext(Core.Compiler.NativeInterpreter(), mi, Core.Compiler.SOURCE_MODE_NOT_REQUIRED)
        ci isa Core.CodeInstance && isdefined(ci, :inferred) && ci.inferred isa String || continue
        c = inlinecallee(ci, ci.inferred)
        d = inlinecallee(ci, Base._uncompressed_ir(ci, ci.inferred))
        nstored += 1
        @test isempty(verify(c.ir)) && exact_text(c.ir) == exact_text(d.ir)
    end
    @test nstored > 10
end

# The same results, and no more is left of anything than with today's inliner.
@testset "functions" begin
    others = (NamedTuple(), (sroa=:today, globals=:today, dead=:today))
    for choice in others, (f, args...) in FUNCTIONS
        # The interpreter makes no opaque closures and no pointers to functions.
        runs = f in (Callees.callsopaque, Callees.callscadd) ? nativelyruns : sourceruns
        d = withpasses(() -> runs(f, args...); inline=:borrowed, choice...)
        @test d === nothing
        d === nothing || println(f, args, " with ", choice, ": ", d)
    end
    for (f, args...) in FUNCTIONS
        n, today = withpasses(() -> quality(calledinstance(f, Base.typesof(args...))); inline=:borrowed, sroa=:today, globals=:today, dead=:today)
        worse = [k => (today[k], n[k]) for k in COUNTED if n[k] > today[k]]
        @test isempty(worse)
        isempty(worse) || println(f, args, ": more is left than today: ", worse)
    end
    deepest = 0
    for (f, args...) in FUNCTIONS
        new, today = newandtoday(calledinstance(f, Base.typesof(args...)))
        @test new == today
        new == today || println(f, args, ": other lines: ", symdiff(new, today))
        deepest = max(deepest, maximum(length, new; init=0))
    end
    @test deepest >= 3
end

@testset "coverage" begin
    # Without coverage, nothing is left of the markers of a callee.
    mi = calledinstance(Callees.va, (Int, Int))
    src = copy(only(code_typed(Callees.va, (Int, Int); optimize=true)).first)
    n = length(src.code)
    src.code[1] isa Core.ReturnNode || (src.code[1] = Expr(:code_coverage_effect))
    if !Compiler.should_insert_coverage(Main, src.debuginfo)
        callee = inlinecallee(mi, src)
        @test !any(i -> kind(callee.ir.body, i) === K_COVERAGE, 1:nrows(callee.ir.body))
        @test src.code[1] == Expr(:code_coverage_effect) && length(src.code) == n
    end
    # The markers for the same functions, files and lines as today.
    program = """
        include($(repr(joinpath(@__DIR__, "splicelib.jl"))))
        all = map(((f, args...),) -> newandtoday(calledinstance(f, Base.typesof(args...)), (:code_coverage_effect,)), FUNCTIONS)
        foreach(((new, today),) -> new == today || println("other markers: ", symdiff(new, today)), all)
        println(sum(length ∘ first, all) > 100 && Base.all(splat(==), all) ? "same" : "different")
        """
    flags = ("--startup-file=no", "--project=$(something(Base.active_project(), "@."))", "--code-coverage=user")
    outputs = map(("hit", "count")) do mode
        # The files with the counts must not appear next to the sources.
        dir = mktempdir()
        @async readchomp(setenv(ignorestatus(`$(Base.julia_cmd()) $flags --code-coverage=$dir/x.info --code-coverage-mode=$mode -e $program`), ENV))
    end
    @test all(x -> endswith(fetch(x), "same"), outputs)
    foreach(x -> endswith(fetch(x), "same") || println(fetch(x)), outputs)
end
