# This file is a part of Julia. License is MIT: https://julialang.org/license

# What the passes on `UnifiedIR` share: types and definitions of values, flags, and one value in the place of another.

include("passlib.jl")

using .Compiler: Const, NarrowerIn, PartialStruct, SimpleInferenceLattice, VarState, constoperand!, definition, effectflags,
    forwardvalue!, iscallto, isremovable, mayfold, singletonof
using .UnifiedIR: FLAGS_VALUE, drop!, forward!, insertafter!, insertrow!, isadded, rebuild

const 𝕃 = optimizer_lattice(NativeInterpreter())
const NOUB, CONSISTENT, REMOVABLE, NOTHROWS = Compiler.IR_FLAG_NOUB, Compiler.IR_FLAG_CONSISTENT, Compiler.IR_FLAGS_REMOVABLE, Compiler.IR_FLAG_NOTHROW
module Globals
const constant = 7
typed::Int = 1
global untyped
struct Pair2{T}; a::Int; b::T; end
end

@testset "types and definitions" begin
    ir = parse_ir("""
        func(%f, %x) {
          %a = call tuple(%x, 1)::Tuple{Any,Int}
          %b = refine %a::Tuple{Int,Int}
          %c = refine %b::Tuple{Int,Int}
          %d = call getfield(%c, 1)::Int
          return %d
        }""")
    ir.sptypes = VarState[VarState(Const(3), 0, false), VarState(Any, 0, true)]
    p = Plan(ir; le=NarrowerIn(𝕃))
    typeof_(x) = Compiler.argextype(x, p)
    @test typeof_(rowval(5)) === Tuple{Int,Int} === Compiler.argextype(rowval(5), ir)
    @test typeof_(literalval!(p, sin)) === Const(sin) && typeof_(sparamval(1)) === Const(3) && typeof_(UNDEF) === Union{}
    partition(s) = Base.lookup_binding_partition(Base.get_world_counter(), GlobalRef(Globals, s))
    for (s, T) in (:constant => Const(7), :typed => Int, :untyped => Any)
        @test typeof_(globalval!(p, GlobalRef(Globals, s))) === T === typeof_(globalval!(p, partition(s)))
    end
    @test singletonof(p, literalval!(p, sin)) === sin && singletonof(p, rowval(2)) === nothing
    @test iscallto(p, 3, tuple) && !iscallto(p, 3, getfield) && !iscallto(p, 4, tuple)
    # through what the plan does so far
    @test definition(p, rowval(5)) == 3 && definition(p, literalval!(p, 1)) == 0 && definition(p, rowval(2)) == 2
    n = insertrow!(p, 5, K_NEW, (literalval!(p, Some{Int}), rowval(2)), Some{Int})
    r = insertrow!(p, 5, K_REFINE, (n,), Some{Int})
    @test forward!(p, 5, r) && definition(p, rowval(5)) == rowof(n) && typeof_(rowval(5)) === Some{Int}
    # a circle has no definition
    ir = parse_ir("func unordered {\n %x = refine %y\n %y = refine %x\n return %y\n}")
    @test definition(Plan(ir), rowval(1)) == 0
    # a type with one instance, as in stored code
    ir = parse_ir("func(%f, %g::typeof(sin)) {\n %a = call %g(1.0)::Float64\n return %a\n}")
    @test iscallto(Plan(ir), 3, sin)
    # constants that may stand in the code
    p = Plan(ir)
    @test literal(p, constoperand!(p, Const(3))) === 3
    @test constoperand!(p, Int) === NOVALUE === constoperand!(p, Const(zeros(1000)))
end

@testset "a value in the place of another" begin
    text(T) = "func(%f, %x::Any) {\n %a = call Base.inferencebarrier(%x)::$T\n %b = call identity(%a)::Any\n return %b\n}"
    forwards(x, T; after=false) = function (p, _)
        @test forwardvalue!(p, 3, x(p); after)
        after || drop!(p, 3)
    end
    # nothing is lost
    @test turns(forwards(p -> literalval!(p, 5), Int), text("Int"), "func(%f, %x::Any) {\n %b = call identity(5)::Any\n return %b\n}"; types=true)
    @test turns(forwards(p -> rowval(2), Any), text("Any"), "func(%f, %x::Any) {\n %b = call identity(%x)::Any\n return %b\n}")
    # the row knows more than the value
    @test turns(forwards(p -> rowval(2), Int), text("Int"),
        "func(%f, %x::Any) {\n %r = refine %x::Int\n %b = call identity(%r)::Any\n return %b\n}"; types=true)
    @test turns(forwards(p -> rowval(2), Int; after=true), text("Int"), """
        func(%f, %x::Any) {
          %a = call Base.inferencebarrier(%x)::Int
          %r = refine %x::Int
          %b = call identity(%r)::Any
          return %b
        }"""; types=true)
    # not to itself
    p = Plan(parse_ir(text("Int")))
    @test !forwardvalue!(p, 3, rowval(3)) && isempty(p)
    # a column says no, also where there would be a `refine`
    ir = parse_ir(text("Int"))
    addcolumn!(ir, Column(:clock, 0; canreplace=(old, new) -> old === new, derive=identity)).values[3] = 1
    p = Plan(ir)
    @test !forwardvalue!(p, 3, rowval(2)) && isempty(p)
    # constants fold only where nobody waits for an effect
    p = Plan(ir)
    @test mayfold(p, rowval(3)) && mayfold(p, literalval!(p, 1))
    p = Plan(parse_ir("func unordered {\n param %x\n %a = call sin(%x)\n return %a\n}"))
    @test !mayfold(p, rowval(2)) && mayfold(p, literalval!(p, 1))
    @test forward!(p, 2, literalval!(p, 1)) && mayfold(p, rowval(2))
end

# The flags of each row are those that `recompute_effects_flags` gives the same statement.
@testset "flags" begin
    flags(line, T) = (ir = parse_ir("func(%f, %x::Int, %y::Any, %T::Type{<:Real}) {\n $line\n return 1\n}"); effectflags(𝕃, ir, 5))
    @test flags("%a = call +(%x, 1)::Int", Int) == 0
    @test flags("%a = call tuple(%x, %y)::Tuple{Int,Any}", Any) & REMOVABLE == REMOVABLE
    @test flags("%a = call getfield(%y, 1)::Any", Any) & NOTHROWS == 0
    @test flags("%a = new Some{Int}(%x)::Some{Int}", Any) == REMOVABLE | NOUB
    @test flags("%a = new Some{Int}(%y)::Some{Int}", Any) == NOUB
    @test flags("%a = refine %y::Int", Int) == FLAGS_VALUE
    # Nothing but C makes these: `new` throws.
    @test flags("%a = new String()::String", Any) == flags("%a = new Module()::Module", Any) == NOUB
    # `Some{typeof(x)}(x)`
    typed(x) = parse_ir("""
        func(%f, %y::Any, %z::Any) {
          %t = call typeof(%y)::DataType
          %S = call Core.apply_type(Some, %t)::(Type{Some{A}} where A)
          %a = new %S($x)::Some
          return %a
        }""")
    @test isremovable((ir = typed("%y"); setflag!(ir, 6, effectflags(𝕃, ir, 6)); Plan(ir)), 6)
    @test effectflags(𝕃, typed("%z"), 6) == NOUB
    # with too few values and with too many it throws
    typed2(xs) = parse_ir("""
        func(%f, %y::Any) {
          %t = call typeof(%y)::DataType
          %S = call Core.apply_type(Pair2, %t)::(Type{Pair2{A}} where A)
          %a = new %S($xs)::Pair2
          return %a
        }"""; mod=Globals)
    @test effectflags(𝕃, typed2("1, %y"), 5) == REMOVABLE | NOUB
    @test effectflags(𝕃, typed2(""), 5) == effectflags(𝕃, typed2("1"), 5) == effectflags(𝕃, typed2("1, %y, %y"), 5) == NOUB
    n = 0
    function same(f, types)
        code, _ = Compiler.typeinf_ircode(NativeInterpreter(), calledinstance(f, types), nothing)
        ir = Compiler.import_ircode(code)
        # which row stands for which statement
        out = UnifiedIR.layout(ir, true)
        new = Compiler.export_ircode(ir)
        for s in 1:length(new.stmts)
            i = Int(out.row[s])
            i == 0 && continue
            x = new.stmts.stmt[s]
            (x isa Expr && x.head !== :leave) || continue
            want = Compiler.recompute_effects_flags(𝕃, x, new.stmts.type[s], new)
            got = effectflags(𝕃, ir, i)
            got == want || println(x, ": ", got, " and not ", want)
            @test got == want
            n += 1
        end
    end
    for (f, types) in ((sort, (Vector{Int},)), (string, (Int, String)), (parse, (Type{Int}, String)), (Dict, (Pair{Int,Int},)),
                       (map, (typeof(sin), Vector{Float64})), (Some, (Any,)), (print, (IOBuffer, Any)))
        same(f, types)
    end
    @test n > 40
end
