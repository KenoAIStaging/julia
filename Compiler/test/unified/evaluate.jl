# This file is a part of Julia. License is MIT: https://julialang.org/license

# What the passes leave has to be right for later constant evaluation too: `ir_abstract_constant_propagation` takes a type as
# a promise that holds wherever control gets, and code generation may never show that one is wrong.

include("passlib.jl")

using .Compiler: Const, dead!, simplify
using .UnifiedIR: forward!

"What constant evaluation finds out about `ir`, a body of the method instance `mi`, for arguments of the types `argtypes`."
function evaluated(ir::IR, mi::Core.MethodInstance, src::Core.CodeInfo, argtypes::Vector{Any})
    code = export_ircode(ir)
    Compiler.verify_ir(code)
    irsv = Compiler.IRInterpretationState(NativeInterpreter(), Compiler.SpecInfo(src), code, mi, argtypes, UInt(1), typemax(UInt))
    type, (nothrow, _) = Compiler.ir_abstract_constant_propagation(NativeInterpreter(), irsv)
    return type, nothrow
end

onlyastring(c::Bool, d::Bool, s::Base.RefValue{String}) = 1
@testset "a type that holds only where the value is used" begin
    # `%v` is an `Int` if `%c` is true. Then `%w` is not used, so its type says something else.
    ir = parse_ir("""
        func(%f, %c::Bool, %d::Bool, %s::Base.RefValue{String}) {
          if ^A %c {
            exit ^A (1, false)
          } else {
            %x = call Core.getfield(%s, 1)::String
            exit ^A (%x, true)
          }
          out %v::Union{Int,String}, %t::Bool
          if ^B %d {
            exit ^B
          } else {
            return 0
          }
          if ^E false {
            exit ^E ("a")
          } else {
            exit ^E (%v)
          }
          out %w::String
          if ^H %t {
            %n = call Core.sizeof(%w)::Int
            return %n
          } else {
            exit ^H
          }
          return 7
        }""")
    foreach(i -> kind(ir.body, i) === K_PARAM || setflag!(ir, i, UnifiedIR.FLAGS_VALUE), 1:nrows(ir.body))
    ir.sptypes = Compiler.VarState[]
    mi = Base.method_instance(onlyastring, (Bool, Bool, Base.RefValue{String}))
    src = copy(only(code_typed(onlyastring, (Bool, Bool, Base.RefValue{String})))[1])
    argtypes = Any[Const(onlyastring), Const(true), Bool, Base.RefValue{String}]
    # with `(true, true, s)` it returns 7
    @test evaluated(ir, mi, src, copy(argtypes))[1] === Int
    p = Plan(ir)
    UnifiedIR.putregion!(p, 14, 2)
    for new in (runpass(dead!, ir), simplify(ir, passstate()), first(UnifiedIR.rebuild(p)))
        @test Compiler.:(⊑)(Compiler.fallback_lattice, Const(7), evaluated(new, mi, src, copy(argtypes))[1])
    end
end

const FLAGS = ("c1", "c2", "c3", "c4", "n > 1", "t")
const ASKED = Dict("Int" => v -> "$v + 1", "String" => v -> "sizeof($v)", "Nothing" => v -> "($v === nothing ? 3 : 4)", "Float64" => v -> "($v > 1.0 ? 5 : 6)")
"""
A function whose variables have `Union` types. Each is asked for one type only, so the optimizer narrows the phi nodes to
it, and hands on its value to the next ones.
"""
function unionprogram(rng::Xoshiro)
    types = [rand(rng, ("Int", "String", "Nothing", "Float64")) for _ in 1:4]
    flag() = rand(rng, FLAGS)
    from(k) = k == 1 || rand(rng) < 0.3 ? rand(rng, ("1", "n", "s[]", "s[]", "\"ab\"", "nothing", "1.5", "u")) : "v$(rand(rng, 1:k-1))"
    ask(k) = (x = ASKED[types[k]]("v$k"); rand(rng) < 0.8 ? "v$k isa $(types[k]) && (a += $x)" : "v$k isa $(types[k]) && return $x")
    lines = String["a = 0", "t = c1"]
    for k in 1:4
        push!(lines, "v$k = $(flag()) ? $(from(k)) : $(from(k))")
        rand(rng) < 0.3 && push!(lines, "$(flag()) && (v$k = $(from(k)))")
        rand(rng) < 0.3 && push!(lines, ask(k))
        rand(rng) < 0.3 && push!(lines, "t = $(flag())")
        rand(rng) < 0.2 && push!(lines, "$(flag()) && return $(rand(rng, 0:3))")
    end
    append!(lines, (ask(k) for k in 1:4 if rand(rng) < 0.7))
    return "(c1::Bool, c2::Bool, c3::Bool, c4::Bool, n::Int, s::Base.RefValue{String}, u::Union{Int,String,Nothing}) -> begin\n$(join(lines, "\n"))\na\nend"
end
const UNIONARGS = Any[Bool, Bool, Bool, Bool, Int, Base.RefValue{String}, Union{Int,String,Nothing}]

@testset "random programs, some arguments known before the passes and some after" begin
    𝕃 = Compiler.typeinf_lattice(NativeInterpreter())
    nconst = 0
    for seed in 1:400
        rng = Xoshiro(seed)
        text = unionprogram(rng)
        f = Core.eval(Module(), Meta.parse(text))
        mi = calledinstance(f, Tuple{UNIONARGS...})
        opt = inferred(mi)
        code = seed % 4 == 0 ? Compiler.unified_passes(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt) : import_ircode(today(mi))
        for _ in 1:4
            args = Any[rand(rng, Bool), rand(rng, Bool), rand(rng, Bool), rand(rng, Bool), rand(rng, 0:3), Ref("xyz"), rand(rng, Any[2, "pq", nothing])]
            known = [k for k in 1:5 if rand(rng) < 0.4]
            p = Plan(copy(code), passstate()) # as if inlined
            foreach(k -> forward!(p, k + 1, literalval!(p, args[k])), known)
            if rand(rng, Bool)
                dead!(p, passstate())
                new = applyplan(p, passstate())
            else
                new = simplify(applyplan(p, passstate()), passstate())
            end
            argtypes = Any[Const(f)]
            for k in 1:7
                push!(argtypes, k in known || k <= 5 && rand(rng) < 0.6 ? Const(args[k]) : UNIONARGS[k])
            end
            type, _ = evaluated(new, mi, opt.src, copy(argtypes))
            value = Base.invokelatest(f, args...)
            nconst += type isa Const
            right = Compiler.:(⊑)(𝕃, Const(value), type)
            @test right
            right || println("seed ", seed, ": ", value, " for ", args, " is not in ", type, "; known before ", known, ", after ", argtypes, "\n", text)
        end
    end
    @test nconst > 400
end
