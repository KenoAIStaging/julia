# This file is a part of Julia. License is MIT: https://julialang.org/license

# All passes on `UnifiedIR` together, and the tools that their tests use.

include("passlib.jl")

using .Compiler: Const, InlineCallee, inline_row!, inlinecallee
using .UnifiedIR: drop!, forward!, insertrow!

mutable struct Counter
    n::Int
end
function counted(xs::Vector{Int})
    c = Counter(0)
    for x in xs
        c.n += iseven(x) ? x : 1
    end
    return c.n
end
firsterror(x) = try
    x > 3 ? error("no") : (x, 1)[1]
catch e
    e isa ErrorException ? length(e.msg) : rethrow()
end
split3(x::Union{Int,Float64,String}) = x isa String ? 1 : x + 1
const PROGRAMS = Any[(counted, [1, 2, 4]), (counted, Int[]), (firsterror, 2), (firsterror, 5), (split3, Base.inferencebarrier(2.5)),
    (gcd, 12, 18), (div, 1, 0), (sort, [3, 1, 2]), (string, 1, "a", 2.5), (parse, Int, "12x"), (join, ["a", "b"], ","),
    (Dict, 1 => 2, 3 => 4), (reverse, "abc"), (sprint, show, [1, 2])]

@testset "each part alone" begin
    choices = Any[NOPARTS, TODAYPARTS, NEWPARTS, (; inline=:borrowed)]
    for k in keys(NOPARTS), how in (:today, :new)
        push!(choices, NamedTuple{(k,)}((how,)))
    end
    for choice in choices, (f, args...) in PROGRAMS
        d = withpasses(() -> sourceruns(f, args...); choice...)
        @test d === nothing
        d === nothing || println(f, args, " with ", choice, ": ", d)
    end
end

@testset "the parts in the order of the driver" begin
    for (f, args...) in PROGRAMS, stage in (3, 5, 6, 9)
        opt = inferred(calledinstance(f, Base.typesof(args...)))
        ir = Compiler.unified_passes(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt, stage)
        d = difference(ir, optimized(f, Base.typesof(args...), stage); code=true)
        @test d === nothing
        d === nothing || println(f, args, " after ", stage, ": ", d)
    end
end

@testset "the tools notice" begin
    ir = parse_ir("func(%f, %x::Int) {\n %a = call note(%x)::Int\n %b = call mix(%a, %x)::Int\n return %b\n}")
    args = (Any[nothing, 3],)
    @test sameruns(ir, ir, args) === nothing
    lost = runpass((p, _) -> (forward!(p, 3, rowval(2)); drop!(p, 3)), ir)
    @test occursin("interpreted", sameruns(ir, lost, args))
    wrong = runpass((p, _) -> setoperand!(p.ir, 4, 2, literalval!(p.ir, 8)), ir)
    @test occursin("and then", sameruns(ir, wrong, args))
    @test_throws ErrorException runpass((p, _) -> setoperand!(p.ir, 3, 2, rowval(4)), ir)
    @test randomruns((p, _) -> nothing, 1:40) == (; run=40, changed=0)
    @test randomruns((p, _) -> nothing, 1:40; marks=true) == (; run=40, changed=0)
    # an event too many, found and made small
    first_ = (p, _) -> insertrow!(p, length(params(p.ir.body, 1)) + 1, K_CALL, (literalval!(p, event), literalval!(p, :extra)))
    set = Test.DefaultTestSet("expected to fail")
    out = redirect_stdout(devnull) do
        Test.@with_testset set randomruns(first_, 1:3)
    end
    @test out.run == 0 && set.n_passed == 0 && length(set.results) == 1
    # quality
    n, old = withpasses(() -> quality(calledinstance(counted, (Vector{Int},))))
    @test n[:dynamic] + n[:invoke] > old[:dynamic] + old[:invoke]
end

@testset "what one pass gives the next" begin
    ir = parse_ir("func(%f, %x::Int) {\n %a = call note(%x)::Int\n %b = refine %a::Int\n %c = call mix(%b, %b)::Int\n return 1\n}")
    # a call to inline: the record that `decide!` writes
    mi = calledinstance(iseven, (Int,))
    opt = inferred(mi)
    src = Compiler.convert_to_ircode!(opt.src, opt)
    callee = inlinecallee(mi, export_ircode(passesinparts(src, opt.src, opt)))
    @test callee isa InlineCallee && callee.nargs == 2 && !callee.isva && isempty(verify(callee.ir))
    @test all(i -> 0 <= location(callee.ir.body, i)[1] <= nrows(callee.ir.body) + 5 && location(callee.ir.body, i)[2] == 0, 1:nrows(callee.ir.body))
    state = passstate(; inlining=true)
    # what does not look at the body gives such callees if the state asks for them
    opt = inferred(calledinstance(split3, (Union{Int,Float64,String},)))
    code = Compiler.convert_to_ircode!(opt.src, opt)
    code = export_ircode(passesinparts(code, opt.src, opt, 3))
    items = map((true, false)) do unified
        inlining = Compiler.InliningState(Any[], opt.inlining.interp, opt.inlining.opt_cache, unified)
        found = Any[]
        for s in 1:length(code.stmts)
            info = code.stmts.info[s]
            info isa Compiler.CallInfo && code.stmts.stmt[s] isa Expr && Compiler.nsplit(info) !== nothing || continue
            sig = Compiler.call_sig(code, code.stmts.stmt[s])
            sig === nothing && continue
            cases = Compiler.compute_inlining_cases(info, 0x00000000, sig, inlining)
            cases === nothing || append!(found, typeof(case.item) for case in cases[1])
        end
        found
    end
    @test InlineCallee in items[1] && !(Compiler.InliningTodo in items[1])
    @test items[2] == replace(items[1], InlineCallee => Compiler.InliningTodo)
    # today's decisions, as rows of the body
    state = passstate(; inlining=true)
    p = borrowed(import_ircode(code), state)
    @test !isempty(state.todo)
    for (d, item) in state.todo
        @test kind(p, d) in (K_CALL, K_INVOKE) && item isa Union{InlineCallee,Compiler.UnionSplit}
        @test !(Compiler.callinfo(p, d) isa TodoInfo)
    end
    state = passstate(; inlining=true)
    p = Plan(ir, state)
    inline_row!(p, state, 3, callee)
    @test length(state.todo) == 1
    new = applyplan(p, state)
    @test isempty(verify(new)) && isempty(state.todo)
end
