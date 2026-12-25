# This file is a part of Julia. License is MIT: https://julialang.org/license

# What Julia shows of code that was inferred on `UnifiedIR`. Nobody who asks should need to know which engine has worked, so the
# expectation is what the function does, what its source says, and what inference on lowered code answers.

include("setup.jl")
include("../irutils.jl")

using InteractiveUtils: @code_typed, @code_warntype, code_warntype
using Core.IR

struct Pair2
    a::Int
    b
end
sums(xs::Vector{Float64}) = (s = 0.0; for x in xs; s += x; end; s)
function branches(x::Union{Int,Nothing}, y)
    if x === nothing
        z = y
    else
        z = x + 1
    end
    return z
end
function catches(n::Int)
    state = 0
    try
        state = n
        n > 2 && throw(DomainError(n))
        state = 10
    catch e
        return e isa DomainError ? state : -1
    end
    return state
end
always(x) = throw(ArgumentError("no"))
last2(x, ys...; scale=2) = isempty(ys) ? x : ys[end] * scale
static(x::Vector{T}) where {T} = (T <: Integer ? one(T) : zero(T))
@generated generated(x) = :(x === $(QuoteNode(x)) ? 1 : x)
fields(p::Pair2) = (p.b isa Int ? p.a + p.b : p.a)
maybe(c::Bool) = (c && (v = 1); @isdefined(v) ? v : "none")
function again(n) # the variable may have no value when the handler starts
    r = 0
    for i in 1:3
        local y
        try
            i == n && (y = i)
            i < n && error()
        catch
        end
        @isdefined(y) && (r += y)
    end
    return r
end
recurses(n::Int) = n <= 0 ? 0 : 1 + recurses(n - 1)
global counter::Int = 0
counts() = (global counter += 1)
const CALLS = Any[(sums, [1.0, 2.0]), (branches, 1, "a"), (branches, nothing, "a"), (catches, 1), (catches, 3), (always, 1), (last2, 1), (last2, 1, 2.5),
    (static, [1]), (generated, 5), (fields, Pair2(1, 2)), (maybe, true), (maybe, false), (again, 2), (recurses, 3), (counts,)]

"One of the two engines. It finds nothing that anybody has stored before, so it infers everything."
engine(unified::Bool) = Compiler.NativeInterpreter(; inf_params=Compiler.InferenceParams(; unified, cache_owner=Owner()))
mutable struct Owner end
types(xs) = map(Core.Typeof, xs)
throws(f, xs) = try f(xs...); nothing catch e; e end

"Does `g()` infer something on regions, and nothing else?"
function onregions(g)
    n = Compiler.REGION_COUNTS.inferred
    x = g()
    @test Compiler.REGION_COUNTS.inferred > n
    return x
end

@testset "code_typed of $f$(types(xs))" for (f, xs...) in CALLS
    slots, regions = engine(false), engine(true)
    unopt = onregions(() -> unoptimized(regions, f, types(xs)))
    rt = unopt.rettype
    old, oldrt = only(code_typed(f, types(xs); optimize=false, interp=slots))
    m = only(methods(f, types(xs)))
    @test rt == oldrt
    @test isempty(Compiler.validate_code(Compiler.specialize_method(Base._which(Base.signature_type(f, types(xs)))), unopt))
    # the arguments under their names, and no other variable
    @test unopt.slotnames == old.slotnames[1:m.nargs] && unopt.nargs == old.nargs && unopt.isva == old.isva
    @test length(unopt.slottypes) == length(unopt.slotflags) == m.nargs
    @test unopt.slottypes == old.slottypes[1:m.nargs]
    n = length(unopt.code)
    @test length(unopt.ssavaluetypes) == length(unopt.ssaflags) == n
    @test !any(x -> Meta.isexpr(x, :(=)) || x isa Core.NewvarNode || x isa Core.Const, unopt.code)
    # a branch is there because nobody knows where it goes
    known(x) = x isa Bool || x isa SSAValue && unopt.ssavaluetypes[x.id] isa Core.Const
    @test !any(x -> x isa GotoIfNot && known(x.cond), unopt.code)
    # Only what throws has type `Union{}`, and there control ends. A statement for which that is missed leads readers astray.
    for i in 1:n
        unopt.ssavaluetypes[i] === Union{} || continue
        @test Meta.isexpr(unopt.code[i], (:call, :invoke, :static_parameter, :throw_undef_if_not, :foreigncall, :new)) || unopt.code[i] isa GlobalRef
        @test unopt.code[i+1] === ReturnNode()
    end
    # who asks for code that is not optimized gets it with all variables, and it is the same from both
    read, readrt = onregions(() -> only(code_typed(f, types(xs); optimize=false, interp=engine(true))))
    @test read.slotnames == old.slotnames && read.slottypes == old.slottypes && read.ssavaluetypes == old.ssavaluetypes && readrt == rt
    @test sprint(show, read) == sprint(show, old)
    opt, optrt = only(code_typed(f, types(xs); interp=regions))
    @test optrt == rt
    # each stop on the way gives code that is valid
    for stop in Compiler.pass_names(regions)
        ir, _ = only(Base.code_ircode(f, types(xs); interp=regions, optimize_until=stop))
        @test (Compiler.verify_ir(Compiler.compact!(Compiler.copy(ir))); true)
    end
end

@testset "infer_* of $f$(types(xs))" for (f, xs...) in CALLS
    ask(g) = (onregions(() -> g(f, types(xs); interp=engine(true))), g(f, types(xs); interp=engine(false)))
    rt, old = ask(Base.infer_return_type)
    @test rt == old
    new, old = ask(Base.infer_exception_type)
    @test new == old
    e = throws(f, xs)
    @test e === nothing ? f(xs...) isa rt : e isa new
    effects, old = ask(Base.infer_effects)
    @test effects == old
    e === nothing || @test !Compiler.is_nothrow(effects)
    @test onregions(() -> Base.return_types(f, types(xs); interp=engine(true))) == Any[rt]
end
@testset "what infer_* says" begin
    interp = engine(true)
    @test Base.infer_return_type(always, (Int,); interp) === Union{}
    @test Base.infer_exception_type(always, (Int,); interp) === ArgumentError
    @test Base.infer_exception_type(recurses, (Int,); interp) === Union{} || Base.infer_exception_type(recurses, (Int,); interp) === StackOverflowError
    @test Compiler.is_foldable_nothrow(Base.infer_effects(static, (Vector{Int},); interp))
    @test !Compiler.is_effect_free(Base.infer_effects(counts, (); interp))
    @test !Compiler.is_consistent(Base.infer_effects(sums, (Vector{Float64},); interp))
end

"What `@__LINE__` was where `text` stands in this file."
lineof(text) = only(k for (k, l) in enumerate(eachline(@__FILE__)) if occursin(text, l) && !occursin("lineof", l))
function located(a::Int, # here
                 b)
    x = a + 1            # here: the sum
    if b isa Int
        x = x * b        # here: the product
    end
    y = string(b)        # here: the string
    return (x, y)
end
"The lines in this file of the statements that call `g`."
function linesof(src::CodeInfo, g)
    lines = Int[]
    for (i, x) in enumerate(src.code)
        Meta.isexpr(x, :(=)) && (x = x.args[2])
        f = Meta.isexpr(x, :call) ? x.args[1] : nothing
        f isa SSAValue && (f = src.ssavaluetypes[f.id])
        f isa Core.Const && f.val === g || continue
        push!(lines, first(Base.IRShow.buildLineInfoNode(src.debuginfo, nothing, i)).line)
    end
    return lines
end
@testset "locations" begin
    sum, product, str = map(lineof, ("# here: the sum", "# here: the product", "# here: the string"))
    for interp in (engine(false), engine(true))
        src = unoptimized(interp, located, (Int, Any))
        @test linesof(src, +) == [sum] && linesof(src, *) == [product] && linesof(src, string) == [str]
        shown = sprint(show, src)
        @test all(line -> occursin("reflection.jl:$line", shown), (sum, product, str))
        @test !occursin("reflection.jl", sprint(show, only(code_typed(located, (Int, Any); optimize=false, interp, debuginfo=:none))[1]))
    end
end

# `code_warntype` takes no interpreter of the package Compiler
Compiler === Base.Compiler && @testset "code_warntype" begin
    text(f, t; color=false, kws...) = sprint((io) -> code_warntype(io, f, t; interp=engine(true), kws...); context=:color => color)
    s = text(branches, (Union{Int,Nothing}, Any))
    # without color what is not concrete stands in capitals
    @test occursin("Arguments", s) && occursin("branches)\n  x::UNION{NOTHING, INT", s) && occursin("  y::ANY\n", s) && occursin("Body::ANY", s)
    @test occursin("Locals\n  z::ANY\n", s) && !occursin("φ", s)
    red = Base.text_colors[Base.error_color()]
    @test occursin(red, text(branches, (Union{Int,Nothing}, Any); color=true)) # `Any`
    @test !occursin(red, text(static, (Vector{Int},); color=true))
    @test occursin("reflection.jl:$(lineof("# here: the string"))", text(located, (Int, Any); debuginfo=:source))
    @test !occursin("reflection.jl:$(lineof("# here: the string"))", text(located, (Int, Any); debuginfo=:none))
    # with what the session uses itself
    @test occursin("Body::$Int", sprint(io -> code_warntype(io, catches, (Int,))))
end

@testset "macros and costs" begin
    interp = engine(true)
    x = @code_typed debuginfo=:source optimize=false interp=interp located(1, 2)
    @test x[2] === Tuple{Int,String} && linesof(x[1], *) == [lineof("# here: the product")]
    x = @code_typed debuginfo=:none interp=interp located(1, 2)
    @test x[2] === Tuple{Int,String} && !occursin("reflection.jl", sprint(show, x[1]))
    # and with the engine of the session
    x = @code_typed debuginfo=:source optimize=false located(1, 2)
    @test x[2] === Tuple{Int,String} && linesof(x[1], *) == [lineof("# here: the product")]
    @test occursin("located", sprint(io -> Base.print_statement_costs(io, located, (Int, Int); interp)))
end

# The line where something was thrown comes from the location of the row that was compiled.
@testset "lines of a backtrace" begin
    f = Core.eval(Module(), Meta.parseall("""
        function f(x, n)
            y = 0
            for i in 1:n
                y += i
            end
            try
                y > 5 && error("inner")
            catch
                y = -y
            end
            z = y + x
            sqrt(z)
        end""", filename="there.jl"))
    line(x, n) = try
        Base.invokelatest(f, x, n)
        0
    catch
        first(frame.line for frame in stacktrace(catch_backtrace()) if frame.func === :f)
    end
    @test line(0.0, 2) == 0
    @test line(0.0, 5) == line(-100.0, 1) == 12
    @test line("a", 1) == 11
end

# Counted by hand; the `if` in line 4 also gets a count when one of its sides ends. Code with coverage is left to the engine for lowered code, and what it calls is not.
const COVERED = """
function f(n)
    s = 0
    for i in 1:n
        if isodd(i)
            s += i
        else
            s -= 1
        end
    end
    try
        s > 100 && error()
        s += 1
    catch
        s = 0
    end
    return s
end
never(x) =
    x + 1
f(4); f(3)
sum([1, 2, 3])
"""
const COUNTS = Dict(2 => 2, 5 => 4, 7 => 3, 11 => 2, 12 => 2, 14 => 0, 16 => 2, 20 => 2, 21 => 1)
@testset "coverage" begin
    mktempdir() do dir
        file, tracefile = joinpath(dir, "covered.jl"), joinpath(dir, "lcov.info")
        write(file, COVERED)
        @test success(pipeline(`$(Base.julia_cmd()) --startup-file=no --code-coverage-mode=count --code-coverage=$tracefile --code-coverage=user $file`; stderr))
        counts, inside = Dict{Int,Int}(), false
        for l in eachline(tracefile)
            startswith(l, "SF:") && (inside = endswith(l, "covered.jl"))
            inside && startswith(l, "DA:") || continue
            line, n = parse.(Int, split(l[4:end], ','))
            counts[line] = n
        end
        @test Dict(k => get(counts, k, -1) for k in keys(COUNTS)) == COUNTS
        @test counts[4] >= 7
    end
end
