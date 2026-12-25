# This file is a part of Julia. License is MIT: https://julialang.org/license

# From inferred code to `UnifiedIR`. The expected bodies are written by hand; for functions of all shapes, the way over an
# `IRCode` is the other opinion.

include("setup.jl")
include("parser.jl")
include("interpreter.jl")
include("compile.jl")

using Core.IR
using .Compiler: IRCode

@noinline note(x) = (push!(EVENTS, (:note, x)); x)
fails() = throw(ErrorException("no"))
const EVENTS = Any[]
g(name::Symbol) = GlobalRef(@__MODULE__, name)
call(f, args...) = Expr(:call, f isa Symbol ? g(f) : f, args...)
const FAIL = call(GlobalRef(Core, :throw), 1)

"Without flags: the texts do not name them."
plain(ir::IR) = (ir = copy(ir); foreach(i -> setflag!(ir, i, 0x00000000), 1:nrows(ir.body)); ir)
"The `OptimizationState` for the statements `code` as the body of a function of two arguments, line by line or of the lines `lines`."
function state(code::Vector{Any}, types=(Int, Any); lines=nothing, nslots::Int=3, interp=Compiler.NativeInterpreter())
    mi = Compiler.specialize_method(Base._which(Tuple{typeof(twoarguments), types...}))
    src = copy(Base.uncompressed_ir(mi.def))
    src.code, src.ssavaluetypes, src.ssaflags = code, length(code), zeros(UInt32, length(code))
    src.slotnames, src.slotflags = [Symbol(:v, i) for i in 1:nslots], zeros(UInt8, nslots)
    stream = Compiler.DebugInfoStream(Int32[x for line in something(lines, eachindex(code)) for x in (line, 0, 0)])
    stream.def = :made
    src.debuginfo = Core.DebugInfo(stream, length(code))
    frame = Compiler.InferenceState(Compiler.InferenceResult(mi), src, :no, interp)
    Compiler.typeinf(interp, frame)
    opt = Compiler.OptimizationState(frame, interp)
    opt.insert_coverage = lines !== nothing
    return opt
end
twoarguments(x, y) = nothing

"What the import must not change."
contents(opt) = (sprint(show, opt.src.code), copy(opt.src.ssavaluetypes), copy(opt.src.ssaflags), sprint(show, opt.cfg.blocks), copy(opt.unreachable), copy(opt.slottypes))
function front(opt)
    before = contents(opt)
    ir = Compiler.import_inferred(opt.src, opt)
    @test contents(opt) == before
    @test verify(ir) == Problem[]
    return ir
end
"The other way."
overircode(opt) = Compiler.import_ircode(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt)
function gives(ir::IR, text::String)
    d = difference(plain(ir), parse_ir(text); code=true)
    d === nothing || println(sprint(show, MIME"text/plain"(), ir), d)
    return d === nothing
end
gives(code::Vector{Any}, text::String; kws...) = gives(front(state(code; kws...)), text)
"The lines of the `coverage` rows."
covered(ir::IR, lines) = [lines[location(ir.body, i)[1]] for i in 1:nrows(ir.body) if kind(ir.body, i) === K_COVERAGE]
S, R = SSAValue, ReturnNode

@testset "after a statement that always throws" begin
    # What comes after it in its block is not always marked: inference leaves a `boundscheck` as it is.
    @test gives(Any[FAIL, Expr(:boundscheck, true), Expr(:loopinfo), call(:note, 1), R(S(2))],
        "func(%f, %x, %y) {\n call @Core.throw(1)\n unreachable\n}")
    # Neither does an edge from it count: the variable has one value at the end.
    @test gives(Any[Expr(:(=), SlotNumber(4), 1), GotoIfNot(SlotNumber(3), 6), Expr(:(=), SlotNumber(4), 2), FAIL, GotoNode(6), R(SlotNumber(4))], """
        func(%f, %x, %y) {
          if ^i %y {
            call @Core.throw(1)
            unreachable
          } else {
            exit ^i
          }
          return 1
        }"""; nslots=4)
    ir = front(state(Any[FAIL, R(1)]))
    @test location(ir.body, nrows(ir.body)) == location(ir.body, nrows(ir.body) - 1) == (1, 0, 0)
    @test rowflag(ir, nrows(ir.body)) == Compiler.IR_FLAG_NOTHROW
end

@testset "conditions" begin
    # one that is no Bool
    @test gives(Any[GotoIfNot(SlotNumber(2), 3), R(1), R(2)], "func(%f, %x, %y) {\n call typeassert(%x, Bool)\n unreachable\n}")
    # one that inference knows, though its type does not say so: %1 is true for an Int
    @test gives(Any[call(GlobalRef(Core, :isa), SlotNumber(2), Int), GotoIfNot(S(1), 4), R(1), R(2)], "func(%f, %x, %y) {\n nop\n return 1\n}")
    # no Bool, and nothing is dead: control gets to the end from the first branch
    @test gives(Any[GotoIfNot(SlotNumber(3), 3), GotoIfNot(7, 3), R(1)], """
        func(%f, %x, %y) {
          if ^i %y {
            call typeassert(7, Bool)
            unreachable
          } else {
            exit ^i
          }
          return 1
        }""")
end

@testset "a side that nothing gets to" begin
    # The variable is the only one who knows that the condition is true.
    side(dead...) = Any[Expr(:(=), SlotNumber(4), true), GotoIfNot(SlotNumber(4), 4), R(1), dead...]
    @test gives(side(call(:note, 1), R(2)), "func(%f, %x, %y) {\n return 1\n}"; nslots=4)
    # All that is dead is a `meta`, which inference leaves without the type `Union{}`.
    onlymeta = Any[Expr(:(=), SlotNumber(4), true), GotoIfNot(SlotNumber(4), 4), GotoNode(5), Expr(:meta, :inline), R(1)]
    opt = state(onlymeta; nslots=4)
    @test collect(opt.unreachable) == [4] && !any(T -> T === Union{}, opt.src.ssavaluetypes)
    @test gives(front(opt), "func(%f, %x, %y) {\n return 1\n}")
    # Nobody reads the variable, so nothing carries it out of the handler.
    code = Any[Expr(:(=), SlotNumber(4), true), EnterNode(7), Expr(:(=), SlotNumber(4), false), call(:note, 1), Expr(:leave, S(2)),
        GotoNode(9), call(:note, 2), Expr(:pop_exception, S(2)), GotoIfNot(SlotNumber(4), 11), R(1), R(2)]
    opt = state(code; nslots=4)
    @test collect(opt.unreachable) == [10]
    ir = front(opt)
    @test !any(i -> kind(ir.body, i) in (K_STASH, K_OUT), 1:nrows(ir.body))
    @test difference(ir, overircode(state(code; nslots=4)); code=true) === nothing
    # Without the flag "does not throw" the condition stays, and so do both sides, but nothing dead comes into the body.
    opt = state(side(Expr(:boundscheck, true), call(:note, 1), R(2)); nslots=4)
    @test collect(opt.unreachable) == 4:6
    opt.src.ssaflags[2] = 0x00000000
    @test gives(front(opt), """
        func(%f, %x, %y) {
          if ^i true {
            return 1
          } else {
            exit ^i
          }
          unreachable
        }""")
    # The same where the branch has one target.
    opt = state(Any[GotoIfNot(SlotNumber(3), 2), R(1)])
    push!(opt.unreachable, 2)
    opt.src.ssaflags[1] = 0x00000000
    ir = front(opt)
    @test [kind(ir.body, i) for i in 1:nrows(ir.body) if regionof(ir.body, i) == 1][end-1:end] == [K_IF, K_UNREACHABLE]
end

const changing = :old
@testset "in the world of inference" begin
    # A constant that has another value by now. Its type is what later passes put in its place.
    world = Base.get_world_counter()
    Core.eval(@__MODULE__, :(const changing = :new))
    for (interp, value) in ((Compiler.NativeInterpreter(world), :old), (Compiler.NativeInterpreter(Base.get_world_counter()), :new))
        ir = front(state(Any[call(:note, g(:changing)), R(S(1))]; interp))
        types = [rowtype(ir, i) for i in 1:nrows(ir.body) if kind(ir.body, i) === K_GETGLOBAL && auxvalue(ir.body, i) === g(:changing)]
        @test types == Any[Core.Const(value)]
    end
end

@testset "`meta` statements in their order" begin
    # also those that control does not reach, and not those without arguments
    code = Any[Expr(:meta, :a), GotoNode(5), Expr(:meta, :b, 1), Expr(:meta), Expr(:meta, :c), FAIL, Expr(:meta, :d), R(1)]
    @test front(state(code)).meta == [Expr(:meta, :a), Expr(:meta, :b, 1), Expr(:meta, :c), Expr(:meta, :d)]
end

@testset "handlers that nothing gets to" begin
    enter(scope...) = Any[EnterNode(4, scope...), Expr(:leave, S(1)), R(SlotNumber(2)), Expr(:meta, :inline), R(3)]
    @test gives(enter(), "func(%f, %x, %y) {\n return %x\n}")
    ir = front(state(enter(SlotNumber(3))))
    @test [length(regions(ir.body, i)) for i in 1:nrows(ir.body) if kind(ir.body, i) === K_TRY] == [1] # only for the scope
    @test ir.meta == [Expr(:meta, :inline)] # from code that control does not reach
end

@testset "phi nodes" begin
    # One of type `Union{}` does not throw. Inference sees none of these, but an optimized body can come here again.
    opt = state(Any[GotoIfNot(SlotNumber(3), 3), nothing, PhiNode(), call(:note, 1), R(1)])
    opt.src.ssavaluetypes[3] = Union{}
    @test Compiler.statementmarks(opt.src, opt) == zeros(UInt8, 5)
end

@testset "coverage" begin
    opt = state(Any[call(:note, 1), call(:note, 2), GotoIfNot(SlotNumber(3), 6), call(:note, 3), GotoNode(6), R(1)]; lines=[10, 10, 11, 11, 12, 13])
    ir = front(opt)
    @test gives(ir, """
        func(%f, %x, %y) {
          coverage
          %a = getglobal @$(@__MODULE__).note
          call %a(1)
          %b = getglobal @$(@__MODULE__).note
          call %b(2)
          coverage
          if ^i %y {
            %c = getglobal @$(@__MODULE__).note
            call %c(3)
            coverage
            exit ^i
          } else {
            exit ^i
          }
          coverage
          return 1
        }""")
    @test covered(ir, [10, 10, 11, 11, 12, 13]) == [10, 11, 12, 13]
    # A line counts as seen when it stands in code that control does not reach, but not when it is behind a throw in its block.
    lines = [1, 2, 3, 3, 3]
    @test covered(front(state(Any[GotoIfNot(SlotNumber(3), 4), FAIL, call(:note, 1), call(:note, 2), R(1)]; lines)), lines) == [1, 2, 3]
    lines = [1, 1, 2, 2]
    @test covered(front(state(Any[call(GlobalRef(Core, :isa), SlotNumber(2), Int), GotoNode(4), call(:note, 1), R(1)]; lines)), lines) == [1]
    # between the end of a handler and that of the `try` around it
    lines = 1:12
    code = Any[EnterNode(11), EnterNode(7), call(:note, 1), Expr(:leave, S(2)), Expr(:leave, S(1)), GotoNode(10), call(:note, 2),
        Expr(:pop_exception, S(2)), Expr(:leave, S(1)), R(1), Expr(:pop_exception, S(1)), R(2)]
    ir = front(state(code; lines))
    @test sort!(covered(ir, lines)) == 1:12
    @test difference(ir, overircode(state(code; lines)); code=true) === nothing # each row in the same region
    run(y) = (empty!(EVENTS); out = interpret(ir, Any[twoarguments, 1, y]); out.value)
    @test run(true) === 1
end

# functions of all shapes, against the way over an `IRCode`

varargs(x, ys...) = (note(length(ys)); isempty(ys) ? x : ys[1])
@generated generated(x) = :(note($(QuoteNode(x.name.name))); x)
closure(x) = (y = x; f = () -> y; y = 2; f() + y)
opaque(x) = (Base.Experimental.@opaque y -> x + y)(1)
nested(x) = try
    try
        note(x) > 1 && throw(x)
    catch
        x == 2 && return 0
        rethrow()
    finally
        note(:end)
    end
catch e
    e
end
static(x::Vector{T}) where {T} = (T === Int ? note(1) : fails(); T)
function loops(n)
    s = 0
    for i in 1:n, j in 1:i
        isodd(j) && continue
        s += @inbounds (1, 2)[1] + (i > 100 ? fails() : j)
    end
    return s
end
undefined(x) = (x && (local y = 1); @isdefined(y) ? y : 0)
const SHAPES = Any[(varargs, 1, 2, 3), (varargs, 1), (generated, 1), (closure, 1), (opaque, 1), (nested, 1), (nested, 2), (nested, 3),
    (static, [1]), (loops, 9), (undefined, true), (gcd, 12, 18), (string, 1, "a"), (sprint, show, [1.5]), (parse, Int, "7")]

function samelater(mi::Core.MethodInstance; unified::Bool=false, coverage::Bool=false, change! = identity)
    interp = Compiler.NativeInterpreter(; inf_params=Compiler.InferenceParams(; unified))
    frame() = (f = Compiler.typeinf_frame(interp, mi, false); s = Compiler.OptimizationState(f, interp); s.insert_coverage = coverage; s)
    x, y = frame(), frame()
    change!(x)
    ir = front(x)
    old = overircode(y)
    # Inference on `UnifiedIR` writes `unreachable` itself. The import puts one of its own there, with the location of the call.
    unified && for z in (ir, old), i in 1:nrows(z.body)
        kind(z.body, i) === K_UNREACHABLE && setflag!(z, i, Compiler.IR_FLAG_NOTHROW)
    end
    d = difference(ir, old; code=true)
    d === nothing || return d
    ir.meta == something(old.meta, Expr[]) || ir.meta == old.meta || return "meta"
    ir.valid_worlds == old.valid_worlds && ir.sptypes == old.sptypes || return "worlds or static parameters"
    for i in 1:nrows(ir.body)
        unified && kind(ir.body, i) === K_UNREACHABLE && continue
        location(ir.body, i) == location(old.body, i) && rowflag(ir, i) == rowflag(old, i) || return "row $i"
    end
    return nothing
end
instance(f, args...) = Compiler.specialize_method(Base._which(Base.signature_type(f, Base.typesof(args...))))

@testset "the same as over an `IRCode`" begin
    for (f, args...) in SHAPES, coverage in (false, true), unified in (false, true)
        d = samelater(instance(f, args...); unified, coverage)
        @test d === nothing
        d === nothing || println(f, args, unified ? " inferred on regions: " : " ", d)
    end
    # controls: it notices a throw that is lost, and coverage where there should be none
    function losethrow!(opt)
        types = opt.src.ssavaluetypes
        types[findfirst(s -> types[s] === Union{} && !(s in opt.unreachable), eachindex(types))] = Any
    end
    # and a value that got lost on the way into a join
    function losejoin!(opt)
        phi = opt.src.code[findfirst(x -> x isa PhiNode, opt.src.code)]
        phi.values[findfirst(k -> isassigned(phi.values, k), eachindex(phi.values))] = 0
    end
    @test samelater(instance(static, [1.0]); change! = losethrow!) !== nothing
    @test samelater(instance(static, [1.0]); change! = opt -> opt.insert_coverage = true) !== nothing
    @test samelater(instance(nested, 1); unified=true, change! = losejoin!) !== nothing
end

@testset "code that inference did not see" begin
    for (f, args...) in SHAPES
        f === generated && continue
        mi = instance(f, args...)
        interp = Compiler.NativeInterpreter()
        src = copy(Compiler.retrieve_code_info(mi, Base.get_world_counter()))
        opt = Compiler.OptimizationState(mi, src, interp)
        new = try front(opt) catch e; e isa UnifiedIR.ImportError || rethrow(); nothing end
        opt = Compiler.OptimizationState(mi, copy(Compiler.retrieve_code_info(mi, Base.get_world_counter())), interp)
        old = try overircode(opt) catch e; e isa UnifiedIR.ImportError || rethrow(); nothing end
        @test (new === nothing) == (old === nothing)
        new === nothing || old === nothing || @test difference(new, old; code=true) === nothing
    end
end
