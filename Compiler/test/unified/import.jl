# This file is a part of Julia. License is MIT: https://julialang.org/license

# Import from goto form. The bodies that it makes run in the interpreter, which knows nothing of
# goto form, and have to do what the function does. So do they when they were exported and compiled.

include("setup.jl")
include("parser.jl")
include("interpreter.jl")
include("compile.jl")
using Base.ScopedValues, Core.IR
using .UnifiedIR: BOUNDSCHECK_OFF, ImportError, import_slots, import_ssa

"The result of `ir` with the arguments `args`, the first of which is the function."
function run(ir::IR, args...)
    out = interpret(ir, Any[args...])
    out.kind === :returned && return out.value
    out.kind === :threw ? throw(out.value) : error(out.kind, " in row ", out.row, ": ", out.value)
end

"An `IR` that the verifier accepts."
function verified(ir::IR)
    @test verify(ir) == Problem[]
    return ir
end
anyargs(n) = Any[Any for _ in 1:n]
lowered(m::Method) = Base.uncompressed_ir(m)
"The import of what lowering made of the only method of `f`."
fromlowered(@nospecialize f) = (m = only(methods(f)); verified(import_slots(lowered(m), anyargs(m.nargs), Core.svec())))
"""
The import of inferred code, before any optimization: with variables, as inference on lowered code leaves it, or if `unified`
what inference on `UnifiedIR` makes for everybody but the optimizer.
"""
function frominferred(@nospecialize(f), types; world::UInt=Base.get_world_counter(), unified::Bool=false)
    match = Base._which(Base.signature_type(f, types); world)
    interp = Compiler.NativeInterpreter(world; inf_params=Compiler.InferenceParams(; unified))
    frame = Compiler.typeinf_frame(interp, Compiler.specialize_method(match), false)
    sv = Compiler.OptimizationState(frame, interp)
    ir = Compiler.convert_to_ircode!(sv.src, sv)
    before = sprint(show, ir.stmts.stmt)
    new = verified(Compiler.import_ircode(ir, sv.src, sv))
    @test sprint(show, ir.stmts.stmt) == before # it is still there if the import fails
    return new
end
"The import of optimized code, as an `IRCode` and as the `CodeInfo` that is stored."
function fromoptimized(@nospecialize(f), types)
    match = Base._which(Base.signature_type(f, types))
    interp = Compiler.NativeInterpreter(Base.get_world_counter())
    frame = Compiler.typeinf_frame(interp, Compiler.specialize_method(match), false)
    sv = Compiler.OptimizationState(frame, interp)
    ir = Compiler.run_passes_ipo_safe(sv.src, sv)
    new = verified(Compiler.import_ircode(ir))
    src = Compiler.ir_to_codeinf!(sv.src, ir)
    @test difference(new, verified(Compiler.import_ssa(src, frame.linfo)); code=true) === nothing
    return new
end
"""
The only method of `f` in the C interpreter. What a test expects has to come from there: if Julia itself was built with this import,
the compiled `f` has the same mistakes as `ir`.
"""
function interpreted(@nospecialize f)
    m = only(methods(f))
    return Base.Experimental.generate_opaque_closure(Tuple{anyargs(m.nargs - 1)...}, Union{}, Any, copy(lowered(m)), Int(m.nargs) - 1,
        false; do_compile=false, isinferred=false)
end
nkind(ir::IR, k::Kind) = count(i -> kind(ir.body, i) === k, 1:nrows(ir.body))

##########################
# functions of all shapes
##########################

const SV = ScopedValue(0)
const COUNT = Ref(0)
const THROWAT = Ref(0)
struct Boom <: Exception
    n::Int
end
@noinline caught() = length(current_exceptions(backtrace=false))
"The events. One of them throws."
@noinline function t(@nospecialize x)
    event(x, SV[], caught())
    COUNT[] += 1
    COUNT[] == THROWAT[] && throw(Boom(COUNT[]))
    return x
end
struct Late # turns into an `Int`, but not without a trace
    n
end
Base.convert(::Type{Int}, x::Late) = (event(:convert); ismissing(x.n) ? -1 : x.n)
"The outcome of `run()` when the event `throwat` throws."
function throwing(run, throwat::Int)
    COUNT[] = 0
    THROWAT[] = throwat
    return run()
end

const FUNCTIONS = Any[
    # loops and branches
    function euclid(a, b)
        while b != 0
            a, b = b, rem(t(a), b)
        end
        a
    end,
    function breaks(a, b)
        s = 0
        for i in 1:a
            i == 3 && continue
            i > b && break
            s += t(i)
        end
        s
    end,
    function guards(a, b)
        a < 2 && return -1
        a > 100 && return 100
        b == 0 && return 0
        isodd(a) && return b
        a + b
    end,
    function twoheaders(a, b)
        n = 0
        isodd(a) && @goto y
        @label x
        n += 1; t(:x)
        n > b && return n
        @label y
        n += 2; t(:y)
        n > 2b && return -n
        @goto x
    end,
    function threeheaders(a, b) # inside an ordinary loop, and with a loop inside
        s = 0
        for i in 1:a
            n = i
            i % 3 == 0 && @goto p
            i % 3 == 1 && @goto q
            @goto r
            @label p
            n += 1
            for j in 1:i
                s += t(j)
            end
            n > b && continue
            @label q
            n += 2; t(:q)
            isodd(n) && @goto p
            @label r
            n += 3; t(:r)
            n > b && continue
            iseven(n) ? (@goto p) : (@goto q)
        end
        s
    end,
    function forever(a, b)
        while true
            a += 1
            t(a) > b && throw(Boom(a))
        end
    end,
    # undefined variables
    function undefined(a, b)
        a > 1 && (x = b)
        try
            a > 2 && (y = a)
            t(a)
        catch
        end
        t((@isdefined(x), @isdefined(y)))
        (@isdefined(y) ? y : 0) + x
    end,
    function again(a, b) # undefined again in each turn
        r = 0
        for i in 1:3
            local y
            try
                i == 2 && (y = i)
                t(i)
            catch
            end
            (@isdefined y) && (r += 100y)
            y = 7
        end
        r
    end,
    function foundthenassigned(a, b)
        a > 1 && (y = 1)
        if b > 0
            t(y)
            y = 5
        end
        t(y)
    end,
    function undefinedinhandler(a, b)
        local y
        try
            t(1); y = 3; t(2)
        catch
            return (:h, y)
        end
        y
    end,
    # what a handler sees
    function innerhandler(a, b)
        x = 0
        try
            try
                x = 1; t(1); x = 2; t(2)
            catch
                x = 10; t(3); x = 11; t(4)
            end
            t(5)
        catch
            return (:outer, x)
        end
        x
    end,
    function rethrows(a, b)
        x = y = 0
        try
            try
                t(1); x = 1; t(2)
            catch
                y = x + 5
                t(x)
                rethrow()
            end
        catch e
            return (x, y, e)
        end
        (x, y)
    end,
    function onlythroughhandler(a, b) # the variable comes round the loop only by the handler
        x = n = 0
        @label L
        n += 1
        n > 5 && return (:many, x)
        try
            x += 1
            t(x)
            x < 3 && error()
        catch
            @goto L
        end
        (x, n)
    end,
    function swaps(a, b)
        x, y = 1, 2
        for i in 1:3
            try
                x, y = y, x
                t(i)
            catch
                x += 10
            end
        end
        (x, y)
    end,
    function argument(a, b)
        try
            a = t(a + 1)
            a = t(a + 1)
        catch
            return (:h, a)
        end
        a
    end,
    function nohandler(a, b) # inference finds that it cannot be reached
        x = 0
        try
            x = 1
            x = 2
        catch
            x = 99
        end
        t(x)
    end,
    function alwaysthrows(a, b)
        x = 0
        try
            x = t(1)
            throw(Boom(9))
        catch
            x += 5
        end
        x
    end,
    # leaving
    function leaving(a, b)
        s = 0
        for i in 1:4
            try
                try
                    s += 1; t(i)
                catch
                    s += 10
                    i == a && break
                    t(20)
                    i == b && return (:ret, s)
                    continue
                end
            catch
                s += 100
                i == 3 && break
            end
            s += 1000
        end
        s
    end,
    function finals(a, b)
        s = 0
        for i in 1:4
            try
                s += t(i)
                i == a && return s
                i == b && break
            finally
                s += 100
                t(30)
            end
        end
        (s, :end)
    end,
    function catchreturn(a, b) # leaves the outer `try` before it pops the inner exception
        try
            try
                t(a)
            catch
                return t(a) + b
            end
            t(1)
        finally
            t(:out)
        end
    end,
    function catchloop(a, b) # the handler is a loop
        n = 0
        try
            n = a
            t(3a)
            error()
        catch
            @label again
            n += 1
            t(n)
            n < b && @goto again
        end
        n
    end,
    function nested(a, b)
        try
            t(a)
        catch
            try
                t(b)
            catch
                try
                    t(1)
                finally
                    t(caught())
                end
            end
            t(2)
        end
        t(caught())
    end,
    function leavesloopandtry(a, b) # what follows the loop is not in the `try`
        try
            while true
                t(1) >= a && @goto out
                t(2) == b && @goto out
                a -= 1
            end
        catch
            return t(:caught)
        end
        @label out
        t(b) == 0 && t(:zero)
        t(:out)
    end,
    function leavestryandloop(a, b)
        while t(true)
            try
                t(1) >= a && @goto out
                t(2) == b && @goto out
            catch
            end
            a -= 1
        end
        @label out
        t(:out)
    end,
    function leavestryatheader(a, b)
        @label again
        try
            a -= 1
            t(1) >= a && @goto out
            t(2) == b && @goto out
        catch
        end
        @goto again
        @label out
        t(:out)
    end,
    # scopes
    function scope(a, b)
        s = 0
        for i in 1:a
            @with SV => i begin
                s += t(i)
                i == b && break
            end
        end
        t(s)
    end,
    function scopegoto(a, b) # pops the exception before it leaves the scope
        @label top
        try
            t(a)
        catch
            a += 1
            @with SV => a begin
                t(a)
                a < b && @goto top
            end
        end
        t(a)
    end,
    function behindboth(a, b) # `x` is made in one loop and used behind another one that stands behind the first
        n = 0
        while true
            x = t(n)
            n += 1
            n > b || continue
            while true
                n += 1
                t(:n)
                n > 6 && break
            end
            t(n)
            return x
        end
    end,
    function scopeoperand(a, b) # what the operand assigns is seen by the handler around it
        x = 1
        try
            x = 2
            @with SV => (x = 3; t(x)) begin
                t(SV[]); x = 4; t(5)
            end
        catch
            return (:h, x, SV[])
        end
        (x, SV[])
    end,
    function returnfromhandler(a, b)::Int # `convert` runs when the outer `try` is left, but the inner handler is not
        try
            try
                t(b) == 2 || t(:c)
                a = missing + 1
                throw(Boom(-1))
            catch
                return Late(a)
            end
        catch
            t(:outer)
            return 100
        end
    end,
]

@testset "$f" for f in FUNCTIONS
    irs = [fromlowered(f), frominferred(f, (Int, Int)), frominferred(f, (Int, Int); unified=true), fromoptimized(f, (Int, Int))]
    compiled = map(compile, irs)
    right = interpreted(f)
    for a in (1, 2, 5), b in (0, 2, 4)
        n = length(throwing(() -> outcome(() -> right(a, b)), 0).events)
        for throwat in 0:min(n, 12) + 1
            expected = throwing(() -> outcome(() -> right(a, b)), throwat)
            for ir in irs
                @test difference(expected, throwing(() -> interpret(ir, Any[f, a, b]), throwat)) === nothing
            end
            for g in compiled
                @test difference(expected, throwing(() -> outcome(() -> g(a, b)), throwat)) === nothing
            end
        end
    end
end

@testset "code behind a loop does not stand inside of it" begin
    for f in FUNCTIONS
        nameof(f) in (:leavesloopandtry, :leavestryandloop, :leavestryatheader) || continue
        b = fromlowered(f).body
        out = findlast(i -> any(x -> isliteral(x) && literal(b, x) === :out, operands(b, i)), 1:nrows(b))
        @test regionof(b, out) == 1
    end
end

###############
# random jumps
###############

"Code with variables whose jumps go anywhere. Each block has one event at its start."
function randomcode(rng, nblocks::Int, nslots::Int)
    code = Any[]
    starts = Int[]
    jumps = Int[]
    add!(x) = (push!(code, x); SSAValue(length(code)))
    slot() = SlotNumber(rand(rng, 2:nslots+1))
    for b in 1:nblocks
        push!(starts, length(code) + 1)
        x = add!(Expr(:call, GlobalRef(@__MODULE__, :visit), b))
        for _ in 1:rand(rng, 0:3)
            y = rand(rng, 1:6)
            if y <= 2
                add!(Expr(:(=), slot(), Expr(:call, GlobalRef(Core, :tuple), b, rand(rng, 1:9))))
            elseif y == 3
                add!(Expr(:(=), slot(), slot()))
            elseif y == 4
                add!(NewvarNode(slot()))
            elseif y == 5
                add!(Expr(:call, GlobalRef(@__MODULE__, :t), add!(Expr(:isdefined, slot()))))
            else
                add!(Expr(:call, GlobalRef(@__MODULE__, :t), slot()))
            end
        end
        z = rand(rng, 1:10)
        if z == 1 || b == nblocks
            add!(ReturnNode(x))
        elseif z <= 4
            push!(jumps, length(code) + 1)
            add!(GotoNode(rand(rng, 1:nblocks)))
        elseif z <= 9
            push!(jumps, length(code) + 1)
            add!(GotoIfNot(x, rand(rng, 1:nblocks)))
        end
    end
    for i in jumps
        x = code[i]
        code[i] = x isa GotoNode ? GotoNode(starts[x.label]) : GotoIfNot(x.cond, starts[x.dest])
    end
    return code
end
"The event of a block. It decides where to go, and ends the run after a while."
@noinline function visit(b::Int)
    t(b)
    COUNT[] > 60 && throw(Boom(0))
    return isodd(hash((b, COUNT[], SEED[])))
end
const SEED = Ref(0)

"What `code` does, statement by statement."
function rungoto(code::Vector{Any}, nslots::Int)
    slots = Any[Undefined() for _ in 1:nslots+1]
    vals = Vector{Any}(undef, length(code))
    function val(@nospecialize x)
        x isa SSAValue && return vals[x.id]
        x isa GlobalRef && return getglobal(x.mod, x.name)
        x isa PiNode && return val(x.val)
        x isa SlotNumber || return x
        slots[x.id] === Undefined() && throw(UndefVarError(Symbol(:x, x.id), :local))
        return slots[x.id]
    end
    call(x) = x.head === :isdefined ? slots[x.args[1].id] !== Undefined() : Base.invokelatest(map(val, x.args)...)
    pc = 1
    while true
        x = code[pc]
        if x isa ReturnNode
            return val(x.val)
        elseif x isa GotoNode
            pc = x.label
            continue
        elseif x isa GotoIfNot
            pc = val(x.cond) ? pc + 1 : x.dest
            continue
        elseif x isa NewvarNode
            slots[x.slot.id] = Undefined()
        elseif x.head === :(=)
            slots[x.args[1].id] = x.args[2] isa Expr ? call(x.args[2]) : val(x.args[2])
        else
            vals[pc] = call(x)
        end
        pc += 1
    end
end

"A `CodeInfo` with these statements."
function codeinfo(code::Vector{Any}, nslots::Int=0; types=nothing)
    src = copy(lowered(only(methods(() -> 1))))
    src.code = code
    src.ssavaluetypes = types === nothing ? length(code) : types
    src.ssaflags = zeros(UInt32, length(code))
    src.slotnames = Symbol[Symbol(:x, i) for i in 1:nslots+1]
    src.slotflags = zeros(UInt8, nslots + 1)
    return src
end

@testset "random jumps" begin
    rng = Xoshiro(1)
    loops = 0
    for n in 1:400
        nslots = rand(rng, 1:4)
        code = randomcode(rng, rand(rng, 2:12), nslots)
        ir = verified(import_slots(codeinfo(code, nslots), Any[Any], Core.svec()))
        loops += any(i -> kind(ir.body, i) === K_ANYLOOP && length(regions(ir.body, i)) > 1, 1:nrows(ir.body))
        for seed in 1:4
            SEED[] = seed
            @test difference(throwing(() -> outcome(() -> rungoto(code, nslots)), 0),
                throwing(() -> interpret(ir, Any[nothing]), 0)) === nothing
        end
    end
    @test loops > 30 # with several headers
end

callhere(f, args...) = Expr(:call, GlobalRef(@__MODULE__, f), args...)
@testset "loops with two headers" begin
    x, v = SSAValue, SlotNumber(2)
    for code in (
        # one header is behind a `NewvarNode` in the loop
        Any[Expr(:(=), v, 1), callhere(:visit, 1), GotoIfNot(x(2), 6), Expr(:isdefined, v), callhere(:t, x(4)), NewvarNode(v),
            callhere(:visit, 2), GotoIfNot(x(7), 10), GotoNode(4), ReturnNode(1)],
        # behind one in front of the loop
        Any[Expr(:(=), v, 1), callhere(:visit, 1), GotoIfNot(x(2), 5), GotoNode(7), NewvarNode(v), callhere(:visit, 2),
            Expr(:isdefined, v), callhere(:t, x(7)), callhere(:t, v), callhere(:visit, 3), GotoIfNot(x(10), 6), ReturnNode(1)],
        # the loop stands where another one is left, and what follows it uses a value from there
        Any[callhere(:t, 1), callhere(:visit, 1), GotoIfNot(x(2), 8), callhere(:t, 4), callhere(:visit, 2), GotoIfNot(x(5), 4),
            ReturnNode(x(1)), callhere(:visit, 3), GotoIfNot(x(8), 5), GotoNode(1)],
        # the same with the value inside of an operand
        Any[callhere(:t, 1), callhere(:visit, 1), GotoIfNot(x(2), 9), callhere(:t, 4), callhere(:visit, 2), GotoIfNot(x(5), 4),
            callhere(:t, PiNode(x(1), Any)), ReturnNode(x(7)), callhere(:visit, 3), GotoIfNot(x(9), 5), GotoNode(1)],
    )
        ir = verified(import_slots(codeinfo(code, 1), Any[Any], Core.svec()))
        @test any(i -> kind(ir.body, i) === K_ANYLOOP && length(regions(ir.body, i)) > 1, 1:nrows(ir.body))
        for seed in 1:20
            SEED[] = seed
            @test difference(throwing(() -> outcome(() -> rungoto(code, 1)), 0),
                throwing(() -> interpret(ir, Any[nothing]), 0)) === nothing
        end
    end
end

###########
# details
###########

const ANY = Any
callof(f, args...) = Expr(:call, GlobalRef(Core, f), args...)
ssa(code::Vector{Any}, argtypes=Any[Any, Any]; types=Any[Any for _ in code]) =
    verified(import_ssa(codeinfo(code, length(argtypes) - 1; types), argtypes, nothing))
row(ir::IR, k::Kind) = findfirst(i -> kind(ir.body, i) === k, 1:nrows(ir.body))
"Code with the variables `_2` and up, and the function as the only argument."
withslots(code::Vector{Any}, nslots::Int=1) = import_slots(codeinfo(code, nslots), Any[Any], Core.svec())
refused(code::Vector{Any}) = @test_throws ImportError withslots(code)
end_() = ReturnNode(nothing)

@testset "without control flow, the general way gives the same" begin
    n = 0
    for f in (sin, push!, getindex, iterate, convert), m in methods(f)
        src = lowered(m)
        any(x -> x isa GotoNode || x isa GotoIfNot || x isa EnterNode, src.code) && continue
        src.code[end] isa ReturnNode || continue
        longer = copy(src)
        push!(longer.code, GotoNode(1)) # nothing gets there
        push!(longer.ssaflags, 0)
        args = anyargs(m.nargs)
        @test difference(import_slots(src, args, Core.svec()), import_slots(longer, args, Core.svec())) === nothing
        n += 1
    end
    @test n > 100
end

@testset "flags" begin
    @test UnifiedIR.FLAG_NOTHROW == Compiler.IR_FLAG_NOTHROW
    @test UnifiedIR.FLAGS_VALUE == Compiler.IR_FLAG_CONSISTENT | Compiler.IR_FLAG_EFFECT_FREE |
        Compiler.IR_FLAG_NOTHROW | Compiler.IR_FLAG_TERMINATES | Compiler.IR_FLAG_NOUB
end

@testset "what is kept" begin
    f(x::Vector{T}) where {T} = (y = @inbounds x[1]; y isa T ? sizeof(T) : 0)
    match = Base._which(Tuple{typeof(f),Vector{Int}})
    src = only(code_typed(f, (Vector{Int},)))[1]
    ir = Compiler.import_ssa(src, Compiler.specialize_method(match))
    @test ir.debuginfo === src.debuginfo
    @test ir.edges === src.edges
    @test ir.valid_worlds == Compiler.WorldRange(src.min_world, src.max_world)
    @test ir.sptypes[1].typ == Core.Const(Int)
    @test ir.type[2] == Vector{Int}
    # a location is the number of the statement, and types and flags are those of the statement
    for i in 3:nrows(ir.body)
        s = UnifiedIR.location(ir.body, i)[1]
        kind(ir.body, i) in (K_CALL, K_INVOKE, K_NEW, K_RETURN) || continue
        @test ir.type[i] === src.ssavaluetypes[s] && ir.flag[i] === src.ssaflags[s]
    end
    # call info and metadata of an `IRCode`
    code = Compiler.inflate_ir(src, Compiler.specialize_method(match))
    info = Compiler.MethodResultPure()
    fill!(code.stmts.info, info)
    push!(code.meta, Expr(:meta, :inline))
    new = Compiler.import_ircode(code)
    @test length(new.info) == nrows(new.body)
    @test all(i -> !(kind(new.body, i) in (K_CALL, K_INVOKE, K_NEW)) || new.info[i] === info, 1:nrows(new.body))
    @test new.meta == Expr[Expr(:meta, :inline)]
    @test new.debuginfo === code.debuginfo
end

@testset "what inference found out" begin
    # A variable has a narrower type in one arm.
    ir = frominferred(x -> x isa Int ? (x, 1) : nothing, (Union{Int,Nothing},))
    @test rowtype(ir, row(ir, K_REFINE)) === Int
    @test operand(ir.body, row(ir, K_REFINE), 1) === rowval(2)
    # Nothing follows a call that does not return.
    src = codeinfo(Any[GotoIfNot(SlotNumber(1), 3), callof(:throw, 1), end_()], 1; types=Any[Any, Union{}, Any])
    @test nkind(verified(import_slots(src, Any[Any], Core.svec())), K_UNREACHABLE) == 1
    # Nothing in the body throws, and only a `Const` in the place of its statements says that control does not get to the handler.
    src = only(code_typed(x -> (try; y = x + 1; catch; y = 2; end; y), (Int,); optimize=false))[1]
    @test count(x -> x isa EnterNode, src.code) == 1 && any(x -> x isa Core.Const, src.code)
    @test nkind(verified(import_slots(src, Any[Any, Int], Core.svec())), K_TRY) == 0
    # Static parameters: a constant, a defined one, and one that need not be defined.
    q(type, undef) = Compiler.VarState(type, 0, undef)
    code = Any[callof(:tuple, (Expr(:static_parameter, k) for k in 1:3)...), ReturnNode(SSAValue(1))]
    ir = verified(import_ssa(codeinfo(code; types=Any[Any, Any]), Any[Any], [q(Core.Const(Int), false), q(DataType, false), q(DataType, true)]))
    x, y, z = operands(ir.body, row(ir, K_CALL))[2:4]
    @test literal(ir.body, x) === Int
    @test rowtype(ir, rowof(y)) === rowtype(ir, rowof(z)) === DataType
    @test rowflag(ir, rowof(y)) & UnifiedIR.FLAG_NOTHROW != 0 && rowflag(ir, rowof(z)) & UnifiedIR.FLAG_NOTHROW == 0
    # A phi node of one edge can have a narrower type than its value. That is no promise, so it is still a join, and no `refine`.
    x = SSAValue
    phis(vals, types) = (code = Any[callof(:identity, Argument(2)), GotoNode(3), (PhiNode(Int32[2], Any[y]) for y in vals)..., callof(:tuple, x.(3:2+length(vals))...),
        ReturnNode(x(3+length(vals)))]; verified(import_ssa(codeinfo(code; types=Any[Any, Any, types..., Any, Any]), Any[Any, Any], Core.svec())))
    ir = phis(Any[x(1), x(1), 5, Argument(2)], Any[Int, Any, Integer, String])
    @test nkind(ir, K_REFINE) == 0 && nkind(ir, K_BLOCK) == 1
    os = outs(ir.body, row(ir, K_BLOCK))
    @test rowtype.((ir,), os) == [Int, String]
    @test operands(ir.body, row(ir, K_EXIT)) == [rowval(3), rowval(2)]
    xs = operands(ir.body, last(findall(i -> kind(ir.body, i) === K_CALL, 1:nrows(ir.body))))
    @test [xs[2], xs[3], xs[5]] == [rowval(os[1]), rowval(3), rowval(os[2])] && literal(ir.body, xs[4]) == 5
    @test nkind(phis(Any[x(1), 5], Any[Any, Integer]), K_BLOCK) == 0
    # The export makes such a phi node, so that nothing is lost on the way through the stored code.
    code = Compiler.export_ircode(ir).stmts
    @test count(x -> x isa PhiNode && length(x.edges) == 1, code.stmt) == 2 && !any(x -> x isa PiNode, code.stmt)
    @test [code.type[i] for i in 1:length(code) if code.stmt[i] isa PhiNode] == [Int, String]
end

struct Pair2
    a::Int
    b::Int
end
@noinline maybepair(i)::Union{Nothing,Pair2} = i > 100 ? nothing : Pair2(i, 1)
"Only a `Pair2` leaves the loop, and what inference knows of `m` there has to get to the read of its field."
firstpair(i) = (while true; m = maybepair(i); if m === nothing; i -= 200; else; return m.a; end; end)
"The same with two ways out of the loop."
firstpair2(i) = (local m; while true; m = maybepair(i); if m === nothing; i -= 200; else; i > 50 && break; i < 7 && break; end; i += 1; end; m.a + i)
@testset "a variable that inference has narrowed" begin
    # Always the same value leaves the loop, so the `out` row has its type, and what is known behind the loop is a promise.
    for f in (firstpair, firstpair2)
        ir = frominferred(f, (Int,))
        o = only(i for i in 1:nrows(ir.body) if kind(ir.body, i) === K_REFINE && rowtype(ir, i) === Pair2 &&
            kind(ir.body, rowof(operand(ir.body, i, 1))) === K_OUT)
        @test rowtype(ir, rowof(operand(ir.body, o, 1))) === Union{Nothing,Pair2}
        @test f(150) == run(ir, f, 150) && f(3) == run(ir, f, 3)
    end
end

@testset "the type of a phi node is no promise" begin
    # `%8` is a `String` where it is used, and `%6` says where. If `_2` is true, `%8` is 1, and the result still 7.
    x = SSAValue
    code = Any[GotoIfNot(Argument(2), 3), GotoNode(5), callof(:getfield, Argument(4), 1), GotoNode(5), PhiNode(Int32[2, 4], Any[1, x(3)]),
        PhiNode(Int32[2, 4], Any[false, true]), GotoIfNot(Argument(3), 13), PhiNode(Int32[7], Any[x(5)]), GotoIfNot(x(6), 12),
        callof(:sizeof, x(8)), ReturnNode(x(10)), ReturnNode(7), ReturnNode(0)]
    src = codeinfo(code, 3; types=Any[Any, Any, String, Any, Union{Int,String}, Bool, Any, String, Any, Int, Any, Any, Any])
    fill!(src.ssaflags, UnifiedIR.FLAGS_VALUE)
    f(a, b, c) = 0
    mi = Base.method_instance(f, (Bool, Bool, Base.RefValue{String}))
    argtypes = Any[Core.Const(f), Bool, Bool, Base.RefValue{String}]
    function result(ir)
        interp = Compiler.NativeInterpreter()
        state = Compiler.IRInterpretationState(interp, Compiler.SpecInfo(src), ir, mi, Any[argtypes[1], Core.Const(true), argtypes[3:4]...],
            UInt(1), typemax(UInt))
        return Compiler.ir_abstract_constant_propagation(interp, state)[1]
    end
    before() = Compiler.inflate_ir(src, copy(argtypes)) # `result` changes them
    @test result(before()) === Int
    @test result(Compiler.export_ircode(verified(Compiler.import_ircode(before())))) === Int
end

"The import of `code` with the arguments `_2` and `_3`, which are `Int`s and variables, after inference."
function inferredcode(code::Vector{Any})
    f(a, x) = a
    src = codeinfo(code, 2)
    src.nargs = 3
    src.debuginfo = Core.DebugInfo(:none) # it must fit the code
    ccall(:jl_method_set_source, Cvoid, (Any, Any), only(methods(f)), src)
    return frominferred(f, (Int, Int))
end
@testset "the type of a variable in the middle of a block" begin
    # Inference knows what `x` is where the handler starts, and what it can be anywhere. Behind the
    # `pop_exception` the handler has given it another type.
    x, v = SSAValue, SlotNumber(3)
    ir = inferredcode(Any[Expr(:(=), v, 1), EnterNode(5), callhere(:t, v), GotoNode(3), callhere(:string, SlotNumber(2)),
        Expr(:(=), v, x(5)), Expr(:pop_exception, x(2)), callhere(:t, v), ReturnNode(v)])
    @test rowtype(ir, row(ir, K_OUT)) === Union{Int,String}
end

# Operands stand together, but those that are loads or calls make rows with operands of their own.
global LOADED::Any = 7
@testset "operands that are rows" begin
    x, g, call = SSAValue, GlobalRef(@__MODULE__, :LOADED), callof(:tuple, 7)
    phis = Any[GotoIfNot(Argument(2), 3), GotoNode(3), PhiNode(Int32[1, 2], Any[1, 2]), PhiNode(Int32[1, 2], Any[call, 3]),
        PhiNode(Int32[1, 2], Any[4, call]), callof(:tuple, x(3), x(4), x(5)), ReturnNode(x(6))]
    @test run(ssa(phis), nothing, true) == (2, 3, (7,)) && run(ssa(phis), nothing, false) == (1, (7,), 4)
    try_ = Any[UpsilonNode(1), UpsilonNode(call), UpsilonNode(3), EnterNode(7), Expr(:call, t, 1), ReturnNode(0),
        PhiCNode(Any[x(1)]), PhiCNode(Any[x(2)]), PhiCNode(Any[x(3)]), Expr(:pop_exception, x(4)),
        callof(:tuple, x(7), x(8), x(9)), ReturnNode(x(11))]
    @test throwing(() -> run(ssa(try_), nothing, 1), 1) == (1, (7,), 3)
    given(ir, i) = map(operands(ir.body, i)) do y
        isliteral(y) ? literal(ir.body, y) : y === rowval(1) ? :function : kind(ir.body, rowof(y))
    end
    foreign(f, args...) = Expr(:foreigncall, f, Any, Core.svec((Any for _ in args)...), 0, QuoteNode(:ccall), args...)
    for (expr, k, xs) in ((foreign(QuoteNode(:f), 1, g), K_FOREIGNCALL, [:f, 1, K_GETGLOBAL]),
            (foreign(call, 1, g), K_FOREIGNCALL, [K_CALL, 1, K_GETGLOBAL]),
            (Expr(:method, SlotNumber(1), call, call), K_EXPR, [:function, K_CALL, K_CALL]),
            (Expr(:method, HOLE, SlotNumber(1), 3), K_EXPR, [HOLE, :function])) # this one is a constant
        ir = verified(withslots(Any[expr, end_()]))
        @test given(ir, row(ir, k)) == xs
    end
end

@testset "many variables" begin
    # More than fit into one or two words, all of them needed in and behind a loop.
    n = 150
    v(k) = SlotNumber(k + 1)
    code = Any[Expr(:(=), v(k), k) for k in 1:n]
    append!(code, Any[Expr(:(=), v(k), callof(:tuple, v(k))) for k in 1:n]) # the loop, statement `n + 1`
    push!(code, Expr(:call, GlobalRef(@__MODULE__, :visit), 1), GotoIfNot(SSAValue(2n + 1), n + 1),
        callof(:tuple, (v(k) for k in 1:n)...), ReturnNode(SSAValue(2n + 3)))
    ir = verified(withslots(code, n))
    SEED[] = 1
    @test isequal(throwing(() -> run(ir, nothing), 0), throwing(() -> rungoto(code, n), 0))
end

@testset "what a trace says of the variables" begin
    # A block starts at the `EnterNode`. The body needs `x` and `z`, and the handler `y`.
    f(x) = (y = t(x); z = t(y); try; t(z); catch; return y; end; x)
    src = lowered(only(methods(f)))
    trace = UnifiedIR.Trace(length(src.code))
    verified(import_slots(src, anyargs(2), Core.svec(), trace))
    enter = findfirst(x -> x isa EnterNode, src.code)
    @test sort!([src.slotnames[e.slot] for e in trace.entries if e.stmt == enter]) == [:x, :y, :z]
end

@testset "nothing is left from the import before" begin
    x, v = SSAValue, SlotNumber(2)
    # a variable without a value, after many literals
    never() = verified(withslots(Any[Expr(:isdefined, v), v, ReturnNode(x(2))]))
    many() = withslots(Any[(callof(:tuple, i, i + 1) for i in 1:20)..., v, ReturnNode(x(21))])
    # a variable that is read first in the loop where the other code assigned its own last
    short() = inferredcode(Any[nothing, callhere(:visit, v), GotoIfNot(x(2), 2), Expr(:(=), v, 5), ReturnNode(v)])
    long() = inferredcode(Any[nothing, callhere(:t, v), callhere(:t, x(2)), callhere(:string, x(3)), Expr(:(=), v, x(4)), GotoNode(2)])
    for (f, before) in ((never, many), (short, long))
        UnifiedIR.takeimport() # the next one is new
        text = first(exact_text(f()))
        before()
        @test first(exact_text(f())) == text
    end
end

@testset "what nobody needs" begin
    ncalls(ir) = nkind(ir, K_CALL) + nkind(ir, K_INVOKE)
    branches(x) = x > 0 ? string(x) : ""
    # a call whose value is not used, and the calls that only it uses
    f(v::Vector{Int}) = (n = length(v); m = max(n, 3); u = m + 1; n)
    ir = frominferred(f, (Vector{Int},))
    @test ncalls(ir) == 1
    # a call whose value is known
    ir = frominferred(v -> first(eachindex(v)), (Vector{Int},))
    @test ncalls(ir) == 0
    @test literal(ir.body, operand(ir.body, row(ir, K_RETURN), 1)) === 1
    # what may throw or has an effect stays
    @test ncalls(frominferred(x -> (branches(x); nothing), (Any,))) == 1
    @test ncalls(frominferred(r -> (r[] = 1; 2), (Base.RefValue{Int},))) == 1
    @test ncalls(frominferred(x -> (sqrt(x); 1), (Float64,))) == 1
    # also what a loop needs in a later round
    ir = frominferred(n -> (a = b = 0; while n > 0; a, b, n = b, n, n - 1; end; a), (Int,))
    @test length(outs(ir.body, row(ir, K_ANYLOOP))) >= 1
    @test compile(ir)(3) == 2
end

@testset "a handler receives whether a variable is defined only if that is in question" begin
    ir = fromlowered(a -> (x = a; try; x = t(1); t(2); catch; end; x))
    @test noperands(ir.body, row(ir, K_TRY)) == 2 # the scope and `x`
    ir = fromlowered(a -> (local x; try; x = t(1); t(2); catch; end; x))
    @test noperands(ir.body, row(ir, K_TRY)) == 3
    # Inference can say that it is not.
    early(x) = (local y; try; t(x); y = 1; catch; end; @isdefined(y))
    late(x) = (local y; try; t(0); y = 1; t(x); catch; end; @isdefined(y))
    for (f, n, results) in ((early, 1, (true, false, true)), (late, 3, (true, false, true)))
        ir = frominferred(f, (Int,))
        @test noperands(ir.body, row(ir, K_TRY)) == n
        g = compile(ir)
        for k in 0:2
            @test throwing(() -> run(ir, f, 1), k) == throwing(() -> g(1), k) == results[k+1]
        end
    end
end

@testset "a `return` alone does not go behind the `try` that it leaves" begin
    ir = fromlowered(x -> try; x(); return nothing; catch; return 2; end)
    @test regionof(ir.body, row(ir, K_RETURN)) in regions(ir.body, row(ir, K_TRY))
    # If it reads something first, that can throw, and the handler must not catch it.
    for x in (GlobalRef(@__MODULE__, :nosuchglobal), SlotNumber(2), callof(:throw, UndefVarError(:x)))
        ir = verified(withslots(Any[EnterNode(5), callhere(:t, 1), Expr(:leave, SSAValue(1)), ReturnNode(x),
            Expr(:pop_exception, SSAValue(1)), ReturnNode(0)]))
        @test_throws UndefVarError throwing(() -> run(ir, nothing), 0)
        @test throwing(() -> run(ir, nothing), 1) == 0
    end
end

"The `loopinfo` rows of `ir`, and what `mark` calls are in the same region: `:inner` or `:outer`."
function markedloops(ir::IR)
    b = ir.body
    return Any[Any[literal(b, operand(b, j, 2)) for j in regionrows(b, UnifiedIR.regions(b, UnifiedIR.innermostloop(b, regionof(b, i)))[1])
                   if kind(b, j) === K_CALL && noperands(b, j) == 2 && isliteral(operand(b, j, 2))]
               for i in 1:nrows(b) if kind(b, i) === K_LOOPINFO]
end
const LOOPINFO = Expr(:loopinfo, Symbol("julia.simdloop"), nothing)
@testset "loopinfo" begin
    fs = @eval Any[
        # The marked loop is the innermost one around the mark in the text, and it has to be a loop here too.
        function never_back(x) # both start at the same statement
            @label outer
            @label inner
            x(1)
            $LOOPINFO
            false && @goto inner
            x(2) || return
            @goto outer
        end => Any[],
        function breaks_at_once(x)
            while x(2)
                while true
                    x(1)
                    $LOOPINFO
                    break
                end
            end
        end => Any[],
        function no_loop(x)
            while true
                x(1)
                $LOOPINFO
                break
            end
            while x(2) end
        end => Any[],
        function no_control_flow(x)
            $LOOPINFO
            x(1)
        end => Any[],
        function on_the_way_out(x)
            while true
                x(2)
                while true
                    x(1) && return
                    if x(3)
                        x(4)
                        $LOOPINFO
                        break
                    end
                end
            end
        end => Any[],
        function same_header(x) # one loop here, but only its inner part is marked
            @label outer
            @label inner
            x(1)
            $LOOPINFO
            x(3) && @goto inner
            x(2) || return
            @goto outer
        end => Any[],
        function inside_another(x) # the end of the outer loop stands in the inner one
            @label outer
            x(2)
            @label inner
            x(1) || return
            if x(3)
                x(5)
                @goto outer
            end
            if x(4)
                x(6)
                $LOOPINFO
                @goto outer
            end
            @goto inner
        end => Any[],
        # These are marked.
        function plain(x)
            while x(1)
                $LOOPINFO
            end
        end => Any[1],
        function inner(x)
            while x(2)
                while x(1)
                    $LOOPINFO
                end
            end
        end => Any[1],
        function outer(x)
            while x(1)
                while x(2) end
                $LOOPINFO
            end
        end => Any[1],
        function continues(x)
            for i in x
                x(1)
                i && continue
                $LOOPINFO
            end
        end => Any[1],
        function several_jumps(x)
            @label l
            x(1) && @goto l
            x(3) || return
            $LOOPINFO
            @goto l
        end => Any[1]]
    for (f, loops) in fs
        marked = markedloops(fromlowered(f))
        @test length(marked) == length(loops) && all(k -> loops[k] in marked[k], eachindex(loops))
        # The same if the types are known. (`x` is no function then.)
        marked = markedloops(frominferred(f, (Any,)))
        @test length(marked) == length(loops) && all(k -> loops[k] in marked[k], eachindex(loops))
    end
    # in optimized code a jump leads to a block
    @test nkind(fromoptimized(fs[end-3][1], (Any,)), K_LOOPINFO) == 1
end

@testset "expressions" begin
    x = SSAValue
    call = Expr(:foreigncall, Expr(:tuple, QuoteNode(:getpid)), Cint, Core.svec(Any), 0, QuoteNode(:ccall), Argument(2))
    ir = ssa(Any[call, ReturnNode(x(1))])
    i = row(ir, K_FOREIGNCALL)
    @test operands(ir.body, i) == [rowval(2)] && auxvalue(ir.body, i).args == call.args[1:5]
    call.args[1] = Argument(2) # a pointer
    ir = ssa(Any[call, ReturnNode(x(1))])
    i = row(ir, K_FOREIGNCALL)
    @test operands(ir.body, i) == [rowval(2), rowval(2)] && auxvalue(ir.body, i).args[1] === HOLE
    ir = ssa(Any[Expr(:static_parameter, 2), Expr(:isdefined, Expr(:static_parameter, 1)), Expr(:boundscheck, false),
        Expr(:copyast, QuoteNode(:(a + b))), end_()])
    @test aux(ir.body, row(ir, K_SPARAM)) == 2 && aux(ir.body, row(ir, K_SPARAM_ISDEFINED)) == 1
    @test aux(ir.body, row(ir, K_BOUNDSCHECK)) == BOUNDSCHECK_OFF
    @test literal(ir.body, operand(ir.body, row(ir, K_COPYAST), 1)) == :(a + b)
    @test run(ssa(Any[Expr(:isdefined, Argument(2)), ReturnNode(x(1))]), nothing, 1) === true
    # nested expressions come first
    ir = ssa(Any[callof(:tuple, callof(:tuple, 1, 2), 3), ReturnNode(x(1))])
    @test run(ir, nothing, 1) == ((1, 2), 3)
    ir = ssa(Any[callof(:tuple, PiNode(Argument(2), Int)), ReturnNode(x(1))])
    @test run(ir, nothing, 1) == (1,) && ir.type[row(ir, K_REFINE)] === Int
    ir = ssa(Any[nothing, callof(:tuple, 1), Expr(:method, QuoteNode(:f), PiNode(x(2), Any), 3), end_()])
    @test operands(ir.body, row(ir, K_EXPR)) == [rowval(row(ir, K_REFINE))]
    # what only the interpreter runs
    code = Any[Expr(:method, GlobalRef(Main, :f), SlotNumber(1), Core.svec()), Expr(:global, :y), end_()]
    ir = verified(withslots(code))
    i = row(ir, K_EXPR)
    @test auxvalue(ir.body, i).args[2] === HOLE && operands(ir.body, i) == [rowval(1)]
    @test nkind(ir, K_EXPR) == 2
    # An assignment has the value that is assigned. The one to a global is an effect.
    g = GlobalRef(Main, :somevariable)
    code = Any[Expr(:(=), SlotNumber(2), 5), callof(:tuple, x(1), SlotNumber(2)), ReturnNode(x(2))]
    @test run(verified(withslots(code)), nothing) == (5, 5)
    insert!(code, 3, Expr(:(=), g, 6))
    ir = verified(withslots(code))
    @test auxvalue(ir.body, row(ir, K_SETGLOBAL)) === g
    ir = ssa(Any[Expr(:(=), g, 6), end_()]; types=Any[Int, Nothing])
    @test ir.type[row(ir, K_SETGLOBAL)] === Int
    # Both targets of a branch are the same: it still checks the condition.
    ir = ssa(Any[GotoIfNot(Argument(2), 2), end_()])
    @test run(ir, nothing, true) === nothing
    @test_throws TypeError(:if, Bool, 1) run(ir, nothing, 1)
    @test nkind(ssa(Any[GotoIfNot(Argument(2), 2), end_()], Any[Any, Bool]), K_IF) == 0
    # an exception that was caught by the caller
    @test nkind(ssa(Any[Expr(:the_exception), end_()]), K_EXPR) == 1
end

@testset "phis and upsilons" begin
    x = SSAValue
    # an undefined value on one edge, and a phi with one edge
    code = Any[GotoIfNot(Argument(2), 3), callof(:tuple, 1), PhiNode(Int32[2], Any[x(2)]), GotoIfNot(Argument(2), 6),
        callof(:tuple, x(3), 2), PhiNode(Int32[4, 5], Any[nothing, x(5)]), ReturnNode(x(6))]
    ir = ssa(code)
    @test run(ir, nothing, true) == ((1,), 2) && run(ir, nothing, false) === nothing
    # swapping phis of a loop: all are read before any is set
    code = Any[nothing, PhiNode(Int32[1, 6], Any[1, x(3)]), PhiNode(Int32[1, 6], Any[2, x(2)]),
        PhiNode(Int32[1, 6], Any[0, x(5)]), Expr(:call, GlobalRef(Base, :add_int), x(4), 1),
        GotoIfNot(Expr(:call, GlobalRef(Base, :slt_int), Argument(2), x(5)), 2),
        callof(:tuple, x(2), x(3)), ReturnNode(x(7))]
    ir = ssa(code)
    @test [run(ir, nothing, n) for n in 0:3] == [(1, 2), (2, 1), (1, 2), (2, 1)]
    # the state of a handler, with a value from before the `try`, an undefined one, and one from the body
    code = Any[UpsilonNode(1), UpsilonNode(), EnterNode(9), UpsilonNode(2), Expr(:call, t, 1), UpsilonNode(3),
        Expr(:leave, x(3)), ReturnNode(0), PhiCNode(Any[x(1), x(4)]), PhiCNode(Any[x(2), x(6)]),
        Expr(:pop_exception, x(3)), callof(:tuple, x(9)), ReturnNode(x(12))]
    ir = ssa(code)
    @test nkind(ir, K_STASH) == 2
    @test throwing(() -> run(ir, nothing, 1), 0) == 0
    @test throwing(() -> run(ir, nothing, 1), 1) == (2,)
    # of two values from before the `try`, the last one counts
    code = Any[UpsilonNode(1), UpsilonNode(2), EnterNode(6), Expr(:call, t, 1), ReturnNode(0), PhiCNode(Any[x(1), x(2)]),
        Expr(:pop_exception, x(3)), ReturnNode(x(6))]
    @test throwing(() -> run(ssa(code), nothing, 1), 1) == 2
    # also if it does not stand last
    code = Any[GotoNode(6), UpsilonNode(2), EnterNode(8), Expr(:call, t, 1), ReturnNode(0), UpsilonNode(1), GotoNode(2),
        PhiCNode(Any[x(2), x(6)]), Expr(:pop_exception, x(3)), ReturnNode(x(8))]
    @test throwing(() -> run(ssa(code), nothing, 1), 1) == 2
end

@testset "where a block starts" begin
    # Only the edge of the phi node says that a block starts at 4. There are deleted statements between.
    code = Any[GotoIfNot(Argument(2), 3), ReturnNode(0), nothing, nothing, PhiNode(Int32[3], Any[1]), ReturnNode(SSAValue(5))]
    for k in 0:3
        @test run(ssa(code), nothing, false) == 1 && run(ssa(code), nothing, true) == 0
        insert!(code, 4, nothing)
        code[end] = ReturnNode(SSAValue(length(code) - 1))
    end
    # phi nodes are between, too: a deleted one, one without edges
    for between in (Any[nothing], Any[PhiNode()], Any[nothing, PhiNode(), nothing], Any[PhiNode(Int32[1], Any[5]), nothing])
        code = Any[nothing, between..., PhiNode(Int32[1], Any[12]), ReturnNode(SSAValue(length(between) + 2))]
        @test run(ssa(code), nothing, 1) == 12
    end
    # An edge from further up names a statement in the middle of a block.
    code = Any[nothing, callof(:tuple), nothing, PhiNode(Int32[1], Any[1]), ReturnNode(SSAValue(4))]
    @test interpret(ssa(code), Any[nothing, 1]).kind === :invalid
end

@testset "phis with many edges" begin
    # Edges in any order, some without a value, some not listed. What is not there is undefined.
    rng = Xoshiro(1)
    function steps(n)
        code = Any[]
        for i in 1:n
            push!(code, callof(:(===), Argument(2), i), GotoIfNot(SSAValue(3i - 2), 3i + 1), GotoNode(3n + 2))
        end
        push!(code, ReturnNode(0))
        phis = map(1:3) do k
            edges = Int32[3i for i in shuffle(rng, 1:n) if k != 2 || isodd(i)]
            values = Vector{Any}(undef, length(edges))
            for (j, e) in enumerate(edges)
                k == 3 && isodd(e) || (values[j] = (k, e ÷ 3))
            end
            PhiNode(edges, values)
        end
        append!(code, phis)
        return push!(code, ReturnNode(SSAValue(3n + 1 + mod1(n, 3))))
    end
    for n in (7, 8, 9)
        ir = ssa(steps(n))
        for i in 1:n
            k = mod1(n, 3)
            out = interpret(ir, Any[nothing, i])
            defined = k == 1 || isodd(i) == (k == 2)
            @test defined ? out.value == (k, i) : out.kind === :invalid
        end
        @test run(ir, nothing, 0) == 0
    end
    # There is one entry for each phi and edge, so nothing has to be searched for.
    function entries(src)
        import_ssa(src, Any[Any, Any], nothing)
        return length(UnifiedIR.SPARE_IMPORT.import_.nodes.phivalues)
    end
    small, large = map(n -> codeinfo(steps(n); types=anyargs(3n + 5)), (3, 500))
    entries(small) # so that the compiler, which can use the import too, does not come in between
    @test entries(large) == 3 * 500
    # An edge from code that is not reached has no entry. The import before must not show.
    code = Any[GotoIfNot(Argument(2), 3), GotoNode(5), GotoNode(5), GotoNode(5), PhiNode(Int32[2, 4, 3], Any[1, 9, 2]), ReturnNode(SSAValue(5))]
    ir = ssa(code)
    @test run(ir, nothing, true) == 1 && run(ir, nothing, false) == 2
end

@testset "constants of the compiler" begin
    # The compiler compiles itself. What stands for something in its tables is a constant in its code.
    x = SSAValue
    @testset "$q" for q in Any[UNDEF, columnval(1), UnifiedIR.SEVERAL, NOVALUE, HOLE, UnifiedIR.UNSET, UnifiedIR.FROMBODY, UnifiedIR.VARIES, :name, QuoteNode(1)]
        # Each with its results for `true` and `false`, when no event throws and when the first one does.
        # Not all of these values need a quote in goto form.
        for c in (Base.quoted(q) === q ? (QuoteNode(q), q) : (QuoteNode(q),)), (code, results) in Any[
                Any[ReturnNode(c)] => (q, q, q, q),
                Any[callof(:tuple, c, 1), ReturnNode(x(1))] => ((q, 1), (q, 1), (q, 1), (q, 1)),
                Any[callof(:tuple, callof(:tuple, c)), ReturnNode(x(1))] => (((q,),), ((q,),), ((q,),), ((q,),)),
                Any[Expr(:new, Tuple{typeof(q)}, c), ReturnNode(x(1))] => ((q,), (q,), (q,), (q,)),
                Any[GotoIfNot(Argument(2), 3), GotoNode(3), PhiNode(Int32[1, 2], Any[c, 7]), ReturnNode(x(3))] => (7, q, 7, q),
                Any[UpsilonNode(c), EnterNode(7), Expr(:call, t, 1), UpsilonNode(8), Expr(:leave, x(2)), ReturnNode(c),
                    PhiCNode(Any[x(1), x(4)]), Expr(:pop_exception, x(2)), callof(:tuple, x(7)), ReturnNode(x(9))] => (q, q, (q,), (q,)),
                Any[UpsilonNode(8), EnterNode(7), UpsilonNode(c), Expr(:call, t, 1), Expr(:leave, x(2)), ReturnNode(c),
                    PhiCNode(Any[x(1), x(3)]), Expr(:pop_exception, x(2)), callof(:tuple, x(7)), ReturnNode(x(9))] => (q, q, (q,), (q,)),
                Any[UpsilonNode(8), EnterNode(5), Expr(:call, t, 1), ReturnNode(0), PhiCNode(Any[x(1), x(7)]), callof(:(===), x(5), 8),
                    UpsilonNode(c), GotoIfNot(x(6), 10), GotoNode(5), Expr(:pop_exception, x(2)), ReturnNode(x(5))] => (0, 0, q, q)]
            ir = ssa(code)
            f = compile(ir)
            for (k, (a, throwat)) in enumerate(((true, 0), (false, 0), (true, 1), (false, 1)))
                @test throwing(() -> run(ir, nothing, a), throwat) === results[k]
                @test throwing(() -> f(a), throwat) === results[k]
            end
        end
    end
end

@testset "a variable that is undefined again" begin
    # It has a value before the loop, and none after the first time around.
    code = Any[Expr(:(=), SlotNumber(2), 5), Expr(:isdefined, SlotNumber(2)), GotoIfNot(SSAValue(2), 6),
        NewvarNode(SlotNumber(2)), GotoNode(2), end_()]
    @test interpret(verified(withslots(code)), Any[nothing]; limit=50).kind === :returned
    # Its loop also assigns it, in the block that makes it undefined or in another one.
    x, v = SSAValue, SlotNumber(2)
    for rest in (Any[Expr(:(=), v, 2), NewvarNode(v), GotoIfNot(x(2), 2), ReturnNode(1)],
            Any[NewvarNode(v), GotoIfNot(x(2), 2), Expr(:(=), v, 2), callhere(:visit, 2), GotoIfNot(x(8), 2), ReturnNode(1)])
        code = Any[Expr(:(=), v, 1), callhere(:visit, 1), Expr(:isdefined, v), callhere(:t, x(3)), rest...]
        ir = verified(withslots(code))
        for seed in 1:20
            SEED[] = seed
            @test difference(throwing(() -> outcome(() -> rungoto(code, 1)), 0), throwing(() -> interpret(ir, Any[nothing]), 0)) === nothing
        end
    end
end

# Two headers get to the end of the `GC.@preserve`, which begins in front of their loop.
function preserves(a, b)
    n = 0
    while true
        r = Ref(a)
        n += 1
        GC.@preserve r begin
            isodd(t(n) + r[]) && @goto p
            n < b && continue
            @goto q
            @label p
            n += 1; t(:p)
            n > 9 && @goto out
            @label q
            n += 2; t(:q)
            n > 9 && @goto out
            @goto p
            @label out
            t(r[])
        end
        return n
    end
end
@testset "a token is never merged" begin
    mi = Base.method_instance(preserves, (Int, Int))
    src = only(code_typed(preserves, (Int, Int)))[1]
    irs = [fromlowered(preserves), frominferred(preserves, (Int, Int)), verified(Compiler.import_ssa(src, mi))]
    for ir in irs, (a, b) in ((1, 0), (2, 0), (1, 5), (2, 5))
        expected = throwing(() -> outcome(() -> interpreted(preserves)(a, b)), 0)
        @test difference(expected, throwing(() -> interpret(ir, Any[preserves, a, b]), 0)) === nothing
        g = compile(ir)
        @test difference(expected, throwing(() -> outcome(() -> g(a, b)), 0)) === nothing
    end
end

macro begins(x) esc(Expr(:gc_preserve_begin, x)) end
macro ends(x) esc(Expr(:gc_preserve_end, x)) end
# Tokens meet in these. Julia with assertions cannot compile that.
module TokensMeet
import ..t, ..@begins, ..@ends
branches(a, c) = (if c; x = @begins a; else; x = @begins c; end; t(1); @ends x; 0)
unassigned(a, c) = (if c; x = @begins a; end; t(1); @ends x; 0)
rounds(a, c) = (x = @begins a; for i in 1:2; t(i); @ends x; x = @begins c; end; 0)
oneside(a, c) = (x = @begins a; if c; x = @begins c; end; t(1); @ends x; 0)
otherside(a, c) = (x = @begins a; if c; x = @begins c; else; t(2); end; t(1); @ends x; 0)
asvalue(a, c) = (x = c ? (@begins a) : (@begins c); y = x; t(1); @ends y; t(y); y) # it is `nothing` as a value
inhandler(a, c) = (x = @begins a; try; x = @begins c; t(1); catch; @ends x; end; 0)
function infinally(a, c)
    x = @begins a
    try
        t(1)
        c && return 1
    finally
        @ends x
    end
    return 2
end
end
# How many ends each beginning has
const PRESERVES = Any[
    ((a, c) -> (x = @begins a; t(1); if c; @ends x; return 1; end; t(2); @ends x; 2)) => [2],
    ((a, c) -> (x = @begins a; y = @begins c; t(1); @ends y; t(2); @ends x; GC.@preserve a c (GC.@preserve a t(3); t(4)))) => [1, 1, 1, 1],
    ((a, c) -> (x = @begins a; if c; t(1); end; @ends x; x = @begins c; if c; t(2); end; @ends x; 0)) => [1, 1],
    ((a, c) -> (x = @begins a; y = x; if c; t(1); end; @ends y; 0)) => [1],
    ((a, c) -> (for i in 1:2; x = @begins a; t(i); c && continue; @ends x; end; 0)) => [1],
    function leavesloop(a, c)
        local x
        i = 0
        @label top
        x = @begins a
        i = t(i + 1)
        if i < 3
            @ends x
            @goto top
        end
        t(3)
        @ends x
        return c
    end => [2],
    function leavestry(a, c)
        local x
        try
            x = @begins a
            t(1)
        catch
            return 1
        end
        c && t(2)
        @ends x
        return 2
    end => [1],
    TokensMeet.infinally => [2],
    # Control leaves this loop only behind the assignment
    ((a, c) -> (local x; i = 0; while true; x = @begins a; i = t(i + 1); (c || i > 2) && break; @ends x; end; t(9); @ends x; 0)) => [2],
    # What has no end that names one token, and one that would have to go through the parameter of a loop
    TokensMeet.branches => [0, 0],
    TokensMeet.oneside => [0, 0],
    TokensMeet.otherside => [0, 0],
    TokensMeet.unassigned => [0],
    TokensMeet.asvalue => [0, 0],
    TokensMeet.rounds => [0, 0],
    TokensMeet.inhandler => [0, 0],
    function headersbehindtry(a, c)
        local x
        i = 0
        try
            x = @begins a
            i = t(1)
            i > 1 && @goto out
            c ? (@goto p) : (@goto q)
        catch
            return 1
        end
        @label p
        i = t(i + 1)
        @label q
        i = t(i + 2)
        i < 6 && @goto p
        @label out
        @ends x
        return i
    end => [0]]
@testset "a condition that is always true, or false" begin
    x = SlotNumber(2)
    for (c, value) in (true => 1, false => 2)
        ir = verified(withslots(Any[Expr(:(=), x, 0), GotoIfNot(c, 5), Expr(:(=), x, 1), GotoNode(6), Expr(:(=), x, 2), ReturnNode(x)]))
        @test nkind(ir, K_IF) == 0 && interpret(ir, Any[nothing]).value === value
    end
end

@testset "the ends of `gc_preserve`" begin
    function nends(ir)
        b = ir.body
        token = zeros(Int, nrows(b)) # as in `verify`
        for i in 1:nrows(b)
            kind(b, i) === K_GC_PRESERVE_BEGIN && (token[i] = i)
            kind(b, i) === K_EXIT || continue
            for (x, d) in zip(operands(b, i), outs(b, target(b, i)))
                isrow(x) && (token[d] = token[rowof(x)])
            end
        end
        ends = [token[rowof(operand(b, i, 1))] for i in 1:nrows(b) if kind(b, i) === K_GC_PRESERVE_END]
        code = Compiler.export_codeinfo(ir, like(ir)).code
        @test count(x -> Meta.isexpr(x, :gc_preserve_end) && Meta.isexpr(code[x.args[1].id], :gc_preserve_begin), code) == length(ends)
        return [count(==(i), ends) for i in 1:nrows(b) if kind(b, i) === K_GC_PRESERVE_BEGIN]
    end
    for (f, expected) in PRESERVES
        for ir in (fromlowered(f), frominferred(f, (Vector{Int}, Bool)))
            @test nends(ir) == expected
            for c in (false, true), at in 0:2
                out = throwing(() -> outcome(() -> interpreted(f)([1], c)), at)
                @test difference(out, throwing(() -> interpret(ir, Any[f, [1], c]), at)) === nothing
                g = compile(ir)
                @test difference(out, throwing(() -> outcome(() -> g([1], c)), at)) === nothing
            end
        end
        # Stock's optimizer makes a phi or `PhiCNode` of tokens from some, whose ends are dropped.
        n = nends(fromoptimized(f, (Vector{Int}, Bool)))
        parentmodule(f) === TokensMeet ? (@test length(n) == length(expected)) : (@test n == expected)
    end
    # Only inference knows that this loop is entered.
    entered(a, c) = (local x; for i in 1:2; x = @begins a; t(i); c && break; end; @ends x; 0)
    @test nends(fromlowered(entered)) == [0]
    @test nends(frominferred(entered, (Vector{Int}, Bool))) == [1]
    # The ends of two variables, in turn, behind several assignments
    code = Any[callof(:tuple)]
    for i in 1:4
        push!(code, GotoNode(length(code) + 2), Expr(:(=), SlotNumber(2 + i % 2), Expr(:gc_preserve_begin, 1)))
    end
    for i in 1:6
        push!(code, GotoIfNot(SSAValue(1), length(code) + 3), Expr(:gc_preserve_end, SlotNumber(2 + i % 2)))
    end
    @test nends(verified(withslots(push!(code, end_()), 2))) == [0, 0, 3, 3]
    # The variable need not be assigned.
    @test nends(verified(withslots(Any[GotoIfNot(SlotNumber(1), 3), Expr(:(=), SlotNumber(2), Expr(:gc_preserve_begin, 1)),
        Expr(:gc_preserve_end, SlotNumber(2)), end_()]))) == [0]
end

@testset "a value that is never set" begin
    # It has the type `Union{}`, and is carried out of the handler to a use that control does not reach.
    x = SSAValue
    code = Any[UpsilonNode(), EnterNode(6), Expr(:call, t, 1), Expr(:leave, x(2)), ReturnNode(0), PhiCNode(Any[x(1)]),
        Expr(:pop_exception, x(2)), Expr(:throw_undef_if_not, :v, false), callof(:tuple, x(6)), ReturnNode(x(6))]
    types = Any[Any for _ in code]
    types[6] = Union{}
    ir = ssa(code; types)
    @test throwing(() -> run(ir, nothing, 1), 0) == 0
    @test_throws UndefVarError throwing(() -> run(ir, nothing, 1), 1)
    # A read of a variable that is never assigned throws, even if its statement says that it does not.
    src = codeinfo(Any[SlotNumber(2), ReturnNode(x(1))], 1; types=Any[Any, Any])
    src.ssaflags[1] = UnifiedIR.FLAG_NOTHROW
    @test_throws UndefVarError run(verified(import_slots(src, Any[Any], Core.svec())), nothing)
end

@testset "handlers that end one by one" begin
    x = SSAValue
    # Two handlers in the body of a `try` that is left first. Then one `pop_exception` for each, or one for both.
    for pops in ((x(5), x(2)), (x(2),))
        code = Any[EnterNode(0), EnterNode(5), Expr(:call, t, 1), ReturnNode(1), EnterNode(9), Expr(:call, t, 2),
            callof(:throw, Boom(0)), ReturnNode(), Expr(:leave, x(1)), (Expr(:pop_exception, p) for p in pops)..., Expr(:call, t, 3),
            ReturnNode(3), Expr(:pop_exception, x(1)), ReturnNode(4)]
        code[1] = EnterNode(length(code) - 1)
        ir = ssa(code)
        out = throwing(() -> interpret(ir, Any[nothing, 1]), 1)
        @test out.value == 3
        @test [e[end] for e in out.events] == [0, 1, 0] # the exceptions caught so far
    end
end

@testset "a jump back to a handler" begin
    # Its `UpsilonNode` can stand before a block of its own that an optimizer has put on the edge.
    x = SSAValue
    code = Any[UpsilonNode(1), EnterNode(5), Expr(:call, t, 1), ReturnNode(0), PhiCNode(Any[x(1), x(8)]),
        Expr(:call, GlobalRef(Base, :slt_int), x(5), Argument(2)), Expr(:call, GlobalRef(Base, :add_int), x(5), 1),
        UpsilonNode(x(7)), GotoIfNot(x(6), 11), GotoNode(5), Expr(:pop_exception, x(2)), ReturnNode(x(5))]
    ir = ssa(code)
    @test [throwing(() -> run(ir, nothing, n), 1) for n in 0:3] == [1, 1, 2, 3]
    # But not before a `try` whose handler jumps back: its body can have set it again.
    @test_throws ImportError ssa(Any[UpsilonNode(1), EnterNode(5), Expr(:call, t, 1), ReturnNode(0), PhiCNode(Any[x(1), x(6), x(8)]),
        UpsilonNode(2), EnterNode(11), UpsilonNode(3), Expr(:call, t, x(5)), ReturnNode(x(5)), Expr(:pop_exception, x(7)), GotoNode(5)])
    code[8] = nothing # damaged
    code[5] = PhiCNode(Any[x(1)])
    @test_throws ImportError ssa(code)
end

global UNASSIGNED::Int
global TYPED::Int = 4
@inline writenothing() = (setglobal!(@__MODULE__, :TYPED, nothing); 1)
writeswrong() = try
    writenothing()
catch e
    typeof(e)
end
@testset "globals" begin
    # Lowered code serves all worlds. So only constants of `Core` are operands, those of `Base` are loads.
    code = Any[callof(:tuple, GlobalRef(Base, :pi), GlobalRef(Core, :Int)), ReturnNode(SSAValue(1))]
    ir = verified(withslots(code))
    @test auxvalue(ir.body, row(ir, K_GETGLOBAL)) === GlobalRef(Base, :pi) && nkind(ir, K_GETGLOBAL) == 1
    @test run(ir, nothing) == (pi, Int)
    # What is inferred holds in its worlds only.
    @test nkind(ssa(code), K_GETGLOBAL) == 0
    # A read by a `BindingPartition` can throw, also when a variable gets the value.
    part = Base.lookup_binding_partition(Base.get_world_counter(), GlobalRef(@__MODULE__, :UNASSIGNED))
    for from in (part, GlobalRef(@__MODULE__, :UNASSIGNED))
        ir = verified(withslots(Any[Expr(:(=), SlotNumber(1), from), ReturnNode(1)], 1))
        @test nkind(ir, K_GETGLOBAL) == 1
    end
    # A write that always throws because of its type: the value is read all the same, and the write is there.
    for from in (GlobalRef(Core, :nothing), GlobalRef(Base, :nothing), callof(:identity, nothing)), to in (GlobalRef(@__MODULE__, :LOADED), part)
        write = Expr(:(=), to, from)
        ir = verified(import_ssa(codeinfo(Any[write, end_()]; types=Any[Union{}, Union{}]), Any[Any], Core.svec()))
        @test nkind(ir, K_SETGLOBAL) == 1 && rowtype(ir, row(ir, K_SETGLOBAL)) === Union{}
        @test all(i -> kind(ir.body, i) === K_SETGLOBAL || rowtype(ir, i) !== Union{}, 1:row(ir, K_SETGLOBAL))
        @test any(x -> Meta.isexpr(x, :(=)), Compiler.export_ircode(ir).stmts.stmt)
    end
    @test writeswrong() === TypeError
    # What a name means in the world of the code counts, not what it means now.
    m = Module()
    names() = map((:late, :other)) do name
        src = codeinfo(Any[callof(:tuple, GlobalRef(m, name)), ReturnNode(SSAValue(1))]; types=Any[Any, Any])
        return Compiler.inflate_ir(src, Any[Any])
    end
    import_(ir, world) = verified(Compiler.import_ircode(ir, Any[Any], Any[Any, Any], true, 1, [:x], UnifiedIR.NOTYPES, nothing, world))
    before = Base.get_world_counter()
    Core.eval(m, :(const late = 1; import Base: pi as other))
    after = Base.get_world_counter()
    for (ir, value) in zip(names(), (1, pi))
        @test rowtype(import_(ir, before), 2) === Any
        # `verify_ir` allows such an operand only from a top module
        new = import_(ir, after)
        @test rowtype(new, 2) === Core.Const(value) && rowflag(new, 2) & UnifiedIR.FLAG_NOTHROW != 0
        Compiler.verify_ir(Compiler.export_ircode(new))
    end
    ccall(:jl_set_istopmod, Cvoid, (Any, Bool), m, false)
    for ir in names()
        @test nkind(import_(ir, before), K_GETGLOBAL) == 1
        @test nkind(import_(ir, after), K_GETGLOBAL) == 0
    end
    # The world of inferred code is that of its inference.
    f = Core.eval(m, :(f(x) = x))
    src = codeinfo(Any[callof(:tuple, GlobalRef(m, :later)), ReturnNode(SSAValue(1))], 1)
    src.nargs = 2
    src.debuginfo = Core.DebugInfo(:none) # it must fit the code
    ccall(:jl_method_set_source, Cvoid, (Any, Any), only(methods(f)), src)
    before = Base.get_world_counter()
    Core.eval(m, :(const later = 1))
    @test nkind(Base.invokelatest(frominferred, f, (Int,); world=before), K_GETGLOBAL) == 1
    @test nkind(Base.invokelatest(frominferred, f, (Int,)), K_GETGLOBAL) == 0
end

@testset "damaged" begin
    refused(Any[GotoIfNot(true, 3), nothing, PhiNode(Int32[10^6], Any[1]), end_()])
    refused(Any[GotoIfNot(true, 3), nothing, PhiNode(Int32[-1], Any[1]), end_()])
    refused(Any[Expr(:(=), SlotNumber(2)), end_()])
    refused(Any[Expr(:call), end_()])
    refused(Any[Expr(:foreigncall, 1), end_()])
    refused(Any[Expr(:static_parameter), end_()])
    refused(Any[Expr(:invoke, :f, 1), end_()])
    refused(Any[EnterNode(4), Expr(:leave, SSAValue(7)), end_(), end_()])
    refused(Any[EnterNode(3), end_(), PhiCNode(Any[SSAValue(9)]), end_()])
    refused(Any[callof(:tuple, :a), end_()])                                           # what does the name mean?
    refused(Any[GotoIfNot(true, 3), nothing, Expr(:(=), SlotNumber(2), PhiNode(Int32[1, 2], Any[1, 2])), end_()])
    src = codeinfo(Any[nothing, end_()])
    pop!(src.ssaflags)
    @test_throws ImportError import_slots(src, Any[Any], Core.svec())
end

@testset "refused" begin
    refused(Any[GotoNode(7), end_()])
    refused(Any[GotoIfNot(true, 1)])
    refused(Any[SSAValue(3), end_()])
    refused(Any[SSAValue(2), callof(:tuple), end_()])
    refused(Any[SlotNumber(5), end_()])
    refused(Any[callof(:tuple, Argument(4)), end_()])
    refused(Any[])
    refused(Any[Expr(:pop_exception, SSAValue(2)), EnterNode(4), end_(), end_()])
    refused(Any[EnterNode(4), GotoNode(4), nothing, end_()])                       # a jump into a handler
    refused(Any[GotoIfNot(SlotNumber(1), 4), EnterNode(6), nothing, nothing, end_(), end_()]) # and into a body
    # the next import works
    @test run(fromlowered((a, b) -> (a, b)), nothing, 1, 2) == (1, 2)
end

@testset "the way up a tree" begin
    rng = Xoshiro(1)
    n = 10_000
    f = UnifiedIR.resize!(UnifiedIR.Forest(), n)
    for x in 1:n # with long paths
        UnifiedIR.setparent!(f, x, rand(rng, 1:100) == 1 ? 0 : max(0, x - rand(rng, 1:3)))
    end
    for _ in 1:1000
        x, d = rand(rng, 1:n), rand(rng, 0:20:2000)
        f.depth[x] >= d || continue
        asked = Ref(0)
        found = UnifiedIR.outermost(y -> (asked[] += 1; f.depth[y] >= d), f, x)
        y = x
        while f.parent[y] != 0 && f.depth[f.parent[y]] >= d
            y = Int(f.parent[y])
        end
        @test found == y
        @test asked[] <= 6 * ndigits(n; base=2)
    end
end

@testset "work space" begin
    spare() = UnifiedIR.SPARE_IMPORT.import_
    ssa(Any[end_()])
    @test spare() !== nothing
    n = 200 # few statements, but each edge has an operand for each phi
    code = Any[]
    for i in 1:n
        push!(code, GotoIfNot(Argument(2), i == n ? 2n + 1 : 2i + 1), GotoNode(2n + 1))
    end
    append!(code, Any[PhiNode(Int32[2i], Any[i]) for i in 1:n])
    ssa(push!(code, end_()))
    @test spare() === nothing
end

@testset "deep and long" begin
    # a chain of branches that join
    n = 20_000
    code = Any[]
    for i in 1:n
        push!(code, GotoIfNot(Argument(2), length(code) + 3), Expr(:call, GlobalRef(@__MODULE__, :t), i))
    end
    push!(code, end_())
    ir = ssa(code)
    @test nkind(ir, K_IF) == n
    # nested loops
    n = 5000
    code = Any[nothing for _ in 1:n]
    for i in n:-1:1
        push!(code, GotoIfNot(Argument(2), i))
    end
    push!(code, end_())
    ir = ssa(code)
    @test nkind(ir, K_ANYLOOP) == n
    # each of them left from the innermost one, to code of its own
    code = Any[callof(:tuple, i) for i in 1:n]
    for i in 1:n
        push!(code, GotoIfNot(Argument(2), 3n + 3i - 1))
    end
    for i in n:-1:1
        push!(code, GotoIfNot(Argument(2), i))
    end
    push!(code, end_())
    for i in 1:n
        push!(code, callof(:tuple, i), callof(:tuple, i), end_())
    end
    ir = ssa(code)
    @test nkind(ir, K_ANYLOOP) == n
    # a loop with many headers
    code = Any[]
    for i in 1:n
        push!(code, GotoIfNot(Argument(2), 2n + i))
    end
    append!(code, fill(callof(:tuple), n))
    for i in 1:n
        push!(code, GotoIfNot(Argument(2), n + i))
    end
    push!(code, end_())
    ir = ssa(code)
    @test nkind(ir, K_ANYLOOP) == 1 && nkind(ir, K_CONTINUE) >= 2n
    # code after a loop is not inside of it
    code = Any[]
    for i in 1:n
        push!(code, Expr(:call, GlobalRef(@__MODULE__, :t), i), GotoIfNot(Argument(2), length(code) + 1))
    end
    push!(code, end_())
    ir = ssa(code)
    depth = zeros(Int, nregions(ir.body))
    for r in 2:length(depth)
        depth[r] = depth[parent(ir.body, r)] + 1
    end
    @test nkind(ir, K_ANYLOOP) == n && maximum(depth) <= 3
end

#####################################
# objects that only a handler needs #
#####################################

# Code generation keeps the object of a value that a handler uses directly alive until the function
# returns (JuliaLang/julia#52533), but clears the slot of a `PhiCNode` when the `try` is left. So the
# export gives a handler such a node for an object that nothing else needs, and only then.

@noinline need(@nospecialize x) = Base.donotdelete(x)
@noinline opaque(throws::Bool) = Base.inferencebarrier(throws)::Bool && error()
nphic(ir::IR) = count(x -> x isa PhiCNode, Compiler.export_ircode(ir).stmts.stmt)

@testset "which values a handler gets through a `PhiCNode`" begin
    for (n, f, types) in Any[
            (1, (a, b) -> (x = string(a); try; opaque(b); catch; need(x); end; nothing), (Int, Bool)),
            (1, (x, b) -> (try; opaque(b); catch; need(x); end; nothing), (String, Bool)), # inlined, it is a value of the caller
            (1, (a, b) -> (x = string(a); try; opaque(b); ""; catch; x; end), (Int, Bool)),
            # the other side of a branch does not follow
            (1, (a, b) -> (x = string(a); if b; try; opaque(b); catch; need(x); end; else; need(x); end; nothing), (Int, Bool)),
            # each round has an object of its own
            (1, (a, b) -> (for i in 1:a; x = string(i); try; opaque(b); catch; need(x); end; end; nothing), (Int, Bool)),
            # a handler in a handler, a handler in a body
            (2, (a, b) -> (x = string(a); try; opaque(b); catch; try; opaque(b); catch; need(x); end; end; nothing), (Int, Bool)),
            (1, (a, b) -> (x = string(a); try; try; opaque(b); catch; need(x); end; opaque(b); catch; end; nothing), (Int, Bool)),
            (1, (a, b) -> (x = string(a); try; try; opaque(b); catch; end; opaque(b); catch; need(x); end; nothing), (Int, Bool)),
            (2, (a, b) -> (x = string(a); y = string(b); try; opaque(b); catch; need(x); need(y); need(x); end; nothing), (Int, Bool)),
            # the body does not get to the use that follows
            (1, (a, b) -> (x = string(a); try; opaque(b); return nothing; catch; end; need(x); nothing), (Int, Bool)),
            (2, (a, b) -> (x = string(a); try; opaque(b); return nothing; catch; end; try; opaque(b); catch; need(x); end; nothing), (Int, Bool)),
            (1, (a, b) -> (x = string(a); if a > 1; try; opaque(b); return nothing; catch; need(x); end; need(x); else; need(x); end; nothing), (Int, Bool)),
            # it stays alive anyway: the body uses it, or what follows, or the next round
            (0, (a, b) -> (x = string(a); try; need(x); opaque(b); catch; need(x); end; nothing), (Int, Bool)),
            (0, (a, b) -> (x = string(a); try; opaque(b); catch; need(x); end; need(x); nothing), (Int, Bool)),
            (0, (a, b) -> (x = string(a); for i in 1:a; try; opaque(b); catch; need(x); end; end; nothing), (Int, Bool)),
            (0, (a, b) -> (x = string(a); try; need(x); opaque(b); return nothing; catch; end; need(x); nothing), (Int, Bool)),
            (0, (a, b) -> (x = string(a); if a > 1; try; opaque(b); return nothing; catch; need(x); end; end; need(x); nothing), (Int, Bool)),
            (0, (a, b) -> (x = string(a); try; if b; try; need(x); catch; end; end; opaque(b); catch; need(x); end; nothing), (Int, Bool)),
            # there is no object
            (0, (a, b) -> (x = a + 1; y = b ? a : nothing; try; opaque(b); catch; need((x, y)); end; nothing), (Int, Bool)),
            (0, (a, b) -> (x = "constant"; try; opaque(b); catch; need(x); end; nothing), (Int, Bool))]
        ir = frominferred(f, types)
        before = exact_text(ir)
        @test nphic(ir) == n
        @test exact_text(ir) == before
        args = types[1] === Int ? 3 : "3"
        g = compile(ir)
        @test g(args, true) == f(args, true) && g(args, false) == f(args, false)
        # the way back finds the same state
        again = verified(Compiler.import_ircode(Compiler.export_ircode(ir)))
        @test nphic(again) == n
    end
    # a token stays what it is, also behind an operation that hands it on
    for token in ("%t", "%u")
        ir = parse_ir("""func(%f, %x::String) {
        %t = gc_preserve_begin(%x)
        block ^B {
          exit ^B (%t)
        }
        out %u
        try ^T (undef) {
          %a = call error()::Union{}
          unreachable
        } catch {
          param %e
          gc_preserve_end $token
          return %x
        }
        unreachable
        }""")
        code = Compiler.export_ircode(verified(ir)).stmts.stmt
        start = findfirst(x -> Meta.isexpr(x, :gc_preserve_begin), code)
        @test only(x for x in code if Meta.isexpr(x, :gc_preserve_end)).args[1] === SSAValue(start)
    end
end

@noinline fails(x) = Base.inferencebarrier(true)::Bool && throw(x)
@testset "an exception that only a handler in the handler needs" begin
    for f in Any[
            () -> try; fails(1); catch e; try; fails(2); catch; return e; end; end,
            () -> try; fails(1); catch e; try; fails(2); catch; throw((e, 3)); end; end,
            () -> try; fails(1); catch e; try; fails(2); catch d; try; fails(3); catch; return (d, e); end; end; end,
            () -> (try; fails(1); return 0; catch e; try; fails(2); return 0; catch; end; return e; end)]
        ir = frominferred(f, ())
        expected = outcome(interpreted(f))
        @test difference(expected, interpret(ir, Any[f])) === nothing
        g = compile(ir)
        @test difference(expected, outcome(g)) === nothing
    end
end

mutable struct Object end
@noinline function object(freed::Ref{Bool})
    x = Object()
    finalizer(_ -> (freed[] = true), x)
    return x
end
@noinline function isfreed(freed::Ref{Bool}) # an object that is not needed any more
    GC.gc(true)
    GC.gc(true)
    return freed[]
end
"The handlers name the value of a parameter instead, if that is always the same. A pass does that."
function withoutstate(ir::IR)
    ir = copy(ir)
    b = ir.body
    for T in 1:nrows(b)
        kind(b, T) === K_TRY && length(regions(b, T)) == 2 || continue
        f = feed(b, T)
        for k in 1:f.count
            p = rowval(binder(b, f, k))
            all(g -> g.row == T || g.region != f.region || valuefor(b, g, k) === NOVALUE, feeds(b, T)) || continue
            for i in regionrows(b, f.region), j in 1:noperands(b, i)
                operand(b, i, j) === p && setoperand!(ir, i, j, value(b, f, k))
            end
        end
    end
    return verified(ir)
end
@inline inlinedtry(x, b) = (try; opaque(b); catch; need(x); end; nothing)

@testset "how long the object of a handler lives" begin
    # what each returns: was the object there as long as it was needed, and is it gone then?
    for f in Any[
            (freed, b) -> (x = object(freed); try; opaque(b); catch; need(x); end; (true, isfreed(freed))),
            (freed, b) -> (x = object(freed); try; opaque(b); catch; try; opaque(b); catch; need(x); end; end; (true, isfreed(freed))),
            # a `try` in the body stands between the two that need it
            function (freed, b)
                x = object(freed)
                y = string(b)
                try
                    try
                        opaque(false)
                    catch
                        need(y)
                    end
                    opaque(b)
                catch
                    try
                        opaque(b)
                    catch
                        need(x)
                    end
                end
                (true, isfreed(freed))
            end,
            # it is needed after a collection in the body or in the handler
            function (freed, b)
                x = object(freed)
                early = false
                try
                    early = isfreed(freed)
                    opaque(b)
                catch
                    early |= isfreed(freed)
                    need(x)
                end
                (!early, isfreed(freed))
            end,
            # each round needs its own
            function (freed, b)
                early = false
                gone = true
                for i in 1:2
                    freed[] = false
                    x = object(freed)
                    try
                        early |= isfreed(freed)
                        opaque(b)
                    catch
                        early |= isfreed(freed)
                        need(x)
                    end
                    gone &= isfreed(freed)
                end
                (!early, gone)
            end]
        g = compile(frominferred(f, (Base.RefValue{Bool}, Bool)))
        @test g(Ref(false), false) == (true, true)
        @test g(Ref(false), true) == (true, true)
    end
    # what follows needs it, but only the handler leads there
    f = function (freed, b)
        x = object(freed)
        early = false
        try
            opaque(b)
            @goto out
        catch
            early = isfreed(freed)
        end
        early |= isfreed(freed)
        need(x)
        @label out
        return (!early, isfreed(freed))
    end
    g = compile(frominferred(f, (Base.RefValue{Bool}, Bool)))
    @test g(Ref(false), false) == (true, true)
    @test g(Ref(false), true)[1]
    # the next round and what follows need it, so it lives until the function returns
    for f in Any[
            function (freed, b)
                x = object(freed)
                early = false
                for i in 1:3
                    try
                        opaque(b)
                    catch
                        need(x)
                    end
                    early |= i < 3 && isfreed(freed)
                end
                !early
            end,
            function (freed, b) # the body leaves the loop, so it needs a next round only if it throws
                x = object(freed)
                early = false
                n = 0
                while true
                    n += 1
                    early |= isfreed(freed)
                    try
                        opaque(b && n < 3)
                        break
                    catch
                        need(x)
                    end
                end
                !early
            end,
            function (freed, b)
                x = object(freed)
                try
                    opaque(b)
                catch
                    need(x)
                end
                early = isfreed(freed)
                need(x)
                !early
            end]
        g = compile(frominferred(f, (Base.RefValue{Bool}, Bool)))
        @test g(Ref(false), false) && g(Ref(false), true)
    end
    # the handler hands it on, but it did not run
    f = (freed, b) -> (x = object(freed); y = try; opaque(b); nothing; catch; x; end; need(y); isfreed(freed))
    @test compile(frominferred(f, (Base.RefValue{Bool}, Bool)))(Ref(false), false)
    # optimized code, with the `try` of an inlined function
    f = (freed, b) -> (x = object(freed); inlinedtry(x, b); isfreed(freed))
    ir = fromoptimized(f, (Base.RefValue{Bool}, Bool))
    @test nkind(ir, K_TRY) == 1
    for new in (ir, withoutstate(ir)), code in (new, Compiler.import_ircode(Compiler.export_ircode(new)))
        g = compile(code)
        @test g(Ref(false), false) && g(Ref(false), true)
    end
end
