# This file is a part of Julia. License is MIT: https://julialang.org/license

# What `regions/variables.jl` offers to interpreters of packages: what is known about variables, statements and blocks, and code of their own.
# The same program asks both engines and has to get the same answers.

include("setup.jl")

using Core.IR
using .Compiler: InferenceState, InferenceResult, Future, CallMeta, StmtInfo, ArgInfo, VarTable, StatementState, CodeInstance, MethodInstance

"An interpreter as packages have them. It writes down what it hears about while it infers and when a frame ends."
struct Listener <: Compiler.AbstractInterpreter
    native::Compiler.NativeInterpreter
    owner::Base.RefValue{Int}
    cache::Compiler.InferenceCache
    optimizes::Bool
    calls::Vector{Any}   # frame, statement, row, types of the arguments, result
    undefined::Vector{Any} # frame, name, certainly without a value?
    ended::Vector{Any}
    replaced::IdDict{GlobalRef,Any}
end
struct Heard <: Compiler.CallInfo
    info::Compiler.CallInfo
end
Compiler.nsplit_impl(x::Heard) = Compiler.nsplit(x.info)
Compiler.getsplit_impl(x::Heard, i::Int) = Compiler.getsplit(x.info, i)
Compiler.getresult_impl(x::Heard, i::Int) = Compiler.getresult(x.info, i)
Compiler.add_edges_impl(edges::Vector{Any}, x::Heard) = Compiler.add_edges!(edges, x.info)
function Listener(unified::Bool; optimizes::Bool=false, replaced=IdDict{GlobalRef,Any}())
    native = Compiler.NativeInterpreter(; inf_params=Compiler.InferenceParams(; unified))
    return Listener(native, Ref(0), Compiler.InferenceCache(), optimizes, [], [], [], replaced)
end
Compiler.InferenceParams(x::Listener) = Compiler.InferenceParams(x.native)
Compiler.OptimizationParams(x::Listener) = Compiler.OptimizationParams(x.native)
Compiler.get_inference_world(x::Listener) = Compiler.get_inference_world(x.native)
Compiler.get_inference_cache(x::Listener) = x.cache
Compiler.cache_owner(x::Listener) = x.owner
Compiler.may_optimize(x::Listener) = x.optimizes
Compiler.infers_on_regions(::Listener) = true
Compiler.showsvariables(::Listener) = true

function Compiler.abstract_call_gf_by_type(x::Listener, @nospecialize(f), arginfo::ArgInfo, si::StmtInfo, @nospecialize(atype),
                                           vtypes::Union{VarTable,Nothing}, sv::InferenceState, max::Int)
    ret = @invoke Compiler.abstract_call_gf_by_type(x::Compiler.AbstractInterpreter, f::Any, arginfo::ArgInfo, si::StmtInfo, atype::Any,
                                                    vtypes::Union{VarTable,Nothing}, sv::InferenceState, max::Int)
    return Future{CallMeta}(ret, x, sv) do call, x, sv
        push!(x.calls, (sv, Compiler.source_statement(sv), sv.currpc, atype, Compiler.widenconst(call.rt)))
        call
    end
end
function Compiler.abstract_eval_statement_expr(x::Listener, e::Expr, s::StatementState, sv::InferenceState)
    slot = Compiler.unassigned_variable(sv)
    if slot != 0
        assigned = Compiler.widenslotwrapper(Compiler.abstract_eval_value(x, e.args[2], s, sv))
        assigned === Core.Const(true) || push!(x.undefined, (sv, slot, e.args[1], assigned === Core.Const(false)))
    end
    return @invoke Compiler.abstract_eval_statement_expr(x::Compiler.AbstractInterpreter, e::Expr, s::StatementState, sv::InferenceState)
end
function Compiler.abstract_eval_special_value(x::Listener, @nospecialize(e), s::StatementState, sv::InferenceState)
    if e isa SlotNumber && s.vtypes !== nothing && s.vtypes[e.id].undef
        push!(x.undefined, (sv, e.id, sv.src.slotnames[e.id], s.vtypes[e.id].typ === Union{}))
    end
    return @invoke Compiler.abstract_eval_special_value(x::Compiler.AbstractInterpreter, e::Any, s::StatementState, sv::InferenceState)
end
function Compiler.finishinfer!(sv::InferenceState, x::Listener, cycleid::Int, opt::IdDict{MethodInstance,CodeInstance})
    @invoke Compiler.finishinfer!(sv::InferenceState, x::Compiler.AbstractInterpreter, cycleid::Int, opt::IdDict{MethodInstance,CodeInstance})
    states = Any[Compiler.state_at(sv, b) for b in 1:length(sv.cfg.blocks)]
    push!(x.ended, (sv, copy(sv.src), states, Int[Compiler.source_row(sv, s) for s in 1:length(sv.src.code)]))
    if x.optimizes
        for (s, info) in enumerate(sv.stmt_info)
            info isa Compiler.MethodMatchInfo && Compiler.set_stmt_info!(sv, s, Heard(info))
        end
    end
    return nothing
end
function Compiler.InferenceState(result::InferenceResult, cache_mode::UInt8, x::Listener)
    sv = @invoke Compiler.InferenceState(result::InferenceResult, cache_mode::UInt8, x::Compiler.AbstractInterpreter)
    (sv === nothing || isempty(x.replaced)) && return sv
    src = Compiler.retrieve_code_info(result.linfo, Compiler.get_inference_world(x))
    any(s -> s isa GlobalRef && haskey(x.replaced, s), src.code) || return sv
    replace!(s -> s isa GlobalRef && haskey(x.replaced, s) ? QuoteNode(x.replaced[s]) : s, src.code)
    return Compiler.with_lowered_code(x, sv, src)
end

# (`Base.method_instance` is for types that a call can have: with `Any` or a union it breaks an assertion of the method cache.)
specialization(@nospecialize(f), types...) = only(Base.method_instances(f, types, Base.get_world_counter()))
"Infers `f` and gives the listener, and all that it has about the frame of `f` itself."
function listen(unified::Bool, @nospecialize(f), types...; kws...)
    x = Listener(unified; kws...)
    mi = specialization(f, types...)
    sv = Compiler.typeinf_frame(x, mi, false)
    mine(list) = Any[r[2:end] for r in list if r[1] === sv] # not of other frames for the same function
    @test (sv.regions !== nothing) == unified
    return (; x, mi, sv, src=sv.src, calls=mine(x.calls), undefined=mine(x.undefined), ended=only(mine(x.ended)))
end

@noinline callee(x::Int) = x + 1
@noinline callee(x::String) = length(x)
@noinline callee(x::Nothing) = 0
@noinline callee(x::Float64) = "a"
narrowed(x::Union{Int,Nothing}, y::Bool) = x === nothing ? callee(x) : (y ? callee(x) : 0)
function handler(x::Int)
    v = 1
    try
        v = callee(x)
        v = callee(float(v))
        error()
    catch
        return callee(v)
    end
end
function sometimes(c::Bool, n::Int)
    c && (v = n)
    w = 1
    for i in 1:n
        w += callee(i)
    end
    return v + w
end
noinfo(x::Int) = tuple(x)
function never(c::Bool)
    local v
    c && return 1
    return callee(v) + 1
end
function boxed(c::Bool)
    local v
    f = () -> v
    c && (v = 1)
    return callee(v), f
end
recursive(n::Int) = n < 2 ? n : recursive(n - 1) + callee(n)
small(x::Int) = 2x - 1
function inlined(xs::Vector{Int}, c::Bool)
    s = 0
    for x in xs
        s += c ? small(x) : x
    end
    return s
end
itself(x::Bool) = x
global SIZE::Int = 3
function sized(n::Int)
    s = 0
    for i in 1:n
        s += callee(SIZE)
    end
    return s
end
function unread(x::Int)
    v = callee(x)
    w = v
    return nothing
end
function asserted(@nospecialize(x), c::Bool)
    x::Int
    y = x
    c && (y = callee(y))
    return y
end
const PROGRAMS = Any[(narrowed, Union{Int,Nothing}, Bool), (handler, Int), (sometimes, Bool, Int), (never, Bool), (boxed, Bool), (recursive, Int), (sized, Int), (unread, Int), (asserted, Any, Bool)]

# Where the type of a variable or a statement is a union, the engines may order it in different ways, but `==` holds.
sametype(a, b) = a == b || a isa Type && b isa Type && a <: b <: a
@testset "statements, calls and types of $(p[1])" for p in PROGRAMS
    new, old = (listen(unified, p...) for unified in (true, false))
    @test sprint(show, new.src) == sprint(show, old.src)
    @test Compiler.lowered_source(new.sv).code == Base.uncompressed_ir(new.mi.def).code
    # A pass may remove a statement with these flags, so a jump and the end of a handler must not have them. Of a call regions can know more.
    removable(x) = Bool[Compiler.has_flag(f, Compiler.IR_FLAGS_REMOVABLE) for (f, stmt) in zip(x.src.ssaflags, x.src.code) if !Meta.isexpr(stmt, :call)]
    @test removable(new) == removable(old)
    @test new.src.slotflags == old.src.slotflags
    handlers(x) = (info = x.sv.handler_info; info === nothing ? nothing : info.handler_at)
    @test handlers(new) == handlers(old) && (handlers(new) === nothing) == (p[1] !== handler)
    uses(x) = (table = x.sv.ssavalue_uses; (table.offsets, table.data))
    @test uses(new) == uses(old) && !isempty(uses(new)[2])
    @test new.src.slotnames == old.src.slotnames && all(map(sametype, new.src.slottypes, old.src.slottypes))
    calls(x) = Set{Any}((s, atype, rt) for (s, row, atype, rt) in x.calls)
    last_(x) = Dict{Int,Any}(s => (atype, rt) for (s, row, atype, rt) in x.calls)
    @test isempty(new.calls) == (p[1] === never) && last_(new) == last_(old)
    @test calls(new) ⊆ calls(old) || p[1] === recursive
    for x in (new, old)
        src, states, rows = x.ended
        for (s, (atype, rt)) in last_(x)
            stmt = src.code[s]
            Meta.isexpr(stmt, :(=)) && (stmt = stmt.args[2])
            @test Meta.isexpr(stmt, :call) # the number says which call it is
            @test Compiler.widenconst(Compiler.argextype(stmt.args[1], src, Compiler.VarState[])) == atype.parameters[1]
            @test sametype(Compiler.widenconst(src.ssavaluetypes[s]), rt)
            @test rows[s] == last(row for (t, row, _, _) in x.calls if t == s)
        end
        @test all(s -> rows[s] == 0, (s for s in 1:length(rows) if src.code[s] isa Core.Const || src.code[s] === ReturnNode()))
    end
    # On regions a row is not the number of a statement, so it is a mistake to take it for one.
    @test p[1] === never || any(((s, row, _, _),) -> s != row, new.calls)
    @test all(((s, row, _, _),) -> s == row, old.calls)
end

@testset "what variables are at the start of a block of $(p[1])" for p in PROGRAMS
    new, old = (listen(unified, p...) for unified in (true, false))
    states, others = new.ended[2], old.ended[2]
    @test map(isnothing, states) == map(isnothing, others)
    known = total = 0
    for (a, b) in zip(states, others), slot in eachindex(something(a, ()))
        x, y = a[slot], b[slot]
        total += 1
        # What nobody reads any more is not known: then it is the type of all that is assigned, and may have no value.
        if x.undef == y.undef && sametype(Compiler.widenconst(x.typ), Compiler.widenconst(y.typ))
            known += 1
        else
            @test Compiler.widenconst(y.typ) <: Compiler.widenconst(x.typ) && (x.undef || !y.undef)
        end
    end
    @test 2known >= total
end
@testset "what is known in a branch" begin
    for unified in (true, false)
        states = listen(unified, narrowed, Union{Int,Nothing}, Bool).ended[2]
        types = Any[Compiler.widenconst(s[2].typ) for s in states if s !== nothing]
        @test types[1] == Union{Int,Nothing} && Nothing in types && Int in types
        # the loop makes `w` an `Int` everywhere, and `v` has a value only sometimes
        x = listen(unified, sometimes, Bool, Int)
        v = only(findall(==(:v), x.src.slotnames))
        @test any(s -> s !== nothing && s[v].undef && s[v].typ !== Union{}, x.ended[2])
        # `v` is assigned right before the `try`, with which a block starts
        x = listen(unified, handler, Int)
        v = only(findall(==(:v), x.src.slotnames))
        b = findfirst(b -> x.src.code[first(b.stmts)] isa EnterNode, x.sv.cfg.blocks)
        @test b > 1 && !x.ended[2][b][v].undef && x.ended[2][b][v].typ === Core.Const(1)
    end
end

@testset "variables without a value" begin
    found(unified, f, types...) = (x = listen(unified, f, types...); Set{Any}((x.src.slotnames[slot], name, certain) for (slot, name, certain) in x.undefined))
    for unified in (true, false)
        @test found(unified, sometimes, Bool, Int) == Set{Any}([(:v, :v, false)])
        @test found(unified, never, Bool) == Set{Any}([(:v, :v, true)])
        @test isempty(found(unified, narrowed, Union{Int,Nothing}, Bool))
    end
    # of a variable in a `Core.Box` lowering looks for the content, and reads a variable without a value if there is none
    @test found(true, boxed, Bool) == found(false, boxed, Bool)
end

@testset "code of its own" begin
    size = GlobalRef(@__MODULE__, :SIZE)
    for unified in (true, false), optimizes in (true, false)
        before = Base.uncompressed_ir(only(methods(sized))).code
        x = listen(unified, sized, Int; optimizes, replaced=IdDict{GlobalRef,Any}(size => "abcd"))
        @test any(==((Tuple{typeof(callee),String}, Int)), ((atype, rt) for (_, _, atype, rt) in x.calls))
        @test !any(==(size), x.src.code) && any(==(QuoteNode("abcd")), x.src.code)
        # nobody else gets it: neither the method nor another interpreter
        @test Base.uncompressed_ir(only(methods(sized))).code == before
        y = listen(unified, sized, Int; optimizes)
        @test any(==(size), y.src.code) && !any(((_, _, atype, _),) -> atype === Tuple{typeof(callee),String}, y.calls)
    end
    # what the first frame has found out stays
    x = Listener(true)
    world = x.native.world
    frame(f, types...) = InferenceState(InferenceResult(specialization(f, types...), Compiler.typeinf_lattice(x)), Compiler.CACHE_MODE_NULL, x)
    sv = frame(sized, Int)
    push!(sv.edges, convert(Core.Binding, size))
    Compiler.update_valid_age!(sv, world, Compiler.WorldRange(world, world))
    sv.ipo_effects = Compiler.Effects(sv.ipo_effects; notaskstate=false)
    new, other = Compiler.with_lowered_code(x, sv, Compiler.retrieve_code_info(sv.linfo, world)), frame(sized, Int)
    @test new !== sv && new.edges == sv.edges != other.edges && new.ipo_effects == sv.ipo_effects != other.ipo_effects
    @test Compiler.min_world(new.valid_worlds) == world == Compiler.max_world(new.valid_worlds) && Compiler.min_world(other.valid_worlds) < world
    # a check that the lowered code itself has is about no slot, whatever its name says
    sv = frame(itself, Bool)
    src = Compiler.retrieve_code_info(sv.linfo, world)
    src.code = Any[Expr(:throw_undef_if_not, :x, SlotNumber(2)), ReturnNode(SlotNumber(2))]
    src.ssavaluetypes, src.ssaflags, src.debuginfo = 2, zeros(UInt32, 2), Core.DebugInfo(:none)
    sv = Compiler.with_lowered_code(x, sv, src)
    b = sv.regions.source.ir.body
    @test Compiler.unassigned_variable(sv, only(i for i in 1:nrows(b) if kind(b, i) === K_THROW_UNDEF_IF_NOT)) == 0
end

@testset "`CallInfo` of an interpreter reaches the optimizer" begin
    for unified in (true, false)
        x = Listener(unified; optimizes=true)
        frame = Compiler.typeinf_frame(x, specialization(sometimes, Bool, Int), false)
        opt = Compiler.OptimizationState(frame, x)
        @test any(info -> info isa Heard, opt.stmt_info)
        # so the optimizer has resolved the calls
        ir, rt = Compiler.typeinf_ircode(x, specialization(sometimes, Bool, Int), nothing)
        @test any(s -> Meta.isexpr(s, :invoke), ir.stmts.stmt)
        # and what it has inlined does what the function does
        ir, rt = Compiler.typeinf_ircode(x, specialization(inlined, Vector{Int}, Bool), nothing)
        @test !any(s -> Meta.isexpr(s, (:invoke, :call)) && Compiler.widenconst(Compiler.argextype(s.args[1], ir)) === typeof(small), ir.stmts.stmt)
        ir.argtypes[1] = Tuple{}
        Compiler === Base.Compiler && @test Core.OpaqueClosure(ir)([1, 2, 3], true) === inlined([1, 2, 3], true) === 9
    end
    regions = Listener(true; optimizes=true)
    frame = Compiler.typeinf_frame(regions, specialization(sometimes, Bool, Int), false)
    @test any(i -> Compiler.UnifiedIR.rowinfo(frame.regions.inferred, i) isa Heard, 1:Compiler.UnifiedIR.nrows(frame.regions.inferred.body))
    # also in a frame where no call had one; no other body gets it
    frame, other = (Compiler.typeinf_frame(regions, specialization(noinfo, Int), false) for _ in 1:2)
    @test all(==(Compiler.NoCallInfo()), frame.stmt_info)
    Compiler.set_stmt_info!(frame, findfirst(s -> Meta.isexpr(s, :call), frame.src.code), Heard(Compiler.NoCallInfo()))
    @test count(info -> info isa Heard, frame.regions.inferred.info) == 1
    @test isempty(other.regions.inferred.info) && isempty(UnifiedIR.NOTYPES)
end

@testset "who shows variables" begin
    @test !Compiler.showsvariables(Compiler.NativeInterpreter())
    # the native compiler pays nothing: its `Source` has no variables, unless somebody asks
    interp = Compiler.NativeInterpreter(; inf_params=Compiler.InferenceParams(; unified=true))
    f = @eval $(gensym(:fresh))(x) = (y = x + 1; y * 2)
    mi = specialization(f, Int)
    @test Compiler.typeinf_frame(interp, mi, false).regions.source.variables === nothing
    @test Compiler.typeinf_code(interp, mi, false).slotnames[3] === :y
    @test Compiler.typeinf_frame(interp, mi, false).src.slotnames == Compiler.typeinf_frame(interp, mi, true).src.slotnames[1:2]
    # Packages take the types of all variables from a frame that they get for a method, as ResumableFunctions does.
    match = Base._which(mi.specTypes)
    frame = Compiler.typeinf_frame(interp, match.method, match.spec_types, match.sparams, false)
    @test frame.src.slotnames[3] === :y
    @test Compiler.widenconst(frame.src.slottypes[3]) === Int
    @test length(frame.src.ssavaluetypes) == length(frame.src.code)
    @test length(Compiler.typeinf_frame(interp, match.method, match.spec_types, match.sparams, true).src.slotnames) == 2
end
