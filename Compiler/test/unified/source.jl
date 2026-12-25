# This file is a part of Julia. License is MIT: https://julialang.org/license

# The two ends of inference on `UnifiedIR`: what a `Source` keeps of the lowered code, its cache, and what `finish_regions!`
# makes of a frame. What inference itself finds out is tested elsewhere.

include("passlib.jl")

using .Compiler: Const, Source, getsource, has_flag

struct RegionInterp <: Compiler.AbstractInterpreter
    world::UInt
    cache::Compiler.InferenceCache
end
RegionInterp() = RegionInterp(Base.get_world_counter(), Compiler.InferenceCache())
Compiler.InferenceParams(::RegionInterp) = Compiler.InferenceParams(; unified=true)
Compiler.infers_on_regions(::RegionInterp) = true
Compiler.OptimizationParams(::RegionInterp) = Compiler.OptimizationParams()
Compiler.get_inference_world(x::RegionInterp) = x.world
Compiler.get_inference_cache(x::RegionInterp) = x.cache
Compiler.cache_owner(::RegionInterp) = :regions

instance(@nospecialize(f), types...) = calledinstance(f, Tuple{types...})
source(@nospecialize(f), types...) = getsource(instance(f, types...), Base.get_world_counter())
rowsof(s::Source, k::Kind) = filter(i -> kind(s.ir.body, i) === k, 1:nrows(s.ir.body))
onlyrow(ir::IR, k::Kind) = only(filter(i -> kind(ir.body, i) === k, 1:nrows(ir.body)))
lowered(s::Source, i::Int) = Int(location(s.ir.body, i)[1])
framefor(@nospecialize(f), types...) = Compiler.typeinf_frame(RegionInterp(), instance(f, types...), false)
"The rows, `stash` or `try`, that can have given column `column` of the handler its value when row `i` throws."
function currentstashes(x::Compiler.StashStates, i::Int, column::Int)
    rows, seen, work = Int[], Set{Int}(0), Int[x.at[i]]
    while !isempty(work)
        k = pop!(work)
        k in seen && continue
        push!(seen, k)
        node = x.nodes[k]
        if node.row < 0 # what an `exit` brings, if it is reached
            push!(work, Int(node.a))
        elseif node.row == 0
            push!(work, node.a, node.b)
        elseif node.b == column
            push!(rows, node.row)
        end
    end
    return rows
end
"The statements of the lowered code of `f` for which `g` holds."
statements(g, @nospecialize(f)) = findall(g, code_lowered(f)[1].code)

############
# a Source #
############

function endsafter(n)
    Base.@assume_effects :terminates_locally while n > 0
        n -= 1
    end
    return n
end
function laterstart(n)
    @goto top
    @label again
    n -= 1
    @label top
    n > 0 && @goto again
    return n
end
inboundsread(x, i) = @inbounds x[i]
function maybeundefined(c)
    if c
        longname = 1
    end
    return longname
end
function twotries(x)
    a = 0
    try
        a = 1
        try
            x[1]
        catch
            a = 2
        end
        x[2]
        a = 3
        x[3]
    catch
        return a
    end
    return -a
end
function lateleave(x) # in the rows the first `return` is the last one
    (x == 0 || x == 1) && return 1
    for i in 1:x
        (i == 5 || iseven(i)) && continue
        x -= 1
    end
    return x
end
varargs(x::T, ys::Vararg{Any,N}) where {T,N} = (T, N, ys)

@testset "flags" begin
    s = source(endsafter, Int)
    override = Compiler.decode_statement_effects_override
    flags = code_lowered(endsafter)[1].ssaflags
    back = only(statements(x -> x isa Core.GotoNode && x.label < 8, endsafter))
    @test override(flags[back]).terminates_locally # the example is one
    i = only(rowsof(s, K_CONTINUE))
    @test lowered(s, i) == back && s.src.ssaflags[i] == flags[back]
    @test !override(s.src.ssaflags[only(rowsof(s, K_RETURN))]).terminates_locally # behind the loop
    @test s.src.ssaflags === s.ir.flag
    # but not if the last statement in front of the loop's start is no jump: what is said of that is not about the loop
    src = copy(code_lowered(laterstart)[1])
    i = only(rowsof(Source(src), K_CONTINUE))
    at = lowered(Source(src), i)
    @test !(src.code[at] isa Core.GotoNode)
    src.ssaflags[at] = flags[back]
    @test Source(src).src.ssaflags[i] == 0
    s = source(inboundsread, Vector{Int}, Int)
    inbounds = filter(i -> has_flag(s.src.ssaflags[i], Compiler.IR_FLAG_INBOUNDS), 1:nrows(s.ir.body))
    @test !isempty(inbounds) && all(i -> has_flag(code_lowered(inboundsread)[1].ssaflags[lowered(s, i)], Compiler.IR_FLAG_INBOUNDS), inbounds)
end

@testset "the order of the visits" begin
    for (f, T) in ((lateleave, Int), (endsafter, Int), (laterstart, Int), (twotries, Vector{Int}), (maybeundefined, Bool), (Base.show_unquoted, Tuple{IO,Expr,Int,Int,Int}))
        s = T <: Tuple ? source(f, T.parameters...) : source(f, T)
        n = length(s.cfg.blocks)
        @test isperm(s.turn) && length(s.turn) == n && s.turn[1] == 1
        @test all(t -> s.turn[s.segment[t]] == t, 1:n)
        statements = [lowered(s, first(s.cfg.blocks[g].stmts)) for g in s.segment[2:end]]
        @test issorted(filter(!iszero, statements))
    end
    s = source(lateleave, Int)
    @test !issorted(s.turn)
    at(i) = s.turn[Compiler.block_for_inst(s.cfg, i)]
    first_, last_ = sort!(rowsof(s, K_RETURN); by=i -> lowered(s, i))
    @test first_ > last_ && at(first_) < at(last_)
end

@testset "names, arguments, lines" begin
    s = source(varargs, Int, Int, Int)
    @test s.src.slotnames == [Symbol("#self#"), :x, :ys] && s.src.nargs == 3 && s.src.isva
    @test length(rowsof(s, K_SPARAM)) == 2
    @test s.src.code[rowsof(s, K_SPARAM)[1]] == Expr(:static_parameter, 1)
    # a use that may be undefined says which variable it is
    s = source(maybeundefined, Bool)
    @test s.src.code[only(rowsof(s, K_THROW_UNDEF_IF_NOT))].args[1] === :longname
    line(di, m, i) = Base.IRShow.buildLineInfoNode(di, m, i)[1].line
    m = only(methods(twotries))
    s = source(twotries, Vector{Int})
    low = Base.uncompressed_ir(m)
    calls = filter(i -> s.src.code[i] isa Expr && s.src.code[i].head === :call, 1:nrows(s.ir.body))
    @test length(calls) >= 3
    @test all(i -> line(s.src.debuginfo, m, i) == line(low.debuginfo, m, lowered(s, i)), calls)
    @test length(unique(i -> line(s.src.debuginfo, m, i), calls)) >= 3
end

@testset "worlds" begin
    thunk = Meta.lower(Main, :(let a = 1; $(Expr(:latestworld)); a; end)).args[1]::Core.CodeInfo
    s = Source(thunk)
    @test s.src.code[only(rowsof(s, K_LATESTWORLD))] == Expr(:latestworld)
end

@testset "handlers" begin
    s = source(twotries, Vector{Int})
    b = s.ir.body
    @test s.trys == rowsof(s, K_TRY) && length(s.trys) == 2
    outer, inner = s.trys
    reads = filter(i -> s.src.code[i] isa Expr && s.src.code[i].head === :call && s.src.code[i].args[2] == Core.SlotNumber(2), 1:nrows(b))
    @test length(reads) == 3
    @test first.(s.handler_at[reads]) == [2, 1, 1] # the number of the `try` that catches
    # which value of `a` does the handler see, if a read of `x` throws?
    column = only(unique(Int(x.b) for x in s.stashes.nodes if x.row == outer))
    values(i) = sort!([literal(b, valuefor(b, feed(b, r), column)) for r in currentstashes(s.stashes, i, column)])
    @test s.stashes.at[reads[1]] == 0 # the handler inside uses no variable
    @test values(reads[2]) == [1, 2]
    @test values(reads[3]) == [3]
end

@testset "what no lowering makes" begin
    src = copy(Base.uncompressed_ir(only(methods(inboundsread))))
    @test Source(src) isa Source
    src.code[1] = Expr(:the_exception)
    @test_throws UnifiedIR.ImportError Source(src) # there is no handler
end

#########
# cache #
#########

module Many
    for i in 1:50
        @eval f($(Symbol(:x, i))::Val{$i}, n) = (s = $i; for k in 1:n; s += k; end; s)
    end
end
@generated generated(x) = :(x + $(sizeof(x)))

@testset "one for each method" begin
    @test source(gcd, Int, Int) === source(gcd, Int, Int)
    m = only(methods(maybeundefined))
    s = source(maybeundefined, Bool)
    @test source(maybeundefined, Any) === s # another specialization
    m.source = copy(Base.uncompressed_ir(m)) # somebody replaces the code: `===` of strings would compare the content
    new = source(maybeundefined, Bool)
    @test new !== s
    @test difference(new.ir, s.ir; code=true) === nothing
    # what a generator makes depends on types and world
    @test source(generated, Int32).src.code != source(generated, Int64).src.code
    @test source(generated, Int64) !== source(generated, Int64)
    @test length(@atomic Compiler.SOURCE_CACHE.table) == Compiler.SOURCE_PLACES # it does not grow
end

@testset "the places of a set" begin
    table = Core.AtomicMemory{Any}(undef, 4 * Compiler.SOURCE_WAYS)
    foreach(i -> Base.setindex_atomic!(table, :monotonic, nothing, i), eachindex(table))
    s = source(gcd, Int, Int) # which one it is does not matter here
    keep!(m) = Compiler.keepsource!(table, Compiler.CachedSource(m, m.source, s))
    kept(m) = Compiler.keptsource(table, m, m.source) === s
    sets = Dict{Int,Vector{Method}}()
    foreach(m -> push!(get!(Vector{Method}, sets, Compiler.sourceset(table, m)), m), methods(Many.f))
    @test all(set -> set in 0:Compiler.SOURCE_WAYS:length(table) - Compiler.SOURCE_WAYS, keys(sets))
    set, ms = argmax(set -> length(set[2]), sets)
    @test length(ms) > Compiler.SOURCE_WAYS # 50 methods, 4 sets
    full, new = ms[1:Compiler.SOURCE_WAYS], ms[Compiler.SOURCE_WAYS+1]
    foreach(keep!, full)
    @test all(kept, full) && !kept(new)
    @test kept(full[1]) # now `full[2]` is the one that was not used for the longest time
    keep!(new)
    @test !kept(full[2]) && all(kept, full[3:end]) && kept(full[1]) && kept(new)
    @test all(i -> (Base.getindex_atomic(table, :monotonic, i) === nothing) == !(i in set+1:set+Compiler.SOURCE_WAYS), eachindex(table))
    @test Compiler.keptsource(table, new, new.source, #=variables=#true) === nothing # it has none
    replaced = Compiler.CachedSource(new, "another code", s)
    Compiler.keepsource!(table, replaced)
    @test Compiler.keptsource(table, new, "a third code") === nothing
    # who asks for variables gets a new one, and from then on it is there for all
    mi, world = instance(Many.f, Val{7}, Int), Base.get_world_counter()
    @test Compiler.getsource(mi, world).variables === nothing
    x = Compiler.getsource(mi, world, #=variables=#true)
    @test x.variables !== nothing && Compiler.getsource(mi, world) === x === Compiler.getsource(mi, world, true)
end

@testset "while an image is written" begin
    # In processes of their own, with the compiler of the build. Nothing may be inferred between the two lines with `getfield`.
    program = """
        let C = Base.Compiler
            mi = C.specialize_method(only(methods(isodd, (Int,))), Tuple{typeof(isodd), Int}, Core.svec(Int))
            s = C.getsource(mi, Base.get_world_counter())
            same = C.getsource(mi, Base.get_world_counter()) === s
            table, spare = getfield(C.SOURCE_CACHE, :table, :acquire), getfield(C.UnifiedIR.SPARE_IMPORT, :import_, :acquire)
            C.forgetsources!()
            table2, spare2 = getfield(C.SOURCE_CACHE, :table, :acquire), getfield(C.UnifiedIR.SPARE_IMPORT, :import_, :acquire)
            print(Base.generating_output(), ' ', same, ' ', table !== nothing, ' ', spare !== nothing, ' ', table2 !== nothing, ' ', spare2 !== nothing)
        end
        """
    mktempdir() do dir
        julia = `$(Base.julia_cmd()) --startup-file=no`
        image = `$julia --output-ji=$(joinpath(dir, "a.ji")) --output-incremental=yes -` # as `Base.compilecache` does it
        @test read(pipeline(IOBuffer(program), image), String) == "true true true true false false"
        # The image of the build was made by a process that had both, a table and work space for the import. A new session has neither.
        atstart = """
            print(getfield(Base.Compiler.SOURCE_CACHE, :table, :acquire) === nothing, ' ',
                  getfield(Base.Compiler.UnifiedIR.SPARE_IMPORT, :import_, :acquire) === nothing)
            """
        @test read(`$julia --compile=min -e $atstart`, String) == "true true"
    end
end
@testset "threads" begin
    ms = collect(methods(Many.f))
    world = Base.get_world_counter()
    mis = [Compiler.specialize_method(m, m.sig, Core.svec()) for m in ms]
    print_(s) = (string(s.src.code), copy(s.src.ssaflags), copy(s.ir.body.stmts), copy(s.handler_at))
    want = [print_(Source(Compiler.retrieve_code_info(mi, world))) for mi in mis]
    wrong = Threads.Atomic{Int}(0)
    tasks = map(1:8) do t
        Threads.@spawn for k in 1:400
            i = mod1(k * t, length(mis))
            print_(getsource(mis[i], world)) == want[i] || Threads.atomic_add!(wrong, 1)
            t == 1 && k % 50 == 0 && GC.gc(false)
            k % 7 == 0 && yield()
        end
    end
    foreach(wait, tasks)
    @test wrong[] == 0
end

############################
# interpreters of packages #
############################

"""
What some packages do to the code that they compile for another machine: put their own value of a global into the statements of a new frame.
That worked as long as each frame had its own statements. `asks` says whether the interpreter wants frames on regions.
"""
struct Overlay{asks} <: Compiler.AbstractInterpreter
    world::UInt
    cache::Compiler.InferenceCache
    owner::Any
end
Overlay{asks}() where {asks} = Overlay{asks}(Base.get_world_counter(), Compiler.InferenceCache(), Ref(0))
Compiler.InferenceParams(::Overlay) = Compiler.InferenceParams(; unified=true)
Compiler.OptimizationParams(::Overlay) = Compiler.OptimizationParams()
Compiler.get_inference_world(x::Overlay) = x.world
Compiler.get_inference_cache(x::Overlay) = x.cache
Compiler.cache_owner(x::Overlay) = x.owner
Compiler.infers_on_regions(::Overlay{true}) = true
function Compiler.InferenceState(result::Compiler.InferenceResult, cache_mode::UInt8, interp::Overlay)
    sv = @invoke Compiler.InferenceState(result::Compiler.InferenceResult, cache_mode::UInt8, interp::Compiler.AbstractInterpreter)
    sv === nothing && return nothing
    overlay(x) = x isa GlobalRef && x.name === :hostvalue ? QuoteNode(100) : x
    for (i, x) in enumerate(sv.src.code)
        Base.isexpr(x, :call) && map!(overlay, x.args, x.args)
        sv.src.code[i] = overlay(x)
    end
    return sv
end
# not by the text of a statement: the name of this module, which is in there, can have the same digits
haschanged(@nospecialize(x)) = x isa QuoteNode ? x.value === 100 : x isa Expr && any(haschanged, x.args)
global hostvalue::Int = 1
host(x) = Base.add_int(hostvalue::Int, x)

@testset "an interpreter that changes the code of its frames" begin
    interp = Compiler.NativeInterpreter(; inf_params=Compiler.InferenceParams(; unified=true, cache_owner=Overlay))
    code, flags = string(source(host, Int).src.code), copy(source(host, Int).src.ssaflags)
    for asks in (false, true)
        # The question is whether the host gets something of it that starts from the same `Source`. Another method can take the place of
        # this one in the table at any time, if this session uses the table for itself, too. Then it is tried again.
        local s, frame, hosts
        same = false
        for _ in 1:20
            s = source(host, Int)
            frame = Compiler.typeinf_frame(Overlay{asks}(), instance(host, Int), false)
            hosts = Compiler.typeinf_frame(interp, instance(host, Int), true)
            same = hosts.regions.source === s && (!asks || frame.regions.source === s)
            same && break
        end
        @test same
        @test (frame.regions !== nothing) == asks
        asks || @test any(haschanged, frame.src.code) # it gets what it has asked for
        @test string(s.src.code) == code && s.src.ssaflags == flags
        frame = hosts
        @test any(x -> occursin("hostvalue", string(x)), frame.src.code) && !any(haschanged, frame.src.code)
    end
end
@testset "only who asks gets a frame on regions" begin
    @test !Compiler.infers_on_regions(Overlay{false}()) && Compiler.infers_on_regions(Compiler.NativeInterpreter())
    frame = Compiler.InferenceState(Compiler.InferenceResult(instance(maybeundefined, Bool)), :no, Overlay{false}())
    # what a package may look at while it infers
    @test frame.regions === nothing && frame.bb_states[1] !== nothing && length(frame.slottypes) == length(code_lowered(maybeundefined)[1].slotnames)
    # and it does not get the other engine compiled for it
    calls(f, types, name) = any(x -> occursin(name, string(x)), only(code_typed(f, types))[1].code)
    for asks in (false, true)
        @test calls(Compiler.typeinf_local, (Overlay{asks}, Compiler.InferenceState, Compiler.CurrentState), "typeinf_regions") == asks
        @test calls(Compiler.finishinfer!, (Compiler.InferenceState, Overlay{asks}, Int, IdDict{Core.MethodInstance,Core.CodeInstance}), "finish_regions!") == asks
        # the same where only the type of the frame says it
        @test (Base.infer_return_type(Compiler.regionstate, (Compiler.InferenceState{Overlay{asks}},)) === Nothing) == !asks
    end
end

###############
# the results #
###############

deadarm(x::Int) = x isa String ? length(x) : x + 1
narrowarm(x) = x isa Int ? Base.add_int(x, 1) : 0
notabool(x) = (x === nothing && (if 1; end); x)
cannotthrow(x::Int) = try
    Base.add_int(x, 1)
catch
    0
end
endsearly(x) = (error("no"); println(x))
@noinline maybepair(i::Int)::Union{Nothing,Tuple{Bool,Int}} = i > 100 ? nothing : (true, i)
bothfields(i) = (y = maybepair(i); (y[1], y[2])) # `y[1]` throws for `nothing`, so `y` is a tuple behind it
function zipped(xs, ys)
    x, y, s = iterate(xs), iterate(ys), 0
    while x !== nothing
        s += x[1] - y[1]
        x, y = iterate(xs, x[2]), iterate(ys, y[2])
    end
    return s
end
laterarm(i, c) = (y = maybepair(i); a = y[1]; c ? y[2] : a)
nparameters(@nospecialize(T::Type{<:Tuple})) = T isa DataType ? length(T.parameters) : 0

@testset "the inferred body" begin
    body(f, types...) = framefor(f, types...).regions.inferred::IR
    count_(ir, k) = count(i -> kind(ir.body, i) === k, 1:nrows(ir.body))
    @test count_(body(deadarm, Int), K_IF) == 0
    ir = body(narrowarm, Any)
    i = onlyrow(ir, K_REFINE)
    @test rowtype(ir, i) === Int && operands(ir.body, i) == [rowval(2)] && any(j -> rowval(i) in operands(ir.body, j), i+1:nrows(ir.body))
    @test regionof(ir.body, i) == first(regions(ir.body, onlyrow(ir, K_IF)))
    @test count_(body(narrowarm, Int), K_REFINE) == 0 # nothing to say
    @test count_(body(cannotthrow, Int), K_TRY) == 0
    ir = body(endsearly, Any)
    @test kind(ir.body, nrows(ir.body)) === K_UNREACHABLE && !any(x -> x === GlobalRef(Main, :println), ir.body.literals[[aux(ir.body, i) for i in 1:nrows(ir.body) if kind(ir.body, i) === K_GETGLOBAL]])
    @test all(i -> !(rowtype(ir, i) isa Union{Compiler.Conditional,Compiler.MustAlias,Compiler.LimitedAccuracy}), 1:nrows(ir.body))
    # what a call in the middle of a segment says about its operand, there and in the regions that follow
    for (f, types...) in Any[(bothfields, Int), (laterarm, Int, Bool)]
        ir = body(f, types...)
        i = onlyrow(ir, K_REFINE)
        x = rowof(only(operands(ir.body, i)))
        first_, second = filter(j -> kind(ir.body, j) === K_CALL && any(y -> y in (rowval(x), rowval(i)), operands(ir.body, j)), 1:nrows(ir.body))
        @test rowtype(ir, i) === Tuple{Bool,Int} && i == first_ + 1
        @test rowval(x) in operands(ir.body, first_) && rowval(i) in operands(ir.body, second)
    end
    # a kind says more, though it is not below the type of the row
    ir = body(nparameters, Type{<:Tuple})
    @test rowtype(ir, onlyrow(ir, K_REFINE)) === DataType
end

"The reads of a field in the optimized code of `f` whose object may be of several types: nothing better than the generic `getfield` can do that."
function unionreads(@nospecialize(f), types...)
    src = Compiler.typeinf_frame(RegionInterp(), instance(f, types...), true).src
    typ(@nospecialize x) = Compiler.widenconst(Compiler.argextype(x, src, Compiler.VarState[]))
    callee(@nospecialize x) = Compiler.singleton_type(Compiler.argextype(x, src, Compiler.VarState[]))
    return count(x -> Base.isexpr(x, :call) && callee(x.args[1]) === getfield && !isconcretetype(typ(x.args[2])), src.code)
end
@testset "a type that a call says about its operand" begin
    @test unionreads(bothfields, Int) == unionreads(laterarm, Int, Bool) == unionreads(zipped, Vector{Int}, Vector{Int}) == 0
    @test unionreads(x -> getfield(x, 1), Union{Tuple{Int},Tuple{Bool}}) == 1 # the count sees one
end

deadconst(x::Int) = x isa String ? 1 : x === 3 # needs no other frame
@testset "a row with limited accuracy" begin
    interp = RegionInterp()
    newframe() = Compiler.InferenceState(Compiler.InferenceResult(instance(deadconst, Int)), :no, interp)
    other, cause = framefor(deadconst, Int), newframe()
    # The frame at its end if a call in `rows` got a limited result, because of `cause` or of the frame itself
    function finished(rows, own::Bool)
        frame = newframe()
        Compiler.typeinf_local(interp, frame, Compiler.CurrentState())
        for row in rows
            frame.ssavaluetypes[row] = Compiler.LimitedAccuracy(frame.ssavaluetypes[row], push!(Compiler.IdSet{Compiler.InferenceState}(), own ? frame : cause))
        end
        isempty(frame.callstack) && push!(frame.callstack, frame)
        frame.parentid = 1 # as if there were a caller, else nothing can be limited
        Compiler.finishinfer!(frame, interp, 1, IdDict{Core.MethodInstance,Core.CodeInstance}())
        return frame
    end
    regions = other.regions
    rows = filter(i -> rowtype(regions.source.ir, i) !== nothing && regions.env.rows.types[i] isa Const, 1:nrows(regions.source.ir.body))
    @test length(rows) == 4 # one of them, the function itself, has no statement
    for limited in Any[rows..., rows]
        frame = finished(limited, false)
        @test frame.result.tombstone && frame.result.src === nothing
    end
    for limited in Any[(), rows..., rows] # when its own cycle has ended, no type is limited any more
        frame = finished(limited, true)
        @test !frame.result.tombstone && frame.ssavaluetypes == other.ssavaluetypes && frame.src.code == other.src.code
    end
end

# Interpreters that see each frame at its end. One has no optimizer: a package that only reads inferred code.
struct FrameWatcher <: Compiler.AbstractInterpreter
    world::UInt
    cache::Compiler.InferenceCache
    optimizes::Bool
    frames::Vector{Any}
end
FrameWatcher(optimizes::Bool) = FrameWatcher(Base.get_world_counter(), Compiler.InferenceCache(), optimizes, Any[])
Compiler.InferenceParams(::FrameWatcher) = Compiler.InferenceParams(; unified=true)
Compiler.infers_on_regions(::FrameWatcher) = true
Compiler.OptimizationParams(::FrameWatcher) = Compiler.OptimizationParams(; unified=true)
Compiler.get_inference_world(x::FrameWatcher) = x.world
Compiler.get_inference_cache(x::FrameWatcher) = x.cache
Compiler.cache_owner(x::FrameWatcher) = x.cache
Compiler.may_optimize(x::FrameWatcher) = x.optimizes
Compiler.keepsregions(x::FrameWatcher) = x.optimizes
function Compiler.finish!(x::FrameWatcher, frame::Compiler.InferenceState, world::UInt, time::UInt64)
    push!(x.frames, (frame.result.src, frame.src, frame.regions))
    return @invoke Compiler.finish!(x::Compiler.AbstractInterpreter, frame::Compiler.InferenceState, world::UInt, time::UInt64)
end
checked(x) = x > 1 ? throw(ArgumentError("no")) : x
callschecked(x) = (r = Ref(checked(x)); r[] += 1; r[])
@noinline alwaysone() = 1
callsalwaysone(x) = (alwaysone(); 2)

@testset "who gets a body when a frame ends" begin
    watched(optimizes) = (x = FrameWatcher(optimizes); Compiler.typeinf_ext(x, instance(callschecked, Int), Compiler.SOURCE_MODE_NOT_REQUIRED); x.frames)
    frames = watched(false)
    @test length(frames) >= 2
    for (result, src, regions) in frames
        @test result isa Core.CodeInfo && result === src && isempty(Compiler.validate_code(src))
    end
    @test any(frame -> any(==(GlobalRef(@__MODULE__, :throw)), frame[1].code), frames)
    # also if the result is a constant, which leaves nothing to do for an optimizer
    x = FrameWatcher(false)
    Compiler.typeinf_ext(x, instance(callsalwaysone, Int), Compiler.SOURCE_MODE_NOT_REQUIRED)
    @test length(x.frames) == 2 && all(frame -> frame[1] isa Core.CodeInfo && isempty(Compiler.validate_code(frame[1])), x.frames)
    # the optimizer that keeps regions makes the body itself, so that frames which are not optimized cost nothing
    frames = watched(true)
    @test length(frames) >= 2 && all(frame -> frame[3] !== nothing && frame[3].inferred === nothing, frames)
end

@testset "the frame has jumps again" begin
    for (f, types...) in Any[(narrowarm, Any), (twotries, Vector{Int}), (gcd, Int, Int), (cannotthrow, Int), (sort, Vector{Int})]
        frame = framefor(f, types...)
        n = length(frame.src.code)
        @test frame.regions !== nothing && isempty(Compiler.validate_code(frame.src))
        @test n == length(frame.ssavaluetypes) == length(frame.stmt_info) == length(frame.ssaflags) == last(frame.cfg.blocks[end].stmts)
        @test length(frame.bb_states) == length(frame.cfg.blocks)
        calls = filter(i -> Base.isexpr(frame.src.code[i], :call), 1:n)
        @test count(i -> frame.stmt_info[i] !== Compiler.NoCallInfo(), calls) == count(!=(Compiler.NoCallInfo()), frame.stmt_info)
    end
    @test any(!=(Compiler.NoCallInfo()), framefor(gcd, Int, Int).stmt_info)
end

counted(xs) = (n = 0; for x in xs; n += iseven(x) ? x : 1; end; n)
firsterror(x) = try
    x > 3 ? error("no") : (x, 1)[1]
catch e
    e isa ErrorException ? length(e.msg) : rethrow()
end
split3(x) = x isa String ? 1 : x isa Union{Int,Float64} ? x + 1 : nothing
const PROGRAMS = Any[(counted, [1, 2, 4]), (counted, Int[]), (firsterror, 2), (firsterror, 5), (split3, 2.5), (split3, "a"), (split3, 1), (twotries, [1, 2]),
    (twotries, [1]), (twotries, [1, 2, 3]), (notabool, nothing), (notabool, 1), (cannotthrow, 1), (narrowarm, 2), (deadarm, 3), (endsearly, 1), (gcd, 12, 18),
    (div, 1, 0), (bothfields, 3), (bothfields, 150), (laterarm, 3, true), (zipped, [1, 2, 3], [3, 2, 1]), (zipped, [1, 2], [1]), (nparameters, Tuple{Int}),
    (nparameters, Tuple), (sort, [3, 1, 2]), (string, 1, "a", 2.5), (parse, Int, "12x"), (join, ["a", "b"], ","), (reverse, "abc")]

"`f(args...)` as the import has it, against the inferred body, where each row also has to keep what its type and flags promise."
function inferredruns(@nospecialize(f), types, args)
    mi = calledinstance(f, types)
    frame = Compiler.typeinf_frame(RegionInterp(), mi, false)
    given = Any[deepcopy(args)...]
    m = mi.def::Method
    m.isva && (given = Any[given[1:m.nargs-2]..., Tuple(given[m.nargs-1:end])])
    run(ir) = interpret(withoutsparams(ir, mi), Any[f, deepcopy(given)...]; foreign=compiled())
    want, new = run(frame.regions.source.ir), run(frame.regions.inferred)
    return difference(want, new)
end
# A condition that is never a `Bool` throws the error of a condition, not that of a `typeassert`, whatever inference knows.
neverbool(x::Int) = x ? 1 : 2
neverbool(x::Any, y) = (z = x; z isa Int || return 0; (x ? y : 2)) # today's engine does not know that `x` is an `Int` here, too
neverbool(x::Int, y, z) = (r = 0; try; r = y; x && (r = z); catch e; return e.func; end; r)
@testset "a condition that is never a `Bool`: $args" for args in ((1,), (1, 2), (1, 2, 3))
    types = length(args) == 2 ? (Any, Int) : Base.typesof(args...).parameters
    @test inferredruns(neverbool, Tuple{types...}, args) === nothing
    frame = framefor(neverbool, types...)
    opt = Compiler.OptimizationState(frame, Compiler.NativeInterpreter(; opt_params=Compiler.OptimizationParams(; unified=true)))
    code = Compiler.run_passes_ipo_safe(opt.src, opt).stmts.stmt
    @test any(x -> x isa Compiler.GotoIfNot, code) && !any(x -> Base.isexpr(x, :call) && x.args[1] === Core.typeassert, code)
end

# Calls in a cycle are limited, and `Any` comes over two edges of a loop with different causes. A join keeps the smaller set, which is no news.
module Causes
    const N = Ref(0)
    @noinline cnd() = (N[] += 1) < 0
    @noinline note(@nospecialize xs...) = (N[] > 10 && error("x"); nothing)
    function h(x, y)
        b = 0x07
        cnd() && (a = f(0x07, notdefined))
        while cnd()
            d = a
            a = b
            cnd() && (b = f(2.5, b))
        end
        cnd() && (d = h(2.5, (b,)))
        @isdefined(d) && note(d)
    end
    function f(x, y)
        while true
            try
                cnd() && (v = h(x, w))
                v isa Int && note(1)
            catch
            end
            cnd() && (w = f(v, x))
            cnd() || break
        end
        w = notdefined
    end
end
@testset "inference of calls in a cycle ends" begin
    interp = Compiler.NativeInterpreter(; inf_params=Compiler.InferenceParams(; unified=true, cache_owner=:causes))
    @test Base.infer_return_type(Causes.f, (Int, Nothing); interp) === Any
end

@testset "$f$args" for (f, args...) in PROGRAMS
    types = Base.typesof(args...)
    @test inferredruns(f, types, args) === nothing
    f in (split3, firsterror, notabool, narrowarm, counted, twotries) && @test inferredruns(f, NTuple{length(args),Any}, args) === nothing
    # and all the way through both sets of passes
    for unified in (false, true)
        frame = framefor(f, types.parameters...)
        opt = Compiler.OptimizationState(frame, Compiler.NativeInterpreter(; opt_params=Compiler.OptimizationParams(; unified)))
        ir = Compiler.run_passes_ipo_safe(opt.src, opt)
        Compiler.verify_ir(ir)
        @test true
    end
end

# The largest functions of inference pass some of their arguments on only. What these are must not make more bodies of the functions.
@testset "one body for all forms of an argument" begin
    # what inference takes a call with arguments of these types for
    body(m::Method, @nospecialize sig) = Compiler.is_nospecializeinfer(m) ? Compiler.get_nospecializeinfer_sig(m, sig, Core.svec()) : sig
    function onebody(name::Symbol, forms::Vector{Pair{Any,Vector{Any}}})
        ms = filter(m -> parentmodule(m) === Compiler, collect(Method, methods(getfield(Compiler, name)))) # another test file may add some
        for m in copy(ms) # with keywords the code is in a function of its own
            isempty(Base.kwarg_decl(m)) || append!(ms, methods(Base.bodyfunction(m)))
        end
        n = 0
        for m in ms, (declared, types) in forms
            params = Any[m.sig.parameters...]
            for i in findall(==(declared), params)
                n += 1
                allequal(Any[body(m, Tuple{setindex!(copy(params), T, i)...}) for T in types]) || return false
            end
        end
        return n > 0
    end
    table = Pair{Any,Vector{Any}}[Union{Compiler.VarTable,Nothing} => Any[Vector{Compiler.VarState}, Compiler.Environment, Nothing]]
    for name in (:abstract_call, :abstract_call_known, :abstract_call_unknown, :abstract_call_gf_by_type, :abstract_call_builtin,
                 :abstract_apply, :abstract_invoke, :abstract_iteration, :abstract_modifyop!, :precise_container_type,
                 :abstract_call_opaque_closure, :abstract_eval_task_builtin, :from_interprocedural!, :from_interconditional)
        @test onebody(name, table)
    end
    @test onebody(:abstract_finalizer, Pair{Any,Vector{Any}}[Any => last(only(table))])
    @test onebody(:_concrete_eval_call, Pair{Any,Vector{Any}}[
        Union{Nothing,Core.CodeInstance} => Any[Nothing, Core.CodeInstance],
        Compiler.AbsIntState => Any[Compiler.InferenceState{Compiler.NativeInterpreter}, Compiler.IRInterpretationState{Compiler.NativeInterpreter}],
        Union{Compiler.InvokeCall,Nothing} => Any[Compiler.InvokeCall, Nothing],
        Union{Compiler.InferenceProof,Nothing} => Any[Compiler.LocalInferenceProof, Core.CodeInstance, Nothing]])
    @test onebody(:abstract_call_method_with_const_args, Pair{Any,Vector{Any}}[Union{Compiler.InvokeCall,Nothing} => Any[Compiler.InvokeCall, Nothing]])
    @test !onebody(:stupdate!, Pair{Any,Vector{Any}}[Compiler.VarTable => Any[Vector{Compiler.VarState}, Compiler.Environment]]) # it works on the table
end

# A result with many small fields that is returned in memory is slow to read, so where that would be for each statement or operand
# the callee is inlined. `code_typed` shows an `invoke` or a call by its name.
@testset "results of statements do not go through memory" begin
    called(f, types, name) = any(x -> occursin(name, string(x)), only(code_typed(f, types))[1].code)
    interp, frame = Compiler.NativeInterpreter, Compiler.InferenceState{Compiler.NativeInterpreter}
    @test !called(Compiler.abstract_eval_value, (interp, Any, Compiler.StatementState, frame), "abstract_eval_special_value")
    @test !called(Compiler.typeinf_regions, (interp, frame, Compiler.CurrentState), "finishrow!")
    @test called(Compiler.typeinf_regions, (interp, frame, Compiler.CurrentState), "visit!")
end
