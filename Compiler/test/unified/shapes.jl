# This file is a part of Julia. License is MIT: https://julialang.org/license

# How does the work of inference on `UnifiedIR` grow with a function? Generated code repeats one shape many times, and an algorithm that takes
# n^2 steps is not seen in any other test. So this one counts steps, not time: one for each call and each turn of a loop in the files of the
# engine. A slow or busy machine changes nothing in the counts.

include("setup.jl")
include("interpreter.jl")
include("inferlib.jl")

const STEPS = Ref(0)

"`ex` where each function and each turn of a loop counts a step"
counted(@nospecialize(ex)) = ex
function counted(ex::Expr)
    ex.head in (:quote, :macrocall) && return ex
    args = Any[counted(x) for x in ex.args]
    if isfunction(ex) || ex.head in (:for, :while, :->)
        args[1] = ex.args[1]
        args[2] = Expr(:block, :($STEPS[] += 1), args[2])
    end
    return Expr(ex.head, args...)
end
iscall(@nospecialize(ex)) = ex isa Expr && (ex.head === :call || ex.head in (:(::), :where) && iscall(ex.args[1]))
isfunction(ex::Expr) = ex.head in (:function, :(=)) && length(ex.args) == 2 && iscall(ex.args[1])

"Define the functions of a file of the engine again, so that they count."
function countsteps!(file::String)
    n = 0
    for ex in Meta.parseall(read(file, String); filename=file).args
        while ex isa Expr && ex.head === :macrocall # a docstring or `@inline`
            ex = last(ex.args)
        end
        ex isa Expr && isfunction(ex) || continue
        Core.eval(Compiler, counted(ex))
        n += 1
    end
    return n
end

module Shapes
@noinline op(x) = Base.inferencebarrier(x)::Int
@noinline un(x) = Base.inferencebarrier(x)::Union{Nothing,Int,Tuple{Int,Int}}
@noinline unknown(x) = Base.inferencebarrier(x)
struct Two
    a::Union{Int,Nothing}
    b::Int
end
end

v(i) = Symbol(:v, i)
sets(n, x) = Any[:($(v(i)) = $x) for i in 1:n]
adds(n) = Any[:(x += $(v(i))) for i in 1:n]
nest(f, n) = foldl((ex, i) -> f(ex, i), 1:n; init=:(x += op(x)))

struct Shape
    name::String
    statements::Any     # n => the statements of a function of `x`
    n::Int
    growth::Float64     # so many times the steps for 4n, at most
end
const SHAPES = [
    Shape("a field is tested n times", n -> [:(p = unknown(x)::Two); [:(if p.a isa Int; x += p.a; end) for i in 1:n]], 25, 4.5),
    Shape("n assertions in a row", n -> [:(y = unknown(x); y::Int; x += y) for i in 1:n], 25, 4.5),
    Shape("n changes of a variable in a try", n -> [:(v1 = 1); :(try; $([:(if op(x) == $i; v1 = op(x); end) for i in 1:n]...); catch; x += v1; end)], 25, 4.5),
    # Each test looks at the facts that are known. These are n^2 small steps.
    Shape("n assertions in an arm", n -> [sets(n, :(un(x))); :(if op(x) == 1; $([:($(v(i))::Int) for i in 1:n]...); end); adds(n)], 50, 6.4),
    Shape("n variables change in a try", n -> [sets(n, 1); :(try; $([:(if op(x) == $i; $(v(i)) = op(x); end) for i in 1:n]...); catch; $(adds(n)...); end)], 50, 4.5),
    Shape("n variables change twice, then n branches throw", n -> [sets(n, 0); :(try; $([:($(v(i)) = 1; $(v(i)) = 2.0) for i in 1:n]...); $([:(if x === $i; op(x); end) for i in 1:n]...); catch; $(adds(n)...); end)], 50, 4.5),
    Shape("n nested ifs", n -> [nest((ex, i) -> :(if op(x) == $i; $ex; else; x += 1; end), n)], 25, 8),
    Shape("n checks, then n tests", n -> [[:($(v(i)) = un(x); $(v(i)) isa Int || return 0) for i in 1:n]; [:(if op(x) == $i; x += $(v(i)); end) for i in 1:n]], 25, 9),
    Shape("n nested tries", n -> [nest((ex, i) -> :(try; op(x); $ex; catch; x += $i; end), n)], 10, 10),
    # one loop with 2n regions
    Shape("n labels in a try", n -> [:(v1 = 1); :(try; $([Expr(:block, Expr(:symboliclabel, Symbol(:L, i)), :(v1 = op(x)), :(op(x) == $i && $(Expr(:symbolicgoto, Symbol(:L, max(1, i - 2))))),
        :(op(x) == $(-i) && $(Expr(:symbolicgoto, Symbol(:L, min(n, i + 3)))))) for i in 1:n]...); catch; x += v1; end)], 80, 5.5),
    Shape("tries and loops, nested", n -> [:(v1 = 1); nest((ex, i) -> iseven(i) ? :(while op(x) > $i; $ex; end) : :(try; v1 = op(x); $ex; catch; x += v1; end), n)], 6, 9),
]

"How many steps does it take to infer the function with `n` of `shape`?"
function steps(shape::Shape, n::Int)
    f = Core.eval(Shapes, Expr(:function, Expr(:call, gensym(:f), :x), Expr(:block, shape.statements(n)..., :(return x))))
    s = Session(; unified=true, record=(m -> true))
    STEPS[] = 0
    Base.invokelatest(infer, s, f, (Int,))
    @assert s.counts[:frames_regions] > 0
    return STEPS[]
end
growth(shape::Shape) = steps(shape, 4 * shape.n) / steps(shape, shape.n)

"How many operands do all `stash` rows have in the function with `n` of `shape`, after the import and after the optimizer?"
function stashoperands(shape::Shape, n::Int)
    f = Core.eval(Shapes, Expr(:function, Expr(:call, gensym(:f), :x), Expr(:block, shape.statements(n)..., :(return x))))
    return map((1, nothing)) do stage
        b = only(Base.invokelatest(Base.code_ircode, f, (Int,); interp=Compiler.NativeInterpreter(), unified=true, optimize_until=stage)).first.body
        sum(i -> kind(b, i) === K_STASH ? noperands(b, i) : 0, 1:nrows(b))
    end
end

# What each repair was for, done the slow way, and the shapes that find it
const SLOW = [
    "each user of an object is asked whether it is needed" => ["a field is tested n times"] => quote
        longerneeds(uses::SSAUses, needed::Vector{Int32}) = Int32[k - 1 for k in 1:length(uses.data)]
    end,
    "all segments that read a row are compared" => ["a field is tested n times"] => quote
        function addreader!(x::Readers, row::Int, segment::Int)
            k = Int(x.first[row])
            while k != 0
                Int(x.segment[k]) == segment && return nothing
                k = Int(x.next[k])
            end
            push!(x.next, x.first[row])
            push!(x.segment, segment % Int32)
            x.first[row] = length(x.segment) % Int32
            return nothing
        end
    end,
    "a join looks for each fact" => ["n assertions in an arm"] => quote
        function lastfacts!(lasts::Vector{Union{Fact,Nothing}}, place::Vector{Int32}, f::Union{Fact,Nothing}, tail::Union{Fact,Nothing}, side::Int)
            while f !== tail
                f = f::Fact
                k = 1
                while k <= length(lasts) && (lasts[k] === nothing ? lasts[k+1] : lasts[k]).row != f.row
                    k += 3
                end
                k > length(lasts) && push!(lasts, nothing, nothing, nothing)
                place[f.row] = k % Int32
                lasts[k-1+side] === nothing && (lasts[k-1+side] = f)
                f = f.next
            end
            return nothing
        end
    end,
    "facts are looked for where there are none" => ["n assertions in a row"] => quote
        function findfact(env::Environment, row::Int)
            f = env.facts
            while f !== nothing
                f.row == row && return f
                f = f.next
            end
            return nothing
        end
    end,
    "each join has its own nodes" => ["n variables change in a try"] => quote
        function jointrees!(x::StashWalk, old::Int32, new::Int32, height::Int, from::Int, to::Int)
            old == 0 && return old
            height == 0 && return old == new ? old : joinleaves!(x, old, new, from, to)
            p, q = x.states.nodes[old], x.states.nodes[new]
            a = jointrees!(x, p.a, q.a, height - 1, from, to)
            b = jointrees!(x, p.b, q.b, height - 1, from, to)
            return stashnode!(x, 0, a, b)
        end
    end,
    "each region of a loop looks at all stashes" => ["n labels in a try"] => quote
        function stashloop!(x::StashWalk, X::Int)
            b = x.body
            n = length(x.now)
            for r in regions(b, X)
                s = block_for_inst(x.cfg, first(regionrows(b, r)))
                isempty(x.cfg.blocks[s].preds) && continue
                entry = copy(x.now)
                headers = StashHeader[]
                old = length(x.states.nodes)
                for q in numberoftry(x.stashes, X):length(x.stashes)
                    i = x.stashes[q]
                    X < i <= lastrow(b, X) || break
                    j = numberoftry(x.trys, target(b, i))
                    d = x.depth[j]
                    d <= n && x.around[d] == j || continue
                    f = feed(b, i)::Feed
                    for k in 1:f.count
                        c = columnof(b, f, k)
                        treeleaf(x, entry[d], x.height[j], c - 1) > old && continue
                        node = stashnode!(x, 0, 0, 0)
                        push!(headers, StashHeader(d, c, node))
                        entry[d] = settree!(x, entry[d], x.height[j], c - 1, node)
                    end
                end
                x.entry[s] = entry
                x.headers[s] = headers
            end
            return nothing
        end
    end,
    "each throw shows all values again" => ["n changes of a variable in a try", "n variables change twice, then n branches throw"] => quote
        function showstashes!(interp::AbstractInterpreter, frame::InferenceState, start::Int)
            regions = frame.regions::RegionState
            nodes = regions.source.stashes.nodes
            seen = zeros(Bool, length(nodes))
            changed = false
            work = Int[start]
            while !isempty(work)
                k = pop!(work)
                (k == 0 || seen[k]) && continue
                seen[k] = regions.shown[k] = true
                node = nodes[k]
                if node.row == 0
                    push!(work, Int(node.a))
                    push!(work, Int(node.b))
                elseif node.row < 0
                    was_reached(frame, -Int(node.row)) && push!(work, Int(node.a))
                elseif was_reached(frame, Int(node.row))
                    changed |= feedhandler!(interp, frame, k)
                end
            end
            return changed
        end
    end,
]

const FILES = [joinpath(dirname(pkgdir_unified()), "regions", file) for file in ("state.jl", "source.jl", "environment.jl", "engine.jl")]

# Each `stash` names what it sets, and only that. With a value for each variable of its `try` this would be 16 times as many.
@testset "operands" for name in ("n variables change in a try", "n variables change twice, then n branches throw")
    shape = only(filter(x -> x.name == name, SHAPES))
    @test all(stashoperands(shape, 4 * shape.n) .== 4 .* stashoperands(shape, shape.n) .> 0)
end

@testset "steps" begin
    @test all(file -> countsteps!(file) > 0, FILES)
    @testset "$(shape.name)" for shape in SHAPES
        @test growth(shape) < shape.growth
    end
    # each shape has to find what it is there for
    @testset "$what" for (what, (names, functions)) in SLOW
        foreach(ex -> ex isa Expr && Core.eval(Compiler, counted(ex)), functions.args)
        @testset "$name" for name in names
            shape = only(filter(x -> x.name == name, SHAPES))
            @test growth(shape) > shape.growth
        end
        foreach(countsteps!, FILES)
    end
end
