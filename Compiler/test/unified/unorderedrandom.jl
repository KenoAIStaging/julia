# This file is a part of Julia. License is MIT: https://julialang.org/license

# Random programs with unordered regions, as text. A row names only what was made before it, except for the
# first operand of a `delay`, so none waits for itself; the order of the rows is shuffled at the end. About one of
# ten has more than one result, because it reads and writes memory without an order: `isopen` finds those.

struct Place # a region, or an arm whose rows have a clock instead
    lines::Vector{Any}             # `String`, a function that gives one at the end, or such a vector
    isunordered::Bool
    up::Union{Nothing,Place}
    values::Vector{Tuple{String,Symbol}}
    clock::String
    isstep::Bool                   # is it in an operation that runs as one step?
end
struct Growing # an unordered operation that may get more rows and results
    arms::Vector{Place}
    exits::Vector{Vector{String}}
    out::Any                       # (type, values) -> makes the `out` row
end
struct RandomText
    rng::Xoshiro
    size::Base.RefValue{Int}
    names::Base.RefValue{Int}
    growing::Vector{Growing}
    clocks::Bool                   # conditions in a column, not as `if`
    throws::Bool
    memory::Base.RefValue{String}  # the last value that came from memory, to order the next access
end

const RANDOMTYPES = (:Int, :Int, :Token, :Token, :Pair, :Pair, :Ints, :Bool, :Maybe)
name!(g::RandomText, c::String="%v") = "$c$(g.names[] += 1)"
chance(g::RandomText, p) = rand(g.rng) < p
tag!(g::RandomText) = ":e$(g.names[] += 1)"
function visible(p::Union{Nothing,Place}, type::Symbol)
    xs = String[]
    while p !== nothing
        append!(xs, (v for (v, t) in p.values if t === type))
        p = p.up
    end
    return xs
end
function constant!(g::RandomText, type::Symbol)
    n = string(rand(g.rng, 0:9))
    return type === :Int ? n : type === :Bool ? string(rand(g.rng, Bool)) : type === :Token ? "nothing" :
        type === :Pair ? "($n, nothing)" : type === :Ints ? "($n, 7)" : type === :Maybe ? rand(g.rng, (n, "nothing")) : "(($n, nothing), 3)"
end
function pick!(g::RandomText, p::Place, type::Symbol)
    xs = visible(p, type)
    (isempty(xs) || chance(g, 0.12)) && return constant!(g, type)
    # mostly what is new, so that there are chains
    return chance(g, 0.5) ? xs[max(1, end - rand(g.rng, 0:2))] : rand(g.rng, xs)
end
suffix(p::Place) = isempty(p.clock) ? "" : " [clock=$(p.clock)]"
function addrow!(g::RandomText, p::Place, type::Symbol, text::String, more::String="")
    v = name!(g)
    push!(p.lines, "$v = $text$more$(suffix(p))")
    push!(p.values, (v, type))
    return v
end

function somerow!(g::RandomText, p::Place)
    g.size[] -= 1
    int() = pick!(g, p, :Int)
    token() = pick!(g, p, :Token)
    k = rand(g.rng, 1:37)
    if k <= 2
        addrow!(g, p, :Int, "call emit($(tag!(g)), $(int()))")
    elseif k <= 5
        addrow!(g, p, :Token, "call tick($(tag!(g)), $(pick!(g, p, rand(g.rng, (:Token, :Token, :Bool, :Pair)))), $(int()))")
    elseif k == 6
        addrow!(g, p, :Pair, "call both($(tag!(g)), $(int()))")
    elseif k == 7
        addrow!(g, p, :Bool, "call yes($(tag!(g)), $(int()))", chance(g, 0.5) ? "::Core.Const(true)" : "")
    elseif k == 8
        g.throws || return addrow!(g, p, :Int, "call mix($(int()), 1)")
        j = rand(g.rng, 1:3)
        j <= 2 && return addrow!(g, p, :Int, j == 1 ? "call strict($(int()))" : "call risky($(tag!(g)), $(int()))")
        # a `new` that may throw; code generation gets an `ifelse` of two types with a constant condition wrong
        x = addrow!(g, p, :Mixed, "call Core.ifelse($(rand(g.rng, ("%c", "%d"))), $(int()), :no)")
        o = chance(g, 0.5) ? addrow!(g, p, :Plain, "new Plain($x, nothing)") : addrow!(g, p, :Made, "new Pair{Int,Nothing}($x, $(token()))")
        t = addrow!(g, p, :Token, "call getfield($o, 2)")
        chance(g, 0.7) && addrow!(g, p, :Token, "call tick($(tag!(g)), $t)")
    elseif k <= 10 # a test of a token, and somebody who waits for it
        t = token()
        j = rand(g.rng, 1:5)
        b = j == 1 ? addrow!(g, p, :Bool, "call ===($t, nothing)") : j == 2 ? addrow!(g, p, :Bool, "call isa($t, Nothing)") :
            j == 3 ? addrow!(g, p, :Token, "call getfield($(addrow!(g, p, :Pair, "call tuple($(int()), $t)")), 2)") :
            j == 4 ? addrow!(g, p, :Int, "call Core.ifelse($(addrow!(g, p, :Bool, "call ===($t, nothing)")), $(int()), 4)") :
            addrow!(g, p, :Bool, "call isa($(addrow!(g, p, :Pair, "call tuple($(int()), $t)")), Tuple{Int,Nothing})")
        chance(g, 0.7) && addrow!(g, p, :Token, "call tick($(tag!(g)), $b)")
    elseif k <= 15
        memoryrow!(g, p)
    elseif k == 16
        addrow!(g, p, :Bool, "call test($(int()))")
    elseif k <= 18
        addrow!(g, p, :Pair, "call tuple($(int()), $(token()))")
    elseif k == 19
        addrow!(g, p, :Ints, "call tuple($(int()), $(int()))")
    elseif k == 20
        addrow!(g, p, :Nested, "call tuple($(pick!(g, p, :Pair)), $(int()))")
    elseif k <= 22
        addrow!(g, p, :Int, "call getfield($(pick!(g, p, rand(g.rng, (:Pair, :Ints)))), 1)")
    elseif k <= 24
        addrow!(g, p, :Token, "call getfield($(pick!(g, p, :Pair)), 2)")
    elseif k == 25
        addrow!(g, p, :Pair, "call getfield($(pick!(g, p, :Nested)), 1)")
    elseif k <= 27
        t = rand(g.rng, RANDOMTYPES)
        # Code generation gets an `ifelse` of two types with a constant condition wrong.
        addrow!(g, p, t, "call Core.ifelse($(t === :Maybe ? "%c" : pick!(g, p, :Bool)), $(pick!(g, p, t)), $(pick!(g, p, t)))")
    elseif k == 28
        t = rand(g.rng, RANDOMTYPES)
        addrow!(g, p, t, "ext after($(pick!(g, p, t)), $(token()))")
    elseif k == 29
        addrow!(g, p, :Int, "call Core._svec_ref($(addrow!(g, p, :Vector, "call Core.svec($(int()), $(token()))")), 1)", "::Int")
    elseif k == 30
        addrow!(g, p, :Int, "call mix($(int()), $(int()))")
    elseif k <= 32 # a check that holds
        t, T = rand(g.rng, (:Token => "Nothing", :Int => "Int", :Pair => "Tuple{Int,Nothing}", :Bool => "Bool"))
        addrow!(g, p, t, "call typeassert($(pick!(g, p, t)), $T)")
    elseif k <= 34
        knownrow!(g, p)
    elseif k == 35 # what it keeps alive makes it wait too
        xs = [visible(p, :Plain); visible(p, :Pair); visible(p, :Token); visible(p, :Made)]
        isempty(xs) || addrow!(g, p, :Token, "foreigncall SAFEPOINT ($(rand(g.rng, xs)), $(rand(g.rng, xs)))", "::Nothing")
    else # what comes with a type for each source
        x = pick!(g, p, :Maybe)
        b = addrow!(g, p, :Bool, chance(g, 0.5) ? "call isa($x, Int)" : "call ===($x, nothing)")
        chance(g, 0.5) && addrow!(g, p, :Token, "call tick($(tag!(g)), $b)")
    end
    return
end
"Which field is read, whether its number is checked, or of what type an object is, may be known, and yet be something to wait for."
function knownrow!(g::RandomText, p::Place)
    yes = addrow!(g, p, :Bool, "call yes($(tag!(g)), $(pick!(g, p, :Int)))", "::Core.Const(true)")
    j = rand(g.rng, 1:3)
    if j == 1
        T = addrow!(g, p, :Type, "call plain_token($(tag!(g)), $(pick!(g, p, :Int)))", "::Core.Const(Plain)")
        x = addrow!(g, p, :Plain, "new $T($(pick!(g, p, :Int)), nothing)")
        return addrow!(g, p, :Int, "call getfield($x, :a)")
    end
    xs = visible(p, rand(g.rng, (:Plain, :Plain, :Pair, :Ints)))
    x = isempty(xs) ? addrow!(g, p, :Plain, "new Plain($(pick!(g, p, :Int)), nothing)") : rand(g.rng, xs)
    j == 2 && return addrow!(g, p, :Int, "call getfield($x, 1, $yes)", "::Int")
    return addrow!(g, p, :Int, "call getfield($x, $(addrow!(g, p, :Number, "call Core.ifelse($yes, 1, 2)")))", "::Int")
end

function memoryrow!(g::RandomText, p::Place)
    if chance(g, 0.3) # an object of the body
        xs = visible(p, :Plain)
        isempty(xs) && return addrow!(g, p, :Plain, "new Plain($(pick!(g, p, :Int)), nothing)")
        j = rand(g.rng, 1:8)
        x = rand(g.rng, xs)
        return j <= 4 ? addrow!(g, p, :Int, "call getfield($x, :a)") : j == 5 ? addrow!(g, p, :Bool, "call isdefined($x, :b)") :
            j == 6 ? addrow!(g, p, :Token, "call tick($(tag!(g)), $x)") : addrow!(g, p, :Int, "call setfield!($x, :a, $(rand(g.rng, 0:9)))")
    end
    # Memory that others know: in an ordered region the place is enough, elsewhere it waits for the last access.
    last = g.memory[]
    isknown = isempty(last) || any(t -> last in visible(p, t), (:Int, :Token, :Bool))
    m = isempty(last) || !isknown || chance(g, 0.1) ? "%m" :
        addrow!(g, p, :Cell, "ext after(%m, $(chance(g, 0.5) ? last : addrow!(g, p, :Bool, "call isa($last, Any)")))")
    j = rand(g.rng, 1:12)
    v = pick!(g, p, :Int)
    x = j <= 2 ? addrow!(g, p, :Int, "call getfield($m, :a)") : j == 3 ? addrow!(g, p, :Token, "call getfield($m, :b)") :
        j <= 5 ? addrow!(g, p, :Int, "call setfield!($m, :a, $v)") : j == 6 ? addrow!(g, p, :Token, "call setfield!($m, :b, nothing)") :
        j == 7 ? addrow!(g, p, :Int, "call getfield($m, :z, :acquire)") : j == 8 ? addrow!(g, p, :Int, "call setfield!($m, :z, $v, :release)") :
        j == 9 ? addrow!(g, p, :Token, "ext looked($m)") : j == 10 ? addrow!(g, p, :Int, "call look($m)") :
        j == 11 ? addrow!(g, p, :Token, "invoke Base.method_instance(looked, (Cell,)) looked($m)") :
        isknown && !isempty(last) ? global!(g, p, last) : addrow!(g, p, :Token, "call tick($(tag!(g)), $m)")
    g.memory[] = x
    return x
end
"A read and a write of a global, as one step."
function global!(g::RandomText, p::Place, last::String)
    v, x = pick!(g, p, :Int), name!(g)
    push!(p.lines, "block$(suffix(p)) {", "ext hold($last)", "$x = getglobal @counter::Int", "setglobal @counter $v", "exit ($x)", "}")
    o = name!(g)
    push!(p.lines, "out $o$(suffix(p))")
    push!(p.values, (o, :Int))
    return o
end

function rows!(g::RandomText, p::Place, n::Int, depth::Int)
    for _ in 1:n
        g.size[] > 0 || return
        x = rand(g.rng)
        if depth > 0 && x < 0.25
            addoperation!(g, p, depth - 1)
        elseif p.isunordered && x < 0.35 && !isempty(g.growing)
            o = rand(g.rng, g.growing) # an arm that uses what comes after it, perhaps its own operation
            t = rand(g.rng, RANDOMTYPES)
            chance(g, 0.5) ? somerow!(g, rand(g.rng, o.arms)) : o.out(t, [pick!(g, q, t) for q in o.arms])
        elseif p.isunordered && x < 0.42
            t = rand(g.rng, (:Int, :Ints, :Pair, :Token))
            v, init = name!(g, "%d"), pick!(g, p, t)
            # in a step all operands count, so there nothing may come from later rows
            now = p.isstep ? pick!(g, p, t) : ""
            push!(p.lines, () -> "$v = ext delay($(isempty(now) ? pick!(g, p, t) : now), $init)$(suffix(p))")
            push!(p.values, (v, t))
        else
            somerow!(g, p)
        end
    end
end
arm(p::Place, isunordered::Bool, clock::String=""; isstep::Bool=false) =
    Place(Any[], isunordered, p, Tuple{String,Symbol}[], clock, isstep || p.isstep || !isunordered)

function addoperation!(g::RandomText, p::Place, depth::Int)
    k = rand(g.rng, 1:10)
    unordered(x) = chance(g, p.isunordered ? x : x / 2)
    n(k) = rand(g.rng, 1:k)
    mark(q) = q.isunordered ? " unordered" : ""
    if k <= 5 && p.isunordered && g.clocks
        c = pick!(g, p, :Bool)
        startswith(c, "%") || (c = "%c")
        outer = isempty(p.clock) ? "" : ", $(p.clock)"
        arms = [arm(p, true, "on($c, $v$outer)") for v in (true, false)]
        for q in arms
            push!(p.lines, q.lines)
            rows!(g, q, n(4), depth)
        end
        function choose(t, xs)
            v = name!(g)
            push!(p.lines, "$v = ext merge($c, $(xs[1]), $(xs[2]))$(suffix(p))")
            push!(p.values, (v, t))
        end
        o = Growing(arms, [], choose)
        results = [(t, [pick!(g, q, t) for q in arms]) for t in rand(g.rng, RANDOMTYPES, rand(g.rng, 0:2))]
        foreach(x -> choose(x...), results)
        p.isstep || push!(g.growing, o)
        return
    end
    c, X = pick!(g, p, :Bool), name!(g, "^")
    before, after = String[], ""
    if k <= 5
        arms = [arm(p, unordered(0.75)) for _ in 1:2]
        head, between = "if $X $c", "else"
    elseif k <= 8
        arms = [arm(p, unordered(0.3))]
        head, between = "block $X", ""
    elseif k == 9 && g.throws
        arms = [arm(p, unordered(0.5); isstep=true) for _ in 1:2]
        head, between = "try $X (undef)", "catch"
        push!(arms[2].lines, "param $(name!(g))")
    else # a loop, twice round
        t = rand(g.rng, RANDOMTYPES)
        arms = [arm(p, false)]
        i, v, j, q = name!(g), name!(g), name!(g), name!(g)
        head, between = "loop $X (0, $(pick!(g, p, t)))", ""
        push!(arms[1].lines, "param $i::Int, $v")
        append!(arms[1].values, ((i, :Int), (v, t)))
        after = () -> "$j = call Core.Intrinsics.add_int($i, 1)\n$q = call Core.Intrinsics.slt_int($j, 2)\n" *
            "if $q {\ncontinue $X ($j, $(pick!(g, arms[1], t)))\n} else {\nexit\n}"
    end
    out = Any[]
    exits = [String[] for _ in arms]
    foreach(q -> rows!(g, q, n(4), depth), arms)
    after isa Function && push!(arms[1].lines, after())
    function newout(t, xs)
        foreach(push!, exits, xs)
        v = name!(g)
        push!(out, "out $v$(suffix(p))")
        push!(p.values, (v, t))
    end
    o = Growing(arms, exits, newout)
    results = [(t, [pick!(g, q, t) for q in arms]) for t in rand(g.rng, RANDOMTYPES, rand(g.rng, 0:2))]
    foreach(x -> newout(x...), results)
    for (l, q) in enumerate(arms)
        push!(p.lines, l == 1 ? "$head$(suffix(p))$(mark(q)) {" : "} $between$(mark(q)) {", q.lines)
        push!(p.lines, () -> "exit $X ($(join(exits[l], ", ")))")
    end
    push!(p.lines, "}", out)
    p.isunordered && !any(q -> q.isstep, arms) && push!(g.growing, o)
    # a value that is there only if the first arm was taken, and a flag that says so
    startswith(head, "if") && chance(g, 0.3) && somewhere!(g, p, arms, exits, out, depth)
    return
end

function somewhere!(g::RandomText, p::Place, arms, exits, out, depth::Int)
    t = rand(g.rng, RANDOMTYPES)
    xs = [x for (x, s) in arms[1].values if s === t] # not what comes after it, such as its other results
    append!(exits[1], (isempty(xs) ? constant!(g, t) : rand(g.rng, xs), "true"))
    append!(exits[2], ("undef", "false"))
    v, there, X = name!(g), name!(g), name!(g, "^")
    push!(out, "out $v$(suffix(p))", "out $there$(suffix(p))")
    push!(p.values, (there, :Bool))
    q = arm(p, p.isunordered)
    push!(q.values, (v, t))
    rows!(g, q, 3, depth)
    mark = q.isunordered ? " unordered" : ""
    push!(p.lines, "if $X $there$(suffix(p))$mark {", q.lines, "exit $X", "} else$mark {", "exit $X", "}")
end

showlines(io::IO, x::String) = println(io, x)
showlines(io::IO, x::Function) = println(io, x())
showlines(io::IO, x::Vector) = foreach(l -> showlines(io, l), x)

"A random program with about `size` rows and the same parameters as the ones in `unorderedprograms.jl`."
function randomtext(rng::Xoshiro; size::Int=25, clocks::Bool=false, throws::Bool=false)
    g = RandomText(rng, Ref(size), Ref(0), Growing[], clocks, throws, Ref(""))
    top = Place(Any[], true, nothing, [("%c", :Bool), ("%d", :Bool), ("%n", :Int), ("%k", :Int)], "", false)
    rows!(g, top, size, 3)
    x = addrow!(g, top, :Int, "call mix($(pick!(g, top, :Int)), $(pick!(g, top, :Int)))")
    push!(top.lines, "return $x")
    return HEADER * sprint(showlines, top.lines) * "}"
end
function randomunordered(seed::Int; kw...)
    rng = Xoshiro(seed)
    clocks = seed % 3 == 0
    text = randomtext(rng; size=rand(rng, 4:40), clocks, throws=seed % 4 == 0)
    ir = program(text; columns=clocks ? [clockcolumn()] : Column[], widen=seed % 5 == 0)
    ticks = inputs([(rand(rng, Bool), rand(rng, Bool), rand(rng, 0:9), rand(rng, 0:9)) for _ in 1:3])
    return mark!(shufflebody(rng, ir)), ticks
end
