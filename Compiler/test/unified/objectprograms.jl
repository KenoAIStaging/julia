# This file is a part of Julia. License is MIT: https://julialang.org/license

###################
# random programs #
###################

# As in `programs.jl`, but about objects that do not change: tuples, `Two` with or without its second field, unions with
# `nothing`, through all sorts of joins, compared, narrowed and read.
const TYPES = Any[Int, Nothing, Tuple{Int}, Tuple{Any,Int}, Two]
const COLUMNS = Any[Int, Two, Any, Tuple{Any,Int}, Union{Nothing,Tuple{Any,Int}}, Union{Nothing,Two}, Union{Tuple{Int},Two}, Union{Int,Nothing,Tuple{Int}}]
several(xs...) = (event(:several, xs...); length(xs))
isstring(@nospecialize(x)) = x isa String

mutable struct ObjectProgrammer
    const rng::Xoshiro
    const b::Builder
    const marks::Bool
    budget::Int
    vals::Vector{Tuple{Operand,Any}}
    around::Vector{Tuple{Int,Vector{Any}}} # operations that an `exit` may leave, with the types of the `out`s
end
chance(g::ObjectProgrammer, x) = rand(g.rng) < x
function given!(g::ObjectProgrammer, @nospecialize(T), f, xs...)
    x = emit!(g.b, K_CALL, literalval!(g.b, f), xs...; type=T)
    push!(g.vals, (x, T))
    return x
end
function value!(g::ObjectProgrammer, @nospecialize(T))
    if chance(g, 0.75)
        old = filter(v -> v[2] <: T, g.vals)
        isempty(old) || return rand(g.rng, old[max(1, end - 5):end])[1]
    end
    b = g.b
    T === Any && (T = rand(g.rng, TYPES))
    T isa Union && (T = rand(g.rng, Base.uniontypes(T)))
    T === Int && return literalval!(b, rand(g.rng, 0:9))
    T === Nothing && return literalval!(b, nothing)
    T === Tuple{Int} && return given!(g, T, tuple, value!(g, Int))
    T === Tuple{Any,Int} && return given!(g, T, tuple, value!(g, Any), value!(g, Int))
    xs = [value!(g, Any) for _ in 1:(g.marks || chance(g, 0.7) ? 2 : 1)]
    x = emit!(b, K_NEW, literalval!(b, Two), xs...; type=Two, flag=NOTHROW | EFFECT_FREE)
    push!(g.vals, (x, Two))
    return x
end
typeofvalue(g::ObjectProgrammer, x::Operand) = isliteral(x) ? typeof(literal(g.b.ir.body, x)) : rowtype(g.b.ir, rowof(x))
"Look at `x`, whose type is `T`."
function look!(g::ObjectProgrammer, x::Operand, @nospecialize(T))
    b = g.b
    lit(v) = literalval!(b, v)
    if T <: Int || chance(g, 0.15)
        given!(g, Int, note, x)
    elseif T <: Union{Tuple,Two}
        T isa Union && return look!(g, x, Any)
        k = rand(g.rng, 1:fieldcount(T))
        y = given!(g, fieldtype(T, k), getfield, x, lit(T === Two && chance(g, 0.5) ? (:a, :b)[k] : k))
        chance(g, 0.7) && look!(g, y, fieldtype(T, k))
    elseif T === Nothing
    elseif chance(g, 0.4) # compare
        y = chance(g, 0.5) ? given!(g, Bool, ===, x, lit(nothing)) : T isa Union && chance(g, 0.4) && !(Int <: T) ? given!(g, Bool, isdefined, x, lit(1)) :
            given!(g, Bool, isa, x, lit(rand(g.rng, COLUMNS)))
        pop!(g.vals)
        given!(g, Int, note, y)
    else
        M = rand(g.rng, filter(S -> S <: T && S !== Nothing, TYPES))
        if chance(g, 0.2) && !g.marks
            look!(g, given!(g, M, typeassert, x, lit(M)), M)
        else
            c = given!(g, Bool, isa, x, lit(M))
            pop!(g.vals)
            inside!(g, K_IF, (c,), 2, Any[Int]) do k
                if k == 1
                    y = emit!(b, K_REFINE, x; type=M)
                    push!(g.vals, (y, M))
                    look!(g, y, M)
                end
            end
        end
    end
    return
end
"An operation whose regions begin with what `f` appends, and end in `exit`s to it or, but not the last one, further out."
function inside!(f, g::ObjectProgrammer, k::Kind, xs, n::Int, columns::Vector{Any}; rows::Int=0)
    b = g.b
    X, rs = operation!(b, k, n)
    foreach(x -> operand!(b, x), xs)
    push!(g.around, (X, columns))
    for (j, r) in enumerate(rs)
        old, around = copy(g.vals), g.around
        open!(b, r; unordered=g.marks && k !== K_ANYLOOP && chance(g, 0.5))
        isunordered(b) && (g.around = []) # only its own end leaves it
        f(j)
        for _ in 1:rows
            objectrow!(g)
        end
        exit!(g, j == n || isempty(g.around) ? (X, columns) : rand(g.rng, g.around))
        close!(b)
        g.vals, g.around = old, around
    end
    pop!(g.around)
    for T in columns
        push!(g.vals, (emit!(b, K_OUT; type=T), T))
    end
end
function exit!(g::ObjectProgrammer, out::Tuple{Int,Vector{Any}})
    emit!(g.b, K_EXIT, Operand[value!(g, T) for T in out[2]]...; aux=out[1])
end
columns(g::ObjectProgrammer) = Any[rand(g.rng, COLUMNS) for _ in 1:rand(g.rng, 1:2)]
function objectrow!(g::ObjectProgrammer)
    b = g.b
    g.budget -= 1
    x = rand(g.rng)
    if x < 0.35 || g.budget < 0
        look!(g, rand(g.rng, g.vals)...)
    elseif x < 0.45
        value!(g, rand(g.rng, COLUMNS))
    elseif x < 0.6
        S, T = rand(g.rng, COLUMNS), rand(g.rng, COLUMNS)
        c = emit!(b, K_CALL, literalval!(b, test), value!(g, Int); type=Bool)
        x, y = value!(g, S), value!(g, T)
        # Code generation crashes at a `typeassert` that can only fail, but whose type does not say so.
        given!(g, Union{typeofvalue(g, x),typeofvalue(g, y)}, Core.ifelse, c, x, y)
    elseif x < 0.63
        v = given!(g, Core.SimpleVector, Core.svec, value!(g, Any), value!(g, Any))
        pop!(g.vals)
        given!(g, Any, Core._svec_ref, v, literalval!(b, rand(g.rng, 1:2)))
    elseif x < 0.66
        given!(g, Int, Core._apply_iterate, literalval!(b, iterate), literalval!(b, several), value!(g, Tuple{Any,Int}), value!(g, Tuple{Int}))
    elseif x < 0.8
        c = emit!(b, K_CALL, literalval!(b, test), value!(g, Int); type=Bool)
        inside!(_ -> nothing, g, K_IF, (c,), 2, columns(g); rows=rand(g.rng, 0:3))
    elseif x < 0.85
        inside!(_ -> nothing, g, K_BLOCK, (), 1, columns(g); rows=rand(g.rng, 1:4))
    elseif x < 0.88 && !g.marks
        inside!(g, K_TRY, (UNDEF,), 2, columns(g); rows=rand(g.rng, 1:4)) do k
            k == 2 && given!(g, Int, note, emit!(b, K_PARAM))
        end
    else
        # Each region but the last hands on to the next; an `if` in the last goes back to one of them or out.
        n = chance(g, 0.8) ? 1 : 2
        params = [columns(g) for _ in 1:n]
        outs = columns(g)
        xs = Operand[literalval!(b, rand(g.rng, 0:3)); [value!(g, T) for T in params[1]]]
        X, rs = operation!(b, K_ANYLOOP, n)
        foreach(x -> operand!(b, x), xs)
        for (j, r) in enumerate(rs)
            old, around = copy(g.vals), g.around
            open!(b, r)
            count = emit!(b, K_PARAM; type=Int)
            for T in params[j]
                push!(g.vals, (emit!(b, K_PARAM; type=T), T))
            end
            g.around = Any[(X, outs)]
            foreach(_ -> objectrow!(g), 1:rand(g.rng, 1:4))
            left = emit!(b, K_CALL, literalval!(b, >), count, literalval!(b, 0); type=Bool)
            t = rand(g.rng, 1:n)
            op!(b, K_IF, (left,), function (_, _)
                    m = emit!(b, K_CALL, literalval!(b, -), count, literalval!(b, 1); type=Int)
                    inner = copy(g.vals)
                    foreach(_ -> objectrow!(g), 1:rand(g.rng, 0:1))
                    emit!(b, K_CONTINUE, m, Operand[value!(g, T) for T in params[t]]...; aux=rs[t])
                    g.vals = inner
                end, function (_, _)
                    emit!(b, K_EXIT, Operand[value!(g, T) for T in outs]...; aux=X)
                end)
            emit!(b, K_UNREACHABLE)
            close!(b)
            g.vals, g.around = old, around
        end
        for T in outs
            push!(g.vals, (emit!(b, K_OUT; type=T), T))
        end
    end
    return
end
"A program with two `Int` parameters behind that for the function."
function objectprogram(rng::Xoshiro, size::Int; marks::Bool=false)
    g = ObjectProgrammer(rng, Builder(; unordered=marks && rand(rng, Bool)), marks, size, [], [])
    emit!(g.b, K_PARAM)
    for _ in 1:2
        push!(g.vals, (emit!(g.b, K_PARAM; type=Int), Int))
    end
    inside!(_ -> nothing, g, K_BLOCK, (), 1, Any[Any]; rows=size)
    emit!(g.b, K_RETURN, g.vals[end][1])
    return finish!(g.b)
end
"`randomruns` for these programs."
function objectruns(pass!, seeds; marks::Bool=false, native::Int=4)
    nrun = nchanged = nthrew = 0
    for seed in seeds
        rng = Xoshiro(seed)
        ir = objectprogram(rng, rand(rng, 3:15); marks)
        problems = verify(ir)
        isempty(problems) || error("seed ", seed, ": ", problems[1])
        args = Any[nothing, rand(rng, 0:9), rand(rng, 0:9)]
        first_ = interpret(ir, args)
        first_.kind === :limit && continue
        function wrong(ir)
            new = try
                runpass(pass!, ir)
            catch e
                return sprint(showerror, e)
            end
            marks || return sameruns(ir, new, (args,); native=seed % native == 0)
            out = interpret(ir, args)
            out.kind === :returned || return nothing
            now = interpret(new, args; seed)
            now.kind === :returned && samevalue(out.value, now.value) &&
                sort!(map(string, out.events)) == sort!(map(string, now.events)) && return nothing
            return "$(out.value), $(out.events) and then $(now.value), $(now.events)"
        end
        d = wrong(ir)
        @test d === nothing
        if d !== nothing
            small = shrink(x -> interpret(x, args).kind in (:returned, :threw) && wrong(x) !== nothing, ir)
            println("seed ", seed, ": ", wrong(small), "\n", shown(small), "becomes\n", try shown(runpass(pass!, small)) catch end)
            break
        end
        nrun += 1
        nthrew += first_.kind === :threw
        nchanged += difference(ir, runpass(pass!, ir)) !== nothing
    end
    return (; run=nrun, changed=nchanged, threw=nthrew)
end
