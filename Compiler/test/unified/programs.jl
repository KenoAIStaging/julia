# This file is a part of Julia. License is MIT: https://julialang.org/license

# Random programs that end, and whose results and events depend on what they did; copies of bodies;
# and making a body small that shows a failure.

#######################
# copies, and smaller #
#######################

"""
    copybody([f,] ir; order, drop, swap, self) -> IR

Copy each row through a `Builder`. `order(rows)` says in which order the rows of an unordered
region stand, each with what belongs to it; `drop(i)` whether row `i` and what is in it is left out,
in which case its uses become a literal; `swap(i)` whether the regions of row `i` change places.
`self`: put a parameter for the function before the others. `f(b, i, operands)` may append rows in
place of row `i`, which is no operation, and return its new value, or `nothing`: then it is copied.
By default the copy is equal to `ir`.
"""
copybody(ir::IR; kw...) = copybody((b, i, xs) -> nothing, ir; kw...)
function copybody(f, ir::IR; order=identity, drop=i -> false, swap=i -> false, self::Bool=false)
    old = ir.body
    new = Builder(emptycopy(ir); unordered=isunordered(old, 1))
    literal!(new, :unused) # so that literals get other numbers
    offset = appendliterals!(new, old)
    map = fill(NOVALUE, nrows(old))
    regionmap = Dict{Int,Int}()
    function moverow(x::Operand)
        isrow(x) || return moved(x, offset)
        map[rowof(x)] === NOVALUE && (map[rowof(x)] = standin!(new))
        return resolve(new, map[rowof(x)])
    end
    function is!(i::Int, x::Operand)
        isstandin(map[i]) && fulfill!(new, map[i], x)
        map[i] = x
    end
    function rest!(i::Int, j::Int) # what a row has besides kind, type, flags, info and location
        foreach(x -> operand!(new, moverow(x)), operands(old, i))
        columns!(i, j)
    end
    function columns!(i::Int, j::Int)
        for (c, d) in zip(ir.columns, new.ir.columns)
            d.values[j] = c.remap === nothing ? c.values[i] : c.remap(c.values[i], moverow)
        end
    end
    function region!(r::Int)
        foreach(copyrow!, params(old, r))
        is = [i for i in rows(old, r) if !isbinder(kind(old, i))]
        isunordered(old, r) && (is = [order(is[1:end-1]); is[end]])
        for i in is
            if drop(i)
                for d in (hasvalue(kind(old, i)) ? (i:i) : outs(old, i))
                    is!(d, literalval!(new, rowtype(ir, d) === Bool ? false : 0))
                end
            else
                copyrow!(i)
                foreach(copyrow!, outs(old, i))
            end
        end
    end
    function copyrow!(i::Int)
        k = kind(old, i)
        a = aux(old, i)
        a = k === K_CONTINUE ? regionmap[a] : auxkind(k) === AUX_ROW ? rowof(map[a]) : auxkind(k) === AUX_LITERAL ? a + offset : a
        if isoperation(k)
            j, rs = operation!(new, k, length(regions(old, i)), a, rowflag(ir, i), location(old, i))
            settype!(new.ir, j, rowtype(ir, i))
            setinfo!(new.ir, j, rowinfo(ir, i))
            rest!(i, j)
            map[i] = rowval(j) # only for the `aux` of others
            from = swap(i) ? reverse(regions(old, i)) : regions(old, i)
            foreach((r, s) -> regionmap[r] = s, from, rs)
            for (r, s) in zip(from, rs)
                open!(new, s; unordered=isunordered(old, r))
                region!(r)
                close!(new)
            end
        else
            n = nrows(new.ir.body)
            x = isbinder(k) || isterminator(k) ? nothing : f(new, i, Operand[moverow(x) for x in operands(old, i)])
            foreach(j -> columns!(i, j), n+1:nrows(new.ir.body))
            x === nothing || return is!(i, x)
            j = row!(new, k, a, rowtype(ir, i), rowflag(ir, i), rowinfo(ir, i), location(old, i))
            rest!(i, j)
            is!(i, rowval(j))
        end
    end
    self && emit!(new, K_PARAM)
    region!(1)
    return finish!(new)
end
"The same body with the rows of its unordered regions in another order."
shufflebody(rng::Xoshiro, ir::IR) = copybody(ir; order = rows -> shuffle(rng, rows))

"""
    shrink(fails, ir) -> IR

A smaller valid body for which `fails(ir)` is still `true`: leaves out rows, whole operations
first, as long as anything can go.
"""
function shrink(fails, ir::IR)
    smaller = true
    while smaller
        smaller = false
        i = 0
        while (i += 1) <= nrows(ir.body)
            k = kind(ir.body, i)
            (isbinder(k) || isterminator(k)) && continue
            new = copybody(ir; drop = ==(i))
            if isempty(verify(new)) && fails(new)
                ir = new
                smaller = true
                i -= 1 # there is another row now
            end
        end
    end
    return ir
end

##############################
# what the programs can call #
##############################

struct Failure <: Exception
    x::Int
end
const VARIABLE = Base.ScopedValues.ScopedValue(-1)
number(x::Int) = x
number(x::Bool) = x ? 11 : 13
number(e::Failure) = e.x + 1
number(@nospecialize(x)) = sizeof(string(nameof(typeof(x))))

note(@nospecialize(x)) = (event(x); number(x))                  # has an effect
mayfail(x::Int) = (event(:mayfail, x); x % 3 == 0 ? throw(Failure(x)) : x + 1)
fail(x::Int) = throw(Failure(x))
mix(x::Int, y::Int) = 31x + y
test(x::Int) = x % 5 < 2
newscope(x::Int) = Base.ScopedValues.Scope(Core.current_scope()::Union{Nothing,Base.ScopedValues.Scope}, VARIABLE => x)
inscopenow() = (event(:scope, VARIABLE[]); VARIABLE[])
ncaught() = (n = length(current_exceptions()); event(:caught, n); n)
const SEVEN = 7

#######################
# generating programs #
#######################

# Values are `Int`s; columns of joins are `:int` or `:maybe`, a value that may be undefined with
# the `Bool` that says so. A `loop` ends because the first parameter of each of its regions counts
# down, and each `continue` stands in an `if` that asks it. Every value has a good chance to be
# seen by an `event`, a condition or a terminator.

struct Around # an operation around the open region
    row::Int
    kind::Kind
    regions::UnitRange{Int}
    params::Vector{Vector{Symbol}} # of each region, without what the operation supplies and the counter
    outs::Vector{Symbol}
    token::Operand
    exited::Base.RefValue{Bool}
    region::Int                    # the one that is open
    counter::Operand               # in the regions of a `loop`
end
mutable struct Programmer
    const rng::Xoshiro
    const b::Builder
    const marks::Bool
    budget::Int
    ints::Vector{Operand}
    maybes::Vector{Tuple{Operand,Operand}}
    boxes::Vector{Operand}
    tokens::Vector{Operand}
    around::Vector{Around}
end
chance(p::Programmer, x) = rand(p.rng) < x
call!(p::Programmer, f, xs...; type=Int, flag=0x00000000) = emit!(p.b, K_CALL, literalval!(p.b, f), xs...; type, flag)
int!(p::Programmer) = isempty(p.ints) || chance(p, 0.1) ? literalval!(p.b, rand(p.rng, 1:9)) :
    p.ints[chance(p, 0.5) ? rand(p.rng, max(1, end - 3):length(p.ints)) : rand(p.rng, eachindex(p.ints))]
newint!(p::Programmer, x::Operand) = (push!(p.ints, x); x)
condition!(p::Programmer) = call!(p, test, int!(p); type=Bool, flag=NOTHROW | EFFECT_FREE)
isordered(p::Programmer) = !isunordered(p.b)

"Values for the columns of a join."
function give!(p::Programmer, columns::Vector{Symbol})
    xs = Operand[]
    for c in columns
        if c === :int
            push!(xs, int!(p))
        elseif !isempty(p.maybes) && chance(p, 0.3)
            append!(xs, rand(p.rng, p.maybes))
        elseif chance(p, 0.5)
            push!(xs, UNDEF, literalval!(p.b, false))
        else
            push!(xs, int!(p), literalval!(p.b, true))
        end
    end
    return xs
end
"And the rows that receive them."
function receive!(p::Programmer, k::Kind, columns::Vector{Symbol})
    new = Operand[]
    for c in columns
        x = emit!(p.b, k; type=Int)
        c === :int ? push!(new, x) : push!(p.maybes, (x, emit!(p.b, k; type=Bool)))
    end
    return new # after all of them, `noticed!` gives them
end
noticed!(p::Programmer, xs::Vector{Operand}) =
    foreach(x -> newint!(p, chance(p, 0.4) ? call!(p, note, x) : x), xs)
somecolumns(p::Programmer) = rand(p.rng, (:int, :int, :maybe), rand(p.rng, 0:2))

"`note(v)` if there is a value."
function ifdefined!(p::Programmer, v::Operand, isdef::Operand)
    b = p.b
    op!(b, K_IF, (isdef,), (X, _) -> emit!(b, K_EXIT, call!(p, note, v); aux=X), (X, _) -> emit!(b, K_EXIT, int!(p); aux=X);
        unordered = [p.marks && chance(p, 0.5) for _ in 1:2])
    return emit!(b, K_OUT; type=Int)
end
"A `stash` to a `try` around this row, often with something behind it that throws."
function stash!(p::Programmer)
    b = p.b
    ts = Around[]
    r = b.region
    for a in Iterators.reverse(p.around)
        isunordered(b.ir.body, r) && break
        a.kind === K_TRY && length(a.regions) == 2 && a.region == first(a.regions) && !isempty(a.params[2]) && push!(ts, a)
        r = parent(b.ir.body, r)
    end
    isempty(ts) && return
    a = rand(p.rng, ts)
    xs = Operand[]
    k = 0
    for c in a.params[2]
        for x in (chance(p, 0.3) ? fill(nothing, c === :int ? 1 : 2) : give!(p, [c]))
            k += 1
            x === nothing || push!(xs, columnval(k), x)
        end
    end
    emit!(b, K_STASH, xs...; aux=a.row)
    chance(p, 0.5) && newint!(p, call!(p, mayfail, int!(p)))
    return
end

function plainrow!(p::Programmer)
    b = p.b
    chance(p, 0.2) && return stash!(p)
    x = rand(p.rng)
    if x < 0.25
        newint!(p, call!(p, mix, int!(p), int!(p); flag=NOTHROW | EFFECT_FREE))
    elseif x < 0.4
        newint!(p, call!(p, note, int!(p)))
    elseif x < 0.48
        any(a -> a.kind === K_TRY, p.around) && !p.marks || chance(p, 0.2) || return
        newint!(p, call!(p, mayfail, int!(p)))
    elseif x < 0.6 && !isempty(p.maybes)
        v, isdef = rand(p.rng, p.maybes)
        if chance(p, 0.3) && !p.marks # which row throws first is open in an unordered region, and it guards nothing
            emit!(b, K_THROW_UNDEF_IF_NOT, isdef; aux=literal!(b, :v))
            newint!(p, call!(p, note, v))
        else
            newint!(p, ifdefined!(p, v, isdef))
        end
    elseif x < 0.64
        newint!(p, emit!(b, K_REFINE, int!(p); type=Int))
    elseif x < 0.67
        newint!(p, emit!(b, K_GETGLOBAL; aux=literal!(b, GlobalRef(@__MODULE__, :SEVEN)), type=Core.Const(7)))
    elseif x < 0.7
        newint!(p, emit!(b, K_INVOKE, literalval!(b, mix), int!(p), int!(p); type=Int, aux=literal!(b, Base.method_instance(mix, (Int, Int)))))
    elseif x < 0.73
        newint!(p, call!(p, ncaught))
    elseif x < 0.76
        newint!(p, call!(p, inscopenow))
    elseif x < 0.86 && !p.marks # memory has an order only there
        if isempty(p.boxes) || chance(p, 0.4)
            push!(p.boxes, emit!(b, K_NEW, literalval!(b, Base.RefValue{Int}), int!(p); type=Base.RefValue{Int}, flag=NOTHROW | EFFECT_FREE))
        elseif chance(p, 0.5)
            call!(p, setfield!, rand(p.rng, p.boxes), literalval!(b, :x), int!(p))
        else
            newint!(p, call!(p, note, call!(p, getfield, rand(p.rng, p.boxes), literalval!(b, :x))))
        end
    elseif x < 0.92 && isordered(p)
        isempty(p.tokens) || chance(p, 0.5) ? push!(p.tokens, emit!(b, K_GC_PRESERVE_BEGIN, int!(p))) :
            emit!(b, K_GC_PRESERVE_END, rand(p.rng, p.tokens))
    else
        newint!(p, call!(p, note, int!(p)))
    end
    return
end

function exit!(p::Programmer, a::Around)
    xs = give!(p, a.outs)
    a.token === NOVALUE || push!(xs, a.token)
    a.exited[] = true
    emit!(p.b, K_EXIT, xs...; aux=a.row)
end
function terminator!(p::Programmer; again::Bool=true)
    b = p.b
    body = b.ir.body
    targets = Around[] # what a jump can name from here
    r = again ? b.region : parent(body, b.region) # from outside of the `if` below
    mayreturn = true
    for a in Iterators.reverse(p.around)
        push!(targets, a)
        r = parent(body, r)
        isunordered(body, r) && (mayreturn = false; break)
    end
    loops = filter(a -> a.kind === K_ANYLOOP, targets)
    x = rand(p.rng)
    if again && x < 0.6 && !isempty(loops) && isordered(p)
        a = rand(p.rng, loops)
        k = rand(p.rng, eachindex(a.regions))
        c = call!(p, >, a.counter, literalval!(b, 0); type=Bool)
        op!(b, K_IF, (c,), function (_, _)
                n = call!(p, -, a.counter, literalval!(b, 1))
                emit!(b, K_CONTINUE, n, give!(p, a.params[k])...; aux=a.regions[k])
            end, (_, _) -> terminator!(p; again=false); unordered = [p.marks && chance(p, 0.3), false])
        emit!(b, K_UNREACHABLE)
    elseif !isempty(targets) && (x < 0.96 || !mayreturn)
        exit!(p, chance(p, 0.8) ? targets[1] : rand(p.rng, targets))
    elseif isordered(p) && x > 0.98
        call!(p, fail, int!(p); type=Union{})
        emit!(b, K_UNREACHABLE)
    else
        x = int!(p)
        for _ in 1:3
            x = call!(p, mix, x, int!(p))
        end
        emit!(b, K_RETURN, x)
    end
    return
end

function programrows!(p::Programmer, depth::Int)
    # Regions with nothing but a terminator are what a translation to jumps treats in a special way.
    n = isempty(p.around) ? rand(p.rng, 4:12) : chance(p, 0.3) ? 0 : rand(p.rng, 1:5)
    for _ in 1:n
        p.budget -= 1
        if depth > 0 && p.budget > 0 && chance(p, 0.4)
            programop!(p, depth - 1) || return
        else
            plainrow!(p)
        end
    end
    terminator!(p)
end

"Append an operation. Returns whether control can get past it."
function programop!(p::Programmer, depth::Int)
    b = p.b
    ordered = isordered(p)
    nloops = count(a -> a.kind === K_ANYLOOP, p.around)
    k = rand(p.rng, nloops < 3 ? (K_BLOCK, K_IF, K_IF, K_ANYLOOP, K_TRY, K_TRY) : (K_BLOCK, K_IF, K_TRY))
    params = Vector{Symbol}[[]]
    xs = Operand[]
    if k === K_IF
        push!(xs, chance(p, 0.02) ? int!(p) : condition!(p)) # an `Int` throws
        params = Vector{Symbol}[[], []]
    elseif k === K_ANYLOOP
        params = [somecolumns(p) for _ in 1:rand(p.rng, (1, 1, 2, 3))]
        xs = [literalval!(b, rand(p.rng, 0:3)); give!(p, params[1])]
    elseif k === K_TRY
        hasscope = chance(p, 0.4)
        push!(xs, hasscope ? call!(p, newscope, int!(p); type=Base.ScopedValues.Scope) : UNDEF)
        if !hasscope || chance(p, 0.8)
            push!(params, rand(p.rng, (:int, :maybe), rand(p.rng, 0:3)))
            append!(xs, give!(p, params[2]))
        end
    end
    token = ordered && !isempty(p.tokens) && chance(p, 0.4) ? rand(p.rng, p.tokens) : NOVALUE
    columns = somecolumns(p)
    X, rs = operation!(b, k, length(params))
    foreach(x -> operand!(b, x), xs)
    exited = Ref(false)
    for (j, r) in enumerate(rs)
        saved = map(copy, (p.ints, p.maybes, p.boxes, p.tokens))
        open!(b, r; unordered = p.marks && k !== K_ANYLOOP && chance(p, ordered ? 0.3 : 0.7))
        isordered(p) || empty!(p.tokens)
        counter = NOVALUE
        if k === K_ANYLOOP
            counter = newint!(p, emit!(b, K_PARAM; type=Int))
        elseif k === K_TRY && j == 2
            e = emit!(b, K_PARAM)
        end
        push!(p.around, Around(X, k, rs, params, columns, token, exited, r, counter))
        new = receive!(p, K_PARAM, params[j])
        k === K_TRY && j == 2 && newint!(p, call!(p, note, e))
        noticed!(p, new)
        if k === K_TRY && j == 2 # look at the state
            foreach(((v, isdef),) -> newint!(p, ifdefined!(p, v, isdef)), p.maybes[length(saved[2])+1:end])
        end
        programrows!(p, depth)
        pop!(p.around)
        close!(b)
        p.ints, p.maybes, p.boxes, p.tokens = saved
    end
    if !exited[]
        # an unordered region goes on, but these rows would wait for a value that never comes
        ordered && emit!(b, K_UNREACHABLE)
        return !ordered
    end
    new = receive!(p, K_OUT, columns)
    token === NOVALUE || push!(p.tokens, emit!(b, K_OUT))
    noticed!(p, new)
    return true
end

"""
    randomprogram(rng, size; marks=false, self=false) -> IR

A valid program with two `Int` parameters, and before them one for the function if `self`. It ends, and uses no undefined value. With `marks`,
some regions are unordered; no rows need each other in a circle then, and unless something throws,
the result does not depend on the order that the interpreter chooses.
"""
function randomprogram(rng::Xoshiro, size::Int; marks::Bool=false, self::Bool=false)
    p = Programmer(rng, Builder(; unordered = marks && rand(rng) < 0.5), marks, size, [], [], [], [], [])
    self && emit!(p.b, K_PARAM)
    foreach(_ -> newint!(p, emit!(p.b, K_PARAM; type=Int)), 1:2)
    programrows!(p, 8)
    return finish!(p.b)
end
