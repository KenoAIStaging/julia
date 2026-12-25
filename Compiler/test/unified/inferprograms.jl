# This file is a part of Julia. License is MIT: https://julialang.org/license

# Programs for inferlib.jl: named ones, each for one rule that inference must not forget, and random ones aimed at the same places.
# A program is the source of one or more functions `f1`, `f2`, ... of `(n::Int, u, v)`, which goes through Julia's own lowering.

"What programs call. This runs natively, and inference knows only what the declarations say."
module Kit
    struct P; a::Union{Int,Nothing,String}; b::Any; end
    struct Q; p::P; n::Int; end
    mutable struct St; const c::Union{Int,Nothing}; m::Any; end
    @noinline maythrow(n) = (n % 5 == 3 && throw(ArgumentError("x")); n)
    @noinline throws(@nospecialize e) = throw(e)
    @noinline maybe(n) = n % 2 == 0 ? n : nothing
    @noinline opaque(n) = Base.inferencebarrier(n % 3 == 0 ? "s" : n % 3 == 1 ? 1.5 : n)
    @noinline isint(@nospecialize x) = x isa Int
    export P, Q, St, maythrow, throws, maybe, opaque, isint
end
"The parent of the modules of all programs, by which `run!` knows them."
module Programs end
isprogram(m::Module) = parentmodule(m) === Programs

const NPROGRAMS = Ref(0)
"A new module with these definitions."
function load(defs)
    name = Symbol(:Program, NPROGRAMS[] += 1)
    kit, lib = Kit, @__MODULE__
    head = :(using Base: Base; const Kit = $kit; const event = $event; const clock = $clock)
    m = Core.eval(Programs, Expr(:toplevel, Expr(:module, true, name, Expr(:block, head, Expr(:using, Expr(:., :., :Kit))))))
    m = Base.invokelatest(getglobal, Programs, name)::Module
    foreach(d -> Core.eval(m, d), defs)
    return m
end

const INPUTS = Any[(n, u, v) for n in (0, 1, 2, 3, 4, 7) for (u, v) in ((1, 2), (nothing, "q"), ("a", 3), (Kit.P(1, "f"), nothing), (Kit.Q(Kit.P(nothing, 1), 2), 4),
    ((3, "x"), 1.5), (true, :s))]
push!(INPUTS, (2, Kit.St(1, 2), nothing), (4, Kit.St(nothing, "m"), 1))
const SIGNATURES = Any[(Int, Any, Any), (Int, Union{Int,Nothing}, Union{Int,String}), (Int, Int, Int), (Int, Union{Int,String,Kit.P}, Any)]

function inferall(s::Session, m::Module, signatures)
    Base.invokelatest() do
        fs = [getglobal(m, name) for name in (:f1, :f2, :f3) if isdefined(m, name)]
        for f in fs, sig in signatures
            hasmethod(f, sig) && infer(s, f, sig)
        end
        return fs
    end
end
"Infer all functions of a program and run them. New faults are in `s.faults`."
function check!(s::Session, defs; inputs=INPUTS, signatures=SIGNATURES, bodies::Bool=false)
    if s.fixpoint
        s.warm = false
        inferall(s, load(defs), signatures)
        s.warm = true
    end
    m = load(defs)
    n = length(s.faults)
    Base.invokelatest() do
        fs = inferall(s, m, signatures)
        for f in fs, (k, x) in enumerate(inputs)
            # a call with the types of the values, where more is known, for some of them
            k % 7 == 1 && infer(s, f, map(Core.Typeof, x))
            hasmethod(f, map(Core.Typeof, x)) && run!(s, f, fresh(x)...)
        end
        bodies && for f in fs, sig in signatures[1:2]
            hasmethod(f, sig) && checkbodies!(s, f, sig, inputs)
        end
    end
    return s.faults[n+1:end]
end

#########
# named #
#########

"`look(k, x)` in a program: see `@look`. Without `loud` it has no effect."
function looks(@nospecialize(ex); loud::Bool=true)
    ex isa Expr || return ex
    if ex.head === :call && ex.args[1] === :look
        x = :(Core.typeassert($(looks(ex.args[3]; loud)), Any))
        return loud ? :(event($(ex.args[2]), $x)) : x
    end
    return Expr(ex.head, Any[looks(x; loud) for x in ex.args]...)
end
define(name::Symbol, body) = Expr(:function, :($name(n::Int, u, v)), body)

"One function `f1` with this body, or whole definitions."
struct Case
    name::Symbol
    rule::String
    defs::Vector{Any}
    master::Vector{Symbol} # what master gets wrong here
    shared::Vector{Symbol} # what both get wrong, since the reason is in code that both use
end
const CASES = Case[]
case!(name, rule, body::Expr, more...; master=Symbol[], shared=Symbol[]) = push!(CASES, Case(name, rule, Any[define(:f1, looks(body)), map(looks, more)...], master, shared))

# The numbers are those of the rules at the start of `Compiler/src/regions/environment.jl`.
case!(:carried_test, "2: a carried `Bool` that is about the variable of the round before", quote
    p = u; c = false; i = 0
    while i < n
        if c; look(1, p); end
        c = p isa Int
        i += 1
        p = i % 2 == 0 ? u : "s"
    end
end)
case!(:carried_by_for, "2: the same with `for`; inferred as `Int64`, but `\"a\"`", quote
    c = false; y = 0
    for x in Any[u, v, "a", n]
        c && (y = x)
        c = x isa Int
    end
    return y
end)
case!(:same_until_later, "5: conditions about two variables meet, which are the same until the end of the loop is seen", quote
    y = u; r = nothing; i = n
    while i > 0
        if isodd(i)
            c = u isa Int
        else
            c = y isa Int
        end
        if c
            look(1, y)
            r = y
        end
        y = v
        i -= 1
    end
    return r
end)
case!(:carried_out, "2: a condition about a variable of the loop leaves the loop", quote
    c = false; x = u; i = 0
    while true
        x = i % 2 == 0 ? v : u
        c = x isa Int
        i += 1
        i > n && break
        x = "t"
    end
    if c; look(1, x); else; look(2, x); end
    return c ? x : nothing
end)
case!(:carried_out_twice, "2: out of two loops at once", quote
    c = false; x = u; i = 0
    while i < 3
        while true
            c = x isa Int
            i += 1
            i > n && @goto out
            x = opaque(i)
            i % 2 == 0 && break
        end
        if c; look(1, x); end
        x = v
    end
    @label out
    if c; look(2, x); end
    return x
end)
case!(:carried_isdefined, "2, 4: `@isdefined` of the round before", quote
    local x; c = false; i = 0
    while i < n
        if c; look(1, x); end
        c = @isdefined(x)
        if i % 2 == 0; x = i == 0 ? u : "s"; end
        i += 1
    end
    c && look(2, x)
    @isdefined(x) && look(3, x)
end)
case!(:carried_field, "2, 3: a condition about a field of the object of the round before", quote
    t = Kit.P(maybe(n), u); c = false; i = 0
    while i < n
        if c; look(1, t.a); look(2, t); end
        c = t.a isa Int
        t = Kit.P(i % 2 == 0 ? "s" : i, v)
        i += 1
    end
    c && look(3, t.a)
end)
case!(:carried_equal, "2: the same with `===`", quote
    x = u; c = false; i = 0
    while i < n
        if c; look(1, x); end
        c = x === nothing
        x = i % 2 == 0 ? nothing : v
        i += 1
    end
    if c; look(2, x); end
end)
case!(:hidden_dependency, "6: a refinement reads the type of an object that is no operand", quote
    t = (v, 2); i = 0
    while i < n
        a = t[1]; c = a isa Int
        if i % 2 == 0; look(1, i); end
        if c; look(2, t[2]); end
        t = (v, "s"); i += 1
    end
end)
case!(:hidden_dependency_widens, "6", quote
    t = (v, 2); i = 0
    while i < n
        a = t[1]; c = a isa Int
        if i % 2 == 0; look(1, i); end
        if c; look(2, t[2]); end
        t = (v, n); i += 1
    end
end)
case!(:hidden_stash_read, "6: the row that throws reads `z` only through the stash; this crashed", quote
    z = 0; i = 0
    while i < n
        try
            if i % 2 == 0; end
            maythrow(n)
            z = "s"
            maythrow(n + 1)
        catch
            look(1, z)
        end
        z = nothing; i += 1
    end
end)
case!(:hidden_stash_reached_later, "6: the stash is reached after the row that throws was visited", quote
    z = 0; i = 0; c = false
    try
        while i < n
            maythrow(i + 1)
            if c; z = u; end
            c = i > 0
            i += 1
        end
        maythrow(n + 1)
    catch
        look(1, z); look(2, c); look(3, i)
    end
    return z
end)
case!(:test_not_news, "an absent fact means that nothing is known", quote
    p = 1; i = 0
    while i < n
        if p isa Int; look(1, p); if i > 1; look(2, p); end; end
        p = i % 2 == 0 ? u : 1; i += 1
    end
end)
case!(:fact_on_one_side, "a fact that only one side of a join has must go", quote
    x = u
    if n > 2
        x isa Int || return 0
        look(1, x)
    end
    look(2, x)
    return x
end)
case!(:two_copies, "2: two binders get the value that a condition is about", quote
    a = u; b = a
    if n > 2; a = v; b = a; end
    if a isa Int; look(1, a); look(2, b); end
end)
case!(:two_copies_part, "2: the condition is joined with one about another of the binders", quote
    if n > 2; a = u; b = v; c = a isa Int; else; a = v; b = u; c = b isa Int; end
    if c; look(1, a); look(2, b); end
end)
case!(:rekey, "2: a value and a condition about it are joined together", quote
    if n > 2; a = u; c = a isa Int; else; a = v; c = a isa Int; end
    if c; look(1, a); end
end)
case!(:known_outcomes, "2: two conditions that are both known to be `false`, about different values", quote
    p = u === nothing
    d = opaque(n)
    if d isa Int; p = d === nothing; end
    if !p; look(1, d); end
    return p ? 0 : d
end)
case!(:known_outcomes_loop, "2: the same round a loop", quote
    p = u === nothing; d = opaque(n); i = 0
    while i < 3
        if d isa Int; p = d === nothing; end
        d = opaque(n + i)
        if !p; look(1, d); end
        i += 1
    end
    return p ? 0 : d
end)
case!(:rekey_loop, "2", quote
    a = u; c = a isa Int; i = 0
    while i < n
        if c; look(1, a); end
        a = i % 2 == 0 ? v : u; c = a isa Int; i += 1
    end
end)
case!(:rekey_swap, "2: the two values change places in each round, and the condition does not", quote
    a = u; b = v; c = a isa Int; i = 0
    while i < n
        if c; look(1, a); look(2, b); end
        a, b = b, a
        i += 1
    end
end)
case!(:rekey_return, "2: only arguments can be the subject in a result", quote
    if n > 2; a = u; else; a = v; end
    c = a isa Int; if n == 4; i = 1; end
    if c; look(1, a); end
    return c
end)
case!(:returned_condition, "2: the caller learns something about its argument, but not if that was assigned", quote
    x = u
    c = f2(n, x, v); if c; look(1, x); else; look(2, x); end
    c = f3(n, x, v); if c; look(3, x); else; look(4, x); end
end, :(f2(n, u, v) = u isa Int), :(function f3(n, u, v); u = v; return u isa Int; end))
case!(:typed_local, "5: the only live arm passes the argument itself", quote
    local x::Union{Int,Nothing} = v isa Int ? v : nothing
    if x === nothing; look(1, v); else; look(2, v); look(3, x); end
    if v isa Int; look(4, x); end
end)
case!(:same_then_not, "5: a binder that is one value until the loop comes back", quote
    x = u; i = 0
    while i < n
        if i % 2 == 0; end
        if x isa Int; look(1, u); look(2, x); end
        x = v; i += 1
    end
end)
case!(:same_then_not_inner, "5: the same out of an inner loop", quote
    x = u; i = 0
    while i < n
        j = 0
        while j < 2; j += 1; j == n && (x = v); end
        if x isa String; look(1, u); look(2, x); end
        i += 1
    end
end)
case!(:mutable_field, "3: a field that can change is no alias", quote
    s = Kit.St(maybe(n), u)
    m = s.m
    c = m isa Int
    s.m = v
    if c; look(1, s.m); look(2, m); end
    a = s.c
    if a === nothing; look(3, s.c); else; look(4, s.c); end
end)
case!(:field_of_field, "3: recursion through fields", quote
    q = Kit.Q(Kit.P(maybe(n), v), n); a = q.p.a
    if a === nothing; look(1, q.p.a); else; look(2, q.p.a); look(3, a); end
end)
case!(:field_of_argument, "3: with an object that comes from outside", quote
    if u isa Kit.Q
        a = u.p.a; b = u.p
        if a isa Int; look(1, u.p.a); look(2, b); look(3, b.a); else; look(4, u.p); look(5, b.a); end
    end
end)
case!(:nonconst_global, "3: a global that is loaded twice is two values", quote
    global GGG = u
    l = GGG
    if l isa Int; global GGG = v; look(1, l); look(2, GGG); end
end)
case!(:condition_refined, "4: the flag is known where it was tested, and again where it is tested the other way", quote
    c = u isa Int
    d = c
    if c; look(1, d); look(2, c); d || look(3, u); else; look(4, d); look(5, u); end
    e = !c
    if e; look(6, u); else; look(7, u); end
end)
case!(:saved_across_join, "4", quote
    c = u isa Int; if n > 2; i = 1 else i = 2 end
    if c; look(1, u); end
    d = c; if d; look(2, u); end
    if !d; look(3, u); end
end)
case!(:undefined_use, "4: behind a use that did not throw the variable is defined", quote
    local x
    n > 2 && (x = u)
    look(1, x)
    look(2, @isdefined(x))
    return x
end)
case!(:stash_refined, "7: a refinement where it throws", quote
    x = maybe(n)
    try
        if x === nothing; maythrow(n + 1); x = 1; end
        maythrow(n); look(1, x)
    catch
        look(2, x)
    end
    look(3, x)
end)
case!(:stash_only_int_throws, "7", quote
    x = u
    try
        x isa Int || return 0
        maythrow(n); x = "a"
    catch
        look(1, x)
    end
    look(2, x)
end)
case!(:stash_again, "7: each of three values can be current", quote
    x = nothing
    try
        x = 1; maythrow(n); x = "a"; maythrow(n + 1); x = 2.5
    catch
        look(1, x)
    end
    look(2, x)
end)
case!(:stash_in_an_arm, "7: behind the `if` either stash can be current; inferred as `Int64`, but `\"s\"`", quote
    x = 1
    try
        if n > 2; x = "s"; end
        maythrow(n)
    catch
        look(1, x)
        return x
    end
    return nothing
end)
case!(:stash_in_a_loop, "7: the stash of the round before", quote
    x = 1; i = 0
    try
        while i < n
            maythrow(i)
            x = i == 1 ? "s" : u
            i += 1
        end
    catch
        look(1, x); look(2, i)
    end
end)
case!(:two_stashes, "7: two assignments in a row, and only then something that throws", quote
    x = 0; z = 0
    try
        x = u; z = v; maythrow(n)
    catch
        look(1, x); look(2, z)
        return (x, z)
    end
end)
case!(:condition_into_handler, "7: a parameter of a handler is not the subject of a condition", quote
    x = u; c = x isa Int
    try
        c = x isa Int
        maythrow(n)
        x = v                  # `c` is still about the older `x`
        maythrow(n + 1)
        c = x isa Int
        maythrow(n + 2)
    catch
        if c; look(1, x); else; look(2, x); end
    end
    if c; look(3, x); end
end)
case!(:condition_inside_into_handler, "7: the subject stands in the body, and neither it nor the parameter for `x` is what `c` is about", quote
    x = 0; c = false; i = 0
    try
        while i < 4
            x = opaque(i + n)
            c = x isa Int
            maythrow(i + n)
            x = i % 2 == 0 ? u : "s"
            maythrow(i + n + 1)
            i += 1
        end
    catch
        if c; look(1, x); else; look(2, x); end
        c || look(3, x)
        return c ? x : nothing
    end
    if c; look(4, x); end
end)
case!(:condition_into_nested_handler, "7: the same through two handlers", quote
    x = u; c = false
    try
        try
            x = opaque(n); c = x isa Int
            maythrow(n)
            x = v
            maythrow(n + 1)
        catch
            if c; look(1, x); end
            c = x isa String
            maythrow(n + 2)
            x = opaque(n + 1)
            maythrow(n + 3); maythrow(n + 4); maythrow(n)
        end
        x = 1.5
        maythrow(n + 2)
    catch
        if c; look(2, x); else; look(3, x); end
    end
    if c; look(4, x); end
    return x
end)
case!(:condition_outside_into_handler, "7: here the subject stands before the `try`, and the variable does not", quote
    x = u; c = x isa Int
    try
        maythrow(n)
        x = "s"
        maythrow(n + 1)
    catch
        if c; look(1, x); look(2, u); end
    end
    if c; look(3, x); look(4, u); end
end)
case!(:defined_handler, "7: undefined until the stash", quote
    local x1
    try
        maythrow(n); x1 = n; maythrow(n + 1)
    catch
        @isdefined(x1) && look(1, x1)
    end
    @isdefined(x1) && look(2, x1)
end)
case!(:undef_always, "a parameter of type `Union{}` does not end control flow", quote
    local x1
    try; maythrow(n)
    catch; @isdefined(x1) && look(1, x1); look(2, n)
    end
    look(3, n)
end)
case!(:nested_try, "7: the state of the outer `try` goes through the inner handler", quote
    x = 0; y = nothing
    try
        x = "o"
        try; x = u; maythrow(n); y = 1
        catch; look(1, x); y = "h"; maythrow(n + 4); x = 1
        end
        look(2, y); maythrow(n + 1)
    catch; look(3, x); look(4, y)
    end
    look(5, x)
end)
case!(:nested_try_inner_state, "7: a stash in the inner body, and the throw in the inner handler", quote
    x = 0; y = 0; z = 0
    try
        try
            x = "a"; maythrow(n); y = u; z = v; maythrow(n + 1); x = nothing; maythrow(n + 2)
        catch
            look(1, x); look(2, y); look(3, z)
            z = :h
            maythrow(n + 1); maythrow(n)
            y = 2.5
            throws(ArgumentError("y"))
        end
    catch
        look(4, x); look(5, y); look(6, z)
    end
    return (x, y, z)
end)
case!(:nested_try_loop, "7: three `try`s and a loop", quote
    x = 0; y = 0; i = 0
    while i < 4
        i += 1
        try
            x = i == 2 ? u : x
            try
                y = x
                try; maythrow(n + i); x = "3"; maythrow(n + 2i); catch; look(1, x); look(2, y); y = nothing; maythrow(n + 3i); end
                x = :s
                maythrow(i)
            catch; look(3, x); look(4, y); maythrow(n + i + 1); y = "c"; end
            maythrow(n)
        catch; look(5, x); look(6, y); i == 3 && continue; x = 1.5; end
        look(7, x); look(8, y)
    end
end)
case!(:try_left_early, "7: `break` and `return` out of a `try`", quote
    x = u; i = 0
    while true
        i += 1
        try
            x = i == 1 ? "s" : v
            i > n && break
            maythrow(i)
            i == 2 && return x
            x = nothing
            maythrow(i + 1)
        catch
            look(1, x)
            x = 1
            continue
        end
        look(2, x)
    end
    look(3, x)
end)
case!(:finally, "7: a `finally` runs after each way out", quote
    x = u; i = 0
    try
        try
            maythrow(n); x = "s"; maythrow(n + 1)
            n == 4 && return x
            x = 1
        finally
            look(1, x); i = x
        end
    catch
        look(2, x); look(3, i)
    end
    return i
end)
case!(:exception_type, "the type of the exception, and of the one around it", quote
    try
        try
            n > 3 && throws(DomainError(n))
            u + v
        catch e
            look(1, e)
            e isa DomainError && rethrow()
            n == 2 && throws(KeyError(u))
            e = nothing
        end
        look(2, u)
    catch e
        look(3, e)
    end
end)
case!(:narrow_exception, "only the types of what can be thrown", quote
    try
        n > 3 && throw(DomainError(n, "a"))
        n > 1 && throw(BoundsError())
    catch e
        look(1, e)
        return e
    end
end)
case!(:not_a_bool, "a condition that is no `Bool` throws", quote
    try
        if u; look(1, u); else; look(2, u); end
    catch e
        look(3, e); look(4, u)
    end
    v ? 1 : 2
end)
case!(:recursion_throws_into_handler, "that the recursive call throws is known only when the handler already expects anything", quote
    b = "x"
    try
        b = n > 0 ? f1(n - 1, u, v) : 1
        opaque(n)
    catch
        look(1, b)
        return throws(b)
    end
    error("end")
end; master=[:value])
case!(:stale_nothrow, "a condition that is a `Bool` only in the first round", quote
    c = true; i = 0
    while i < n
        c ? nothing : nothing
        c = u; i += 1
    end
    return 1
end; master=[:inferred_code, :row_nothrow])
case!(:exception_not_consistent, "7: the caught exception is not `:consistent`", quote
    try
        maythrow(n)
        return 0
    catch e
        return e
    end
end)
case!(:clock_in_loop, "`:consistent`: the condition of a loop depends on the clock", quote
    i = 0
    while clock() % 5 > i; i += 1; end
    return i
end)
case!(:clock_decides, "`:consistent`: which value is returned depends on the clock", quote
    x = clock() % 2 == 0 ? 1 : 2
    return x
end)
case!(:clock_undefined, "`:consistent`: whether a variable is defined depends on the clock", quote
    local x
    clock() % 2 == 0 && (x = 1)
    return @isdefined(x)
end)
case!(:self_recursive, "a cycle of one frame, with a type that widens", quote
    n <= 0 && return u
    x = f1(n - 1, v, u)
    look(1, x)
    if x isa Int; look(2, x); return x + 1; end
    return n % 2 == 0 ? (x,) : x
end)
case!(:cycle_of_two, "a cycle of two frames; the later result reaches the first", quote
    n <= 0 && return u
    c = false; x = 0
    for i in 1:2
        c && look(1, x)
        x = f2(n - 1, v, x)
        c = x isa Int
    end
    look(2, x)
    return x
end, :(function f2(n::Int, u, v)
    n <= 0 && return nothing
    y = 0
    try; y = f1(n - 1, u, v); maythrow(n); y = "s"; maythrow(n + 1)
    catch; look(1, y); return y; end
    return y isa Int ? v : y
end))
case!(:recursion_in_condition, "a cycle whose result is a condition", quote
    n <= 0 && return u isa Int
    c = f1(n - 1, u, v)
    if c; look(1, u); else; look(2, u); end
    return c
end)
case!(:union_widens, "a union that gets too large, and a tuple that grows", quote
    x = u; t = (); i = 0
    while i < n
        x = i == 0 ? 1 : i == 1 ? "s" : i == 2 ? nothing : i == 3 ? :s : 1.5
        t = i % 2 == 0 ? (t, x) : (x,)
        x isa Union{Int,Nothing} && look(1, x)
        t isa Tuple{Any,Any} && look(2, t[1])
        i += 1
    end
    look(3, x); look(4, t)
end)
case!(:two_headers, "a loop with two ways in", quote
    x = u; i = 0; c = false
    n > 2 && @goto second
    @label first
    i += 1
    if c; look(1, x); end
    x = i % 2 == 0 ? v : "f"
    c = x isa Int
    @label second
    if c; look(2, x); end
    c = x isa String
    if c; look(3, x); end
    i += 1
    x = opaque(i)
    i < 6 && @goto first
    if c; look(4, x); end
    return x
end)

case!(:same_changes_late, "5, 6: `c` is about `u`, on one edge only as long as `x` is the same; that ends after the edge was followed, and nothing else on the way to it changes", quote
    x = u; i = n - n; e = false
    @label again
    i += 1
    d = x isa Int
    if i == 2; look(9, i); end
    if i > 3; c = u isa Int; else; c = d; end
    if c; look(1, u); look(2, x); end
    i > n && return i
    if e; x = v; @goto again; end
    e = true
    @goto again
end)
case!(:three_continues, "7: three values come to the start of a loop inside of a `try`", quote
    x = 1; i = 0
    try
        @label top
        i += 1
        maythrow(n + i)
        if i == 1
            x = "a"
            @goto top
        end
        if i == 2
            x = :s
            @goto top
        end
    catch
        look(1, x)
    end
end)
case!(:two_headers_in_try, "7: a loop with two headers inside of a `try` sets a variable of the handler", quote
    x = 1; i = 0
    try
        u isa Int && @goto b
        @label a
        i += 1
        maythrow(n + i)
        x = "a"
        @label b
        i += 1
        maythrow(n + i)
        x = :s
        i < 6 && @goto a
    catch
        look(1, x)
    end
end)
case!(:call_says_no_more, "a call says something about its operand on the first visit, and nothing on a later one", quote
    x = n > 2 ? nothing : 1
    for i in 1:3
        g(x)
        if x isa Int; look(1, x); else; look(2, x); end
        x = v
    end
end, :(g(x::Int) = 1), :(g(x::String) = 2), :(g(x::Float64) = 3), :(g(x::Symbol) = 4))
case!(:object_until_later, "5, 6: what a condition about a field says of the object follows from another variable, which is the same in the first round", quote
    s = wrap(1); o = s; i = 0
    while i < n
        i += 1
        c = false
        if i < 9
            d = o.a isa Int
            if s isa W{Int} # and so is `o`, in the first round
                c = d
                @goto done
            end
            maythrow(i)
        end
        @label done
        if c; look(1, o); look(2, o.b); end
        o = wrap("s")
    end
end, :(struct W{T}; a::Any; b::T; end), :(@noinline wrap(x)::W = Base.inferencebarrier(W(1, x))))
case!(:handler_knows, "7: what a call that threw would have told of its operand is not true in the handler", quote
    x = u
    try
        x::Int
        x = 1
    catch
        look(1, u); look(2, x)
        return u isa String ? u : 0
    end
    return x
end, :(function f2(n, u, v)
    o = Kit.P(1, u)
    try
        o.b::Int
    catch
        look(1, o.b)
        return o
    end
    return 1
end))
case!(:two_fields, "3: what is known of one field says nothing about another one of the same object", quote
    o = u::Kit.P
    a = o.a; b = o.b
    if a isa Int; look(1, b); look(2, o); return b; end
    if b isa String; look(3, a); return a; end
    return (a, b)
end, :(function f2(n, u, v)
    o = (u, v)
    a = o[1]; b = o[2]
    o[1] isa Int && (look(1, b); return b)
    return a
end))
case!(:scope_changes, "each round of the loop brings another scope to the same `try`", quote
    r = nothing; i = 0; scope = 1
    while i < n
        i += 1
        r = $(Expr(:tryfinally, :(s = Core.current_scope(); s), nothing, :scope))
        scope = "s"
    end
    return r
end)
case!(:late_exception, "6: the type of an exception grows in the second round, and nothing else in the handler does", quote
    x = 1; i = 0
    while i < 3
        i += 1
        try
            n === 3 && throw(x isa Int ? ErrorException("c") : ErrorException("d"))
        catch e
            look(1, e)
        end
        x = "s"
    end
end)
case!(:late_stash, "6, 7: a value for the handler that is reached only in the second round", quote
    x = u; k = 0
    try
        while true
            k += 1
            maythrow(n + k)
            if k == 2; x = v; end
            k > 4 && break
        end
    catch
        look(1, x)
        return x
    end
    return k
end)
case!(:late_exit, "7: the arm that brings a value for the handler is reached only in the second round", quote
    x = "s"; y = 1; k = 0
    try
        while k < 4
            k += 1
            if y isa String; x = 1; end
            maythrow(n + k)
            y = "a"
        end
    catch
        look(1, x)
        return x
    end
    return k
end)
case!(:no_end, "a loop that does not end", quote
    i = 0
    while true
        i += 1
        u isa Int && i > n && return i
    end
end)

# `:terminates_locally` can stand for a function or at a loop, that is at the statement that jumps back (R13, 5.2)
const TERMINATES = Any[
    :(Base.@assume_effects :terminates_locally function f1(n::Int, u, v); i = 0; while i < n; i += 1; end; return i; end),
    :(function f2(n::Int, u, v); i = 0; Base.@assume_effects :terminates_locally while i < n; i += 1; end; return i; end),
    :(function f3(n::Int, u, v); i = 0; while i < n; i += 1; end; return i; end)]

# Loops that never end. In most of them the only jump back is also the first row of its region.
const ENDLESS = Any[
    :(function f1(c::Bool); if c; while true; end; end; return 1; end),
    :(function f2(c::Bool); x = 1; while true; x = 2; end; end),
    :(function f3(c::Bool); @label a; @goto a; end),
    :(function f4(c::Bool); @label a; @goto b; @label b; @goto a; end),
    :(function f5(c::Bool); try; while true; end; catch; end; return 1; end),
    :(function f6(c::Bool); while true; while true; end; end; end),
    :(function f7(c::Bool); while true; false && break; end; end),
    :(function f8(c::Bool); @label a; if c; @goto a; else; @goto a; end; end),
    :(function f9(c::Bool); while true; c && continue; end; end)]

##########
# random #
##########

mutable struct Writer
    const rng::Xoshiro
    const functions::Int
    fuel::Int
    looks::Int
    labels::Int
    loops::Vector{Any}      # around here: the label behind it, or `nothing` if no `goto` may go there
    trys::Int
    depth::Int
    const about::Dict{Symbol,Any} # the variable of which a flag says something, the last time that it was set
end
const VALUES = (:a, :b, :c, :d)
const FLAGS = (:p, :q, :r)
const MAYBE = (:x, :y)
pick(g::Writer, xs) = rand(g.rng, xs)
chance(g::Writer, p::Float64) = rand(g.rng) < p

function randomtest(g::Writer, a::Symbol=pick(g, VALUES))
    b, x = pick(g, VALUES), pick(g, MAYBE)
    return pick(g, (:($a isa Int), :($a isa Int), :($a isa String), :($a === nothing), :($a === $b), :($a isa Union{Int,Nothing}), :(!($a isa Int)), :(@isdefined($x)), :(@isdefined($x)),
        :($a isa Kit.P && $a.a isa Int), :($a isa Kit.Q && $a.p.a === nothing), :($a isa Kit.St && $a.c isa Int), :($a isa Tuple{Any,Any} && $a[1] isa Int), :(isint($a)),
        :($(pick(g, FLAGS)) && $a isa Int), :(!$(pick(g, FLAGS))), :(@isdefined($x) && $x isa Int)))
end
condition(g::Writer) = chance(g, 0.45) ? pick(g, FLAGS) : chance(g, 0.3) ? pick(g, (:(i % 2 == 0), :(n > 2), :(i > n), :(isodd(n)))) : randomtest(g)
function anyvalue(g::Writer)
    a, b = pick(g, VALUES), pick(g, VALUES)
    if g.functions > 0 && chance(g, 0.06)
        f = Symbol(:f, rand(g.rng, 1:g.functions))
        return :(n > 0 ? $f(n - 1, $a, $b) : $a)
    end
    return pick(g, (:(maybe(i + $(pick(g, 0:3)))), :(opaque(i + $(pick(g, 0:3)))), pick(g, 0:3), :nothing, "q", :n, :i, a, a, b, :u, :v, :($a isa Int ? $a + 1 : $b), :($a isa Int ? $a : 0),
        :(Kit.P($a isa Union{Int,Nothing,String} ? $a : nothing, $b)), :(Kit.Q(Kit.P(maybe(i), $a), i)), :(Kit.St(maybe(i), $a)), :($a isa Kit.P ? $a.a : $a), :($a isa Kit.Q ? $a.p.a : 1),
        :($a isa Kit.St ? $a.m : 2.5), :(maythrow(i + $(pick(g, 0:4)))), :(($a, $b)), :(($a,)), :($a isa Tuple{Any,Any} ? $a[1] : $a), :($a isa Tuple ? $a : ($a, i)), :($a === $b), pick(g, FLAGS),
        :($a::Union{Int,String}), :($a.a), :(getfield($a, 1)), :(($a, $b)[n]), :(Core.bitcast(Int, $a))))
end
look(g::Writer, x) = (g.looks += 1; :(look($(g.looks), $x)))
function anylook(g::Writer)
    a, x = pick(g, VALUES), pick(g, MAYBE)
    return pick(g, (look(g, a), look(g, a), look(g, pick(g, FLAGS)), :(@isdefined($x) && $(look(g, x))), :($a isa Kit.P && $(look(g, :($a.a)))), :($a isa Kit.Q && $(look(g, :($a.p)))),
        :($a isa Kit.St && $(look(g, :($a.c)))), :($a isa Tuple{Any,Any} && $(look(g, :($a[2])))), look(g, x)))
end
"A flag says something about a variable: about which one, and which of its values?"
function guarded(g::Writer, flag::Symbol=pick(g, FLAGS))
    x = chance(g, 0.75) ? get(g.about, flag, :a) : pick(g, VALUES)
    seen = x in MAYBE ? :(@isdefined($x) && $(look(g, x))) : look(g, x)
    chance(g, 0.3) && x in MAYBE && (seen = look(g, x)) # it was defined when the flag was set
    then = chance(g, 0.3) ? Expr(:block, seen, :($(pick(g, VALUES)) = $x)) : Expr(:block, seen, anylook(g))
    return Expr(:if, flag, then, Expr(:block, x in MAYBE ? look(g, pick(g, VALUES)) : look(g, x)))
end
function setflag(g::Writer)
    flag = pick(g, FLAGS)
    chance(g, 0.1) && return :($flag = $(pick(g, (true, false))))
    if chance(g, 0.2)
        g.about[flag] = x = pick(g, MAYBE)
        return :($flag = @isdefined($x))
    end
    g.about[flag] = x = pick(g, VALUES)
    chance(g, 0.6) && return :($flag = $(pick(g, (:($x isa Int), :($x isa String), :($x === nothing), :(!($x isa Int)), :($x isa Kit.P && $x.a isa Int), :($x isa Tuple{Any,Any} && $x[1] isa Int)))))
    return :($flag = $(randomtest(g, x)))
end
"In some order: a flag is set, the variable that it is about gets another value, and the flag is used."
function stale(g::Writer)
    set = setflag(g)
    flag = set.args[1]
    x = get(g.about, flag, :a)
    parts = Any[set, :($x = $(chance(g, 0.5) ? :(opaque(i + $(pick(g, 0:2)))) : anyvalue(g))), guarded(g, flag)]
    chance(g, 0.4) && push!(parts, :(maythrow(i + $(pick(g, 0:4)))))
    chance(g, 0.3) && push!(parts, Expr(:if, condition(g), block(g)))
    return shuffle!(g.rng, parts)
end

function statement!(g::Writer, out::Vector{Any})
    if chance(g, isempty(g.loops) && g.trys == 0 ? 0.08 : 0.2)
        append!(out, stale(g))
        return nothing
    end
    c = rand(g.rng, 1:30)
    if c <= 7
        push!(out, :($(pick(g, VALUES)) = $(anyvalue(g))))
    elseif c <= 11
        push!(out, setflag(g))
    elseif c <= 13
        push!(out, guarded(g))
    elseif c == 14
        push!(out, anylook(g))
    elseif c == 15
        push!(out, :($(pick(g, MAYBE)) = $(anyvalue(g))))
    elseif c == 16
        push!(out, :($(pick(g, VALUES)) isa Kit.St && ($(pick(g, VALUES)) = 1)))
        a = pick(g, VALUES)
        push!(out, :($a isa Kit.St && ($a.m = $(pick(g, VALUES)))))
    elseif c <= 20 && g.depth < 6
        push!(out, Expr(:if, condition(g), block(g), chance(g, 0.6) ? block(g) : Expr(:block)))
    elseif c <= 23 && g.depth < 5 && length(g.loops) < 3
        j = Symbol(:j, g.labels += 1)
        label = chance(g, 0.5) ? Symbol(:L, j) : nothing
        push!(g.loops, label)
        body = block(g)
        pop!(g.loops)
        head = pick(g, (:($j < 3), :($j < n), :($j < 4 && $(condition(g))), true))
        first = head === true ? Any[:($j > 2 && break)] : Any[]
        push!(out, :($j = 0), Expr(:while, head, Expr(:block, first..., :($j += 1), :(i += 1), body.args...)))
        label === nothing || push!(out, Expr(:symboliclabel, label))
    elseif c <= 25 && !isempty(g.loops)
        labels = filter(!isnothing, g.loops)
        jump = !isempty(labels) && chance(g, 0.5) ? Expr(:symbolicgoto, pick(g, labels)) : g.loops[end] === missing ? :(i += 1) : chance(g, 0.5) ? Expr(:break) : Expr(:continue)
        push!(out, Expr(:if, condition(g), Expr(:block, jump)))
    elseif c <= 28 && g.depth < 5 && g.trys < 3
        final = chance(g, 0.15)
        around = copy(g.loops)
        final && fill!(g.loops, nothing) # no `goto` out of a `try` with `finally`
        g.trys += 1
        body = block(g)
        push!(body.args, :(maythrow(i + $(pick(g, 0:4)))), :($(pick(g, VALUES)) = $(anyvalue(g))), chance(g, 0.5) ? :(maythrow(n)) : guarded(g))
        handler = block(g)
        copyto!(g.loops, around)
        pushfirst!(handler.args, look(g, pick(g, VALUES)), guarded(g), anylook(g))
        g.trys -= 1
        if final
            last = Expr(:block, look(g, pick(g, VALUES)), :($(pick(g, VALUES)) = $(anyvalue(g))))
            push!(out, chance(g, 0.5) ? Expr(:try, body, false, handler, last) : Expr(:try, body, false, false, last))
        else
            push!(out, Expr(:try, body, chance(g, 0.3) ? :e : false, handler))
        end
    elseif c == 29
        push!(out, Expr(:if, condition(g), Expr(:block, Expr(:return, chance(g, 0.3) ? pick(g, FLAGS) : pick(g, VALUES)))))
    else
        push!(out, :(maythrow(i + $(pick(g, 0:4)))))
    end
    return nothing
end
function block(g::Writer)
    g.depth += 1
    out = Any[]
    for _ in 1:rand(g.rng, 1:5)
        (g.fuel -= 1) < 0 && break
        statement!(g, out)
    end
    g.depth -= 1
    return Expr(:block, out...)
end

"""
    randomdefs(seed; fuel)

Definitions of one to three functions. Each third program is quiet: it has no effect, so that the effects that inference
finds say something, and at times it reads the clock.
"""
function randomdefs(seed::Int; fuel::Int=40)
    rng = Xoshiro(seed)
    loud = seed % 3 != 0
    nfunctions = rand(rng, (0, 0, 1, 2, 3))
    defs = Any[]
    for k in 1:max(nfunctions, 1)
        g = Writer(rng, nfunctions, fuel ÷ max(nfunctions, 1) + 8, 0, 0, Any[], 0, 0, Dict{Symbol,Any}())
        body = Any[Expr(:local, :x, :y), :(a = u; b = v; c = maybe(n); d = 0; p = $(rand(rng, (false, :(u isa Int)))); q = true; r = false; i = 0)]
        loud || rand(rng) < 0.7 || push!(body, :(i = clock() % 3))
        g.depth = -1
        while g.fuel > 0
            append!(body, block(g).args)
        end
        push!(body, guarded(g), look(g, pick(g, VALUES)), Expr(:return, pick(g, (:a, :b, :(p ? a : b), :((a, b)), :p, :(a isa Int), :d))))
        push!(defs, define(Symbol(:f, k), looks(Expr(:block, body...); loud)))
    end
    return defs
end

# A second kind of random programs, small and dense: mostly copies of variables, conditions about copies and fields, and changes that come late
# in a loop. A program has the weights of one of the `MIXES`, each for the rules that it is to try. Mistakes of rule 5 that the programs
# above show once in a thousand are seen here once in two hundred.
const MIXES = (
    same     = (copy=9, late=7, flag=6, use=7, field=0, loop=6, try_=0, goto_=2, if_=4, throw_=0, call=1, undef=0, return_=1),
    fields   = (copy=3, late=3, flag=4, use=5, field=8, loop=3, try_=1, goto_=0, if_=3, throw_=1, call=3, undef=0, return_=1),
    handlers = (copy=4, late=3, flag=3, use=4, field=1, loop=3, try_=7, goto_=0, if_=3, throw_=6, call=2, undef=2, return_=1),
    readers  = (copy=4, late=6, flag=5, use=6, field=3, loop=7, try_=2, goto_=2, if_=3, throw_=2, call=3, undef=1, return_=1))
mutable struct DenseWriter
    const rng::Xoshiro
    const weights::NamedTuple
    fuel::Int
    depth::Int
    loops::Int
    trys::Int
    labels::Int
    looks::Int
    const jump::Vector{Bool}   # for each loop around: is `break` allowed
end
const NAMES = (:x, :y, :z)
const CONDITIONS = (:c, :d)
const HELPERS = 6
pick(g::DenseWriter, xs) = rand(g.rng, xs)
chance(g::DenseWriter, p::Float64) = rand(g.rng) < p
look(g::DenseWriter, x) = (g.looks += 1; :(look($(g.looks), $x)))
branch(cond, xs...) = Expr(:if, cond, Expr(:block, xs...))
latetest(g::DenseWriter) = pick(g, (:(i == $(pick(g, 1:4))), :(i > $(pick(g, 1:3))), :(n == $(pick(g, 1:5))), :(n - i == $(pick(g, 1:2))), :(isodd(i + n)), :(i % 3 == 0)))
sometype(g::DenseWriter) = pick(g, (:Int, :String, :Nothing, :(Union{Int,Nothing}), :(Union{Int,String}), :(Kit.P), :(Kit.St)))
helpername(g::DenseWriter) = Symbol(:h, pick(g, 1:HELPERS))
function densevalue(g::DenseWriter)
    a, b = pick(g, NAMES), pick(g, NAMES)
    return pick(g, (a, a, :u, :v, :v, 1, "s", nothing, :(opaque(i + $(pick(g, 0:2)))), :(maybe(i)), :i, :((small($a), small($b))), :(Kit.P(maybe(i), $a)), :(Kit.P(1, $a)),
        :(Kit.Q(Kit.P("k", $a), i)), :(Kit.St(maybe(n), $a)), pick(g, CONDITIONS)))
end
somefield(g::DenseWriter, a) = pick(g, (:($a isa Kit.P ? $a.a : $a), :($a isa Kit.P ? $a.b : $a), :($a isa Kit.Q ? $a.p.b : $a), :($a isa Kit.Q ? $a.p : $a),
    :($a isa Kit.St ? $a.c : $a), :($a isa Kit.St ? $a.m : $a), :($a isa Tuple{Any,Any} ? $a[1] : $a), :($a isa Tuple{Any,Any} ? $a[2] : $a)))
function densetest(g::DenseWriter)
    a, b, c = pick(g, NAMES), pick(g, NAMES), pick(g, CONDITIONS)
    test = pick(g, (:($a isa $(sometype(g))), :($a isa $(sometype(g))), :($a isa Int), :($a === nothing), :($a === $b), :($a !== $b), :($a === 1), :(!($a isa Int)), :(isint($a)),
        :($a isa Kit.P && $a.a isa Int), :($a isa Kit.P && $a.b === $b), :($a isa Kit.Q && $a.p.b isa Int), :($a isa Kit.St && $a.c === nothing), :($a isa Tuple{Any,Any} && $a[1] isa Int),
        :(typeof($a) === Int), :(typeof($a) === typeof($b)), :($(helpername(g))($a, $b) === true), :($(helpername(g))($a, $b) isa Int)))
    chance(g, 0.12) && return :($(latetest(g)) ? $test : $(chance(g, 0.5) ? densetest(g) : c))
    chance(g, 0.21) && return pick(g, (:($c && $test), :($c || $test), :($c === $test)))
    return test
end
function densecondition(g::DenseWriter)
    k = rand(g.rng)
    return k < 0.45 ? pick(g, CONDITIONS) : k < 0.5 ? :(!$(pick(g, CONDITIONS))) : k < 0.75 ? densetest(g) : k < 0.77 ? pick(g, NAMES) : latetest(g)
end
function denseuse(g::DenseWriter)
    a, k = pick(g, NAMES), rand(g.rng)
    k < 0.55 && return look(g, a)
    k < 0.7 && return :(r = $a)
    return look(g, k < 0.8 ? somefield(g, a) : k < 0.9 ? :(($a, $(pick(g, NAMES)))) : pick(g, CONDITIONS))
end
function densethrow(g::DenseWriter)
    a = pick(g, NAMES)
    return pick(g, (:(maythrow(i + $(pick(g, 0:4)))), :(maythrow(n)), :($(latetest(g)) && throw($a)), :($(latetest(g)) && throw(ArgumentError("q"))), :($(latetest(g)) && error("e")),
        :($a::$(sometype(g))), :(Kit.P($a, i)), :(($a, $a)[i]), :(getfield($a, $(pick(g, 1:2)))), :($a.b), :($(pick(g, CONDITIONS)) && throw($a))))
end
function densestatement!(g::DenseWriter, out::Vector{Any})
    a, b, c = pick(g, NAMES), pick(g, NAMES), pick(g, CONDITIONS)
    k, what = rand(g.rng, 1:sum(g.weights)), :none
    for (name, weight) in pairs(g.weights)
        k <= weight && (what = name; break)
        k -= weight
    end
    if what === :copy
        push!(out, :($a = $(chance(g, 0.7) ? b : densevalue(g))))
    elseif what === :late
        push!(out, branch(chance(g, 0.8) ? latetest(g) : densecondition(g), :($a = $(densevalue(g)))))
    elseif what === :flag
        push!(out, :($c = $(chance(g, 0.85) ? densetest(g) : pick(g, (:(!$c), :(!$c), true, false, :c, :d, :x)))))
    elseif what === :use
        push!(out, Expr(:if, chance(g, 0.7) ? c : densecondition(g), Expr(:block, denseuse(g), denseuse(g)), Expr(:block, denseuse(g))))
    elseif what === :field
        push!(out, chance(g, 0.3) ? :($a = $(densevalue(g))) : chance(g, 0.2) ? :($a isa Kit.St && ($a.m = $b)) : :($a = $(somefield(g, b))))
    elseif what === :undef
        o = pick(g, (:s, :t))
        push!(out, pick(g, (:($o = $(densevalue(g))), :($c = @isdefined($o)), branch(:(@isdefined($o)), look(g, o), :($a = $o)), branch(c, look(g, o)),
            branch(latetest(g), :($o = $a)), :($a = $o), :($c = @isdefined($o) && $o isa Int))))
    elseif what === :throw_
        push!(out, densethrow(g))
    elseif what === :call
        f = helpername(g)
        push!(out, pick(g, (:($a = $f($b, $(pick(g, NAMES)))), :($c = $f($a, $b) === true), Expr(:if, :($f($a, $b)::Any === true), Expr(:block, denseuse(g), denseuse(g)), Expr(:block, denseuse(g))),
            :($f($a, $b) isa Int && $(denseuse(g))), :($a = n > 0 ? f1(n - 1, $a, $b) : $b))))
    elseif what === :return_ && g.depth > 0
        push!(out, branch(densecondition(g), Expr(:return, pick(g, (NAMES..., CONDITIONS..., :r)))))
    elseif g.depth >= 3 || g.fuel < 2
        push!(out, denseuse(g))
    elseif what === :if_
        push!(out, Expr(:if, densecondition(g), denseblock(g), chance(g, 0.5) ? denseblock(g) : Expr(:block)))
    elseif what === :loop && g.loops < 2
        k = Symbol(:k, g.labels += 1)
        body = denseloop(g, true)
        chance(g, 0.4) && push!(body.args, branch(densecondition(g), Expr(chance(g, 0.5) ? :break : :continue)), denseuse(g))
        push!(out, :($k = 0), Expr(:while, chance(g, 0.7) ? :($k < $(pick(g, (:n, 3)))) : :($k < 4 && $(densecondition(g))), Expr(:block, :($k += 1), :(i += 1), body.args...)))
    elseif what === :try_ && g.trys < 3
        push!(out, densetry(g))
    elseif what === :goto_ && g.loops < 2
        # a cycle with more than one way in, left after at most five rounds
        k = Symbol(:k, g.labels += 1)
        first_, second, behind = Symbol(k, :first), Symbol(k, :second), Symbol(k, :behind)
        go(l) = Expr(:symbolicgoto, l)
        at(l) = Expr(:symboliclabel, l)
        push!(out, :($k = 0), branch(densecondition(g), go(second)), at(first_), :(i += 1), denseloop(g, false).args..., branch(densecondition(g), go(chance(g, 0.6) ? second : behind)), denseuse(g),
            at(second), denseloop(g, false).args..., :($k += 1), branch(:($k > $(pick(g, 2:5))), go(behind)), branch(densecondition(g), go(first_)), denseloop(g, false).args..., :(i += 1),
            branch(:($k < n), go(chance(g, 0.5) ? first_ : second)), at(behind))
    else
        push!(out, denseuse(g))
    end
    return nothing
end
function denseloop(g::DenseWriter, jump::Bool)
    g.loops += 1
    push!(g.jump, jump)
    body = denseblock(g)
    pop!(g.jump)
    g.loops -= 1
    return body
end
function densetry(g::DenseWriter)
    a, b = pick(g, NAMES), pick(g, NAMES)
    g.trys += 1
    body = denseblock(g)
    insert!(body.args, rand(g.rng, 1:length(body.args)+1), densethrow(g))
    push!(body.args, densethrow(g))
    chance(g, 0.4) && push!(body.args, :($a = $(densevalue(g))))
    handler = denseblock(g)
    pushfirst!(handler.args, look(g, pick(g, NAMES)), denseuse(g))
    named = chance(g, 0.4)
    named && push!(handler.args, look(g, :e), :($a = e))
    chance(g, 0.15) && push!(handler.args, :(rethrow()))
    g.trys -= 1
    chance(g, 0.15) && !any(g.jump) && return Expr(:try, body, false, false, Expr(:block, denseuse(g), :($a = $b)))
    return Expr(:try, body, named ? :e : false, handler)
end
function denseblock(g::DenseWriter)
    g.depth += 1
    out = Any[]
    for _ in 1:rand(g.rng, 1:4)
        (g.fuel -= 1) < 0 && break
        densestatement!(g, out)
    end
    g.depth -= 1
    isempty(out) && push!(out, denseuse(g))
    return Expr(:block, out...)
end
"What a caller can learn from a callee: conditions and fields about either argument, joins, loops and handlers in it."
const HELPERBODIES = Any[:(return a isa Int), :(return b isa Int), :(return !(b isa String)), :(return a isa Kit.P && a.a isa Int), :(return b isa Kit.P ? b.a : a), :(return a isa Kit.P ? a.b : nothing),
    :(return a === b), :(b = a; return b isa Int), :(a = b; return a isa Int), :(return a), :(return b), :(c = a isa Int; if b isa Int; c = b isa Int; end; return c),
    :(r = false; for q in 1:2; r = a isa Int; q == 2 && (a = b); end; return r), :(a isa Int || return false; return b isa Int), :(a isa Int && return true; return b === nothing),
    :(try; a::Int; catch; return false; end; return true), :(c = false; try; c = a isa Int; b::Int; catch; a = b; end; return c), :(a isa Kit.St || return a; return a.c),
    :(o = Kit.P(1, a); return o.b isa Int), :(o = (a, b); return o[2] isa Int), :(b isa Int ? throw(a) : a), :(a isa Int || throw(ArgumentError("h")); return true),
    :(a isa Kit.P || return b; x = a.a; x isa Int && return a.b; return x), :(c = a isa Int; d = b isa Int; return unknown(c) ? c : d)]

"""
    densedefs(seed)

Definitions of `f1` and of the helpers that it calls, for `DENSE_INPUTS` and `DENSE_SIGNATURES`.
"""
function densedefs(seed::Int)
    g = DenseWriter(Xoshiro(seed), MIXES[mod1(seed, length(MIXES))], 0, 0, 0, 0, 0, 0, Bool[])
    g.fuel = rand(g.rng, 8:22)
    loud = seed % 16 < 11
    body = Any[Expr(:local, :s, :t), :(x = u; y = $(pick(g, (:x, :x, :v))); z = $(pick(g, (:u, :v, :x, nothing)))),
        :(r = nothing; i = 0; c = $(pick(g, (false, :(x isa Int), :(y isa Int)))); d = $(pick(g, (false, :(z isa Int)))))]
    g.depth = -1
    while g.fuel > 0
        append!(body, denseblock(g).args)
    end
    push!(body, denseuse(g), Expr(:return, pick(g, (:x, :y, :r, :r, :c, :((x, y, r)), :(c ? x : y), :(d ? y : nothing), :(x isa Int), :(y isa Int)))))
    helpers = Any[looks(Expr(:function, :($(Symbol(:h, k))(a, b)), Expr(:block, pick(g, HELPERBODIES)))) for k in 1:HELPERS]
    return Any[:(small(x) = x isa Union{Tuple,Kit.P,Kit.Q,Kit.St} ? 0 : x), :(unknown(c) = Base.inferencebarrier(true)::Bool), helpers..., define(:f1, looks(Expr(:block, body...); loud))]
end
const DENSE_INPUTS = Any[(n, u, v) for n in (0, 1, 2, 3, 5, 6) for (u, v) in ((1, "b"), ("a", 2), (nothing, 3), (Kit.P(1, "f"), 7), (Kit.P("g", 4), Kit.P(nothing, 5)), (Kit.Q(Kit.P(nothing, 1), 2), "w"),
    (Kit.St(1, "m"), nothing), ((3, "x"), (nothing, 9)), (true, 1), (1, 1))]
const DENSE_SIGNATURES = Any[(Int, Any, Any), (Int, Union{Int,Nothing}, Union{Int,String}), (Int, Int, Any), (Int, Kit.P, Union{Int,String}), (Int, Any, Int)]

##########
# shrink #
##########

"Smaller definitions for which `fails(defs)` still holds: statements are left out, and blocks take the place of what they stand in."
function shrink_source(fails, defs::Vector{Any}; tries::Int=2000)
    changed = true
    while changed && tries > 0
        changed = false
        for (path, y) in smaller(defs)
            (tries -= 1) > 0 || break
            new = replaceat(defs, path, y)
            ok = try fails(new) catch; false end
            ok && (defs = new; changed = true; break)
        end
    end
    return defs
end
function smaller(defs)
    out = Any[]
    todo = Any[(Int[k], d) for (k, d) in enumerate(defs)]
    length(defs) > 1 && for k in 2:length(defs); push!(out, (Int[k], :(nothing))); end
    while !isempty(todo)
        path, x = popfirst!(todo)
        x isa Expr || continue
        if x.head === :block
            for k in eachindex(x.args)
                x.args[k] isa LineNumberNode && continue
                push!(out, (path, Expr(:block, deleteat!(copy(x.args), k)...)))
            end
        elseif x.head in (:if, :while, :try)
            for y in x.args
                y isa Expr && y.head === :block && push!(out, (path, y))
            end
        end
        for (k, y) in enumerate(x.args)
            y isa Expr && push!(todo, ([path; k], y))
        end
    end
    return out
end
replaceat(xs::Vector{Any}, path, y) = (new = copy(xs); new[path[1]] = replaceat(xs[path[1]], path[2:end], y); new)
function replaceat(x::Expr, path, y)
    isempty(path) && return y
    args = copy(x.args)
    args[path[1]] = replaceat(args[path[1]], path[2:end], y)
    return Expr(x.head, args...)
end
replaceat(x, path, y) = y

#########
# edges #
#########

# name, program, signature, change
const CHANGES = [
  (:method,            :(g(x) = 1; f(x) = g(x)), (Int,), :(g(x) = "a")),
  (:more_specific,     :(g(x) = 1; f(x) = g(x)), (Int,), :(g(x::Int) = "a")),
  (:no_method,         :(function g end; f(x) = g(x)), (Int,), :(g(x) = 1)),
  (:const_binding,     :(const A = 1; f(x) = A), (Int,), :(const A = "a")),
  (:const_of_callee,   :(const A = 1; g(x) = A; f(x) = g(x)), (Int,), :(const A = "a")),
  (:const_folded,      :(const A = 1; g(x) = x + 1; f(x) = g(A)), (Int,), :(const A = "a")),
  (:const_field,       :(const A = (a = 1,); g(p) = p.a; h(x) = g(A); f(x) = h(x)), (Int,), :(const A = (a = "a",))),
  (:in_try,            :(const A = 1; g(x) = Base.inferencebarrier(x); f(x) = (try; g(A); catch; rethrow(); end)), (Int,), :(const A = "a")),
  (:undefined_binding, :(f(x) = x > 1 ? 1 : B), (Int,), :(const B = 1)),
  (:isdefined_binding, :(f(x) = @isdefined(B) ? 1 : "a"), (Int,), :(const B = 1)),
  (:constprop,         :(g(b) = b ? h(1) : 2; h(x) = 1; f(x) = g(true)), (Int,), :(h(x) = "a")),
  (:constprop_dead,    :(g(b) = b ? 1 : h(1); h(x) = 1; f(x) = g(false)), (Int,), :(h(x) = "a")),
  (:semi_concrete,     :(h(x) = 1; Base.@assume_effects :foldable g(a, b) = a > 1 ? h(b) : 2; f(x) = g(3, x)), (Int,), :(h(x) = "a")),
  (:cycle,             :(a(n) = n < 1 ? 0 : b(n - 1); b(n) = n < 1 ? c(n) : a(n - 1); c(n) = 1; f(x) = a(x)), (Int,), :(c(n) = "a")),
  (:invoke,            :(g(x::Integer) = 1; f(x) = invoke(g, Tuple{Integer}, x)), (Int,), :(g(x::Integer) = "a")),
  (:union_split,       :(g(x::Int) = 1; g(x::String) = 2; f(x) = g(Base.inferencebarrier(x)::Union{Int,String})), (Int,), :(g(x::String) = "a")),
  (:applicable,        :(g(x::Int) = 1; f(x) = applicable(g, x)), (String,), :(g(x::String) = 1)),
  (:apply,             :(g(x...) = 1; f(x) = g((x, x)...)), (Int,), :(g(x::Int, y::Int) = "a")),
  (:iterate_custom,    :(struct I end; Base.iterate(::I) = nothing; g(x...) = length(x); f(x) = g(I()...)), (Int,), :(Base.iterate(::I) = (1, 1); Base.iterate(::I, _) = nothing)),
  (:condition,         :(g(x) = x isa Int; f(x) = g(x) ? x : 1), (Any,), :(g(x) = true)),
  (:loop,              :(const A = 1; g(x) = A; f(x) = (y = x; while Base.inferencebarrier(true)::Bool; y = g(y); end; y)), (Int,), :(g(x) = "a")),
  (:return_type,       :(g(x) = 1; f(x) = Base.promote_op(g, Int)), (Int,), :(g(x) = "a")),
  (:unused_result,     :(g(x) = 1; f(x) = (g(x); 2)), (Int,), :(g(x) = error())),
  (:not_related,       :(g(x) = 1; k(x) = 1; f(x) = g(x)), (Int,), :(k(x) = "a")),
]

"""
    survives(change; unified, optimize=true) -> Bool

Is the result for `f` still valid after the change that `CHANGES` has for it? It may be only for `:not_related`.
"""
function survives((name, program, signature, change)::Tuple; unified::Bool, optimize::Bool=true)
    statements(x) = x.head === :block ? x.args : Any[x]
    m = Module(Symbol(:Change_, name)) # a module defines its own name
    foreach(x -> Core.eval(m, x), statements(program))
    Core.eval(m, :(top(x) = f(x))) # what `infer` is called for goes into no cache
    s = Session(; unified, optimize)
    Base.invokelatest() do
        infer(s, m.top, signature)
    end
    mi = Compiler.specialize_method(Base._which(Base.invokelatest(() -> Base.signature_type(m.f, signature))))
    function isvalid()
        ci = isdefined(mi, :cache) ? mi.cache : nothing
        while ci !== nothing
            ci.owner === s.owner && ci.max_world == typemax(UInt) && return true
            ci = isdefined(ci, :next) ? ci.next : nothing
        end
        return false
    end
    isvalid() || error("nothing was in the cache")
    foreach(x -> Core.eval(m, x), statements(change))
    return isvalid()
end
