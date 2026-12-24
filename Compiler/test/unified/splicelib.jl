# This file is a part of Julia. License is MIT: https://julialang.org/license

# Functions to inline, for splice.jl, which also runs this in processes that record coverage.

include("passlib.jl")

# Whole functions, with today's decisions of what to inline. What is right is what this session's compiler makes of them.
module Callees
import ..Compiler
@noinline seen(@nospecialize(x...)) = (Main.event(x...); x[1])
@inline va(a, rest...) = (seen(rest); length(rest) + a)
callsva(x::Int) = va(x) + va(x, 1) + va(x, "a", :b, 2.0)
@inline typeofparam(::Type{T}, x::Vector{S}) where {T,S} = (T, S, x isa Vector{T})
callsparam(x::Vector{Int}) = typeofparam(Float64, x)
# a static parameter that this call does not know, and one that may not exist
@inline openparam(x::Vector{T}) where {T} = T
callsopen(x::Ref{Any}) = (y = x[]; y isa Vector ? openparam(y) : nothing)
@inline undefparam(x::Union{Vector{T},Nothing}, y) where {T} = @isdefined(T) ? T : y
callsundef(x::Ref{Any}) = (y = x[]; y isa Union{Vector,Nothing} ? undefparam(y, 1) : nothing)
@inline throwsparam(x::Union{Vector{T},Nothing}) where {T} = T
callsthrows(x::Ref{Any}) = (y = x[]; y isa Union{Vector,Nothing} ? throwsparam(y) : nothing)
@inline len(x::NTuple{N,Any}) where {N} = N
callslen(x::Tuple{Int,Int,Any}) = len(x)
# calls into C whose types name static parameters
@inline load(p::Ptr{T}) where {T} = ccall(:memcpy, Ptr{T}, (Ptr{T}, Ptr{T}, Csize_t), p, p, 0) === p
callsload(x::Vector{Int32}) = GC.@preserve x load(pointer(x))
add1(x) = Cint(x + 1)
@inline cadd(::Type{T}, x) where {T} = ccall(@cfunction(add1, Cint, (Ref{T},)), Cint, (Ref{T},), x)
callscadd(x::UInt8) = cadd(UInt8, x)
# bounds
@inline first3(x, i) = (@boundscheck seen(:checked); i)
@inline passes(x, i) = first3(x, i)
Base.@propagate_inbounds propagates(x, i) = first3(x, i)
callsbounds(x::Int) = (first3(x, 1); @inbounds(first3(x, 2)); passes(x, 3); @inbounds(passes(x, 4)); propagates(x, 5); @inbounds(propagates(x, 6)))
Base.@propagate_inbounds inherits(x::Vector{Int}, i::Int) = x[i]
callsinherits(x::Vector{Int}, i::Int) = inherits(x, i)
# control flow
@inline function search(x, n)
    for i in 1:n
        seen(i)
        x[i] == n && return i
        x[i] < 0 && return "negative"
    end
    return nothing
end
callssearch(x::Vector{Int}, n::Int) = (a = search(x, n); (a, a isa Int ? a + 1 : a))
@inline function attempt(x, n)
    r = 0
    try
        r = 1
        seen(r)
        n == 1 && return r + 10
        r = x[n]
        n == 2 && error("two")
    catch e
        seen(typeof(e))
        n == 2 && return r
        e isa BoundsError || rethrow()
        r += 5
    finally
        seen(:finally)
    end
    return r + 100
end
callsattempt(x::Vector{Int}, n::Int) = attempt(x, n) + try; attempt(x, n + 1); catch; 7; finally; seen(:outer); end
@inline never(x) = (seen(x); throw(ArgumentError("never")))
callsnever(x::Int) = (x > 2 ? never(x) : x) + 1
callsonlynever(x::Int) = try; never(x); catch e; seen(typeof(e)); 3; end
@inline spins(x) = (while true; x -= 1; seen(x); x < 0 && return x; end)
callsspins(x::Int) = spins(x) + spins(x - 1)
# dispatch at run time
@inline kindof(x::Int) = x + 1
@inline kindof(x::String) = (seen(x); length(x))
@inline kindof(::Nothing) = :nothing
@inline kindof(x::Float64) = x > 0 ? never(x) : -1
callskind(x::Ref{Union{Int,String,Nothing}}) = kindof(x[])
callskind4(x::Ref{Union{Int,String,Nothing,Float64}}) = kindof(x[])
callsnomethod(x::Ref{Union{Int,Symbol}}) = kindof(x[])
@inline both(x::Int, y::Int) = x + y
@inline both(x::Int, y::String) = (seen(y); x)
@inline both(x::String, y::Union{Int,String}) = (x, y)
callsboth(x::Ref{Union{Int,String}}, y::Ref{Union{Int,String}}) = both(x[], y[])
@noinline apart(x::Int) = seen(x)
@noinline apart(x::String) = (seen(x); 2)
callsapart(x::Ref{Union{Int,String}}) = apart(x[]) + 1
struct Add{T}; x::T; end
@inline (a::Add)(y::Number, z...) = a.x + y + length(z)
callsobject(x::Int) = Add(x)(2, 3, 4)
callsclosure(x::Int, v::Vector{Int}) = (s = 0; foreach(y -> (s += y * x), v); s)
callsopaque(x::Int) = (f = Base.Experimental.@opaque y -> x + y + seen(y); f(3) + f(4))
callsinvoke(x::Int) = @invoke(kindof(x::Int)) + invoke(both, Tuple{Int,Int}, x, 2)
@inline finalize1(x::Int) = (y = Ref(x); r = @inline Core.ifelse(x > 1, y, Ref(3)); r[])
callssplat(x::Tuple{Int,Int}, y::Vector{Int}) = va(1, x..., 3) + va(x...) + va(y...)
callskw(x::Int) = withkw(x; b=2) + withkw(x)
@inline withkw(a; b=a, c...) = a + 10b + length(c)
Base.@assume_effects :foldable squares(x::Int) = x <= 0 ? 0 : x * x + squares(x - 1)
callsconst(x::Int) = squares(4) + x
end # module
const FUNCTIONS = let C = Callees, U = Ref{Union{Int,String}}
    Any[(C.callsva, 3), (C.callsparam, [1]), (C.callsopen, Ref{Any}([1.5])), (C.callsopen, Ref{Any}([])), (C.callsundef, Ref{Any}([1])),
        (C.callsundef, Ref{Any}(nothing)), (C.callsthrows, Ref{Any}([1])), (C.callsthrows, Ref{Any}(nothing)), (C.callslen, (1, 2, "a")),
        (C.callsload, Int32[1, 2]), (C.callscadd, 0x05), (C.callsbounds, 1), (C.callsinherits, [1, 2], 2),
        (C.callsinherits, [1, 2], 3), (C.callssearch, [3, 2, 1], 2), (C.callssearch, [3, 9, 1], 4), (C.callssearch, [3, -9, 1], 3),
        (C.callssearch, [1], 0), (C.callsattempt, [4, 5, 6], 1), (C.callsattempt, [4, 5, 6], 2), (C.callsattempt, [4, 5, 6], 3),
        (C.callsattempt, [4], 1), (C.callsnever, 1), (C.callsnever, 3), (C.callsonlynever, 3), (C.callsspins, 4),
        (C.callskind, Ref{Union{Int,String,Nothing}}(4)), (C.callskind, Ref{Union{Int,String,Nothing}}("abc")), (C.callskind, Ref{Union{Int,String,Nothing}}(nothing)),
        (C.callskind4, Ref{Union{Int,String,Nothing,Float64}}(4.5)), (C.callskind4, Ref{Union{Int,String,Nothing,Float64}}(-4.5)),
        (C.callsnomethod, Ref{Union{Int,Symbol}}(:a)), (C.callsnomethod, Ref{Union{Int,Symbol}}(5)),
        ((C.callsboth, U(x), U(y)) for x in (1, "a"), y in (2, "b"))..., (C.callsapart, U(1)), (C.callsapart, U("a")), (C.callsobject, 1),
        (C.callsclosure, 2, [1, 2, 3]), (C.callsopaque, 5), (C.callsinvoke, 3), (C.finalize1, 2), (C.callssplat, (1, 2), [1, 2, 3]), (C.callskw, 3), (C.callsconst, 2)]
end

nativelyruns(f, args...) = (g = compile(optimized(f, Base.typesof(args...))); difference(outcome(() -> f(args...)), outcome(() -> g(args...))))

"From where the expressions of these sorts that are left were inlined: for each one, the functions, files and lines from the outermost on."
function frames(ir::IRCode, mi::Core.MethodInstance, heads)
    ir.debuginfo.def = mi
    di = Core.DebugInfo(ir.debuginfo, length(ir.stmts))
    calls = [s for s in 1:length(ir.stmts) if Meta.isexpr(ir.stmts.stmt[s], heads)]
    return sort!([[(string(x.method isa Core.MethodInstance ? x.method.def : x.method), x.file, x.line)
        for x in Base.IRShow.buildLineInfoNode(di, mi, s)] for s in calls])
end
"These with the new splice, and with today's inliner."
function newandtoday(mi::Core.MethodInstance, heads=(:invoke, :call, :foreigncall, :new))
    return map((:borrowed, :today)) do inline
        withpasses(() -> frames(Compiler.export_ircode(optimized(mi)), mi, heads); inline, sroa=:today, globals=:today, dead=:today)
    end
end
