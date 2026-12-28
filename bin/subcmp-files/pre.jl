# the types of each query set, and the text form of its types
include("codec.jl")
const PR = "struct A end; struct B end; struct C end"
const PREL = Dict("two" => PR, "three" => PR * "; struct D end; abstract type W end; struct W1<:W end; struct W2<:W end; struct W3<:W end; struct W4<:W end; struct W5<:W end; struct P{T} end; struct Q2{S,T} end",
    "chain" => "abstract type AA end; abstract type BB<:AA end; struct C1<:BB end; struct C2<:BB end; struct C3<:AA end; struct Rf{T} end",
    "real" => "abstract type AA end; abstract type BB<:AA end; struct C1<:BB end; struct C2<:BB end; struct C3<:AA end; struct D end; struct P2{A,B} end; struct HB1<:BB end; struct HB2<:BB end; struct HA1<:AA end; struct HA2<:AA end; struct HX1 end; struct HX2 end; struct E1 end; struct E2 end; struct E3 end; struct E4 end; mutable struct M1; x::Int; end; struct Pq{T} end",
    "flat" => "struct Tag end; struct P{A,B} end")
for k in ("ga", "gb", "gc"); PREL[k] = "abstract type AB end; struct A1<:AB end; struct A2<:AB end; struct B1 end; struct Rf{T} end; struct Pr{S,T} end"; end
prelude(file) = Base.include_string(Main, get(PREL, replace(first(split(file, '.')), r"\d+$" => ""), ""))
sub(@nospecialize(a), @nospecialize(b)) = try ccall(:jl_subtype, Cint, (Any, Any), a, b) != 0 ? 1 : 0 catch e; e isa StackOverflowError ? 7 : 8 end
alarm(n) = ccall(:alarm, Cuint, (Cuint,), n)
short(@nospecialize t) = replace(string(t), "Main." => "")
