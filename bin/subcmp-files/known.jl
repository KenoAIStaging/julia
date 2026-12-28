# known.jl [NAME]: names of the known cases, or the answer of one: "NAME ok ms" or "NAME WRONG:answer ms". Found in reviews and comparisons in December 2026.
sub(@nospecialize(a),@nospecialize(b))=ccall(:jl_subtype,Cint,(Any,Any),a,b)==1
k(::Ref{Tuple{Union{Ref{T},T,S}} where T<:Real}) where {S>:Int} = 1
h(::Ref{Tuple{Union{String,S},S,Vararg{Union{Real,T}}} where T<:S}) where {S} = S
const U = Union{String,Real}; const B = Vector{Union{Vector{S},S}} where S; const Y = Ref{Union{Vector{Union{Vector{T},T}},T}} where T
const C = Vector{Union{Vector{Union{Vector{S},Vector{Union{Vector{S},S}},S}},S}} where S
sp(@nospecialize(X),@nospecialize(Y))=()->sub(X,Y)
const X0 = Ref{Pair{Union{Integer, Pair{Union{v2, v3}, v2} where {v2, v3}, Vector{Vector{Union{Vector{v1}, v1}} where v1}}, Vector{Union{v4, v5}} where {v4, v5}}}
const Y0 = Ref{v1} where v1<:(Pair{Union{Int64, Vector{Union{Vector{v2}, v2}}, v2}, Union{Missing, v2}} where v2)
abstract type AB end; struct A1<:AB end; struct Rf{T} end
@noinline a_(t::(NTuple{N,T} where {N,T})) = a__(t)
a__(::Tuple{S,S,S,Vararg{R}}) where {R,S>:R} = @isdefined(R)
struct Fld; t::(NTuple{N,T} where {N,T}); end
isd(f) = a__(f.t)
Q = Any[
 ("k",1,()->k(Ref{Tuple{Union{Ref{T},T,String}} where T<:Real}())),
 ("h",Union{Real,String},()->h(Ref{Tuple{U,U,Vararg{Union{Real,T}}} where T<:U}())),
 ("B1",false,sp(Ref{Vector{B}},(Ref{Union{Vector{Union{Vector{T},T}},T}} where T))),
 ("B2",false,sp(Ref{Vector{Vector{<:W}} where W},(Ref{Union{Vector{Vector{T}},R}} where {T,R}))),
 ("endless",false,sp(Pair{Union{Vector{V},V},Int} where V<:(Vector{Union{Int,S}} where S),(Pair{Union{R,T},T} where {T,R}))),
 ("endless2",false,sp(Pair{Union{Vector{V},V},Int} where {S, V<:Vector{Union{Int,S}}},(Pair{Union{R,T},T} where {T,R}))),
 ("wrongtrue",false,sp(Ref{Vector{B}},(Ref{Union{Vector{Union{Vector{T},B}},T}} where T))),
 ("self1",false,sp(Ref{Vector{Vector{Union{Vector{Vector{Union{Vector{S},S}} where S>:V}, V}} where V}},(Ref{Union{Vector{T},T}} where T))),
 ("self2",false,sp(Ref{Vector{Pair{S,S} where S}},(Ref{Vector{Union{T,R}}} where {T<:(Pair{S,Vector{S}} where S), R>:(Pair{T,S} where S<:T)}))),
 ("long1",false,sp(Ref{C},Y)), ("long2",false,sp(Ref{Vector{C}},Y)), ("report",false,sp(X0,Y0)),
 ("c4a",true,sp(Ref{Tuple{Union{Int,V},Union{Int,V}} where V},(Ref{Tuple{Union{T,S},Union{T,S}} where S} where T))),
 ("circ5",false,sp(Ref{Vector{Vector{Union{Vector{Vector{S}},Vector{S},S}} where S}},Y)),
 ("circ6",false,sp(Ref{Vector{Vector{Union{Vector{Union{Vector{S},S}},S}} where S}},Y)),
 ("isdefined",false,()->isd(Fld((1,1,1)))),
 ("nmissing",true,sp(Vector{Union{Missing,Vector}},(AbstractVector{<:Union{Missing,T}} where T))),
 ("62464",true,sp(Tuple{Type{Union{Nothing,Vector}},Nothing},(Tuple{Type{Union{T,Nothing}},T} where T))),
 ("bound13",true,sp(Ref{Pair{Vector{Union{V,W}},Int} where {V,W}},(Ref{>:Pair{Vector{T},T}} where T))),
 ("taint",false,sp(Ref{Tuple{Vararg{Vector{V}}} where V},(Ref{>:Tuple{Vararg{T}}} where T>:Vector))),
 ("diag4",false,sp(Vector{Tuple{Union{Int,V},Union{Int,V}} where V},(Vector{Tuple{T,T}} where T))),
 ("real3",true,sp(Ref{Tuple{Vararg{Union{Int,String,V}}} where V<:Union{Int,String}},(Ref{Tuple{Vararg{T}}} where T))),
 ("chainub",true,sp(Tuple{S,S} where {T<:Union{Int,String},S<:T},Union{Tuple{Any,String},Tuple{Int,Union{Int,String}}})),
 ("spelling1",true,sp(Ref{Tuple{(Tuple{Union{Vector{V},V},V,Array{R,1} where R} where V<:Vector),Union{Nothing,Ref{Array{S,1} where S}}}},(Ref{Tuple{(Tuple{Union{Vector{U_},U_},U_,T} where U_<:T),Union{Nothing,Ref{T}}}} where T))),
 ("spelling2",true,sp(Ref{Tuple{(Tuple{Union{Vector{V},V},Union{String,Vector,V}} where Type{Int8}<:V<:Union{Nothing,Type{Int8}}),Union{String,Type{Int8}}}},(Ref{Tuple{(Tuple{Union{Vector{U_},U_},Union{String,Vector,U_}} where T<:U_<:Union{Nothing,T}),Union{String,T}}} where T))),
 ("find2",true,()->typeintersect(Tuple{T,Union{S,T},Union{T,NTuple{2,T}},Vararg{Union{S,R}}} where {R,S<:R,T<:R}, Tuple{R,Union{S,R},Union{R,NTuple{2,R}},Vararg{Union{S,T}}} where {R,S<:Union{Int,String},T}) !== Union{}),
 ("so14",false,sp(Ref{(Vector{(Pair{Union{U,W},U} where U)} where W)},(Ref{Union{Vector{Pair{T,T}},Union{(Vector{S} where S),T}}} where {T}))),
 ("endless3",false,sp(Ref{Vector{Union{(Pair{S,S} where S),Int}}},(Ref{Union{(Vector{Pair{U,R}} where U<:R),T}} where {T, R<:T}))),
]
if isempty(ARGS); println.(first.(Q)); else
 n,e,f=Q[findfirst(q->q[1]==ARGS[1],Q)]; t=time_ns(); r=try Base.invokelatest(f) catch er; er isa MethodError ? "MethodError" : er isa StackOverflowError ? "SO" : sprint(showerror,er) end
 println(n," ",(r==e && time_ns()-t<1_000_000_000) ? "ok" : "WRONG:$(replace(string(r),' '=>""))"," ",round((time_ns()-t)/1e6,digits=2)); end
