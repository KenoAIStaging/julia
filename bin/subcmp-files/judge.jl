# judge.jl LIST FROM OUT LIMIT: LIST has lines "DIR FILE NUMBER". Is X <: Y? By brute force: every instance of X, with types for its outer variables, has to fit an instance of Y. T, or F and the instance.
# Neither is a proof: only some types are tried, and `<:` itself compares the instances.
const LIST,FROM,OUT,LIMIT=ARGS[1],parse(Int,ARGS[2]),ARGS[3],parse(Int,ARGS[4])
include("pre.jl")
const LOADED=Set{String}(); struct FrA end; struct FrB end
sb(@nospecialize(a),@nospecialize(b))=try ccall(:jl_subtype,Cint,(Any,Any),a,b)==1 catch; false end
hasfv(@nospecialize t)=ccall(:jl_has_free_typevars,Cint,(Any,),t)!=0
function parts!(s,@nospecialize(t),d=0)
    t isa Core.TypeofVararg && (isdefined(t,:T) && parts!(s,t.T,d); return)
    (t isa Type && !hasfv(t) && d>0) && push!(s,t)
    if t isa Union; parts!(s,t.a,d+1); parts!(s,t.b,d+1)
    elseif t isa UnionAll; parts!(s,t.var.lb,d+1); parts!(s,t.var.ub,d+1); parts!(s,t.body,d)
    elseif t isa Core.TypeEq; parts!(s,t.T,d+1)
    elseif t isa DataType; for p in t.parameters; p isa Union{Type,TypeVar,Core.TypeofVararg} && !(p isa TypeVar) && parts!(s,p,d+1); end; end
end
outer(@nospecialize t)=t isa UnionAll ? 1+outer(t.body) : 0
arms(@nospecialize t)=t isa Union ? Any[arms(t.a);arms(t.b)] : t isa UnionAll && false ? Any[] : Any[t]
function insts!(out,@nospecialize(t),vals,mx)
    t isa UnionAll || (push!(out,t); return)
    for v in vals; length(out)>=mx && return; (sb(t.var.lb,v)&&sb(v,t.var.ub)) || continue; r=try t{v} catch; continue end; insts!(out,r,vals,mx); end
end
function pool(ps,k)
    a=unique(Any[ps...]); b=Any[Union{},Any,a...]
    for i in eachindex(a), j in 1:i-1; push!(b,Union{a[i],a[j]}); end
    length(a)<=7 && for i in eachindex(a), j in 1:i-1, l in 1:j-1; push!(b,Union{a[i],a[j],a[l]}); end
    b=unique(b); length(b)>k ? b[1:k] : b
end
# the tuples with one member of each union among the elements
function distr!(out,@nospecialize(x),mx)
    if x isa DataType && x.name===Tuple.name && !isempty(x.parameters)
        ps=x.parameters; i=findfirst(p->p isa Union,ps)
        if i!==nothing && length(out)<mx
            for m in arms(ps[i]); distr!(out,Tuple{ps[1:i-1]...,m,ps[i+1:end]...},mx); end; return
        end
    end
    push!(out,x)
end
function check(@nospecialize(X),@nospecialize(Y))
    s=Set{Any}(); parts!(s,X); xv=pool(sort!(collect(s);by=x->length(string(x)))[1:min(end,6)],14); n=outer(X)
    xs=Any[]; for a in arms(X); xv2=unique(Any[FrA,Union{FrA,FrB},FrB,Int,xv...]); insts!(xs,a,xv2,n>=3 ? 400 : 250); end
    xd=Any[]; for x in xs; sb(x,X) && distr!(xd,x,600); end
    for x in xd
        s2=Set{Any}(); parts!(s2,x); parts!(s2,Y)
        pl=pool(sort!(collect(s2);by=x->length(string(x)))[1:min(end,14)], outer(Y)<=1 ? 400 : outer(Y)==2 ? 90 : 30); ok=false
        for b in arms(Y); ys=Any[]; insts!(ys,b,pl,30000); for y in ys; if sb(x,y) && sb(y,Y); ok=true; break; end; end; ok && break; end
        ok || return x
    end
    return nothing
end
function go()
    io=open(OUT,"a")
    for (i,l) in enumerate(eachline(LIST))
        i<FROM && continue; d,f,n=split(l); nm=replace(split(f,'.')[1],r"\d+$"=>""); nm in LOADED || (prelude(f); push!(LOADED,nm)); L=readlines("$d/$f")[parse(Int,n)]
        k,a,b=split(L,'\t'); X=Codec.dec(a); Y=Codec.dec(b); print(io,d," ",f," ",n,"\t"); flush(io); ccall(:alarm,Cuint,(Cuint,),LIMIT)
        r=Base.invokelatest(check,X,Y); ccall(:alarm,Cuint,(Cuint,),0); println(io, r===nothing ? "T" : "F\t"*replace(string(r),"Main."=>""),"\t",replace(string(X),"Main."=>""),"\t",replace(string(Y),"Main."=>"")); flush(io)
    end
    println(io,"end")
end
go()
