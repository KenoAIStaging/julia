# text form of a type that keeps its structure
module Codec
const DV = Dict{Int,TypeVar}(); const IDC = Ref(0)
V(t) = Vararg{t}
V(t, n) = Vararg{t, n}
N(i, l, u) = (DV[i] = TypeVar(Symbol("v", i), l, u))
v(i) = DV[i]
A(t, b) = UnionAll(t, b)
U(a, b) = Core.eval(Main, Expr(:new, Union, QuoteNode(a), QuoteNode(b)))
P(w, ps...) = w{ps...}
function code(io, @nospecialize(t), ids)
    if t === Union{}; print(io, "Union{}")
    elseif t isa Union; print(io, "U("); code(io, t.a, ids); print(io, ","); code(io, t.b, ids); print(io, ")")
    elseif t isa TypeVar; haskey(ids, t) ? print(io, "v(", ids[t], ")") : error("free")
    elseif t isa UnionAll
        id = (IDC[] += 1); old = get(ids, t.var, 0)
        print(io, "A(N(", id, ","); code(io, t.var.lb, ids); print(io, ","); code(io, t.var.ub, ids); print(io, "),")
        ids[t.var] = id; code(io, t.body, ids); print(io, ")"); old == 0 ? delete!(ids, t.var) : (ids[t.var] = old)
    elseif t isa Core.TypeofVararg
        print(io, "V("); code(io, isdefined(t, :T) ? t.T : Any, ids); isdefined(t, :N) && (print(io, ","); code(io, t.N, ids)); print(io, ")")
    elseif t isa Core.TypeEq || (t isa DataType && !isempty(t.parameters))
        ps = t isa DataType ? t.parameters : Any[t.T]
        print(io, "P(", t isa DataType ? (t.name === Tuple.name ? "Tuple" : string(parentmodule(t), ".", nameof(t))) : "Type")
        for p in ps; print(io, ","); code(io, p, ids); end
        print(io, ")")
    elseif t isa DataType; print(io, parentmodule(t) === Main ? string("Main.", nameof(t)) : string(t))
    else print(io, repr(t)) end
end
code(@nospecialize t) = (IDC[] = 0; io = IOBuffer(); code(io, t, IdDict{Any,Int}()); String(take!(io)))
dec(s) = (empty!(DV); Core.eval(Codec, Meta.parse(s)))
end
