# This file is a part of Julia. License is MIT: https://julialang.org/license

# A second opinion on what a body means: Julia source that does the same. Jumps become `@goto`,
# the state of a `try` becomes variables that its body assigns, and Julia's own lowering decides
# the rest. The functions run in the C interpreter, so no optimizer takes part. For ordered
# bodies without operations of packages.

module Native
Base.Experimental.@compiler_options compile=min
end

function nativefunction(ir::IR)
    b = ir.body
    var(i) = Symbol(:row, i)
    after(X) = Symbol(:after, X)
    start(r) = Symbol(:region, r)
    goto(l) = Expr(:symbolicgoto, l)
    label(l) = Expr(:symboliclabel, l)
    val(x) = isrow(x) ? var(rowof(x)) : x === UNDEF ? Undefined() : isglobal(x) ? literal(b, x) : QuoteNode(literal(b, x))
    vals(i) = Any[val(x) for x in operands(b, i)]
    # all at once: a value can be one of the variables that are assigned
    function assign(f)
        ks = [k for k in 1:f.count if value(b, f, k) !== KEEP]
        isempty(ks) && return nothing
        return Expr(:(=), Expr(:tuple, (var(binder(f, k)) for k in ks)...), Expr(:tuple, (val(value(b, f, k)) for k in ks)...))
    end
    function region(r)
        code = Any[label(start(r))]
        for i in rows(b, r)
            k = kind(b, i)
            isbinder(k) && continue
            f = feed(b, i)
            f === nothing || push!(code, assign(f))
            if k === K_RETURN
                push!(code, Expr(:return, only(vals(i))))
            elseif k === K_UNREACHABLE
                push!(code, :(error("unreachable")))
            elseif isterminator(k)
                push!(code, goto(k === K_EXIT ? after(target(b, i)) : start(targetregion(b, i))))
            elseif k === K_IF
                push!(code, Expr(:if, only(vals(i)), region.(regions(b, i))...))
            elseif k === K_TRY
                rs = regions(b, i)
                body = region(first(rs))
                operand(b, i, 1) === UNDEF || (body = Expr(:tryfinally, body, nothing, vals(i)[1]))
                length(rs) == 2 && (body = Expr(:try, body, var(first(params(b, last(rs)))), region(last(rs))))
                push!(code, body)
            elseif isoperation(k)
                append!(code, region.(regions(b, i)))
            elseif k === K_CALL
                push!(code, :($(var(i)) = $(Expr(:call, vals(i)...))))
            elseif k === K_INVOKE
                push!(code, :($(var(i)) = $(Expr(:call, vals(i)...))))
            elseif k === K_NEW
                push!(code, :($(var(i)) = $(Expr(:new, vals(i)...))))
            elseif k === K_REFINE
                push!(code, :($(var(i)) = $(only(vals(i)))))
            elseif k === K_GETGLOBAL
                push!(code, :($(var(i)) = $(auxvalue(b, i))))
            elseif k === K_THROW_UNDEF_IF_NOT
                push!(code, :($(only(vals(i))) || throw($(UndefVarError(auxvalue(b, i), :local)))))
            elseif k === K_GC_PRESERVE_BEGIN
                push!(code, :($(var(i)) = nothing))
            elseif !(k in (K_STASH, K_GC_PRESERVE_END, K_NOP))
                error("no Julia code for ", k)
            end
            isoperation(k) && push!(code, label(after(i)))
        end
        return Expr(:block, code...)
    end
    args = params(b, 1)
    locals = Expr(:local, (var(i) for i in length(args)+1:nrows(b) if hasvalue(kind(b, i)))...)
    return Core.eval(Native, Expr(:function, Expr(:tuple, var.(args)...), Expr(:block, locals, region(1))))
end
"Run it like `interpret`."
runnative(ir::IR, args::Vector{Any}) = (f = nativefunction(ir); outcome(() -> Base.invokelatest(f, args...)))
