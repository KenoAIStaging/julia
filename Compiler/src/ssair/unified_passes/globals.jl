# This file is a part of Julia. License is MIT: https://julialang.org/license

# Resolves the globals that a body reads and writes: `reformulate_globals_pass!` for `UnifiedIR`.
# What a `GlobalRef` means, the edges and the worlds come from the same functions as there.

struct GlobalAccesses{O<:OptimizationState}
    opt::O
    world::UInt
    reads::IdDict{Core.Binding,Union{ResolvedRead,Nothing}}
    writes::IdDict{Core.Binding,Union{Core.BindingPartition,Nothing}}
end
GlobalAccesses(opt::OptimizationState) = GlobalAccesses(opt, get_inference_world(opt.inlining.interp),
    IdDict{Core.Binding,Union{ResolvedRead,Nothing}}(), IdDict{Core.Binding,Union{Core.BindingPartition,Nothing}}())
readof(x::GlobalAccesses, g::GlobalRef) = reformulate_read(g, x.opt, x.world, x.opt.inlining.edges, x.reads)
writeof(x::GlobalAccesses, g::GlobalRef) = reformulate_write(g, x.opt, x.world, x.opt.inlining.edges, x.writes)

"""
    globals!(p, state)

Reads and writes of globals name the `BindingPartition` that is valid in the worlds of the body, which get narrower:
those of `state.opt.src` and `p.ir.valid_worlds`, also if there is a `latestworld` and nothing else is done. Rows change
in place, the globals among the operands too; only a warning for a deprecated binding is a new row.
"""
function globals!(p::Plan, state::PassState)
    opt = state.opt::OptimizationState
    b = p.ir.body
    @assert !hasunordered(b)
    # Where the world changes nothing can be resolved. Otherwise all kinds of rows are looked at: a global needs its edge also
    # as an operand of a `new` or a `return`.
    if !any(i -> kind(b, i) === K_LATESTWORLD, 1:nrows(b))
        x = GlobalAccesses(opt)
        needed = neededrows(p)
        # What a plan adds never names a global by its module and name.
        for d in 1:nrows(b)
            needed[d] || continue
            k = kind(p, d)
            if k === K_GETGLOBAL
                g = auxvalue(p, d)
                isa(g, GlobalRef) && readglobal!(p, x, d, g, NOVALUE)
            elseif k === K_CALL || k === K_INVOKE_MODIFY
                globalcall!(p, x, d, k)
            elseif k === K_FOREIGNCALL || k === K_FOREIGNGLOBAL
                foreigntarget!(p, x, d, k)
            end
        end
        for d in 1:length(needed)
            needed[d] && globaloperands!(p, x, d)
        end
    end
    p.ir.valid_worlds = world_range(opt.src)
    return nothing
end

"""
Which rows does something need? What only values need that nobody uses gets no edge: callees leave much of it behind.
`dead!`, which comes later, finds more, but nothing that it keeps for a use is missing here.
"""
function neededrows(p::Plan)
    needed = zeros(Bool, nnumbers(p))
    need(x::Operand) = (x = resolve(p, x); isrow(x) && (needed[rowof(x)] = true); nothing)
    # Backwards, so uses come first. Two sorts of uses do not, and those rows always count as needed: a `continue`, for what
    # goes round a loop, and what the plan adds, which has the highest numbers.
    for d in nnumbers(p):-1:1
        if isdropped(p, d)
            needed[d] = false
        elseif needed[d] || isadded(p, d) || !isremovable(p, d)
            needed[d] = true
            foreach(need, operands(p, d))
            isempty(p.ir.columns) || columnuses(need, p, d)
        end
    end
    return needed
end

# An operand is read without a warning, and for a global that is not defined it does not matter which name the error has:
# only constants that are defined stand there.
function globaloperands!(p::Plan, x::GlobalAccesses, d::Int)
    xs = operands(p, d)
    for q in 1:length(xs)
        y = resolve(p, xs[q])
        isglobal(y) || continue
        g = literal(p, y)
        isa(g, GlobalRef) || continue
        r = readof(x, g)
        r === nothing || setoperand!(p, d, q, globalval!(p, r[1]))
    end
    return nothing
end

# `ccall` and `cglobal` name their target in a `tuple` in `aux`. That may have effects and throw.
function foreigntarget!(p::Plan, x::GlobalAccesses, d::Int, k::Kind)
    ex = auxvalue(p, d)::Expr
    target = ex.args[1]
    isexpr(target, :tuple) || return nothing
    new = nothing
    for i in 1:length(target.args)
        g = target.args[i]
        isa(g, GlobalRef) || continue
        r = readof(x, g)
        # There is no good place for the warning.
        (r === nothing || r[3]) && continue
        # Other bodies share `ex`.
        new === nothing && (new = copy(target))
        new.args[i] = r[1]
    end
    if new !== nothing
        ex = copy(ex)
        ex.args[1] = new
        replacerow!(p, d, k, operands(p, d), literal!(p, ex))
    end
    return nothing
end

"The global whose module and name are the operands `q` and `q + 1` of row `d`, if that is known."
function namedglobal(p::Plan, d::Int, q::Int)
    m = singletonof(p, operands(p, d)[q])
    isa(m, Module) || return nothing
    s = singletonof(p, operands(p, d)[q+1])
    return isa(s, Symbol) ? GlobalRef(m, s) : nothing
end
"The memory order that is operand `q` of row `d`; `NOVALUE` if there is none."
function orderof!(p::Plan, d::Int, q::Int)
    q <= noperands(p, d) || return NOVALUE
    y = operand(p, d, q)
    s = singletonof(p, y)
    return isa(s, Symbol) && !isliteral(y) ? literalval!(p, s) : y
end

# A `call` or `invoke_modify` that may be an access to a global.
function globalcall!(p::Plan, x::GlobalAccesses, d::Int, k::Kind)
    n = noperands(p, d)
    3 <= n <= 7 || return nothing
    f = singletonof(p, operands(p, d)[1])
    if f === Core.modifyglobal!
        (n == 5 || n == 6) || return nothing
        return writeglobal!(p, x, d, k, :modifyglobal_partition, 5, 4, orderof!(p, d, 6), NOVALUE)
    elseif k === K_INVOKE_MODIFY
        return nothing
    elseif f === Core.getglobal || f === Core.getfield
        n == 3 || (n == 4 && f === Core.getglobal) || return nothing
        g = namedglobal(p, d, 2)
        g === nothing && return nothing
        order = f === Core.getfield ? NOVALUE : n == 4 ? orderof!(p, d, 4) : literalval!(p, :monotonic)
        return readglobal!(p, x, d, g, order)
    elseif f === Core.isdefinedglobal || f === Core.isdefined
        n == 3 || (n <= 5 && f === Core.isdefinedglobal) || return nothing
        # Without looking through imports it stays as it is.
        n >= 4 && singletonof(p, operands(p, d)[4]) !== true && return nothing
        g = namedglobal(p, d, 2)
        g === nothing && return nothing
        r = readof(x, g)
        r === nothing && return nothing
        order = n == 5 ? orderof!(p, d, 5) : literalval!(p, :unordered)
        return partitioncall!(p, d, K_CALL, :isdefinedglobal_partition, r[1], order)
    elseif f === Core.setglobal!
        (n == 4 || n == 5) && writeglobal!(p, x, d, k, :setglobal_partition, 4, 0, orderof!(p, d, 5), NOVALUE)
    elseif f === Core.swapglobal!
        (n == 4 || n == 5) && writeglobal!(p, x, d, k, :swapglobal_partition, 4, 0, orderof!(p, d, 5), NOVALUE)
    elseif f === Core.replaceglobal!
        n >= 5 && writeglobal!(p, x, d, k, :replaceglobal_partition, 5, 4, orderof!(p, d, 6), orderof!(p, d, 7))
    elseif f === Core.setglobalonce!
        4 <= n <= 6 && writeglobal!(p, x, d, k, :setglobalonce_partition, 4, 0, orderof!(p, d, 5), orderof!(p, d, 6))
    end
    return nothing
end

"Row `d` reads `g`. `order` is `NOVALUE` for the read of a name, which is `:unordered`."
function readglobal!(p::Plan, x::GlobalAccesses, d::Int, g::GlobalRef, order::Operand)
    r = readof(x, g)
    r === nothing && return nothing
    partition, leaf, depwarn, imported = r
    depwarn && warndeprecated!(p, d, leaf)
    order !== NOVALUE && isliteral(order) && literal(p, order) === :unordered && (order = NOVALUE)
    if order === NOVALUE && !imported
        return replacerow!(p, d, K_GETGLOBAL, (), literal!(p, partition))
    end
    order === NOVALUE && (order = literalval!(p, :unordered))
    # The call has the name for an `UndefVarError`, and checks an order that is not known.
    return partitioncall!(p, d, K_CALL, :getglobal_partition, partition, order; name=g)
end

"Row `d` does `f` to the global in its operands before the value, operand `v`. `c` is the operand to compare with, or 0."
function writeglobal!(p::Plan, x::GlobalAccesses, d::Int, k::Kind, f::Symbol, v::Int, c::Int,
                      order::Operand, failorder::Operand)
    g = namedglobal(p, d, 2)
    g === nothing && return nothing
    partition = writeof(x, g)
    partition === nothing && return nothing
    # A write never goes to what is imported.
    (partition.kind & PARTITION_FLAG_DEPWARN) != 0 && warndeprecated!(p, d, convert(Core.Binding, g))
    y = operand(p, d, v)
    # A `setglobal` has no value, and that of the call is what it writes. If a column does not allow that, the call stays.
    if f === :setglobal_partition && order === NOVALUE && forwardvalue!(p, d, y)
        return replacerow!(p, d, K_SETGLOBAL, (y,), literal!(p, partition))
    end
    cmp = c == 0 ? NOVALUE : operand(p, d, c)
    return partitioncall!(p, d, k, f, partition, cmp, y, order, failorder; aux=k === K_INVOKE_MODIFY ? aux(p, d) : 0)
end

"Row `d` becomes `Core.f([name, ]partition, xs...)`, without those of `xs` that are `NOVALUE`."
function partitioncall!(p::Plan, d::Int, k::Kind, f::Symbol, partition::Core.BindingPartition, xs::Operand...;
                        name::Union{Nothing,GlobalRef}=nothing, aux::Int=0)
    ys = Operand[globalval!(p, GlobalRef(Core, f))]
    name === nothing || push!(ys, literalval!(p, name))
    push!(ys, literalval!(p, partition))
    for y in xs
        y === NOVALUE || push!(ys, y)
    end
    return replacerow!(p, d, k, ys, aux)
end

# No flags: it prints, or throws.
function warndeprecated!(p::Plan, d::Int, leaf::Core.Binding)
    insertrow!(p, d, K_CALL, (globalval!(p, GlobalRef(Core, :depwarn_binding)), literalval!(p, leaf)), Nothing)
    return nothing
end
