# This file is a part of Julia. License is MIT: https://julialang.org/license

# What it costs to inline a function: `inline_cost_model` for `UnifiedIR`. The costs of the rows are those that
# `statement_or_branch_cost` has for the statements that stand for them. Jumps have no rows. Today a jump back costs 40, and
# nearly all loops have one. Here each region of a `loop` to which control goes back costs 40, however many `continue`s do that.
# One from a region that comes before is no jump back; there are such only in a loop with several regions.

"""
    inline_cost_model(ir::UnifiedIR.IR, params::OptimizationParams, cost_threshold::Int)

The sum over all rows, or `MAX_INLINE_COST` if it is more than `cost_threshold`.
"""
function inline_cost_model(ir::UnifiedIR.IR, params::OptimizationParams, cost_threshold::Int)
    b = ir.body
    bodycost = 0
    repeated = UnifiedIR.NOINTS # region: has a `continue` to it been seen? Empty if there was none.
    for i in 1:nrows(b)
        if kind(b, i) === K_CONTINUE
            r = targetregion(b, i)
            isempty(repeated) && (repeated = zeros(Int32, nregions(b)))
            (repeated[r] == 0 && i >= first(regionrows(b, r))) || continue
            repeated[r] = Int32(1)
            thiscost = 40 # loops are generally always expensive
        else
            thiscost = rowcost(ir, i, params)
        end
        bodycost = plus_saturate(bodycost, thiscost)
        bodycost > cost_threshold && return MAX_INLINE_COST
    end
    return inline_cost_clamp(bodycost)
end

"The cost of row `i`, for an operation without what is in it. See `statement_cost`."
function rowcost(ir::UnifiedIR.IR, i::Int, params::OptimizationParams)
    #=const=# UNKNOWN_CALL_COST = 20
    b = ir.body
    k = kind(b, i)
    if k === K_CALL
        return callcost(ir, i, params, UNKNOWN_CALL_COST)
    elseif k === K_INVOKE || k === K_INVOKE_MODIFY
        # Calls whose "return type" is Union{} do not actually return: they are errors. Since these are not part of the
        # typical run-time of the function, we omit them from consideration. This way, non-inlined error branches do not
        # prevent inlining.
        return rowtype(ir, i) === Union{} ? 0 : UNKNOWN_CALL_COST
    elseif k === K_FOREIGNCALL
        target = (auxvalue(b, i)::Expr).args[1]
        if isexpr(target, :tuple, 1)
            name = target.args[1]
            name isa QuoteNode && name.value === :jl_string_ptr && return 1
        end
        return 20
    elseif k === K_FOREIGNGLOBAL
        return 1
    elseif k === K_SETGLOBAL
        # A resolved store to a global should cost the same or less than the `setglobal!` tfunc declared.
        return 3
    elseif k === K_COPYAST
        return 100
    elseif k === K_TRY || k === K_EXT || k === K_EXTOP
        # try/catch is a couple function calls, but don't inline functions with try/catch since these aren't usually
        # performance-sensitive functions, and llvm is more likely to miscompile them when these functions get large.
        # What a package means cannot be stored in the first place.
        return typemax(Int)
    end
    return 0
end

# The case `:call` of `statement_cost`.
function callcost(ir::UnifiedIR.IR, i::Int, params::OptimizationParams, unknowncost::Int)
    xs = operands(ir.body, i)
    n = length(xs)
    ftyp = argextype(xs[1], ir)
    if ftyp === IntrinsicFunction && isrow(xs[1])
        # In a stored body the types are widened. Try to recover in simple cases.
        d = rowof(xs[1])
        k = kind(ir.body, d)
        if k === K_GETGLOBAL
            g = auxvalue(ir.body, d)
            ftyp = partition_rt(g isa GlobalRef ? leafpartition(g, ir) : g::Core.BindingPartition)
        elseif k === K_SPARAM
            ftyp = (ir.sptypes::Vector{VarState})[aux(ir.body, d)].typ
        elseif k === K_REFINE && !isrow(operand(ir.body, d, 1))
            ftyp = argextype(operand(ir.body, d, 1), ir)
        end
    end
    f = singleton_type(ftyp)
    if isa(f, IntrinsicFunction)
        iidx = Int(reinterpret(Int32, f::IntrinsicFunction)) + 1
        if isassigned(T_IFUNC, iidx)
            minarg, maxarg, = T_IFUNC[iidx]
            if minarg <= n - 1 <= maxarg
                # With mostly constant arguments, many Intrinsics tend to become very cheap and are likely to combine with the
                # operations around them, so reduce their cost by half.
                cost = T_IFUNC_COST[iidx]
                (cost == 0 || n < 3 || f === Intrinsics.llvmcall) && return cost
                nconst = 0
                for q in 2:n
                    T = widenconditional(argextype(xs[q], ir))
                    W = widenconst_split(T)
                    isdispatchelem(W) || return cost
                    nconst += T isa Const && isconcretedispatch(W)
                end
                nconst > 0 && nconst + 2 >= n && (cost = (cost - 1) ÷ 2)
                return cost
            end
        end
        # unknown/unhandled intrinsic: hopefully the caller gets a slightly better answer after the inlining
        return unknowncost
    elseif isa(f, Builtin) && f !== invoke
        # The efficiency of operations like a[i] and s.b depend strongly on whether the result can be inferred
        if f === Core.getfield || f === Core.tuple || f === Core.getglobal
            # we might like to penalize non-inferrability, but tuple iteration/destructuring makes that impossible
            return 0
        elseif (f === Core.memoryrefget || f === Core.const_memoryrefget || f === Core.memoryref_isassigned ||
                f === Core.unsafe_memoryrefload) && n >= 3
            return isknowntype(argextype(xs[2], ir)) ? 1 : params.inline_nonleaf_penalty
        elseif (f === Core.memoryrefset! || f === Core.unsafe_memoryrefstore! || f === Core.memoryrefunset!) && n >= 3
            return isknowntype(argextype(xs[2], ir)) ? 5 : params.inline_nonleaf_penalty
        elseif f === typeassert && n == 3 && isconstType(widenconst_split(argextype(xs[3], ir)))
            return 1
        elseif f === Core._apply_iterate && n >= 3
            g = singleton_type(argextype(xs[3], ir))
            (!isa(g, Builtin) || g === invoke) && return rowtype(ir, i) === Union{} ? 0 : params.inline_nonleaf_penalty
        end
        fidx = find_tfunc(f)
        # unknown/unhandled builtin: use the generic cost of a direct function call
        return fidx === nothing ? unknowncost : T_FFUNC_COST[fidx]
    end
    return rowtype(ir, i) === Union{} ? 0 : params.inline_nonleaf_penalty
end
