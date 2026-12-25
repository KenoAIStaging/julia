# This file is a part of Julia. License is MIT: https://julialang.org/license

# Puts the bodies of callees in the place of calls.

"""
    InlineCallee(mi, ir, nargs, isva, debuginfo)

A callee to be inlined. An `InliningCase` has this in the place of an `InliningTodo`.

- `ir`: its body. The location `(line, 0, 0)` of a row is the number of the statement in `debuginfo`. Others may use
  it at the same time, so nothing in it is changed.
- `nargs`, `isva`: of the method, the function included. `ir` has `nargs` parameters.
- `action`: empty, or what to do with each row where constant evaluation has found out more, see `planactions`
"""
struct InlineCallee
    mi::MethodInstance
    ir::UnifiedIR.IR
    nargs::Int
    isva::Bool
    debuginfo::DebugInfo
    action::Vector{UInt8}
end
InlineCallee(mi::MethodInstance, ir::UnifiedIR.IR, nargs::Int, isva::Bool, debuginfo::DebugInfo) =
    InlineCallee(mi, ir, nargs, isva, debuginfo, UnifiedIR.NOACTIONS)

"""
    inlinecallee(mi::MethodInstance, src)::InlineCallee
    inlinecallee(code::CodeInstance, src)::InlineCallee

The body of the callee `mi`, whose code is `src`: a `CodeInfo`, an `IRCode`, an `OptimizationState`, the string that
is stored in `code`, or something of a package for which it has a method of `retrieve_ir_for_inlining`. `src` is not changed.
An `IRCode` with nodes that still wait for their place has to go through `compact!` first.
"""
inlinecallee(mi::MethodInstance, @nospecialize(src)) =
    inlinecallee(mi, apart(retrieve_ir_for_inlining)(mi, src, true)::Tuple{IRCode,SpecInfo,DebugInfo}...)
inlinecallee(code::CodeInstance, @nospecialize(src)) =
    inlinecallee(get_ci_mi(code), apart(retrieve_ir_for_inlining)(code, src)::Tuple{IRCode,SpecInfo,DebugInfo}...)
inlinecallee(code::CodeInstance, src::String) = inlinecallee(get_ci_mi(code), _uncompressed_ir(code, src))
inlinecallee(code::CodeInstance, src::CodeInfo) = inlinecallee(get_ci_mi(code), src)
function inlinecallee(mi::MethodInstance, src::CodeInfo)
    ir = dropuntracked!(import_ssa(src, mi), mi, src.debuginfo)
    return InlineCallee(mi, ir, Int(src.nargs), src.isva, src.debuginfo)
end
function inlinecallee(mi::MethodInstance, opt::OptimizationState)
    # `retrieve_ir_for_inlining` simplifies the control flow of a result first. The import drops empty blocks anyway.
    result = opt.optresult
    result === nothing && return inlinecallee(mi, opt.src)
    ir = result.ir
    # TODO: use the rows as they are, with numbers for locations. To keep what this makes for the next caller helps little:
    # most results are inlined once.
    return inlinecallee(mi, isa(ir, UnifiedIR.IR) ? export_ircode(ir) : ir)
end
function inlinecallee(mi::MethodInstance, ir::IRCode)
    di = copy(ir.debuginfo)
    di.def = mi
    debuginfo = DebugInfo(di, length(ir.stmts))
    # As in `retrieve_ir_for_inlining`: what the method says, not the code.
    def = mi.def::Method
    new = dropuntracked!(importnumbered(ir), mi, debuginfo)
    return InlineCallee(mi, new, Int(def.nargs), def.isva, debuginfo)
end
inlinecallee(mi::MethodInstance, ir::IRCode, spec_info::SpecInfo, debuginfo::DebugInfo) =
    InlineCallee(mi, importnumbered(ir), spec_info.nargs, spec_info.isva, debuginfo)

function inlinecallee(mi::MethodInstance, x::EvaluatedBody)
    (; nargs, isva) = x.decoded.spec_info
    return InlineCallee(mi, x.ir, nargs, isva, x.ir.debuginfo::DebugInfo, planactions(x))
end

# The locations of `ir` belong to its own `debuginfo`. Without them, each row gets the number of its statement.
function importnumbered(ir::IRCode)
    stmts = ir.stmts
    stmts = InstructionStream(stmts.stmt, stmts.type, stmts.info, Int32[], stmts.flag)
    @assert isempty(ir.new_nodes) "`compact!` comes first"
    return import_ircode(IRCode(stmts, ir.cfg, ir.debuginfo, ir.argtypes, ir.meta, ir.sptypes, ir.valid_worlds))
end

# As `strip_untracked_coverage_effects!`, on a body that nobody else has yet.
function dropuntracked!(ir::UnifiedIR.IR, mi::MethodInstance, debuginfo::DebugInfo)
    b = ir.body
    should_insert_coverage((mi.def::Method).module, debuginfo) && return ir
    for i in 1:nrows(b)
        kind(b, i) === K_COVERAGE || continue
        has_instrumented_frame(debuginfo, Int(location(b, i)[1])) || deleterow!(ir, i)
    end
    return ir
end

"""
    inline_row!(p, state, d, item)

Row `d`, a `call` or `invoke` of the body or one that the plan adds, is not copied: `item`, an `InlineCallee` or a
`UnionSplit`, takes its place. The operands, type, flags and location are those that the row has when the plan is applied;
the first operand is the called function, so a call of `Core.invoke` is rewritten first.
"""
function inline_row!(p::Plan, state::PassState, d::Int, @nospecialize(item))
    k = kind(p, d)
    @assert (k === K_CALL || k === K_INVOKE) && isa(item, Union{InlineCallee,UnionSplit})
    callback!(p, d)
    push!(state.todo, Pair{Int,Any}(d, item))
    return nothing
end

"""
    applyplan(p, state)::UnifiedIR.IR

`rebuild`, with the calls that `inline_row!` noted. If the plan is empty, it is `p.ir` itself.
"""
function applyplan(p::Plan, state::PassState)
    todo = state.todo
    isempty(todo) && return first(rebuild(p))
    items = Vector{Any}(undef, nnumbers(p))
    extra = 0
    for (d, item) in todo
        items[d] = item
        isa(item, InlineCallee) && (extra += nrows(item.ir.body))
    end
    empty!(todo)
    new, _ = rebuild(p; extra) do w::Rewrite, d::Int
        inlineitem!(w, d, items[d], state)
    end
    return new
end

"In a callback: `item` takes the place of row `d`."
function inlineitem!(w::Rewrite, d::Int, @nospecialize(item), state::PassState)
    p = w.plan
    n = nrows(w.b.ir.body)
    args = Operand[]
    for x in operands(p, d)
        push!(args, w[x])
    end
    boundscheck = has_flag(rowflag(p, d), IR_FLAG_INBOUNDS) ? BOUNDSCHECK_OFF :
        state.propagate_inbounds ? BOUNDSCHECK_INHERITED : BOUNDSCHECK_ON
    if isa(item, UnionSplit)
        x = inlinesplit!(w, d, item, args, boundscheck, state)
    else
        x = inlinebody!(w, d, item::InlineCallee, args, boundscheck, state)
    end
    x === NOVALUE && return nothing # the region has ended
    if isrow(x) && rowof(x) <= n && !all(c -> c.canreplace === nothing, w.old.columns)
        # The callee returns an argument. What a column says of that row need not hold where the call was.
        i = row!(w.b, K_REFINE, 0, rowtype(w.b.ir, rowof(x)), FLAGS_VALUE)
        operand!(w.b, x)
        x = rowval(i)
    end
    replacewith!(w, x)
    return nothing
end

"""
    emitcall!(b, 𝕃, f, xs, T, flag=nothing)::Operand

Append a call of the builtin `f` with the arguments `xs`, of type `T`. Without `flag`, the flags follow from the effects of `f`.
"""
function emitcall!(b::Builder, 𝕃::AbstractLattice, @nospecialize(f), xs, @nospecialize(T), flag::Union{Nothing,UInt32}=nothing)
    i = row!(b, K_CALL, 0, T, flag === nothing ? IR_FLAG_NULL : flag)
    operand!(b, literalval!(b, f))
    for x in xs
        operand!(b, x)
    end
    flag === nothing && setflag!(b.ir, i, effectflags(𝕃, b.ir, i))
    return rowval(i)
end

"""
    inlinebody!(w, d, callee, args, boundscheck, state; target=0)::Operand

The body of `callee` at the end of the new body, in the place of row `d` with the arguments `args`, the function first.
Result and `target` as for `splicebody!`. `args` may be changed.
"""
function inlinebody!(w::Rewrite, d::Int, callee::InlineCallee, args::Vector{Operand}, boundscheck::Int, state::PassState;
                     target::Int=0)
    b = w.b
    𝕃 = state.lattice
    mi = callee.mi
    def = mi.def::Method
    around = b.loc
    loc = ir_inline_linetable!(owndebuginfo!(w), callee.debuginfo, around)
    b.loc = loc
    if should_insert_coverage(def.module, callee.debuginfo) &&
       (JLOptions().code_coverage_mode != 0 || !hascoverage(callee.ir.body))
        # The first marker of a callee also records the line of its definition. Only the mode that counts needs one more.
        row!(b, K_COVERAGE, 0, Nothing, IR_FLAG_NOUB)
    end
    spvals = NOVALUE
    if !validate_sparams(mi.sparam_vals)
        # This takes the arguments as the caller wrote them, so it comes before the others are changed.
        spvals = emitcall!(b, 𝕃, Core._compute_sparams, pushfirst!(copy(args), literalval!(b, def)), SimpleVector,
            IR_FLAGS_REMOVABLE)
    end
    n = callee.nargs
    if callee.isva && n > 0
        rest = args[n:end]
        T = tuple_tfunc(SimpleInferenceLattice.instance, Any[argextype(x, b.ir) for x in rest])
        args = push!(args[1:n-1], emitcall!(b, 𝕃, Core.tuple, rest, T))
    end
    if def.is_for_opaque_closure
        # In its body the first argument stands for what the closure has captured.
        captures = emitcall!(b, 𝕃, getfield, (args[1], literalval!(b, :captures)), rowtype(callee.ir, 1))
        args[1] = captures
    end
    b.loc = around
    return splicebody!(w, callee.ir, args; type=rowtype(w.plan, d), target, loc,
        context=CalleeContext(mi, spvals, boundscheck, 𝕃), callee.action, replace=constantrow!)
end

function hascoverage(b::Body)
    for i in 1:nrows(b)
        kind(b, i) === K_COVERAGE && return true
    end
    return false
end

# The line table of the new body, to which callees are added. Until now it is that of the old one, which stays as it is.
function owndebuginfo!(w::Rewrite)
    ir = w.b.ir
    di = ir.debuginfo
    di === w.old.debuginfo || return di::DebugInfoStream
    if isa(di, DebugInfoStream)
        di = copy(di)
        di.edges = copy(di.edges)
    elseif isa(di, DebugInfo)
        di = DebugInfoStream(nothing, di, 0)
    else
        di = DebugInfoStream(Int32[])
    end
    ir.debuginfo = di
    return di
end

#################################
# rows that depend on the call  #
#################################

"""
What the rows of a callee mean that depend on the call: a function for `splicebody!`.

- `spvals`: the row that computes the static parameters, `NOVALUE` if all are known
- `boundscheck`: what `boundscheck inherited` becomes
"""
struct CalleeContext
    mi::MethodInstance
    spvals::Operand
    boundscheck::Int
    lattice::AbstractLattice
end
function (c::CalleeContext)(x::Rewrite, i::Int)
    b = x.old.body
    k = kind(b, i)
    if k === K_BOUNDSCHECK
        if aux(b, i) != BOUNDSCHECK_INHERITED || c.boundscheck == BOUNDSCHECK_INHERITED
            copyrow!(x)
        else
            replacewith!(x, rowval(row!(x.b, K_BOUNDSCHECK, c.boundscheck, rowtype(x.old, i), rowflag(x.old, i))))
        end
    elseif k === K_SPARAM
        replacewith!(x, staticparameter!(c, x, aux(b, i), has_flag(rowflag(x.old, i), IR_FLAG_NOTHROW)))
    elseif k === K_SPARAM_ISDEFINED
        val = c.mi.sparam_vals[aux(b, i)]
        if isa(val, SimpleVector) && !(val[2]::Bool)
            replacewith!(x, isparameterdefined!(c, x, loadparameter!(c, x, aux(b, i), Any)))
        else
            replacewith!(x, literalval!(x.b, true))
        end
    elseif (k === K_FOREIGNCALL || k === K_CFUNCTION) && c.spvals === NOVALUE && !isempty(c.mi.sparam_vals)
        start = length(x.b.ir.body.operands)
        for y in operands(b, i)
            push!(x.b.ir.body.operands, x[y])
        end
        xs = Operands(x.b.ir.body.operands, start, noperands(b, i))
        ex = literal!(x.b, instantiated(auxvalue(b, i)::Expr, c.mi))
        replacewith!(x, rowval(row!(x.b, k, xs, ex, rowtype(x.old, i), rowflag(x.old, i), rowinfo(x.old, i), x.b.loc)))
    else
        copyrow!(x)
    end
    return nothing
end

loadparameter!(c::CalleeContext, x::Rewrite, k::Int, @nospecialize(T)) =
    emitcall!(x.b, c.lattice, Core._svec_ref, (c.spvals, literalval!(x.b, k)), T, IR_FLAGS_REMOVABLE)
# At run time, a `SimpleVector` stands for a static parameter that has no value.
function isparameterdefined!(c::CalleeContext, x::Rewrite, val::Operand)
    undef = emitcall!(x.b, c.lattice, isa, (val, literalval!(x.b, SimpleVector)), Bool, IR_FLAGS_REMOVABLE)
    return emitcall!(x.b, c.lattice, not_int, (undef,), Bool, IR_FLAGS_REMOVABLE)
end
"The value of static parameter `k` of the callee, after a check unless it is known to have one."
function staticparameter!(c::CalleeContext, x::Rewrite, k::Int, isdef::Bool)
    b = x.b
    val = c.mi.sparam_vals[k]
    T = Any
    if isa(val, SimpleVector)
        state = sptypes_from_meth_instance(c.mi)[k]
        if !state.undef
            isdef = true
            T = state.typ
        end
    elseif !has_free_typevars(val)
        val === Vararg || return literalval!(b, val)
        isdef = true
    end
    y = loadparameter!(c, x, k, T)
    if !isdef
        cond = isparameterdefined!(c, x, y)
        i = row!(b, K_THROW_UNDEF_IF_NOT, literal!(b, sp_at_idx((c.mi.def::Method).sig, k).name), Nothing)
        operand!(b, cond)
        setflag!(b.ir, i, effectflags(c.lattice, b.ir, i))
    end
    return y
end

"What a `foreigncall` or `cfunction` of `mi` holds, with the values of its static parameters in the types. A copy: others share `ex`."
function instantiated(ex::Expr, mi::MethodInstance)
    sig, vals = (mi.def::Method).sig, mi.sparam_vals
    instantiate(@nospecialize(T)) = ccall(:jl_instantiate_type_in_env, Any, (Any, Any, Ptr{Any}), T, sig, vals)
    new = Expr(ex.head)
    append!(new.args, ex.args)
    k = ex.head === :foreigncall ? 2 : 3
    new.args[k] = instantiate(ex.args[k])
    new.args[k+1] = svec(Any[instantiate(T) for T in ex.args[k+1]::SimpleVector]...)
    return new
end

################
# union splits #
################

"""
    inlinesplit!(w, d, split, args, boundscheck, state)::Operand

A `block` with a chain of tests in the place of row `d`: each case stands in an `if` and leaves the `block` with its value, and
behind the `if` comes the next case. The order is that of the cases, see `ir_inline_unionsplit!`. `NOVALUE` if no case
returns; then the region has ended.
"""
function inlinesplit!(w::Rewrite, d::Int, split::UnionSplit, args::Vector{Operand}, boundscheck::Int, state::PassState)
    b = w.b
    𝕃 = state.lattice
    T = rowtype(w.plan, d)
    block, rs = operation!(b, K_BLOCK, 1, 0, FLAGS_VALUE)
    open!(b, first(rs))
    returns = false
    rest = true # does anything get past the cases?
    n = length(split.cases)
    for k in 1:n
        case = split.cases[k]
        sig = case.sig::DataType
        cond = k == n && split.fully_covered && split.handled_all_cases ? NOVALUE :
            signaturetest!(b, 𝕃, split.atype, sig, args)
        if cond === NOVALUE
            returns |= inlinecase!(w, d, case.item, split.atype, sig, args, block, boundscheck, state)
            rest = false
            break
        end
        X, arms = operation!(b, K_IF, 2)
        operand!(b, cond)
        setflag!(b.ir, X, effectflags(𝕃, b.ir, X))
        open!(b, first(arms))
        returns |= inlinecase!(w, d, case.item, split.atype, sig, args, block, boundscheck, state)
        close!(b)
        open!(b, last(arms))
        row!(b, K_EXIT, X, Any, FLAGS_VALUE)
        close!(b)
    end
    if rest && !split.handled_all_cases
        # As in `ir_inline_unionsplit!`, the call has no info. Its flags are only those that follow from what it is.
        k = kind(w.plan, d)
        i = row!(b, k, aux(w.plan, d), T)
        for x in args
            operand!(b, x)
        end
        setflag!(b.ir, i, effectflags(𝕃, b.ir, i))
        exitwith!(b, block, rowval(i))
        returns = true
    elseif rest
        emitcall!(b, 𝕃, Core.throw_methoderror, args, Union{})
        cut!(w)
    end
    close!(b)
    returns && return rowval(row!(b, K_OUT, 0, T, FLAGS_VALUE))
    cut!(w)
    return NOVALUE
end

function exitwith!(b::Builder, block::Int, x::Operand)
    row!(b, K_EXIT, block, Any, FLAGS_VALUE)
    operand!(b, x)
    return nothing
end

"Are `args`, whose types are the parameters of `atype`, also those of `sig`? `NOVALUE` if that needs no test."
function signaturetest!(b::Builder, 𝕃::AbstractLattice, atype::DataType, sig::DataType, args::Vector{Operand})
    cond = NOVALUE
    condtype = Bool
    @assert fieldcount(atype) == fieldcount(sig)
    for q in 1:fieldcount(atype)
        S = fieldtype(sig, q)
        fieldtype(atype, q) <: S && continue
        T = isa_tfunc(𝕃, argextype(args[q], b.ir), Const(S))
        x = emitcall!(b, 𝕃, isa, (args[q], literalval!(b, S)), T)
        if cond === NOVALUE
            cond, condtype = x, T
        else
            condtype = and_int_tfunc(𝕃, condtype, T)
            cond = emitcall!(b, 𝕃, and_int, (cond, x), condtype)
        end
    end
    return cond
end

"One case of a split, up to its `exit`. Is there any?"
function inlinecase!(w::Rewrite, d::Int, @nospecialize(item), atype::DataType, sig::DataType, args::Vector{Operand},
                     block::Int, boundscheck::Int, state::PassState)
    b = w.b
    if isa(item, ConstantCase)
        val = item.val # `quoted`
        exitwith!(b, block, literalval!(b, isa(val, QuoteNode) ? val.value : val))
        return true
    end
    args = copy(args)
    for q in 1:fieldcount(atype)
        x, S = args[q], fieldtype(sig, q)
        isrow(x) && !(fieldtype(atype, q) <: S) || continue
        i = row!(b, K_REFINE, 0, tmeet(state.lattice, argextype(x, b.ir), S), FLAGS_VALUE)
        operand!(b, x)
        args[q] = rowval(i)
    end
    if isa(item, InvokeCase)
        info = item.info === NoCallInfo() ? nothing : item.info
        i = row!(b, K_INVOKE, literal!(b, item.invoke), rowtype(w.plan, d), flags_for_effects(item.effects), info)
        for x in args
            operand!(b, x)
        end
        exitwith!(b, block, rowval(i))
        return true
    end
    return inlinebody!(w, d, item::InlineCallee, args, boundscheck, state; target=block) !== NOVALUE
end
