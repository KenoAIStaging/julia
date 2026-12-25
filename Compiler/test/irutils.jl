# This file is a part of Julia. License is MIT: https://julialang.org/license

include("setup_Compiler.jl")

using Core.IR
using .Compiler: IRCode, IncrementalCompact, singleton_type, VarState
using Base.Meta: isexpr
using InteractiveUtils: gen_call_with_extracted_types_and_kwargs

argextype(@nospecialize args...) = Compiler.argextype(args..., VarState[])
# For tests of the passes on `IRCode`, whatever Julia is built to use. `form` as in `inference_on`.
ircode_interp(form::Symbol=:slots) = inference_on(form; opt_params=Compiler.OptimizationParams(; unified=false))
code_typed1(args...; kwargs...) = first(only(code_typed(args...; kwargs...)))::CodeInfo
macro code_typed1(ex0...)
    return gen_call_with_extracted_types_and_kwargs(__module__, :code_typed1, ex0)
end
get_code(args...; kwargs...) = code_typed1(args...; kwargs...).code
macro get_code(ex0...)
    return gen_call_with_extracted_types_and_kwargs(__module__, :get_code, ex0; is_source_reflection = false)
end

"""
    inference_on(form::Symbol; kwargs...) -> interp::NativeInterpreter

An interpreter that infers either on lowered code (`:slots`) or on `UnifiedIR` (`:regions`), whatever the default is. Code that is inferred and
not optimized (see `unoptimized`) looks different: the first has all variables, all branches and `Core.Const(x)` for what is dead, the second is in SSA form
and has only what control can get to. So a test that needs such code as an input should say which. `kwargs` are other `InferenceParams`.
"""
function inference_on(form::Symbol; opt_params=Compiler.OptimizationParams(), kwargs...)
    @assert form in (:slots, :regions)
    return Compiler.NativeInterpreter(; inf_params=Compiler.InferenceParams(; unified = form === :regions, kwargs...), opt_params)
end

"""
    unoptimized(form::Symbol, f, types) -> src::CodeInfo

What the inference of `inference_on(form)` leaves for the optimizer. `code_typed` with `optimize=false` always gives the form `:slots`, since a
reader wants to see the variables.
"""
unoptimized(form::Symbol, @nospecialize(f), @nospecialize(types)) = unoptimized(inference_on(form), f, types)
function unoptimized(interp::Compiler.NativeInterpreter, @nospecialize(f), @nospecialize(types))
    match = only(Base._methods_by_ftype(Base.signature_type(f, types), -1, Compiler.get_inference_world(interp)))
    return Compiler.typeinf_frame(interp, match, #=run_optimizer=#false).src
end

# check if `x` is a statement with a given `head`
isnew(@nospecialize x) = isexpr(x, :new)
issplatnew(@nospecialize x) = isexpr(x, :splatnew)
isreturn(@nospecialize x) = isa(x, ReturnNode) && isdefined(x, :val)
isisdefined(@nospecialize x) = isexpr(x, :isdefined)

# check if `x` is a dynamic call of a given function
iscall(y) = @nospecialize(x) -> iscall(y, x)
function iscall((src, f)::Tuple{IR,Base.Callable}, @nospecialize(x)) where IR<:Union{CodeInfo,IRCode,IncrementalCompact}
    return iscall(x) do @nospecialize x
        singleton_type(argextype(x, src)) === f
    end
end
function iscall(pred::Base.Callable, @nospecialize(x))
    if isexpr(x, :(=))
        x = x.args[2]
    end
    return isexpr(x, :call) && pred(x.args[1])
end

# check if `x` is a statically-resolved call of a function whose name is `sym`
isinvoke(y) = @nospecialize(x) -> isinvoke(y, x)
isinvoke(sym::Symbol, @nospecialize(x)) = isinvoke(mi->mi.def.name===sym, x)
isinvoke(pred::Function, @nospecialize(x)) = isexpr(x, :invoke) && pred((x.args[1]::CodeInstance).def)

fully_eliminated(@nospecialize args...; retval=(@__FILE__), kwargs...) =
    fully_eliminated(code_typed1(args...; kwargs...); retval)
fully_eliminated(src::CodeInfo; retval=(@__FILE__)) = fully_eliminated(src.code; retval)
fully_eliminated(ir::IRCode; retval=(@__FILE__)) = fully_eliminated(ir.stmts.stmt; retval)
function fully_eliminated(code::Vector{Any}; retval=(@__FILE__), kwargs...)
    length(code) == 1 || return false
    retstmt = only(code)
    isreturn(retstmt) || return false
    retval === (@__FILE__) && return true
    retval′ = retstmt.val
    if retval′ isa QuoteNode
        retval′ = retval′.value
    end
    return retval′ == retval
end
macro fully_eliminated(ex0...)
    return gen_call_with_extracted_types_and_kwargs(__module__, :fully_eliminated, ex0; is_source_reflection = false)
end

let m = Meta.@lower 1 + 1
    @assert isexpr(m, :thunk)
    orig_src = m.args[1]::CodeInfo
    global function make_codeinfo(code::Vector{Any};
                                  ssavaluetypes::Union{Nothing,Vector{Any}}=nothing,
                                  slottypes::Union{Nothing,Vector{Any}}=nothing,
                                  slotnames::Union{Nothing,Vector{Symbol}}=nothing)
        src = copy(orig_src)
        src.code = code
        nstmts = length(src.code)
        if ssavaluetypes === nothing
            src.ssavaluetypes = nstmts
        else
            src.ssavaluetypes = ssavaluetypes
        end
        src.debuginfo = Core.DebugInfo(:none)
        src.ssaflags = fill(zero(UInt32), nstmts)
        if slottypes !== nothing
            src.slottypes = slottypes
            src.slotflags = fill(zero(UInt8), length(slottypes))
        end
        if slotnames !== nothing
            src.slotnames = slotnames
        end
        return src
    end
    global function make_ircode(code::Vector{Any};
                                slottypes::Union{Nothing,Vector{Any}}=nothing,
                                verify::Bool=true,
                                kwargs...)
        src = make_codeinfo(code; slottypes, kwargs...)
        if slottypes !== nothing
            ir = Compiler.inflate_ir(src, slottypes)
        else
            ir = Compiler.inflate_ir(src)
        end
        verify && Compiler.verify_ir(ir)
        return ir
    end
end

"""
    run_pass(name::Symbol, ir::IRCode, interp=nothing) -> ir::IRCode

One pass of the optimizer on code written by hand: `:inlining`, `:sroa`, or `:dead`, the removal of dead code. These are the
passes on `UnifiedIR` if the build has them switched on, and those on `IRCode` otherwise. The result is verified.

Both give code that does the same, but with other blocks and statement numbers. So a test should ask what the code does
(`Core.OpaqueClosure(ir)`) and what is left in it (`iscall`, `isinvoke`, `isnew`), not where.
"""
function run_pass(name::Symbol, ir::IRCode, interp::Union{Nothing,Compiler.AbstractInterpreter}=nothing)
    @assert name in (:inlining, :sroa, :dead)
    unified = Compiler.unified_enabled()
    inlining = interp === nothing ? nothing :
        Compiler.InliningState(Any[], interp, IdDict{Core.MethodInstance,Core.CodeInstance}(), unified)
    if unified
        𝕃ₒ = interp === nothing ? Compiler.SimpleInferenceLattice.instance : Compiler.optimizer_lattice(interp)
        state = Compiler.PassState(𝕃ₒ, inlining)
        body = Compiler.import_ircode(ir)
        body = name === :inlining ? Compiler.inline(body, state) : Compiler.simplify(body, state; dead = name === :dead)
        ir = verified_export(body)
    elseif name === :inlining
        ir = Compiler.ssa_inlining_pass!(ir, inlining, false)
    elseif name === :sroa
        ir = Compiler.sroa_pass!(ir, inlining)
    else
        ir, _ = Compiler.adce_pass!(ir, inlining)
    end
    Compiler.verify_ir(ir)
    isempty(ir.new_nodes) && return ir
    ir = Compiler.compact!(ir) # `sroa_pass!` leaves what it adds to be put in
    Compiler.verify_ir(ir)
    return ir
end
function verified_export(body::Compiler.UnifiedIR.IR)
    problems = Compiler.UnifiedIR.verify(body)
    isempty(problems) || error("the body is not valid: $(first(problems))")
    return Compiler.export_ircode(body)
end

"Call the optimized code `ir` of a function that is no closure."
function call_optimized(ir::IRCode, args...)
    ir = Compiler.copy(ir)
    ir.argtypes[1] = Tuple{}
    return Core.OpaqueClosure(ir)(args...)
end

"The optimized code `src` of `mi` as a frame of constant evaluation, with `code` for its result."
function evaluation_frame(interp::Compiler.AbstractInterpreter, code::Core.CodeInstance, mi::Core.MethodInstance,
                          argtypes::Vector{Any}, src::CodeInfo)
    Compiler.unified_enabled() || return Compiler.IRInterpretationState(interp, code, mi, argtypes, src)
    worlds = Compiler.WorldRange(code.min_world, code.max_world)
    return Compiler.callstate(interp, Compiler.decodedbody(interp, code, mi, src), mi, worlds)
end
