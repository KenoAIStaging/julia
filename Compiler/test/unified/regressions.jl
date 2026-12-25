# This file is a part of Julia. License is MIT: https://julialang.org/license

# Programs that the passes on `IRCode` get wrong, or did when `UnifiedIR` was made.

using Test
using Core.IR

include("../setup_Compiler.jl")
include("../irutils.jl")

# Folding a branch can show that a block is dead when the optimizer has passed that block already, or something that refers to
# it. The passes on `IRCode` get these programs wrong, so without the switch they must not run natively.
# In the first one the catch block is the header of a loop whose way back goes away, when SROA shows that the inner loop does not repeat.
@noinline compact_dead_throws(x::Int) = Base.inferencebarrier(x) > 10 ? error() : x
const COMPACT_DEAD_COUNT = Ref(0)
@noinline compact_dead_limit(n::Int) = (COMPACT_DEAD_COUNT[] += 1) > 100 && error("runs forever")
function compact_dead_back_edge(x::Int)
    n = 0
    tries = 0
    try
        compact_dead_throws(x)
    catch
        while true
            n += 1
            compact_dead_limit(n)
            try
                compact_dead_throws(x)
            catch
                while true
                    tries += 1
                    again = Ref(false)
                    again[] || break
                    x += tries
                    x += 2tries
                end
            end
            n == 5 && return tries
        end
    end
    return -1
end
# Here the branch back to `@label again` still seems possible when the optimizer is at the block behind it.
function compact_dead_upsilon(x::Int, y::Int)
    v = y
    a = Ref(false)
    b = Ref(false)
    try
        a[] || @goto check
        @label again
        v = 2y
        compact_dead_throws(v)
        @label check
        compact_dead_throws(x)
        b[] && @goto again
    catch
        return v
    end
    return -1
end
function compact_dead_phi(x::Int, n::Int)
    a = Ref(false)
    b = Ref(false)
    v = n > 3 ? x : nothing
    a[] || @goto check
    @label again
    v isa Int && (x *= 2)
    v = n > 2 ? x : nothing
    @label check
    x += 1
    b[] && @goto again
    return x
end
for form in (:slots, :regions)
    interp = inference_on(form; opt_params=Compiler.OptimizationParams(; unified=true))
    function optimized(f, optimize_until=nothing)
        argtypes = Base.tuple_type_tail(only(methods(f)).sig)
        ir = only(Base.code_ircode(f, argtypes; interp, optimize_until))[1]
        Compiler.verify_ir(ir)
        return ir
    end
    # Both handlers are still there. Whether they need a `PhiCNode` is up to the optimizer.
    @test count(@nospecialize(x) -> isa(x, EnterNode), optimized(compact_dead_back_edge).stmts.stmt) == 2
    for optimize_until in ("CC: ADCE", nothing)
        run(f, args...) = (COMPACT_DEAD_COUNT[] = 0; call_optimized(optimized(f, optimize_until), args...))
        @test run(compact_dead_back_edge, 20) == 5
        @test run(compact_dead_back_edge, 1) == -1
        @test run(compact_dead_upsilon, 20, 5) == 5
        @test run(compact_dead_upsilon, 1, 5) == -1
        @test run(compact_dead_phi, 5, 7) == 6
    end
end
if Compiler.unified_enabled()
    @test compact_dead_back_edge(20) == 5
    @test compact_dead_upsilon(20, 5) == 5
    @test compact_dead_upsilon(1, 5) == -1
    @test compact_dead_phi(5, 7) == 6
end

# Evaluation of optimized code with a `try` when a variable that the handler uses becomes constant, loses an assignment or
# becomes undefined
@noinline Base.@assume_effects :foldable irinterp_try_g(y::Int) = y > 10 ? throw(DomainError(y)) : y
# `v` becomes constant
Base.@assume_effects :foldable @inline function irinterp_try_const(x::Int, y::Int)
    v = 0
    try
        v = x
        irinterp_try_g(y)
        v = x + 1
        irinterp_try_g(y + 5)
    catch
        return v
    end
    return -1
end
irinterp_try_const_caller(y) = irinterp_try_const(41, y)
# one of the assignments to `v` becomes dead code
Base.@assume_effects :foldable @inline function irinterp_try_dead(flag::Bool, y::Int)
    v = 1
    try
        if flag
            v = 2
            irinterp_try_g(y + 5)
        end
        irinterp_try_g(y)
    catch
        return v
    end
    return -1
end
irinterp_try_dead_caller(y) = irinterp_try_dead(false, y)
# `v` becomes undefined
Base.@assume_effects :foldable @inline function irinterp_try_undef(flag::Bool, y::Int)
    if flag
        v = y
    end
    try
        irinterp_try_g(y)
    catch
        return @isdefined(v) ? v : -2
    end
    return -1
end
irinterp_try_undef_caller(y) = irinterp_try_undef(false, y)
for form in (:slots, :regions)
    interp = inference_on(form; opt_params=Compiler.OptimizationParams(; unified=true))
    # The values, after the callee was inlined and its handler has stayed. Whether that needs a `PhiCNode`
    # is up to the optimizer.
    function results(f, callee, args)
        ir = only(Base.code_ircode(f, (Int,); interp))[1]
        Compiler.verify_ir(ir)
        @test !any(isinvoke(callee), ir.stmts.stmt)
        @test any(@nospecialize(x) -> isa(x, EnterNode), ir.stmts.stmt)
        return map(y -> call_optimized(ir, y), args)
    end
    @test results(irinterp_try_const_caller, :irinterp_try_const, (20, 7, 1)) == (41, 42, -1)
    @test results(irinterp_try_dead_caller, :irinterp_try_dead, (20, 7, 1)) == (1, -1, -1)
    @test results(irinterp_try_undef_caller, :irinterp_try_undef, (20, 7)) == (-2, -1)
end
if Compiler.unified_enabled() # irinterp gets the first and the last wrong
    @test map(irinterp_try_const_caller, (20, 7, 1)) == (41, 42, -1)
    @test map(irinterp_try_dead_caller, (20, 7, 1)) == (1, -1, -1)
    @test map(irinterp_try_undef_caller, (20, 7)) == (-2, -1)
end

# A call of an opaque closure checks its arguments and its result against the type of the closure, also if it is inlined.
closure_arg(r) = (Base.Experimental.@opaque (x::Int, y) -> (x, y))(r[], 1)
closure_result(r) = (Base.Experimental.@opaque Tuple{Any}->Int x -> x)(r[])
closure_both(r) = (Base.Experimental.@opaque Tuple{Union{Int,Float64}}->Int x -> x)(r[])
closure_unused(r) = ((Base.Experimental.@opaque Tuple{Union{Int,Float64}}->Int x -> x)(r[]); 1)
closure_handled(r) = try; (Base.Experimental.@opaque Tuple{Any}->Int x -> x)(r[]); catch e; (e::TypeError).got; end
for form in (:slots, :regions)
    interp = inference_on(form; opt_params=Compiler.OptimizationParams(; unified=true))
    for (f, result) in ((closure_arg, (2, 1)), (closure_result, 2), (closure_both, 2), (closure_unused, 1), (closure_handled, 2))
        ir = only(Base.code_ircode(f, (Base.RefValue{Any},); interp))[1]
        Compiler.verify_ir(ir)
        @test !any(x -> Meta.isexpr(x, (:new_opaque_closure, :invoke)), ir.stmts.stmt)
        @test call_optimized(ir, Ref{Any}(2)) === result
        if f === closure_handled
            @test call_optimized(ir, Ref{Any}(2.5)) === 2.5
        else
            @test_throws TypeError(:typeassert, "", Int, 2.5) call_optimized(ir, Ref{Any}(2.5))
        end
    end
end

# `getfield` with an order and something that says whether to check the bounds: that has to be a `Bool`.
order_checked(x, check) = getfield(Ref{Any}(x), :x, :not_atomic, check[])
order_unused(x, check) = (getfield(Ref{Any}(x), :x, :not_atomic, check[]); 1)
for form in (:slots, :regions), (f, result) in ((order_checked, 5), (order_unused, 1))
    interp = inference_on(form; opt_params=Compiler.OptimizationParams(; unified=true))
    ir = only(Base.code_ircode(f, (Int, Base.RefValue{Any}); interp))[1]
    @test call_optimized(ir, 5, Ref{Any}(true)) === result
    @test_throws TypeError call_optimized(ir, 5, Ref{Any}(1))
end
