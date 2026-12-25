# History of changes to the compiler

The Julia compiler is not part of the public interface of Julia's `Core`, and may change in non-breaking Julia releases. This page lists breaking changes introduced to the compiler to aid in adapting to those changes, intended for packages that do interface with the compiler. It is maintained on a best-effort basis and may be incomplete.

## v1.15

### New option `unified` in `OptimizationParams`

`OptimizationParams` has the new option `unified::Bool`, a keyword and the last positional argument. If it is `true`, the optimizer works on [`UnifiedIR`](unifiedir.md) in place of `IRCode`. It is `false` by default, and then the same passes run as before.

Whatever the option is, two things change for packages that make objects of the compiler themselves:
- `VarTable` is now a `Union`. It still works in signatures, but in place of `VarTable(undef, n)` write `Vector{Compiler.VarState}(undef, n)`.
- `OptimizationState` and `InferenceCache` have a new last field each, `inferred` and `decoded`. Whoever calls the constructor with all fields has to add `nothing` or `IdDict{Core.CodeInstance,Any}()`.

With the option on, `run_passes_ipo_safe` still returns an `IRCode`. But the passes on `IRCode` (`slot2reg`, `ssa_inlining_pass!`, `sroa_pass!`, `adce_pass!`) need not run, and `optimize_until` counts the passes on `UnifiedIR`, of which there are fewer: `Compiler.pass_names(interp)` has their names. The name of a pass on `IRCode` still works and stops after the pass that has done the same. There is no code before `slot2reg` any more to stop at. `Base.code_ircode(f, types; unified=true)` gives the `UnifiedIR` itself.

A package that called `ssa_inlining_pass!`, `sroa_pass!` and `adce_pass!` in turn on an `IRCode` of its own can call `Compiler.optimize_ircode(ir, inlining_state)`, which runs the passes that the interpreter uses, whichever these are. The passes on `IRCode` are still there for others. An `AbstractInterpreter` that has methods of its own for them should set `unified=false`, also in case the default changes:
```julia
OptimizationParams(interp::MyInterpreter) = OptimizationParams(; unified=false)
```

### New option `unified` in `InferenceParams`

With `InferenceParams(; unified=true)`, inference works on [`UnifiedIR`](unifiedir.md), too, but only for interpreters with a method `infers_on_regions(::MyInterpreter) = true`. All others get the same frames as before. Until inference of such a frame ends, `sv.currpc` counts rows, there are no slots but the arguments, `sv.bb_states` is empty, and what is written into `sv.src.code` is not compiled. `source_statement`, `source_row`, `lowered_source`, `state_at`, `unassigned_variable`, `with_lowered_code` and `set_stmt_info!` do the same for both kinds of frame, see [Inference on a body, for interpreters of packages](@ref). Afterwards `sv.src` is the lowered code with its variables if `showsvariables(interp)`, as it is by default for interpreters that do not optimize.

## v1.14

### `get_inference_cache` now returns `InferenceCache` instead of `Vector{InferenceResult}`

Custom `AbstractInterpreter` implementations must now return an `InferenceCache` from `get_inference_cache` instead of a `Vector{InferenceResult}`. The `InferenceCache` type maintains an index for fast lookups by `MethodInstance`, improving inference performance for large compilation workloads.

To migrate, change:
```julia
struct MyInterpreter <: AbstractInterpreter
    inf_cache::Vector{InferenceResult}
end
MyInterpreter() = MyInterpreter(InferenceResult[])
get_inference_cache(interp::MyInterpreter) = interp.inf_cache
```

To:
```julia
struct MyInterpreter <: AbstractInterpreter
    inf_cache::InferenceCache
end
MyInterpreter() = MyInterpreter(InferenceCache())
get_inference_cache(interp::MyInterpreter) = interp.inf_cache
```

The `InferenceCache` type supports `push!`, iteration, and indexing for compatibility with common usage patterns.

## v1.12

### Changes to the `IRCode` type

The `linetable` field of `IRCode` has been removed, and the source line information is now available in a different format in the `debuginfo` field. ([#52415](https://github.com/JuliaLang/julia/pull/52415))

Related to the above, the `verify_linetable` function changed its signature from `verify_linetable(::Vector{Core.LineInfoNode})` to `verify_linetable(::DebugInfoStream, nstmts::Int64)`, the second argument being the number of statements.

`IRCode` now has a `valid_worlds` field, to explicitly communicate which worlds are
to be considered for type inference and optimization purposes. As 1.12 introduced world-age
partitioned bindings, this information is key to properly infer through global bindings.
An upper bound that is not constrained enough may lead to a failure to accurately infer and optimize these.

### `InstructionStream` constructors have gotten stricter

The constructor for `InstructionStream` now requires the arguments to be of exactly the correct types. The fields haven't changed, but for instance you need to cast the second argument called `type` to be a `Vector{Any}` instead of being able to pass in something like a `Vector{Type}` and relying on an automatic cast.

### `CodeInstance`s replacing certain uses of `MethodInstance`s

`CodeInstance` has gradually replaced `MethodInstance` in more and more places, over several
extensive PRs. `CodeInstance` holds the cached results of inference, and usually end up stored in
the `.cache` field of their parent `MethodInstance`s (with the `.next` field of `CodeInstance`
allowing a linked list to be formed by holding further `CodeInstance`s).

One notable change is that the first argument to `invoke` expressions is now a `CodeInstance`
instead of a `MethodInstance`.

The parent `MethodInstance` of a `CodeInstance` may be accessed with `Compiler.get_ci_mi(code_instance)`.

### `SpecInfo` replaces `MethodInfo`

`MethodInfo` was renamed to `SpecInfo`, and two fields `nargs::Int` and `isva::Bool` have been prepended to it, indicating how many arguments a specialization takes, and whether its signature is variadic (of the form `f(x...)`). ([#55976](https://github.com/JuliaLang/julia/pull/55976))

### Changes to `OpaqueClosure`s

`OpaqueClosure` now requires the first argument type of its source `IRCode` to be the type of
its environment (passed through `env...`), such as `Tuple{Int, Float64}` or `Tuple{}` for no captures. ([#54458](https://github.com/JuliaLang/julia/pull/54458))
