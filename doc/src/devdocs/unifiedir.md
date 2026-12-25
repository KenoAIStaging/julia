# UnifiedIR

UnifiedIR is a representation of function bodies for the compiler in which control flow is part of the structure: a body is a table of
statements and a tree of regions. There are no basic blocks, no phi nodes and no dominator tree.

!!! note
    By default the optimizer works on [`IRCode`](@ref Julia-SSA-form-IR). `OptimizationParams(; unified=true)` makes it work on
    `UnifiedIR`, from inferred code to optimized code. Build with `JL_CPPFLAGS=-DJL_UNIFIED_IR_DEFAULT=1` to change the default. A
    body that the import or the export refuses takes the old way and is counted in `Compiler.UNIFIED_REFUSED`; the tests require zero.

The sources are in `Compiler/src/unified/`: `tables.jl` (the tables and the functions that read them), `builder.jl` (making a body),
`edit.jl` (changes in place), `verify.jl`, `show.jl`, `cfg.jl` (dominators and loops of code with jumps), `import.jl` and `importrows.jl`
(from code with jumps), and `export.jl` (back to it). `Compiler/src/ssair/unified.jl` has what needs types of the compiler, such as `IRCode`.
Their docstrings are the reference; this page is what one needs to read a body and to review a pass. Its examples are run by
`Compiler/test/unified/run.jl`.

## Reading a body

This is the greatest common divisor, as `show` prints it:

```text
func(%1::Int64, %2::Int64) {
  loop ^3 (%1, %2) {
    param %4::Int64, %5::Int64
    %6 = call ===(%5, 0)::Bool
    if ^7 %6 {
      exit ^3 (%4)
    } else {
      exit ^7
    }
    %10 = call @Base.rem(%4, %5)::Int64  [flag=0x10]
    continue ^3 (%5, %10)
  }
  out %12::Int64
  return %12
}
```

Every statement is a **row**, and rows are numbered as they are printed. `%6` is the value of row 6, and `^7` is the operation in row
7. An **operation** is a row that owns **regions**, the parts in braces. Lines with a `}` are not rows. Among operands, `@Base.rem` is
the value of a constant global, `$1` a static parameter that is known to be defined, `undef` no value, and anything else a literal.
`::T` is the type that inference found (it is left out if it is `Any` and the row has no value), and the brackets hold the flags
(`IR_FLAG_...`) and the extra columns of a package.

The model has five rules:

1. Everything that a statement can refer to is a row: also arguments, loop variables, caught exceptions, and values that meet after a
   branch.
2. A region is a straight line of rows that is entered at its start and ends in exactly one terminator.
3. There are four terminators. `return` and `unreachable` are what they were. `exit ^X (values)` leaves the operation `X` that is
   around it, however deep, and goes on after it; the `out` rows behind `X` receive the values. `continue ^L (values)` starts the
   region of the enclosing loop `L` again, with new values for its `param` rows.
4. A row can use the value of an earlier row in its own region or in a region around it, and no other.
5. Rows of a region run in their order.

A region cannot be entered in its middle, so what rule 4 allows is always computed: where `IRCode` asks for dominance, one looks at the
nesting. A value that is computed inside of an operation and used after it has to be carried out by an `exit`.

### The operations

| | |
|:--|:--|
| `block` | one region. Its use is that an `exit` can jump behind it, which makes any forward jump possible |
| `if %c` | two regions, for `true` and `false`. Throws a `TypeError` if `%c` is not a `Bool` |
| `loop (values)` | its region runs again for each `continue`. The end of the region is no jump back: every region ends in a terminator |
| `try (scope, state...)` | the body, and a handler that runs if something in the body throws. The scope is that of `ScopedValues`, `undef` if there is none, and holds in the body only |
| `ext` | an operation of a package, see below |

An operation that nothing exits is followed by `unreachable`. A `loop` may have several regions, which stand for irreducible control flow: it is entered at the first, and `continue ^L.2` goes to
the second. This is so rare that a pass would forget it. Therefore the name of the kind is `K_ANYLOOP`, and `isloop(body, i)` is true
only for loops with one region: a pass that has not thought of the others uses `isloop` and treats them as an operation that it does not
know. The compiler's own passes handle all of them.

### Exceptions

```text
func(%1::Any, %2::Any) {
  try ^3 (undef, undef, false) {
    %4 = call %1()::Any
    stash ^3 (1: %4, 2: true)
    %6 = call %2(%4)::Any
    exit ^3 (%6)
  } catch {
    param %8::Any, %9::Any, %10::Bool
    throw_undef_if_not %10 :x
    %12 = call tuple(%8, %9)::Any
    exit ^3 (%12)
  }
  out %14::Any
  return %14
}
```

This is `try x = f(); g(x) catch e; (e, x) end`. Each row in the body that may throw can continue in the handler. No jump says so. The
first `param` of the handler is the exception. The others are the *state* of the `try`: they start with the operands of the `try` after
the scope, and each `stash` replaces some of them, which it names by their numbers. The handler sees the state at the row that threw. So
a `stash` has an effect, although nothing uses it, and no row that may throw moves across one.

A jump out of a `try` leaves its handler, and one out of the handler pops the exception. Nothing has to be written for that. `x` above
also shows how a variable that may be undefined is represented: as two values, one of which is `undef` where there is none, and a
`Bool` that tells. `undef` is an operand only where values are handed on (`exit`, `continue`, `loop`, `try`, `stash`), and a use of
such a value has to be guarded.

### Unordered regions and operations of packages

These are for packages whose programs are equations. The compiler itself never makes them.

`ext` is a statement that the compiler does not know. It has any Julia object as its descriptor, operands, and one result or, if it has
regions, any number. Its regions are activations of their own, like the body of a closure: they end in `return`, and no jump or `stash`
leaves them.

A region marked `unordered` is a set of rows, not a sequence. Its rows can use later rows, and only uses decide what runs first:

```text
func(%1::Bool, %2::Int64) unordered {
  %3 = call @Base.add_int(%9, 1)::Int64
  if ^4 %1 unordered {
    %5 = call @Base.mul_int(%2, 2)::Int64
    exit ^4 (%5)
  } else {
    exit ^4 (%2)
  }
  out %8::Int64
  %9 = call @Base.neg_int(%8)::Int64
  return %3
}
```

Ask `isbefore(body, i, j)` whether one row comes before another, and never compare numbers; `defsfirst(body)` gives the rows so that
definitions come before uses. In a body without marks both cost nothing.

SROA and dead code work on such bodies; inference and the inliner do not. A program says in which order effects happen by handing the
result of one call to the next. So the passes keep these rules for the **order of effects**:

1. A row *orders* if it has an effect, may throw, may not end, or reads memory that another row may change.
2. A value *depends* on the row that makes it, if that orders, and on all that its operands depend on. If only a part of a value is
   used, such as one field of a `tuple`, only that part counts, and what selects it.
3. A value that depends on a row that orders is replaced only by one that depends on it too, even if a constant is known.
4. An order through a row lasts as long as the row. A row that nobody uses may go if it has no effect, does not throw and ends.
5. An operation in an ordered region, a `loop`, a `try` and an `ext` with regions run as one step. It waits for its operands and for
   what its rows that order need.

## Making and changing a body

A `Builder` appends rows in their final order. This makes `x -> x > 0 ? x : -x`, for an `Int`:

```julia
b = Builder()
x = emit!(b, K_PARAM; type=Int)
c = emit!(b, K_CALL, literalval!(b, Base.slt_int), literalval!(b, 0), x; type=Bool)
X, arms = operation!(b, K_IF, 2); operand!(b, c)
open!(b, arms[1])
emit!(b, K_EXIT, x; aux=X)
close!(b); open!(b, arms[2])
y = emit!(b, K_CALL, literalval!(b, Base.neg_int), x; type=Int)
emit!(b, K_EXIT, y; aux=X)
close!(b)
z = emit!(b, K_OUT; type=Int)
emit!(b, K_RETURN, z)
ir = finish!(b)
@test isempty(verify(ir))
```

Rows never move. A pass changes a body in one of two ways:

- **in place**, if the structure stays: `setoperand!`, `settype!`, `setflag!`, and `replacerow!` and `deleterow!` for rows that are
  neither terminators, `param`, `out`, `stash` nor operations. Numbers of rows stay valid;
- otherwise it copies the body into a new `Builder` in one walk, and changes it on the way. All numbers are new.

To find what flows into the `param` and `out` rows, do not look at terminators yourself. `feeds(body)` lists every row that hands on
values, be it an `exit`, a `continue`, a `stash`, or the operands of a `loop` or `try`:

```julia
received = [(binder(ir.body, f, k), value(ir.body, f, k)) for f in feeds(ir.body) for k in 1:f.count]
@test received == [(7, x), (7, y)]
```

## The passes

They are in `Compiler/src/ssair/unified_passes/`, and `driver.jl` calls them in this order:

| | |
|---|---|
| `decide!` (`decide.jl`) | which calls are inlined, split, or become an `invoke`; its rules are those of `ssair/inlining.jl` |
| rebuild (`splice.jl`) | puts the callees in |
| `sroa!` (`sroa.jl`) | fields of what does not change, comparisons, `ifelse`, `KeyValue` |
| `mutable!`, `finalizers!` (`mutable.jl`) | objects that nobody else sees, and calls of finalizers; only if `sroa!` has seen such an object |
| `globals!` (`globals.jl`) | reads and writes of globals name a `BindingPartition` |
| `dead!` (`dead.jl`) | constant branches, joins, all that nobody needs |
| rebuild | |

A pass is a function `pass!(p::Plan, state::PassState)`. It does not change the regions of the body: it reads through the plan `p` and
writes there what is to happen (`drop!`, `forward!`, `insertrow!`, `putregion!`, `joincolumn!`, ...), and `rebuild` makes the new body in one
walk. So several passes share a plan, and see what those before them have changed. Only the driver rebuilds. `values.jl` has what all of
them ask: the type of a value, the row that makes it, whether a row may go. The type lattice comes from the caller, in `state.lattice`.
An unordered body goes through the passes from `sroa!` on, without `globals!`, until nothing changes.

## What a pass has to keep

`verify(ir)` returns everything that is wrong with the form of a body: nesting, numbers of values, visibility, targets, the operands of
each kind. It takes time linear in the size. It cannot see the following, which is what to look for in a review:

1. **A row names one value for each run of its region.** `%4` in a loop is another value in the next iteration. What a pass knows of a
   row is no longer true for the same row after a `continue`. The same goes for a replacement: a `param` of a loop can become only a
   value from outside of the loop.
2. **Flags hold where the row stands.** A row may be `nothrow` because of a test above it. It does not move above a `refine`, above a
   row that may throw or not return, or above an operation with such a row or with a jump out of the region in it.
3. **`stash` has an effect.** It can go only if every path sets the same state again, or leaves the body, before a row that may throw.
4. **What a handler can see is used**: writes to an object that is used in the handler or after it cannot be delayed past a row that
   may throw.
5. **An operation can be removed** if nothing uses its `out` rows and it cannot throw itself, everything in it could be removed, it
   ends (a `continue` says that it may not), and no jump or `stash` in it goes to an operation around it.
6. **`undef` is not a value that a pass can choose.** Replacing a use by `undef`, because one of the edges carries it, is wrong.
7. **If the last `exit` of an operation goes, nothing after it is reached.** The `out` rows go too, and `unreachable` follows.
8. **The value of `gc_preserve_begin` is a token**: only `gc_preserve_end` and `exit` take one, and all exits of an operation must
   carry the same one.
9. **No recursion on the nesting.** 20,000 levels are possible.

Where there are unordered regions, a pass also keeps a dependency on a call that has an effect, even if it knows the value. Extra columns
(`ir.columns`) can forbid that the users of one row use another: `forward!` asks them, and returns `false` then.

## From and to code with jumps

`Compiler.import_ircode(ir)` and `Compiler.import_ssa(src, mi)` make a body from an `IRCode` or from stored code, `Compiler.export_ircode(ir)`
and `Compiler.export_codeinfo(ir, like)` go back. `UnifiedIR.import_slots(src, argtypes, sptypes)` takes lowered code; its variables become values.
Import throws an `ImportError` for damaged code, export an `ExportError` for unordered regions and for operations of a package.

A round trip keeps all statements that are not control flow, with their types, flags and locations. It does not keep blocks that only
jump, phi nodes that get one value, and code that is not reached, so the result has other numbers.

An object that the function makes and that the body of a `try` writes to is not part of the state of the `try`: nothing in a body, or in the
code that export makes of it, says that a handler sees the writes. Code generation and SROA on `IRCode` take care of that, and whoever else
changes exported code has to do so, too.

A handler uses values from before its `try` directly. If one may refer to an object, and neither the body nor what follows uses it, export
hands it to the handler through a `PhiCNode`: code generation clears the slot of that when the `try` is left, but would keep the object of a
value that a handler uses directly alive until the function returns. A pass need not care: this is decided by the uses that are left.

A `GlobalRef` as an operand of an `IRCode` has to be a constant in all worlds, or one of `Core` or `Base`. A pass that puts the value of
any other global in place of a `getglobal` row uses the `BindingPartition`, which `UnifiedIR` takes as an operand too.

## Inference on a body, for interpreters of packages

With `InferenceParams.unified`, inference works on a body with regions. An `AbstractInterpreter` of a package takes part only if it says so,
because its methods then see frames (`InferenceState`) of another form until inference of the frame ends:

- `sv.src.code`, `sv.ssavaluetypes`, `sv.stmt_info` and `sv.currpc` are about rows, not about statements of the lowered code;
- the only slots are the arguments. All other variables have become values, and `sv.bb_states` is empty;
- what is written into `sv.src.code` does not reach the code that is compiled.

Methods for `abstract_call`, `abstract_call_gf_by_type`, `concrete_eval_eligible`, `add_remark!` and the like stay as they are. These functions, which
work for frames of both forms, answer what a frame no longer says itself:

| question                                                | function                                           |
|:------------------------------------------------------- |:-------------------------------------------------- |
| Which statement of the lowered code is this about?      | `source_statement(sv)`, in place of `sv.currpc`    |
| What did `sv.currpc` say for statement `s`, afterwards? | `source_row(sv, s)`                                |
| What is known where a block starts?                     | `state_at(sv, block)`, in place of `sv.bb_states`  |
| What does the lowered code say?                         | `lowered_source(sv)`                               |
| Which variable may have no value here?                  | `unassigned_variable(sv)`                          |
| How can a method get other code?                        | `with_lowered_code(interp, sv, src)`               |
| How can a call get another `CallInfo`, afterwards?      | `set_stmt_info!(sv, s, info)`                      |

When a frame has ended, that is after `finishinfer!` for `AbstractInterpreter`, `sv.src` is code again. For an interpreter with `showsvariables(interp)`
it is the lowered code, with its variables, statement numbers and blocks, and with the types that were found: what inference on the lowered code leaves, too.
That is the default if the interpreter does not optimize. `typeinf_code(interp, mi, false)`, and so `code_typed` with `optimize=false` and
`code_warntype`, always give it. For all others the names of variables would be wasted time, so import does not keep them.

This interpreter writes down the result of every call, and gives some globals another value:

```julia
using .Compiler: AbstractInterpreter, ArgInfo, CallMeta, Future, InferenceCache, InferenceParams, InferenceResult, InferenceState, OptimizationParams,
    StatementState, get_inference_world, retrieve_code_info, source_statement, with_lowered_code

struct MyInterpreter <: AbstractInterpreter
    world::UInt
    cache::InferenceCache
    calls::Dict{Tuple{Core.MethodInstance,Int},Any}
    values::Dict{GlobalRef,Any}
end
Compiler.InferenceParams(::MyInterpreter) = InferenceParams(; unified=true)
Compiler.OptimizationParams(::MyInterpreter) = OptimizationParams()
Compiler.get_inference_world(interp::MyInterpreter) = interp.world
Compiler.get_inference_cache(interp::MyInterpreter) = interp.cache
Compiler.cache_owner(interp::MyInterpreter) = interp.calls # what it infers is for nobody else
Compiler.infers_on_regions(::MyInterpreter) = true
Compiler.showsvariables(::MyInterpreter) = true

function Compiler.abstract_call(interp::MyInterpreter, arginfo::ArgInfo, sstate::StatementState, sv::InferenceState)
    ret = @invoke Compiler.abstract_call(interp::AbstractInterpreter, arginfo::ArgInfo, sstate::StatementState, sv::InferenceState)
    return Future{CallMeta}(ret, interp, sv) do call, interp, sv
        interp.calls[(sv.linfo, source_statement(sv))] = call.rt # not `sv.currpc`
        call
    end
end
function Compiler.InferenceState(result::InferenceResult, cache_mode::UInt8, interp::MyInterpreter)
    sv = @invoke InferenceState(result::InferenceResult, cache_mode::UInt8, interp::AbstractInterpreter)
    sv === nothing && return nothing
    src = retrieve_code_info(sv.linfo, get_inference_world(interp)) # a copy
    any(x -> haskey(interp.values, x), src.code) || return sv
    replace!(x -> haskey(interp.values, x) ? QuoteNode(interp.values[x]) : x, src.code)
    return with_lowered_code(interp, sv, src)
end
```

A read of a variable that may have no value is a row of its own, `throw_undef_if_not`, in front of the statement that reads it. So a tool
that warns about such variables adds a method for `abstract_eval_statement_expr` and asks `unassigned_variable(sv)` there; the condition is `e.args[2]`.
Without a row for it there is nothing to warn about: import has seen that the variable has a value.

The docstrings of these functions, all in `Compiler/src/regions/variables.jl` but that of `infers_on_regions`, say more.

## Testing a pass

The tools are in `Compiler/test/unified/`. Include `setup.jl` first; it finds the `Compiler` that is to be tested.

**Text in, text out** (`parser.jl`). `parse_ir` reads what `show` prints, and more freely what a person writes: names in place of
numbers, no types where they do not matter, no targets for jumps to the innermost operation, comments. Literals and types are Julia
code. An object that Julia prints in another form, such as the `MethodInstance` of an `invoke`, is written as `&1` and given in
`objects`. `difference(a, b)` compares two bodies, not two texts, so the names do not matter:

```julia
ir = parse_ir("""
    func(%x::Int) {
      block {
        %y = call +(%x, 1)::Int   # any name will do
        exit (%y)
      }
      out %z::Int
      return %z
    }""")
replacerow!(ir, 3, K_CALL, (literalval!(ir, -), rowval(1), literalval!(ir, 1)))
@test difference(ir, parse_ir("""
    func(%1::Int) {
      block ^2 {
        %3 = call -(%1, 1)::Int
        exit ^2 (%3)
      }
      out %5::Int
      return %5
    }""")) === nothing
```

`exact_text(ir)` gives a text and a list of objects from which `parse_ir` makes the same body again, whatever is in it.

**The reference interpreter** (`interpreter.jl`). It says what a body means, and is written to be read. It reports a program that uses
an undefined value, reaches `unreachable`, or has a row that throws in spite of its `nothrow` flag, has an effect in spite of its
effect-free flag, or has a value that is not of its type. So it finds wrong flags and types even if the result is right:

```julia
@test interpret(ir, Any[5]).value == 4
settype!(ir, 3, Int8)
out = interpret(ir, Any[5])
@test out.kind === :invalid && out.row == 3
```

**Random programs** (`programs.jl`). `randomprogram(rng, size)` makes a program that ends and whose results and events depend on what
it does, and `shrink(fails, ir)` makes one smaller that shows a mistake. This is a complete test of a pass; the pass here is wrong,
because it forgets that a `stash` has an effect:

```julia
function pass!(ir)
    p = UnifiedIR.Plan(ir)
    for i in 1:nrows(ir.body)
        kind(ir.body, i) === K_STASH && UnifiedIR.drop!(p, i)
    end
    return first(UnifiedIR.rebuild(p))
end
fails(ir) = difference(interpret(ir, Any[1, 2]), interpret(pass!(copy(ir)), Any[1, 2])) !== nothing
programs = [randomprogram(Xoshiro(seed), 40) for seed in 1:300]
k = findfirst(fails, programs)
small = shrink(fails, programs[k])
@test nrows(small.body) < nrows(programs[k].body)
```

**Natively** (`compile.jl`). `compile(ir)` exports a body and makes a function of it, without inference or optimizer. `outcome` runs it, and
`difference` compares the two outcomes. The first parameter of the body stands for the function, as in `randomprogram(rng, size; self=true)`.

Such a test needs a control like this one: a mistake put into the pass, to see that the test finds it.
