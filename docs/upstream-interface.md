# Connecting to Lean's own LCNF semantics

Lean has an official semantics of impure LCNF since 2027-01-01
([#17731](https://github.com/leanprover/lean4/pull/17731), merged). A proof that the
impure passes preserve it is in
[#17732](https://github.com/leanprover/lean4/pull/17732), which is to stay open. Both
are by Henrik Böving, the first after prototypes by Andres Erbsen. This page compares
them with FIR, as read at commit `3c0e79962a4b`. Nothing here is agreed or proved
unless it says so.

## The two halves

| | Lean (#17732) | FIR |
| --- | --- | --- |
| From | the output of `toImpure` | Final Impure LCNF |
| To | the output of the impure passes, up to `toposort` | Wasm32 |
| Semantics of that program | `Heap`: weakest preconditions | [`Spec.step`](../Fir/LeanIR/Spec/Step.lean): a machine |
| Statement | `impurePipeline_correct` | `CompilerV2Goal`, not proved yet |
| About | a copy of the passes, compared with Lean's by tests | the FIR compiler |

The step from Lean to the output of `toImpure` is in neither half. Lean's proof assumes
what it needs about it (`ToImpureOk`) and tests that.

`impurePipeline_correct` says: if the declarations meet their contracts before the
passes, the compiled ones meet the translated contracts, without undefined behavior.
The contracts are about runs that end. They say nothing about a run that diverges.

## What is missing between them

One theorem would connect the two: if a program satisfies `Heap.ModuleOk` and the host
satisfies the contracts of the primitives, then `Spec.step` never goes wrong, and a run
that ends satisfies the contract of the entry.

With `CompilerV2Goal` this would give, for every Lean program that the proof covers: the
Wasm run does not go wrong, and if it ends, its result meets the contract. It would not
need `checkTier1Wide`, which rejects most large programs.

It would not give `UpstreamRefines` in [Contract.lean](../Fir/Compiler/Contract.lean).
That asks for a related Lean behavior also when the run diverges.

### A first version is proved

An experiment on the branch `experiment/lean-heap-link`, outside of `main`, proves the
theorem under conditions on the run (commit `bebae05f6`,
`integration/lean-semantics/`). `Spec` is unchanged there, and the proof uses only the
three standard axioms.

- **Statement:** call a function in a state that satisfies its contract. As long as the run
  meets no excluded state and no count overflows, `Spec.step` does not go wrong before the
  function returns, and the returned value satisfies the contract.
- **Excluded states:** the differences below, and what is not covered yet: constants, host
  calls, literals for floats and byte arrays, `inc` and `dec` marked persistent, and
  functions that return several values.
- **Use:** list reversal as Lean compiles it, with its contract proved in Lean's semantics.
  The theorem gives the result of `Spec.step` on `[1, 2, 3]`.

The excluded states are computed for one input at a time. To remove a condition for all
runs, one side must change, or a proof must show that compiled programs avoid the state.

## Where the definitions agree

Values, objects and undefined scalar fields; counts of a single thread; the order of
increments and frees when a closure is applied; join points; the choice of a `cases`
arm; which scalars are boxed. In both, a closure with too many arguments is released
before the first call, while Lean's runtime does it after that call
([card](../bugs/FIR-BUG-impure-none-overapplication-release-order.md)).

## Where FIR's machine goes wrong and Lean's semantics does not

"Scan" is a search of the compiled code of about 72,700 functions of Lean's own library,
about half on v4.37.1 and half on #17732. It is a test, not a proof.

| Case | Lean's `Heap` semantics | `Spec.step` | In compiled code |
| --- | --- | --- | --- |
| Applying an erased function | returns it, as the runtime does | goes wrong | yes ([card](../bugs/FIR-BUG-impure-none-erased-value-applied.md)); none in the scan, which follows calls within one file |
| Writing to a shared object | allowed | goes wrong | none in the scan |
| `cases` on an erased value | reads 0; erased is `box 0` | goes wrong; erased is a separate value | none directly in the scan |
| `cases` arm with fields, immediate value | allowed until a field is read | goes wrong | not scanned |
| `unbox` of an erased value, or of an immediate too large for the type | reads 0, or truncates | goes wrong | not examined |
| `USize` in the area of the other scalars | allowed | goes wrong | none in the scan |
| `dec` with `n > 1` | releases `n` times | goes wrong; `emitDec` asserts `n == 1` | none in the scan |
| `del` of an immediate value | allowed | goes wrong | none in the scan |
| Type of a captured value | checked at the call | checked when the closure is made | not examined |

For `cases`, Lean's `Impure` semantics, before the impure passes, has both rules that
FIR's machine needs (`DiscrOk` and `ShapeClaim`). `Heap` drops them.

## Other differences

- **Word size** is `System.Platform.numBits` in Lean's semantics and a parameter in
  FIR's. For Wasm32 the connecting theorem needs the hypothesis `numBits = 32`.
- **Counts** are unbounded in Lean's semantics. FIR's freeze on overflow, as `lean.h`
  does, and then `isShared` can answer differently.
- **Counts as a promise.** Lean's invariant allows a count that is too high, so a leak
  is possible. FIR's `wide_preservation` has exact counts.
- **Initialization and divergence** are in FIR's machine only.
- **Primitives.** Lean fixes contracts for ten, mostly array operations, and leaves the
  others to the user of the theorem.

## Lean versions

FIR uses v4.37.1. Lean's semantics is on master, which will become v4.39; the 4.38
branch does not have it. Master also changes the language that FIR reads:

- `letValues` and `returnValues`, for functions that return several values (`unboxResults`);
- literals for byte arrays and floats;
- new primitives: `Array.ensureExclusive`, `Array.setExclusiveNoDec`,
  `Array.usetExclusiveNoDec` and `ST.Prim.Ref.getField`.

The proof also found bugs in the passes. One is a leak when a scalar is boxed for a
borrowed join point parameter
([#17652](https://github.com/leanprover/lean4/pull/17652)). v4.37.1 has it. FIR's
`checkTier1Wide` rejects the example of that fix with "leaked jump locals", and
`Spec.step` ends with the leaked object still live.

## Questions

1. Can `Heap` keep the two `cases` rules of the `Impure` semantics?
2. Should writes to an object require that it is exclusive?
3. Can the word size be a parameter of the `Heap` semantics?
4. Is a statement about diverging runs planned?
5. Who would own the connecting theorem?
