module

public import Fir.LeanIR.Spec.Ownership.Check
public import Fir.LeanIR.Spec.Proofs.ArgsLive
public import Fir.LeanIR.Spec.Proofs.NativeCount

/-!
# Semantics of Final Impure LCNF

Final Impure LCNF is the compiler's program after the `saveImpure` pass, which
is what `EmitC` receives. This is FIR's semantics of that language, for 32-bit
and 64-bit targets. The compiler theorems start from it.

Not modeled: threads and tasks, calls from the host back into the program,
exhaustion of memory or stack, and the wrapper around `main`. The safety theorems
do not cover a host that writes to `ST.Ref` or `IO.Ref`; see
`ExternalOracle.Admissible`.

The definitions, in reading order:

1. `Fir.LeanIR.Arch`: word size, scalar types and the finite `ImpureType`.
2. `Spec.Model`: values, heap, machine state, and the interface of the host.
3. `Spec.PrimitiveTypes`: what Lean's typing guarantees about primitive calls.
4. `Spec.Step`: `step`, one total and deterministic transition.
5. `Spec.Execution` and `Spec.Behavior`: `Executes`, finite and infinite runs,
   and which events are public.
6. `Spec.Check`: `Module.WF`, the structural check of a captured program.
7. `Spec.HeapWF`: `Ownership`, the invariant on reference counts and loans, and
   `ExternalOracle.Admissible`, the assumption about the host.

The main results:

- `executes_unique`: every start has exactly one behavior.
- `represents_retain`, `represents_release`, `represents_exclusive`: reference counts
  agree with Lean's own verified model of them.
- `checked_executes`: a program that passes the strict check `checkOwnership`
  never goes wrong, for every admissible host and exclusivity policy.
- `wide_preservation`: for the larger class of `checkTier1Wide`, which the
  compiler accepts, ownership holds at every step, and the run can go wrong only
  at a `ShapeGuard`: `unreach`, a missing case, or a value whose representation
  contradicts its Lean type.

No check accepts a program with an initialization order. That part of the
machine is only tested.

The files of this folder are the definitions. `Spec/Ownership` has the ownership
checks and their proofs, `Spec/Proofs` the other lemmas, and `Spec/Tests` the
regression tests.

`Fir.Validation.SpecCorpus` runs the machine on programs compiled by Lean and
compares the results with native values. `make examples` builds it together with
the regression tests.
-/

@[expose] public section
