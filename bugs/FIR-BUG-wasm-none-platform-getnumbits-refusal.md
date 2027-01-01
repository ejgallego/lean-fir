---
id: FIR-BUG-wasm-none-platform-getnumbits-refusal
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2027-01-01
reproduction: Fir/Compiler/PrimitiveTableProbes.lean
regression: Fir/Compiler/PrimitiveTableProbes.lean
---

# Summary

On 51a1c6d29 the resident implementation of `System.Platform.getNumBits`
returns the target width, but the source primitive table refuses the call.

## Minimal reproduction

Use the impure signature from Lean, a single owned tagged argument (Unit,
payload zero), an empty heap and world zero. Query the private oracle.

## Exact commands

Run `lake build Fir.Compiler.OwnedArguments Fir.Compiler.PrimitiveTableProbes`
and check this file with `lake env lean` on the affected revision.

```lean
import Fir.Compiler.PrimitiveTableProbes
import Fir.Compiler.OwnedArguments
open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract Fir.Compiler.Primitives
run_cmd Elab.Command.liftCoreM do
  let some sig ← LCNF.getImpureSignature? `System.Platform.getNumBits | throwError "absent"
  let some result := ImpureType.ofExpr? sig.type | throwError "no result"
  for p in sig.params do logInfo m!"{p.type} borrow {p.borrow}"
  let req : Request .bits32 := {name := sig.name, params := sig.params, result, args := #[.object (.tagged 0 (by decide))], publicIO := false, attr := ⟨[]⟩}
  match callPrimitives.meaning req #[] 0 with
  | .refuse s => logInfo m!"refused: {s}"
  | .ok (.object (.tagged n _)) _ _ _ => logInfo m!"returned {n}"
  | _ => throwError "unexpected reply"
```

## Expected semantics

Return the natural number of bits in a target word, preserving heap and world.

## Actual behavior

The source replies `refused: unsupported arguments`. The wasm32 helper
returns i32 65, the tagged encoding of 32.

## Proof or differential evidence

The command above reproduces the source refusal. In `LinkerMiscResident.lean`,
`platformGetNumBits_runs` and `platformNumBits_eq_32` establish the binary
result for a closed module with the adapted helper installed.

## Semantic impact

The two executions disagree about whether the external call succeeds.
The refusal becomes a defined failure in the source semantics.

## Classification and triage

The private primitive dispatch omits a resident query. Its name appears
among the exceptions in `PrimitiveTableProbes.outsideLeaf`.

## Workaround

None.

## Upstream tracking

Local to FIR.

## Resolution and regression

The leaf row uses the target word size. The regression exercises the pipeline
signature and checks the exact reply from the full private oracle.
