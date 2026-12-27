---
id: FIR-BUG-wasm-none-binary-linker-usize-field-ops
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 9a5c665ceb32a1d211b7a6f69726d1b3632162b7
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: Fir/Compiler/LinkCoverage.lean
regression: bugs/repro/USizeConstructorFields.lean
---

# Summary

At `61a0d66f9` the binary compiler refused both accepted examples below.
The reproduction and negative theorems describe that revision.

`Fir.LeanIR.Spec.checkTier1Ownership .bits32` (`Accepted`) and
`Fir.Wasm.WasmSupported` (`binaryBackend.Supported`) both admit `LCNF.LetValue.uproj`
and `LCNF.Code.uset`, which `Fir.Wasm.lower` lowers to `RuntimeOp.usizeProj` and
`RuntimeOp.usizeSet`, yet `Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy`
contains no step that internalizes either runtime operation.

## Minimal reproduction

In `Fir/Compiler/LinkCoverage.lean` (`uprojCounterexampleModule` /
`uprojCounterexample_gap` and `usetCounterexampleModule` /
`usetCounterexample_gap`):

- `uprojCounterexampleModule`:
  `main (p : object, borrow := true) : usize := let u : usize := .uproj 0 p; return u`
- `usetCounterexampleModule`:
  `main (u : usize) : object := let p : object := .ctor BoxU.mk #[]; .uset p 0 u (return p)`

Both modules satisfy `Accepted m `main`, `(binaryBackend lookupExport).Supported m.program #[`main]`,
`NoErasedCachedCalls m.program`, `DirectErasedJumpsProgram m.program`, and
`NoApplyNameCollision m.program`, yet `compileBinaryArtifact m.program #[`main]` fails
with `ResidentPanicReport.Error.linker (Source.CompileError.manifest "resident linker left 1 function import(s)")`
(which is not `binaryTooLargeError`).

## Exact commands

From the repository root with the documented cache environment set, run

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
lake build Fir.Compiler.LinkCoverage
lake env lean --run bugs/repro/USizeConstructorFields.lean
node bugs/repro/usize-constructor-fields.mjs
```

## Expected semantics

Every program satisfying `Accepted m entry` and `(binaryBackend lookupExport).Supported m.program entries`
(with `entry ∈ entries`) must either compile cleanly through `compileBinaryArtifact` or
fail with `binaryTooLargeError`: either `ResidentRuntime.internalizeReadProjections` and
`ResidentMutation.internalizeSetters` (or dedicated resident steps in
`closedApplicationAvailablePolicy`) should internalize `RuntimeOp.usizeProj` and
`RuntimeOp.usizeSet`, or `binaryBackend.Supported` / `WasmSupported` should exclude them.

## Actual behavior

`ResidentRuntime.readProjectionName?` matches only `.objectProj` and `.scalarProj`
(ignoring `.usizeProj`), and `ResidentMutation.isSetter` matches only `.objectSet`
and `.scalarSet` (ignoring `.usizeSet`). Both runtime operations remain unlinked
imports after all steps of `closedApplicationAvailablePolicy`, causing
`ResidentLinker.checkPostconditions` (`requireZeroImports`) to fail closed.

## Proof or differential evidence

At `61a0d66f9` the proofs in `Fir/Compiler/LinkCoverage.lean` were
- `uprojCounterexample_gap`
- `usetCounterexample_gap`
- `binaryBackend_not_covers_current`: proves `¬ Covers (binaryBackend lookupExport)`
  for arbitrary `lookupExport` on the current compiler (parameterized only by the
  1-line inequality `reprStr (ResidentPanicReport.Error.linker (.manifest "resident linker left 1 function import(s)")) ≠ binaryTooLargeError`
  to isolate Lean's opaque `partial def Std.Format.be` and keep axioms strictly standard).

## Semantic impact

Each witness refuted binary `Covers` at that revision. A failed compilation
supplies no artifact for `Correct`.

## Classification and triage

Confirmed resident-linker coverage gap between `Fir/Wasm/WellFormed.lean` +
`Fir/Wasm/Lower.lean` (`uproj`/`uset`) and `Fir/Wasm/Emit/ResidentRuntime.lean` /
`Fir/Wasm/Emit/ResidentMutation.lean` / `Fir/Wasm/Emit/ResidentLinker.lean`.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

The repair at `783c181e0` classifies all six operations via
`RuntimeOp.constructorAccess`. The two resident passes use the same coordinate
arithmetic as the Wasm fragment, including the UInt32 immediate bound.

In `Fir/Compiler/LinkCoverage.lean`, `constructorField_helpers` proves selection,
generation, names and signatures for each supported field and setter ordinal.
`uprojCounterexample_fixed` and `usetCounterexample_fixed` consume this result
after lowering. Two separate compiler guards check import closure and encoding.
These results leave the general linker coverage proof open.

The engine regression checks the raw slot bytes and round-trips 134 values
through the stand-alone helpers and through a mixed constructor. It also checks
that adjacent fields survive, that the reserved-local example runs, and that
the fragment rejects the first slot beyond the immediate boundary.

At `94633ce47`, the proofs of `binary_core_and_unemitted_meetsContract`
and `binary_constants_meetsContract` both use the placed read and write
execution lemmas. The constants and word checks share `coreOrCache_iff`
and exercise both USize operations. No change to the source acceptance
policy or the binary contract is required.
