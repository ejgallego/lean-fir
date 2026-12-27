---
id: FIR-BUG-wasm-none-binary-linker-field-offset-overflow
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 9a5c665ceb32a1d211b7a6f69726d1b3632162b7
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: Fir/Compiler/LinkCoverage.lean
regression: Fir/Compiler/LinkCoverage.lean
---

# Summary

Neither `Fir.LeanIR.Spec.checkModule` (`Accepted`) nor `Fir.Wasm.WasmSupported`
bounds the field index/width/offset arguments of `.oproj`, `.sproj`, `.oset`, or
`.sset`, whereas `Fir.Wasm.Emit.ResidentRuntime.internalizeReadProjections` and
`Fir.Wasm.Emit.ResidentMutation.internalizeSetters` reject any computed byte offset
`≥ UInt32.size` (`2^32`).

## Minimal reproduction

In `Fir/Compiler/LinkCoverage.lean` (`bigOprojCounterexampleModule` /
`bigOprojCounterexample_gap` and `bigSprojCounterexampleModule` /
`bigSprojCounterexample_gap`):

- `bigOprojCounterexampleModule`:
  `main (p : object, borrow := true) : uint32 := let v : tobject := .oproj (2^30) p; let r : uint32 := .lit (.uint32 0); return r`
- `bigSprojCounterexampleModule`:
  `main (p : object, borrow := true) : uint8 := let b : uint8 := .sproj (2^30) 0 p; return b`

Both modules satisfy `Accepted m `main`, `(binaryBackend lookupExport).Supported m.program #[`main]`,
`NoErasedCachedCalls m.program`, `DirectErasedJumpsProgram m.program`, and
`NoApplyNameCollision m.program`, yet `compileBinaryArtifact m.program #[`main]` fails
with `ResidentRuntime.LinkError.projectionOffsetOverflow 4294967328`
(which is not `binaryTooLargeError`).

## Exact commands

```text
LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build Fir.Compiler.LinkCoverage
```

The theorems `bigOprojCounterexample_gap` and `bigSprojCounterexample_gap` in
`Fir/Compiler/LinkCoverage.lean` prove this discrepancy directly in Lean with only
standard axioms.

## Expected semantics

Either `Fir.LeanIR.Spec.Check.letDecl` / `Fir.LeanIR.Spec.Check.code` and
`Fir.Wasm.WasmSupported` should bound constructor field projection/setter coordinates
consistent with `ObjectLayoutLimits` (or wasm32 byte offsets `< UInt32.size`), or
the resident projection/setter emitters should handle out-of-range offsets without
failing compilation.

## Actual behavior

`Fir.Wasm.lower` accepts arbitrary `Nat` indices on `.oproj`, `.sproj`, `.oset`, and
`.sset`, and `ResidentRuntime.checkedProjectionOffset` / `ResidentMutation.checkedOffset`
fail during linking when `headerBytes + objectSlotBytes * index ≥ UInt32.size`
(or `headerBytes + objectSlotBytes * width + byteOffset ≥ UInt32.size`).

## Proof or differential evidence

Proved in `Fir/Compiler/LinkCoverage.lean`:
- `bigOprojCounterexample_gap`
- `bigSprojCounterexample_gap`

## Semantic impact

Refutes `Covers (binaryBackend lookupExport)` for accepted, supported programs whose
projection or setter byte offsets exceed `UInt32.size - 1`.

## Classification and triage

Confirmed admission vs. resident-linker mismatch between `Fir/LeanIR/Spec/Check.lean` +
`Fir/Wasm/WellFormed.lean` and `Fir/Wasm/Emit/ResidentRuntime.lean` /
`Fir/Wasm/Emit/ResidentMutation.lean`.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/WellFormed.lean`: added `objectFieldOffsetFitsU32`
(`Concrete.headerBytes + Concrete.objectSlotBytes * index < UInt32.size`) on
`.oproj` and `.oset`, and `scalarFieldOffsetFitsU32`
(`Concrete.headerBytes + Concrete.objectSlotBytes * width + byteOffset < UInt32.size`,
which also bounds `width < UInt32.size` and `byteOffset + bytes < UInt32.size` for
every scalar width `bytes ≤ 8 ≤ Concrete.headerBytes = 32`) on `.sproj` and `.sset`.

Regression proofs in `Fir/Compiler/LinkCoverage.lean`:
- `bigOprojCounterexample_rejected`
- `bigSprojCounterexample_rejected`
- `bigOsetCounterexample_rejected`
- `bigSsetCounterexample_rejected`
prove that `WasmSupported` (and therefore `(binaryBackend lookupExport).Supported`)
now rejects all four overflowing field operations.
