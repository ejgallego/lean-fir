---
id: FIR-BUG-wasm-none-binary-linker-rewrite-probe-name
status: confirmed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 9a5c665ceb32a1d211b7a6f69726d1b3632162b7
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: Fir/Compiler/LinkCoverage.lean
regression: none
---

# Summary

`Fir.Wasm.Symbol.binaryPlain` escapes `"memory"` and names starting with `"fir_"`,
but does not escape names starting with `"_fir_"`. In particular, a source declaration
named `_fir_resident_link_rewrite_probe` passes `BinaryNames.prepare` unescaped and
causes `Fir.Wasm.Emit.ResidentLinker.applyPersistentPlan` to fail closed with
`"reserved linker rewrite-probe declaration _fir_resident_link_rewrite_probe"`.

## Minimal reproduction

In `Fir/Compiler/LinkCoverage.lean` (`probeNameCounterexampleModule` /
`probeNameCounterexample_gap`):

- `_fir_resident_link_rewrite_probe (u : uint32) : uint32 := return u`

This module satisfies `Accepted m `_fir_resident_link_rewrite_probe`,
`(binaryBackend lookupExport).Supported m.program #[`_fir_resident_link_rewrite_probe]`,
`NoErasedCachedCalls m.program`, `DirectErasedJumpsProgram m.program`, and
`NoApplyNameCollision m.program`, yet
`compileBinaryArtifact m.program #[`_fir_resident_link_rewrite_probe]` fails with
`ResidentPanicReport.Error.linker (Source.CompileError.manifest "reserved linker rewrite-probe declaration _fir_resident_link_rewrite_probe")`
(which is not `binaryTooLargeError`).

## Exact commands

```text
LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build Fir.Compiler.LinkCoverage
```

The theorem `probeNameCounterexample_gap` in `Fir/Compiler/LinkCoverage.lean` proves
this discrepancy directly in Lean with only standard axioms.

## Expected semantics

`BinaryNames.prepare` is documented to separate all source definitions from linker
internal names. Either `Fir.Wasm.Symbol.binaryPlain` should also escape `"_fir_"`
(or `rewriteProbeName`), or `ResidentLinker.applyPersistentPlan` should pick a fresh
probe name (or rename the probe to start with `"fir_"`).

## Actual behavior

`Symbol.binaryPlain `_fir_resident_link_rewrite_probe` evaluates to `true`, so
`BinaryNames.prepare` leaves the declaration name unchanged, and
`ResidentLinker.applyPersistentPlan` rejects it on entry.

## Proof or differential evidence

Proved in `Fir/Compiler/LinkCoverage.lean`: `probeNameCounterexample_gap`.

## Semantic impact

Refutes `Covers (binaryBackend lookupExport)` for accepted, supported programs
containing a declaration named `_fir_resident_link_rewrite_probe`.

## Classification and triage

Confirmed name-separation gap between `Fir/Wasm/Symbol.lean` (`binaryPlain`) and
`Fir/Wasm/Emit/ResidentLinker.lean` (`rewriteProbeName`).

## Workaround

`Fir/Compiler/LinkCoverage.lean` explicitly isolates the side condition
`NoProbeNameCollision` on its constructive end-to-end linking theorem until
`binaryPlain` or `rewriteProbeName` is fixed.

## Upstream tracking

none

## Resolution and regression

Open; formal counterexample proved in `Fir/Compiler/LinkCoverage.lean`.
