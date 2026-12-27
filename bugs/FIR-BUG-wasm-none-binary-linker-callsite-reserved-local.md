---
id: FIR-BUG-wasm-none-binary-linker-callsite-reserved-local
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

`Fir.Wasm.Emit.BinaryNames.prepare` escapes top-level declaration names to avoid
resident helper collisions, but does not escape function parameter or local `FVarId`s.
When a function calls any `inlineCold` resident call-site target (such as `.getTag`
from an object `cases`, `Nat.add`/`sub`/`mul`/`mod`/`land`/`shiftRight`,
`Nat.decEq`/`decLt`/`decLe`, `Array.set`/`set!`, or `USize.ofNat`/`toNat`) and has a
parameter or local `FVarId` matching one of the hardcoded inline temporary local names,
`Fir.Wasm.Emit.ResidentCallSite.reserveLocals` fails closed with `Error.reservedLocal`.

## Minimal reproduction

In `Fir/Compiler/LinkCoverage.lean` (`reservedLocalCounterexampleModule` /
`reservedLocalCounterexample_gap`):

- `main` takes one borrowed `tobject` parameter whose `FVarId` is
  `⟨`_fir_inline_getTag_object⟩` (the local reserved by
  `ResidentRuntime.getTagCallSiteRewrite`) and branches on it with `LCNF.Code.cases`.

This module satisfies `Accepted m `main`,
`(binaryBackend lookupExport).Supported m.program #[`main]`,
`NoErasedCachedCalls m.program`, `DirectErasedJumpsProgram m.program`, and
`NoApplyNameCollision m.program`, yet `compileBinaryArtifact m.program #[`main]` fails
with `ResidentCallSite.Error.reservedLocal `main `_fir_inline_getTag_object`
(which is not `binaryTooLargeError`).

## Exact commands

```text
LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build Fir.Compiler.LinkCoverage
```

The theorem `reservedLocalCounterexample_gap` in `Fir/Compiler/LinkCoverage.lean` proves
this discrepancy directly in Lean with only standard axioms.

## Expected semantics

`ResidentCallSite.reserveLocals` (or `BinaryNames.prepare`) should allocate fresh
function-local `FVarId`s disjoint from the function's existing parameters and locals
instead of rejecting arbitrary valid source `FVarId`s.

## Actual behavior

`ResidentCallSite.reserveLocals` checks whether any `requirement.1` in `rewrite.locals`
already occurs in `function.params` or `function.locals` and throws `.reservedLocal`.
Because `BinaryNames.prepare` leaves local `FVarId`s untouched, any source function
using one of those 31 names (including unprefixed names like `inlineNatShiftRightValue`
in `ResidentNatShift.lean`) fails linking.

## Proof or differential evidence

Proved in `Fir/Compiler/LinkCoverage.lean`: `reservedLocalCounterexample_gap`.

## Semantic impact

Refutes `Covers (binaryBackend lookupExport)` for accepted, supported programs whose
local `FVarId`s coincide with `ResidentCallSite` temporary local names.

## Classification and triage

Confirmed resident-linker hygiene gap in `Fir/Wasm/Emit/ResidentCallSite.lean`
(`reserveLocals`) and `Fir/Wasm/Emit/BinaryNames.lean`.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Open; formal counterexample proved in `Fir/Compiler/LinkCoverage.lean`.
