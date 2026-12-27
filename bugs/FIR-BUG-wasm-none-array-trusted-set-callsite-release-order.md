---
id: FIR-BUG-wasm-none-array-trusted-set-callsite-release-order
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-27
reproduction: bugs/repro/ArrayTrustedSetCallSiteReleaseOrder.lean
regression: bugs/repro/ArrayTrustedSetCallSiteReleaseOrder.lean
---

# Summary

`ResidentArray.trustedSetCallSiteRewrite` and
`ResidentArray.trustedSetBangCallSiteRewrite` still store the new element into
an exclusive array slot before decrementing the displaced old element, leaving
`FIR-BUG-wasm-none-array-exclusive-release-order` unfixed on the trusted
call-site inline fast paths.

## Minimal reproduction

Inspect the two exclusive fast paths in
`Fir.Wasm.Emit.ResidentArray.trustedCallSiteRewrites` (`Array.set` and
`Array.set!`, enabled under `.arraysTrustedAvailable` in
`closedApplicationFamilySteps`).

## Exact commands

```sh
lake build Fir
lake env lean bugs/repro/ArrayTrustedSetCallSiteReleaseOrder.lean
```

## Expected semantics

Matching Lean 4's `lean_array_uset` and the repaired
`ResidentArray.replaceExclusiveElementBody` (`ResidentArray.lean:1301-1311`),
the exclusive update must decrement `elementLocal` **before** storing
`valueParam` into the array slot (matching `FIR-BUG-wasm-none-array-exclusive-release-order`).

## Actual behavior

In `Fir/Wasm/Emit/ResidentArray.lean:1423-1431` (`trustedSetCallSiteRewrite`)
and `:1487-1495` (`trustedSetBangCallSiteRewrite`), `storeObjectWord` executes
**before** `ResidentRelease.checkedDecrementLocal`.

## Proof or differential evidence

`bugs/repro/ArrayTrustedSetCallSiteReleaseOrder.lean` traverses both rewrites
in `ResidentArray.trustedCallSiteRewrites` and confirms `i32Store` precedes
`fir_dec_once` in their linearized instruction stream.

## Semantic impact

Diverges from `lean_array_uset` / `replaceExclusiveElementBody` release order
on exclusive `Array.set` / `Array.set!` calls in closed binaries linked with
`.arraysTrustedAvailable`, affecting Worker 12's `LinkerArrayWrite` refinement
proofs.

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentArray.lean` (`trustedSetCallSiteRewrite`,
`trustedSetBangCallSiteRewrite`). Worker 12 alerted by `fir/coord_agy`.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentArray.lean` (`trustedSetCallSiteRewrite` and
`trustedSetBangCallSiteRewrite`): both exclusive call-site fast paths now
decrement the displaced element (`ResidentRelease.checkedDecrementLocal`)
before storing the replacement (`storeObjectWord`), matching
`replaceExclusiveElementBody` and upstream `lean_array_uset`. Regressed via
`#guard` in `Fir/Wasm/Emit/ResidentArray.lean` and
`bugs/repro/ArrayTrustedSetCallSiteReleaseOrder.lean`.
