---
id: FIR-BUG-wasm-none-cached-export-evaluator-name
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: Fir/Wasm/Emit/CachedExport.lean
regression: Fir/Wasm/Emit/CachedExport.lean
---

# Summary

An existing declaration named `constant._fir_evaluate` can leave the export
of a cached `constant` pointing at its original initializer.

## Minimal reproduction

Use three nullary LCNF declarations. Let `constant` return 42, define
`constant._fir_evaluate` separately and have `entry` use `.fap constant #[]`.
Lowering assigns a cache slot to `constant`. Route its export. The permanent
test uses the resulting module shape, with distinct initializer bodies.

## Exact commands

Run `lake build Fir.Wasm.Emit.CachedExport` and
`lake env lean Fir/Wasm/Emit/CachedExport.lean`.

## Expected semantics

The initializer runs on a cache miss. Every later export call reads the
same cached value as an internal reference. Existing names remain bound
to their original definitions.

## Actual behavior

At `fb5a9d19d`, finding the helper name among definitions skips routing.
Finding it among imports causes a compile error.

## Proof or differential evidence

The three-declaration lowering probe reported a cached name and a collision.
The exported body was unchanged before the fix. Both original symbolic
modules passed `validateModule` while the two `routesCollision` tests failed.
Neither the source language nor `SupportedEntries` reserves this suffix.

## Semantic impact

Hosted adaptation and resident linking both call `CachedExport.route`.
Repeated evaluation can allocate another object or repeat a panic report.

## Classification and triage

The compiler owns the helper name and must avoid collisions when generating it.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

In `b2d47289a`, routing tests the complete cache read for idempotence and
chooses a fresh evaluator across definitions and imports. The lowering
probe now shows a changed export. The `routesCollision` tests check the
exact new wrapper, preserved declarations, a numeric suffix collision,
successful validation and stability under repeated routing.
