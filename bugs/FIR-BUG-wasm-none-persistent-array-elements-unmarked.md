---
id: FIR-BUG-wasm-none-persistent-array-elements-unmarked
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-24
reproduction: Fir/Wasm/Emit/ResidentCache.lean
regression: integration/talos/artifact/resident-cache-client.mjs
---

# Summary

`fir_mark_persistent` marked an array but not its elements. Lean and the source
semantics (`Spec.persistAt`) mark everything reachable from the value.

## Minimal reproduction

In the `resident-cache` fixture, publish an array of size one whose element is an
ordinary constructor with count one.

## Exact commands

Write both headers to the fixture's memory, set the frontier behind them, and call
`resident_cache_set` with the address of the array.

## Expected semantics

Both objects have flags 3 and count 0.

## Actual behavior

The array has flags 3 and count 0. The element keeps flags 2 and count 1.

## Proof or differential evidence

`ownedBody` in `Fir/Wasm/Emit/ResidentCache.lean` visits the children of constructors
and closures, and returns for every other kind. `HeapRel.persist` proves the
refinement for `markPersistent`, which visits array elements too.

## Semantic impact

No wrong result is known: later increments and decrements of an element balance,
and the permanent array keeps its share. But the memory does not represent the
source heap after the constant is published, because the source cell of the element
is persistent. This blocks the proof for constants that contain arrays.

## Classification and triage

The helper predates counted arrays. When it was written, arrays were allocated
persistent and held no counted elements.

## Workaround

None.

## Upstream tracking

none

## Resolution and regression

The helper visits the elements up to the array's size, with the same code as for
constructor fields. `resident-cache-client.mjs` checks arrays with and without spare
capacity, and an opaque object that is not an array.
