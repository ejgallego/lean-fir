---
id: FIR-BUG-wasm-none-binary-model-warm-cache
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-25
reproduction: bugs/repro/BinaryModelWarmCache.lean
regression: none
---

# Summary

`binaryModel` advertises `.closedLazy` constants in `binarySlots`, allowing warm
`LegalInput` states, yet `binaryInitialStore` always starts with every cache
flag global set to `0` (cold) and never installs `init.state.caches`; this makes
`Contract.Correct binaryModel prims` false on `.closedLazy` constants that emit
a panic report.

## Minimal reproduction

A Tier-1 `Accepted` module with a `.closedLazy` constant `lazyOob` calling
out-of-bounds `Array.get!Internal ◾ 42 (Array.mkEmpty 0) 5` (returning `42` and
appending an out-of-bounds panic report) and a regular entry `entry` reading
`lazyOob`. Start from a warm `LegalInput` with `globals = [(lazyOob, 42)]` and
`caches = [(lazyOob, 85)]`.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/BinaryModelWarmCache.lean
```

## Expected semantics

From a warm legal state where `lazyOob` is already cached, `Spec` takes a cache
hit and returns `42` with an empty trace (`0` panic reports). `ArtifactRefines`
requires `binaryRuns` to emit an equal trace (`0` panic reports).

## Actual behavior

`binarySlots art` contains `` `lazyOob ``, admitting the warm `LegalInput`.
`binaryInitialStore` initializes from `m.initialStore` (cache flag global `0`),
so `binaryRuns` takes a cold cache miss, re-executes `lazyOob`, and returns
`42` (`Wasm.Value.i32 85`) with `1` panic report. In addition, `returnedBehavior`
echoes `init.state.caches` unchanged instead of reading back newly filled cache
globals.

## Proof or differential evidence

`bugs/repro/BinaryModelWarmCache.lean` confirms `Spec.checkTier1Ownership`
accepts `entry`, `` `lazyOob ∈ binarySlots art ``, and running `Wasm.run` from
`binaryInitialStore d warmInit` produces `returnedBehavior = .terminates` with
`1` panic report (`#[.report ...] ≠ #[]`).

## Semantic impact

The additional panic report disagrees with the expected warm source trace.
The executable witness checks entry ownership and target behavior. A formal
counterexample to `Contract.Correct binaryModel prims` also needs the complete
`LegalInput` and source behavior evidence. A live Wasm instance preserves its
cache globals between calls.

## Classification and triage

Defect in `integration/talos/FirTalos/Binary/BinaryModel.lean` (`binarySlots`,
`binaryInitialStore`, `returnedBehavior`). Routed to W6 (`BinaryModel` owner).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

unresolved
