---
id: FIR-BUG-wasm-none-binary-model-warm-cache
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-25
reproduction: bugs/repro/BinaryModelWarmCache.lean
regression: bugs/repro/BinaryModelWarmCache.lean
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

Fixed in the model; the compiler, the emitter and the emitted bytes are unchanged.

`binarySlots art` now lists the lazy constants whose slot survives linking, with
their source names, in slot order: the source declarations whose prepared name
is an initializer of `art.linked`. `binaryInitialStore` takes these names and
installs every filled cache of `init.state.caches` in the globals of its slot
(value global `2 * i + 1`, flag global `2 * i` set to `1`). `returnedBehavior`
returns the filled slots read back in slot order, and no other caches: see
`FIR-BUG-wasm-none-warm-cache-returned-list`. With no slots the start store is
the former one (`binaryInitialStore_nil`) and a run returns no caches
(`returnedBehavior_nil`). A start without filled slots has the former store
(`binaryInitialStore_cold`).
`returnedCaches_start_perm` is the round trip for a start with one cache per
name, all of them slots.

The bytes carry no names, so `BytesOnlyRuns` in `Fir/Compiler/Contract.lean`
now compares artifacts with equal bytes and equal `slots`.

`bugs/repro/BinaryModelWarmCache.lean` is the regression. On the program above
the warm start returns `42` with `0` panic reports, the cold start returns `42`
with `1` panic report and leaves `lazyOob` cached, and a second call from the
returned state reports nothing.

The theorems that link the binary to the hosted model still start the hosted
machine cold. They apply to artifacts without slots, as the end theorems did
before (`art.source.initializers = #[]`). The warm start of `HostedStoreRel`
is the next step.
