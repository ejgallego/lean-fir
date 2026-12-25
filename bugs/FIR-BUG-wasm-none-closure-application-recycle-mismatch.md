---
id: FIR-BUG-wasm-none-closure-application-recycle-mismatch
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-25
reproduction: bugs/repro/ClosureApplicationRecycleMismatch.lean
regression: none
---

# Summary

Emitted Wasm recycles exclusive closures (`fixed ≥ 1`, `allocationBytes ≥ 40`)
into the free lists during closure application, whereas the reusing hosted model
(`ConcreteResolver.reuseStep?`) returns `none` for `.closureMatches` and
`.closureProj` and never adds the freed block to `MemoryState.released`.

## Minimal reproduction

Inspect `FirTalos.Concrete.reuseStep?` on `.closureMatches` and
`.closureProj` versus `ResidentRuntime.internalizeClosureProjections` /
`internalizeClosureMatches` when `ResidentAllocator.recycleName` is linked.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/ClosureApplicationRecycleMismatch.lean
```

## Expected semantics

Under `Hosting.lists`, the reusing hosted model and the emitted Wasm allocator
must agree on which released blocks enter the free lists (`ReleasedBlockIndex`
vs `[0..1023]` free lists) after every runtime operation.

## Actual behavior

Under `ResidentLinker.commonSteps` (`Fir/Wasm/Emit/ResidentLinker.lean:782-799`),
`.allocator` runs before `.closureProjections` and `.closureMatches`, so
`recycle = true` in `ResidentRuntime.lean:981, 1239`, causing
`canonicalClosureApplicationRelease` to call `fir_heap_recycle` on exclusive
closures with `allocationBytes ≥ 36`. Meanwhile
`FirTalos.Concrete.reuseStep?` (`ConcreteResolver.lean:76-86`) omits
`.closureMatches` and `.closureProj`, falling back to `ClosureRuntime.takeClosureApplication`
-> `deleteObject` (without adding to `MemoryState.released`).

## Proof or differential evidence

`bugs/repro/ClosureApplicationRecycleMismatch.lean` verifies both
`reuseStep? (.closureMatches ...) = none` and `reuseStep? (.closureProj ...) = none`,
while `ResidentRuntime.internalizeClosureProjections` emits calls to
`ResidentAllocator.recycleName` when `fir_heap_recycle` is present.

## Semantic impact

An exclusive closure with captures is consumed immediately on the hosted
side. The resident side defers recycling until the final projection. A
proof for this case must account both for the intermediate state and for
the released block in the final free list. The reproduction checks helper
selection and the emitted call, without executing the whole application.

## Classification and triage

W6/W7 model alignment gap in `integration/talos/FirTalos/ConcreteResolver.lean`
(`reuseStep?`). Routed to W6 (`Claude`).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

unresolved
