---
id: FIR-BUG-wasm-none-closure-application-recycle-mismatch
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-25
reproduction: bugs/repro/ClosureApplicationRecycleMismatch.lean
regression: bugs/repro/ClosureApplicationRecycleMismatch.lean
---

# Summary

Emitted Wasm recycles exclusive closures (`fixed ≥ 1`, `allocationBytes ≥ 40`)
into the free lists during closure application, whereas the reusing hosted model
(`ConcreteResolver.reuseStep?`) returned `none` for `.closureMatches` and
`.closureProj` and never added the freed block to `MemoryState.released`.
The sections below describe the state before the fix.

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

1. Before the fix `bugs/repro/ClosureApplicationRecycleMismatch.lean` verified both
   `reuseStep? (.closureMatches ...) = none` and
   `reuseStep? (.closureProj ...) = none`, while
   `ResidentRuntime.internalizeClosureProjections` emits calls to
   `ResidentAllocator.recycleName` when `fir_heap_recycle` is present.
2. `integration/talos/FirTalos/Binary/HostedClosureMatches.lean` formally proved
   both post-match `HostedStoreRel` falsifications directly on `bc9f93538`
   (zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}`):
   - **Mid-prefix memory divergence (`projectedCaptureCount > 0`):**
     `FirTalos.Linking.hostedStoreRel_closureMatches_exclusive_post_memory_diverges`
     proves that when `takeClosureApplication` runs on an exclusive closure
     (`md.header.persistent = false`, `md.header.refCount = 1`) at an owned
     address `bits`, the host immediately calls `deleteObject` (writing
     `ObjectKind.freed.code` at `bits` while leaving `released` unchanged),
     whereas emitted `beginClosureApplication` leaves
     `b'.mem.read32 bits = ObjectKind.closure.code` (setting only `refCount := 0`
     and deferring deletion/recycling until the final `closureProj`); hence
     `¬ HostedStoreRel ... a' b'`.
   - **Free-list divergence (`projectedCaptureCount = 0`, `fixed ≥ 1`):**
     `FirTalos.Linking.hostedStoreRel_closureMatches_erasedExclusive_recycle_diverges`
     (retired with the fix) proved that because `reuseStep? (.closureMatches fn arity fixed) = none`,
     an initially empty `a.host.runtime.heap.released = []` remains `[]` in `a'`,
     whereas emitted `beginClosureApplication` with `recycle = true` pushes the
     freed block (`allocationBytes ≥ 40 ≥ leastReusable`) onto the Wasm free
     list (`b'.mem.read32 (entryAt (slot allocBytes)) = bits ≠ 0`), directly
     falsifying `HostedStoreRel.store.lists` (`FreeLists`), so
     `¬ HostedStoreRel ... a' b'`.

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

`reuseStep?` now has `closureMatchesReuse` and `closureProjReuse`
(`integration/talos/FirTalos/ConcreteReuse.lean`). A match on an exclusive
closure sets its count to zero and keeps the block. The last projection
releases it and adds it to `MemoryState.released`. If no capture is projected,
the match releases the closure at once. The new host field `closureRemaining`
counts the projections that are still to come.

The regression checks that both operations have a reusing version, and it runs
an application with a projected capture and one with an erased capture. In both
cases the block of the closure ends in the list. The theorem about the host
that allocates at the frontier,
`hostedStoreRel_closureMatches_exclusive_post_memory_diverges`, still holds for
`closureMatchesFn`.

The joint operation proof now covers both release points.
[`ClosureEntry.pair`](../integration/talos/FirTalos/Binary/ClosureEntry.lean)
uses the compiled recycler, the matched helper and the pending closure region.
Its projection operation covers the final projection, including release.
This discharges the two operation laws under the joint table interface.
Composing the entire table into `JointContract` remains open.

The [engine regression](repro/closure-take.mjs) checks the intermediate
memory before and after the last projection, immediate release for an
erased-only descriptor and subsequent reuse in two size classes. It also
runs two compiled closure programs three times each. Run the following in
the FIR worktree with its cache and temporary directory configured.

```sh
lake build Fir.Compiler.Contract Fir.Wasm.Emit.ResidentAllocator Fir.Wasm.Emit.ResidentReferenceCount
lake env lean --run bugs/repro/ClosureTakeInventory.lean
lake env lean --run bugs/repro/ClosureApplicationProgram.lean
node bugs/repro/closure-take.mjs
```
