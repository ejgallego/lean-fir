---
id: FIR-BUG-wasm-none-post-oom-rewind-invariants
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-25
reproduction: bugs/repro/PostOomRewindInvariants.lean
regression: bugs/repro/PostOomRewindInvariants.lean
---

# Summary

After an OOM trap sets the heap frontier to `0xFFFFFFFF`, (1) `fir_heap_rewind`
accepts aligned addresses beyond `memory.size * 65536` (violating
`AtFrontier.inside`), and (2) calling a zero-allocating cold cache before
rewinding writes `0xFFFFFFFF` into `persistentFloor`, permanently bricking
`fir_heap_rewind`.

## Minimal reproduction

A compiled binary exporting `triggerOom` (`Array.mkEmpty (2 ^ 32)`) and
`readColdZero` (reading a zero-allocating `.closedLazy` constant returning `42`).
1. Trigger OOM (`frontier := 0xFFFFFFFF` on a 2-page / 131,072-byte memory),
   then call `fir_heap_rewind(196608)`.
2. Trigger OOM, call `readColdZero(0)` before rewinding, then call
   `fir_heap_rewind(checkpoint)`.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/PostOomRewindInvariants.lean
```

## Expected semantics

1. `fir_heap_rewind(addr)` should reject any `addr > memory.size * 65536`
   (matching `fir_heap_set_frontier`), preserving `AtFrontier.inside`.
2. `ResidentCache.cacheSetFunction`'s `retainFloor` should not copy an unaligned
   `0xFFFFFFFF` OOM sentinel into `persistentFloor` and permanently brick
   recovery via `fir_heap_rewind`.

## Actual behavior

1. `ResidentAllocator.rewindFunction` (`ResidentAllocator.lean:181-198`) and
   `cacheAwareRewindFunction` (`:206-237`) check `current < address` (always
   false when `current = 0xFFFFFFFF`), `address >= 1024`, and alignment, but
   omit `pagesForEnd address <= memory.size`. Calling `fir_heap_rewind(196608)`
   succeeds on a 2-page (131,072-byte) memory, leaving `frontier = 196608 > 131072`.
2. `ResidentCache.cacheSetFunction` (`ResidentCache.lean:289-291`)
   unconditionally executes `persistentFloor := fir_heap_frontier()`. Calling
   `readColdZero(0)` after OOM returns `85` (tagged `42`) and stores
   `0xFFFFFFFF` into `persistentFloor`; every subsequent `fir_heap_rewind`
   clamps to `0xFFFFFFFF` and traps on `requireAligned`.

## Proof or differential evidence

`bugs/repro/PostOomRewindInvariants.lean` reproduces both failures directly in
Talos `Wasm.run` (and both also reproduce identically in Node/V8).

## Semantic impact

Breaks the documented `oomFrontierMark` recovery invariant (`ResidentAllocator.lean:20-22`)
and violates `AtFrontier.inside` (`FreeListsCode.lean:27`) after OOM.

## Classification and triage

W7 emitter bugs in `Fir/Wasm/Emit/ResidentAllocator.lean` (`rewindFunction`,
`cacheAwareRewindFunction`) and `Fir/Wasm/Emit/ResidentCache.lean`
(`cacheSetFunction`). Routed to W7 (`Astra`).

## Workaround

Hosts must always call `fir_heap_rewind(checkpoint)` with a previously saved
in-bounds checkpoint immediately after catching an OOM trap and before invoking
any other export.

## Upstream tracking

none

## Resolution and regression

Both rewind functions check the required page count before changing any
free list or frontier. During exhaustion an immediate or null cache result
leaves the prior floor intact. Retaining a new heap graph requires a valid
frontier, so that case traps before marking the graph. The Talos regression
checks rejection, recovery and a subsequent warm hit. The resident allocator
and cache clients also check the page bound and the retained floor.
