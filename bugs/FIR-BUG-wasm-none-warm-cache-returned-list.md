---
id: FIR-BUG-wasm-none-warm-cache-returned-list
status: open
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: none
regression: none
---

# Summary

The link between the hosted model and the binary compares the returned caches
as equal lists (`LinkedResult.caches`, `ObserverView.caches`, the cache premise
of `hostedStore_binaryRuns`). For a warm start this equality is false, in two
cases that `LegalInput` admits. Found while proving the warm start of
`HostedStoreRel`; no run of the compiler is involved.

## Counterexamples

Both use only definitions: `readInstance` (hosted) and `returnedCaches`
(binary), read right after the start.

1. A constant that the linker dropped. The module declares the constants
   `[A, B]`. Nothing reachable from the exports uses `A`, so the binary keeps
   the one slot `[B]`. The caller starts with `caches = [(A, v), (B, w)]`.
   - Hosted: both constants are declared, both slots are filled, and
     `readInstance` returns `[(A, v), (B, w)]`.
   - Binary: `returnedCaches` returns the filled slots and then the caches of
     the caller without a slot: `[(B, w), (A, v)]`.

2. A repeated name. With the same module the caller starts with
   `caches = [(A, v), (A, v'), (B, w)]`. Both installers use `List.lookup`,
   which takes the first entry.
   - Hosted: `[(A, v), (B, w)]`.
   - Binary: `[(B, w), (A, v), (A, v')]`.
   The lists are not permutations of each other.

`LegalInput` only has `entrySlot` (the entry is uncached or a slot). It does
not say that every cache names a slot of the binary, nor that a name occurs
once.

## Consequence

A theorem with the list equality needs a premise that the contract does not
give (no cache names a dropped constant). `ResultRel` does not need the
equality: it is existential in the runtime, and `GenuineCaches` and
`Ownership.global` speak about each global alone.

## Resolution

- The link asks only that each cache the binary returns is a cache of the
  hosted result.
- The binary model returns what its slots hold (`returnedCaches`). A cache of
  the caller without a slot has no place in an instance and is not returned.
  The example after `readSlots_installSlots` covers a repeated name, an empty
  slot and a cache without a slot.
- For the next call, `ResultRel.legalNext` needs that every returned cache has a
  slot. `binaryRuns_slotted` gives this for every run, with no premise on the
  start.

The card stays open until the warm start of `HostedStoreRel` uses this.
