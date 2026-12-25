---
id: FIR-BUG-wasm-none-start-heap-persistent-count
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-25
reproduction: integration/talos/FirTalos/Binary/BinaryModel.lean
regression: integration/talos/FirTalos/Binary/BinaryModel.lean
---

# Summary

`BinaryBlocks`, the heap relation at the boundary of the binary model, allowed a persistent object whose
stored count is not zero. The emitted helpers for arrays, byte arrays and numbers trap on such an object.
The refinement statement covers every related start, so it covered starts on which correct programs trap.

## Minimal reproduction

The heap has one persistent empty string at address 66568. Its header is live and persistent, with count 1.
Before the fix, this heap was related by `BinaryBlocks` for every successful `compileBinaryArtifact`, and
`CanonicalFrom 0` failed for it. A persistent array with count 1 is admitted in the same way, and reaches the
trap in `requireLiveObject`.

## Exact commands

From the repository root, on the commit before the fix:

```text
rg -n 'persistent.*refCount|refCount.*persistent' Fir/Wasm/Concrete/SpecHeapCanonical.lean
rg -n 'requireLiveObject' -A 16 Fir/Wasm/Emit/ResidentArray.lean
```

The witness for the string was checked by the integration owner in Lean as `persistent_count_gap`.

## Expected semantics

A start describes memory that FIR code or a conforming host wrote. Both write count 0 for a persistent object
and only the known bits of the flags.

## Actual behavior

`HeapRel` reads the flags bit by bit and ignores the count of a persistent object. `BinaryBlocks` added the
range of the heap and the free lists, but not the exact header words.

## Proof or differential evidence

`persistent_count_gap` proves for every artifact that a related start without canonical headers exists. The trap
is read from the source of the emitted helpers, not from a run of a binary.

## Semantic impact

The refinement statement for programs that read a persistent array, byte array or number from their start could
not be proved, because it was false for such starts. No wrong generated code is known.

## Classification and triage

A gap in the model at the binary boundary. The hosted relation already asks for canonical headers.

## Workaround

None is needed.

## Upstream tracking

none

## Resolution and regression

`BinaryBlocks` now includes `CanonicalFrom 0`. `binaryHeapRel_represents` proves that each small owned heap still
has a related memory, and `BinaryBlocks.canonical` gives the fact to later proofs. The result of a run and the
answers of hosts use the same relation, so they have canonical headers too.
