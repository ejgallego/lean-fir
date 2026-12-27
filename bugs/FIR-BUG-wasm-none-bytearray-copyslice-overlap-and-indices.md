---
id: FIR-BUG-wasm-none-bytearray-copyslice-overlap-and-indices
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-27
reproduction: bugs/repro/ByteArrayCopySliceOverlapAndIndices.lean
regression: bugs/repro/ByteArrayCopySliceOverlapAndIndices.lean
---

# Summary

`ResidentByteArray.copySliceFunctionFor` has three semantic bugs: (1) self-aliasing
overlapping copies (`src == dest`, `destOff > srcOff`) corrupt bytes via forward
`memcpy` instead of `memmove`; (2) valid `srcOff`/`destOff`/`len ≥ 2^32` trap
unmarked in `decodeNatural32Function` instead of clamping; and (3) owned heap
`Nat` arguments `srcOff`, `destOff`, `len` are never decremented.

## Minimal reproduction

1. Self-aliasing overlap:
   `let b := (ByteArray.emptyWithCapacity 8).push 1 |>.push 2 |>.push 3 |>.push 4; b.copySlice 0 b 1 3 true`
2. Wide index:
   `ByteArray.copySlice ByteArray.empty (2^32) ByteArray.empty 0 0 false`

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/ByteArrayCopySliceOverlapAndIndices.lean
```

## Expected semantics

1. Matching Lean 4 (`lean_byte_array_copy_slice` / `memmove`):
   `b.copySlice 0 b 1 3 true` returns `#[1, 1, 2, 3]`.
2. Wide `srcOff ≥ src.size` returns `dest`; wide `destOff` clamps to `dest.size`;
   wide `len` clamps to `src.size - srcOff` (including multi-limb `Nat ≥ 2^64`).
3. Owned `srcOff`, `destOff`, and `len` heap `Nat`s are released before return.

## Actual behavior

1. `Fir/Wasm/Emit/ResidentByteArray.lean:389-415, 1136-1158` reuses `dest` in
   place without checking `sourceParam == destinationParam` and copies forward
   byte-by-byte, returning `#[1, 1, 1, 1]`.
2. `Fir/Wasm/Emit/ResidentByteArray.lean:372-387, 1066-1086` decodes all three
   `Nat` parameters through `decodeNatural32Function`, which traps bare
   `.unreachable` on `≥ 2^32` (and `BinaryModel` classifies the trap as `.goesWrong`).
3. `copySliceFunctionFor` never decrements `sourceOffsetParam`,
   `destinationOffsetParam`, or `lengthParam` (confirmed owned in Lean 4.37.1
   LCNF: `def ByteArray.copySlice @&src srcOff dest destOff len exact : obj`).

## Proof or differential evidence

`bugs/repro/ByteArrayCopySliceOverlapAndIndices.lean` runs both Tier-1 `Accepted`
programs in Talos on the compiled `.wasm` binary, observing `[1, 1, 1, 1]`
instead of `[1, 1, 2, 3]` for overlap and `trap=unreachable, marked=false,
read as: goesWrong` for `srcOff = 2^32`.

## Semantic impact

Miscompiles buffer-shifting / LZ77-style `ByteArray.copySlice` calls, leaks
owned `Nat` arguments `≥ 2^31`, and falsifies `CompilerV2Goal` once
`ByteArray.copySlice` enters `Primitives`.

## Classification and triage

W7 emitter bugs in `Fir/Wasm/Emit/ResidentByteArray.lean` (`copyBytesFunction`,
`decodeNatural32Function`, `copySliceFunctionFor`).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentByteArray.lean`:
1. `copyBytesFunction` copies backward when `source < destination` (`memmove`
   semantics), preventing self-aliasing overlap corruption.
2. `copySliceFunctionFor` decodes `sourceOffset`, `destinationOffset`, and
   `length` through `decodeSaturatingNatural32` (saturating valid naturals
   `≥ 2^32`, including multi-limb naturals, to `0xFFFFFFFF`, which is strictly
   above every wasm32 `ByteArray.size`).
3. `copySliceFunctionFor` decrements all three owned `Nat` arguments via
   `ResidentRelease.checkedDecrementLocal` before returning on all paths, and
   `internalizeSelected` requires `ResidentRelease.decrementOnceName` whenever
   `ByteArray.copySlice` is linked.

Regressed in `bugs/repro/ByteArrayCopySliceOverlapAndIndices.lean` and
`integration/talos/artifact/resident-byte-array-client.mjs`.
