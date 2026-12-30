---
id: FIR-BUG-wasm-none-fixed-width-ofbitvec-owned-leak
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: v4.37.1
phase: wasm
pass: ResidentFixedWidth
discovered-by: invariant-check
first-seen: 2026-12-30
reproduction: integration/talos/artifact/resident-fixed-width-client.mjs
regression: integration/talos/artifact/resident-fixed-width-client.mjs
---

# Summary

`Fir.Wasm.Emit.ResidentFixedWidth` aliased `UInt8.ofBitVec`, `UInt32.ofBitVec`, and `UInt64.ofBitVec` to borrowed `ofNat` helpers without decrementing their owned `tobject` argument, leaking heap-allocated `Nat`/`BitVec` inputs `≥ 2^31` on wasm32.

## Minimal reproduction

In Lean `v4.37.1` LCNF impure IR, `UInt32.ofBitVec` and `UInt64.ofBitVec` are declared with an owned `tobject` parameter (`borrow = false`) matching `lean_uint{8,32,64}_of_nat_mk(lean_obj_arg a)` in `lean.h`:

```c
static inline uint8_t  lean_uint8_of_nat_mk (lean_obj_arg a) { uint8_t  r = lean_uint8_of_nat(a);  lean_dec(a); return r; }
static inline uint32_t lean_uint32_of_nat_mk(lean_obj_arg a) { uint32_t r = lean_uint32_of_nat(a); lean_dec(a); return r; }
static inline uint64_t lean_uint64_of_nat_mk(lean_obj_arg a) { uint64_t r = lean_uint64_of_nat(a); lean_dec(a); return r; }
```

Passing an exclusive (`rc = 1`) heap-allocated 1-limb `Nat` (`0x0123456789abcdef`) to `fir_ext_UInt64_ofBitVec` (or `fir_ext_UInt32_ofBitVec` / `fir_ext_UInt8_ofBitVec`) left its refcount at `1` instead of releasing and recycling the block.

## Exact commands

```sh
bash integration/talos/artifact/check.sh
```

## Expected semantics

`UInt8.ofBitVec`, `UInt32.ofBitVec`, and `UInt64.ofBitVec` extract the masked low bits of the `Nat` argument and then decrement (`lean_dec` / `ResidentRelease.checkedDecrementLocal`) the owned `valueParam` before returning the scalar result. For a tagged immediate (`< 2^31`) the decrement is a no-op; for a heap `Nat` (`≥ 2^31`) it decrements the refcount and recycles the block when `rc` reaches `0`.

## Actual behavior

Before the fix, `uint8OfBitVecFunction`, `uint32OfBitVecFunction`, and `uint64OfBitVecFunction` reused `ofNat32Function` and `uint64OfNaturalFunction` verbatim, omitting `ResidentRelease.checkedDecrementLocal valueParam`. Because Lean's RC insertion treats `ofBitVec` as consuming its argument and emits no caller-side `dec`, every heap `BitVec 32` / `BitVec 64` passed to `ofBitVec` was leaked.

## Proof or differential evidence

1. `FirTalos.Linking.Joint.Check.fromNat?` rejected real Lean `v4.37.1` captures (`lean-zip:deflateRaw`, `illuminate`, `con-leche`) because Lean emitted owned `(tobject) -> uint{32,64}` (`borrow = false`) while the borrowed `ofNat` proof required `borrow = true`.
2. Direct inspection of Lean `v4.37.1`'s `include/lean/lean.h` lines 2254, 2329, and 2367 confirmed `lean_uint{8,32,64}_of_nat_mk` calls `lean_dec(a)`.

## Semantic impact

Any wasm32 program invoking `UInt32.ofBitVec` or `UInt64.ofBitVec` on heap-allocated `Nat` values (`≥ 2^31`) leaked heap memory on every call and diverged from Lean's C runtime ownership ABI.

## Classification and triage

Confirmed `compiler` bug in `Fir/Wasm/Emit/ResidentFixedWidth.lean`.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentFixedWidth.lean` by emitting `ofBitVec32Function` / `uint64OfBitVecFunction` with `ResidentRelease.checkedDecrementLocal valueParam` after extracting the scalar result, checking `ResidentRelease.decrementOnceName` in `internalizeSelected` when an `ofBitVec` helper is selected, and adding shared (`rc = 2 → 1`) and exclusive (`rc = 1` recycled) V8 regression checks in `integration/talos/artifact/resident-fixed-width-client.mjs` plus corresponding owned-argument `HelperEntry` proofs in `FirTalos`.
