---
id: FIR-BUG-wasm-none-js-runtime-hash-exclusive-parity
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: manual-audit
first-seen: 2027-01-01
reproduction: integration/wasm-runtime/fir-wasm-runtime.test.mjs
regression: integration/wasm-runtime/fir-wasm-runtime.test.mjs
---

# Summary

Four diagnostic frontier shims in `integration/wasm-runtime/fir-wasm-runtime.mjs` diverged from
Lean `v4.37.1`'s C runtime (`include/lean/lean.h` and `lean_byte_array_hash`/`lean_nat_big_hash`):

1. `mixHash32` rotated `k` (`(k << 15) | (k >>> 17)`) instead of XOR-shifting (`k ^ (k >>> 15)`)
   per `lean_uint32_mix_hash` (`lean.h:2425`).
2. `ByteArray.hash` folded single bytes through `mixHash64` starting from `11` instead of
   MurmurHash64A over 8-byte little-endian blocks + tail + finalizer with seed `11`
   (`lean_byte_array_hash` / `ResidentHash.lean`).
3. `mixHash64` multiplied `kk` by `MIX64_M` instead of XORing `kk ^= MIX64_M` (`lean.h:2415`), and
   `natHash64` (`ConLeche.natHash`) seeded the fold with `11n` instead of the low 64-bit limb
   `limb[0]` (`lean_nat_big_hash`).
4. `isExclusiveUnsafe` returned `0` for tagged immediates instead of `1` per `lean_is_exclusive_obj`
   (`lean.h:791`: `if (lean_is_scalar(o)) return 1;`).

## Minimal reproduction

Call the diagnostic frontier shims in `integration/wasm-runtime/fir-wasm-runtime.mjs` and compare
with Lean `v4.37.1`:
- `mixHash32(0, 1)` returned `651101558` vs Lean `1100147769`.
- `ByteArray.hash` on `ByteArray.empty` returned `11n` vs Lean `9877294847684254529n`.
- `ConLeche.natHash` on `2^64 + 7` returned a wrong hash vs Lean `15999763673903086694n`.
- `isExclusiveUnsafe(0, encodeImmediateNat(0))` returned `0` vs Lean `1`.

## Exact commands

```sh
node --test integration/wasm-runtime/fir-wasm-runtime.test.mjs
```

## Expected semantics

Each diagnostic frontier shim in `fir-wasm-runtime.mjs` matches Lean `v4.37.1`'s native runtime
bit-for-bit.

## Actual behavior

Before the fix, all four shims produced values disagreeing with Lean `v4.37.1`'s `lean.h` and C
runtime, causing hash-table divergence or unnecessary copies under `isExclusiveUnsafe` on tagged
immediates.

## Proof or differential evidence

Differential against native Lean `v4.37.1` (`lean --stdin` `#eval` oracle on `mixHash32`,
`ByteArray.hash` across lengths 0, 1, 3, 8, 9, 16, 17, `Lean.Literal.natVal` hash on 1/2/3-limb
`Nat`s, and `lean.h:791` for `lean_is_exclusive_obj`). No formal proof covers the JS runtime.

## Semantic impact

Any diagnostic-frontier Wasm run invoking `mixHash32`, `ByteArray.hash`, `ConLeche.natHash` (on
big `Nat`), or `isExclusiveUnsafe` (on tagged immediates) observed different hashes or exclusivity
booleans than native Lean `v4.37.1`.

## Classification and triage

JavaScript diagnostic-frontier adapter bugs in `integration/wasm-runtime/fir-wasm-runtime.mjs`;
the Lean compiler and resident Wasm helpers (`ResidentHash.lean`) are unaffected. Owner: Validation
& Differential Testing.

## Workaround

None required once fixed in `fir-wasm-runtime.mjs`.

## Upstream tracking

None; the bug is in this repository.

## Resolution and regression

Fixed `mixHash64`, `hashBytes64` (`ByteArray.hash`), `natHash64` (`ConLeche.natHash`),
`mixHash32`, and `isExclusiveUnsafe` in `integration/wasm-runtime/fir-wasm-runtime.mjs` to match
Lean `v4.37.1` bit-for-bit, and added Lean-oracle unit regression tests in
`integration/wasm-runtime/fir-wasm-runtime.test.mjs`.
