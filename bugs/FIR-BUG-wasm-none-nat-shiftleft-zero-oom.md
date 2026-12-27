---
id: FIR-BUG-wasm-none-nat-shiftleft-zero-oom
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: Fir/Wasm/Emit/ResidentNatArithmetic.lean
regression: integration/talos/FirTalos/Binary/LinkerNatArith.lean
---

# Summary

`ResidentNatArithmetic.shiftLeftFunction` computes `2 ^ rightParam` via `fir_ext_Nat_pow` before testing whether `leftParam` is zero, causing `Nat.shiftLeft 0 n` on large shift counts (e.g. `n = 2^35`) to unconditionally trap out of memory (`oomFrontierMark`) even though `Nat.shiftLeft 0 n = 0` allocates zero bytes.

## Minimal reproduction

Any accepted call to `Nat.shiftLeft 0 (2 ^ 35)` (where `0` is immediate word `1` and `2 ^ 35` is a canonical 40-byte one-limb `Natural` object).

## Exact commands

Inspect `shiftLeftFunction` in `Fir/Wasm/Emit/ResidentNatArithmetic.lean` and `natTable` in `Fir/Compiler/PrimitiveTable.lean`:

```sh
rg -n -A 20 "def shiftLeftFunction" Fir/Wasm/Emit/ResidentNatArithmetic.lean
```

## Expected semantics

Per `Fir/Compiler/PrimitiveTable.lean` (`natTable`) and `Fir/Compiler/PrimitiveHost.lean` (`leafHost`):

- `Nat.shiftLeft 0 (2 ^ 35) = 0`.
- `scalarTable ``Nat.shiftLeft [.tagged 0 _, .leaf (.natural (2 ^ 35))] = some (.tagged 0 _)`.
- `leafHost` returns `.ok (.word32 (Word32.encodeImmediate 0 _)) s w none` with zero heap growth and no exhaustion on any heap containing the 40-byte input `2 ^ 35`.
- Consequently, `SmallRun` holds with 40 bytes of heap usage, so `NoExhaustionWithinHeadroom` (Clause 2 of `MeetsContract binaryModel`) forbids exhaustion.

## Actual behavior

`ResidentNatArithmetic.shiftLeftFunction` (`Fir/Wasm/Emit/ResidentNatArithmetic.lean:659-674`) unconditionally calls `fir_ext_Nat_pow(5, rightParam)` before inspecting `leftParam`:

```lean
.i32Const .tobject 5,
.localGet rightParam,
.call (.declaration (externalName `Nat.pow)),
.localSet factorLocal,
.localGet leftParam,
.localGet factorLocal,
.call (.declaration (externalName `Nat.mul)),
```

For `rightParam = 2 ^ 35`, `fir_ext_Nat_pow(2, 2 ^ 35)` attempts to materialize `2 ^ (2 ^ 35)` (requiring `2 ^ 29 = 536,870,912 ≥ 536,870,908` 64-bit limbs, exceeding the 4 GiB Wasm32 address space) and unconditionally traps via `ResidentAllocator.oomTrapName` (writing `oomFrontierMark`), even on a 40-byte heap with nearly 4 GiB of free headroom. Even for smaller immediate shift counts such as `Nat.shiftLeft 0 (2 ^ 30)` (both inputs immediate, 0 bytes of source heap), `fir_ext_Nat_pow` attempts to allocate >128 MiB of intermediate powers of two and exhausts any smaller heap cap.

## Proof or differential evidence

Discovered while auditing `ResidentNatArithmetic.lean` against `Fir/Compiler/PrimitiveTable.lean` (`natTable`) for `FirTalos.Binary.LinkerNatArith`:

- `Nat.shiftLeft 0 (2 ^ 35) = 0`, so `leafHost` answers `.ok (.word32 (Word32.encodeImmediate 0 _)) s w none` with `s.heapCursor` unchanged and zero heap allocation.
- `shiftLeftFunction` invokes `powFunction` on `(5, rightParam)` prior to reading `leftParam`, and `powFunction` loops over all 36 bits of `2 ^ 35`, doubling the limb count up to `2 ^ 29 ≥ 536,870,908` limbs where `ResidentBigNumeric.allocateFunction` traps via `ResidentAllocator.oomTrapName`.
- Even for nonzero `leftParam`, materializing `2 ^ rightParam` and releasing intermediate powers mutates the free lists and uses up to `2x` peak memory above the result size, whereas direct bit-shifting (mirroring `ResidentNatShift.function`) allocates only the exact result limbs.

## Semantic impact

Directly falsifies `NoExhaustionWithinHeadroom` (Clause 2 of `MeetsContract binaryModel`) for any program invoking `Nat.shiftLeft` on zero with a large shift count (`Nat.shiftLeft 0 (2 ^ 35)` unconditionally exhausts on every Wasm32 heap, even with 4 GiB cap and 40 bytes live).

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentNatArithmetic.lean` (`shiftLeftFunction`). Minimal fix for the zero-left bug: validate both inputs via `ResidentBigNumeric.validateNaturalName`, return tagged `0` (word `1`) immediately when `leftParam == 1`, and return `leftParam` (after `incrementOnce`) when `rightParam == 1`. Full headroom-aligned fix: compute `Nat.shiftLeft` by direct limb/bit shift (mirroring `ResidentNatShift.function`) instead of `pow` + `mul`, so peak allocation equals exact result size (`headerBytes + 8 * resultLimbs`) with zero temporary heap churn.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentNatArithmetic.lean`: `shiftLeftFunction` now validates both inputs via `validateInputs` (`ResidentBigNumeric.validateNaturalName`) and short-circuits `leftParam == 1` (tagged `0`) via `returnImmediate 1` before calling `Nat.pow 2 rightParam`. Verified both by structural `#guard` checks in `Fir/Wasm/Emit/ResidentNatArithmetic.lean`, by the formal execution theorem `FirTalos.Binary.LinkerNatArith.terminatesWith_shiftLeft_zeroLeft` (proving `Nat.shiftLeft 0 y = 0` with `final = store` for every arbitrary-precision `NaturalRep t w1 y`, including `y = 2^35`), and by V8/Node execution on `resident-nat-arithmetic` (`0 <<< 2^35 = 0` and `0 <<< 2^100 = 0` with exact 0-byte frontier growth).
