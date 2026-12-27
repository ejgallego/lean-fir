---
id: FIR-BUG-wasm-none-float-round-ieee754-boundary
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-27
reproduction: bugs/repro/FloatRoundIeee754Boundary.lean
regression: bugs/repro/FloatRoundIeee754Boundary.lean
---

# Summary

`ResidentFloat.roundFunction` computes `floor(x + 0.5)` / `ceil(x - 0.5)`, which
double-rounds in IEEE-754 binary64 and produces wrong results on values just
below `±0.5` and on all odd integers in `[2^52, 2^53)` and `(-2^53, -2^52]`.

## Minimal reproduction

Compile `Float.round` via `typedBinaryBackend` and evaluate it on:
- `Float.ofBits 0x3fdfffffffffffff` (`0.49999999999999994`)
- `Float.ofBits 0xbfdfffffffffffff` (`-0.49999999999999994`)
- `Float.ofBits 0x4330000000000001` (`4503599627370497.0 = 2^52 + 1`)

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/FloatRoundIeee754Boundary.lean
```

## Expected semantics

Matching Lean 4 / C99 `round` (round half away from zero):
- `(Float.ofBits 0x3fdfffffffffffff).round == 0.0` (`0x0000000000000000`)
- `(Float.ofBits 0xbfdfffffffffffff).round == -0.0` (`0x8000000000000000`)
- `(Float.ofBits 0x4330000000000001).round == 4503599627370497.0` (`0x4330000000000001`)

## Actual behavior

`Fir/Wasm/Emit/ResidentFloat.lean:401-425` adds/subtracts `0.5` (`0x3fe0000000000000`)
before `f64.floor`/`f64.ceil`:
- `0.49999999999999994 + 0.5` rounds to `1.0`, so `floor` returns `1.0` (`0x3ff0000000000000`).
- `-0.49999999999999994 - 0.5` rounds to `-1.0`, so `ceil` returns `-1.0` (`0xbff0000000000000`).
- `(2^52 + 1) + 0.5` rounds-to-even to `2^52 + 2`, so `floor` returns `4503599627370498.0` (`0x4330000000000002`).

## Proof or differential evidence

`bugs/repro/FloatRoundIeee754Boundary.lean` runs the compiled Wasm32 binary in
Talos on all three IEEE-754 inputs and compares the returned `f64` bit patterns
against Lean 4's native `Float.round`.

## Semantic impact

Miscompiles floating-point Lean programs calling `Float.round` on values near
`±0.5` or large odd integers (`[2^52, 2^53)`), and blocks future float
soundness under `CompilerV2Goal`.

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentFloat.lean` (`roundFunction`). Use
exact half-away-from-zero rounding (e.g., `trunc(x)` plus `±1` when
`|x - trunc(x)| >= 0.5`, preserving `-0.0` and NaNs/infinities).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentFloat.lean` (`roundFunction`): compute
`t := f64.trunc(x)`, exact fractional magnitude `|x - t|`, and add
`f64.copysign(1.0, x)` iff `|x - t| >= 0.5`. Regressed in
`bugs/repro/FloatRoundIeee754Boundary.lean` and
`integration/talos/artifact/resident-float-client.mjs`.
