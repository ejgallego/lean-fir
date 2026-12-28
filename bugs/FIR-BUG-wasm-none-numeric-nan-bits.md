---
id: FIR-BUG-wasm-none-numeric-nan-bits
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-28
reproduction: bugs/repro/FloatBits.lean
regression: bugs/repro/float-bits.mjs
---

# Summary

Numeric float helpers can expose engine-dependent NaN signs and payloads
through FIR's integer transport facade. The scalar table and Talos both
produce positive canonical quiet NaN for these arithmetic results.

## Minimal reproduction

Compile a private `Float.add` wrapper and call it on opposite infinities.
Read the result as a word using `BitExactFloat.install`.

## Exact commands

```sh
mkdir -p .deps/tmp .deps/float-bits
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake build Fir.Compiler.FloatProbes Fir.Wasm.Emit.BitExactFloat
lake env lean bugs/repro/FloatBits.lean
node bugs/repro/float-bits.mjs
```

## Expected semantics

Both source and Talos produce 0x7ff8000000000000. Raw lane transport,
including box, unbox and sign operations, must retain its separate bit policy.

## Actual behavior

At `7c90af013` V8 returned 0xfff8000000000000 for that addition. It
also retained input payloads on quiet and signaling NaNs.

## Proof or differential evidence

31 of the 336 V8 comparisons differed from FIR. All were NaNs in add,
sub, mul, div, sqrt, floor or round. Every Talos comparison passed.

## Semantic impact

The numeric result can be observed through integer transport. This is a
real engine difference beyond the Talos model. It does not refute the
Talos helper theorem.

## Classification and triage

The numeric producer must choose the canonical result before returning.
A conversion in JavaScript would hide the issue from clients using raw bits
and leave the result visible within the module.

## Workaround

None.

## Upstream tracking

Local.

## Resolution and regression

The [resident helpers](../Fir/Wasm/Emit/ResidentFloat.lean) compare each
numeric result with itself. Only an unordered result is replaced with the
positive quiet NaN. This leaves both zeros, infinities, finite numbers,
bit casts and sign operations intact. The [Talos proof](../integration/talos/FirTalos/Binary/LinkerFloat.lean)
checks the shared return sequence and uses it for all seven helpers.
`make private-float-check` compares the emitted wrappers on the Talos replay
operands via integer transport. All 336 comparisons now agree on V8.
This check also runs under `make check`.
