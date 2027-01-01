---
id: FIR-BUG-wasm-none-nat-pow-borrowed-base-retain
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 67e90cfa6
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2027-01-01
reproduction: integration/talos/artifact/resident-nat-arithmetic-client.mjs
regression: integration/talos/artifact/resident-nat-arithmetic-client.mjs
---

# Summary

The general path of `Nat.pow` borrows its base, but took a temporary reference
to it and released that reference after the first squaring. If the count of a
heap base was exactly at the maximum (`maxExactRC`, `2^31 - 1`), the increment
froze it for good, so the base was never freed.

## Minimal reproduction

1. Build the heap natural `2^64 + 3` with the count `0x7fffffff`.
2. Pass it to `fir_ext_Nat_pow` with exponent `1`.
3. Read its count. It is `0x80000000` (frozen).

## Exact commands

```sh
lake build Fir.Wasm.Emit.ResidentNatArithmetic
bash integration/talos/artifact/check.sh
```

## Expected semantics

`Nat.pow` borrows both operands, so their counts do not change.

## Actual behavior

The count of the base ends at the frozen value `0x80000000`.

## Proof or differential evidence

Found while repairing FIR-BUG-wasm-none-list-consume-retain-before-release. The
new engine test fails on the old code.

## Semantic impact

A memory leak, with no wrong result and no trap. It needs `2^31 - 1`
references to one object, which the source semantics allows.

## Classification and triage

Wasm emitter bug in `powGeneric` in `Fir/Wasm/Emit/ResidentNatArithmetic.lean`.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

`Nat.pow` no longer retains its base. The running factor starts as the borrowed
base and is later replaced by fresh products, so it is released only when it
differs from the base.

The engine test checks the counts `1` and `0x7fffffff` with six exponents, that
a second identical call does not grow the heap, and that the base is freed by
its last owner. A `#guard` checks that `Nat.pow` never calls `fir_inc_once`.

The linker still installs `fir_inc_once` together with the Nat helpers. The
scratch memory of wide powers is a separate defect, see
FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch.
