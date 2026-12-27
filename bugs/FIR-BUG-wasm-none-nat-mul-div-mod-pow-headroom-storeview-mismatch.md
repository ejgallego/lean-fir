---
id: FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 057bd412764ef4bbdffaecd59c0a005a7fb161e8
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-26
reproduction: integration/talos/FirTalos/Binary/LinkerNatMulDiv.lean
regression: none
---

# Summary

Wide Wasm-resident `Nat` arithmetic helpers in
`Fir/Wasm/Emit/ResidentNatArithmetic.lean` (`Nat.div`, `Nat.mod` for multi-limb
divisors, and `Nat.pow`) still allocate temporary scratch `Natural` heap objects
that are neither modeled by `Fir.Compiler.Primitives.leafHost`
(`scalarExternalTarget`) nor charged by `Fir.Compiler.Contract.objectBytes` /
`reservedBytes` / `SmallRun`.

**Partially fixed in `1316ab1cc` (`3aa3b6e0e`):** `Nat.mul`
(`Fir/Wasm/Emit/ResidentNatMultiplication.lean`) now determines the exact output
limb count before allocation and allocates once at the exact final result extent
with zero scratch overhead and zero operand aliasing (`1 * x` and `x * 1` return
fresh copies for heap naturals). Single-limb `Nat.div`/`Nat.mod` also allocate
zero remainder scratch, and operand aliasing on `x % 0`, `x / 1`, and `x % d`
(`x < d`) is fixed. Multi-limb `Nat.div`/`Nat.mod` (one `nb`-limb remainder
buffer) and `Nat.pow` (transient `factor`/`result` scratch) remain open.

## Minimal reproduction

Consider a `StoreView` / `binaryHeadroom` state with empty released lists and
`base = wordModulus - floorBytes - 1` (`base + floorBytes < wordModulus`):

1. **`Nat.div (2^128) (2^64 + 1) = 2^64 - 1`** (`divFunction` -> `divGenericFunction`, `nb = 2`):
   - `divMultiLimbBody` allocates a single `2`-limb (`48`-byte) remainder buffer
     `rawLocal` before dividing in place, even for immediate-result quotients
     such as `Nat.div (2^65) (2^64 + 1) = 1` (`0` source heap growth,
     `reservedBytes = 0`, `leafHost` allocates `0` bytes, while
     `divMultiLimbBody` allocates `48` bytes).
   - At `heapCursor = wordModulus - 17`, `leafHost` succeeds (`0 ≤ 17`) while
     `divMultiLimbBody` OOM-traps (`48 > 17`).

2. **`Nat.mod (2^65) (2^64 + 1) = 2^64 - 1`** / **`Nat.mod (2^64 + 2) (2^64 + 1) = 1`** (`modFunction` -> `modGenericFunction`, `nb = 2`):
   - Result `1 ≤ maxTaggedPayload` is immediate (`0` bytes in `leafHost`), while
     `divMultiLimbBody` allocates a `2`-limb (`48`-byte) remainder buffer
     `rawLocal` before trimming and releasing it; OOM-traps at
     `heapCursor = wordModulus - 17`.
   - (Note: `x % 0` aliasing is now FIXED in `1316ab1cc`: `divReturnFreshLeft`
     allocates a fresh copy for heap operands.)

3. **`Nat.mul` (FIXED in `1316ab1cc` / `3aa3b6e0e`):**
   - Exact-size Comba multiplication now allocates once at exact `cellBytes`
     with zero scratch and zero operand aliasing (`1 * x` copies heap operands).
     Full arbitrary-precision `Nat.mul` refinement is proved in
     `integration/talos/FirTalos/Binary/LinkerNatMulDiv.lean`.

4. **`Nat.pow 2 33 = 2^33`** (`powFunction`):
   - `objectBytes (.natural (2^33)) = 52`, `cellBytes (.natural (2^33)) = 40`,
     and `reservedBytes ``Nat.pow _ = 0`.
   - Even with exact-size `Nat.mul`, `powFunction` squares `factor` to `2^32`
     (`40` bytes) and then computes `2 * 2^32` (`40` bytes) *before* releasing
     `factor` — peak cursor advance `80` bytes (`> 52` and `> 40`).
   - At `heapCursor = wordModulus - 53`, `SmallRun`, `binaryHeadroom`, and
     `leafHost` (`40 ≤ 53`) all succeed while `powFunction` OOM-traps (`80 > 53`).

## Exact commands

```sh
mkdir -p .deps/tmp && export TMPDIR="$PWD/.deps/tmp"
make talos-setup
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake -d .deps/talos-434/project build FirTalos.Binary.LinkerNatMulDiv
```

## Expected semantics

Every resident helper implementing a `scalarPrimitives` operation must stay
within the `Contract.objectBytes` + `Contract.reservedBytes` headroom budget
promised by `SmallRun` / `binaryHeadroom`, and any helper verified via exact
`StoreView` / `HostedStoreRel` must match `leafHost`'s cursor, free-list, and
refcount transitions.

## Actual behavior

- Mathematical values, canonical encodings, reference-count balances, and
  marked OOM traps (`oomFrontierMark`) are all sound across `Nat.mul`,
  `Nat.div`, `Nat.mod`, and `Nat.pow`.
- However, wide/generic paths allocate transient intermediate heap `Natural`s
  (40–128+ bytes beyond `objectBytes`, released back to free lists before
  return) and retain-alias borrowed inputs on unit/zero-divisor shortcuts,
  causing both `StoreView` divergence and `NoExhaustionWithinHeadroom`
  violations near `wordModulus`.

## Proof or differential evidence

Mechanized counterexample theorems in
`integration/talos/FirTalos/Binary/LinkerNatMulDiv.lean`:

- `natDiv_multiLimb_remBuf_exceeds_zero` (`48 > 0` for `Nat.div (2^65) (2^64 + 1) = 1`,
  OOM at `wordModulus - 17`).
- `natMod_multiLimb_remBuf_exceeds_zero` (`48 > 0` for `Nat.mod (2^64 + 2) (2^64 + 1) = 1`,
  OOM at `wordModulus - 17`).
- `natPow_scratch_exceeds_objectBytes` (`80 > 52` for `2 ^ 33 = 2^33`,
  OOM at `wordModulus - 53`).

(`Nat.mul` scratch and `1 * x` / `x % 0` aliasing counterexamples were retired
after `1316ab1cc` fixed them and full arbitrary-precision `Nat.mul` refinement
was proved.)

## Semantic impact

Observable arithmetic values are unaffected when linear memory has ample
headroom. However, `MeetsContract binaryModel` (`NoExhaustionWithinHeadroom`)
and exact `StoreView` / `HostedStoreRel` refinement against `leafHost` cannot
hold for arbitrary-precision `Nat.mul`, `Nat.div`, `Nat.mod`, or `Nat.pow`
without either:

1. charging transient scratch bytes for wide `Nat.mul`/`Nat.div`/`Nat.mod`/`Nat.pow`
   in `Contract.reservedBytes` / `SmallRun` (and weakening `StoreView` or
   updating `leafHost` for transient free-list churn and borrowed-input
   retaining), or
2. keeping transient scratch out of the bump cursor (e.g., rewinding /
   in-place resizing / stack-or-arena scratch) and avoiding aliasing on
   `returnOtherIfOne` / `checkedModFallback`.

## Classification and triage

`fir-semantics`: contract headroom (`Contract.objectBytes` / `reservedBytes` /
`binaryHeadroom`) and `StoreView` vs wide `ResidentNatArithmetic` /
`ResidentNatMultiplication` scratch allocation and borrowed-input aliasing.
Requires a root/W6/W7 contract decision.

## Workaround

Immediate and exact-allocating subsets (two-immediate `Nat.mul`/`Nat.div`/`Nat.mod`,
32-bit `smallMulBody`, zero-operand `Nat.mul`/`Nat.div`/`Nat.mod`, zero-exponent
and immediate-result `Nat.pow`, and both `mulCallSiteRewrite` /
`modCallSiteRewrite` fast paths) do not allocate transient scratch and are
proved directly in `integration/talos/FirTalos/Binary/LinkerNatMulDiv.lean`.

## Upstream tracking

none

## Resolution and regression

Partially fixed in `1316ab1cc` (`3aa3b6e0e`): `Nat.mul` exact-size allocation
and zero operand aliasing (`1 * x`, `x % 0`, `x / 1`, `x % d` for `x < d`) are
resolved; multi-limb `Nat.div`/`Nat.mod` divisor-sized remainder buffer and
`Nat.pow` transient scratch remain open.
