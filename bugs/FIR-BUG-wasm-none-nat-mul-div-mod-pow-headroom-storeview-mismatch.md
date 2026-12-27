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

The four generic Wasm-resident `Nat` arithmetic helpers in
`Fir/Wasm/Emit/ResidentNatArithmetic.lean` and
`Fir/Wasm/Emit/ResidentNatMultiplication.lean` (`Nat.mul`, `Nat.div`,
`Nat.mod`, `Nat.pow`) allocate temporary scratch `Natural` heap objects (and on
unit/zero-divisor paths retain-and-alias borrowed heap inputs) that are neither
modeled by `Fir.Compiler.Primitives.leafHost` (`scalarExternalTarget`) nor
charged by `Fir.Compiler.Contract.objectBytes` / `reservedBytes` / `SmallRun`.

As a result, on valid canonical inputs whose mathematical result fits in
`binaryHeadroom` / `SmallRun` (and succeeds in `leafHost`), all four wide
helpers can both break `StoreView` / `HostedStoreRel` (cursor, free-list, and
input-refcount divergence) and OOM-trap inside `binaryHeadroom` (falsifying
`NoExhaustionWithinHeadroom` for `binaryModel`).

## Minimal reproduction

Consider a `StoreView` / `binaryHeadroom` state with empty released lists and
`base = wordModulus - floorBytes - 1` (`base + floorBytes < wordModulus`):

1. **`Nat.div (2^31) (2^31) = 1`** (`divFunction` -> `divGenericFunction`):
   - Result `1 ≤ maxTaggedPayload` is immediate: source heap growth is `0`
     bytes, `reservedBytes ``Nat.div _ = 0`, and `leafHost` allocates `0` bytes.
   - `divGenericFunction` runs bit-by-bit long division calling `Nat.add` on
     `remainder`, allocating a `40`-byte heap `Natural` for intermediate
     `remainder = 2^31` before subtracting `2^31` and releasing it.
   - At `heapCursor = wordModulus - 17`, `leafHost` succeeds (`0 ≤ 17`) while
     `divGenericFunction` OOM-traps (`40 > 17`).

2. **`Nat.mod (2^32) (2^31 + 1) = 2^31 - 1`** (`modFunction` -> `modGenericFunction`):
   - Result `2^31 - 1 ≤ maxTaggedPayload` is immediate: source heap growth is
     `0` bytes and `leafHost` allocates `0` bytes.
   - `modGenericFunction` allocates `40`-byte intermediate heap `Natural`s for
     `remainder = 2^31` and `2^32` before subtracting `2^31 + 1` and releasing
     them; OOM-traps at `heapCursor = wordModulus - 17`.
   - Additionally, on `(2^31) % 0 = 2^31`, `checkedModFallback` increments
     `left`'s refcount in-place (`1 -> 2`) and returns `left` (`Δcursor = 0`),
     whereas `leafHost` allocates a fresh `40`-byte copy (`Δcursor = 40`,
     `left.rc = 1`).

3. **`Nat.mul (2^32) 2 = 2^33`** (`mulFunction` -> `mulGenericFunction`):
   - `objectBytes (.natural (2^33)) = 52`, `cellBytes (.natural (2^33)) = 40`,
     and `reservedBytes ``Nat.mul _ = 0`.
   - `mulGenericFunction` allocates a `2`-limb scratch buffer `raw` (`48` bytes)
     and then allocates `out` via `makeNatural` (`40` bytes) *before* releasing
     `raw` — peak cursor advance `88` bytes (`> 52` and `> 40`). Generally,
     multiplying a `k`-limb natural by `2` charges `objectBytes = 40 + 8*k` but
     consumes `72 + 16*k` bytes before releasing `raw`.
   - At `heapCursor = wordModulus - 53`, `SmallRun`, `binaryHeadroom`, and
     `leafHost` (`40 ≤ 53`) all succeed while `mulGenericFunction` OOM-traps
     (`88 > 53`).
   - Additionally, on `1 * 2^32 = 2^32`, `returnOtherIfOne` increments `b`'s
     refcount (`1 -> 2`) and returns `b` (`Δcursor = 0`), whereas `leafHost`
     allocates a fresh `40`-byte copy.

4. **`Nat.pow 2 33 = 2^33`** (`powFunction`):
   - `objectBytes (.natural (2^33)) = 52`, `cellBytes (.natural (2^33)) = 40`,
     and `reservedBytes ``Nat.pow _ = 0`.
   - `powFunction` squares `factor` to `2^32` (`40` bytes) and then calls
     `mulFunction 2 (2^32)` (`48 + 40 = 88` bytes) *before* releasing `factor`
     — peak cursor advance `128` bytes (`> 52` and `> 40`).
   - At `heapCursor = wordModulus - 53`, `SmallRun`, `binaryHeadroom`, and
     `leafHost` all succeed while `powFunction` OOM-traps (`128 > 53`).
   - Additionally, on `(2^32) ^ 1 = 2^32`, `powFunction` delegates `1 * 2^32` to
     `returnOtherIfOne`, aliasing `left` (`rc + 1`, `Δcursor = 0`).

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

- `natMul_generic_scratch_exceeds_objectBytes` (`88 > 52` for `2^32 * 2`,
  OOM at `wordModulus - 53`).
- `natDiv_generic_scratch_exceeds_zero` (`40 > 0` for `2^31 / 2^31 = 1`,
  OOM at `wordModulus - 17`).
- `natMod_generic_scratch_exceeds_zero` (`40 > 0` for `2^32 % (2^31 + 1) = 2^31 - 1`,
  OOM at `wordModulus - 17`).
- `natPow_scratch_exceeds_objectBytes` (`128 > 52` for `2 ^ 33 = 2^33`,
  OOM at `wordModulus - 53`).
- `natMul_unit_and_natMod_zero_aliasing` (refcount/cursor divergence between
  `returnOtherIfOne`/`checkedModFallback` and `leafHost`).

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

Open.
