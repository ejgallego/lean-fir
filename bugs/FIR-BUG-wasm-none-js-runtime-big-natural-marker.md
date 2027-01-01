---
id: FIR-BUG-wasm-none-js-runtime-big-natural-marker
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2027-01-01
reproduction: integration/wasm-runtime/fir-wasm-runtime.test.mjs
regression: integration/wasm-runtime/fir-wasm-runtime.test.mjs
---

# Summary

`encodeNat` in `integration/wasm-runtime/fir-wasm-runtime.mjs` wrote 0 to header word `+16` of a
heap natural. Compiled code requires `bigNaturalMarker = 2` there
(`Fir/Wasm/Concrete/RuntimeLayout.lean:24`). A result of 2^31 or more from an operation that the
shared JavaScript runtime supplies through `encodeNat`, such as `Nat.xor` or `Nat.gcd`, therefore
trapped as soon as a resident helper validated it.

## Minimal reproduction

Encode 2^64 with `encodeNat` and read the word at `+16`: before the fix it was 0 instead of 2,
causing resident helpers (`fir_numeric_validate_natural` / `fir_big_numeric_validate_natural`) to
trap with `unreachable`.

## Exact commands

```sh
node --test integration/wasm-runtime/fir-wasm-runtime.test.mjs
```

## Expected semantics

`Nat.xor` and `Nat.gcd` return ordinary naturals, which every later resident operation accepts.

## Actual behavior

Before the fix, `fir_numeric_validate_natural` and `fir_big_numeric_validate_natural` tested header
word `+16` against `bigNaturalMarker = 2` and executed `unreachable`. Seen when the con-leche
checker, compiled by FIR, checked con-leche's own exported proof (revision 441d63e48): the run
trapped after 14,713 of 46,446 records, in a helper whose body requires kind 5 and marker 2 at `+16`.

## Proof or differential evidence

Differential: the native checker accepts the same file. No proof covers the JavaScript runtime.

## Semantic impact

A correct program trapped. No wrong result was seen: a helper that validates its input stopped, and
one that did not would read the right limbs, because only the marker was wrong.

## Classification and triage

A JavaScript adapter bug; the Lean side is not affected. The layout comment at the top of the
runtime also said `nat marker 0`, and `decodeNat` did not check the marker. Owner: Validation &
Differential Testing.

## Workaround

The con-leche demo worked around this by patching `+16` (`markNatural` in
`integration/con-leche-demo/web/machine.mjs`).

## Upstream tracking

None; the bug is in this repository.

## Resolution and regression

Fixed in `integration/wasm-runtime/fir-wasm-runtime.mjs`: exported `BIG_NATURAL_MARKER = 2`,
updated `encodeNat` to write `BIG_NATURAL_MARKER` at `+16`, updated the layout comment, and enforced
`hdr.aux0 === BIG_NATURAL_MARKER` in `decodeNat`. Verified via unit/regression tests in
`integration/wasm-runtime/fir-wasm-runtime.test.mjs` and an end-to-end V8 check feeding a large
`Nat.xor` result (>= 2^31 and >= 2^64) into a real FIR-compiled resident `Nat.add` helper.
