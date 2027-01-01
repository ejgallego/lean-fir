---
id: FIR-BUG-wasm-none-js-runtime-array-kind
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

`KIND` in `integration/wasm-runtime/fir-wasm-runtime.mjs` defined `opaque: 7` and `array: 7`
(colliding with `byteArray: 7`) instead of `8`, omitting `boxed: 3`. `Fir/Wasm/Concrete/Layout.lean`
defines `ObjectKind.code` with `boxed = 3`, `byteArray = 7`, and `opaque = 8`, and resident array
helpers (`Fir/Wasm/Emit/ResidentArray.lean` `requireArray`, `Fir/Wasm/Emit/ResidentByteArray.lean`
`requireArray`) require header word `+0` to equal `ObjectKind.opaque.code` (`8`). Any array encoded
by `encodeArray` (or returned by the `ByteArray.data` diagnostic shim) therefore trapped when passed
to compiled resident array code, and `decodeArray` rejected real Wasm-allocated `Array` objects.

## Minimal reproduction

Encode an array with `encodeArray` and read header word `+0`: before the fix it was `7` instead of
`8`, causing resident `Array` helpers (`requireArray`) to trap with `unreachable`, and causing
`decodeArray` to fail with `expected Array ..., got kind 8` on real FIR-emitted arrays.

## Exact commands

```sh
node --test integration/wasm-runtime/fir-wasm-runtime.test.mjs
```

## Expected semantics

`encodeArray` produces valid FIR Wasm32 resident `Array` headers (`kind = 8`, `aux0 = 0x41525259`)
accepted by `ResidentArray` helpers, and `decodeArray` decodes `Array` objects returned by
FIR-compiled Wasm modules.

## Actual behavior

Before the fix, `encodeArray` wrote `kind = 7` (`ObjectKind.byteArray.code`), so any compiled
resident `Array` operation executing `requireArray` trapped with `RuntimeError: unreachable`.
Conversely, `decodeArray` asserted `hdr.kind === 7`, rejecting valid `kind = 8` arrays allocated by
FIR-compiled Wasm.

## Proof or differential evidence

Differential and end-to-end V8 check against a zero-import FIR-compiled Wasm32 module exporting
`pushAndTag (xs : Array Nat) (x : Nat) : Array Nat` and `arrayToBytes (xs : Array UInt8) : ByteArray`:
- `encodeArray` (`kind = 8`) -> `pushAndTag` -> real Wasm returns `kind = 8` -> `decodeArray` passes (`[10, 20, 30, 40, 4]`);
- `encodeArray` (`kind = 8`) -> `arrayToBytes` (`ByteArray.mk`, running checked `requireArray`) -> `decodeByteArray` (`kind = 7`) passes (`[65, 66, 67, 255]`);
- negative control: forcing the old buggy `kind = 7` on the encoded array traps in real Wasm `ByteArray.mk` with `RuntimeError: unreachable`.
No formal proof covers the JavaScript runtime.

## Semantic impact

Any JS host passing an `Array` into or decoding an `Array` out of a FIR-compiled Wasm module via
the shared runtime failed immediately (trapping in Wasm on input, or failing assertion in JS on
output). No silent wrong result occurred because both sides validate header word `+0`.

## Classification and triage

A JavaScript adapter bug in the shared runtime; the Lean compiler and concrete layout definitions
are unaffected. Unit tests in `integration/wasm-runtime/fir-wasm-runtime.test.mjs` previously only
roundtripped JS `encodeArray` into JS `decodeArray` without checking the numeric kind code or
exercising a compiled `ResidentArray` Wasm module. Owner: Validation & Differential Testing.

## Workaround

Other repo-local browser adapters (`concrete-host.mjs`, `resident-array-client.mjs`, etc.) defined
their own `KIND` constants with `opaque: 8` and were unaffected.

## Upstream tracking

None; the bug is in this repository.

## Resolution and regression

Fixed in `integration/wasm-runtime/fir-wasm-runtime.mjs`: aligned `KIND` and the header layout
comment with `Fir/Wasm/Concrete/Layout.lean` (`boxed: 3`, `byteArray: 7`, `opaque: 8`, `array: 8`,
`freed: 255`). Added explicit `KIND` code assertions, `ByteArray.data` kind checks, and a negative
`kind = 7` guard to `integration/wasm-runtime/fir-wasm-runtime.test.mjs`, and verified end-to-end
against a real FIR-compiled `ResidentArray` Wasm32 module on V8.
