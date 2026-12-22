---
id: FIR-BUG-wasm-none-array-set-bang-heap-index
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-22
reproduction: Fir/Wasm/Emit/ResidentArray.lean
regression: integration/talos/artifact/resident-array-client.mjs
---

# Summary

The checked resident `Array.set!` trapped when its index was a multi-limb heap
Nat, or a shared one-limb heap Nat of `2^63` or more. Lean treats every heap
Nat as out of bounds and returns the original array.

## Minimal reproduction

Save this as `set-bang-index.mjs` in `integration/talos/artifact/_build`:

```js
import fs from "node:fs";
const { instance: { exports: e } } =
  await WebAssembly.instantiate(fs.readFileSync(process.argv[2]), {});
const natural = (limbs, refCount) => {
  const bytes = 32 + 8 * limbs.length;
  const address = e.fir_heap_alloc(bytes);
  const view = new DataView(e.memory.buffer);
  [5, 2, refCount, bytes, 2, limbs.length, 0, 0].forEach((word, index) =>
    view.setUint32(address + 4 * index, word, true));
  limbs.forEach((limb, index) =>
    view.setBigUint64(address + 32 + 8 * index, limb, true));
  return address;
};
for (const [label, limbs, refCount] of [["2^63", [2n ** 63n], 1],
  ["2^63 shared", [2n ** 63n], 2], ["2^64", [0n, 1n], 1]]) {
  const array = e.fir_ext_Array_replicate(0, 3, 47);
  let outcome;
  try {
    outcome = e["fir_ext_Array_set!"](0, array, natural(limbs, refCount), 3) === array
      ? "original array" : "another array";
  } catch (error) { outcome = error.message; }
  console.log(`${label}: ${outcome}`);
}
```

## Exact commands

```sh
cd integration/talos/artifact
lake build fir-wasm-artifact
lake exe fir-wasm-artifact resident-arrays _build/resident-arrays.wasm
node _build/set-bang-index.mjs _build/resident-arrays.wasm
lake exe fir-wasm-artifact resident-arrays-trusted _build/resident-arrays-trusted.wasm
node _build/set-bang-index.mjs _build/resident-arrays-trusted.wasm
```

## Expected semantics

`lean_array_set` in the pinned `lean.h` accepts only a scalar index below the
size. Any other index is out of bounds: it reports the panic, consumes the
replacement and returns the original array.

## Actual behavior

At `ee77c6da6` the checked module prints:

```text
2^63: original array
2^63 shared: unreachable
2^64: unreachable
```

The trusted module prints `original array` for all three.

## Proof or differential evidence

`decodeCheckedSetBangIndex` validated the index with
`ResidentNumeric.validateNaturalName`. That validator accepts one limb only and
rejects a reference count above one on heap Nats of `2^63` or more. The checked
module has SHA-256
`6bc23546f40174802e4c41d8d61d739a21b59287821bdb8eaf76a58aa5acebf0`, the trusted
one `321bf7644816ac34fc58936f61484de35ee0a051b58e3bf3276b23debadfc1e3`. The
expected result comes from reading `lean.h`; no native run was made for this
card.

## Semantic impact

In a package linked with checked arrays, `a.set! i v` with such an index stopped
the program where native Lean continues. Packages that use the trusted arrays
were unaffected.

## Classification and triage

This is the resident decoding error fixed for the getters in
[the wide-index card](FIR-BUG-wasm-none-array-get-bang-wide-index.md). That fix
covered only the two getters, whose failure started at the smaller index
`2^32`.

## Workaround

None needed.

## Upstream tracking

none

## Resolution and regression

The checked and trusted forms now share one
[index decoder](../Fir/Wasm/Emit/ResidentArray.lean): an immediate Nat is
compared with the size, and a heap Nat is out of bounds without reading a limb.
The checked form still rejects a malformed index.

The [resident Array client](../integration/talos/artifact/resident-array-client.mjs)
runs both forms, directly and through a compiled caller, at size - 1, size,
`2^32 - 1`, `2^32`, `2^32 + 1`, a shared `2^63` and three multi-limb Nats. It
checks the returned array, its elements, the release of the value and the
reference count of the index. The missing panic report is tracked by
[another card](FIR-BUG-wasm-none-array-panic-observation.md).
