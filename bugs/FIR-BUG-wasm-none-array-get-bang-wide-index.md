---
id: FIR-BUG-wasm-none-array-get-bang-wide-index
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-22
reproduction: integration/talos/artifact/resident-array-client.mjs
regression: integration/talos/artifact/resident-array-client.mjs
---

# Summary

The resident `Array.get!Internal` and `Array.get!InternalBorrowed` trap when
the index is `2^32` or larger. Lean treats such an index as out of bounds and
returns the default.

## Minimal reproduction

Create `#[23]`, the default 47 and the index `2^32` with the module's own
constructors, then call either `get!` helper. The index passes the module's
validator and reads back as low word 0 and high word 1. Both helpers execute
`unreachable`. Indices 1 and `2^32 - 1` return the default.

## Exact commands

```sh
cd integration/talos/artifact
lake build fir-wasm-artifact
lake exe fir-wasm-artifact resident-arrays _build/resident-arrays.wasm
node run-resident-arrays.mjs _build/resident-arrays.wasm
lake exe fir-wasm-artifact resident-arrays-trusted _build/resident-arrays-trusted.wasm
node run-resident-trusted-array-set.mjs _build/resident-arrays-trusted.wasm
```

## Expected semantics

`lean_array_get` and `lean_array_get_borrowed` in the pinned `lean.h` accept
only a scalar index below the size. Any other index is out of bounds: they
increment the default, report the panic and return the default.

## Actual behavior

At base `11229d5dbc626621cb1dba748c305d9ba17b671b` the getters decoded the
index with `decodeNaturalIndex`, which traps on a nonzero high word before the
bounds test. Its one-limb validator also trapped on multi-limb heap Nats and on
shared one-limb heap Nats of `2^63` or more. The checked and trusted variants
used the same decoder. `Array.get!` has no inlined call-site rewrite.

## Proof or differential evidence

A native control linked to the pinned runtime returns 47 from both getters for
indices 1, `2^32 - 1`, `2^32` and `2^32 + 1`, and reports one bounds error for
each. The base resident modules returned 47 for the first two and trapped on the
last two. The checked module had SHA-256
`fbe980a52ed46641b7dc1e4a0f0ab2da3c1988437e30636cf37ef12fcddc4011`, the trusted
one `1716a779ff3a764cd04bedae91eba81ab0e6a36278bad13957e276425dcb9940`.

## Semantic impact

A program that reads `a[i]!` with a large computed index stops in FIR and
continues in native Lean. This changes control flow, unlike the
[missing panic report](FIR-BUG-wasm-none-array-panic-observation.md) at smaller
indices.

## Classification and triage

This is a resident-runtime decoding error. The decoder was shared with the
proof-indexed operations, whose trap is intended because a valid index always
fits. Those operations are unchanged.

## Workaround

None.

## Upstream tracking

none

## Resolution and regression

The [dynamic decoder](../Fir/Wasm/Emit/ResidentArray.lean) follows
`lean_array_get`: an immediate Nat is compared with the size, and a heap Nat is
out of bounds without reading a limb. The checked variant still rejects a
malformed index and accepts heap Nats of any limb and reference count.

The [resident Array client](../integration/talos/artifact/resident-array-client.mjs)
runs both getters in the checked and trusted modules at size - 1, size,
`2^32 - 1`, `2^32`, `2^32 + 1`, a shared `2^63` and three multi-limb Nats. It
checks the returned object and the reference counts of a heap default, the
elements, the Array and the index. The panic report is still missing and is
tracked by the card linked above.
