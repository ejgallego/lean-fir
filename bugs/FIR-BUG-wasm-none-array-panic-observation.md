---
id: FIR-BUG-wasm-none-array-panic-observation
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.33.0
lean-revision: d8b18978322de05a8f3dba51ef03cf5461676c17
phase: wasm
pass: none
discovered-by: upstream-runtime-audit
first-seen: 2026-08-14
reproduction: integration/talos/artifact/resident-array-client.mjs
regression: integration/talos/artifact/resident-panic-source-client.mjs
---

# Summary

The resident `Array.get!Internal`, `Array.get!InternalBorrowed`, and
`Array.set!` implementations preserve the upstream fallback value and
ownership behavior on an out-of-bounds index but omit the corresponding Lean
runtime panic observation. This is fixed in modules linked with a panic report
range. It remains in modules linked without one.

## Minimal reproduction

Call either resident `get!` helper on an empty Array, or call resident `set!`
with an index equal to the Array size. The operation returns the retained
default or original Array as expected, but emits no equivalent of
`lean_array_get_panic` or `lean_array_set_panic`.

## Exact commands

```sh
cd integration/talos/artifact
lake exe fir-wasm-artifact resident-arrays _build/resident-arrays.wasm
node run-resident-arrays.mjs _build/resident-arrays.wasm
```

The client covers the fallback values and ownership state. The module exposes
no panic observation to compare.

## Expected semantics

Lean 4.33's `lean_array_get` and `lean_array_get_borrowed` increment the
fallback and call `lean_array_get_panic`. `lean_array_set` calls
`lean_array_set_panic`, which consumes the replacement and returns the original
Array after reporting the bounds failure. Execution continues after both
runtime panic helpers.

## Actual behavior

In a module linked by `ResidentLinker.linkModule`, the getters increment and
return the default, and `Array.set!` releases the replacement and returns the
original Array. Nothing records the panic.

In a module linked by `ResidentPanicReport.link`, the same bodies also append
Lean's message to the report range, once per failure.

## Proof or differential evidence

The toolchain header routes the out-of-bounds branches through the exported
panic helpers. The external-engine regression confirms the returned addresses
and reference counts in modules without a report range, so only the
observation is absent there.

No theorem covers the reporting bodies. The proofs in
`integration/talos/FirTalos/ConcreteResidentArray.lean` are about the trusted
`Array.set!` body without a report call.

## Semantic impact

In a module without a report range, programs that observe Lean runtime panic
diagnostics distinguish native Lean from FIR even though their recovered values
agree. Replacing the missing observation with `unreachable` would also be wrong
because upstream returns and continues execution.

## Classification and triage

This is a generic resident-runtime observation gap. It is independent of the
proof-indexed Array hot path: those operations cannot reach an out-of-bounds
case in a well-typed execution. The zero-import, versioned representation of
recoverable panics is `fir.panic-report/v1`, documented in
[`ResidentPanicReport`](../Fir/Wasm/Emit/ResidentPanicReport.lean).

## Workaround

Link with `ResidentPanicReport.link`. Do not trap, silently change the returned
value, or add an undocumented host logging import.

## Upstream tracking

none

## Resolution and regression

Fixed in modules with a report range: both getters and `Array.set!`, checked and
trusted, including the inlined trusted update, whose failing arm calls the
helper. `reserveRange` rejects a module that still contains a silent body of any
of them. `FirWasmPanicSource.lean` compiles captured source for both forms, and
the regression compares it with native Lean: values, message bytes, order and
reference counts.

Not fixed: modules without a report range, which include every package built so
far. Those that link these operations must move to `ResidentPanicReport.link`,
ship its descriptor and read the reports.
