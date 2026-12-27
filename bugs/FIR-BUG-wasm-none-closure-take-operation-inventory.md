---
id: FIR-BUG-wasm-none-closure-take-operation-inventory
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-27
reproduction: bugs/repro/ClosureTakeInventory.lean
regression: bugs/repro/ClosureTakeInventory.lean
---

# Summary

A valid module with a single closure match and a single object capture fails
the default output validation in `ResidentRuntime.internalizeClosureMatches`.

## Minimal reproduction

The [fixture](repro/ClosureTakeInventory.lean) contains a function calling
`.closureMatches f 2 1`. Its sole descriptor is `#[.object]`. There is no
other reason for the input to import a checked increment.

## Exact commands

With FIR's Lake cache configured, run

```sh
lake build Fir.Wasm.Emit.ResidentAllocator Fir.Wasm.Emit.ResidentReferenceCount
lake env lean --run bugs/repro/ClosureTakeInventory.lean
```

## Expected semantics

The helper that takes ownership calls `.inc 1 true`. The output must
declare it exactly once so the next pass can resolve it.

## Actual behavior

At `0d7c053a5` the input validates. The pass reports
`invalidOutput runtimeOperationOrder`. With per-step validation disabled
the result has no runtime operations, though walking the resulting functions
discovers a checked increment.

## Proof or differential evidence

The pre-fix regression at `33192b8a8` checks input validation, the exact
failure and both inventories. A scalar descriptor is a control with no such call.

## Semantic impact

This is a failure of a supported linker step. The usual closed-application
pipeline disables per-step validation and recomputes the inventory during
the later setter step. The isolated example does not refute either top-level
binary theorem.

## Classification and triage

The pass inserts the take function before collecting its new match helpers.
The function that actually makes the call is absent from that collection.

## Workaround

None required for the standard pipeline.

## Upstream tracking

Local.

## Resolution and regression

The match pass now collects calls from the take function when inserting it.
The regression runs the match and increment steps consecutively with validation
enabled, verifies the exact dependency and encodes each closed module.
