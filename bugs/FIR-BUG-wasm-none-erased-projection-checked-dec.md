---
id: FIR-BUG-wasm-none-erased-projection-checked-dec
status: candidate
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-19
reproduction: blueprint/Tests/ErasureProbe.lean
regression: none
---

# Summary

Checked decrement of an erased field faults in FIR and succeeds in both
Wasm interpreters on a hand-built program accepted by WasmSupported.

## Minimal reproduction

The sentinel case constructs one object with a literal erased field,
projects field zero into a tobject local, performs a checked decrement
of one, then returns UInt8 42. The control puts a live box in the field.

## Exact commands

Use the Lake cache environment in AGENTS.md. Run the diagnostic separately.

```sh
make talos-setup
make blueprint-targets
cd blueprint
lake env lean Tests/ErasureProbe.lean
```

## Expected semantics

In Fir/LeanIR/Runtime.lean, `decValueOnce` accepts a heap object or a
checked tagged object. The erased value falls through to expectedObject.

## Actual behavior

FIR faults with expectedObject. Both ordinary and filtered Wasm return
42 with the suffix intact. The live-box control returns 42 on all three
executions.

## Proof or differential evidence

The erased lane is represented by zero. In Fir/Wasm/Concrete/Runtime.lean
the sentinel branch of `decrementReferenceOnceFuel` accepts a checked
decrement without changing memory. Both programs pass validateSupported,
supportedProgram, checked compilation, adaptation and host resolution.

## Semantic impact

The erased case fails checkUnifiedProgram. It starts with a source fault
and therefore does not refute preservation restricted to returning
source executions. It matters for stronger claims about faults.

## Classification and triage

The evaluator and concrete host disagree on sentinel handling. Check
whether the projected local is valid for checked decrement in emitted
LCNF before changing either semantics. No emitted counterexample is
assumed.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Unresolved. The diagnostic records both sides without requiring the
discrepancy to persist.
