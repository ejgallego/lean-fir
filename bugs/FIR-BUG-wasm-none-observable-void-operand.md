---
id: FIR-BUG-wasm-none-observable-void-operand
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

A hand-built program accepted by `WasmSupported` can observe a live box
passed through a void position in the source interpreter. Both Wasm
lowerings erase it and return a different sharing bit.

## Minimal reproduction

In `pap false false`, main boxes a UInt64 into p, captures p in the void
first slot of project, increments the closure and calls it on p. Project
returns its second argument. Main returns isShared p. In the control
`pap false true` only the capture changes to a literal erased value.

## Exact commands

Use the Lake cache environment in AGENTS.md. Run the diagnostic separately.

```sh
make talos-setup
make blueprint-targets
cd blueprint
lake env lean Tests/ErasureProbe.lean
```

## Expected semantics

FIR evaluates the capture as p. Applying a shared closure retains its
fixed fields in `takeClosureApplication`. This changes the reference count
of p from one to two. FIR returns UInt8 1. The erased control returns 0.

## Actual behavior

Ordinary and filtered Wasm return 0 in both cases. In the drop variant
the source releases p and later faults with deadObject 0, while Wasm
returns 0. In the direct-call variant a callee puts the void argument
in a constructor. Projecting and testing it returns 0 in FIR for the
live box, while Wasm traps with expectedObject.

## Proof or differential evidence

The two supported argument-kind checks in Fir/Wasm/WellFormed.lean
select the erased kind for a void formal. In Fir/Wasm/Lower.lean,
`compileDeclarationArgument` emits a constant zero. The FIR evaluator
reads the original variable. All variants pass validateSupported,
supportedProgram, checked compilation, adaptation and host resolution.

### Separating ownership from the void argument

In `balanced false`, increment p before capture, drop the closure,
observe isShared p, then release p. The source releases the captured
reference with the closure and returns 0. Both modules erase the
capture. The extra reference survives and both return 1. The erased
control omits the increment, captures a literal erased operand and
returns 0 in all three executions. Both Wasm runs preserve the caller
stack suffix and report no host failure.

This variant needs neither application nor a read after the source's
last release. It still places a live box in a void slot.

## Semantic impact

The normal-return example challenges any claim based solely on that
admission and successful source execution. It fails checkUnifiedProgram.
The named Capture proof separately requires semantic typing of the
actual fixed values at the effective formal kinds. A live box cannot
satisfy that premise at the erased kind.

## Classification and triage

This is a divergence between models. Reading p after passing it to
another owner and using void as data need separate justification in real
LCNF. No claim of a Lean-generated witness. Establish whether legal
inputs require erased values or whether FIR must model unobservable
arguments differently. The earlier void-parameter-validation-alignment
card addressed local slot counts, a separate question.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Unresolved. The diagnostic records both sides without requiring the
discrepancy to persist.
