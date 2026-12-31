---
id: FIR-BUG-wasm-none-unbox-static-admission
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-12
reproduction: integration/talos/FirTalos/ConcreteCompilerCorrectness.lean
regression: none
---

# Summary

The Talos proof predicate `UnboxSupported` excludes every declaration,
including well-typed uses, because it quantifies over arbitrary heaps and
environments unrelated to the code.

## Minimal reproduction

For any selected kind and local identifier, bind that local to location zero.
Put one live box there containing UInt64 7, or UInt32 7 when the selected kind
is UInt64. The lookup and semantic unbox succeed. The stored scalar kind
differs from the selected kind.

## Exact commands

From the repository root with the documented Lake cache exports, run

```sh
make talos-setup
cd blueprint
lake build FirBlueprint.Targets.UnboxRoot
```

## Expected semantics

A proof of typed unboxing should apply when a reached operand has the
compiler-selected representation. FIR deliberately returns the stored
value on successful heap unbox without checking the declared result type.

## Actual behavior

The final field of `UnboxSupported.intro` asserts compatibility on every
successful unbox, including the unrelated environment above.

## Proof or differential evidence

In [`blueprint/FirBlueprint/Targets/UnboxBoundary.lean`](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/FirBlueprint/Targets/UnboxBoundary.lean),
`unboxCounterexample` supplies the witnesses for any identifier and kind.
`unboxSupported_empty` derives a contradiction from any instance.
`UnboxFrame.excludedStep` in `UnboxAdmission.lean` excludes every
constructor of `ConcreteStructuredCodeStepAdmission` for an unbox.
`UnboxFrame.Entry.counterexample` in `UnboxRoot.lean` proves that this
exclusion refutes `admission_of_validation` for any choice of external
specification. The generated UInt32 reader validates with tagged seven
as input, satisfies finite-runtime safety and takes the unbox step.

## Semantic impact

The unbox case of `directLetRuntimeRefinesWithCost_unbox` and the
corresponding structured flatness result have no admissible instance.
This does not invalidate their implications or implicate generated code
on well-typed inputs. The unified proof uses compatibility of the actual
operand in `UnifiedLetExecution` and `ValueRun.unbox`.

## Classification and triage

The defect concerns the domain of the Wasm simulation law. A repair would
need a typing invariant for reached states or an explicit operand premise
at the step where the runtime and environment are known.

## Workaround

The Blueprint target `UnboxFrame.runtimeLaw` uses the existing
`DirectLetRuntimeRefinesWithCost` interface with a typed source frame.
`UnboxFrame.Entry.roundTrip` exercises all seven kinds on represented
inputs. The central structured rule still needs a repair.

## Upstream tracking

none

## Resolution and regression

unresolved

The files linked at `dcd05d809` were removed from the tree. The links show them at
the last archived commit that had them.
