---
id: FIR-BUG-wasm-none-unbox-export-entry
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-12
reproduction: https://github.com/ejgallego/lean-fir/blob/2ff995da0/blueprint/FirBlueprint/Targets/Admission.lean
regression: integration/talos/FirTalos/Binary/JointCorrect.lean
---

# Summary

The proposed implication from validation to `P_success` is false.
The entry frame relates an object parameter without constraining the
scalar stored in a live box to match the kind selected by the reader.

## Minimal reproduction

Compile the unary UInt32 unbox reader. Start with the generated module's
initial store and use the concrete box host operation to store UInt64 7.
Enter with the resulting pointer and matching FIR object. Set the unused
byte budget to zero and the reuse facts to the empty list.

## Exact commands

From the repository root with the documented Lake cache exports, run

```sh
make talos-setup
cd blueprint
lake build FirBlueprint.Targets.UnboxRefutation
```

## Expected semantics

Every returned source value covered by `P_success` must have a physical
representative at the export's declared result ABI.

## Actual behavior

The source returns UInt64 7. No physical UInt32 result represents that
value. All entry, cache, finite-runtime and address-space premises hold.
The same discrepancy is possible for all seven readers, including when
the source and requested scalar have the same physical width.

## Proof or differential evidence

In `FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry`, `scalarEntry`
builds the frame from the concrete box step. `heapRead` gives the body
evaluation. `notSuccessful` contradicts the physical return relation and
`refutation` constructs a generated export per kind. Rejecting all
external calls implements every success-only external specification.

## Semantic impact

The compiler-wide claim `return_of_validation` in the Blueprint draft
cannot hold as stated. The conditional production theorem from structured
admission remains valid. This example does not arise from a well-typed
argument of the reader.

## Classification and triage

The defect concerns the domain of the proposed export theorem.
FIR-BUG-wasm-none-unbox-static-admission concerns a separate restriction
of the simulation rule that excludes even well-typed reads.

## Workaround

For named calls use `UnboxFrame.Entry.exportOfRow` with compatibility
at the reached operand.

## Upstream tracking

none

## Resolution and regression

Fixed by removing the claim: the draft theorem `return_of_validation` is gone, and
the current main theorem `tableCorrect` does not use it.

The older proof and the files linked above were retired. The links show them at
the last commit that had them.
