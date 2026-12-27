---
id: FIR-BUG-wasm-none-closure-erased-descriptor-owned-word
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-27
reproduction: bugs/repro/ClosureErasedDescriptor.lean
regression: none
---

# Summary

On a shared closure hit the concrete host retains every nonzero owned word.
The resident helper skips the entire erased lane. The heap relation admits
a child address in that lane.

## Minimal reproduction

Use a shared parent with count 2 and one capture in a descriptor
`#[.erased]`. Place the address of a live child with count 1 in slot zero.
Match the parent with the right function, arity 2 and one fixed argument.

## Exact commands

After `make talos-setup` with the repository cache environment set, run

```sh
lake -d .deps/talos-434/project build FirTalos.Binary.HostedClosureMatches
lake -d .deps/talos-434/project env lean --root=. bugs/repro/ClosureErasedDescriptor.lean
```

## Expected semantics

Every owned capture in the concrete transfer must induce the same count
change in the linked take helper. Physical zero is an exact no-op.

## Actual behavior

`readClosureOwnedReferences` tests `isObjectField`, which includes erased
slots. `retainClosureCaptures` tests `isObjectLike`, which excludes them.
The helper has a zero check inside the per-word retain sequence.

## Proof or differential evidence

`SpecHeap.ObjectRel` checks `isObjectField` and `SpecObjectRel` independently
at each slot. This does not imply that the word read at an erased slot is
zero. The [witness](repro/ClosureErasedDescriptor.lean) proves
`erasedStrictJustified` for the mapped parent and child and `sourceTransferred`
for the two count changes using only standard axioms. Independent executable
checks observe those changes in the concrete heap and inspect the generated
take function. Before the fix its collected runtime calls omit the increment.

## Semantic impact

The discrepancy is in the shared take proof over arbitrary justified
invocations. A routine erased argument contributes zero. This case is distinct
from the [zero-sentinel problem](FIR-BUG-wasm-none-closure-application-erased-retain.md).
No reachability result from a compiled entry is claimed.

## Classification and triage

The proof boundary is the supplier of the owned-reference sequence used by
shared closure application. Projection count and ownership are separate.

## Workaround

None.

## Upstream tracking

Local.

## Resolution and regression

Open. Check the nonzero and zero cases independently.
