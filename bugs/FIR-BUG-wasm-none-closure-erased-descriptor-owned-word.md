---
id: FIR-BUG-wasm-none-closure-erased-descriptor-owned-word
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-27
reproduction: bugs/repro/ClosureErasedDescriptor.lean
regression: bugs/repro/ClosureErasedDescriptor.lean
---

# Summary

Before the repair, on a shared closure hit the concrete host retained every nonzero owned word.
The resident helper skipped the entire erased lane. The heap relation admits
a child address in that lane.

## Minimal reproduction

Use a shared parent with count 2 and one capture in a descriptor
`#[.erased]`. Place the address of a live child with count 1 in slot zero.
Match the parent with the right function, arity 2 and one fixed argument.

## Exact commands

After `make talos-setup` with the repository cache environment set, run

```sh
lake build Fir.Compiler.Contract Fir.Wasm.Emit.ResidentAllocator Fir.Wasm.Emit.ResidentReferenceCount
lake env lean --run bugs/repro/ClosureTakeInventory.lean
lake env lean --run bugs/repro/ClosureApplicationProgram.lean
node bugs/repro/closure-take.mjs
lake -d .deps/talos-434/project build FirTalos.Binary.ClosureEntry
lake -d .deps/talos-434/project env lean --root=. bugs/repro/ClosureErasedDescriptor.lean
```

## Expected semantics

Every owned capture in the concrete transfer must induce the same count
change in the linked take helper. Physical zero is an exact no-op.

## Actual behavior

`readClosureOwnedReferences` tests `isObjectField`, which includes erased
slots. At `02f95727e`, `retainClosureCaptures` tested `isObjectLike`, which excludes them.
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

The emitter uses the same `isObjectField` predicate as the host. The inner
zero check remains in place. Erased slots still contribute no projections.

The [engine test](repro/closure-take.mjs) instantiates the output of the
[two linker steps](repro/ClosureTakeInventory.lean). Before the change the
erased-slot module left the child count at 1. Now it changes to 2, as it
does for an object capture. The scalar control leaves the count at 1.
The initial 31 full-memory comparisons include a
second consecutive erased-only match, misses, zero, immediates, persistent
objects and the boundary of the sticky refcount range. Another 48 comparisons run the
match and both projections with the real allocator, including repeated
references and a nonempty reuse list.

The [source controls](repro/ClosureApplicationProgram.lean) compile two
programs with an object capture and a zero erased capture. The source and
Wasm agree on the result of `isShared` in both cases. Both pass
`checkTier1Closures`. The current `checkTier1Ownership` used in `Accepted`
rejects both with `"closure"`. The same file proves `inline_erased_argument`
for every successful inline application row. An erased target lane requires
an argument classified as erased. This rules out passing a local classified
as `tobject` directly to that lane. Proving which words can occur in an
erased local or in a related initial heap is a separate question.

In the [match proof](../integration/talos/FirTalos/Binary/ClosureMatchStep.lean),
a justified shared hit supplies the capture sequence and its ownership facts.
`shared_begin` accounts for the change in transfer order. The proof of
`ClosureEntry.pair` uses that result, the installed checked increment and
`closureRetain_fold` for the whole sequence. There is no extra premise
requiring an erased word to be zero.
