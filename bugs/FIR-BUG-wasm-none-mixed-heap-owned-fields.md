---
id: FIR-BUG-wasm-none-mixed-heap-owned-fields
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-24
reproduction: Fir/Wasm/Concrete/SpecHeap.lean
regression: Fir/Wasm/Concrete/SpecHeapOwned.lean
---

# Summary

The all-kinds `SpecHeap.ObjectRel` at `2a2038031` does not by itself
guarantee that concrete release sees the same children as the source.

## Minimal reproduction

Use `Header.forAllocation .opaque 40 false residentArrayMarker 0 0 0`
and `{ object := .array #[] }`. The relation requires only 32 bytes.
The concrete owned-field decoder requires exactly 32 and fails on 40.

For a closure with one capture, give descriptor 0 the single lane
`.uint32` and dispatch 0 the closure's function. Write 48 as a padded
32-bit value into the slot and relate the capture to a location mapped
to address 48. The old relation accepts this object because a scalar
32-bit lane can be decoded as a word. The release reader skips the lane.

## Exact commands

Build with the worktree Lake environment and replay the affected modules.

```sh
lake build Fir.Wasm.Concrete.SpecHeap Fir.Compiler.HeapRepresents
lake env leanchecker -v Fir.Compiler.HeapRepresents
```

## Expected semantics

Every live related array or closure must expose all its owned slots to
`readOwnedReferences`, in source order. Empty arrays have no child slots.

## Actual behavior

The padded array produces `.malformedHeader` and the closure gives `.ok []`.

## Proof or differential evidence

Both examples were checked directly against the old object predicate and
the production decoder, with only standard Lean axioms. These witnesses
concern the local relation. They do not establish a compiler miscompilation.

## Semantic impact

A proof of recursive release from the mixed heap relation cannot use
the old object predicate to recover the children. The initial image builder
already uses the exact array extent and object-compatible capture kinds.

## Classification and triage

The proof relation lost information guaranteed at construction. The source
semantics and the approved compiler goals need no changes.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Require the exact resident array extent and an object field in each
closure capture. The initial image proof still constructs these objects for
every closed known heap. `ObjectRel.owned` proves the ordered child result
for every related object with a live header using the concrete decoder.
