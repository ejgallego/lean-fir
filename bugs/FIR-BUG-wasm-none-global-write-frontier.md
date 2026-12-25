---
id: FIR-BUG-wasm-none-global-write-frontier
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: integration/talos/FirTalos/Binary/Linking.lean
regression: integration/talos/FirTalos/Binary/HostedStoreRel.lean
---

# Summary

The old `Linked.globalSet` field ruled out any related pair of stores when
the image of the global index map contains the resident frontier global.
The identity map already has this problem.

## Minimal reproduction

Use a source store without globals and a resident store whose global zero
holds the heap frontier. Set `T.global := id`. Even with no global access in
the source code, the old rule requires writing an arbitrary value at index
zero in both stores.

## Exact commands

After `make talos-setup`, run `lake build FirTalos.Binary.HostedStoreRel`
in the prepared Talos project. At revision 8c6ae2ccc the following proof
typechecks after importing `FirTalos.Binary.HostedView`.

```lean
open Wasm FirTalos.Linking FirTalos.Concrete
theorem old_rule_empty {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g i : Nat}
    (link : Linked T m n env R view full ends)
    (store : ∀ {a b}, R a b → StoreView start g a b)
    (hits : T.global i = g) {a b} (rel : R a b) : False := by
  have bound := (List.getElem?_eq_some_iff.mp (store rel).frontier).1
  have after := (store (link.globalSet i (.i64 0) rel)).frontier
  change (b.globals.globals.set (T.global i) (.i64 0))[g]? = some (.i32 _) at after
  rw [hits, List.getElem?_set_self bound] at after
  cases after
#print axioms old_rule_empty
```

## Expected semantics

A successful hosted global write has an in-bounds source index. The resident
frontier occupies a separate global outside the mapped source slots.

## Actual behavior

The old rule ignored the successful lookup. At a missing source slot,
`List.set` left the source unchanged but replaced the resident frontier.

## Proof or differential evidence

The proof above forces the same resident slot to hold both an i64 value and
the i32 frontier. It works for every store relation implying `StoreView`.

## Semantic impact

This is a proof interface obstruction. The executing machine already rules
out a successful write to a missing source global.

## Classification and triage

The lookup belongs to the executing step. Slot separation belongs to the
store relation and only concerns source slots present in that store.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

`Linked.globalSet` and `linked_of_layout` carry the successful source lookup.
`hostedStoreRel_reportImage_nonempty` uses identity indexing, a real source
slot, and a separate frontier. The proof includes an actual write to the
source slot and checks the related stores afterward.
