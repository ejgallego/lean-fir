---
id: FIR-BUG-wasm-none-write-rule-excludes-zero-tail
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: integration/talos/FirTalos/Binary/HostedWrite.lean
regression: integration/talos/FirTalos/Binary/HostedWrite.lean
---

# Summary

`Linking.Writing.replace` had to hold for every new memory with `StoreView`.
`StoreView` says nothing about the bytes behind the pages. The allocators need
those bytes to be zero. So a relation with both `Writing` and that property is
empty, and the write operations and the allocators cannot share a nonempty
relation.

## Minimal reproduction

At `b762eb7d6`, this file checks with the standard axioms only:

```lean
import FirTalos.Binary.HostedDecrement
set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Wasm FirTalos.Concrete FirTalos.Resident.Reuse

/-- `StoreView` does not see a byte past the pages. -/
theorem view_tail {start g : Nat} {a : Store Host} {b : Store Unit} (view : StoreView start g a b) (x : Nat) (v : UInt8)
    (past : b.mem.pages * wasmPageBytes ≤ x) (low : heapBase ≤ x) (high : a.host.runtime.heap.heapCursor ≤ x) :
    StoreView start g a { b with mem := { b.mem with bytes := fun y => if y = x then v else b.mem.bytes y } } := by
  obtain ⟨⟨t, rel, mir⟩, lists, frontier⟩ := view
  have same : ∀ n, Watched a.host.runtime.heap.released n → (if n = x then v else b.mem.bytes n) = b.mem.bytes n := by
    intro n w
    refine ite_eq_right ?_
    rintro rfl
    rcases w with w | ⟨r, mem, _, w⟩
    · omega
    · have := (lists.dead r mem).limit
      have := lists.least r mem
      omega
  refine ⟨⟨t, ⟨rel.size_eq, rel.size_le, fun y lt => ?_⟩, mir⟩, free_lists_frame lists (Nat.le_refl _) lists.fits same, frontier⟩
  have : y ≠ x := by have := rel.size_eq; omega
  simpa [this] using rel.byte_eq y lt

/-- The rule for writes contradicts the zero tail that the allocators need: only the empty relation has both. -/
theorem no_joint {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat} (writing : Writing R ends start g)
    (zero : ∀ {a b}, R a b → ∀ x, b.mem.pages * wasmPageBytes ≤ x → b.mem.bytes x = 0) (a : Store Host) (b : Store Unit) : ¬ R a b := by
  intro rel
  let x := b.mem.pages * wasmPageBytes + heapBase + a.host.runtime.heap.heapCursor
  have moved := view_tail (writing.store rel) x 1 (by omega) (by omega) (by omega)
  have bad := writing.replace (s' := a.host.runtime.heap) (mem := { b.mem with bytes := fun y => if y = x then 1 else b.mem.bytes y }) rel ⟨moved.memory, moved.lists, moved.frontier⟩
  have := zero bad x (by show b.mem.pages * wasmPageBytes ≤ x; omega)
  simp at this
end FirTalos.Linking
```

## Exact commands

Save the file outside the sources, run `make talos-setup`, build
`FirTalos.Binary.HostedDecrement`, and check the file with `lake env lean` in
the prepared Talos project.

## Expected semantics

One nonempty relation between the stores satisfies the premises of the write
operations and of the allocators.

## Actual behavior

`replace` accepts the same store with one byte behind the pages set to 1. The
relation then holds for a memory that is not zero there.

## Proof or differential evidence

`no_joint` above. It is about `replace` and the zero tail on the same relation.
It does not refute any operation theorem: each one holds as stated.

## Semantic impact

None on compiled programs. The linking theorem could not have been instantiated
for a program that both writes and allocates.

## Classification and triage

A premise of the proof that was too strong. The private range below `start`,
which holds the panic report, had the same gap.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

`replace` now also gets `NoAlloc`: the size and the cursor of the hosted heap,
the pages, the private range and the bytes behind the pages are unchanged, and
new free blocks are at or above `start`. The helper proofs supply this
(`SameTail`, `Keeps`). `writing_withTail` is the regression: it gives `Writing`
for a relation that has the zero tail and any property of the private range.
That the relation of the final theorem is nonempty is separate work.
