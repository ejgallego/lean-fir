module

public import Fir.Wasm.Concrete.SpecHeapReuse

/-!
# The list of released blocks in the memory state

The field `released` has no part in `HeapRel`. An operation that only writes
memory keeps the list.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Wasm.Concrete.SpecHeap
open Fir.LeanIR

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {s t : MemoryState} {m : AddrMap} {blocks : ReleasedBlockIndex}

theorem HeapRel.withReleased (rel : HeapRel tables h s m) (list : ReleasedBlockIndex) :
    HeapRel tables h { s with released := list } m where
  frontier := ⟨rel.frontier.cursorAligned, rel.frontier.cursorInBounds, rel.frontier.unusedZero⟩
  cursorPos := rel.cursorPos
  domainBound := rel.domainBound
  live := by
    intro l c atCell live
    obtain ⟨w, map, heap, cell⟩ := rel.live l c atCell live
    exact ⟨w, map, heap, cell.of_bytes_eq (.refl m) (Nat.le_refl _) (Nat.le_refl _) fun _ _ _ _ _ => rfl⟩
  disjoint := rel.disjoint

theorem Blocks.withReleased (free : Blocks blocks h s m) (list : ReleasedBlockIndex) :
    Blocks blocks h { s with released := list } m := ⟨free.fits, free.apart, free.live⟩

end Fir.Wasm.Concrete.SpecHeap
