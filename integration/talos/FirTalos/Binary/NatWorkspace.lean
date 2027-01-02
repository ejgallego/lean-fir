module

public import Fir.Wasm.Concrete.NatWorkspace
public import FirTalos.Binary.BinaryModel
public import FirTalos.Binary.LinkerLiteral
import all FirTalos.Binary.LinkerLiteral
import all Fir.Wasm.Concrete.NatWorkspace

/-!
# Closing a natural arithmetic workspace

A temporary range has no free-list entry. Clearing its words reestablishes
the existing store relation, including allocator metadata, even if opening
the range added pages. This is a memory lemma for a proposed implementation.
It does not assume that a helper already uses this storage discipline.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
open FirTalos.Resident.Reuse FirTalos.Binary.BinaryModel

open private growToFit_mod_page growToFit_size_le_uint32 from FirTalos.Binary.LinkerLiteral

variable {start g bytes : Nat} {s t : MemoryState} {a : Store Host} {b : Store Unit}

/-- A dirty workspace always has a corresponding page-aligned Talos image,
including when its last byte is at the maximal Wasm32 address. -/
theorem workspace_image (rel : ResidentMemoryRel t b.mem) (w : NatWorkspace t bytes) :
    ResidentMemoryRel { t with memory := w.memory } (image { t with memory := w.memory }) := by
  have page : t.memory.size % wasmPageBytes = 0 := by
    rw [rel.size_eq, Nat.mul_mod_left]
  have pos := w.budget.cursorPositive
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · change w.memory.size = w.memory.size / wasmPageBytes * wasmPageBytes
    rw [w.size, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (growToFit_mod_page _ _ page))]
  · change w.memory.size ≤ UInt32.size
    rw [w.size]
    exact growToFit_size_le_uint32 _ _ (by omega) page rel.size_le w.budget.endWithinAddressSpace
  · change w.memory[i]?.getD 0 = w.memory[i]
    rw [Array.getElem?_eq_getElem hi]
    rfl

/-- The concrete byte scrub agrees with clearing every word in the linked
memory. No traversal of the released blocks is needed. -/
theorem workspace_clear (valid : t.FrontierInvariant) (fits : t.heapCursor < UInt32.size)
    (w : NatWorkspace t bytes) (words : bytes % 4 = 0)
    {dirty : Mem} (openRel : ResidentMemoryRel { t with memory := w.memory } dirty) :
    ResidentMemoryRel w.close (zeroMemWords dirty (UInt32.ofNat t.heapCursor) (bytes / 4)) := by
  have size : w.close.memory.size = w.memory.size := by rw [w.close_eq valid, w.size]
  have addr := UInt32.toNat_ofNat_of_lt' fits
  have room : t.heapCursor + bytes ≤ UInt32.size := w.budget.endWithinAddressSpace
  have width : (UInt32.ofNat t.heapCursor).toNat + 4 * (bytes / 4) = t.heapCursor + bytes := by
    rw [addr]; omega
  have bound := Nat.le_trans (Nat.le_of_eq width) room
  refine ⟨by rw [size, zeroMemWords_pages]; exact openRel.size_eq,
    by rw [size]; exact openRel.size_le, fun i hi => ?_⟩
  have post := w.close_get i
  rw [Array.getElem?_eq_getElem hi] at post
  split at post
  next inside =>
    rw [zeroMemWords_inside dirty bound (by rw [addr]; exact inside.1) (by rw [width]; exact inside.2)]
    exact (Option.some.inj post).symm
  next outside =>
    have before : i < w.memory.size := by omega
    rw [Array.getElem?_eq_getElem before] at post
    rw [zeroMemWords_outside dirty bound (by rw [width, addr]; omega)]
    exact (openRel.byte_eq i before).trans (Option.some.inj post).symm

theorem Mirrors.workspace (mir : Mirrors start s t) (w : NatWorkspace t bytes) :
    Mirrors start s w.close where
  bytes i own hi :=
    (w.close_byte mir.frontier i (Nat.lt_of_lt_of_le hi mir.size)).trans (mir.bytes i own hi)
  size := Nat.le_trans mir.size (w.close_extends mir.frontier).memorySize
  cursor := mir.cursor
  frontier := w.close_valid mir.frontier
  low := mir.low
  aligned := mir.aligned
  least := mir.least

/-- Reuse the same hosted store and the original frontier global. This
applies after an arbitrary sequence of bounded writes into the scope. -/
theorem StoreView.workspace (view : StoreView start g a b)
    (base : heapBase ≤ a.host.runtime.heap.heapCursor)
    (rel : ResidentMemoryRel t b.mem) (mir : Mirrors start a.host.runtime.heap t)
    (w : NatWorkspace t bytes) (words : bytes % 4 = 0)
    {dirty : Mem} (openRel : ResidentMemoryRel { t with memory := w.memory } dirty) :
    StoreView start g a
      { b with mem := zeroMemWords dirty (UInt32.ofNat t.heapCursor) (bytes / 4) } := by
  have fits : t.heapCursor < UInt32.size := mir.cursor.symm ▸ view.lists.fits
  have post := workspace_clear mir.frontier fits w words openRel
  refine ⟨⟨w.close, post, mir.workspace w⟩, ?_, view.frontier⟩
  refine free_lists_frame view.lists (Nat.le_refl _) view.lists.fits ?_
  intro n watched
  have below : n < t.heapCursor := by
    rw [mir.cursor]
    rcases watched with table | ⟨block, member, _, hi⟩
    · exact Nat.lt_of_lt_of_le table base
    · have least := view.lists.least block member
      have limit := (view.lists.dead block member).limit
      omega
  have old := Nat.lt_of_lt_of_le below mir.frontier.cursorInBounds
  have hi := Nat.lt_of_lt_of_le old (w.close_extends mir.frontier).memorySize
  have same := w.close_byte mir.frontier n old
  rw [Array.getElem?_eq_getElem old, Array.getElem?_eq_getElem hi] at same
  exact (post.byte_eq n hi).trans ((Option.some.inj same).trans (rel.byte_eq n old).symm)

/-- A workspace computation on an arbitrary number of whole limbs
can be bracketed using just the entry view, heap base and byte budget.
There is no premise about the output store or the free-list contents. -/
theorem StoreView.withWorkspace {limbs : Nat} (view : StoreView start g a b)
    (base : heapBase ≤ a.host.runtime.heap.heapCursor)
    (room : a.host.runtime.heap.AddressSpaceBudget (8 * limbs))
    (work : ∀ {heap}, NatWorkspace heap (8 * limbs) → NatWorkspace heap (8 * limbs)) :
    ∃ (heap : MemoryState) (budget : heap.AddressSpaceBudget (8 * limbs)),
      ResidentMemoryRel heap b.mem ∧ Mirrors start a.host.runtime.heap heap ∧
        let w := work (NatWorkspace.start budget)
        let dirty := image { heap with memory := w.memory }
        let mem := zeroMemWords dirty (UInt32.ofNat heap.heapCursor) (2 * limbs)
        StoreView start g a { b with mem } := by
  obtain ⟨heap, rel, mir⟩ := view.memory
  have budget : heap.AddressSpaceBudget (8 * limbs) :=
    ⟨by rw [mir.cursor]; exact room.cursorPositive,
     by rw [mir.cursor]; exact room.endWithinAddressSpace⟩
  refine ⟨heap, budget, rel, mir, ?_⟩
  let w := work (NatWorkspace.start budget)
  have reset := view.workspace base rel mir w (by omega) (workspace_image rel w)
  rw [show 8 * limbs / 4 = 2 * limbs by omega] at reset
  exact reset

end FirTalos.Linking
