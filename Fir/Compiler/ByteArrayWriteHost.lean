import Fir.Compiler.ReleasedHost

/-!
# Capacity-preserving byte array construction

The empty byte array has no observable payload. Its storage still depends
on the requested capacity, which is not recoverable from that payload.
Keep the capacity until the allocation, including when a released block is
reused. The standard container extent charges oversized requests before
any narrowing to a header word.
-/

set_option autoImplicit false

namespace Fir.Compiler.Primitives

open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.ResidentContainerLayout (byteArrayMarker)

/-- A single layout determines the block size and the capacity field. -/
def byteArrayReserveBytes (capacity : Nat) : Nat :=
  align8 (headerBytes + containerExtent capacity)

def allocateEmptyBytes (capacity : Nat) (s : MemoryState) :
    Except ConcreteError (MemoryState × Word32) :=
  liftMemory (s.allocateObject .byteArray (containerExtent capacity) false
    byteArrayMarker 0 (UInt32.ofNat capacity) 0)

private theorem allocateEmptyBytes_ok {capacity : Nat} {s t : MemoryState} {a : Word32} :
    allocateEmptyBytes capacity s = .ok (t, a) ↔
      s.allocateObject .byteArray (containerExtent capacity) false
        byteArrayMarker 0 (UInt32.ofNat capacity) 0 = .ok (t, a) := by
  unfold allocateEmptyBytes
  cases s.allocateObject .byteArray (containerExtent capacity) false
      byteArrayMarker 0 (UInt32.ofNat capacity) 0 <;> simp [liftMemory]

theorem byteArrayReserve_charge (capacity : Nat) :
    byteArrayReserveBytes capacity ≤ objectBytes (.byteArray .empty) + 2 * capacity := by
  have bound := containerExtent_le_double capacity
  simp only [byteArrayReserveBytes, align8, objectBytes]
  omega

/-- On success the capacity word is exact. The extent rejects requests that
cannot be represented, even if the low bits alone would fit. -/
theorem allocateEmptyBytes_header {capacity : Nat} {s t : MemoryState} {a : Word32}
    (valid : s.FrontierInvariant) (pos : 0 < s.heapCursor)
    (ok : allocateEmptyBytes capacity s = .ok (t, a)) :
    ∃ hdr, t.readLiveHeader a = .ok hdr ∧ hdr.kind = .byteArray ∧
      hdr.aux0 = byteArrayMarker ∧ hdr.aux1 = 0 ∧ hdr.aux2.toNat = capacity ∧
      capacity ≤ maxImmediatePayload ∧
      hdr.allocationBytes.toNat = byteArrayReserveBytes capacity ∧
      t.heapCursor = s.heapCursor + byteArrayReserveBytes capacity := by
  have block := allocateEmptyBytes_ok.mp ok
  have read := MemoryState.readLiveHeader_of_allocateObject_eq_ok _ _ _ _ _ _ _ _ _ _ block
  have extent := MemoryState.allocateObject_extent block
  have start := valid.allocateObject_address block
  obtain ⟨_, raw, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ block
  have within := (MemoryState.allocate_spec _ _ _ _ raw).endWithinAddressSpace
  rw [align8_align8] at within
  have room := align8_ge (headerBytes + containerExtent capacity)
  have lower := le_containerExtent capacity
  have word : wordModulus = UInt32.size := rfl
  refine ⟨_, read, rfl, rfl, rfl, UInt32.toNat_ofNat_of_lt' (by omega),
    containerExtent_small (by omega), UInt32.toNat_ofNat_of_lt' (by omega), ?_⟩
  rw [extent, start]
  rfl

theorem emptyBytes_fresh (tables : ClosureTables) (am : AddrMap) (size capacity : Nat) :
    Fresh tables am size (byteArrayReserveBytes capacity) (.byteArray .empty)
      (allocateEmptyBytes capacity) where
  known _ member := by simp [HeapObject.fields] at member
  made {h s t a} rel _ ok := by
    obtain ⟨hdr, read, _, _, _, count, short, total, spent⟩ :=
      allocateEmptyBytes_header rel.frontier rel.cursorPos ok
    have block := allocateEmptyBytes_ok.mp ok
    have actual := MemoryState.readLiveHeader_of_allocateObject_eq_ok _ _ _ _ _ _ _ _ _ _ block
    cases Except.ok.inj (read.symm.trans actual)
    have start := rel.frontier.allocateObject_address block
    have heap := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ read).1
    have room := align8_ge (headerBytes + containerExtent capacity)
    have lower := le_containerExtent capacity
    refine ⟨⟨rel.frontier.allocateObject block, rel.frontier.allocateObject_prefixExtension block,
      Nat.le_of_eq start.symm, heap, ⟨_, read, ?_, SpecRcRel.fresh _ _ rfl rfl rfl rfl rfl,
        rfl, rfl, rfl, Nat.zero_le _, Nat.le_trans (Nat.le_of_eq count) short, rfl, ?_, ?_⟩, spent⟩, ?_⟩
    · rw [total, start, spent]
      exact Nat.le_refl _
    · rw [count, total]
      exact Nat.le_trans (Nat.add_le_add_left lower _) room
    · intro i x impossible
      simp at impossible
    · intro hdr' read'
      cases Except.ok.inj (read'.symm.trans actual)
      refine ⟨Header.ExactWords.ofAllocateObject block, ?_, trivial⟩
      intro bad
      cases bad
  enough {h s} rel room := by
    have pos := align8_ge (headerBytes + containerExtent capacity)
    have headerPos : 0 < headerBytes := by decide
    have budget : s.AddressSpaceBudget (byteArrayReserveBytes capacity) :=
      ⟨rel.cursorPos, by unfold byteArrayReserveBytes at *; omega⟩
    obtain ⟨t, a, block⟩ := s.allocateObject_eq_ok_of_capacity .byteArray (containerExtent capacity) false
      byteArrayMarker 0 (UInt32.ofNat capacity) 0 rel.frontier.cursorAligned
      (budget.allocationCapacity (by rw [align8_align8]; exact Nat.le_refl _))
    exact ⟨(t, a), allocateEmptyBytes_ok.mpr block⟩

/-- The released-block allocator and the exhaustion witness use exactly
the size of the block that construction requests. -/
def emptyBytesReply (capacity : Nat) (s : MemoryState) (w : Nat) : TargetReply :=
  place "ByteArray.emptyWithCapacity" (byteArrayReserveBytes capacity) (allocateEmptyBytes capacity) s w

/-- The result has zero length for every capacity. The request itself pays
for the unused storage, including a capacity too large for wasm32. -/
theorem emptyBytesReply_related {tables : ClosureTables} {h : Heap .bits32}
    {s : MemoryState} {m : AddrMap} {capacity : Nat} {q : Request .bits32}
    {arg : ObservableValue .bits32} (rel : MemRel true tables h s m) (w : Nat)
    (name : q.name = ``ByteArray.emptyWithCapacity)
    (seen : q.args.mapM (Spec.observe h) = .ok #[arg])
    (asked : arg = .tagged capacity ∨ arg = .natural capacity) :
    let next := Spec.alloc h (.byteArray .empty)
    (∃ e, emptyBytesReply capacity s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes next.1 + requestBytes h q) ∨
    ∃ t a, emptyBytesReply capacity s w = .ok (.word32 a) t w none ∧ m.Extends (m.extend h.size a) ∧
      MemRel true tables next.1 t (m.extend h.size a) ∧
      SpecValueRel (m.extend h.size a) (.word32 a) next.2 ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes next.1 + requestBytes h q := by
  have cost : requestBytes h q = 2 * capacity := by
    unfold requestBytes
    rw [seen, name]
    rcases asked with rfl | rfl <;> rfl
  rw [cost]
  exact (emptyBytes_fresh tables m h.size capacity).place
    (what := "ByteArray.emptyWithCapacity") rel (byteArrayReserve_charge capacity) w

end Fir.Compiler.Primitives
