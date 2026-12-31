module

public import Fir.Wasm.Concrete.SpecHeapCanonicalAlloc
public import Fir.Wasm.Concrete.ArrayAllocationCorrectness

@[expose] public section

set_option autoImplicit false

/-!
# Allocating an array on a mixed heap

`allocateResidentArray` refines the source allocation of an array and writes a
canonical header. Success of the allocator already implies that the elements
fit in the capacity and that both numbers fit in a header word.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR

variable {tables : ClosureTables} {s t : MemoryState} {m m' : AddrMap}
  {a : Word32} {h : Spec.Heap .bits32} {words : Array Word32} {capacity : Nat}

theorem allocateResidentArray_bounds (ok : allocateResidentArray s words capacity = .ok (t, a)) :
    words.size ≤ capacity ∧ words.size < UInt32.size ∧ capacity < UInt32.size := by
  unfold allocateResidentArray uint32Field at ok
  by_cases fits : words.size ≤ capacity
  · by_cases large : capacity < UInt32.size
    · exact ⟨fits, Nat.lt_of_le_of_lt fits large, large⟩
    · by_cases small : words.size < UInt32.size <;>
        simp [fits, small, large, bind, Except.bind] at ok
  · simp [fits, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok

/-- Room for the slots inside the new object. -/
private theorem slotsEnd (fits : words.size ≤ capacity) :
    objectFieldAddress a.value words.toList.length ≤
      a.value + align8 (headerBytes + target.semanticSlotBytes * capacity) := by
  have := align8_ge (headerBytes + target.semanticSlotBytes * capacity)
  simp only [objectFieldAddress, target, Array.length_toList] at this ⊢
  omega

theorem HeapRel.alloc_array (rel : HeapRel tables h s m) {xs : Array (Spec.Value .bits32)}
    (count : words.size = xs.size)
    (each : ∀ (i : Nat) (x : Spec.Value .bits32), xs[i]? = some x →
      ∃ w, words[i]? = some w ∧ SpecObjectRel m w x)
    (ok : allocateResidentArray s words capacity = .ok (t, a)) :
    let next := m.extend h.size a
    m.Extends next ∧ HeapRel tables (Spec.alloc h (.array xs)).1 t next ∧
      SpecValueRel next (.word32 a) (Spec.alloc h (.array xs)).2 := by
  obtain ⟨fits, small, large⟩ := allocateResidentArray_bounds ok
  obtain ⟨mid, alloc, write, cursor⟩ :=
    allocateResidentArray_decompose s t words capacity a fits small large ok
  obtain ⟨valid, read, post, _⟩ :=
    rel.frontier.allocateObject_writeObjectFields alloc (slotsEnd fits) write
  have list : t.released = mid.released :=
    (Keeps.allocateResidentArray _ ok).trans (Keeps.allocateObject _ alloc).symm
  have same : ({ mid with memory := t.memory } : MemoryState) = t := by
    cases mid; cases t; simp_all
  rw [same] at valid read
  have growth := allocateResidentArray_prefixExtension s t words capacity a rel.frontier fits small large ok
  have fresh := rel.frontier.allocateObject_address alloc
  have heap := (MemoryState.PrefixExtension.readLiveHeader_facts t a _ read).1
  have extent := MemoryState.allocateObject_extent alloc
  have bytes : (UInt32.ofNat (align8 (headerBytes + target.semanticSlotBytes * capacity))).toNat =
      align8 (headerBytes + target.semanticSlotBytes * capacity) := by
    apply UInt32.toNat_ofNat_of_lt'
    obtain ⟨raw, rawAlloc, _⟩ := MemoryState.allocateObject_header s mid .opaque _ false _ _ _ _ a alloc
    have within := (MemoryState.allocate_spec s raw _ a rawAlloc).endWithinAddressSpace
    rw [align8_align8] at within
    have pos := rel.cursorPos
    have : wordModulus = UInt32.size := rfl
    omega
  have logical : (UInt32.ofNat words.size).toNat = xs.size := by
    rw [UInt32.toNat_ofNat_of_lt' small, count]
  have physical : (UInt32.ofNat capacity).toNat = capacity := UInt32.toNat_ofNat_of_lt' large
  have ext := m.extend_extends h.size a rel.fresh
  apply rel.alloc valid growth (by omega) heap
  refine ⟨_, read, ?_, SpecRcRel.fresh _ _ rfl rfl rfl rfl rfl, rfl, rfl, logical, ?_, rfl, ?_, ?_⟩
  · change a.value + (UInt32.ofNat _).toNat ≤ _
    rw [bytes, cursor, extent]
    exact Nat.le_refl _
  · change xs.size ≤ (UInt32.ofNat capacity).toNat
    omega
  · change (UInt32.ofNat _).toNat = residentArrayAllocationBytes (UInt32.ofNat capacity).toNat
    rw [bytes, physical]
    rfl
  · intro i x at_
    obtain ⟨w, atWord, obj⟩ := each i x at_
    refine ⟨w, ?_, obj.mono ext⟩
    have := post.fieldAt i w (by simpa using atWord)
    simpa [objectFieldAddress] using this

theorem CanonicalFrom.alloc_array {low : Nat} (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m)
    {xs : Array (Spec.Value .bits32)}
    (ok : allocateResidentArray s words capacity = .ok (t, a))
    (ext : m.Extends m') (val : SpecValueRel m' (.word32 a) (Spec.alloc h (.array xs)).2) :
    CanonicalFrom low (Spec.alloc h (.array xs)).1 t m' := by
  obtain ⟨fits, small, large⟩ := allocateResidentArray_bounds ok
  obtain ⟨mid, alloc, write, _⟩ :=
    allocateResidentArray_decompose s t words capacity a fits small large ok
  obtain ⟨_, _, post, _⟩ :=
    rel.frontier.allocateObject_writeObjectFields alloc (slotsEnd fits) write
  exact inv.object rel alloc
    (allocateResidentArray_prefixExtension s t words capacity a rel.frontier fits small large ok) post.size
    (fun off high => post.byteFrame off (.inl (by simpa [objectFieldAddress] using high))) ext val

/-- An array spends exactly its aligned size, computed from the capacity. -/
theorem HeapRel.array_spent (rel : HeapRel tables h s m)
    (ok : allocateResidentArray s words capacity = .ok (t, a)) :
    t.heapCursor = s.heapCursor + residentArrayAllocationBytes capacity := by
  obtain ⟨fits, small, large⟩ := allocateResidentArray_bounds ok
  obtain ⟨mid, alloc, _, cursor⟩ :=
    allocateResidentArray_decompose s t words capacity a fits small large ok
  rw [cursor, MemoryState.allocateObject_extent alloc, rel.frontier.allocateObject_address alloc]
  rfl

end Fir.Wasm.Concrete.SpecHeap
