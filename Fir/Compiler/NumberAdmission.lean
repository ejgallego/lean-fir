module

public import Fir.Compiler.HeapReuse

/-!
# What the number helpers may assume

The emitted helpers validate a big number before they read it. `HeapRel` and `Free` together
give all that the validators check. Only the least address is left, which the layout of the
linked module gives.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Wasm.Concrete.SpecHeap
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap} {h : Heap .bits32} {a : Word32}
  {blocks rest : ReleasedBlockIndex}

private theorem limbs_unique {memory : LinearMemory} {base count n : Nat}
    (read : readNaturalLimbs memory base 0 count = .ok n) (len : count = (naturalLimbs n).length) :
    ∀ (i : Nat) x, (naturalLimbs n)[i]? = some x →
      memory.readUInt64 (base + headerBytes + naturalLimbBytes * i) = .ok x := by
  obtain ⟨xs, size, each, value⟩ := readNaturalLimbs_eq_ok_exists_limbAt read
  have : xs = naturalLimbs n :=
    naturalLimbsValue_injective_of_length_eq (size.trans len) (value.trans (naturalLimbs_value n).symm)
  subst this
  intro i x at_
  simpa using each i x at_

/-- The reference count that every validator accepts. -/
theorem count_admission (rel : HeapRel tables h s m) (free : Free blocks h s m) {l : Location} {c : HeapCell .bits32}
    {hdr : Header} (cell : h[l]? = some c) (live : c.live = true) (map : m l = some a) (read : s.readLiveHeader a = .ok hdr) :
    if hdr.persistent then hdr.refCount = 0 else hdr.refCount ≠ 0 := by
  obtain ⟨hdr', read', _, rc, _⟩ := rel.at_live cell live map
  cases read.symm.trans read'
  obtain ⟨_, _, zero⟩ := free.headers.header l c a hdr cell live map read
  split
  · next p => exact zero p
  · next p =>
    intro none_
    obtain ⟨per, frozen, cases_⟩ := rc
    have np : hdr.persistent = false := by simpa using p
    rcases cases_ with ⟨x, _⟩ | ⟨_, x⟩ | ⟨_, _, pos, _, eq⟩
    · rw [← per, np] at x; cases x
    · rw [← frozen, Header.isFrozen, none_] at x
      revert x
      simp [stickyRefCountThreshold_eq]
    · rw [none_] at eq
      simp at eq
      omega

/-- All that the validator of naturals checks. The base of the address comes from the view of the
linked memory. -/
theorem natural_admission (rel : HeapRel tables h s m) (free : Free blocks h s m)
    {l : Location} {c : HeapCell .bits32} {n : Nat} (cell : h[l]? = some c) (live : c.live = true)
    (map : m l = some a) (obj : c.object = .natural n) (base : heapBase ≤ a.value) :
    ∃ hdr, NaturalValidatorAdmission s a n hdr := by
  obtain ⟨hdr, read, inside, _, body⟩ := rel.at_live cell live map
  obtain ⟨_, words, _⟩ := free.headers.header l c a hdr cell live map read
  have shape := free.numbers l c a hdr cell live map read
  simp only [obj, NumberShape, ObjectRel] at shape body
  obtain ⟨kind, mark, _, limbs⟩ := body
  obtain ⟨big, count, two, three, extent⟩ := shape
  exact ⟨hdr, read, words, base, kind, mark, count, two, three, extent, limbs_unique limbs count, big,
    count_admission rel free cell live map read, inside⟩

/-- The same for integers. The order is that of the fields of `IntegerValidatorAdmission`, which is
defined with the proofs of the helpers. -/
theorem integer_admission (rel : HeapRel tables h s m) (free : Free blocks h s m)
    {l : Location} {c : HeapCell .bits32} {i : Int} (cell : h[l]? = some c) (live : c.live = true)
    (map : m l = some a) (obj : c.object = .integer i) :
    ∃ hdr, s.readLiveHeader a = .ok hdr ∧ hdr.ExactWords s.memory a ∧
      hdr.kind = .integer ∧ hdr.aux0 = integerSignMagnitudeMarker ∧
      hdr.aux1.toNat = (naturalLimbs (integerMagnitude i)).length ∧ hdr.aux2 = integerSign i ∧ hdr.aux3 = 0 ∧
      hdr.allocationBytes.toNat = headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude i)).length ∧
      (∀ (j : Nat) x, (naturalLimbs (integerMagnitude i))[j]? = some x →
        s.memory.readUInt64 (a.value + headerBytes + naturalLimbBytes * j) = .ok x) ∧
      WordSize.bits32.isSmallInt i = false ∧
      (if hdr.persistent then hdr.refCount = 0 else hdr.refCount ≠ 0) ∧
      a.value + hdr.allocationBytes.toNat ≤ s.heapCursor := by
  obtain ⟨hdr, read, inside, _, body⟩ := rel.at_live cell live map
  obtain ⟨_, words, _⟩ := free.headers.header l c a hdr cell live map read
  have shape := free.numbers l c a hdr cell live map read
  simp only [obj, NumberShape, ObjectRel] at shape body
  obtain ⟨kind, mark, sign, three, _, extent, limbs⟩ := body
  exact ⟨hdr, read, words, kind, mark, shape.2, sign, three, by rw [extent, shape.2, align8_limbs],
    limbs_unique limbs shape.2, shape.1, count_admission rel free cell live map read, inside⟩

end Fir.Wasm.Concrete.SpecHeap
