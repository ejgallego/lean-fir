import Fir.Compiler.HeapRepresents
import Fir.Wasm.Concrete.NatShortDivision
import Fir.Wasm.Concrete.NatWorkspace
import Fir.Wasm.Concrete.SpecHeapReuse

/-!
# Result bytes and temporary bytes of resident natural arithmetic

The source charges the result. A helper may make several allocations on
the way there. We bound these requests separately from the space retained
after the call. A bound on temporary bytes is useful only at a frontier
that leaves those bytes available.
-/

namespace Fir.Compiler.NatAllocation

open Fir.LeanIR Fir.Compiler.Contract Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

/-- The extra heap charge of a natural returned by the source primitive. -/
def charge (n : Nat) :=
  if n ≤ Impure.maxTaggedPayload then 0 else objectBytes (.natural n)

theorem result_le_charge (n : Nat) : naturalAllocationBytes n ≤ charge n := by
  unfold naturalAllocationBytes charge
  split
  · exact Nat.le_refl _
  · exact cellBytes_le (.natural n)

/-- An allocation for a tagged result is a no-op. A fresh heap result
uses exactly its canonical extent and leaves a valid frontier. -/
theorem fresh_extent {s t : MemoryState} {n : Nat} {a : Word32} (valid : s.FrontierInvariant)
    (ok : allocateNatural s n = .ok (t, a)) :
    t.FrontierInvariant ∧ t.heapCursor = s.heapCursor + naturalAllocationBytes n := by
  by_cases small : n ≤ Impure.maxTaggedPayload
  · have fits : (UInt64.ofNat n).toNat ≤ maxImmediatePayload := by
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt small (by decide))]
      exact small
    rw [allocateNatural, ite_eq_left small, encodeTagged_immediate _ _ fits] at ok
    cases ok
    rw [naturalAllocationBytes, ite_eq_left small]
    exact ⟨valid, rfl⟩
  · have big := Nat.lt_of_not_ge small
    obtain ⟨_, _, _, alloc, _, cursor⟩ := allocateNatural_heap_decompose s t n a big ok
    refine ⟨(allocateNatural_heap_objectRel s t n a valid big ok).1, ?_⟩
    rw [cursor, MemoryState.allocateObject_extent alloc, valid.allocateObject_address alloc,
      naturalAllocationBytes, ite_eq_right small]

/-- The existing exact-size reuse policy never needs more frontier bytes
than the corresponding fresh allocation, even with no size match. -/
theorem allocate_in_bound {s : MemoryState} (valid : s.FrontierInvariant)
    (n : Nat) (blocks : ReleasedBlockIndex) (room : s.AddressSpaceBudget (naturalAllocationBytes n)) :
    ∃ (t : MemoryState) (rest : ReleasedBlockIndex) (a : Word32),
      allocateIn (fun m => allocateNatural m n) blocks s = .ok (t, rest, a) ∧
      (t.heapCursor = s.heapCursor ∨ t.heapCursor = s.heapCursor + naturalAllocationBytes n) := by
  obtain ⟨t, a, ran, _⟩ := valid.allocateNatural_eq_ok_of_budget n room (Nat.le_refl _)
  have extent := (fresh_extent valid ran).2
  unfold allocateIn
  dsimp only
  rw [ran]
  split
  · exact ⟨_, _, _, rfl, .inr extent⟩
  · split
    · exact ⟨_, _, _, rfl, .inr extent⟩
    · exact ⟨_, _, _, rfl, .inl rfl⟩

/-- The shorter division paths request only the answer. Sufficient source
charge therefore covers either operation under the actual reuse policy. -/
theorem short_division {x y : Nat} (hxy : y ≤ x) (hy : 2^64 ≤ y)
    (short : x.log2 - y.log2 < 32) (quotient : Bool) {s : MemoryState}
    (valid : s.FrontierInvariant) (blocks : ReleasedBlockIndex)
    (room : s.AddressSpaceBudget (charge (if quotient then x / y else x % y))) :
    let n := if quotient then x / y else x % y
    NatShortDivision.run quotient x y = some (n, naturalAllocationBytes n) ∧
    ∃ (t : MemoryState) (rest : ReleasedBlockIndex) (a : Word32),
      allocateIn (fun m => allocateNatural m n) blocks s = .ok (t, rest, a) ∧
      t.heapCursor ≤ s.heapCursor + charge n := by
  intro n
  have cost := result_le_charge n
  obtain ⟨t, rest, a, ok, extent⟩ := allocate_in_bound valid n blocks (room.weaken cost)
  refine ⟨?_, t, rest, a, ok, by omega⟩
  have fit := NatShortDivision.exact_result hxy hy short
  cases quotient
  · exact fit.2
  · exact fit.1

private theorem member_cost {xs : List (Spec.HeapObject .bits32)} {o} (mem : o ∈ xs) :
    objectBytes o ≤ (xs.map objectBytes).sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

/-- Distinct values came from distinct cells. Count each of them once,
irrespective of any additional references or dead cells. -/
private theorem pair_cost {xs : List (Spec.HeapObject .bits32)} {u v} (ne : u ≠ v)
    (a : u ∈ xs) (b : v ∈ xs) :
    objectBytes u + objectBytes v ≤ (xs.map objectBytes).sum := by
  induction xs with
  | nil => contradiction
  | cons o xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp a with rfl | left <;> rcases List.mem_cons.mp b with rfl | right
    · contradiction
    · exact Nat.add_le_add_left (member_cost right) _
    · rw [Nat.add_comm]
      exact Nat.add_le_add_left (member_cost left) _
    · exact Nat.le_trans (ih left right) (Nat.le_add_left _ _)

/-- A wide divisor needs one temporary limb per input limb. The current
fallback also needs an object header. This bound uses only the input heap
and the fact that the fallback skipped the short-quotient path. -/
theorem wide_division {x y : Nat} {h : Spec.Heap .bits32}
    (left : .natural x ∈ h.toList.map (·.object)) (right : .natural y ∈ h.toList.map (·.object))
    (wide : 32 ≤ x.log2 - y.log2) (small : heapBytes h ≤ floorBytes) :
    payloadBytes (.natural y) ≤ 524240 ∧ cellBytes (.natural y) ≤ 524272 := by
  have ne : x ≠ y := by intro eq; rw [eq] at wide; omega
  have both := pair_cost (by simp [ne]) left right
  unfold heapBytes at small
  rw [← Array.foldl_toList, foldl_bytes, Nat.zero_add] at small
  rw [List.map_map] at both
  have limit := Nat.le_trans both small
  simp only [objectBytes, floorBytes, headerBytes] at limit
  have limbs := limbs_bytes y
  change 8 * (naturalLimbs y).length ≤ _ ∧
    align8 (headerBytes + naturalLimbBytes * (naturalLimbs y).length) ≤ _
  rw [align8_limbs]
  unfold headerBytes naturalLimbBytes
  omega

/-- A scoped remainder buffer after the output cannot overlap the result.
The extra margin is explicit, so the lemma does not silently strengthen
the public headroom certificate. -/
theorem wide_workspace {x y : Nat} {h : Spec.Heap .bits32}
    (left : .natural x ∈ h.toList.map (·.object)) (right : .natural y ∈ h.toList.map (·.object))
    (wide : 32 ≤ x.log2 - y.log2) (small : heapBytes h ≤ floorBytes)
    {s : MemoryState} (valid : s.FrontierInvariant) (result : Nat)
    (room : s.AddressSpaceBudget (charge result + 524240)) :
    ∃ (t : MemoryState) (a : Word32),
      allocateNatural s result = .ok (t, a) ∧ t.FrontierInvariant ∧
      t.AddressSpaceBudget (payloadBytes (.natural y)) ∧
      ∀ w : NatWorkspace t (payloadBytes (.natural y)),
        w.close.heapCursor = s.heapCursor + naturalAllocationBytes result ∧
        w.close.released = t.released ∧ w.close.FrontierInvariant := by
  have cost := result_le_charge result
  have scratch := (wide_division left right wide small).1
  obtain ⟨t, a, ok, remaining⟩ := valid.allocateNatural_eq_ok_of_budget result room (by omega)
  obtain ⟨next, cursor⟩ := fresh_extent valid ok
  exact ⟨t, a, ok, next, remaining.weaken (by omega), fun w => ⟨cursor, rfl, w.close_valid next⟩⟩

end Fir.Compiler.NatAllocation
