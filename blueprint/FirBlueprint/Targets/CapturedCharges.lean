import FirBlueprint.Targets.CapturedRealAlgorithms

/-! When do the captured algorithms need any allocation space?
A finite list encoding visits distinct locations even though the encoding
only assumes observations of the tag and fields at each recursive call. -/

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure
open private FirBlueprint.Targets.CoreFragment.Examples.findCellListed
  from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.CapturedRealAlgorithms

theorem naturalBytes_zero_iff (n : Nat) :
    naturalAllocationBytes n = 0 ↔ n ≤ maxImmediatePayload := by
  have limits : maxImmediatePayload ≤ maxTaggedPayload := by decide
  unfold naturalAllocationBytes
  split
  · split
    · simp_all
    · rename_i large
      exact iff_of_false (by decide +kernel) large
  · have positive := align8_ge (headerBytes + target.semanticSlotBytes * (naturalLimbs n).length)
    have header : 0 < headerBytes := by decide
    omega

/-- All three partial results are bounded by the final one. -/
theorem affineBytes_zero_iff (a b : Nat) :
    affineBytes a b = 0 ↔ (a + b) + (a + 1) ≤ maxImmediatePayload := by
  simp only [affineBytes, Nat.add_eq_zero_iff, naturalBytes_zero_iff]
  have : 1 ≤ maxImmediatePayload := by decide
  omega

theorem lengthBytes_zero_iff (xs : List Nat) :
    lengthBytes xs = 0 ↔ xs.length ≤ maxImmediatePayload := by
  induction xs with
  | nil => simp [lengthBytes, naturalBytes_zero_iff]
  | cons x xs ih =>
    simp only [lengthBytes, Nat.add_eq_zero_iff, naturalBytes_zero_iff, ih, List.length_cons]
    have : 1 ≤ maxImmediatePayload := by decide
    omega

theorem sumBytes_zero_iff (xs : List Nat) :
    sumBytes xs = 0 ↔ xs.sum ≤ maxImmediatePayload := by
  induction xs with
  | nil => simp [sumBytes, naturalBytes_zero_iff]
  | cons x xs ih =>
    simp only [sumBytes, Nat.add_eq_zero_iff, naturalBytes_zero_iff, ih, List.sum_cons]
    omega

variable {runtime : RuntimeState} {input : Value} {xs ys : List Nat}

theorem EncodedNatList.length_unique (a : EncodedNatList runtime input xs)
    (b : EncodedNatList runtime input ys) : xs.length = ys.length := by
  induction a generalizing ys with
  | nil =>
    cases b with
    | nil => rfl
    | cons tag => contradiction
  | cons tag _ tail _ _ ih =>
    cases b with
    | nil => contradiction
    | cons _ _ tail' _ rest =>
      cases Except.ok.inj (tail.symm.trans tail')
      exact congrArg Nat.succ (ih rest)

private theorem projectedLocation {field : Value}
    (read : getObjectField runtime input 1 = .ok field) :
    ∃ location, input = .object (.heap location) ∧ location ∈ runtime.heap.map Prod.fst := by
  cases input <;> try contradiction
  case object ref =>
    cases ref with
    | tagged => contradiction
    | heap location =>
      refine ⟨location, rfl, ?_⟩
      cases found : findCell? runtime.heap location with
      | none =>
        simp [getObjectField, getConstructor, getLiveCell, found, Bind.bind, Except.bind] at read
      | some cell => exact FirBlueprint.Targets.CoreFragment.Examples.findCellListed found

private theorem spine (encoded : EncodedNatList runtime input xs) :
    ∃ path : List Location, path.length = xs.length ∧ path.Nodup ∧
      path ⊆ runtime.heap.map Prod.fst ∧
      ∀ loc ∈ path, ∃ tail, EncodedNatList runtime (.object (.heap loc)) tail ∧ tail.length ≤ xs.length := by
  induction encoded with
  | nil => exact ⟨[], rfl, .nil, by simp, by simp⟩
  | @cons input headValue tailValue n ns tag head tail natural rest ih =>
    obtain ⟨loc, rfl, listed⟩ := projectedLocation tail
    have current := EncodedNatList.cons tag head tail natural rest
    obtain ⟨path, len, unique, subset, suffix⟩ := ih
    have fresh : loc ∉ path := by
      intro member
      obtain ⟨ys, repeated, short⟩ := suffix loc member
      have same := current.length_unique repeated
      rw [List.length_cons] at same
      omega
    refine ⟨loc :: path, by simp [len], List.nodup_cons.mpr ⟨fresh, unique⟩,
      List.cons_subset.mpr ⟨listed, subset⟩, ?_⟩
    intro l mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, current, Nat.le_refl _⟩
    obtain ⟨ys, represented, short⟩ := suffix l later
    exact ⟨ys, represented, Nat.le.step short⟩

theorem EncodedNatList.length_le_heap (encoded : EncodedNatList runtime input xs) :
    xs.length ≤ runtime.heap.length := by
  obtain ⟨path, len, unique, subset, _⟩ := spine encoded
  simpa only [len, List.length_map] using unique.length_le_of_subset subset

/-- A related Wasm32 heap always bounds the captured length computation
by the immediate range, regardless of the natural values in the list. -/
theorem EncodedNatList.lengthBytes_zero {heap : MemoryState} {w : RefinementWitness}
    (encoded : EncodedNatList runtime input xs)
    (related : LiveHeapRel heap w runtime) (space : heap.heapCursor ≤ wordModulus) :
    lengthBytes xs = 0 := by
  have occupied := related.releaseFuelBound
  have bound := encoded.length_le_heap
  change runtime.heap.length * 32 ≤ heap.heapCursor at occupied
  change heap.heapCursor ≤ 4294967296 at space
  rw [lengthBytes_zero_iff]
  change xs.length ≤ 2147483647
  omega

end FirBlueprint.Targets.CapturedRealAlgorithms
