import FirBlueprint.Targets.CapturedRealAlgorithms

/-! When do the captured algorithms need any allocation space?
A finite list encoding visits distinct locations even though the encoding
only assumes observations of the tag and fields at each recursive call. -/

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure
open private FirBlueprint.Targets.CoreFragment.Examples.findCellListed
  from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.CapturedRealAlgorithms

/-- A source tag either fits directly or occupies one promoted object. -/
theorem naturalBytes_of_tagged {n : Nat} (tagged : n ≤ maxTaggedPayload) :
    naturalAllocationBytes n = if maxImmediatePayload < n then 40 else 0 := by
  rw [naturalAllocationBytes, ite_eq_left tagged]
  split
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]
    decide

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

theorem spineBytes_zero_iff (n : Nat) :
    spineBytes n = 0 ↔ n ≤ maxImmediatePayload := by
  induction n with
  | zero => simp [spineBytes, naturalBytes_zero_iff]
  | succ n ih =>
    simp only [spineBytes, Nat.add_eq_zero_iff, naturalBytes_zero_iff, ih]
    have : 1 ≤ maxImmediatePayload := by decide
    omega

theorem lengthBytes_zero_iff (xs : List Nat) :
    lengthBytes xs = 0 ↔ xs.length ≤ maxImmediatePayload := by
  rw [lengthBytes_eq, spineBytes_zero_iff]

theorem sumBytes_zero_iff (xs : List Nat) :
    sumBytes xs = 0 ↔ xs.sum ≤ maxImmediatePayload := by
  induction xs with
  | nil => simp [sumBytes, naturalBytes_zero_iff]
  | cons x xs ih =>
    simp only [sumBytes, Nat.add_eq_zero_iff, naturalBytes_zero_iff, ih, List.sum_cons]
    omega

variable {runtime : RuntimeState} {input : Value} {xs ys : List Nat}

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

namespace LengthSpine

variable {s : RuntimeState} {input : Value} {n m : Nat}

theorem unique (first : LengthSpine s input n) (second : LengthSpine s input m) : n = m := by
  induction first generalizing m with
  | nil tag =>
    cases second with
    | nil => rfl
    | cons h => rw [tag] at h; cases h
  | cons tag tail _ ih =>
    cases second with
    | nil h => rw [tag] at h; cases h
    | cons _ read rest =>
      cases Except.ok.inj (tail.symm.trans read)
      exact congrArg Nat.succ (ih rest)

private theorem path (spine : LengthSpine s input n) :
    ∃ locs : List Location, locs.length = n ∧ locs.Nodup ∧ locs ⊆ s.heap.map Prod.fst ∧
      ∀ l ∈ locs, ∃ k, LengthSpine s (.object (.heap l)) k ∧ k ≤ n := by
  induction spine with
  | nil => exact ⟨[], rfl, .nil, by simp, by simp⟩
  | cons tag tail rest ih =>
    obtain ⟨l, rfl, listed⟩ := projectedLocation tail
    obtain ⟨locs, len, distinct, sub, suffix⟩ := ih
    have current := LengthSpine.cons tag tail rest
    have fresh : l ∉ locs := by
      intro mem
      obtain ⟨_, repeated, shorter⟩ := suffix l mem
      have := current.unique repeated
      omega
    refine ⟨l :: locs, by simp [len], List.nodup_cons.mpr ⟨fresh, distinct⟩,
      List.cons_subset.mpr ⟨listed, sub⟩, ?_⟩
    intro addr mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, current, Nat.le_refl _⟩
    obtain ⟨k, st, le⟩ := suffix addr later
    exact ⟨k, st, Nat.le.step le⟩

theorem le_heap (spine : LengthSpine s input n) : n ≤ s.heap.length := by
  obtain ⟨locs, len, distinct, sub, _⟩ := spine.path
  simpa only [len, List.length_map] using distinct.length_le_of_subset sub

theorem free {heap : MemoryState} {w : RefinementWitness} (spine : LengthSpine s input n)
    (related : LiveHeapRel heap w s) (space : heap.heapCursor ≤ wordModulus) :
    spineBytes n = 0 := by
  have occupied := related.releaseFuelBound
  have bound := spine.le_heap
  change s.heap.length * 32 ≤ heap.heapCursor at occupied
  change heap.heapCursor ≤ 4294967296 at space
  rw [spineBytes_zero_iff]
  change n ≤ 2147483647
  omega

end LengthSpine

theorem EncodedNatList.length_unique (a : EncodedNatList runtime input xs)
    (b : EncodedNatList runtime input ys) : xs.length = ys.length :=
  a.toSpine.unique b.toSpine

theorem EncodedNatList.length_le_heap (encoded : EncodedNatList runtime input xs) :
    xs.length ≤ runtime.heap.length := encoded.toSpine.le_heap

/-- A related Wasm32 heap always bounds the captured length computation
by the immediate range, regardless of the natural values in the list. -/
theorem EncodedNatList.lengthBytes_zero {heap : MemoryState} {w : RefinementWitness}
    (encoded : EncodedNatList runtime input xs)
    (related : LiveHeapRel heap w runtime) (space : heap.heapCursor ≤ wordModulus) :
    lengthBytes xs = 0 := by
  rw [lengthBytes_eq]
  exact encoded.toSpine.free related space

end FirBlueprint.Targets.CapturedRealAlgorithms
