import FirBlueprint.Targets.CapturedAffineBatch

/-! Address exhaustion and failure to represent the limb count are distinct
at the input boundary. Check the header field before reserving memory. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment FirBlueprint.Targets.NatFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

open NaturalHost

variable {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
  {a b n count : Nat}

private theorem wide {n : Nat} (overflow : UInt32.size ≤ (naturalLimbs n).length) :
    maxTaggedPayload < n ∧ wordModulus < naturalAllocationBytes n := by
  have large : maxTaggedPayload < n := by
    by_contra small
    have := (width_bound (a := n) (width := 1) (by decide)).mpr
      (Nat.lt_of_le_of_lt (Nat.le_of_not_gt small) (by decide))
    change 4294967296 ≤ _ at overflow
    omega
  have huge := (show maxImmediatePayload ≤ maxTaggedPayload by decide).trans_lt large
  rw [price_eq, ite_eq_right (Nat.not_le.mpr huge), wordModulus]
  change 4294967296 ≤ _ at overflow
  exact ⟨large, by omega⟩

private theorem failedRequest_header (cursor n count : Nat) :
    NatAddRun.failedRequest {heapCursor := cursor} n = .headerValueOverflow "natural limb count" count ↔
      UInt32.size ≤ (naturalLimbs n).length ∧ count = (naturalLimbs n).length := by
  by_cases huge : UInt32.size ≤ (naturalLimbs n).length
  · have := (wide huge).1
    simp [NatAddRun.failedRequest, Nat.not_le.mpr this, Nat.not_lt.mpr huge, huge, eq_comm]
  · simp [NatAddRun.failedRequest, Nat.lt_of_not_ge huge, huge]

/-- An oversized second count is observable only if the first input
actually fits. The first allocation error has priority. -/
theorem marshalAt_header (state : Ready rt w st) :
    marshalAt st a b = .error (.target (.headerValueOverflow "natural limb count" count)) ↔
      (UInt32.size ≤ (naturalLimbs a).length ∧ count = (naturalLimbs a).length) ∨
      (st.host.runtime.heap.heapCursor + naturalAllocationBytes a ≤ wordModulus ∧
        UInt32.size ≤ (naturalLimbs b).length ∧ count = (naturalLimbs b).length) := by
  by_cases room : st.host.runtime.heap.heapCursor + inputBytes a b ≤ wordModulus
  · obtain ⟨_, _, _, _, _, _, _, ok, _⟩ := marshalAt_ok state room
    rw [ok]
    unfold inputBytes at room
    constructor
    · intro h; contradiction
    · rintro (⟨large, _⟩ | ⟨_, large, _⟩) <;> have := (wide large).2 <;> omega
  · rw [marshalAt_error state (Nat.lt_of_not_ge room), inputError]
    dsimp only
    split
    · rename_i short
      simp only [Except.error.injEq, ConcreteError.target.injEq, failedRequest_header,
        Nat.not_le.mpr short, false_and, or_false]
    · rename_i fits
      have small : ¬UInt32.size ≤ (naturalLimbs a).length := fun h =>
        fits (Nat.lt_of_lt_of_le (wide h).2 (Nat.le_add_left ..))
      simp only [Except.error.injEq, ConcreteError.target.injEq, failedRequest_header, small,
        Nat.le_of_not_gt fits, true_and, false_and, false_or]

private theorem failedRequest_address (cursor n requested : Nat) :
    NatAddRun.failedRequest {heapCursor := cursor} n = .addressSpaceExhausted requested ↔
      (naturalLimbs n).length < UInt32.size ∧ requested = cursor + naturalAllocationBytes n := by
  by_cases huge : UInt32.size ≤ (naturalLimbs n).length
  · have := (wide huge).1
    simp [NatAddRun.failedRequest, Nat.not_le.mpr this, Nat.not_lt.mpr huge]
  · simp [NatAddRun.failedRequest, Nat.lt_of_not_ge huge, eq_comm]

theorem marshalAt_address (state : Ready rt w st) (requested : Nat) :
    marshalAt st a b = .error (.target (.addressSpaceExhausted requested)) ↔
      let mid := st.host.runtime.heap.heapCursor + naturalAllocationBytes a
      (wordModulus < mid ∧ (naturalLimbs a).length < UInt32.size ∧ requested = mid) ∨
      (mid ≤ wordModulus ∧ wordModulus < mid + naturalAllocationBytes b ∧
        (naturalLimbs b).length < UInt32.size ∧ requested = mid + naturalAllocationBytes b) := by
  dsimp only
  by_cases room : st.host.runtime.heap.heapCursor + inputBytes a b ≤ wordModulus
  · obtain ⟨_, _, _, _, _, _, _, ok, _⟩ := marshalAt_ok state room
    unfold inputBytes at room
    rw [ok]
    constructor
    · intro h; contradiction
    · rintro (⟨_, _⟩ | ⟨_, _, _⟩) <;> omega
  · rw [marshalAt_error state (Nat.lt_of_not_ge room), inputError]
    unfold inputBytes at room
    dsimp only
    split
    · rename_i short
      simp only [Except.error.injEq, ConcreteError.target.injEq, failedRequest_address, short,
        Nat.not_le.mpr short, false_and, or_false, true_and]
    · rename_i fits
      rw [← Nat.add_assoc] at room
      simp only [Except.error.injEq, ConcreteError.target.injEq, failedRequest_address, fits,
        Nat.le_of_not_gt fits, Nat.lt_of_not_ge room, false_and, false_or, true_and]


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
