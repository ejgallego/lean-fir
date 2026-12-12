import FirBlueprint.Targets.SignedProvider
import FirBlueprint.Targets.NatAddSpace

/-! Exact physical charge and allocator failure for signed results. -/

open private FirBlueprint.Targets.NatAddRun.cursorAt FirBlueprint.Targets.NatAddRun.full
  from FirBlueprint.Targets.NatAddSpace

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.Signed

variable {rt : RuntimeState} {req : ExternalRequest} {res : ExternalResponse}
  {val : Value} {z : Int} {n : Nat} {payload : UInt64}


variable {heap after : MemoryState} {word : Word32}

theorem price (z : Int) :
    bytes z = if 0 ≤ z ∧ z ≤ 2147483647 then 0
      else if -2147483648 ≤ z ∧ z < 0 then 40 else integerAllocationBytes z := by
  unfold bytes
  cases h : tag? z with
  | none =>
    have := none_iff.mp h
    unfold small at this
    split_ifs <;> first | rfl | omega
  | some n =>
    have valid := (payloadBound h).1
    obtain ⟨le, rfl⟩ := tag_iff.mp h
    by_cases pos : n < 2147483648
    · have lo : n ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
      simp only [naturalAllocationBytes, valid, lo, signed, pos, ↓reduceIte]
      rw [show Int.ofNat n = (n : Int) from rfl,
        ite_eq_left (show 0 ≤ (n : Int) ∧ (n : Int) ≤ 2147483647 by omega)]
    · have hi : ¬ n ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
      simp only [naturalAllocationBytes, valid, hi, signed, pos, ↓reduceIte]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rfl

theorem cursor (frontier : heap.FrontierInvariant)
    (made : allocate heap z = .ok (after, word)) :
    after.heapCursor = heap.heapCursor + bytes z := by
  unfold allocate at made
  unfold bytes
  cases h : tag? z with
  | some n => rw [h] at made; exact NatAddRun.cursor (n := n) frontier made
  | none =>
    rw [h] at made
    obtain ⟨_, _, _, allocated, _, eq⟩ := allocateInteger_decompose heap after z word made
    rw [eq]
    exact FirBlueprint.Targets.NatAddRun.cursorAt frontier allocated

def failed (heap : MemoryState) (z : Int) : MemoryError :=
  match tag? z with
  | some n => NatAddRun.failedRequest heap n
  | none =>
    let count := (naturalLimbs (integerMagnitude z)).length
    if count < UInt32.size then .addressSpaceExhausted (heap.heapCursor + integerAllocationBytes z)
    else .headerValueOverflow "integer limb count" count

theorem exhausted (frontier : heap.FrontierInvariant)
    (ok : heap.AddressSpaceBudget 0) (short : ¬heap.AddressSpaceBudget (bytes z)) :
    allocate heap z = .error (.target (failed heap z)) := by
  unfold allocate failed
  unfold bytes at short
  cases h : tag? z with
  | some n =>
    rw [h] at short
    exact NatAddRun.exhausted (n := n) frontier ok short
  | none =>
    rw [h] at short
    have overflow : wordModulus < heap.heapCursor + integerAllocationBytes z :=
      Nat.lt_of_not_ge (fun h => short ⟨ok.1, h⟩)
    have err := FirBlueprint.Targets.NatAddRun.full frontier
      (target.semanticSlotBytes * (naturalLimbs (integerMagnitude z)).length)
      overflow .integer false integerSignMagnitudeMarker
    by_cases count : (naturalLimbs (integerMagnitude z)).length < UInt32.size
    · simp [allocateInteger, uint32Field, count, err, liftMemory, ConcreteError.ofMemory,
        Bind.bind, Except.bind, integerAllocationBytes]
    · simp [allocateInteger, uint32Field, count, Bind.bind, Except.bind]

end FirBlueprint.Targets.Signed
