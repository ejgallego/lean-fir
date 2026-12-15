import FirBlueprint.Targets.InputPromotion
import Batteries.Tactic.OpenPrivate

open Fir.Wasm.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

open private encodeTagged_promoted_of_capacity from FirBlueprint.Targets.InputPromotion

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Encoding a tagged payload consumes zero heap bytes when it fits in an
immediate word and `align8 (headerBytes + 8)` bytes when promoted, preserving
the remaining address-space reserve and identifying the resulting word. -/
theorem encode_total_cost
    (state : MemoryState) (payload : UInt64) (reserve : Nat)
    (valid : state.FrontierInvariant)
    (budget : state.AddressSpaceBudget
      ((if payload.toNat ≤ maxImmediatePayload then 0 else align8 (headerBytes + 8)) + reserve)) :
    ∃ heap word,
      encodeTagged state payload = .ok (heap, word) ∧
      heap.heapCursor = state.heapCursor +
        (if payload.toNat ≤ maxImmediatePayload then 0 else align8 (headerBytes + 8)) ∧
      heap.AddressSpaceBudget reserve ∧
      (∀ h : payload.toNat ≤ maxImmediatePayload,
        word = Word32.encodeImmediate payload.toNat h ∧ heap = state) ∧
      (maxImmediatePayload < payload.toNat → word.value = state.heapCursor) := by
  by_cases fits : payload.toNat ≤ maxImmediatePayload
  · refine ⟨state, Word32.encodeImmediate payload.toNat fits,
      encodeTagged_immediate state payload fits, ?_, ?_, ?_, ?_⟩
    · simp [fits]
    · simpa [fits] using budget
    · intro _
      exact ⟨rfl, rfl⟩
    · intro tooLarge
      exact False.elim (Nat.not_le.mpr tooLarge fits)
  · have tooLarge : maxImmediatePayload < payload.toNat := Nat.lt_of_not_ge fits
    have budget' : state.AddressSpaceBudget (align8 (headerBytes + 8) + reserve) := by
      simpa [fits] using budget
    obtain ⟨heap, word, encoded, addrEq, cursorEq, remBudget⟩ :=
      encodeTagged_promoted_of_capacity state payload (align8 (headerBytes + 8) + reserve)
        valid tooLarge budget' (Nat.le_add_right _ _)
    refine ⟨heap, word, encoded, ?_, ?_, ?_, ?_⟩
    · simpa [fits] using cursorEq
    · simpa [Nat.add_sub_cancel_left] using remBudget
    · intro h
      exact False.elim (fits h)
    · intro _
      exact addrEq

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
