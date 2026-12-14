import Fir.Wasm.WellFormed

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean
open Lean.Compiler
open Fir.Wasm

/-- Wrap an impure LCNF continuation with a finite prefix of `inc`/`dec`
reference-count operations on `x`. -/
def rcPrefix (x : FVarId) (steps : List (Bool × Nat)) (k : LCNF.Code .impure) :
    LCNF.Code .impure :=
  steps.foldr
    (fun step rest =>
      if step.1 then
        .inc x step.2 true false rest
      else
        .dec x step.2 true false none rest)
    k

/-- `closureFlowSafeCode` is invariant under prepending an `rcPrefix`. -/
theorem rcFlow_eq (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes)
    (x : FVarId) (steps : List (Bool × Nat)) (tail : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (rcPrefix x steps tail) =
      closureFlowSafeCode program shapes tail := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change closureFlowSafeCode program shapes
            (.inc x count true false (rcPrefix x rest tail)) =
            closureFlowSafeCode program shapes tail
          rw [closureFlowSafeCode]
          exact ih
      | false =>
          change closureFlowSafeCode program shapes
            (.dec x count true false none (rcPrefix x rest tail)) =
            closureFlowSafeCode program shapes tail
          rw [closureFlowSafeCode]
          exact ih

/-- `closureFlowSafeCode` holds on `rcPrefix x steps tail` iff it holds on `tail`. -/
theorem rcFlow_iff (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes)
    (x : FVarId) (steps : List (Bool × Nat)) (tail : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (rcPrefix x steps tail) = true ↔
      closureFlowSafeCode program shapes tail = true := by
  rw [rcFlow_eq]

/-- Appending RC step lists composes `rcPrefix`. -/
theorem rcPrefix_append (x : FVarId) (steps₁ steps₂ : List (Bool × Nat))
    (tail : LCNF.Code .impure) :
    rcPrefix x (steps₁ ++ steps₂) tail =
      rcPrefix x steps₁ (rcPrefix x steps₂ tail) := by
  simp [rcPrefix, List.foldr_append]

/-- Wrapping a tail with `rcPrefix` never decreases `sizeOf`. -/
theorem sizeOf_le_rcPrefix (x : FVarId) (steps : List (Bool × Nat))
    (tail : LCNF.Code .impure) :
    sizeOf tail ≤ sizeOf (rcPrefix x steps tail) := by
  induction steps with
  | nil =>
      simp [rcPrefix]
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change sizeOf tail ≤
            sizeOf (LCNF.Code.inc x count true false (rcPrefix x rest tail))
          simp only [LCNF.Code.inc.sizeOf_spec]
          omega
      | false =>
          change sizeOf tail ≤
            sizeOf (LCNF.Code.dec x count true false none (rcPrefix x rest tail))
          simp only [LCNF.Code.dec.sizeOf_spec]
          omega

/-- Wrapping a tail with a non-empty `rcPrefix` strictly increases `sizeOf`. -/
theorem sizeOf_lt_rcPrefix (x : FVarId) (steps : List (Bool × Nat))
    (tail : LCNF.Code .impure) (hne : steps ≠ []) :
    sizeOf tail < sizeOf (rcPrefix x steps tail) := by
  cases steps with
  | nil => exact absurd rfl hne
  | cons step rest =>
      have hle := sizeOf_le_rcPrefix x rest tail
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change sizeOf tail <
            sizeOf (LCNF.Code.inc x count true false (rcPrefix x rest tail))
          simp only [LCNF.Code.inc.sizeOf_spec]
          omega
      | false =>
          change sizeOf tail <
            sizeOf (LCNF.Code.dec x count true false none (rcPrefix x rest tail))
          simp only [LCNF.Code.dec.sizeOf_spec]
          omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
