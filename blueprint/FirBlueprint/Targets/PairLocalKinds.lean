import FirBlueprint.Targets.PairProgram
import Fir.Wasm.Lower

open Lean
open Lean.Compiler
open Fir.LeanIR.InterpreterExamples
open Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

private theorem collectLocalKindInsertions_rcPrefix
    (x : FVarId) (steps : List (Bool × Nat)) (tail : LCNF.Code .impure) :
    collectLocalKindInsertions (rcPrefix x steps tail) =
      collectLocalKindInsertions tail := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change collectLocalKindInsertions
            (.inc x count true false (rcPrefix x rest tail)) =
            collectLocalKindInsertions tail
          rw [collectLocalKindInsertions]
          exact ih
      | false =>
          change collectLocalKindInsertions
            (.dec x count true false none (rcPrefix x rest tail)) =
            collectLocalKindInsertions tail
          rw [collectLocalKindInsertions]
          exact ih

private theorem collectEffectiveLocalKindUpdates_rcPrefix
    (prog : Fir.LeanIR.ImpureProgram) (x : FVarId)
    (steps : List (Bool × Nat)) (tail : LCNF.Code .impure) :
    collectEffectiveLocalKindUpdates prog (rcPrefix x steps tail) =
      collectEffectiveLocalKindUpdates prog tail := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change collectEffectiveLocalKindUpdates prog
            (.inc x count true false (rcPrefix x rest tail)) =
            collectEffectiveLocalKindUpdates prog tail
          rw [collectEffectiveLocalKindUpdates]
          exact ih
      | false =>
          change collectEffectiveLocalKindUpdates prog
            (.dec x count true false none (rcPrefix x rest tail)) =
            collectEffectiveLocalKindUpdates prog tail
          rw [collectEffectiveLocalKindUpdates]
          exact ih

/-- Production local collection for the caller body yields the exact reverse of
`(entryRow steps).locals`, matching the pre-reversal row consumed by
`lowerDeclWithClosureCandidates`. -/
theorem collectLocals_body (steps : List (Bool × Nat)) :
    collectLocals [] (body steps) = .ok (entryRow steps).locals.toList.reverse := by
  unfold collectLocals body
  rw [collectLocalKindInsertions]
  rw [collectLocalKindInsertions_rcPrefix]
  rw [collectLocalKindInsertions, collectLocalKindInsertions]
  rfl

/-- Production named-call local refinement preserves the collected caller local
row for arbitrary `first` and `steps`, yielding the exact reverse of
`(entryRow steps).locals` required by `lowerDeclWithClosureCandidates`. -/
theorem refineNamedCallLocalKinds_body
    (first : Bool) (steps : List (Bool × Nat)) :
    refineNamedCallLocalKinds (program first steps)
        (entryRow steps).locals.toList.reverse (body steps) =
      .ok (entryRow steps).locals.toList.reverse := by
  unfold refineNamedCallLocalKinds body
  rw [collectEffectiveLocalKindUpdates]
  rw [collectEffectiveLocalKindUpdates_rcPrefix]
  rw [collectEffectiveLocalKindUpdates, collectEffectiveLocalKindUpdates]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
