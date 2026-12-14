import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteStructuredValidation

/-! Purely static inversion of `ConcreteStructuredAlignedValidationState` across
the initial `capture` binding and the `rcPrefix` schedule of `PairProgram`,
requiring no admission or execution premises. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples
open Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem alignedValidation_of_rcPrefix
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context} {kind : AbiKind}
    {v : FVarId} {pre : List (Bool × Nat)} {tail : LCNF.Code .impure}
    (aligned : ConcreteStructuredAlignedValidationState program ctx kind (rcPrefix v pre tail)) :
    ConcreteStructuredAlignedValidationState program ctx kind tail := by
  induction pre with
  | nil => exact aligned
  | cons step rest ih =>
      rcases step with ⟨isInc, amount⟩
      cases isInc with
      | true => exact ih aligned.incContinuation
      | false => exact ih aligned.decContinuation

variable (q : Invocation)

/-- Advancing residual aligned validation past the initial `capture` `let`
binding requires only the aligned state on `body q.steps` itself: local
alignment at the head matches the validator's effective `let` kind. -/
theorem capture_continuation_aligned
    {ctx : Fir.Wasm.Context} {kind : AbiKind}
    (aligned : ConcreteStructuredAlignedValidationState q.source ctx kind (body q.steps)) :
    ConcreteStructuredAlignedValidationState q.source ctx kind
      (rcPrefix c q.steps (.let applyPair (.return r))) := by
  have hLet :
      ConcreteStructuredAlignedValidationState q.source ctx kind
        (.let capture (rcPrefix c q.steps (.let applyPair (.return r)))) := aligned
  obtain ⟨_, _, _, _, next⟩ :=
    hLet.letContinuation fun hSupported =>
      hLet.residualLocalAlignment.letHead
        (supportedLetDeclKind?_effectiveLetValueKind hSupported)
  exact next

/-- Residual aligned validation on the full reference-count prefix descends to
any suffix `rest` after splitting `pre ++ rest = q.steps`. -/
theorem rcSuffix_aligned
    {ctx : Fir.Wasm.Context} {kind : AbiKind}
    {pre rest : List (Bool × Nat)}
    (split : pre ++ rest = q.steps)
    (aligned : ConcreteStructuredAlignedValidationState q.source ctx kind
      (rcPrefix c q.steps (.let applyPair (.return r)))) :
    ConcreteStructuredAlignedValidationState q.source ctx kind
      (rcPrefix c rest (.let applyPair (.return r))) := by
  rw [← split, rcPrefix_append] at aligned
  exact alignedValidation_of_rcPrefix aligned

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
