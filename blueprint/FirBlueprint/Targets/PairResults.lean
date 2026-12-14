import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.PipelineDirect

/-!
Unconditional effective-result equations for the two declarations in
`PairProgram`: `project first` (for any `first : Bool`) and `entry steps`
(for any RC schedule `steps : List (Bool × Nat)`).
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

open private declaredParameterKinds? straightLineResultKind? from Fir.Wasm.Lower

private theorem straightLineResultKind?_rcPrefix
    (locals : LocalKinds) (v : FVarId) (steps : List (Bool × Nat)) (tail : LCNF.Code .impure) :
    straightLineResultKind? locals (rcPrefix v steps tail) =
      straightLineResultKind? locals tail := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change straightLineResultKind? locals
            (.inc v count true false (rcPrefix v rest tail)) =
            straightLineResultKind? locals tail
          rw [straightLineResultKind?]
          exact ih
      | false =>
          change straightLineResultKind? locals
            (.dec v count true false none (rcPrefix v rest tail)) =
            straightLineResultKind? locals tail
          rw [straightLineResultKind?]
          exact ih

private theorem straightLineResultKind?_body
    (locals : LocalKinds) (steps : List (Bool × Nat)) :
    straightLineResultKind? locals (body steps) = some .tobject := by
  have hCapture : letValueKind capture = .ok .tobject := rfl
  have hApply : letValueKind applyPair = .ok .tobject := rfl
  unfold body
  rw [straightLineResultKind?, hCapture]
  dsimp only
  rw [straightLineResultKind?_rcPrefix]
  rw [straightLineResultKind?, hApply]
  dsimp only
  rw [straightLineResultKind?]
  simp [findLocalKind?_insertLocal, applyPair, letDecl]

private theorem declaredParameterKinds?_entry (steps : List (Bool × Nat)) :
    declaredParameterKinds? (entry steps) =
      some (insertLocal (insertLocal [] u .tobject) p .tobject) := rfl

/-- For either projection choice `first`, `project first` has effective result
kind `some .tobject`. -/
theorem project_effective_result (first : Bool) :
    effectiveDeclarationResultKind? (project first) = some .tobject := by
  apply direct_projection_effective_result (id := if first then x else y) rfl abiKind?_tobject
  intro q hq
  have hq' : q = param x ty ∨ q = param y ty := by
    simpa [project, decl] using hq
  rcases hq' with rfl | rfl <;> exact abiKind?_tobject

/-- For any RC schedule `steps`, `entry steps` has effective result kind
`some .tobject`, derived directly by traversing `rcPrefix` through
`straightLineResultKind?`. -/
theorem entry_effective_result (steps : List (Bool × Nat)) :
    effectiveDeclarationResultKind? (entry steps) = some .tobject := by
  have hDeclared : abiKind? (entry steps).type = .ok (some .tobject) := abiKind?_tobject
  have hVal : (entry steps).value = .code (body steps) := rfl
  have hParams := declaredParameterKinds?_entry steps
  have hStraight := straightLineResultKind?_body
    (insertLocal (insertLocal [] u .tobject) p .tobject) steps
  have hSelf : (AbiKind.tobject != AbiKind.tobject) = false := rfl
  have hRefines : AbiKind.tobject.refines .tobject = true := rfl
  unfold effectiveDeclarationResultKind?
  simp only [hDeclared, hSelf, hVal, hParams, hStraight, hRefines,
    Bind.bind, Option.bind, Bool.false_eq_true, ↓reduceIte]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
