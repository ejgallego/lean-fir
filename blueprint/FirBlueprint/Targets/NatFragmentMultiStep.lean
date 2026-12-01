import FirBlueprint.Targets.NatFragment
import FirBlueprint.Targets.NatFragmentPreservation

/-! A canonical final-impure LCNF program for `(a + b) + (a + 1)`. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open FirBlueprint.Contracts.NatFragment

namespace FirBlueprint.Targets.NatFragment

private def a : FVarId := ⟨`a⟩
private def b : FVarId := ⟨`b⟩
private def one : FVarId := ⟨`one⟩
private def ab : FVarId := ⟨`ab⟩
private def aOne : FVarId := ⟨`aOne⟩
private def total : FVarId := ⟨`total⟩

private def parameter (id : FVarId) : LCNF.Param .impure :=
  { fvarId := id, binderName := id.name, type := LCNF.ImpureType.tobject, borrow := true }

private def binding (id : FVarId) (value : LCNF.LetValue .impure) : LCNF.LetDecl .impure :=
  { fvarId := id, binderName := id.name, type := LCNF.ImpureType.tobject, value }

private def plus (left right : FVarId) : LCNF.LetValue .impure :=
  .fap ``Nat.add #[.fvar left, .fvar right]

private def multiStepBody : LCNF.Code .impure :=
  .let (binding one (.lit (.nat 1))) <|
    .let (binding ab (plus a b)) <|
    .let (binding aOne (plus a one)) <|
    .let (binding total (plus ab aOne)) (.return total)

private def multiStepEntry : LCNF.Decl .impure :=
  { name := `natFragmentMultiStep, params := #[parameter a, parameter b]
    type := LCNF.ImpureType.tobject, value := .code multiStepBody
    levelParams := [], safe := true, recursive := false, inlineAttr? := .none }

/-- The external comes first in this program's declaration array. -/
noncomputable def multiStepProgram : Fir.LeanIR.ImpureProgram :=
  { natAddProgram with decls := #[natAddExternalDeclaration, multiStepEntry] }

private theorem multiStepSource : SourceProgram multiStepProgram `natFragmentMultiStep := by
  apply Or.inr
  refine ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, ?_, natAddSourcePair.2.2.2.2.2.2.2.2.2.2⟩
  exact ⟨rfl, rfl, by decide, checkSourceCode_sound _ _ _ (by decide)⟩

private theorem multiStepCanonical : CanonicalTObjectProgram multiStepProgram := by
  apply Or.inr
  refine ⟨rfl, rfl, ?_, natAddCanonicalTObjectPair.2.2.2.1, ?_, natAddCaptureBody.2.2.2⟩
  · intro param member
    change param ∈ [parameter a, parameter b] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · exact .letBind rfl (.letBind rfl (.letBind rfl (.letBind rfl (.ret _))))

/-- The example uses the universal theorem directly after checking membership. -/
theorem multiStepNatFragmentCompilerPreservation :
    ∃ symbolic target hosts,
      lowerSupported multiStepProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      PreservesNamedExecution multiStepProgram `natFragmentMultiStep target hosts :=
  natFragmentCompilerPreservation multiStepSource multiStepCanonical

end FirBlueprint.Targets.NatFragment
