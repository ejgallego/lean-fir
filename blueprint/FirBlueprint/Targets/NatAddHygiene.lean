import FirBlueprint.Targets.NatAddCapture

/-!
# Production hygiene of the actual Nat-add capture

The only remaining input is the generic production scoping equation for the
canonical impure object annotation. Binder traversal, binder uniqueness and
program name uniqueness are discharged against the captured artifact itself.
-/

open Lean Lean.Compiler
open Fir.LeanIR Fir.LeanIR.ImpureHygiene

namespace FirBlueprint.Targets

/-- Empty-scope acceptance implies acceptance in any larger variable scope. -/
theorem exprScoped_of_empty (expr : Expr)
    (emptyScoped : exprScoped [] expr = true) (scope : List FVarId) :
    exprScoped scope expr = true := by
  unfold exprScoped at *
  apply Array.all_eq_true.mpr
  intro fvarId member
  have impossible := Array.all_eq_true.mp emptyScoped fvarId member
  simp at impossible

theorem natAddNamesUnique : natAddProgram.NamesUnique := by
  simp only [Program.NamesUnique, natAddCaptureSignatures.1]
  decide

theorem natAddDeclarationBindersUnique :
    bindersUnique (declBinders natAddDeclaration) = true := by
  simp only [declBinders, natAddCaptureBody.1, codeBinders,
    natAddCaptureSignatures.2.2.2.1, paramIds]
  simp [bindersUnique, bindersUnique.go,
    Ne.symm natAddCaptureDistinct.1, Ne.symm natAddCaptureDistinct.2.1,
    Ne.symm natAddCaptureDistinct.2.2]

theorem natAddExternalParametersDistinct :
    natAddExternalLeftParameter.fvarId.name ≠
      natAddExternalRightParameter.fvarId.name := by
  decide

theorem natAddExternalDeclarationBindersUnique :
    bindersUnique (declBinders natAddExternalDeclaration) = true := by
  simp only [declBinders, natAddCaptureBody.2.2.2,
    natAddCaptureSignatures.2.2.2.2.1, paramIds]
  simp [bindersUnique, bindersUnique.go, natAddExternalParametersDistinct]

theorem natAddDeclarationHygienic
    (canonicalObjectScoped : exprScoped [] LCNF.ImpureType.tobject = true) :
    declHygienic natAddDeclaration = true := by
  have canonicalObjectScoped := exprScoped_of_empty _ canonicalObjectScoped
  obtain ⟨_, _, _, parameters, _, resultType, _, leftType, rightType, _, _⟩ :=
    natAddCaptureSignatures
  have unique := natAddDeclarationBindersUnique
  simp only [declBinders, natAddCaptureBody.1] at unique
  simp [declHygienic, natAddCaptureBody.1, parameters, resultType,
    leftType, rightType, natAddCaptureBody.2.2.1, natAddCaptureBody.2.1,
    paramIds, codeBinders, codeScoped, letValueScoped, argsScoped, argScoped,
    canonicalObjectScoped] at unique ⊢
  exact unique

theorem natAddExternalDeclarationHygienic
    (canonicalObjectScoped : exprScoped [] LCNF.ImpureType.tobject = true) :
    declHygienic natAddExternalDeclaration = true := by
  have canonicalObjectScoped := exprScoped_of_empty _ canonicalObjectScoped
  obtain ⟨_, _, _, _, parameters, _, resultType, _, _, leftType, rightType⟩ :=
    natAddCaptureSignatures
  have unique := natAddExternalDeclarationBindersUnique
  simp only [declBinders, natAddCaptureBody.2.2.2] at unique
  simp [declHygienic, natAddCaptureBody.2.2.2, parameters, resultType,
    leftType, rightType, paramIds, canonicalObjectScoped] at unique ⊢
  exact unique

theorem natAddImpureHygienic
    (canonicalObjectScoped : exprScoped [] LCNF.ImpureType.tobject = true) :
    natAddProgram.ImpureHygienic := by
  simp [Program.ImpureHygienic, natAddCaptureSignatures.1,
    natAddDeclarationHygienic canonicalObjectScoped,
    natAddExternalDeclarationHygienic canonicalObjectScoped]

noncomputable def natAddCheckedImpureProgram
    (canonicalObjectScoped : exprScoped [] LCNF.ImpureType.tobject = true) :
    CheckedImpureProgram :=
  ⟨natAddProgram, .impure natAddNamesUnique (natAddImpureHygienic canonicalObjectScoped)⟩

end FirBlueprint.Targets
