import FirBlueprint.Contracts.NatFragment
import FirBlueprint.Targets.NatAddCapture

/-!
# Captured Nat-add membership and discriminating controls

The reusable source/annotation contract is defined independently of this
compiler capture in FirBlueprint.Contracts.NatFragment.
-/

open Lean Lean.Compiler
open FirBlueprint.Contracts.NatFragment

namespace FirBlueprint.Targets.NatFragment

/-- The exact production capture belongs to the source fragment without any
invocation, compiler-result or host-law premise. -/
theorem natAddSourcePair : SourcePair natAddDeclaration natAddExternalDeclaration ``sourceNatAdd := by
  unfold SourcePair
  refine ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [EntrySourceFragment, natAddCaptureSignatures.2.2.2.1, natAddCaptureBody.1]
    refine ⟨rfl, rfl, natAddCaptureDistinct.1, ?_⟩
    apply SourceCode.add natAddCaptureBody.2.1
    · simp
    · simp
    · simpa using And.intro natAddCaptureDistinct.2.1 natAddCaptureDistinct.2.2
    · exact .ret (by simp)
  · rw [natAddCaptureSignatures.2.2.2.2.1, natAddCaptureBody.2.2.2]
    exact ⟨rfl, rfl, by decide⟩

/-- The same capture satisfies the independent canonical annotation/import
profile. This theorem does not assert the production WasmSupported guard. -/
theorem natAddCanonicalTObjectPair :
    CanonicalTObjectPair natAddDeclaration natAddExternalDeclaration := by
  unfold CanonicalTObjectPair
  refine ⟨rfl, rfl, ?_, ?_, ?_, natAddCaptureBody.2.2.2⟩
  · rw [natAddCaptureSignatures.2.2.2.1]
    intro parameter member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · rw [natAddCaptureSignatures.2.2.2.2.1]
    intro parameter member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · rw [natAddCaptureBody.1]
    exact .letBind natAddCaptureBody.2.2.1 (.ret _)

/-- Membership of the exact captured program is independent of enumeration. -/
theorem natAddSourceProgram : SourceProgram natAddProgram ``sourceNatAdd := by
  rw [SourceProgram, natAddCaptureSignatures.1]
  exact Or.inl natAddSourcePair

theorem natAddCanonicalTObjectProgram : CanonicalTObjectProgram natAddProgram := by
  rw [CanonicalTObjectProgram, natAddCaptureSignatures.1]
  exact Or.inl natAddCanonicalTObjectPair

/-- Reversing the finite closure preserves both independent input predicates. -/
theorem reversedCaptureAccepted :
    let reversed := { natAddProgram with decls := #[natAddExternalDeclaration, natAddDeclaration] }
    SourceProgram reversed ``sourceNatAdd ∧ CanonicalTObjectProgram reversed := by
  exact ⟨Or.inr natAddSourcePair, Or.inr natAddCanonicalTObjectPair⟩

/-- Duplicate external formal names are rejected independently of their types. -/
theorem duplicateExternalRejected :
    ¬ SourceProgram { natAddProgram with decls := #[natAddDeclaration,
      { natAddExternalDeclaration with params :=
        #[natAddExternalLeftParameter, natAddExternalLeftParameter] }] } ``sourceNatAdd := by
  simp [SourceProgram, SourcePair, natAddCaptureBody.2.2.2, natAddCaptureSignatures.2.1]

private def testInput : FVarId := ⟨`input⟩
private def testResult : FVarId := ⟨`result⟩
private def testLet (type : Expr) (value : LCNF.LetValue .impure) : LCNF.LetDecl .impure :=
  { fvarId := testResult, binderName := `result, type, value }

/-- Repeated operands are allowed by borrowed reads. -/
theorem repeatedOperandAccepted : SourceCode [testInput.name] []
    (.let (testLet LCNF.ImpureType.tobject
      (.fap ``Nat.add #[.fvar testInput, .fvar testInput])) (.return testResult)) := by
  apply checkSourceCode_sound
  decide

/-- A wrong symbol and an undersaturated Nat.add call are rejected. -/
theorem wrongCallRejected :
    checkSourceCode [testInput.name] []
      (.let (testLet LCNF.ImpureType.tobject
        (.fap ``Nat.mul #[.fvar testInput, .fvar testInput])) (.return testResult)) = false ∧
    checkSourceCode [testInput.name] []
      (.let (testLet LCNF.ImpureType.tobject
        (.fap ``Nat.add #[.fvar testInput])) (.return testResult)) = false := by
  decide

/-- Every mathematical natural is source syntax; canonical tobject is a
separate annotation condition and imposes no tagged-payload bound. -/
theorem largeLiteralSeparation :
    let natural := 2 ^ 63
    let tagged := testLet LCNF.ImpureType.tagged (.lit (.nat natural))
    let object := testLet LCNF.ImpureType.tobject (.lit (.nat natural))
    SourceCode [] [] (.let tagged (.return testResult)) ∧
    SourceCode [] [] (.let object (.return testResult)) ∧
    ¬ CanonicalTObjectCode (.let tagged (.return testResult)) ∧
    CanonicalTObjectCode (.let object (.return testResult)) := by
  dsimp only
  refine ⟨checkSourceCode_sound _ _ _ (by decide),
    checkSourceCode_sound _ _ _ (by decide), ?_, .letBind rfl (.ret _)⟩
  intro canonical
  cases canonical with
  | letBind annotation _ =>
    have names : (`tagged : Name) = `tobj := (Expr.const.inj annotation).1
    exact (by decide : (`tagged : Name) ≠ `tobj) names

end FirBlueprint.Targets.NatFragment
