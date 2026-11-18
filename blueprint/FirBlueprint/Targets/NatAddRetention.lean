import FirBlueprint.Targets.NatAddSupported

/-!
# Direct external argument uses

The structural witnesses identify exact external parameter/argument pairs in
the actual Nat-add capture, independently of type classification. A separate
non-sink condition makes such a use reject raw erasure. The production transitive
erasure traversal remains opaque; no equation for that traversal is asserted here.
-/

open Lean Lean.Compiler
open Fir.Wasm

namespace FirBlueprint.Targets

/-- A matched variable occurrence at an exact named external parameter row.
The structural witness is independent of type classification. -/
structure DirectExternalUse (program : Fir.LeanIR.ImpureProgram)
    (tracked : FVarId) (name : Name) (args : Array (LCNF.Arg .impure)) where
  target : LCNF.Decl .impure
  param : LCNF.Param .impure
  lookup : program.findDecl? name = some target
  external : ∃ metadata, target.value = .extern metadata
  paired : (param, .fvar tracked) ∈ (target.params.extract 0 args.size).zip args

theorem DirectExternalUse.argsReference
    (use : DirectExternalUse program tracked name args) :
    argsReferenceFVar tracked args = true := by
  have member := (Array.of_mem_zip use.paired).2
  exact Array.any_eq_true'.mpr
    ⟨.fvar tracked, member, by simp [argReferencesFVar, sameFVar]⟩

theorem DirectExternalUse.rawAllRejected
    (use : DirectExternalUse program tracked name args)
    (notSink : erasedParameterSinkType use.param.type = false) :
    ((use.target.params.extract 0 args.size).zip args).all
      (fun pair => argUsesOnlyAtErasedParameter tracked pair.fst pair.snd) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have acceptedPair := Array.all_eq_true'.mp accepted _ use.paired
  simp [argUsesOnlyAtErasedParameter, sameFVar, notSink] at acceptedPair

/-- External declarations always clear the structural erasure flag. A raw
`void` parameter can still occupy an erased physical lane. -/
theorem DirectExternalUse.externalErasedOnly_eq_false
    (use : DirectExternalUse program tracked name args) :
    erasedOnlyParameter program use.target use.param = false := by
  obtain ⟨metadata, external⟩ := use.external
  simp [erasedOnlyParameter, external]

/-- The missing production traversal implication: a direct use at a non-sink
external parameter prevents universal erased-only use of the leading let.
This is a proposition for an owner to prove, not an added axiom. -/
def DirectExternalUseBlocksUniversalErasure : Prop :=
  ∀ {program : Fir.LeanIR.ImpureProgram} {tracked : FVarId} {name : Name}
    {args : Array (LCNF.Arg .impure)} {decl : LCNF.LetDecl .impure}
    {continuation : LCNF.Code .impure} {target : LCNF.Decl .impure}
    {param : LCNF.Param .impure},
    decl.value = .fap name args →
    program.findDecl? name = some target →
    (∃ metadata, target.value = .extern metadata) →
    (param, .fvar tracked) ∈ (target.params.extract 0 args.size).zip args →
    erasedParameterSinkType param.type = false →
    fvarUsesOnlyAtErasedParameters program tracked (.let decl continuation) = false

/-- The left source operand occupies the real external's first parameter row. -/
noncomputable def natAddLeftExternalUse :
    DirectExternalUse natAddProgram natAddLeftParameter.fvarId ``Nat.add
      #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId] where
  target := natAddExternalDeclaration
  param := natAddExternalLeftParameter
  lookup := natAddExternalLookup
  external := ⟨_, natAddCaptureBody.2.2.2⟩
  paired := by
    rw [natAddCaptureSignatures.2.2.2.2.1]
    simp

/-- The right source operand occupies the real external's distinct second row. -/
noncomputable def natAddRightExternalUse :
    DirectExternalUse natAddProgram natAddRightParameter.fvarId ``Nat.add
      #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId] where
  target := natAddExternalDeclaration
  param := natAddExternalRightParameter
  lookup := natAddExternalLookup
  external := ⟨_, natAddCaptureBody.2.2.2⟩
  paired := by
    rw [natAddCaptureSignatures.2.2.2.2.1]
    simp

/-- Both real operand rows reject the production raw-erasure use condition.
The raw canonical-type equation is the only type-recognition premise. -/
theorem natAddOperandsRejectRawErasure
    (notSink : erasedParameterSinkType LCNF.ImpureType.tobject = false) :
    let args : Array (LCNF.Arg .impure) :=
      #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId]
    ((natAddExternalDeclaration.params.extract 0 args.size).zip args).all
      (fun pair => argUsesOnlyAtErasedParameter natAddLeftParameter.fvarId
        pair.fst pair.snd) = false ∧
    ((natAddExternalDeclaration.params.extract 0 args.size).zip args).all
      (fun pair => argUsesOnlyAtErasedParameter natAddRightParameter.fvarId
        pair.fst pair.snd) = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, leftType, rightType⟩ := natAddCaptureSignatures
  exact ⟨natAddLeftExternalUse.rawAllRejected (by simpa [natAddLeftExternalUse, leftType] using notSink),
    natAddRightExternalUse.rawAllRejected (by simpa [natAddRightExternalUse, rightType] using notSink)⟩

/-- The one general traversal implication suffices for both actual entry
retention equations. No call-support, ABI or semantic premise is needed. -/
theorem natAddOperandsRetainedOfDirectExternalUseRule
    (directUseRule : DirectExternalUseBlocksUniversalErasure)
    (notSink : erasedParameterSinkType LCNF.ImpureType.tobject = false) :
    erasedOnlyParameter natAddProgram natAddDeclaration natAddLeftParameter = false ∧
    erasedOnlyParameter natAddProgram natAddDeclaration natAddRightParameter = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, leftType, rightType⟩ := natAddCaptureSignatures
  have leftUse := directUseRule (decl := natAddCall)
    (continuation := .return natAddCall.fvarId) natAddCaptureBody.2.1
    natAddLeftExternalUse.lookup natAddLeftExternalUse.external natAddLeftExternalUse.paired
    (by simpa [natAddLeftExternalUse, leftType] using notSink)
  have rightUse := directUseRule (decl := natAddCall)
    (continuation := .return natAddCall.fvarId) natAddCaptureBody.2.1
    natAddRightExternalUse.lookup natAddRightExternalUse.external natAddRightExternalUse.paired
    (by simpa [natAddRightExternalUse, rightType] using notSink)
  simp [erasedOnlyParameter, natAddCaptureBody.1, leftUse, rightUse]

end FirBlueprint.Targets
