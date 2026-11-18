import FirBlueprint.Targets.NatAddExternalABI

/-!
# Input-side production admission of the actual Nat-add capture

The canonical ABI/scoping equations and the entry's parameter-retention analysis
are explicit inputs. All call, local-layout, body and whole-program support checks
are discharged against the production functions and the real captured program.
-/

open Lean Lean.Compiler
open Fir.Wasm

namespace FirBlueprint.Targets

/-- The effective result selector preserves the object-family compatibility
needed by the supported-body guard, without evaluating its private traversal. -/
theorem tobjectResultCompatible (decl : LCNF.Decl .impure)
    (classified : abiKind? decl.type = .ok (some .tobject)) :
    resultKindCompatible (some .tobject)
      (effectiveDeclarationResultKind? decl) = true := by
  unfold effectiveDeclarationResultKind?
  simp only [classified, Bind.bind, Option.bind_some,
    show (AbiKind.tobject != AbiKind.tobject) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  cases valueEq : decl.value with
  | extern metadata => rfl
  | code code =>
    simp only
    split
    · rename_i locals localsEq
      split
      · rename_i actual actualEq
        split
        · rename_i refined
          cases actual <;>
            first | rfl | (change false = true at refined; cases refined)
        · rfl
      · rfl
    · rfl

/-- The actual order obtained by inserting the captured parameters left to right. -/
noncomputable def natAddEntryLocalKinds : LocalKinds :=
  [(natAddRightParameter.fvarId, .tobject), (natAddLeftParameter.fvarId, .tobject)]

theorem natAddExternalLookup :
    natAddProgram.findDecl? ``Nat.add = some natAddExternalDeclaration := by
  rfl

theorem natAddNamedCallSupportedOfCanonicalAbi
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    supportedNamedCall natAddProgram natAddEntryLocalKinds .tobject ``Nat.add
      #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId] = true := by
  obtain ⟨_, _, _, _, params, _, _, _, _, leftType, rightType⟩ :=
    natAddCaptureSignatures
  simp [supportedNamedCall, natAddExternalLookup,
    natAddCaptureBody.2.2.2, natAddExternalResultKindOfCanonicalAbi canonical,
    supportedDeclarationArgumentKinds?, params,
    natAddExternalParameterKindsOfCanonicalAbi canonical, supportedArgKind?,
    natAddEntryLocalKinds, findLocalKind?, natAddCaptureDistinct.1,
    abiValueKind?, leftType, rightType, canonical,
    AbiKind.leanCompatible, AbiKind.refines]

/-- The actual call/return body supports every compatible selected result lane. -/
theorem natAddBodySupportedOfCanonicalAbi
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (expectedResult : Option AbiKind)
    (compatible : resultKindCompatible (some .tobject) expectedResult = true) :
    supportedCode natAddProgram natAddEntryLocalKinds expectedResult
      (.let natAddCall (.return natAddCall.fvarId)) = true := by
  cases expectedResult with
  | none => simp [resultKindCompatible] at compatible
  | some expected =>
    simp only [resultKindCompatible] at compatible
    simp [supportedCode, supportedCodeWithJoins, supportedLetDeclKind?,
      natAddCaptureBody.2.2.1, natAddCaptureBody.2.1, abiValueKind?, canonical,
      natAddNamedCallSupportedOfCanonicalAbi canonical, natAddExternalLookup,
      natAddExternalResultKindOfCanonicalAbi canonical, findLocalKind?_insertLocal,
      compatible]

theorem natAddEntryLocalsOfCanonicalAbiAndRetention
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (leftRetained : erasedOnlyParameter natAddProgram natAddDeclaration
      natAddLeftParameter = false)
    (rightRetained : erasedOnlyParameter natAddProgram natAddDeclaration
      natAddRightParameter = false) :
    addSupportedDeclarationParams? natAddProgram natAddDeclaration =
      some natAddEntryLocalKinds := by
  obtain ⟨_, _, _, params, _, _, _, leftType, rightType, _, _⟩ :=
    natAddCaptureSignatures
  simp [addSupportedDeclarationParams?, params, declarationParamKind?,
    abiTypeKnown, leftType, rightType, canonical, leftRetained, rightRetained,
    insertLocal, natAddEntryLocalKinds, Ne.symm natAddCaptureDistinct.1]

theorem natAddWasmSupportedOfCanonicalAbiScopeAndRetention
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (canonicalObjectScoped : Fir.LeanIR.ImpureHygiene.exprScoped []
      LCNF.ImpureType.tobject = true)
    (leftRetained : erasedOnlyParameter natAddProgram natAddDeclaration
      natAddLeftParameter = false)
    (rightRetained : erasedOnlyParameter natAddProgram natAddDeclaration
      natAddRightParameter = false) :
    WasmSupported natAddProgram := by
  apply (natAddSupportedIffEntryOfCanonicalAbiAndScope canonical canonicalObjectScoped).2
  have unique : declarationParameterIdsUnique natAddDeclaration = true := by decide
  obtain ⟨_, _, _, _, _, resultType, _⟩ := natAddCaptureSignatures
  simp [supportedDecl, natAddDeclarationHygienic canonicalObjectScoped, unique,
    abiTypeKnown, resultType, canonical, natAddCaptureBody.1,
    natAddEntryLocalsOfCanonicalAbiAndRetention canonical leftRetained rightRetained,
    natAddBodySupportedOfCanonicalAbi canonical
      (effectiveDeclarationResultKind? natAddDeclaration)
      (tobjectResultCompatible natAddDeclaration (by simpa [resultType] using canonical))]

end FirBlueprint.Targets
