import FirBlueprint.Targets.NatAddCapture
import FirBlueprint.Targets.NatAddHygiene
import FirBlueprint.Targets.NatFragment
import FirBlueprint.Contracts.NatFragmentSupport

/-!
The actual captured external's production ABI consequences. The single canonical
type equation remains an explicit upstream dependency; these proofs do not
replace the production classifier or install a concrete external implementation.
-/

open Lean Lean.Compiler
open Fir.Wasm

namespace FirBlueprint.Targets

/-- Both captured external arguments retain their declared natural carrier.
External retention closes the erasure branch without a sink-type equation. -/
theorem natAddExternalParameterKindsOfCanonicalAbi
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    declarationParameterKinds? natAddProgram natAddExternalDeclaration =
      some #[.tobject, .tobject] := by
  obtain ⟨_, _, _, _, params, _, _, _, _, leftType, rightType⟩ :=
    natAddCaptureSignatures
  simp [declarationParameterKinds?, params, declarationParamKind?,
    leftType, rightType, canonical, natAddExternalParameterRetention.1,
    natAddExternalParameterRetention.2]

/-- External result selection uses its annotation directly, so the partial
straight-line result traversal is not a dependency of this fact. -/
theorem natAddExternalResultKindOfCanonicalAbi
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    effectiveDeclarationResultKind? natAddExternalDeclaration = some .tobject := by
  obtain ⟨_, _, _, _, _, _, resultType, _⟩ := natAddCaptureSignatures
  simp [effectiveDeclarationResultKind?, resultType,
    canonical, natAddCaptureBody.2.2.2]

/-- Exact semantic import row of the retained external, including source types.
The source metadata in `natAddCaptureBody` names `lean_nat_add` for backend
`all`; this Wasm row uses the distinct semantic declaration name. This proves
classification and identity, not a runtime host implementation. -/
theorem natAddExternalImportOfCanonicalAbi
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    externalImport natAddExternalDeclaration = .ok {
      key := .external ``Nat.add
      moduleName := "lean.extern"
      itemName := (``Nat.add).toString
      signature := { params := #[.tobject, .tobject], results := #[.tobject] }
      externalTypes? := some {
        params := #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject]
        result := LCNF.ImpureType.tobject } } := by
  obtain ⟨_, _, name, _, params, _, resultType, _, _, leftType, rightType⟩ :=
    natAddCaptureSignatures
  simp [externalImport, params, ExternalTypes.signature, leftType, rightType,
    resultType, canonical, resultKinds, name,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The actual external's complete production admission guard needs only the
canonical ABI and empty-scope equations. Its binder and erasure checks close
against the retained capture itself. -/
theorem natAddExternalSupportedOfCanonicalAbiAndScope
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (canonicalObjectScoped : Fir.LeanIR.ImpureHygiene.exprScoped []
      LCNF.ImpureType.tobject = true) :
    supportedDecl natAddProgram natAddExternalDeclaration = true := by
  obtain ⟨_, _, _, _, params, _, resultType, _, _, leftType, rightType⟩ :=
    natAddCaptureSignatures
  have unique : declarationParameterIdsUnique natAddExternalDeclaration = true := by
    decide
  simp [supportedDecl, natAddExternalDeclarationHygienic canonicalObjectScoped,
    unique, abiTypeKnown, resultType, canonical, addSupportedDeclarationParams?,
    params, declarationParamKind?, leftType, rightType,
    natAddExternalParameterRetention.1, natAddExternalParameterRetention.2,
    natAddCaptureBody.2.2.2]

/-- With the two canonical production equations supplied, only the captured
entry declaration's support guard remains. Fragment membership independently
discharges closure-flow and reuse capacity, and the external guard closes above. -/
theorem natAddSupportedIffEntryOfCanonicalAbiAndScope
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (canonicalObjectScoped : Fir.LeanIR.ImpureHygiene.exprScoped []
      LCNF.ImpureType.tobject = true) :
    WasmSupported natAddProgram ↔
      supportedDecl natAddProgram natAddDeclaration = true := by
  rw [FirBlueprint.Contracts.NatFragment.SourceProgram.wasmSupported_iff_supportedDecls
    NatFragment.natAddSourceProgram]
  simp [natAddCaptureSignatures.1,
    natAddExternalSupportedOfCanonicalAbiAndScope canonical canonicalObjectScoped]

end FirBlueprint.Targets
