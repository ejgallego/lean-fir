import FirBlueprint.Targets.NatAddGeneratedModule
import Std.Data.HashMap.Lemmas

/-!
The actual generated module's Nat.add call is resolved by the production
validator's index. Lowering success determines the import identity and lookup;
the existing canonical ABI equation additionally determines its exact lanes.
-/

open Lean Lean.Compiler Fir.Wasm
open private insertDeclarationCall from Fir.Wasm.Validate

namespace FirBlueprint.Targets

/-- The validator's indexed call lookup selects the retained Nat.add external
row from the actual lowered module. No validation result is assumed. -/
theorem natAddIndexedCallSignatureOfLowerSupported
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) :
    ∃ imp, externalImport natAddExternalDeclaration = .ok imp ∧
      source.checkIndex.callSignature? (.declaration ``Nat.add) = some imp.signature := by
  obtain ⟨function, imp, functions, functionName, _, imported, imports, key, _, _⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  refine ⟨imp, imported, ?_⟩
  simp [Module.checkIndex, CheckIndex.callSignature?, imports, functions,
    Import.declaration?, key, insertDeclarationCall, functionName,
    natAddCaptureSignatures.2.1, Std.HashMap.getElem_insert,
    Std.HashMap.getElem_insert_self]

/-- The canonical ABI equation fixes the exact two natural operands and result
consumed by the validator's indexed call rule. -/
theorem natAddIndexedCallSignatureOfCanonicalAbi
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    source.checkIndex.callSignature? (.declaration ``Nat.add) =
      some { params := #[.tobject, .tobject], results := #[.tobject] } := by
  obtain ⟨imp, imported, indexed⟩ := natAddIndexedCallSignatureOfLowerSupported lowered
  have exactImport := natAddExternalImportOfCanonicalAbi canonical
  rw [imported] at exactImport
  cases Except.ok.inj exactImport
  exact indexed

end FirBlueprint.Targets
