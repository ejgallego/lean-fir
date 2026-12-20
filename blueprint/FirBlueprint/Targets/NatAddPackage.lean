import FirTalos.ConcreteSupportedPipeline
import FirBlueprint.Targets.NatAddCompilation
import FirBlueprint.Targets.NatAddTargetCall
import FirBlueprint.Targets.NatAddImmediateEntry

/-! Fix the generated function, export and effective ABI before any inputs. -/
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.NatAddRun

theorem parameters :
    declarationParameterKinds? natAddProgram natAddDeclaration = some #[.tobject, .tobject] ∧
    declarationParameterKinds? natAddProgram natAddExternalDeclaration = some #[.tobject, .tobject] := by
  refine ⟨?_, natAddExternalParameterKindsOfCanonicalAbi abiKind?_tobject⟩
  obtain ⟨_, _, _, params, _, _, _, left, right, _⟩ := natAddCaptureSignatures
  simp [declarationParameterKinds?, params, declarationParamKind?, left, right, abiKind?_tobject,
    natAddOperandsRetained.1, natAddOperandsRetained.2]

theorem result :
    effectiveDeclarationResultKind? natAddDeclaration = some .tobject ∧
    effectiveDeclarationResultKind? natAddExternalDeclaration = some .tobject := by
  refine ⟨?_, natAddExternalResultKindOfCanonicalAbi abiKind?_tobject⟩
  rfl

theorem validation {source : Fir.Wasm.Module}
    (lower : lowerSupported natAddProgram = .ok source) :
    validateModule source = .ok () :=
  (natAddValidateModuleIffCacheEmptyOfCanonicalAbi lower abiKind?_tobject).mpr natAddCacheEmpty

noncomputable abbrev body : LCNF.Code .impure := .let natAddCall (.return natAddCall.fvarId)

theorem packageExists :
    WasmSupported natAddProgram ∧
    ∃ sym target hosts ctx fn,
      lowerSupported natAddProgram = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∃ row : ConcreteGeneratedInternalDeclaration natAddProgram natAddDeclaration ctx body sym fn target,
      ∃ spec : ConcreteSupportedExport natAddProgram ctx body sym fn target hosts natAddDeclaration.name.toString,
        spec.targetFunction = row.targetFunction ∧ spec.sourceDeclaration = natAddDeclaration ∧
        spec.sourceResultKind = .tobject ∧ ctx.cachedDeclarations = #[] := by
  obtain ⟨supported, sym, lower⟩ := natAddSupportedLowering
  obtain ⟨target, adapt⟩ :=
    natAddAdaptationOfCanonicalAbiAndCacheEmpty lower abiKind?_tobject natAddCacheEmpty
  obtain ⟨hosts, resolve, _⟩ :=
    natAddResolvedHostsOfCanonicalAbiAndCacheEmpty lower abiKind?_tobject natAddCacheEmpty
  have found : natAddProgram.findDecl? natAddDeclaration.name = some natAddDeclaration := rfl
  have entry : abiKind? natAddDeclaration.type = .ok (some .tobject) := abiKind?_tobject
  obtain ⟨rootCtx, _, root, caches, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lower).mp supported)
    lower adapt resolve found natAddCaptureBody.1 entry
  obtain ⟨ctx, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := rootCtx) root.contextProgram caches root.programNamesUnique
    lower adapt found natAddCaptureBody.1 entry
  let spec : ConcreteSupportedExport natAddProgram ctx body sym fn target hosts natAddDeclaration.name.toString :=
    { row.toSupportedFunction root with exported := row.canonicalExport root.programNamesUnique lower adapt }
  have selected : effectiveDeclarationResultKind? natAddDeclaration = some spec.sourceResultKind :=
    spec.sourceResultSelected
  exact ⟨supported, _, _, _, _, _, lower, validation lower, adapt, resolve, row, spec, rfl, rfl,
    Option.some.inj (selected.symm.trans result.1), row.contextCaches.trans natAddCacheEmpty⟩

end FirBlueprint.Targets.NatAddRun
