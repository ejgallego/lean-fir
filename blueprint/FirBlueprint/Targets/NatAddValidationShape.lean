import FirBlueprint.Targets.NatAddValidationMetadata
import FirBlueprint.Targets.NatAddValidationCache
import Std.Data.HashSet.Lemmas

/-!
# Module-shape validation of the actual Nat-add output

The production identity, import and metadata checks are separate from its
opaque instruction and cache collectors.
-/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open private firstDuplicateIndexed? hashSetOfArray validateModuleShapeWithIndex
  validateFunctionWithIndex validateLazyCacheInitializers from Fir.Wasm.Validate

set_option autoImplicit false

namespace FirBlueprint.Targets

private theorem firstDuplicateIndexed_empty {α : Type} [BEq α] [Hashable α] :
    firstDuplicateIndexed? (#[] : Array α) = none := rfl

private theorem firstDuplicateIndexed_singleton {α : Type} [BEq α] [Hashable α]
    (value : α) : firstDuplicateIndexed? #[value] = none := by
  simp [firstDuplicateIndexed?, ← Array.forIn_toList, List.forIn_cons]

private theorem firstDuplicateIndexed_pair (first second : Name)
    (different : first ≠ second) :
    firstDuplicateIndexed? #[first, second] = none := by
  simp [firstDuplicateIndexed?, ← Array.forIn_toList, List.forIn_cons,
    different]

/-- All real module-shape checks pass once the production cache collector's
remaining empty-output equation is supplied. No ABI equation is required. -/
theorem natAddModuleShapeOfLowerSupportedAndCacheEmpty
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (cacheEmpty : cachedDeclarationNames natAddProgram = #[]) :
    validateModuleShape source = .ok () := by
  obtain ⟨function, imp, functions, functionName, body, imported, imports,
    key, operations, exports⟩ := natAddGeneratedModuleOfLowerSupported lowered
  obtain ⟨dispatch, descriptors, initializers, globals, memory, dataSegments⟩ :=
    natAddLoweringMetadataOfLowerSupported lowered
  have emptyInitializers : source.initializers = #[] := by
    rw [initializers, cacheEmpty]
  obtain ⟨_, types, signature⟩ := externalImport_metadata imported
  have expectedOperations : collectRuntimeOps source.functions = #[] := by
    rw [functions]
    simp [collectRuntimeOps, collectRuntimeOpsFrom, body, natAddSymbolicBody,
      collectRuntimeOpsFrom.collectInstruction]
  have expectedFunctionOperations : collectRuntimeOps #[function] = #[] := by
    simpa only [functions] using expectedOperations
  simp [validateModuleShape, validateModuleShapeWithIndex, functions,
    functionName, imports, key, operations, exports, dispatch, descriptors,
    globals, memory, dataSegments, emptyInitializers, expectedFunctionOperations,
    Import.declaration?, types, signature, validateOperations,
    validateImportPrefix, validateImportPrefix.go, firstDuplicateIndexed_empty, firstDuplicateIndexed_singleton,
    firstDuplicateIndexed_pair, hashSetOfArray, natAddCaptureSignatures.2.1,
    pure, Except.pure]
  rfl

private theorem natAddModuleValidationEqFunctionOfCacheEmpty
    {source : Fir.Wasm.Module} (function : Fir.Wasm.Function)
    (lowered : lowerSupported natAddProgram = .ok source)
    (functions : source.functions = #[function])
    (cacheEmpty : cachedDeclarationNames natAddProgram = #[]) :
    validateModule source = validateFunction source function := by
  have shape := natAddModuleShapeOfLowerSupportedAndCacheEmpty lowered cacheEmpty
  have cacheValid := (natAddLazyCacheValidIffCachedDeclarationsEmpty lowered).2 cacheEmpty
  have cacheChecked : validateLazyCacheInitializers source = .ok () := by
    simp [validateLazyCacheInitializers, cacheValid, pure, Except.pure]
  change (do
    validateModuleShape source
    validateLazyCacheInitializers source
    source.functions.forM (validateFunction source)) = validateFunction source function
  rw [shape, cacheChecked, functions]
  simp only [Bind.bind, Except.bind]
  unfold Array.forM
  rw [← Array.foldlM_toList]
  simp only [List.foldlM_cons, List.foldlM_nil]
  cases checked : validateFunction source function with
  | error error => rfl
  | ok result => cases result; rfl

/-- Actual lowering leaves precisely two independent module-validation goals:
the production cache collector is empty, and the real generated function
passes its instruction checker. No validation result is used as admission. -/
theorem natAddModuleValidationIffCacheEmptyAndFunction
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) :
    ∃ function, source.functions = #[function] ∧
      (validateModule source = .ok () ↔
        cachedDeclarationNames natAddProgram = #[] ∧
          validateFunction source function = .ok ()) := by
  obtain ⟨function, imp, functions, _⟩ := natAddGeneratedModuleOfLowerSupported lowered
  refine ⟨function, functions, ?_⟩
  constructor
  · intro validated
    have cacheEmpty := (natAddLazyCacheValidIffCachedDeclarationsEmpty lowered).1
      (lazyCacheInitializersValid_of_validateModule validated)
    exact ⟨cacheEmpty, by
      rw [natAddModuleValidationEqFunctionOfCacheEmpty function lowered functions
        cacheEmpty] at validated
      exact validated⟩
  · rintro ⟨cacheEmpty, checked⟩
    rw [natAddModuleValidationEqFunctionOfCacheEmpty function lowered functions cacheEmpty]
    exact checked

end FirBlueprint.Targets
