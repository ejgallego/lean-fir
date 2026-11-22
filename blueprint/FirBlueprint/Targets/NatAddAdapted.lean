import FirBlueprint.Targets.NatAddValidatedModule
import FirTalos.Correctness.Adapter
import FirTalos.Correctness.Exports

/-!
# Production adaptation of the retained binary Nat-add capture

The generic bridge below evaluates the actual adapter on a resolved binary
copy/call/bind/return body. The capture specialization derives all resolutions
from production lowering; its target syntax is a conclusion.
-/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets

/-- Three resolved source locals and a resolved call determine the numeric
binary-call body independently of the local ABI kinds and label context. -/
theorem binaryImportReturnInstructions
    {sourceModule : Fir.Wasm.Module} {source : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {left right result : FVarId}
    {callee : CallTarget} {leftIndex rightIndex resultIndex callIndex : Nat}
    (leftFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      left = some leftIndex)
    (rightFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      right = some rightIndex)
    (resultFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      result = some resultIndex)
    (callFound : FirTalos.callIndex? sourceModule callee = some callIndex) :
    FirTalos.instructions sourceModule source labels
      [.localGet left, .localGet right, .call callee, .localSet result,
        .localGet result, .ret] =
      .ok [.localGet leftIndex, .localGet rightIndex, .call callIndex,
        .localSet resultIndex, .localGet resultIndex, .ret] := by
  simp [FirTalos.instructions, FirTalos.instruction, leftFound, rightFound,
    resultFound, callFound, Bind.bind, Except.bind, pure, Except.pure]

/-- An explicit final return suppresses the adapter's extra physical marker,
regardless of the source checker's result. -/
theorem functionTerminalOfFinalReturn
    (sourceModule : Fir.Wasm.Module) (source : Fir.Wasm.Function)
    (last : source.body.getLast? = some .ret) :
    FirTalos.functionTerminal sourceModule source = [] := by
  unfold FirTalos.functionTerminal
  dsimp only
  rw [last]
  cases checkInstructions
      { module := sourceModule, function := source,
        locals := (source.params ++ source.locals).toList }
      (some []) source.body <;> simp

/-- The binary body bridge also identifies the complete production-adapted
function, retaining its mapped signature and physical locals. -/
theorem binaryImportReturnFunction
    {sourceModule : Fir.Wasm.Module} {source : Fir.Wasm.Function}
    {left right result : FVarId} {callee : CallTarget}
    {leftIndex rightIndex resultIndex callIndex : Nat}
    (body : source.body = [.localGet left, .localGet right, .call callee,
      .localSet result, .localGet result, .ret])
    (leftFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      left = some leftIndex)
    (rightFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      right = some rightIndex)
    (resultFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      result = some resultIndex)
    (callFound : FirTalos.callIndex? sourceModule callee = some callIndex) :
    FirTalos.function sourceModule source = .ok {
      params := source.params.toList.map (FirTalos.abiKind ∘ Prod.snd)
      locals := source.locals.toList.map (FirTalos.abiKind ∘ Prod.snd)
      results := source.results.toList.map FirTalos.abiKind
      body := [.localGet leftIndex, .localGet rightIndex, .call callIndex,
        .localSet resultIndex, .localGet resultIndex, .ret] } := by
  have instructions := binaryImportReturnInstructions (labels := [])
    leftFound rightFound resultFound callFound
  have terminal := functionTerminalOfFinalReturn sourceModule source
    (by simp [body])
  simp only [FirTalos.function, body, instructions, terminal,
    Bind.bind, Except.bind, pure, Except.pure, List.append_nil, Function.comp_def]

private theorem objectCompatibleCarrier {kind : AbiKind}
    (compatible : AbiKind.tobject.leanCompatible kind = true) :
    FirTalos.abiKind kind = .i32 := by
  cases kind <;>
    simp_all [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
      FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]

/-- Production lowering and canonical object recognition fix the complete
numeric adapted function, including all three local positions and call 0. -/
theorem natAddAdaptedFunctionOfCanonicalAbi
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    ∃ function, source.functions = #[function] ∧
      FirTalos.function source function = .ok {
        params := [.i32, .i32], locals := [.i32], results := [.i32]
        body := [.localGet 0, .localGet 1, .call 0, .localSet 2,
          .localGet 2, .ret] } := by
  obtain ⟨function, returnKind, functions, params, locals, results, compatible⟩ :=
    natAddValidatorLocalRowsOfCanonicalAbi lowered canonical
  obtain ⟨actual, imp, actualFunctions, _, actualBody, imported, imports, key, _⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  have same := Array.singleton_inj.mp (actualFunctions.symm.trans functions)
  subst actual
  have leftFound : FirTalos.findFVar?
      (function.params.toList ++ function.locals.toList)
      natAddLeftParameter.fvarId = some 0 := by
    simp [params, locals, FirTalos.findFVar?]
  have rightFound : FirTalos.findFVar?
      (function.params.toList ++ function.locals.toList)
      natAddRightParameter.fvarId = some 1 := by
    simp [params, locals, FirTalos.findFVar?, Ne.symm natAddCaptureDistinct.1]
  have resultFound : FirTalos.findFVar?
      (function.params.toList ++ function.locals.toList)
      natAddCall.fvarId = some 2 := by
    simp [params, locals, FirTalos.findFVar?, Ne.symm natAddCaptureDistinct.2.1,
      Ne.symm natAddCaptureDistinct.2.2]
  have callFound : FirTalos.callIndex? source (.declaration ``Nat.add) = some 0 := by
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, imports,
      Import.declaration?, key]
  have adapted := binaryImportReturnFunction
    (by simpa [natAddSymbolicBody] using actualBody)
    leftFound rightFound resultFound callFound
  refine ⟨function, functions, ?_⟩
  have tobject : FirTalos.abiKind .tobject = .i32 := by
    simp [FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  simpa [params, locals, results, objectCompatibleCarrier compatible, tobject] using adapted

/-- The complete target module shape is derived from successful production
lowering and adaptation. In particular the external occupies index 0 and the
exported definition occupies unified index 1. -/
theorem natAddAdaptedModuleShape
    {source : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (adapted : FirTalos.adapt source = .ok target) :
    target.wasmModule = {
      funcs := [{
        params := [.i32, .i32]
        locals := [.i32]
        results := [.i32]
        body := [.localGet 0, .localGet 1, .call 0, .localSet 2,
          .localGet 2, .ret] }]
      imports := [{
        module := "lean.extern"
        name := (``Nat.add).toString
        params := [.i32, .i32], results := [.i32] }]
      exports := [{ name := natAddDeclaration.name.toString, funcIdx := 1 }] } := by
  obtain ⟨function, functions, functionAdapted⟩ :=
    natAddAdaptedFunctionOfCanonicalAbi lowered canonical
  obtain ⟨actual, imp, actualFunctions, name, _, imported, imports, _, _, exports⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  have same := Array.singleton_inj.mp (actualFunctions.symm.trans functions)
  subst actual
  have importEq := Except.ok.inj
    (imported.symm.trans (natAddExternalImportOfCanonicalAbi canonical))
  obtain ⟨dispatch, descriptors, initializers, globals, memory, dataSegments⟩ :=
    natAddLoweringMetadataOfLowerSupported lowered
  have cacheEmpty := (natAddValidateModuleIffCacheEmptyOfCanonicalAbi lowered canonical).1
    (FirTalos.Correctness.adapt_source_valid adapted)
  obtain ⟨targetFunctions, mapped, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout adapted
  have targetFunctionsEq : targetFunctions = [{
      params := [.i32, .i32], locals := [.i32], results := [.i32]
      body := [.localGet 0, .localGet 1, .call 0, .localSet 2,
        .localGet 2, .ret] }] := by
    simpa [functions, functionAdapted, Bind.bind, Except.bind,
      pure, Except.pure] using mapped.symm
  rw [layout, targetFunctionsEq]
  simp [imports, importEq, exports, functions, name, memory, globals,
    FirTalos.importDecl, FirTalos.globalDecls, Module.cacheGlobalKinds,
    initializers, cacheEmpty, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]

private theorem binaryImportReturnTargetValid (exportName importName : String) :
    ({
      funcs := [{
        params := [.i32, .i32]
        locals := [.i32]
        results := [.i32]
        body := [.localGet 0, .localGet 1, .call 0, .localSet 2,
          .localGet 2, .ret] }]
      imports := [{
        module := "lean.extern"
        name := importName
        params := [.i32, .i32], results := [.i32] }]
      exports := [{ name := exportName, funcIdx := 1 }]
    } : Wasm.Module).validate = .ok () := by
  with_unfolding_all rfl

/-- Successful production lowering, canonical source ABI recognition and the
remaining cache-collector equation are sufficient for actual adaptation.
Target validation is discharged before any runtime input is supplied. -/
theorem natAddAdaptationOfCanonicalAbiAndCacheEmpty
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (cacheEmpty : cachedDeclarationNames natAddProgram = #[]) :
    ∃ target, FirTalos.adapt source = .ok target := by
  obtain ⟨function, functions, functionAdapted⟩ :=
    natAddAdaptedFunctionOfCanonicalAbi lowered canonical
  obtain ⟨actual, imp, actualFunctions, name, _, imported, imports, _, _, exports⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  have same := Array.singleton_inj.mp (actualFunctions.symm.trans functions)
  subst actual
  have importEq := Except.ok.inj
    (imported.symm.trans (natAddExternalImportOfCanonicalAbi canonical))
  obtain ⟨dispatch, descriptors, initializers, globals, memory, dataSegments⟩ :=
    natAddLoweringMetadataOfLowerSupported lowered
  have validated := (natAddValidateModuleIffCacheEmptyOfCanonicalAbi lowered canonical).2
    cacheEmpty
  have targetValidated := binaryImportReturnTargetValid
    natAddDeclaration.name.toString (``Nat.add).toString
  simp [FirTalos.adapt, validated, functions, functionAdapted, imports, importEq,
    exports, name, memory, globals, FirTalos.importDecl, FirTalos.globalDecls,
    Module.cacheGlobalKinds, initializers, cacheEmpty, FirTalos.abiKind,
    FirTalos.valueType, AbiKind.valueType, targetValidated,
    Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets
