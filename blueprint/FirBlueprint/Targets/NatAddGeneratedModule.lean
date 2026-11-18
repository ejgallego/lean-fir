import FirBlueprint.Targets.NatAddGeneratedBody
import FirTalos.ConcreteExternalAlignment
import FirTalos.ConcreteExportRows

/-!
# Generated module rows of the actual Nat-add capture

The sole hypothesis is successful production lowering. It determines the
generated function and external import rows, body, runtime metadata and export.
-/

open Lean Lean.Compiler Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets

private theorem natAddFunctionRowOfLowering {source : Fir.Wasm.Module}
    (lowered : lower natAddProgram = .ok source) :
    ∃ function, source.functions = #[function] ∧
      Nonempty (LoweredInternalDeclaration natAddProgram
        (cachedDeclarationNames natAddProgram) natAddDeclaration
        (.let natAddCall (.return natAddCall.fvarId)) function) := by
  have functions := LoweredInternalDeclaration.functions_of_lower lowered
  have externalNone : lowerDecl natAddProgram (cachedDeclarationNames natAddProgram)
      natAddExternalDeclaration = .ok none := by
    simp [lowerDecl, lowerDeclWithClosureCandidates, natAddCaptureBody.2.2.2,
      pure, Except.pure]
  cases selected : lowerDecl natAddProgram (cachedDeclarationNames natAddProgram)
      natAddDeclaration with
  | error error =>
    simp [natAddCaptureSignatures.1, Array.filterMapM, selected,
      Bind.bind, Except.bind, pure, Except.pure] at functions
  | ok result =>
    obtain ⟨function, rfl⟩ := lowerDecl_some_of_code natAddCaptureBody.1 selected
    refine ⟨function, ?_, LoweredInternalDeclaration.exists_of_lowerDecl
      natAddCaptureBody.1 selected⟩
    simpa [natAddCaptureSignatures.1, Array.filterMapM, selected, externalNone,
      Bind.bind, Except.bind, pure, Except.pure] using functions.symm

private theorem natAddExternalSuffixOfLowering {source : Fir.Wasm.Module}
    (lowered : lower natAddProgram = .ok source) :
    ∃ imp, externalImport natAddExternalDeclaration = .ok imp ∧
      source.imports =
        (collectRuntimeOps source.functions).mapIdx runtimeImport ++ #[imp] ∧
      imp.key = .external ``Nat.add := by
  obtain ⟨externals, importsEq, externalEq⟩ :=
    LoweredInternalDeclaration.imports_of_lower lowered
  cases imported : externalImport natAddExternalDeclaration with
  | error error =>
    simp [natAddCaptureSignatures.1, natAddCaptureBody.1,
      natAddCaptureBody.2.2.2, Array.filterMapM, imported,
      Bind.bind, Except.bind, pure, Except.pure] at externalEq
  | ok imp =>
    have table : externals = #[imp] := by
      simpa [natAddCaptureSignatures.1, natAddCaptureBody.1,
        natAddCaptureBody.2.2.2, Array.filterMapM, imported,
        Bind.bind, Except.bind, pure, Except.pure] using externalEq.symm
    refine ⟨imp, rfl, ?_, ?_⟩
    · simpa [table] using importsEq
    · simpa [natAddCaptureSignatures.2.2.1] using (externalImport_metadata imported).1

private theorem runtimeOperationsOfLower {program : Fir.LeanIR.ImpureProgram}
    {source : Fir.Wasm.Module} (lowered : lower program = .ok source) :
    source.runtimeOperations = collectRuntimeOps source.functions := by
  have functions := LoweredInternalDeclaration.functions_of_lower lowered
  change program.decls.filterMapM
      (lowerDeclWithClosureCandidates program (cachedDeclarationNames program) none) =
      .ok source.functions at functions
  unfold lower lowerWithClosureTargetFilter at lowered
  simp only [Option.map, functions, Bind.bind, Except.bind] at lowered
  by_cases operations :
      (collectRuntimeOps source.functions).all RuntimeOp.abiWellFormed = true
  · simp only [operations, ↓reduceIte] at lowered
    split at lowered
    · contradiction
    · simp only [pure, Except.pure, Except.ok.injEq] at lowered
      exact (congrArg Fir.Wasm.Module.runtimeOperations lowered).symm
  · simp [operations] at lowered

/-- Successful actual lowering determines both singleton rows, the exact body,
the sole export and empty runtime-operation metadata. -/
theorem natAddGeneratedModuleOfLowerSupported
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) :
    ∃ function imp, source.functions = #[function] ∧
      function.name = natAddDeclaration.name ∧ function.body = natAddSymbolicBody ∧
      externalImport natAddExternalDeclaration = .ok imp ∧ source.imports = #[imp] ∧
      imp.key = .external ``Nat.add ∧ source.runtimeOperations = #[] ∧
      source.exports = #[natAddDeclaration.name] := by
  have ordinary := LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  obtain ⟨function, functions, ⟨row⟩⟩ := natAddFunctionRowOfLowering ordinary
  have bodyEq := natAddBodyOfCompileCode row.context rfl row.compileCode
  have operations : collectRuntimeOps source.functions = #[] := by
    rw [functions]
    simp [collectRuntimeOps, collectRuntimeOpsFrom, bodyEq, natAddSymbolicBody,
      collectRuntimeOpsFrom.collectInstruction]
  obtain ⟨imp, imported, imports, key⟩ := natAddExternalSuffixOfLowering ordinary
  refine ⟨function, imp, functions, row.sourceFunctionName, bodyEq, imported, ?_,
    key, ?_, ?_⟩
  · simpa [operations] using imports
  · rw [runtimeOperationsOfLower ordinary, operations]
  · rw [lower_exports_eq_functionNames ordinary, functions]
    simp [row.sourceFunctionName]

end FirBlueprint.Targets
