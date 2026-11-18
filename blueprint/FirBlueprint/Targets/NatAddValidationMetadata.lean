import FirBlueprint.Targets.NatAddGeneratedModule

/-!
The module metadata selected by actual Nat-add lowering. The initializer row
remains the production cache-name calculation; this theorem does not assume or
assert that the partial cache traversal returns an empty table.
-/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets

/-- Successful lowering fixes every ancillary module-shape field. The exact
initializer calculation is retained independently of any cache-emptiness proof. -/
theorem natAddLoweringMetadataOfLowerSupported
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) :
    source.closureDispatch = #[] ∧ source.closureDescriptors = #[] ∧
      source.initializers = cachedDeclarationNames natAddProgram ∧
      source.globals = #[] ∧ source.memory = none ∧ source.dataSegments = #[] := by
  have ordinary := LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  obtain ⟨function, _, functions, _, body, _, _, _, _, _⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  have operations : collectRuntimeOps source.functions = #[] := by
    rw [functions]
    simp [collectRuntimeOps, collectRuntimeOpsFrom, body, natAddSymbolicBody,
      collectRuntimeOpsFrom.collectInstruction]
  have compiledFunctions := LoweredInternalDeclaration.functions_of_lower ordinary
  change natAddProgram.decls.filterMapM
      (lowerDeclWithClosureCandidates natAddProgram
        (cachedDeclarationNames natAddProgram) none) = .ok source.functions at compiledFunctions
  unfold lower lowerWithClosureTargetFilter at ordinary
  simp only [Option.map, compiledFunctions, Bind.bind, Except.bind, operations] at ordinary
  simp only [Array.all_empty, ↓reduceIte] at ordinary
  split at ordinary
  · contradiction
  · simp only [pure, Except.pure, Except.ok.injEq] at ordinary
    simpa [collectClosureDispatch, collectClosureDescriptors] using
      congrArg (fun module : Fir.Wasm.Module =>
        (module.closureDispatch, module.closureDescriptors, module.initializers,
          module.globals, module.memory, module.dataSegments)) ordinary.symm

end FirBlueprint.Targets
