import FirBlueprint.Targets.PairProgram

open Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

/-- Lowering the pair program produces the symbolic Wasm module once the
validation, cache, per-declaration lowering, runtime-operation collection, and
ABI well-formedness obligations are supplied. -/
theorem pair_lowered (first : Bool)
    (hValid : validateSupported (program first schedule) = .ok ())
    (hCached : cachedDeclarationNames (program first schedule) = #[])
    (hProject : lowerDeclWithClosureCandidates (program first schedule) #[] none (project first) =
      .ok (some (projectRow first)))
    (hEntry : lowerDeclWithClosureCandidates (program first schedule) #[] none (entry schedule) =
      .ok (some (entryRow schedule)))
    (hOps : collectRuntimeOps #[projectRow first, entryRow schedule] = operations)
    (hAbi : operations.all RuntimeOp.abiWellFormed = true) :
    lowerSupported (program first schedule) = .ok (symbolic first) := by
  rw [lowerSupported, hValid]
  simp only [lower, lowerWithClosureTargetFilter, hCached, Option.map_none]
  have hDecls :
      (program first schedule).decls.filterMapM
          (lowerDeclWithClosureCandidates (program first schedule) #[] none) =
        .ok #[projectRow first, entryRow schedule] := by
    change ([project first, entry schedule].toArray.filterMapM _) = _
    rw [List.filterMapM_toArray]
    simp only [List.filterMapM_cons, List.filterMapM_nil, hProject, hEntry,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  rw [hDecls]
  simp only [Bind.bind, Except.bind]
  rw [hOps]
  simp only [hAbi, ↓reduceIte, program, List.filterMapM_toArray, List.filterMapM_cons,
    List.filterMapM_nil, project, entry, Fir.LeanIR.InterpreterExamples.decl,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]
  have hExports : (#[projectRow first, entryRow schedule]).map (·.name) = #[`project, `main] := by
    simp [projectRow, entryRow]
  rw [hExports]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
