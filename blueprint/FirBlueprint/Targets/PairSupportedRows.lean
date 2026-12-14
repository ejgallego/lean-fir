import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairValidation
import FirBlueprint.Targets.PairProjectRow
import FirBlueprint.Targets.PairCallerLowering
import FirTalos.ConcreteSupportedExportCorrectness

/-! Static row classification for any `ConcreteSupportedFunction` of
`PairProgram.Invocation.source`. Both declarations lower through the general
schedule-parametric lemmas without fixing `schedule`, yielding exact
correlated alternatives for the declaration, source code, symbolic function,
result kind, and local-kind row. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.Wasm
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- Any successful supported lowering of `q.source` emits exactly the
projection and entry function rows for `q.first` and `q.steps`. -/
theorem lowered_functions
    {sym : Fir.Wasm.Module}
    (lowered : Fir.Wasm.lowerSupported q.source = .ok sym) :
    sym.functions = #[projectRow q.first, entryRow q.steps] := by
  have hSource : q.source = program q.first q.steps := rfl
  have hValid := pair_validated q.first q.steps
  have hCache := pair_cache q.first q.steps
  have hProj := pair_project_lowered_steps q.first q.steps
  have hEntry := pair_entry_lowered_steps q.first q.steps
  have hDecls :
      (program q.first q.steps).decls.filterMapM
          (lowerDeclWithClosureCandidates (program q.first q.steps) #[] none) =
        .ok #[projectRow q.first, entryRow q.steps] := by
    change ([project q.first, entry q.steps].toArray.filterMapM _) = _
    rw [List.filterMapM_toArray]
    simp only [List.filterMapM_cons, List.filterMapM_nil, hProj, hEntry,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  rw [hSource] at lowered
  unfold Fir.Wasm.lowerSupported at lowered
  rw [hValid] at lowered
  simp only [lower, lowerWithClosureTargetFilter, hCache, Option.map_none,
    hDecls, Bind.bind, Except.bind] at lowered
  cases hAbi : (collectRuntimeOps #[projectRow q.first, entryRow q.steps]).all
      RuntimeOp.abiWellFormed with
  | false =>
      simp [hAbi] at lowered
  | true =>
      simp only [hAbi, ↓reduceIte] at lowered
      split at lowered
      · rename_i mod hMod
        split at hMod
        · cases hMod
        · simp only [pure, Except.pure] at hMod lowered
          cases hMod
          cases lowered
          rfl
      · cases lowered

/-- Every `ConcreteSupportedFunction` of `q.source` has effective result kind
`.tobject` and matches either the `project` row or the `entry` row across its
declaration, body code, lowered symbolic function, and local-kind context. -/
theorem supported_rows
    {ctx : Fir.Wasm.Context} {code : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction q.source ctx code sym fn target hosts) :
    spec.sourceResultKind = .tobject ∧
    ((spec.sourceDeclaration = project q.first ∧
        code = .return (if q.first then x else y) ∧
        fn = projectRow q.first ∧
        ctx.localKinds = [(x, .tobject), (y, .tobject)]) ∨
      (spec.sourceDeclaration = entry q.steps ∧
        code = body q.steps ∧
        fn = entryRow q.steps ∧
        ctx.localKinds = [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)])) := by
  have hDeclMem : spec.sourceDeclaration ∈ q.source.decls := by
    obtain ⟨_, idx, inBounds, selected, _⟩ :=
      Array.find?_eq_some_iff_getElem.mp spec.sourceDeclarationFound
    rw [← selected]
    exact Array.getElem_mem inBounds
  have hDeclCases :
      spec.sourceDeclaration = project q.first ∨ spec.sourceDeclaration = entry q.steps := by
    simpa [Invocation.source, program] using hDeclMem
  have hFnMem : fn ∈ sym.functions := by
    obtain ⟨inBounds, eq⟩ := Array.getElem?_eq_some_iff.mp spec.sourceFunctionFound
    rw [← eq]
    exact Array.getElem_mem inBounds
  have hFnCases : fn = projectRow q.first ∨ fn = entryRow q.steps := by
    rw [q.lowered_functions spec.lowered] at hFnMem
    simpa using hFnMem
  have hResSel := spec.sourceResultSelected
  have hBody := spec.sourceDeclarationBody
  have hName := spec.sourceFunctionName
  have hLocals := spec.localKindsExact
  rcases hDeclCases with hDecl | hDecl
  · rw [hDecl, project_effective_result q.first] at hResSel
    have hRes : spec.sourceResultKind = .tobject := (Option.some.inj hResSel).symm
    rw [hDecl] at hBody hName
    have hCode : code = .return (if q.first then x else y) := by
      change LCNF.DeclValue.code (.return (if q.first then x else y)) = .code code at hBody
      exact (LCNF.DeclValue.code.inj hBody).symm
    have hFn : fn = projectRow q.first := by
      rcases hFnCases with hEq | hEq
      · exact hEq
      · rw [hEq] at hName
        change (`main : Name) = `project at hName
        exact absurd hName (by decide)
    have hCtx : ctx.localKinds = [(x, .tobject), (y, .tobject)] := by
      rw [hLocals, hFn]
      rfl
    exact ⟨hRes, .inl ⟨hDecl, hCode, hFn, hCtx⟩⟩
  · rw [hDecl, entry_effective_result q.steps] at hResSel
    have hRes : spec.sourceResultKind = .tobject := (Option.some.inj hResSel).symm
    rw [hDecl] at hBody hName
    have hCode : code = body q.steps := by
      change LCNF.DeclValue.code (body q.steps) = .code code at hBody
      exact (LCNF.DeclValue.code.inj hBody).symm
    have hFn : fn = entryRow q.steps := by
      rcases hFnCases with hEq | hEq
      · rw [hEq] at hName
        change (`project : Name) = `main at hName
        exact absurd hName (by decide)
      · exact hEq
    have hCtx : ctx.localKinds = [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)] := by
      rw [hLocals, hFn]
      rfl
    exact ⟨hRes, .inr ⟨hDecl, hCode, hFn, hCtx⟩⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
