import FirBlueprint.Targets.UnifiedUnderapplicationDispatch

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private adaptedCallSet from FirBlueprint.Targets.UnifiedUnderapplicationDispatch

/-- Purely static recovery of the `partialApply` runtime call index emitted by
an underapplication closure-dispatch branch, without execution assumptions. -/
theorem underapplication_callIndex
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure}
    {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    {parameterKinds : Array AbiKind} {fixed resultIndex : Nat}
    {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (compiled : compileLetValue context decl = .ok source)
    (adaptedCode : instructions sm sf labels source = .ok code)
    (selectedTarget : target ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (parameters : declarationParameterKinds? context.program target = some parameterKinds)
    (under : fixed + site.argumentKinds.size < parameterKinds.size)
    (heapResult : site.resultKind = .object ∨ site.resultKind = .tobject)
    (argumentsRefine : kindsRefine site.argumentKinds
      (parameterKinds.extract fixed (fixed + site.argumentKinds.size)) = true)
    (resultFound : findFVar? (functionBindings sf) decl.fvarId = some resultIndex) :
    ∃ id,
      callIndex? sm (.runtime (.partialApply target.name parameterKinds.size
        (fixed + site.argumentKinds.size)
        (parameterKinds.extract 0 (fixed + site.argumentKinds.size))
        site.resultKind)) = some id := by
  have expected : compileLetValue context decl =
      .ok (compileClosureDispatch context decl.fvarId site.closureId
        site.resultKind site.argumentCode site.argumentKinds) := by
    simp [compileLetValue, letValueKind, site.valueEq, site.kindEq, site.closureCompiled,
      site.argumentsCompiled, site.nonempty, Bind.bind, Except.bind, pure, Except.pure]
  rw [expected] at compiled
  cases Except.ok.inj compiled
  obtain ⟨rows, rowsEq⟩ := spec.saturatedClosureCandidateAdapterResolver site adaptedCode
  have candidateMem :=
    underapplicationCandidate_mem (resultId := decl.fvarId) (closureId := site.closureId)
      (argumentCode := site.argumentCode)
      selectedTarget parameters site.argumentKinds_nonempty under
      (kindsLeanCompatible_of_kindsRefine argumentsRefine) heapResult
  rw [rowsEq] at candidateMem
  obtain ⟨row, _, rowSourceEq⟩ := List.mem_map.mp candidateMem
  have adapted := row.bodyAdapted
  rw [rowSourceEq] at adapted
  obtain ⟨_, id, _, callFound, _⟩ := adaptedCallSet adapted resultFound
  exact ⟨id, callFound⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
