import FirTalos.ConcreteResidualLocalAlignment
import FirTalos.ConcreteStructuredValidation

open Lean Lean.Compiler Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Any parameter bound by `addSupportedDeclarationParams?` for a generated
internal declaration resolves in the declaration's exact compiler context to
`.localGet id` with the same ABI kind. -/
theorem generated_parameter_local
    {p : Fir.LeanIR.ImpureProgram}
    {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context}
    {src : LCNF.Code .impure}
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {target : AdaptedModule}
    {locals : LocalKinds}
    {id : FVarId}
    {kind : AbiKind}
    (row : ConcreteGeneratedInternalDeclaration p d ctx src sm sf target)
    (hParams : addSupportedDeclarationParams? p d = some locals)
    (hFound : findLocalKind? locals id = some kind) :
    getLocal ctx id = .ok (.localGet id, kind) := by
  have hLowered : addDeclarationParams p d = .ok locals :=
    addSupportedDeclarationParams?_lowered hParams
  have hEq : row.parameterLocals = locals :=
    Except.ok.inj (row.parametersAdded.symm.trans hLowered)
  have hRev : findLocalKind? locals.reverse id = some kind :=
    findLocalKind?_reverse_eq_some (addSupportedDeclarationParams?_namesNodup hParams) hFound
  have hParamsList : sf.params.toList = locals.reverse := by
    simpa [hEq] using congrArg Array.toList row.sourceParameters
  have hBindings : findLocalKind? (functionBindings sf) id = some kind := by
    unfold functionBindings
    rw [hParamsList]
    exact findLocalKind?_append_eq_some hRev
  unfold getLocal
  rw [row.localKindsExact, hBindings]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
