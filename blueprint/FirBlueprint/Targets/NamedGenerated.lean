import FirBlueprint.Targets.UnifiedFragmentAcceptance
import FirBlueprint.Targets.PipelineExport

/-! A lookup names the declaration whose code was lowered. Recover its
name and the ordinary pipeline equations from a checked compilation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry


/-- Generalized production pipeline export constructor for any named code
declaration in a checked unified compilation. Retains both the generated
internal declaration witness `row` and the canonical supported export `spec`,
the unfiltered declaration-local context (`closureCandidates? = none`), the
canonical adapter function-index offset, and the recovered declaration name. -/
theorem named_generated_export
    {p : Fir.LeanIR.ImpureProgram}
    {compiled : UnifiedCompilation}
    {name : Name}
    {d : LCNF.Decl .impure}
    {body : LCNF.Code .impure}
    {declared : AbiKind}
    (closureFlow : Fir.Wasm.closureFlowSafeProgram p = true)
    (checked : checkUnifiedCompilation p = .ok compiled)
    (found : p.findDecl? name = some d)
    (bodyEq : d.value = .code body)
    (classified : Fir.Wasm.abiKind? d.type = .ok (some declared)) :
    ∃ ctx fn,
      ∃ row : ConcreteGeneratedInternalDeclaration p d ctx body
          compiled.symbolic fn compiled.target,
      ∃ spec : ConcreteSupportedExport p ctx body
          compiled.symbolic fn compiled.target compiled.hosts name.toString,
        spec.sourceDeclaration = d ∧
        spec.targetFunction = row.targetFunction ∧
        spec.sourceResultKind = row.sourceResultKind ∧
        ctx.closureCandidates? = none ∧
        spec.targetFunctionIndex = compiled.symbolic.imports.size + spec.sourceFunctionIndex ∧
        d.name = name := by
  obtain ⟨lowered, _, adapted, resolved⟩ := compilationEquations checked
  obtain ⟨ctx, fn, row, spec, selected, sameFn, sameKind, layout, index, named⟩ :=
    canonical_generated_export closureFlow lowered adapted resolved found bodyEq classified
  exact ⟨ctx, fn, row, spec, selected, sameFn, sameKind, by rw [layout], index, named⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
