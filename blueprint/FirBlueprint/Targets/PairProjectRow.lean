import FirBlueprint.Targets.PairKinds
import FirBlueprint.Targets.PairResults

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

/-- The selected parameter is loaded by the projected function for any
schedule in its caller. -/
theorem pair_project_lowered_steps (first : Bool) (steps : List (Bool × Nat)) :
    lowerDeclWithClosureCandidates (program first steps) #[] none (project first) =
      .ok (some (projectRow first)) := by
  have hcode :
      compileCode
        { program := program first steps
          localKinds := [(x, .tobject), (y, .tobject)]
          cachedDeclarations := #[] }
        (.return (if first then x else y)) =
      .ok [.localGet (if first then x else y), .ret] := by
    apply compileCode_return (kind := .tobject)
    cases first <;> rfl
  have code : (project first).value = .code (.return (if first then x else y)) := rfl
  unfold lowerDeclWithClosureCandidates
  rw [code]
  simp only [project_addDeclarationParams, collectLocals, collectLocalKindInsertions,
    applyLocalKindInsertions, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
    applyEffectiveLocalKindUpdates, List.foldl_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_nil, Bind.bind, Except.bind,
    pure, Except.pure]
  rw [hcode, project_effective_result]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
