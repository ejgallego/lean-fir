import FirBlueprint.Targets.PapPadCache
import FirBlueprint.Targets.PapPadValidate
import FirBlueprint.Targets.PapPadLower
import FirBlueprint.Targets.PapPadIndex
import FirBlueprint.Targets.PapPadNumeric
import FirBlueprint.Targets.PapPadFunctions
import FirBlueprint.Targets.PapPadProject
import FirBlueprint.Targets.PapPadBridge

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- Moving the caller before a list of projections preserves the exact
filtered imports. Only shadowing of the chosen name is excluded here. -/
theorem padded_lower (q : Invocation) (extras : List (Name × Bool))
    (fresh : `project ∉ extras.map Prod.fst) :
    let prog := resumeFilteredProgram q.first q.steps extras
    lowerSupportedWithClosureTargets prog (targets prog) = .ok (paddedModule q extras) := by
  exact lowerSupportedWithClosureTargets_resumeFilteredProgram_of_functions q extras _
    (validateSupported_of_wasmSupported _
      (wasmSupported_resumeFilteredProgram q.first q.steps extras fresh))
    (resumeFilteredProgram_decls_lowered q extras fresh)
    (collectRuntimeOps_entry_pad_eq (pairRow q.steps) q.first extras)

/-- The supplied compiler indices determine all adapted functions.
Projection indices move, while every import index is preserved. -/
theorem padded_functions (q : Invocation) (i : ScheduleIndices q)
    (extras : List (Name × Bool)) (fresh : `project ∉ extras.map Prod.fst) :
    let sym := paddedModule q extras
    sym.functions.toList.mapM (FirTalos.function sym) =
      .ok (paddedPhysical q i extras).funcs :=
  adapt_padFunctions q extras (b := paddedBody q i extras.length)
    (filtered_numeric_of_imports q i (paddedModule q extras) rfl
      (papPad_callIndex_project q extras fresh))

/-- The compiler's only remaining check after symbolic validation is
physical validation of the predicted module. Success fixes the entire
module, including its table and memory defaults. -/
theorem padded_adapt_iff (q : Invocation) (i : ScheduleIndices q)
    (extras : List (Name × Bool)) (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst) (fresh : `project ∉ extras.map Prod.fst) :
    let sym := paddedModule q extras
    let m := paddedPhysical q i extras
    ((∃ t, FirTalos.adapt sym = .ok t) ↔ m.validate = .ok ()) ∧
    ∀ t, FirTalos.adapt sym = .ok t → t.wasmModule = m := by
  intro sym m
  have valid : validateModule sym = .ok () := padded_valid q extras distinct caller fresh
  have funcs : sym.functions.toList.mapM (FirTalos.function sym) = .ok m.funcs :=
    padded_functions q i extras fresh
  have globals : FirTalos.globalDecls sym = [] := globalDecls_padModule q extras
  have actual : FirTalos.adapt sym = (do
      match m.validate with
      | .ok _ => pure ()
      | .error msg => throw (.targetValidation msg)
      return { wasmModule := m
               sourceMap := { functionOrigins :=
                 sym.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
                 sym.functions.map (FirTalos.FunctionOrigin.definition ·.name) } }) := by
    simp only [FirTalos.adapt, valid, pure, Except.pure, Bind.bind, Except.bind, funcs, globals]
    rfl
  have same (t : FirTalos.AdaptedModule) (ok : FirTalos.adapt sym = .ok t) :
      t.wasmModule = m := by
    rw [actual] at ok
    cases checked : m.validate with
    | error err => simp only [checked, throw] at ok; cases ok
    | ok u =>
      simp only [checked, pure, Except.pure, Except.ok.injEq] at ok
      subst t
      rfl
  refine ⟨⟨?_, ?_⟩, same⟩
  · rintro ⟨t, ok⟩
    rw [← same t ok]
    exact (adapt_ok_bridge ok).2.1
  · intro checked
    rw [actual, checked]
    exact ⟨_, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
