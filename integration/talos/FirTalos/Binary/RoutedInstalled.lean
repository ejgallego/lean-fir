import Batteries.Tactic.OpenPrivate
import Fir.Wasm.RuntimeOpLaws
import Fir.Wasm.ValidateLaws
import Fir.Wasm.Emit.ResidentPanicReport
import FirTalos.Binary.CompiledAbi
import FirTalos.Binary.LinkerPlan
import FirTalos.Binary.CoreHelperStays

/-!
# Shape and operation preservation for panic-report installation

Installing report helpers extends the function list and retains the module's
initializers. If panicCore is imported, its replacement only recollects
operations from source functions and the panic body, which contains no cache
setter.
-/

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean Fir.Wasm Fir.Wasm.Emit
open private installPanic validateInput from Fir.Wasm.Emit.ResidentPanicReport
open FirTalos.Binary.CoreHelperStays (CallsRuntime CallsRuntimeOne)
open private validateModule_runtimeOps_cover
  collectRuntimeOps_of_callsRuntime callsRuntime_of_collectRuntimeOps
  from FirTalos.Binary.CoreHelperStays

private theorem installPanic_shape {module out : Fir.Wasm.Module}
    (valid : validateModule module = .ok ())
    (installed : installPanic module = .ok out) :
    out.initializers = module.initializers ∧
    (∃ extra : List Function, out.functions.toList = module.functions.toList ++ extra) ∧
    (∀ name kind, RuntimeOp.cacheSet name kind ∈ out.runtimeOperations →
      RuntimeOp.cacheSet name kind ∈ module.runtimeOperations) := by
  unfold installPanic at installed
  cases found : module.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) with
  | none =>
      simp [found] at installed
      cases installed
      exact ⟨rfl, ⟨⟨[], by simp⟩, fun _ _ h => h⟩⟩
  | some import_ =>
      by_cases signature : import_.signature = {
        params := ResidentPanicReport.panicFunction.params.map (·.2),
        results := ResidentPanicReport.panicFunction.results }
      · simp [found, signature] at installed
        cases installed
        refine ⟨rfl, ⟨⟨[ResidentPanicReport.panicFunction], by simp⟩, ?_⟩⟩
        intro name kind member
        have opMember : RuntimeOp.cacheSet name kind ∈
            collectRuntimeOpsFrom module.runtimeOperations #[ResidentPanicReport.panicFunction] := member
        have hStepNonCache : ∀ (rop : RuntimeOp) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
            rop ≠ .cacheSet name kind →
            RuntimeOp.cacheSet name kind ∈
              (collectRuntimeOpsFrom.collectInstruction st (.call (.runtime rop))).1 →
            RuntimeOp.cacheSet name kind ∈ st.1 := by
          intro rop st hNe hIn
          rw [collectRuntimeOpsFrom.collectInstruction.eq_def] at hIn
          dsimp only at hIn
          split at hIn
          · exact hIn
          · rcases Array.mem_push.mp hIn with hOld | hEq
            · exact hOld
            · exact absurd hEq.symm hNe
        unfold collectRuntimeOpsFrom at opMember
        dsimp only at opMember
        rw [← Array.foldl_toList] at opMember
        have hArr : (#[ResidentPanicReport.panicFunction] : Array Function).toList =
            [ResidentPanicReport.panicFunction] := rfl
        rw [hArr, List.foldl_cons, List.foldl_nil] at opMember
        simp only [ResidentPanicReport.panicFunction, List.foldl_cons, List.foldl_nil] at opMember
        have hIdLocal : ∀ v (st : Array RuntimeOp × Std.HashSet RuntimeOp),
            collectRuntimeOpsFrom.collectInstruction st (.localGet v) = st := by
          intro v st; rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
        have hIdDecl : ∀ (n : Name) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
            collectRuntimeOpsFrom.collectInstruction st (.call (.declaration n)) = st := by
          intro n st; rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
        have hIdRet : ∀ (st : Array RuntimeOp × Std.HashSet RuntimeOp),
            collectRuntimeOpsFrom.collectInstruction st .ret = st := by
          intro st; rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
        rw [hIdRet, hIdLocal] at opMember
        have h1 := hStepNonCache (.dec 1 false none) _ (by intro h; cases h) opMember
        rw [hIdLocal, hIdDecl, hIdLocal] at h1
        have h2 := hStepNonCache (.inc 1 true) _ (by intro h; cases h) h1
        rw [hIdLocal] at h2
        exact h2
      · simp [found, signature] at installed

theorem installed_shape {m p : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {config : ResidentPanicReport.Config}
    (valid : validateModule m = .ok ())
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    p.initializers = m.initializers ∧
    (∃ extra : List Function, p.functions.toList = m.functions.toList ++ extra) ∧
    (∀ name kind, RuntimeOp.cacheSet name kind ∈ p.runtimeOperations →
      RuntimeOp.cacheSet name kind ∈ m.runtimeOperations) := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := FirTalos.Binary.CompiledAbi.output_same (by assumption)
  have panicFacts := installPanic_shape valid (by assumption)
  rcases panicFacts with ⟨init, ⟨extra, operations⟩⟩
  rcases extra with ⟨extra, functions⟩
  exact ⟨init, ⟨⟨extra ++ [ResidentPanicReport.appendFunction d,
    ResidentPanicReport.resetFunction d], by simp [functions, Array.toList_append]⟩, operations⟩⟩

end FirTalos.RoutedOps
