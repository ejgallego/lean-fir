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

private theorem source_runtime_operations
    {module : Fir.Wasm.Module} (valid : validateModule module = .ok ()) :
    ∀ op, op ∈ collectRuntimeOps module.functions ↔ op ∈ module.runtimeOperations := by
  exact validateModule_runtimeOps_cover valid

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
            collectRuntimeOps (module.functions.push ResidentPanicReport.panicFunction) := member
        obtain ⟨function, functionMem, calls⟩ := callsRuntime_of_collectRuntimeOps opMember
        rcases Array.mem_push.mp functionMem with old | panic
        · exact (source_runtime_operations valid _).1
            (collectRuntimeOps_of_callsRuntime old calls)
        · subst function
          simp [CallsRuntime, CallsRuntimeOne, ResidentPanicReport.panicFunction] at calls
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
