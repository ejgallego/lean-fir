import FirBlueprint.Targets.PairInvariant
import FirTalos.Correctness.Function

/-! Source execution from inside the `project` callee through frame resumption
to the terminal returned observation. -/

open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

theorem lookup_calleeEnv_x : lookup q.calleeEnv x = some q.left := rfl

theorem lookup_calleeEnv_y : lookup q.calleeEnv y = some q.right := rfl

theorem lookup_calleeEnv_selected :
    lookup q.calleeEnv (if q.first then x else y) = some q.answer := by
  cases h : q.first
  · simpa [answer, h] using q.lookup_calleeEnv_y
  · simpa [answer, h] using q.lookup_calleeEnv_x

theorem lookupValue_calleeEnv_selected :
    lookupValue q.calleeEnv (if q.first then x else y) = .ok q.answer := by
  simp [lookupValue, q.lookup_calleeEnv_selected]

theorem lookup_resumed_r : lookup q.resumed.env r = some q.answer := rfl

theorem lookup_resumed_r_true (h : q.first = true) :
    lookup q.resumed.env r = some q.left := by
  simp [q.lookup_resumed_r, answer, h]

theorem lookup_resumed_r_false (h : q.first = false) :
    lookup q.resumed.env r = some q.right := by
  simp [q.lookup_resumed_r, answer, h]

theorem lookupValue_resumed_r : lookupValue q.resumed.env r = .ok q.answer := rfl

theorem step_inside : coreStep q.inside = .next q.yielded := by
  simp [coreStep, inside, yielded, q.lookupValue_calleeEnv_selected]

theorem step_yielded : coreStep q.yielded = .next q.resumed := rfl

theorem step_resumed : coreStep q.resumed = .next q.finished := rfl

theorem step_finished :
    coreStep q.finished = .done (ReturnedObservation q.consumed q.answer) := rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
