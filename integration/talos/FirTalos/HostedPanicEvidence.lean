module

public import FirTalos.HostedPanicCall

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

/-- Invert a successful `reportPanic` call into its ABI shape and the exact
heap operations that produced the reply. -/
theorem reportPanic_success_inv
    (req : Spec.Request .bits32) (rt : Spec.Runtime .bits32)
    (rep : Spec.Reply .bits32)
    (reported : Spec.reportPanic req rt = .ok rep) :
    ∃ (value msg : Spec.Value .bits32) (first inst text : Spec.Param)
      (loc : Spec.Location) (cell : Spec.HeapCell .bits32) (message : String)
      (retained heap : Spec.Heap .bits32),
      req.args = #[.erased, value, msg] ∧
      req.params = #[first, inst, text] ∧
      inst.borrow = true ∧ text.borrow = false ∧
      msg.loc? = some loc ∧ Spec.live rt.heap loc = .ok cell ∧
      cell.object = .string message ∧
      Spec.retains rt.heap value = .ok retained ∧
      Spec.release retained msg = .ok heap ∧
      rep = .ok value heap rt.world none := by
  unfold Spec.reportPanic at reported
  split at reported <;> try contradiction
  rename_i value msg args
  split at reported <;> try contradiction
  rename_i first inst text params
  obtain ⟨_, flags, reported⟩ := Spec.bind_ok reported
  obtain ⟨borrow, owned⟩ := Bool.and_eq_true _ _ |>.mp (Spec.ensure_ok flags)
  obtain ⟨loc, at_, reported⟩ := Spec.bind_ok reported
  obtain ⟨cell, live, reported⟩ := Spec.bind_ok reported
  split at reported <;> try contradiction
  rename_i message string
  obtain ⟨retained, retain, reported⟩ := Spec.bind_ok reported
  obtain ⟨heap, release, reported⟩ := Spec.bind_ok reported
  refine ⟨value, msg, first, inst, text, loc, cell, message, retained, heap,
    ?_, ?_, borrow, by simpa using owned, Spec.need_ok at_, live, string,
    retain, release, (Except.ok.inj reported).symm⟩
  · rw [← Array.toArray_toList (xs := req.args), args]
  · rw [← Array.toArray_toList (xs := req.params), params]

/-- If the request's third argument is observed as a string, that string is
the final observable in the successful argument observation. -/
theorem reportPanic_observed_message
    (req : Spec.Request .bits32) (rt : Spec.Runtime .bits32)
    (value msg : Spec.Value .bits32) (message : String)
    (argsObs : Array (Spec.ObservableValue .bits32))
    (argsShape : req.args = #[.erased, value, msg])
    (messageObserved : Spec.observe rt.heap msg = .ok (.string message))
    (observedArgs : req.args.mapM (Spec.observe rt.heap) = .ok argsObs) :
    argsObs.back? = some (.string message) := by
  have hList : List.mapM (Spec.observe rt.heap) req.args.toList = .ok argsObs.toList := by
    have h := Array.toList_mapM (f := Spec.observe rt.heap) (xs := req.args)
    rw [observedArgs] at h
    exact h.symm
  have hMapForall : List.Forall₂
      (fun x y => Spec.observe rt.heap x = .ok y)
      [.erased, value, msg] argsObs.toList := by
    apply List.mapM_eq_ok_iff_forall₂.mp
    simpa [argsShape] using hList
  generalize shape : argsObs.toList = xs at hMapForall
  cases hMapForall with
  | cons _ tail =>
    cases tail with
    | cons _ tail =>
      cases tail with
      | cons last tail =>
        cases tail
        rw [← Array.toArray_toList (xs := argsObs), shape]
        exact congrArg some (Except.ok.inj (last.symm.trans messageObserved))

end FirTalos.HostedSteps
