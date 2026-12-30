import FirTalos.HostedPanicCall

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
  cases hArgs : req.args.toList with
  | nil => rw [hArgs] at reported; cases reported
  | cons arg rest =>
      rw [hArgs] at reported
      cases arg with
      | erased =>
          cases rest with
          | nil => cases reported
          | cons value rest =>
              cases rest with
              | nil => cases reported
              | cons msg rest =>
                  cases rest with
                  | cons _ _ => cases reported
                  | nil =>
                      cases hParams : req.params.toList with
                      | nil => rw [hParams] at reported; cases reported
                      | cons first paramsRest =>
                          rw [hParams] at reported
                          cases paramsRest with
                          | nil => cases reported
                          | cons inst paramsRest =>
                              cases paramsRest with
                              | nil => cases reported
                              | cons text paramsRest =>
                                  cases paramsRest with
                                  | cons _ _ => cases reported
                                  | nil =>
                                      obtain ⟨_, hBorrow, reported⟩ := Spec.bind_ok reported
                                      have hBorrowFlags : (inst.borrow && !text.borrow) = true := by
                                        unfold Spec.ensure at hBorrow
                                        split at hBorrow <;> simp_all
                                      have hInstBorrow : inst.borrow = true :=
                                        (Bool.and_eq_true _ _).mp hBorrowFlags |>.1
                                      have hTextOwned : text.borrow = false := by
                                        have h := (Bool.and_eq_true _ _).mp hBorrowFlags |>.2
                                        cases hText : text.borrow <;> simp_all
                                      obtain ⟨loc, hNeed, reported⟩ := Spec.bind_ok reported
                                      have hLoc : msg.loc? = some loc := by
                                        cases hValue : msg.loc? with
                                        | none => simp [Spec.need, hValue] at hNeed
                                        | some l =>
                                            simp [Spec.need, hValue] at hNeed
                                            subst loc
                                            rfl
                                      obtain ⟨cell, hLive, reported⟩ := Spec.bind_ok reported
                                      cases hObject : cell.object with
                                      | string message =>
                                          rw [hObject] at reported
                                          obtain ⟨retained, hRetained, reported⟩ :=
                                            Spec.bind_ok reported
                                          obtain ⟨heap, hReleased, reported⟩ :=
                                            Spec.bind_ok reported
                                          simp only [pure, Except.pure, Except.ok.injEq] at reported
                                          have hArgsArray : req.args = #[.erased, value, msg] := by
                                            rw [← Array.toArray_toList (xs := req.args), hArgs]
                                          have hParamsArray : req.params = #[first, inst, text] := by
                                            rw [← Array.toArray_toList (xs := req.params), hParams]
                                          exact ⟨value, msg, first, inst, text, loc, cell, message,
                                            retained, heap, hArgsArray, hParamsArray, hInstBorrow,
                                            hTextOwned, hLoc, hLive, hObject, hRetained, hReleased,
                                            reported.symm⟩
                                      | _ => rw [hObject] at reported; cases reported
      | scalar _ => cases reported
      | object _ => cases reported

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
  cases hOutList : argsObs.toList with
  | nil => simp [hOutList] at hMapForall
  | cons out0 rest =>
      cases rest with
      | nil => simp [hOutList] at hMapForall
      | cons out1 rest =>
          cases rest with
          | nil => simp [hOutList] at hMapForall
          | cons out2 rest =>
              cases rest with
              | nil =>
                  have hMsgObserved : Spec.observe rt.heap msg = .ok out2 := by
                    rw [hOutList] at hMapForall
                    cases hMapForall with
                    | cons _ rest =>
                        cases rest with
                        | cons _ rest =>
                            cases rest with
                            | cons hMsg rest => cases rest; exact hMsg
                  have hOut2 : out2 = .string message :=
                    Except.ok.inj (hMsgObserved.symm.trans messageObserved)
                  have hArray : argsObs = #[out0, out1, .string message] := by
                    apply Array.toList_inj.mp
                    simpa [hOut2] using hOutList
                  simp [hArray]
              | cons _ _ => simp [hOutList] at hMapForall

end FirTalos.HostedSteps
