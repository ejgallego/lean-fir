import FirTalos.Binary.ReachPanicWorld

set_option autoImplicit false

namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32}

private theorem reportPanic_observed_message
    {q : Spec.Request .bits32} {rt : Spec.Runtime .bits32}
    {raw : Spec.Value .bits32} {heap : Spec.Heap .bits32}
    {argsObs : Array (Spec.ObservableValue .bits32)}
    (reported : Spec.reportPanic q rt = .ok (.ok raw heap rt.world none))
    (observedArgs : q.args.mapM (Spec.observe rt.heap) = .ok argsObs) :
    ∃ message, argsObs.back? = some (.string message) := by
  unfold Spec.reportPanic at reported
  simp only [Bind.bind, Except.bind, pure, Except.pure] at reported
  split at reported
  · rename_i argsTail value msg argsShape
    have argsArray : q.args = #[.erased, value, msg] := by
      apply Array.toList_inj.mp
      simpa using argsShape
    split at reported
    · rename_i paramsTail first inst text paramsShape
      split at reported
      · cases reported
      · rename_i guardRun guardValue guardShape
        split at reported
        · cases reported
        · rename_i locRun loc locShape
          split at reported
          · cases reported
          · rename_i liveRun cell liveShape
            split at reported
            · rename_i objectValue message messageShape
              have messageLoc : msg.loc? = some loc := by
                cases hLoc : msg.loc? with
                | none => simp [Spec.need, hLoc] at locShape
                | some l =>
                  simp [Spec.need, hLoc] at locShape
                  subst loc
                  rfl
              have messageValue : msg = .object (.heap loc) := by
                cases msg with
                | erased => simp [Spec.Value.loc?] at messageLoc
                | scalar value => simp [Spec.Value.loc?] at messageLoc
                | object ref =>
                  cases ref with
                  | tagged n bound => simp [Spec.Value.loc?] at messageLoc
                  | heap l =>
                    simp only [Spec.Value.loc?, Option.some.injEq] at messageLoc
                    subst l
                    rfl
              have locCell := (Spec.live_ok liveShape).1
              have locLt : loc < rt.heap.size :=
                (Array.getElem?_eq_some_iff.mp locCell).1
              have messageObservedAt :
                  Spec.observeAt rt.heap.size rt.heap msg = .ok (.string message) := by
                cases heapSize : rt.heap.size with
                | zero =>
                  simp [heapSize] at locLt
                | succ depth =>
                  rw [messageValue]
                  simp only [Spec.observeAt, liveShape, Bind.bind, Except.bind,
                    pure, Except.pure]
                  rw [messageShape]
              have messageObserved : Spec.observe rt.heap msg = .ok (.string message) := by
                simpa [Spec.observe] using messageObservedAt
              have argsObservedList :
                  List.mapM (Spec.observe rt.heap) q.args.toList = .ok argsObs.toList := by
                have h := Array.toList_mapM (f := Spec.observe rt.heap) (xs := q.args)
                rw [observedArgs] at h
                exact h.symm
              rw [argsArray] at argsObservedList
              have hMapForall : List.Forall₂
                  (fun x y => Spec.observe rt.heap x = .ok y)
                  [.erased, value, msg] argsObs.toList := by
                apply List.mapM_eq_ok_iff_forall₂.mp
                simpa using argsObservedList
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
                            | cons hMsg rest =>
                              cases rest
                              exact hMsg
                      have hOut2 : out2 = .string message :=
                        Except.ok.inj (hMsgObserved.symm.trans messageObserved)
                      have argsObservedShape : argsObs = #[out0, out1, out2] := by
                        apply Array.toList_inj.mp
                        simpa using hOutList
                      exact ⟨message, by simp [argsObservedShape, hOut2]⟩
                    | cons out3 rest => simp [hOutList] at hMapForall
            · cases reported
    · cases reported
  · cases reported

/-- A successful panicCore call appends one public event, and its observation
is the message carried by the call's last logical argument. -/
theorem panicCore_observed_append
    {q : Spec.Request .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    {decl : Spec.Decl}
    (found : m.program.findDecl? q.name = some decl)
    (external : decl.value = .extern q.attr)
    (panic : Spec.isPanicCore q.name q.attr = true)
    (run : Spec.external src q rt = .ok (rt', v)) :
    ∃ (e : Spec.Event .bits32) (msg : String),
      Spec.publicTrace m rt'.trace = (Spec.publicTrace m rt.trace).push e ∧
      e.name = q.name ∧ observed m e = .report msg := by
  obtain ⟨raw, heap, argsObs, resultObs, hReport, _, _, hArgsObserved,
    _, _, _, _, hTrace⟩ := panicCore_external_report (src := src) panic run
  obtain ⟨msg, hMsg⟩ := reportPanic_observed_message hReport hArgsObserved
  let e : Spec.Event .bits32 := ⟨q.name, argsObs, resultObs, rt.world, none⟩
  have hPublic : Spec.isPublic m e = true := by
    simp [e, Spec.isPublic, found, external, panic]
  have hTracePublic : Spec.publicTrace m rt'.trace =
      (Spec.publicTrace m rt.trace).push e := by
    rw [hTrace]
    simp [Spec.publicTrace, e, hPublic]
  have hObserved : observed m e = .report msg := by
    simp [observed, e, found, external, panic, hMsg]
  exact ⟨e, msg, hTracePublic, rfl, hObserved⟩

end FirTalos.Linking.SourceFailure
