import FirTalos.Binary.ReachPanicWorld

set_option autoImplicit false

namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32}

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
  obtain ⟨_, _, argsObs, resultObs, msg, _, _, _, _, hMsg, _, _, _, _, hTrace⟩ :=
    panicCore_external_report (src := src) panic run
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
