module

public import FirTalos.Binary.ReachPanicWorld

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module}

/-- A successful panicCore call appends one public event, and its observation
is the message carried by the call's last logical argument. -/
theorem ReportStep.observed_append
    {q : Spec.Request .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    {decl : Spec.Decl}
    (step : ReportStep q rt rt' v)
    (found : m.program.findDecl? q.name = some decl)
    (external : decl.value = .extern q.attr)
    (panic : Spec.isPanicCore q.name q.attr = true) :
    ∃ e : Spec.Event .bits32,
      Spec.publicTrace m rt'.trace = (Spec.publicTrace m rt.trace).push e ∧
      e.name = q.name ∧ observed m e = .report step.message := by
  let e : Spec.Event .bits32 := ⟨q.name, step.argsObs, step.resultObs, rt.world, none⟩
  have hPublic : Spec.isPublic m e = true := by
    simp [e, Spec.isPublic, found, external, panic]
  have hTracePublic : Spec.publicTrace m rt'.trace =
      (Spec.publicTrace m rt.trace).push e := by
    rw [step.trace]
    simp [Spec.publicTrace, e, hPublic]
  have hObserved : observed m e = .report step.message := by
    simp [observed, e, found, external, panic, step.last]
  exact ⟨e, hTracePublic, rfl, hObserved⟩

end FirTalos.Linking.SourceFailure
