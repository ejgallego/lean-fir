import FirTalos.Binary.ReachQuiet

/-! A reached panicCore request uses the source reporting protocol, which
returns the borrowed default in the caller's world and appends its visible
report event. -/

set_option autoImplicit false

namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
  {π : Spec.ExclusivityPolicy .bits32} {entry : Name} {input : SourceInput}

private theorem reportPanic_reply_shape
    (q : Spec.Request .bits32) (rt : Spec.Runtime .bits32)
    {reply : Spec.Reply .bits32}
    (success : Spec.reportPanic q rt = .ok reply) :
    ∃ value heap, reply = .ok value heap rt.world none := by
  unfold Spec.reportPanic at success
  simp only [Bind.bind, Except.bind, pure, Except.pure] at success
  repeat' first
    | split at success
    | contradiction
    | simp_all
  cases success
  exact ⟨_, _, rfl⟩

/-- A successful panicCore call ignores the external oracle. The event records
the exact `reportPanic` result (whose optional report is `none`) and the caller
world. -/
theorem panicCore_external_report
    {q : Spec.Request .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    (panic : Spec.isPanicCore q.name q.attr = true)
    (run : Spec.external src q rt = .ok (rt', v)) :
    ∃ raw heap argsObs resultObs,
      Spec.reportPanic q rt = .ok (.ok raw heap rt.world none) ∧
      Spec.checkedValue raw q.result = .ok v ∧
      rt.heap.size ≤ heap.size ∧
      q.args.mapM (Spec.observe rt.heap) = .ok argsObs ∧
      Spec.observe heap v = .ok resultObs ∧
      rt'.heap = heap ∧ rt'.globals = rt.globals ∧ rt'.world = rt.world ∧
      rt'.trace = rt.trace.push ⟨q.name, argsObs, resultObs, rt.world, none⟩ := by
  have typed := Spec.external_typed (oracle := src) (q := q) (rt := rt)
    (by intro invalid; rw [invalid] at run; cases run)
  rw [Spec.external_ask typed] at run
  unfold Spec.ask at run
  simp only [panic, ↓reduceIte] at run
  obtain ⟨reply, reportRun, run⟩ := Spec.bind_ok run
  obtain ⟨raw, heap, replyEq⟩ := reportPanic_reply_shape (q := q) (rt := rt) reportRun
  rw [replyEq] at run
  simp only [Bind.bind, Except.bind, pure, Except.pure] at run
  obtain ⟨value, checked, run⟩ := Spec.bind_ok run
  obtain ⟨_, growth, run⟩ := Spec.bind_ok run
  cases hPublic : q.publicIO <;> simp [Spec.ensure] at run
  all_goals
    obtain ⟨argsObs, argsObserved, run⟩ := Spec.bind_ok run
    obtain ⟨resultObs, resultObserved, run⟩ := Spec.bind_ok run
    simp only [Except.ok.injEq, Prod.mk.injEq] at run
    rcases run with ⟨storeEq, valueEq⟩
    subst rt'
    subst v
    refine ⟨raw, heap, argsObs, resultObs, ?_, checked, ?_, argsObserved,
      resultObserved, rfl, rfl, rfl, rfl⟩
    · exact reportRun.trans (congrArg Except.ok replyEq)
    · have growth := Spec.ensure_ok growth
      simpa using growth

/-- PanicCore's report event is public in its declaration context, and is the
only new event in the public trace. -/
theorem panicCore_public_report_append
    {q : Spec.Request .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    {decl : Spec.Decl}
    (found : m.program.findDecl? q.name = some decl)
    (external : decl.value = .extern q.attr)
    (panic : Spec.isPanicCore q.name q.attr = true)
    (run : Spec.external src q rt = .ok (rt', v)) :
    ∃ argsObs resultObs,
      Spec.publicTrace m rt'.trace =
        (Spec.publicTrace m rt.trace).push ⟨q.name, argsObs, resultObs, rt.world, none⟩ := by
  obtain ⟨_, _, argsObs, resultObs, _, _, _, _, _, _, _, world, trace⟩ :=
    panicCore_external_report (src := src) panic run
  have eventPublic : Spec.isPublic m
      (⟨q.name, argsObs, resultObs, rt.world, none⟩ : Spec.Event .bits32) = true := by
    simp [Spec.isPublic, found, external, panic]
  refine ⟨argsObs, resultObs, ?_⟩
  rw [trace]
  simp [Spec.publicTrace, eventPublic]

/-- Every successful panicCore external call preserves the world, regardless
of the external oracle. -/
theorem panicCore_world
    (w₀ : Nat) (q : Spec.Request .bits32)
    (panic : Spec.isPanicCore q.name q.attr = true) :
    PreservesAt m (InWorld w₀) src q := by
  intro _ _ _ _ rt rt' v run same
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, world, trace⟩ :=
    panicCore_external_report (src := src) panic run
  refine ⟨world.trans same.1, fun e mem => ?_⟩
  rw [trace, Array.mem_push] at mem
  rcases mem with mem | rfl
  · exact same.2 e mem
  · exact same.1

/-- Reached private calls and panicCore reports both preserve the caller world. -/
theorem kept_world_with_reports_at
    (calls : AtDispatch m π src entry input
      (fun q => Spec.isPanicCore q.name q.attr = true ∨ OrdinaryPrivate q))
    (w₀ : Nat) : ReachedKept m π src entry input (InWorld w₀) := by
  exact AtDispatch.kept calls (I := InWorld w₀) (fun q allowed => by
    rcases allowed with panic | privateCall
    · exact panicCore_world w₀ q panic
    · exact world_of_private w₀ q privateCall)

end FirTalos.Linking.SourceFailure
