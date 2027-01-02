module

public import FirTalos.Binary.ReachQuiet
public import FirTalos.HostedPanicEvidence
public import FirTalos.HostedGeneralExternalCall
public import Batteries.Tactic.OpenPrivate
import all FirTalos.HostedGeneralExternalCall

/-! A reached panicCore request uses the source reporting protocol, which
returns the borrowed default in the caller's world and appends its visible
report event. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
  {π : Spec.ExclusivityPolicy .bits32} {entry : Name} {input : SourceInput}

open FirTalos.HostedSteps
open private observe_string_of_live from FirTalos.HostedGeneralExternalCall

/-- The source evidence used by the trace and linked-store proofs. Keeping
the live cell and the intermediate heap ties the reported bytes to the same
retain and release that produced the source reply. -/
structure ReportStep (q : Spec.Request .bits32) (rt rt' : Spec.Runtime .bits32)
    (v : Spec.Value .bits32) where
  raw : Spec.Value .bits32
  loc : Spec.Location
  cell : Spec.HeapCell .bits32
  message : String
  retained : Spec.Heap .bits32
  argsObs : Array (Spec.ObservableValue .bits32)
  resultObs : Spec.ObservableValue .bits32
  args : q.args = #[.erased, raw, .object (.heap loc)]
  live : Spec.live rt.heap loc = .ok cell
  string : cell.object = .string message
  retain : Spec.retains rt.heap raw = .ok retained
  release : Spec.release retained (.object (.heap loc)) = .ok rt'.heap
  reported : Spec.reportPanic q rt = .ok (.ok raw rt'.heap rt.world none)
  checked : Spec.checkedValue raw q.result = .ok v
  growth : rt.heap.size ≤ rt'.heap.size
  argsObserved : q.args.mapM (Spec.observe rt.heap) = .ok argsObs
  last : argsObs.back? = some (.string message)
  resultObserved : Spec.observe rt'.heap v = .ok resultObs
  globals : rt'.globals = rt.globals
  world : rt'.world = rt.world
  trace : rt'.trace = rt.trace.push ⟨q.name, argsObs, resultObs, rt.world, none⟩

/-- A successful panicCore call ignores the external oracle. The event records
the exact `reportPanic` result (whose optional report is `none`) and the caller
world. -/
theorem panicCore_external_report
    {q : Spec.Request .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    (panic : Spec.isPanicCore q.name q.attr = true)
    (run : Spec.external src q rt = .ok (rt', v)) :
    Nonempty (ReportStep q rt rt' v) := by
  rw [Spec.external_asked (by intro invalid; rw [invalid] at run; cases run)] at run
  unfold Spec.ask at run
  simp only [panic, ↓reduceIte] at run
  obtain ⟨reply, reportRun, run⟩ := Spec.bind_ok run
  obtain ⟨raw, msg, _, _, _, l, cell, message, retained, heap, args, _, _, _, loc, live, str,
    retain, release, replyEq⟩ :=
    reportPanic_success_inv q rt reply reportRun
  have observedMsg := observe_string_of_live loc live str
  have msgEq : msg = .object (.heap l) := by
    match msg with
    | .object (.heap l') =>
      have e : l' = l := Option.some.inj loc
      rw [e]
    | .erased | .scalar _ | .object (.tagged _ _) => cases loc
  subst msg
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
    refine ⟨⟨raw, l, cell, message, retained, argsObs, resultObs, args, live, str, retain, release,
      ?_, checked, ?_, argsObserved, reportPanic_observed_message q rt raw _ message argsObs
        args observedMsg argsObserved, resultObserved, rfl, rfl, rfl⟩⟩
    · exact reportRun.trans (congrArg Except.ok replyEq)
    · have growth := Spec.ensure_ok growth
      simpa using growth

/-- Every successful panicCore external call preserves the world, regardless
of the external oracle. -/
theorem panicCore_world
    (w₀ : Nat) (q : Spec.Request .bits32)
    (panic : Spec.isPanicCore q.name q.attr = true) :
    PreservesAt m (InWorld w₀) src q := by
  intro _ _ _ _ rt rt' v run same
  obtain ⟨step⟩ := panicCore_external_report (src := src) panic run
  refine ⟨step.world.trans same.1, fun e mem => ?_⟩
  rw [step.trace, Array.mem_push] at mem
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
