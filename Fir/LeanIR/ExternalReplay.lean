module

public import Fir.LeanIR.SourceMeter

/-! Inclusion of successful external responses preserves a returned
computation at every fuel bound. Rejected requests may have different
errors, and the larger handler may accept more requests.
Backend-independent infrastructure shared across 32-bit and 64-bit targets. -/

@[expose] public section

open Fir.LeanIR.Impure

namespace Fir.LeanIR.Impure.ExternalReplay

def Included (small large : ExternalImpl) : Prop :=
  ∀ ⦃req rt response⦄, small.call req rt = .ok response → large.call req rt = .ok response

variable {small large : ExternalImpl} {s t : MachineState} {obs : Observation}
  {v : Value}

theorem Included.advance (incl : Included small large) (step : executeStep small s = .next t) :
    executeStep large s = .next t := by
  unfold executeStep at *
  cases action : coreStep s with
  | external req waiting =>
    cases result : small.call req waiting.runtime with
    | error err => simp [action, result] at step
    | ok response => simpa [action, result, incl result] using step
  | next => simpa [action] using step
  | done => simp [action] at step

theorem terminal (done : executeStep small s = .done obs) (returned : obs.outcome = .returned v) :
    executeStep large s = .done obs := by
  unfold executeStep at *
  cases action : coreStep s with
  | external req waiting =>
    cases result : small.call req waiting.runtime with
    | error err =>
      simp [action, result] at done
      rw [← done] at returned
      contradiction
    | ok response => simp [action, result] at done
  | next => simp [action] at done
  | done => simpa [action] using done

theorem Included.replay (incl : Included small large) (ok : ExecEvaluates small s obs)
    (returned : obs.outcome = .returned v) (meter : SourceMeter.Meter) (fuel : Nat) :
    run fuel small s = run fuel large s ∧
      SourceMeter.measure small meter fuel s = SourceMeter.measure large meter fuel s := by
  obtain ⟨_, _, path, done⟩ := ok
  induction path generalizing fuel with
  | refl =>
    cases fuel with
    | zero => exact ⟨rfl, rfl⟩
    | succ n => simp only [run, SourceMeter.measure, done, terminal (large := large) done returned, and_self]
  | step step rest ih =>
    cases fuel with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      obtain ⟨raw, measured⟩ := ih n done
      simp only [run, SourceMeter.measure, step, incl.advance step, raw, measured, and_self]

theorem Included.evaluates (incl : Included small large) (ok : ExecEvaluates small s obs)
    (returned : obs.outcome = .returned v) : ExecEvaluates large s obs := by
  obtain ⟨n, eventual⟩ := SourceFuel.evaluates_iff_eventually_done.mp ok
  exact run_done_sound _ _ n _ ((incl.replay ok returned (fun _ => none) n).1.symm.trans
    (eventual n (Nat.le_refl _)))

end Fir.LeanIR.Impure.ExternalReplay
