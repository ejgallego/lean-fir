module

public import FirTalos.Binary.ReachOutcome
public import FirTalos.Binary.ReachPanicObserved

/-!
# Visible reports before a source fault

A public prefix survives a later representation fault. Each event in it
comes from an actual successful panicCore call of the original execution.
If there is no such dispatch, the existing empty-prefix rule applies.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
  {π : Spec.ExclusivityPolicy .bits32} {entry : Name} {input : SourceInput}

/-- The request was reached and its successful execution appended this event. -/
def FromPanic (m : Spec.Module) (π : Spec.ExclusivityPolicy .bits32)
    (src : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput)
    (e : Spec.Event .bits32) : Prop :=
  ∃ k f xs frames now q after value,
    Spec.atTime m π src (Spec.start m entry input.args input.rt) k =
      .inr ⟨.call f xs, frames, now⟩ ∧
    Spec.Dispatched m f xs q ∧ Spec.isPanicCore q.name q.attr = true ∧
    Spec.external src q now = .ok (after, value) ∧ q.name = e.name ∧
    Spec.publicTrace m after.trace = (Spec.publicTrace m now.trace).push e ∧
    ∃ msg, observed m e = .report msg

def ReportPrefix (m : Spec.Module) (π : Spec.ExclusivityPolicy .bits32)
    (src : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput)
    (tr : Array (Spec.Event .bits32)) (_ : Nat) : Prop :=
  ∀ e ∈ Spec.publicTrace m tr, FromPanic m π src entry input e

/-- An accepted run can still encounter a representation guard. In this case
at least one report occurred and the observed prefix is exactly the projection
of the fault trace. -/
def PublicFault (m : Spec.Module) (π : Spec.ExclusivityPolicy .bits32)
    (src : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput)
    (u : SourceBehavior) : Prop :=
  ∃ k st tr, Spec.atTime m π src (Spec.start m entry input.args input.rt) k = .inr st ∧
    Spec.ShapeGuard m st ∧ Spec.step m π src st = .inl (.goesWrong tr) ∧
    Spec.publicTrace m tr ≠ #[] ∧ ReportPrefix m π src entry input tr st.rt.world ∧
    u = .goesWrong ((Spec.publicTrace m tr).map (observed m))

theorem PublicFault.not_private {u : SourceBehavior}
    (wrong : PublicFault m π src entry input u) (privateRun : PrivateRun m π src entry input) :
    False := by
  obtain ⟨_, _, tr, _, _, _, nonempty, events, _⟩ := wrong
  have someEvent : ∃ e, e ∈ Spec.publicTrace m tr := by
    cases h : Spec.publicTrace m tr with
    | mk l =>
      cases l with
      | nil => exact (nonempty h).elim
      | cons e rest => exact ⟨e, by simp⟩
  obtain ⟨e, mem⟩ := someEvent
  obtain ⟨_, _, _, _, _, _, _, _, hit, sent, report, _⟩ := events e mem
  exact Bool.false_ne_true ((privateRun hit sent).1.symm.trans report)

private theorem kept_reports_at (empty : m.initOrder = []) (reason : String)
    (calls : AtDispatch m π src entry input
      (fun q => Spec.isPanicCore q.name q.attr = true ∨ OrdinaryPrivate q)) :
    ReachedKept m π (strict reason src) entry input (ReportPrefix m π src entry input) := by
  intro n st run f xs ctl q rt' v sent ok prior
  rcases st with ⟨c, fr, now⟩
  change c = .call f xs at ctl
  subst c
  have hit := reached_of_strict empty run
  have allowed := calls hit sent
  obtain ⟨name, d, found, ext, _, _, io, _⟩ := id sent
  subst f
  intro e mem
  rcases allowed with panic | privateCall
  · have original : Spec.external src q now = .ok (rt', v) := by
      simpa only [Spec.external, Spec.ask, panic, ↓reduceIte] using ok
    obtain ⟨step⟩ := panicCore_external_report panic original
    obtain ⟨event, appended, named, obs⟩ := step.observed_append found ext panic
    rw [appended, Array.mem_push] at mem
    rcases mem with mem | rfl
    · exact prior e mem
    · exact ⟨n, _, xs, fr, now, q, rt', v, hit, sent, panic, original, named.symm, appended, step.message, obs⟩
  · have trace := (private_public_eq privateCall found ext io.symm ok).1
    rw [trace] at mem
    exact prior e mem

private theorem wrong_prefix_or_failure
    (empty : m.initOrder = []) (reason : String)
    (calls : AtDispatch m π src entry input
      (fun q => Spec.isPanicCore q.name q.attr = true ∨ OrdinaryPrivate q))
    (trace : input.rt.trace = #[]) {n : Nat} {tr : Array (Spec.Event .bits32)}
    (wrong : Spec.atTime m π src (Spec.start m entry input.args input.rt) n =
      .inl (.goesWrong tr)) :
    ReportPrefix m π src entry input tr input.rt.world ∨
      ∃ k tr' w why, Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) k =
        .inl (.definedFail tr' w why) := by
  have paired := follows_reached (strict_follows reason) (kept_reports_at empty reason calls)
    empty (by intro e mem; simp [trace, Spec.publicTrace] at mem) n
  rw [wrong] at paired
  cases strictAt : Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n with
  | inr s =>
    rw [strictAt] at paired
    simp [Next] at paired
  | inl outcome =>
    rw [strictAt] at paired
    cases outcome with
    | definedFail => exact .inr ⟨_, _, _, _, strictAt⟩
    | goesWrong tr' =>
      obtain ⟨same, _, events⟩ := paired
      cases same
      exact .inl events
    | _ => simp [Next] at paired

private theorem wrong_step {n : Nat} {tr : Array (Spec.Event .bits32)}
    (wrong : Spec.atTime m π src (Spec.start m entry input.args input.rt) n =
      .inl (.goesWrong tr)) :
    ∃ k st, Spec.atTime m π src (Spec.start m entry input.args input.rt) k = .inr st ∧
      Spec.step m π src st = .inl (.goesWrong tr) := by
  induction n with
  | zero => cases wrong
  | succ n ih =>
    rw [Spec.atTime] at wrong
    cases at_ : Spec.atTime m π src (Spec.start m entry input.args input.rt) n with
    | inl => rw [at_] at wrong; cases wrong; exact ih at_
    | inr st => rw [at_] at wrong; exact ⟨n, st, at_, wrong⟩

/-- An accepted run can go wrong with a public prefix only at a reached shape
guard following reports. Host refusal and genuine source failure take the
strict-failure branch as before. -/
theorem outcome_with_reports
    (accepted : Accepted m entry) (empty : m.initOrder = [])
    (admissible : Spec.ExternalOracle.Admissible m src)
    (args : Spec.EntryArgs m entry input.args input.base)
    (owned : Spec.Owned m (Spec.start m entry input.args input.rt) [] Spec.noSlots input.base)
    (calls : AtDispatch m π src entry input
      (fun q => Spec.isPanicCore q.name q.attr = true ∨ OrdinaryPrivate q))
    {u : SourceBehavior} (behavior : SourceBehaves m π src entry input u)
    (reason : String) :
    KeepsWorld input.rt.world u ∧
    ((ClosedOutcome input.rt.world u ∨ u = .goesWrong #[] ∨ PublicFault m π src entry input u) ∨
      ∃ n tr w why, Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n =
        .inl (.definedFail tr w why)) := by
  refine ⟨outcome_world_with_reports_at empty calls behavior, ?_⟩
  rcases outcome_or_strict_fails_with_reports_at empty calls reason behavior with
    (closed | ⟨n, tr, wrong, same⟩) | failed
  · exact .inl (.inl closed)
  · by_cases hidden : Spec.publicTrace m tr = #[]
    · exact .inl (.inr (.inl (by simpa [hidden] using same)))
    rcases wrong_prefix_or_failure empty reason calls behavior.1 wrong with events | failed
    · obtain ⟨k, st, at_, fault⟩ := wrong_step wrong
      obtain ⟨_, _, _, preserved, _⟩ :=
        Spec.wide_preservation accepted.1 args owned admissible π
      exact .inl (.inr (.inr ⟨k, st, tr, at_, preserved.guard k st at_ tr fault, fault,
        hidden, events, same⟩))
    · exact .inr failed
  · exact .inr failed

/-- The fault prefix is nonempty and contains only public reports, each
tied to an actual dispatch of this run. -/
theorem PublicFault.reports {u : SourceBehavior} (fault : PublicFault m π src entry input u) :
    ∃ trace, u = .goesWrong trace ∧ trace ≠ #[] ∧
      ∀ o ∈ trace, ∃ msg e, o = .report msg ∧ observed m e = o ∧ FromPanic m π src entry input e := by
  obtain ⟨_, _, tr, _, _, _, nonempty, events, observedTrace⟩ := fault
  refine ⟨_, observedTrace, ?_, ?_⟩
  · simpa using nonempty
  · intro o mem
    obtain ⟨e, hit, rfl⟩ := Array.mem_map.mp mem
    have origin := events e hit
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, msg, obs⟩ := id origin
    exact ⟨msg, e, obs, rfl, origin⟩

end FirTalos.Linking.SourceFailure
