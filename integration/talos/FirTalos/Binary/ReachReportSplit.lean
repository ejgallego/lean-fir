module

public import FirTalos.Binary.ReachPanicWorld

/-! Split reached source outcomes while retaining public panic reports. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
  {π : Spec.ExclusivityPolicy .bits32} {entry : Name} {input : SourceInput}

/-- Reached ordinary-private calls and panicCore reports preserve the caller's
world for every source outcome. -/
theorem outcome_world_with_reports_at
    (empty : m.initOrder = [])
    (calls : AtDispatch m π src entry input
      (fun q => Spec.isPanicCore q.name q.attr = true ∨ OrdinaryPrivate q))
    {u : SourceBehavior} (behavior : SourceBehaves m π src entry input u) :
    KeepsWorld input.rt.world u := by
  obtain ⟨trace, raw, run, matched⟩ := behavior
  have all := follows_reached (m := m) (π := π) (entry := entry) (input := input)
    (follows_self (src := src)) (kept_world_with_reports_at calls input.rt.world) empty
    ⟨rfl, by simp [trace]⟩
  cases run with
  | @finite n _ ended =>
    have here := all n
    rw [ended] at here
    cases raw with
    | terminates =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := matched
      exact here.2.1
    | definedFail =>
      cases matched
      exact here.1.1
    | goesWrong =>
      cases matched
      trivial
    | _ => exact here.elim
  | @silent states tr world path settles =>
    obtain ⟨cut, tail⟩ := settles
    have here := all cut
    rw [path.atTime_eq cut] at here
    cases matched
    exact (tail cut le_rfl).2.symm.trans here.2.1
  | @reactive states events path emits =>
    dsimp only at matched
    by_cases infinite : Spec.InfinitelyPublic m events
    · rw [Spec.publicBehavior_reacts _ infinite] at matched
      cases matched
      trivial
    · obtain ⟨cut, _, _, projected⟩ :=
        Spec.publicBehavior_silent (m := m) (R := SourceResult) (X := Empty)
          input.rt.world infinite
      rw [projected] at matched
      cases matched
      cases cut with
      | zero => rfl
      | succ i =>
        obtain ⟨n, lt⟩ := emits.2 i
        have here := all n
        rw [path.atTime_eq n] at here
        exact here.2.2 _ (Array.mem_of_getElem? (emits.1 n i lt))

private theorem strict_fails_of_source_fail
    (empty : m.initOrder = []) (reason : String) {n : Nat}
    {tr : Array (Spec.Event .bits32)} {w : Nat} {why : DefinedFailure}
    (failed : Spec.atTime m π src (Spec.start m entry input.args input.rt) n =
      .inl (.definedFail tr w why)) :
    ∃ k tr' w' why',
      Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) k =
        .inl (.definedFail tr' w' why') := by
  have strictKeeps : Kept m (fun _ _ => True) (strict reason src) := by
    intro _ _ _ _ _ _ _ _ _ _
    trivial
  have paired := follows_atTime (m := m) (π := π) (entry := entry) (input := input)
    (strict_follows (src := src) reason) strictKeeps empty trivial n
  rw [failed] at paired
  cases strictAt : Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n with
  | inr s =>
    rw [strictAt] at paired
    simp [Next] at paired
  | inl outcome =>
    cases outcome with
    | definedFail tr' w' why' => exact ⟨n, tr', w', why', strictAt⟩
    | _ =>
      rw [strictAt] at paired
      simp [Next] at paired

/-- Either the source outcome is closed (including any public reactive
behavior), it goes wrong after any trace, or the strict oracle reaches a
defined failure. -/
theorem outcome_or_strict_fails_with_reports_at
    (empty : m.initOrder = [])
    (calls : AtDispatch m π src entry input
      (fun q => Spec.isPanicCore q.name q.attr = true ∨ OrdinaryPrivate q))
    (reason : String) {u : SourceBehavior}
    (behavior : SourceBehaves m π src entry input u) :
    (ClosedOutcome input.rt.world u ∨ ∃ n tr,
      Spec.atTime m π src (Spec.start m entry input.args input.rt) n = .inl (.goesWrong tr) ∧
      u = .goesWrong ((Spec.publicTrace m tr).map (observed m))) ∨
      ∃ n tr w why,
        Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n =
          .inl (.definedFail tr w why) := by
  have world := outcome_world_with_reports_at empty calls behavior
  obtain ⟨_, raw, run, matched⟩ := behavior
  cases raw with
  | terminates =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := matched
    left
    left
    simpa [KeepsWorld, ClosedOutcome] using world
  | silentDiverges =>
    subst u
    left
    left
    simpa [KeepsWorld, ClosedOutcome] using world
  | reacts stream =>
    dsimp only at matched
    by_cases infinite : Spec.InfinitelyPublic m stream
    · rw [Spec.publicBehavior_reacts _ infinite] at matched
      cases matched
      left
      left
      simp [ClosedOutcome, mapEvents]
    · obtain ⟨_, _, _, projected⟩ :=
        Spec.publicBehavior_silent (m := m) (R := SourceResult) (X := Empty)
          input.rt.world infinite
      rw [projected] at matched
      cases matched
      left
      left
      simpa [KeepsWorld, ClosedOutcome, mapEvents] using world
  | goesWrong tr =>
    subst u
    left
    right
    cases run with
    | @finite n _ ended => exact ⟨n, tr, ended, rfl⟩
  | definedFail tr w why =>
    subst u
    right
    cases run with
    | finite failed =>
      exact strict_fails_of_source_fail empty reason failed
  | exhausted _ _ e => exact e.elim

end FirTalos.Linking.SourceFailure
