import FirTalos.Binary.ReachQuiet

/-!
# Source outcomes with private calls

For each run, privacy at the executed calls suffices to keep the world
of the caller. If the strict run has no defined failure, the source run
has no public event or defined failure. The declaration-wide statements
follow by restricting their premise to the calls of that run.
-/

set_option autoImplicit false
namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {π : Spec.ExclusivityPolicy .bits32}
  {entry : Name} {input : SourceInput}

/-- The external declarations of the module are private and are not `panicCore`. -/
structure PrivateCalls (m : Spec.Module) : Prop where
  priv : PrivateScalarImports m
  ordinary : ∀ n d attr, m.program.findDecl? n = some d → d.value = .extern attr → Spec.isPanicCore n attr = false

private theorem PrivateCalls.privateAt (calls : PrivateCalls m)
    (q : Spec.Request .bits32) (d : Spec.Decl)
    (found : m.program.findDecl? q.name = some d) (ext : d.value = .extern q.attr)
    (io : q.publicIO = (m.metaOf q.name).publicIO) : OrdinaryPrivate q :=
  ⟨calls.ordinary _ d _ found ext, io.trans (calls.priv _ d found _ ext)⟩

theorem PrivateCalls.at_run (all : PrivateCalls m) : PrivateRun m π src entry input := by
  intro _ f xs _ _ q _ sent
  obtain ⟨name, d, found, ext, _, _, io, _⟩ := sent
  subst f
  exact all.privateAt q d found ext io.symm

theorem kept_world (calls : PrivateCalls m) (w₀ : Nat) : Kept m (InWorld w₀) src := by
  intro q d found ext io
  exact world_of_private w₀ q (calls.privateAt q d found ext io) d found ext io

theorem kept_quiet (calls : PrivateCalls m) (w₀ : Nat) (reason : String) :
    Kept m (Quiet m w₀) (strict reason src) := by
  intro q d found ext io
  exact quiet_of_private reason w₀ q (calls.privateAt q d found ext io) d found ext io

/-- The world of a finite outcome is the one of the caller. -/
theorem outcome_world_at (calls : PrivateRun m π src entry input) (empty : m.initOrder = []) {u : SourceBehavior}
    (behavior : SourceBehaves m π src entry input u) : KeepsWorld input.rt.world u := by
  obtain ⟨trace, raw, run, matched⟩ := behavior
  have all := follows_reached (m := m) (π := π) (entry := entry) (input := input)
    (follows_self (src := src)) (kept_world_at calls input.rt.world) empty ⟨rfl, by simp [trace]⟩
  cases run with
  | @finite n _ ended =>
    have here := all n
    rw [ended] at here
    cases raw with
    | terminates => obtain ⟨_, _, _, _, _, _, rfl⟩ := matched; exact here.2.1
    | definedFail => cases matched; exact here.1.1
    | goesWrong => cases matched; trivial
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
        Spec.publicBehavior_silent (m := m) (R := SourceResult) (X := Empty) input.rt.world infinite
      rw [projected] at matched
      cases matched
      cases cut with
      | zero => rfl
      | succ i =>
        obtain ⟨n, lt⟩ := emits.2 i
        have here := all n
        rw [path.atTime_eq n] at here
        exact here.2.2 _ (Array.mem_of_getElem? (emits.1 n i lt))

/-- The run of `src` has no public event and no defined failure, or the strict run fails. -/
theorem outcome_or_strict_fails_at (empty : m.initOrder = []) (reason : String)
    (calls : PrivateRun m π (strict reason src) entry input)
    {u : SourceBehavior} (behavior : SourceBehaves m π src entry input u) :
    (ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) ∨
      ∃ n tr w why, Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n =
        .inl (.definedFail tr w why) := by
  by_cases fails : ∃ n tr w why, Spec.atTime m π (strict reason src)
      (Spec.start m entry input.args input.rt) n = .inl (.definedFail tr w why)
  · exact .inr fails
  left
  have trace := behavior.1
  refine ClosedSource.outcome_of_atTime (fun n => ?_) behavior
  have here := follows_reached (m := m) (π := π) (entry := entry) (input := input)
    (strict_follows (src := src) reason) (kept_quiet_at reason calls input.rt.world) empty
    ⟨by simp [trace, Spec.publicTrace], rfl⟩ n
  cases at_ : Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n with
  | inr => rw [at_] at here; rw [here.1]; exact here.2
  | inl o =>
    rw [at_] at here
    cases o with
    | definedFail => exact (fails ⟨n, _, _, _, at_⟩).elim
    | terminates => rw [here.1]; exact here.2
    | goesWrong => rw [here.1]; exact here.2.choose_spec.1
    | _ => exact here.elim

/-- Declaration-wide privacy also suffices. -/
theorem outcome_world (calls : PrivateCalls m) (empty : m.initOrder = []) {u : SourceBehavior}
    (behavior : SourceBehaves m π src entry input u) : KeepsWorld input.rt.world u := by
  exact outcome_world_at calls.at_run empty behavior

theorem outcome_or_strict_fails (calls : PrivateCalls m) (empty : m.initOrder = []) (reason : String)
    {u : SourceBehavior} (behavior : SourceBehaves m π src entry input u) :
    (ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) ∨
      ∃ n tr w why, Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n =
        .inl (.definedFail tr w why) := by
  exact outcome_or_strict_fails_at empty reason calls.at_run behavior

/-- Two strict hosts fail at the same point for different reasons. -/
theorem strict_fails_twice (empty : m.initOrder = []) {r s : String} (ne : s ≠ r) {n : Nat}
    {tr : Array (Spec.Event .bits32)} {w : Nat} {why : DefinedFailure}
    (failed : Spec.atTime m π (strict r src) (Spec.start m entry input.args input.rt) n =
      .inl (.definedFail tr w why)) :
    ∃ other, other ≠ why ∧ Spec.atTime m π (strict s src) (Spec.start m entry input.args input.rt) n =
      .inl (.definedFail tr w other) :=
  follows_failure (strict_follows_strict ne) empty failed

end FirTalos.Linking.SourceFailure
