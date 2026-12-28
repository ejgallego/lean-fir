import FirTalos.Binary.SourceFailure
import FirTalos.Binary.ExternalWarmRuns

/-!
# Source runs with private calls

Take a module whose external declarations are all private and are not `panicCore`. Then the source run ends
in the world of the caller. `strict r src` is the host `src` that also refuses, with the reason `r`,
wherever `src` fails or reports. If its run has no defined failure, then the run of `src` has no public event
and no defined failure either (`outcome_or_strict_fails`).
-/

set_option autoImplicit false
namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {π : Spec.ExclusivityPolicy .bits32}
  {entry : Name} {input : SourceInput}

/-! ## 1. The strict host -/

/-- `src` where it answers without a report. Every other call is refused with the reason `reason`. -/
def strict (reason : String) (src : Spec.ExternalOracle .bits32) : Spec.ExternalOracle .bits32 := fun q h w =>
  match src q h w with
  | .ok v h' w' none => .ok v h' w' none
  | _ => .refuse reason

theorem strict_ok {reason : String} {q : Spec.Request .bits32} {h h' : Spec.Heap .bits32} {w w' : Nat}
    {v : Spec.Value .bits32} {r : Option String} :
    strict reason src q h w = .ok v h' w' r ↔ src q h w = .ok v h' w' r ∧ r = none := by
  unfold strict
  rcases src q h w with ⟨_, _, _, _ | _⟩ | _ | _ <;> simp <;> aesop

theorem strict_admissible {reason : String} (ok : Spec.ExternalOracle.Admissible m src) :
    Spec.ExternalOracle.Admissible m (strict reason src) where
  preserves := fun rt caller q o wf own closed v h w r reply =>
    ok.preserves rt caller q o wf own closed v h w r (strict_ok.mp reply).1
  equivariant := by
    intro ρ q args h k w heaps vals
    have same := ok.equivariant ρ q args h k w heaps vals
    unfold strict
    rcases left : src q h w with ⟨_, _, _, _ | _⟩ | _ | _ <;>
      rcases right : src { q with args } k w with ⟨_, _, _, _ | _⟩ | _ | _ <;>
        rw [left, right] at same <;> simp_all [Spec.Renaming.reply]

theorem strict_follows (reason : String) : Follows True src (strict reason src) := by
  intro q h w
  unfold strict
  rcases reply : src q h w with ⟨_, _, _, _ | _⟩ | _ | _ <;> simp

theorem strict_follows_strict {r s : String} (ne : s ≠ r) : Follows False (strict s src) (strict r src) := by
  intro q h w
  unfold strict
  rcases reply : src q h w with ⟨_, _, _, _ | _⟩ | _ | _ <;> simp [ne]

theorem follows_self : Follows True src src := by
  intro q h w
  cases src q h w <;> simp

/-! ## 2. The trace and the world -/

/-- The external declarations of the module are private and are not `panicCore`. -/
structure PrivateCalls (m : Spec.Module) : Prop where
  priv : PrivateScalarImports m
  ordinary : ∀ n d attr, m.program.findDecl? n = some d → d.value = .extern attr → Spec.isPanicCore n attr = false

private theorem external_ok {q : Spec.Request .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    (ordinary : Spec.isPanicCore q.name q.attr = false) (priv : q.publicIO = false)
    (ok : Spec.external src q rt = .ok (rt', v)) :
    ∃ u h w r xs y, src q rt.heap rt.world = .ok u h w r ∧ w = rt.world ∧ rt'.world = rt.world ∧
      rt'.trace = rt.trace.push ⟨q.name, xs, y, w, r⟩ := by
  unfold Spec.external at ok
  obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
  unfold Spec.ask at ok
  simp only [ordinary, priv, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.not_false] at ok
  cases reply : src q rt.heap rt.world with
  | refuse => rw [reply] at ok; cases ok
  | panic => rw [reply] at ok; cases ok
  | ok u h w r =>
    rw [reply] at ok
    obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
    obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
    obtain ⟨_, same, ok⟩ := Spec.bind_ok ok
    obtain ⟨xs, _, ok⟩ := Spec.bind_ok ok
    obtain ⟨y, _, ok⟩ := Spec.bind_ok ok
    cases ok
    have same := Spec.ensure_ok same
    exact ⟨u, h, w, r, xs, y, rfl, by simpa using same, by simpa using same, rfl⟩

/-- The world is the one of the caller, and it was so after each event. -/
def InWorld (w₀ : Nat) (tr : Array (Spec.Event .bits32)) (w : Nat) : Prop :=
  w = w₀ ∧ ∀ e ∈ tr, e.worldAfter = w₀

theorem kept_world (calls : PrivateCalls m) (w₀ : Nat) : Kept m (InWorld w₀) src := by
  intro q d found ext io rt rt' v ok same
  have priv : q.publicIO = false := io.trans (calls.priv _ d found _ ext)
  obtain ⟨_, _, _, _, _, _, _, after, world, trace⟩ := external_ok (calls.ordinary _ d _ found ext) priv ok
  refine ⟨world.trans same.1, fun e mem => ?_⟩
  rw [trace, Array.mem_push] at mem
  rcases mem with mem | rfl
  · exact same.2 e mem
  · exact after.trans same.1

/-- The trace has no public event, and the world is the one of the caller. -/
def Quiet (m : Spec.Module) (w₀ : Nat) (tr : Array (Spec.Event .bits32)) (w : Nat) : Prop :=
  Spec.publicTrace m tr = #[] ∧ w = w₀

theorem kept_quiet (calls : PrivateCalls m) (w₀ : Nat) (reason : String) :
    Kept m (Quiet m w₀) (strict reason src) := by
  intro q d found ext io rt rt' v ok same
  have priv : q.publicIO = false := io.trans (calls.priv _ d found _ ext)
  have ordinary := calls.ordinary _ d _ found ext
  obtain ⟨u, h, w, r, xs, y, reply, _, world, trace⟩ := external_ok ordinary priv ok
  obtain ⟨_, rfl⟩ := strict_ok.mp reply
  refine ⟨?_, world.trans same.2⟩
  have hidden : Spec.isPublic m (⟨q.name, xs, y, w, none⟩ : Spec.Event .bits32) = false := by
    simp [Spec.isPublic, found, ext, ordinary, calls.priv _ d found _ ext]
  rw [trace, Spec.publicTrace, Array.filter_push, hidden]
  exact same.1

/-! ## 3. The outcome -/

/-- The world of a finite outcome is the one of the caller. -/
theorem outcome_world (calls : PrivateCalls m) (empty : m.initOrder = []) {u : SourceBehavior}
    (behavior : SourceBehaves m π src entry input u) : KeepsWorld input.rt.world u := by
  obtain ⟨trace, raw, run, matched⟩ := behavior
  have all := follows_atTime (m := m) (π := π) (entry := entry) (input := input)
    (follows_self (src := src)) (kept_world calls input.rt.world) empty ⟨rfl, by simp [trace]⟩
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
theorem outcome_or_strict_fails (calls : PrivateCalls m) (empty : m.initOrder = []) (reason : String)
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
  have here := follows_atTime (m := m) (π := π) (entry := entry) (input := input)
    (strict_follows (src := src) reason) (kept_quiet calls input.rt.world reason) empty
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

/-- Two strict hosts fail at the same point for different reasons. -/
theorem strict_fails_twice (empty : m.initOrder = []) {r s : String} (ne : s ≠ r) {n : Nat}
    {tr : Array (Spec.Event .bits32)} {w : Nat} {why : DefinedFailure}
    (failed : Spec.atTime m π (strict r src) (Spec.start m entry input.args input.rt) n =
      .inl (.definedFail tr w why)) :
    ∃ other, other ≠ why ∧ Spec.atTime m π (strict s src) (Spec.start m entry input.args input.rt) n =
      .inl (.definedFail tr w other) :=
  follows_failure (strict_follows_strict ne) empty failed

end FirTalos.Linking.SourceFailure
