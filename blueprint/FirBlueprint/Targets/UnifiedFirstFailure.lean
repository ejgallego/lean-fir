import FirBlueprint.Targets.UnifiedGuardCheck

/-! Earliest unsafe advancing step of a validation run. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.Diagnostic

variable {start : MachineState} {fuel n : Nat} {why : Failure} {obs : Observation}

/-- Count only advances before the first failed guard. A terminal
inspection, even a fault, cannot itself violate a step guard. -/
def first? : Nat → MachineState → Option (Nat × Failure)
  | 0, _ => none
  | fuel + 1, s =>
    match executeStep validationExternals s with
    | .done _ => none
    | .next next =>
      match failure? s with
      | some why => some (0, why)
      | none => (first? fuel next).map fun (i, why) => (i + 1, why)

def Clear (start : MachineState) (bound : Nat) : Prop :=
  ∀ {i current next}, i < bound → ExecSteps validationExternals i start current →
    executeStep validationExternals current = .next next → StepGuard current

def First (start : MachineState) (n : Nat) (why : Failure) : Prop :=
  Clear start n ∧ ∃ current next,
    ExecSteps validationExternals n start current ∧
    executeStep validationExternals current = .next next ∧
    Violation current why

private theorem clear_next {next}
    (step : executeStep validationExternals start = .next next) :
    Clear start (n + 1) ↔ StepGuard start ∧ Clear next n := by
  constructor
  · intro pass
    exact ⟨pass (Nat.zero_lt_succ _) (.refl _) step,
      fun lt path head => pass (Nat.succ_lt_succ lt) (.step step path) head⟩
  · rintro ⟨guard, tail⟩ i current after lt path head
    cases path with
    | refl => exact guard
    | step init more =>
      cases ExecResult.next.inj (init.symm.trans step)
      exact tail (Nat.lt_of_succ_lt_succ lt) more head

theorem none_iff : first? fuel start = none ↔ Clear start fuel := by
  induction fuel generalizing start with
  | zero => exact iff_of_true rfl fun lt => False.elim (Nat.not_lt_zero _ lt)
  | succ fuel ih =>
    rw [first?]
    cases step : executeStep validationExternals start with
    | done obs =>
      refine iff_of_true rfl ?_
      intro i current next lt path head
      cases path with
      | refl => rw [step] at head; contradiction
      | step init _ => rw [step] at init; contradiction
    | next next =>
      rw [clear_next step, ← failure?_iff]
      cases failure? start <;> simp [ih]

private theorem first_next {next}
    (step : executeStep validationExternals start = .next next) :
    First start (n + 1) why ↔ StepGuard start ∧ First next n why := by
  rw [First, clear_next step]
  constructor
  · rintro ⟨⟨guard, pass⟩, current, after, path, head, fail⟩
    cases path with
    | step init more =>
      cases ExecResult.next.inj (init.symm.trans step)
      exact ⟨guard, pass, current, after, more, head, fail⟩
  · rintro ⟨guard, pass, current, after, path, head, fail⟩
    exact ⟨⟨guard, pass⟩, current, after, .step step path, head, fail⟩

theorem some_iff :
    first? fuel start = some (n, why) ↔ n < fuel ∧ First start n why := by
  induction fuel generalizing start n with
  | zero => simp [first?]
  | succ fuel ih =>
    rw [first?]
    cases step : executeStep validationExternals start with
    | done obs =>
      refine iff_of_false (by simp) ?_
      rintro ⟨_, _, current, after, path, head, fail⟩
      cases path with
      | refl => rw [step] at head; contradiction
      | step init _ => rw [step] at init; contradiction
    | next next =>
      cases n with
      | zero =>
        have first : First start 0 why ↔ failure? start = some why := by
          constructor
          · rintro ⟨_, _, _, path, _, fail⟩
            cases path
            exact fail.report
          · intro fail
            exact ⟨fun lt => False.elim (Nat.not_lt_zero _ lt), _, _, .refl _, step, report_iff.mp fail⟩
        rw [first]
        cases failure? start <;> simp
      | succ n =>
        rw [first_next step, ← failure?_iff]
        cases failure? start <;> simp [ih]

theorem none_iff_of_done (done : run fuel validationExternals start = .done obs) :
    first? fuel start = none ↔ GuardsHold start := by
  rw [none_iff]
  refine ⟨?_, fun guard _ _ _ _ => guard⟩
  intro clear count current next path head
  have lt : count < fuel := by
    by_contra insufficient
    have impossible := SourceFuel.done_mono (more := count) done (by omega)
    rw [SourceFuel.exhausted_iff.mpr path] at impossible
    contradiction
  exact clear lt path head

/-- The first diagnostic has a sharp fuel threshold. No other answer
is possible at any smaller or larger fuel. -/
theorem first_at {other}
    (seen : first? fuel start = some (n, why)) :
    first? other start = if n < other then some (n, why) else none := by
  obtain ⟨_, first⟩ := some_iff.mp seen
  split
  · exact some_iff.mpr ⟨by assumption, first⟩
  · exact none_iff.mpr fun lt path head => first.1 (by omega) path head

theorem First.violates (hit : First start n why) :
    ∃ current next, ExecSteps validationExternals n start current ∧
      executeStep validationExternals current = .next next ∧ ¬ StepGuard current := by
  obtain ⟨_, current, next, path, head, fail⟩ := hit
  exact ⟨current, next, path, head, fun guard => by
    cases fail.report.symm.trans (failure?_iff.mpr guard)⟩

end FirBlueprint.Targets.UnifiedFragment.Diagnostic
