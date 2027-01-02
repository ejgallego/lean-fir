module

public import Fir.LeanIR.Interpreter

/-! Exact fuel accounting for the executable LCNF interpreter.
Backend-independent infrastructure shared across 32-bit and 64-bit targets. -/

@[expose] public section

open Fir.LeanIR.Impure

namespace Fir.LeanIR.Impure.SourceFuel

variable {impl : ExternalImpl} {start final : MachineState} {count fuel : Nat}
  {obs : Observation}

/-- A finite executable prefix supplies the ordinary small-step relation.
No final observation is needed, so clients can retain the full reached state,
including globals and continuation frames. -/
theorem execSteps_of_run_outOfFuel
    {externals : ExternalImpl} {fuel : Nat} {before after : MachineState}
    (execution : run fuel externals before = .outOfFuel after) :
    ExecSteps externals fuel before after := by
  induction fuel generalizing before with
  | zero =>
      have same : before = after := RunResult.outOfFuel.inj execution
      subst after
      exact .refl before
  | succ fuel ih =>
      simp only [run] at execution
      cases step : executeStep externals before with
      | done observation => rw [step] at execution; contradiction
      | next middle =>
          rw [step] at execution
          exact .step step (ih execution)

/-- Compose source prefixes while retaining the exact number of steps. -/
theorem execSteps_trans_exact
    {externals : ExternalImpl} {prefixCount suffixCount : Nat}
    {first middle last : MachineState}
    (steps : ExecSteps externals prefixCount first middle)
    (suffix : ExecSteps externals suffixCount middle last) :
    ExecSteps externals (prefixCount + suffixCount) first last := by
  induction steps with
  | refl => simpa
  | step head _ ih =>
      rw [Nat.succ_add]
      exact .step head (ih suffix)

/-- The runner consumes one unit per transition, retaining the entire
machine state for the suffix of the computation. -/
theorem run_after_steps (steps : ExecSteps impl count start final) (extra : Nat) :
    run (count + extra) impl start = run extra impl final := by
  induction steps with
  | refl => simp
  | step step _ ih => rw [Nat.succ_add, run, step]; exact ih

/-- Exhaustion exposes precisely the state reached by this many advances. -/
theorem exhausted_iff : run fuel impl start = .outOfFuel final ↔
    ExecSteps impl fuel start final := by
  refine ⟨execSteps_of_run_outOfFuel, fun steps => ?_⟩
  exact run_after_steps steps 0

/-- A terminal inspection consumes one additional fuel unit, including
when the initial state is already terminal. -/
theorem done_iff : run fuel impl start = .done obs ↔
    ∃ n < fuel, ∃ last, ExecSteps impl n start last ∧ executeStep impl last = .done obs := by
  constructor
  · intro done
    induction fuel generalizing start with
    | zero => contradiction
    | succ fuel ih =>
      rw [run] at done
      cases h : executeStep impl start with
      | done result =>
        rw [h] at done
        cases done
        exact ⟨0, Nat.zero_lt_succ _, _, .refl _, h⟩
      | next after =>
        rw [h] at done
        obtain ⟨n, lt, last, steps, finish⟩ := ih done
        exact ⟨n + 1, Nat.succ_lt_succ lt, last, .step h steps, finish⟩
  · rintro ⟨n, lt, last, steps, finish⟩
    rw [show fuel = n + ((fuel - (n + 1)) + 1) by omega, run_after_steps steps, run, finish]

theorem done_mono {more : Nat} (done : run fuel impl start = .done obs) (le : fuel ≤ more) :
    run more impl start = .done obs := by
  obtain ⟨n, lt, path⟩ := done_iff.mp done
  exact done_iff.mpr ⟨n, Nat.lt_of_lt_of_le lt le, path⟩

/-- A known terminal path fixes both the observation and the least
fuel at which any observation can be reported. -/
theorem result_iff {actual : Observation} (steps : ExecSteps impl count start final)
    (terminal : executeStep impl final = .done obs) :
    run fuel impl start = .done actual ↔ count + 1 ≤ fuel ∧ actual = obs := by
  constructor
  · intro done
    have enough : count < fuel := Nat.lt_of_not_ge fun insufficient => by
      have impossible := done_mono (more := count) done (by omega)
      rw [exhausted_iff.mpr steps] at impossible
      contradiction
    exact ⟨enough, RunResult.done.inj (done.symm.trans (done_iff.mpr ⟨_, enough, _, steps, terminal⟩))⟩
  · rintro ⟨enough, rfl⟩
    exact done_iff.mpr ⟨_, enough, _, steps, terminal⟩

/-- Stop anywhere along a known path. The runner exposes the exact
intermediate state, including frames and globals. The remaining advances
lead to the original final state, even when it is not terminal. -/
theorem exhausted_before (steps : ExecSteps impl count start final) (le : fuel ≤ count) :
    ∃ mid, run fuel impl start = .outOfFuel mid ∧ ExecSteps impl (count - fuel) mid final := by
  cases h : run fuel impl start with
  | done obs =>
    have late := done_mono h le
    rw [exhausted_iff.mpr steps] at late
    contradiction
  | outOfFuel mid =>
    refine ⟨mid, rfl, exhausted_iff.mp ?_⟩
    rw [← run_after_steps (exhausted_iff.mp h), Nat.add_sub_of_le le]
    exact exhausted_iff.mpr steps

/-- A terminal path separates all exhausted runs from all completed
ones. The observation may be a return or a fault. -/
theorem exhausted_exists_iff (steps : ExecSteps impl count start final)
    (terminal : executeStep impl final = .done obs) :
    (∃ mid, run fuel impl start = .outOfFuel mid) ↔ fuel < count + 1 := by
  constructor
  · rintro ⟨mid, short⟩
    apply Nat.lt_of_not_ge
    intro enough
    have done : run fuel impl start = .done obs := (result_iff steps terminal).mpr ⟨enough, rfl⟩
    rw [short] at done
    contradiction
  · intro short
    obtain ⟨mid, ran, _⟩ := exhausted_before steps (Nat.le_of_lt_succ short)
    exact ⟨mid, ran⟩

/-- Characterize a particular exhausted run and its exact suffix.
Equality of observations alone would lose the intermediate machine state. -/
theorem exhausted_at_iff {mid : MachineState} (steps : ExecSteps impl count start final)
    (terminal : executeStep impl final = .done obs) :
    run fuel impl start = .outOfFuel mid ↔ fuel < count + 1 ∧
      ExecSteps impl fuel start mid ∧ ExecSteps impl (count - fuel) mid final := by
  constructor
  · intro ran
    have short := (exhausted_exists_iff steps terminal).mp ⟨mid, ran⟩
    obtain ⟨other, eq, rest⟩ := exhausted_before steps (Nat.le_of_lt_succ short)
    cases RunResult.outOfFuel.inj (eq.symm.trans ran)
    exact ⟨short, exhausted_iff.mp ran, rest⟩
  · rintro ⟨_, taken, _⟩
    exact exhausted_iff.mpr taken

/-- A finite executable evaluation gives the very same observation at
every sufficiently large fuel bound, including for a fault observation. -/
theorem evaluates_iff_eventually_done :
    ExecEvaluates impl start obs ↔ ∃ threshold, ∀ n ≥ threshold, run n impl start = .done obs := by
  constructor
  · rintro ⟨count, final, steps, terminal⟩
    exact ⟨count + 1, fun _ enough => done_iff.mpr ⟨count, enough, final, steps, terminal⟩⟩
  · rintro ⟨n, done⟩
    exact run_done_sound _ _ _ _ (done n (Nat.le_refl _))

end Fir.LeanIR.Impure.SourceFuel
