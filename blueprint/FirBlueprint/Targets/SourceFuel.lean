import FirTalos.ConcreteArrayExternal

/-! Exact fuel accounting for the executable LCNF interpreter. -/

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.SourceFuel

variable {impl : ExternalImpl} {start final : MachineState} {count fuel : Nat}
  {obs : Observation}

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
  refine ⟨FirTalos.Concrete.execSteps_of_run_outOfFuel, fun steps => ?_⟩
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
    have enough : count < fuel := by
      by_contra insufficient
      have impossible := done_mono (more := count) done (by omega)
      rw [exhausted_iff.mpr steps] at impossible
      contradiction
    exact ⟨enough, RunResult.done.inj (done.symm.trans (done_iff.mpr ⟨_, enough, _, steps, terminal⟩))⟩
  · rintro ⟨enough, rfl⟩
    exact done_iff.mpr ⟨_, enough, _, steps, terminal⟩

/-- A finite executable evaluation gives the very same observation at
every sufficiently large fuel bound, including for a fault observation. -/
theorem evaluates_iff_eventually_done :
    ExecEvaluates impl start obs ↔ ∃ threshold, ∀ n ≥ threshold, run n impl start = .done obs := by
  constructor
  · rintro ⟨count, final, steps, terminal⟩
    exact ⟨count + 1, fun _ enough => done_iff.mpr ⟨count, enough, final, steps, terminal⟩⟩
  · rintro ⟨n, done⟩
    exact run_done_sound _ _ _ _ (done n (Nat.le_refl _))

end FirBlueprint.Targets.SourceFuel
