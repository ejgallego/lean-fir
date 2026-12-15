import Fir.LeanIR.PassCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- An internal `coreStep` transition yields the same `executeStep` transition
for every external implementation. -/
theorem executeStep_of_coreStep_next
    (impl : ExternalImpl) {start body : MachineState}
    (hstep : coreStep start = .next body) :
    executeStep impl start = .next body := by
  simp [executeStep, hstep]

/-- Deterministic single-step prefix transfer for executable `ExecSteps`
between arbitrary machine states (preserving all runtime fields). -/
theorem execSteps_succ_iff
    {impl : ExternalImpl} {start body : MachineState}
    (hstep : executeStep impl start = .next body)
    (n : Nat) (final : MachineState) :
    ExecSteps impl (n + 1) start final ↔ ExecSteps impl n body final := by
  constructor
  · intro h
    cases h with
    | step head tail =>
        rw [hstep] at head
        cases head
        exact tail
  · intro h
    exact .step hstep h

/-- Big-step executable evaluation transfer across a deterministic first step. -/
theorem execEvaluates_iff
    {impl : ExternalImpl} {start body : MachineState}
    (hstep : executeStep impl start = .next body)
    (obs : Observation) :
    ExecEvaluates impl start obs ↔ ExecEvaluates impl body obs := by
  constructor
  · rintro ⟨count, final, steps, done⟩
    cases count with
    | zero =>
        cases steps
        rw [hstep] at done
        cases done
    | succ n =>
        exact ⟨n, final, (execSteps_succ_iff hstep n final).mp steps, done⟩
  · rintro ⟨count, final, steps, done⟩
    exact ⟨count + 1, final, .step hstep steps, done⟩

/-- Exact fueled interpreter transfer across a single `executeStep` transition. -/
theorem run_succ_eq
    {impl : ExternalImpl} {start body : MachineState}
    (hstep : executeStep impl start = .next body)
    (fuel : Nat) :
    run (fuel + 1) impl start = run fuel impl body := by
  simp [run, hstep]

private theorem step_eq_of_coreStep_next
    {externals : ExternalSpec} {start body next : MachineState}
    (hstep : coreStep start = .next body)
    (h : Step externals start next) :
    next = body := by
  cases h with
  | internal transition =>
      rw [hstep] at transition
      cases transition
      rfl
  | external transition _ =>
      rw [hstep] at transition
      cases transition

/-- Relational small-step prefix transfer under any `ExternalSpec` when
`coreStep start = .next body`. -/
theorem steps_succ_iff
    {externals : ExternalSpec} {start body : MachineState}
    (hstep : coreStep start = .next body)
    (n : Nat) (final : MachineState) :
    Steps externals (n + 1) start final ↔ Steps externals n body final := by
  constructor
  · intro h
    cases h with
    | step head tail =>
        cases step_eq_of_coreStep_next hstep head
        exact tail
  · intro h
    exact .step (.internal hstep) h

/-- Relational big-step observation transfer across an internal `coreStep`
transition for arbitrary machine states (preserving all runtime fields). -/
theorem steps_done_iff
    {externals : ExternalSpec} {start body : MachineState}
    (hstep : coreStep start = .next body)
    (obs : Observation) :
    (∃ count final, Steps externals count start final ∧ coreStep final = .done obs) ↔
      (∃ count final, Steps externals count body final ∧ coreStep final = .done obs) := by
  constructor
  · rintro ⟨count, final, steps, done⟩
    cases count with
    | zero =>
        cases steps
        rw [hstep] at done
        cases done
    | succ n =>
        exact ⟨n, final, (steps_succ_iff hstep n final).mp steps, done⟩
  · rintro ⟨count, final, steps, done⟩
    exact ⟨count + 1, final, .step (.internal hstep) steps, done⟩

/-- Relational divergence transfer across an internal `coreStep` transition. -/
theorem diverges_iff
    {externals : ExternalSpec} {start body : MachineState}
    (hstep : coreStep start = .next body) :
    Diverges externals start ↔ Diverges externals body := by
  constructor
  · intro h count
    obtain ⟨state, steps⟩ := h (count + 1)
    exact ⟨state, (steps_succ_iff hstep count state).mp steps⟩
  · intro h count
    cases count with
    | zero => exact ⟨start, .refl start⟩
    | succ n =>
        obtain ⟨state, steps⟩ := h n
        exact ⟨state, .step (.internal hstep) steps⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
