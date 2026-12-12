import FirBlueprint.Targets.UnifiedCodeOrigin
import FirBlueprint.Targets.UnifiedFirstFailure

/-! The exact failure threshold and last accepted interpreter state
for all prefixes of an admitted returning invocation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment

open Recovery

variable {program : ImpureProgram} {entry : Name} {s next : MachineState}
  {args : Array Value} {runtime : RuntimeState} {value : Value}
  {count fuel : Nat} {obs : Observation}

private theorem letCost {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (source : UnifiedProgram s.program entry)
    (done : run fuel validationExternals s = .done obs)
    (returned : obs.outcome = .returned value)
    (ctrl : s.control = .code (.let decl tail))
    (checked : Origin s.program (.let decl tail))
    (step : executeStep validationExternals s = .next next)
    (guard : StepGuard s) :
    ∃ cost, LetCharge s decl cost := by
  obtain ⟨_, body⟩ := checked.checked source
  obtain ⟨⟨locals, kind, admissible⟩, _⟩ := body.letParts
  obtain ⟨result, evaluated⟩ : ∃ result, evalLetValue s decl = .ok result := by
    cases eq : evalLetValue s decl with
    | error => simp [executeStep, coreStep, ctrl, eq, fail] at step
    | ok => exact ⟨_, rfl⟩
  by_cases call : ∃ name operands, decl.value = .fap name operands
  · obtain ⟨name, operands, binder⟩ := call
    cases eval : evalArgs s.env operands with
    | error => simp [evalLetValue, binder, eval, Bind.bind, Except.bind] at evaluated
    | ok values =>
      rw [binder] at admissible
      obtain ⟨target, env, rfl, found, positive, bound⟩ := saturated admissible eval
      cases code : target.value with
      | code =>
        exact ⟨0, by simp only [LetCharge, binder, found, code]⟩
      | extern =>
        obtain ⟨cost, inputs⟩ := externalCost ctrl source guard done returned binder eval found positive bound code
        exact ⟨cost, by simp [LetCharge, binder, found, code, eval, inputs]⟩
  · push Not at call
    simpa only [LetCharge] using directCost ctrl guard evaluated

/-- On every advancing step of a returning invocation the guard
exactly characterizes charge availability. Later failures are allowed.
The named entry may have arity zero or hit the global cache. -/
theorem guard_iff_charge
    (source : UnifiedProgram program entry)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value)
    (path : ExecSteps validationExternals count (initialState program entry args runtime) s)
    (step : executeStep validationExternals s = .next next) :
    StepGuard s ↔ ∃ cost, LocalCharge s cost := by
  refine ⟨?_, fun ⟨_, paid⟩ => paid.guard⟩
  intro guard
  obtain ⟨same, provenance⟩ := Origin.reachable path
  have more := SourceFuel.done_mono (more := count + fuel) done (by omega)
  rw [SourceFuel.run_after_steps path] at more
  unfold LocalCharge
  cases ctrl : s.control <;> try exact ⟨0, rfl⟩
  rename_i code
  cases code <;> try exact ⟨0, rfl⟩
  case inc =>
    simp only [StepGuard, ctrl] at guard
    exact ⟨0, rfl, guard⟩
  case «let» decl tail =>
    subst program
    exact letCost source more returned ctrl (provenance _ ctrl) step guard

theorem Diagnostic.step_iff
    (source : UnifiedProgram program entry)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value)
    (path : ExecSteps validationExternals count (initialState program entry args runtime) s)
    (step : executeStep validationExternals s = .next next) :
    failure? s = none ↔ ∃ cost, localCharge? s = some cost := by
  simp only [failure?_iff, localCharge?_exact step, guard_iff_charge source done returned path step]

namespace Diagnostic

open private clear_next from FirBlueprint.Targets.UnifiedFirstFailure
open SourceMeter

private theorem clear_iff_meter {steps : Nat}
    (source : UnifiedProgram program entry)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value)
    (path : ExecSteps validationExternals count (initialState program entry args runtime) s) :
    Clear s steps ↔ SourceMeter.measure validationExternals localCharge? steps s ≠ none := by
  induction steps generalizing s count with
  | zero => exact iff_of_true (fun lt => False.elim (Nat.not_lt_zero _ lt)) (by simp [SourceMeter.measure])
  | succ steps ih =>
    rw [SourceMeter.measure]
    cases step : executeStep validationExternals s with
    | done obs => exact iff_of_true (none_iff.mp (by simp [first?, step])) (by simp)
    | next next =>
      have extended : ExecSteps validationExternals (count + 1)
          (initialState program entry args runtime) next :=
        FirTalos.Concrete.execSteps_trans_exact (suffixCount := 1) path (.step step (.refl _))
      rw [clear_next step, guard_iff_charge source done returned path step, ih extended]
      simp only [← localCharge?_exact step]
      cases localCharge? s <;> cases SourceMeter.measure validationExternals localCharge? steps next <;> simp

/-- On an admitted returning run the meter accepts exactly the prefixes
ending before any failure. The prefix fuel is independent of the fuel
witnessing return. There is no arity or argument binding premise. -/
theorem prefix_iff (inspections : Nat)
    (source : UnifiedProgram program entry)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    first? inspections (initialState program entry args runtime) = none ↔
      measuredProgram inspections program entry args runtime ≠ none :=
  none_iff.trans (clear_iff_meter source done returned (.refl _))

theorem prefix_reserve_iff (inspections : Nat)
    (source : UnifiedProgram program entry)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    (∃ reserve, SafeInvocation inspections reserve program entry args runtime) ↔
      first? inspections (initialState program entry args runtime) = none := by
  rw [prefix_iff inspections source done returned]
  constructor
  · rintro ⟨reserve, safe⟩ rejected
    obtain ⟨cost, _, eq⟩ := (safe_iff localCharge?_exact).mp safe
    cases rejected.symm.trans eq
  · intro accepted
    obtain ⟨⟨out, cost⟩, read⟩ := Option.ne_none_iff_exists'.mp accepted
    exact ⟨cost, (sufficient_iff localCharge?_exact read).mpr (Nat.le_refl _)⟩

/-- Even when the entry itself is a cache hit, successful returns are
metered exactly when every reachable advancing step passes the guards. -/
theorem returning_iff
    (source : UnifiedProgram program entry)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    GuardsHold (initialState program entry args runtime) ↔
      ∃ cost, measuredProgram fuel program entry args runtime = some (.done obs, cost) := by
  rw [← none_iff_of_done done, prefix_iff fuel source done returned]
  constructor
  · intro metered
    obtain ⟨⟨out, cost⟩, read⟩ := Option.ne_none_iff_exists'.mp metered
    have same := (run_eq read).symm.trans done
    subst out
    exact ⟨cost, read⟩
  · rintro ⟨cost, read⟩
    simp [read]

theorem rejected_iff_first (inspections : Nat)
    (source : UnifiedProgram program entry)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    measuredProgram inspections program entry args runtime = none ↔
      ∃ n why, first? inspections (initialState program entry args runtime) = some (n, why) := by
  rw [← not_ne_iff, ← prefix_iff inspections source done returned]
  cases first? inspections (initialState program entry args runtime) with
  | none => simp
  | some p => cases p; simp

/-- At the last accepted prefix, recover its residual state and the
least reserve. All longer prefixes are rejected at the very next step. -/
theorem last_accepted {n why inspections}
    (source : UnifiedProgram program entry)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value)
    (hit : first? inspections (initialState program entry args runtime) = some (n, why)) :
    ∃ current next bytes,
      measuredProgram n program entry args runtime = some (.outOfFuel current, bytes) ∧
      executeStep validationExternals current = .next next ∧ Violation current why ∧
      (∀ reserve, SafeInvocation n reserve program entry args runtime ↔ bytes ≤ reserve) ∧
      (∀ k, measuredProgram k program entry args runtime = none ↔ n < k) := by
  obtain ⟨_, clear, current, next, path, step, bad⟩ := some_iff.mp hit
  have before := (prefix_iff n source done returned).mp (none_iff.mpr clear)
  obtain ⟨⟨out, bytes⟩, read⟩ := Option.ne_none_iff_exists'.mp before
  have same := (run_eq read).symm.trans (SourceFuel.exhausted_iff.mpr path)
  subst out
  refine ⟨current, next, bytes, read, step, bad, fun _ =>
    sufficient_iff localCharge?_exact read, ?_⟩
  intro k
  rw [rejected_iff_first k source done returned, first_at hit]
  split <;> rename_i condition <;> simp [condition]

end Diagnostic

end FirBlueprint.Targets.UnifiedFragment
