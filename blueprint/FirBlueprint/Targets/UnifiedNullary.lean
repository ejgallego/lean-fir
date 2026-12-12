import FirBlueprint.Targets.UnifiedGuardedPreservation
import FirBlueprint.Targets.UnifiedGlobals

/-! Exact named-source execution of a nullary entry. A cache hit skips
the body. A miss runs it under a publication frame, which makes the
result persistent before inserting the global. -/

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.SourceMeter FirBlueprint.Targets.SourceSafety
open private validationExternals from Fir.Validation.LCNF
open private FirBlueprint.Targets.UnifiedFragment.Recovery.recover
  FirBlueprint.Targets.UnifiedFragment.Recovery.Resume
  FirBlueprint.Targets.UnifiedFragment.Recovery.Resume.returned
  FirBlueprint.Targets.UnifiedFragment.Recovery.Resume.transfer from FirBlueprint.Targets.UnifiedRecovery

namespace FirBlueprint.Targets.UnifiedFragment.Nullary

variable {program : ImpureProgram} {entry : Name} {decl : LCNF.Decl .impure}
  {body : LCNF.Code .impure} {runtime final : RuntimeState} {value : Value}
  {obs : Observation} {fuel bytes reserve : Nat}

private abbrev Path := ChargedSteps validationExternals LocalCharge

/-- A hit needs one advance and a terminal inspection. It incurs no
allocation, and even the declaration lookup is skipped. -/
theorem hit_iff (cached : findGlobal? runtime.globals entry = some value) :
    measuredProgram fuel program entry #[] runtime = some (.done obs, bytes) ↔
      2 ≤ fuel ∧ obs = ReturnedObservation runtime value ∧ bytes = 0 := by
  let last : MachineState := { program, runtime, control := .yielded value }
  have path : Path 1 0 (initialState program entry #[] runtime) last := by
    refine .step (cost := 0) ?_ rfl (.refl _)
    simp [executeStep, initialState, coreStep, cached, last]
  have terminal : executeStep validationExternals last = .done (ReturnedObservation runtime value) := rfl
  constructor
  · intro metered
    obtain ⟨enough, same⟩ := (SourceFuel.result_iff path.execSteps terminal).mp (run_eq metered)
    have result := path.finished localCharge?_exact terminal enough
    exact ⟨enough, same, congrArg Prod.snd (Option.some.inj (metered.symm.trans result))⟩
  · rintro ⟨enough, rfl, rfl⟩
    exact path.finished localCharge?_exact terminal enough

theorem published (runtime : RuntimeState) (entry : Name) (value : Value) :
    findGlobal? (runtime.setGlobal entry value).globals entry = some value := by
  simp [RuntimeState.setGlobal, insertGlobal, findGlobal?]

private theorem enter (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (empty : decl.params = #[])
    (miss : findGlobal? runtime.globals entry = none) :
    executeStep validationExternals (initialState program entry #[] runtime) =
      .next { program, runtime, frames := [.cache entry], control := .code body } := by
  simp [executeStep, initialState, coreStep, miss, invokeDecl, found, code, empty, bindParams]

/-- The extra advance after yielding publishes exactly the body result.
In particular its runtime is still available for the next invocation. -/
theorem missSteps
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (empty : decl.params = #[])
    (miss : findGlobal? runtime.globals entry = none)
    (execution : UnifiedExecutionBudget program [] runtime [] body final (.returned value) bytes)
    (allowed : CanReplay bytes (initialState program entry #[] runtime)) :
    ∃ n env joins, ChargedSteps validationExternals LocalCharge (n + 2) bytes
      (initialState program entry #[] runtime)
      { program, runtime := final.setGlobal entry value, env, joins, control := .yielded value } := by
  have first := enter found code empty miss
  obtain ⟨n, env, joins, path⟩ :=
    execution.chargedYieldsUnder source found code [.cache entry] (allowed.advance first)
  let last : MachineState :=
    { program, runtime := final.setGlobal entry value, env, joins, control := .yielded value }
  have cache : Path 1 0
      { program, runtime := final, env, joins, frames := [.cache entry], control := .yielded value }
      last := .step (cost := 0) rfl rfl (.refl _)
  refine ⟨n, env, joins, ?_⟩
  rw [← Nat.zero_add bytes]
  exact ChargedSteps.step first rfl (path.trans cache)

private theorem recoverCold
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (empty : decl.params = #[])
    (miss : findGlobal? runtime.globals entry = none)
    (safe : SafeThrough validationExternals Recovery.PendingCharge fuel
      (initialState program entry #[] runtime) reserve)
    (done : runProgram fuel validationExternals program entry #[] runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    ∃ final bytes, UnifiedExecutionBudget program [] runtime [] body final (.returned value) bytes ∧
      bytes ≤ reserve ∧ obs = ReturnedObservation (final.setGlobal entry value) value := by
  have started : GuardedRun validationExternals Recovery.PendingCharge obs fuel reserve
      (initialState program entry #[] runtime) := ⟨done, ⟨value, returned⟩, safe⟩
  obtain ⟨n, _, _, _, _, entered⟩ := started.advance (enter found code empty miss)
  obtain ⟨final, outcome, cost, m, left, derivation, _, le, exit⟩ :=
    FirBlueprint.Targets.UnifiedFragment.Recovery.recover source obs n (checkedDeclaration source found code) (fun _ _ h => h) entered
  cases exit with
  | transfer lookup => contradiction
  | @returned lastEnv actual v rest =>
    obtain ⟨k, _, _, _, _, published⟩ := rest.advance (t :=
      { program, runtime := final.setGlobal entry v, env := lastEnv, joins := actual, control := .yielded v }) rfl
    have finish := published.done
    cases k with
    | zero => contradiction
    | succ k =>
      have same : ReturnedObservation (final.setGlobal entry v) v = obs := RunResult.done.inj finish
      subst obs
      cases returned
      exact ⟨final, cost, derivation, by omega, rfl⟩

/-- Recover a body derivation up to its yield. The final cache step
is forced by the outstanding frame, and the observation includes
the changes made by recursive persistence. -/
theorem recoverMiss
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (empty : decl.params = #[])
    (miss : findGlobal? runtime.globals entry = none)
    (safe : SafeInvocation fuel reserve program entry #[] runtime)
    (done : runProgram fuel validationExternals program entry #[] runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    ∃ final bytes, UnifiedExecutionBudget program [] runtime [] body final (.returned value) bytes ∧
      bytes ≤ reserve ∧ obs = ReturnedObservation (final.setGlobal entry value) value := by
  exact recoverCold source found code empty miss (Recovery.relax safe) done returned

/-- A cold measured return consists of the ordinary interpreter run,
a charged body derivation at exactly that cost, and publication. -/
theorem miss_iff
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (empty : decl.params = #[])
    (miss : findGlobal? runtime.globals entry = none)
    (returned : obs.outcome = .returned value) :
    measuredProgram fuel program entry #[] runtime = some (.done obs, bytes) ↔
      runProgram fuel validationExternals program entry #[] runtime = .done obs ∧
      ∃ final, UnifiedExecutionBudget program [] runtime [] body final (.returned value) bytes ∧
        obs = ReturnedObservation (final.setGlobal entry value) value := by
  constructor
  · intro metered
    obtain ⟨done, safe⟩ := measuredProgram_iff.mp ⟨bytes, Nat.le_refl _, metered⟩
    obtain ⟨final, cost, execution, _, same⟩ :=
      recoverMiss source found code empty miss safe done returned
    obtain ⟨_, _, _, path⟩ := missSteps source found code empty miss execution
      (.inr (CapacitiesFit.of_return done returned))
    have replay := path.finished (obs := ReturnedObservation (final.setGlobal entry value) value)
      localCharge?_exact rfl (path.count_lt_of_done done)
    have eq : bytes = cost := congrArg Prod.snd (Option.some.inj (metered.symm.trans replay))
    exact ⟨done, final, eq.symm ▸ execution, same⟩
  · rintro ⟨done, final, execution, rfl⟩
    obtain ⟨_, _, _, path⟩ := missSteps source found code empty miss execution
      (.inr (CapacitiesFit.of_return done returned))
    exact path.finished localCharge?_exact rfl (path.count_lt_of_done done)

/-- The same local guards suffice on a cold invocation. The charge
is recovered before the concluding publication. -/
theorem miss_guards_iff
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (empty : decl.params = #[])
    (miss : findGlobal? runtime.globals entry = none)
    (done : runProgram fuel validationExternals program entry #[] runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    GuardsHold (initialState program entry #[] runtime) ↔
      ∃ bytes, measuredProgram fuel program entry #[] runtime = some (.done obs, bytes) := by
  constructor
  · intro guard
    obtain ⟨_, safe⟩ := Recovery.available guard fuel
    obtain ⟨final, cost, execution, _, same⟩ :=
      recoverCold source found code empty miss safe done returned
    exact ⟨cost, (miss_iff source found code empty miss returned).mpr ⟨done, final, execution, same⟩⟩
  · rintro ⟨_, measured⟩
    exact GuardsHold.of_measured measured returned

/-- A hit satisfies the guards independently of the declaration. -/
theorem hit_guards (cached : findGlobal? runtime.globals entry = some value) :
    GuardsHold (initialState program entry #[] runtime) :=
  GuardsHold.of_measured ((hit_iff (fuel := 2) cached).mpr ⟨by decide, rfl, rfl⟩) rfl

/-- The observation omits global bindings. It changes precisely when
marking the result persistent modifies the heap. -/
theorem observation_iff (runtime : RuntimeState) (entry : Name) (value : Value) :
    ReturnedObservation (runtime.setGlobal entry value) value = ReturnedObservation runtime value ↔
      (runtime.markPersistent value).heap = runtime.heap := by
  simp [ReturnedObservation, RuntimeState.setGlobal]

/-- The measured first call and the repeated call have the same outcome
and trace. Only the first incurs the body charge. -/
theorem repeat_iff
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (empty : decl.params = #[])
    (miss : findGlobal? runtime.globals entry = none)
    (execution : UnifiedExecutionBudget program [] runtime [] body final (.returned value) bytes)
    (allowed : CanReplay bytes (initialState program entry #[] runtime)) :
    let publishedState := final.setGlobal entry value
    let report := ReturnedObservation publishedState value
    ∃ n, (∀ {fuel obs cost}, measuredProgram fuel program entry #[] runtime = some (.done obs, cost) ↔
      n + 3 ≤ fuel ∧ obs = report ∧ cost = bytes) ∧
      (∀ {fuel obs cost}, measuredProgram fuel program entry #[] publishedState = some (.done obs, cost) ↔
        2 ≤ fuel ∧ obs = report ∧ cost = 0) := by
  obtain ⟨n, _, _, path⟩ := missSteps source found code empty miss execution allowed
  refine ⟨n, ?_, hit_iff (published _ _ _)⟩
  intro fuel obs cost
  constructor
  · intro metered
    obtain ⟨enough, same⟩ := (SourceFuel.result_iff path.execSteps
      (obs := ReturnedObservation (final.setGlobal entry value) value) rfl).mp (run_eq metered)
    have replay := path.finished (obs := ReturnedObservation (final.setGlobal entry value) value)
      localCharge?_exact rfl enough
    exact ⟨enough, same, congrArg Prod.snd (Option.some.inj (metered.symm.trans replay))⟩
  · rintro ⟨enough, rfl, rfl⟩
    exact path.finished localCharge?_exact rfl enough

end FirBlueprint.Targets.UnifiedFragment.Nullary
