import FirBlueprint.Targets.UnifiedMeter

/-! Exact correspondence at the named interpreter boundary. A derivation
determines a sharp fuel threshold and allocation charge. Conversely a
measured return recovers a derivation at exactly that charge. -/

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.SourceMeter
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment

variable {program : ImpureProgram} {entry : Name} {decl : LCNF.Decl .impure}
  {body : LCNF.Code .impure} {args : Array Value} {runtime final : RuntimeState}
  {env : Env} {value : Value} {bytes : Nat}

/-- The final inspection costs one unit of fuel and no allocation bytes.
Every shorter prefix is accepted, with a possibly smaller byte total. -/
theorem UnifiedExecutionBudget.measuredUnder
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (allowed : CanReplay bytes (initialState program entry args runtime)) :
    ∃ advances,
      (∀ fuel ≤ advances, ∃ state cost, cost ≤ bytes ∧
        measuredProgram fuel program entry args runtime = some (.outOfFuel state, cost)) ∧
      (∀ fuel > advances, measuredProgram fuel program entry args runtime =
        some (.done (ReturnedObservation final value), bytes)) := by
  obtain ⟨n, _, steps, terminal⟩ := execution.entryChargedUnder source found code positive bound allowed
  refine ⟨n, ?_, fun _ enough => steps.finished localCharge?_exact terminal enough⟩
  intro fuel short
  obtain ⟨state, cost, path, fits⟩ := steps.take short
  exact ⟨state, cost, fits, path.measured localCharge?_exact⟩

/-- The final inspection costs one unit of fuel and no allocation bytes.
Every shorter prefix is accepted, with a possibly smaller byte total. -/
theorem UnifiedExecutionBudget.measured
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) (within : bytes < UInt32.size) :
    ∃ advances,
      (∀ fuel ≤ advances, ∃ state cost, cost ≤ bytes ∧
        measuredProgram fuel program entry args runtime = some (.outOfFuel state, cost)) ∧
      (∀ fuel > advances, measuredProgram fuel program entry args runtime =
        some (.done (ReturnedObservation final value), bytes)) :=
  execution.measuredUnder source found code positive bound (.inl within)

/-- Given one replayable derivation, the full
final runtime, result and charge are unique, even if they were derived independently. -/
theorem UnifiedExecutionBudget.uniqueResult {other : RuntimeState} {otherValue : Value} {otherBytes : Nat}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (second : UnifiedExecutionBudget program [] runtime env body other (.returned otherValue) otherBytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body)
    (allowed : CanReplay bytes { program, runtime, env, control := .code body }) :
    final = other ∧ value = otherValue ∧ bytes = otherBytes := by
  obtain ⟨n, _, _, path⟩ := execution.chargedYieldsUnder source found code [] allowed
  have done := (SourceFuel.done_iff (fuel := n + 1) (obs := ReturnedObservation final value)).mpr
    ⟨n, Nat.lt_succ_self _, _, path.execSteps, rfl⟩
  obtain ⟨m, _, _, path'⟩ := second.chargedYieldsUnder source found code []
    (.inr (CapacitiesFit.of_return done (result := value) rfl))
  have terminal := FirTalos.Correctness.ExecSteps.final_eq_of_done
    (leftObservation := ReturnedObservation final value) (rightObservation := ReturnedObservation other otherValue)
    path.execSteps rfl path'.execSteps rfl
  refine ⟨congrArg MachineState.runtime terminal,
    Control.yielded.inj (congrArg MachineState.control terminal), ?_⟩
  have first := path.finished (obs := ReturnedObservation final value) (fuel := n + m + 1)
    localCharge?_exact rfl (by omega)
  have last := path'.finished (obs := ReturnedObservation other otherValue) (fuel := n + m + 1)
    localCharge?_exact rfl (by omega)
  exact congrArg Prod.snd (Option.some.inj (first.symm.trans last))

/-- At the given fuel, success of the raw interpreter and a derivation
for the exact charge characterize measured success. The two returns must
agree even though the interpreter omits the fresh-location cursor. -/
theorem unifiedMeasured_atFuel_iff {fuel : Nat} {obs : Observation}
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (returned : obs.outcome = .returned value) :
    measuredProgram fuel program entry args runtime = some (.done obs, bytes) ↔
      runProgram fuel validationExternals program entry args runtime = .done obs ∧
      ∃ final, UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes ∧
        obs = ReturnedObservation final value := by
  constructor
  · intro measured
    obtain ⟨done, safe⟩ := measuredProgram_iff.mp ⟨bytes, Nat.le_refl _, measured⟩
    obtain ⟨final, used, execution, _, same⟩ :=
      unifiedExecution_of_runProgram source found code positive bound safe done returned
    obtain ⟨_, _, steps, terminal⟩ :=
      execution.entryChargedUnder source found code positive bound (.inr (CapacitiesFit.of_return done returned))
    have replay := steps.finished localCharge?_exact terminal (steps.count_lt_of_done done)
    have eq : bytes = used := congrArg Prod.snd (Option.some.inj (measured.symm.trans replay))
    exact ⟨done, final, eq.symm ▸ execution, same⟩
  · rintro ⟨done, final, execution, rfl⟩
    obtain ⟨_, _, steps, terminal⟩ :=
      execution.entryChargedUnder source found code positive bound (.inr (CapacitiesFit.of_return done returned))
    exact steps.finished localCharge?_exact terminal (steps.count_lt_of_done done)

/-- On a successful call, the independent safety condition is necessary
and sufficient for a charged derivation within the chosen reserve. -/
theorem safeInvocation_iff_of_return {fuel reserve : Nat} {obs : Observation}
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    SafeInvocation fuel reserve program entry args runtime ↔
      ∃ final bytes, UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes ∧
        bytes ≤ reserve ∧ obs = ReturnedObservation final value := by
  refine ⟨fun safe => unifiedExecution_of_runProgram source found code positive bound safe done returned, ?_⟩
  rintro ⟨final, bytes, execution, fits, same⟩
  exact (measuredProgram_iff.mp ⟨bytes, fits,
    (unifiedMeasured_atFuel_iff source found code positive bound returned).mpr
      ⟨done, final, execution, same⟩⟩).2

/-- A derivation admits a measured return precisely when every creation
request along the source execution respects the handler's capacity limit. -/
theorem unifiedMeasured_iff_capacities {obs : Observation}
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (returned : obs.outcome = .returned value) :
    (∃ fuel, measuredProgram fuel program entry args runtime = some (.done obs, bytes)) ↔
      CapacitiesFit (initialState program entry args runtime) ∧
      ∃ final, UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes ∧
        obs = ReturnedObservation final value := by
  constructor
  · rintro ⟨fuel, measured⟩
    obtain ⟨done, derivation⟩ := (unifiedMeasured_atFuel_iff source found code positive bound returned).mp measured
    exact ⟨CapacitiesFit.of_return done returned, derivation⟩
  · rintro ⟨fits, final, execution, rfl⟩
    obtain ⟨n, _, last⟩ := execution.measuredUnder source found code positive bound (.inr fits)
    exact ⟨n + 1, last _ (Nat.lt_succ_self _)⟩

/-- A measured successful return below the address bound recovers the
same byte total. Replaying the recovered derivation identifies the charge
by determinism of the meter at the given fuel. -/
theorem unifiedMeasured_iff {obs : Observation}
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (returned : obs.outcome = .returned value) (within : bytes < UInt32.size) :
    (∃ fuel, measuredProgram fuel program entry args runtime = some (.done obs, bytes)) ↔
      ∃ final, UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes ∧
        obs = ReturnedObservation final value := by
  constructor
  · intro measured
    exact ((unifiedMeasured_iff_capacities source found code positive bound returned).mp measured).2
  · rintro ⟨final, execution, rfl⟩
    obtain ⟨n, _, last⟩ := execution.measured source found code positive bound within
    exact ⟨n + 1, last _ (Nat.lt_succ_self _)⟩

end FirBlueprint.Targets.UnifiedFragment
