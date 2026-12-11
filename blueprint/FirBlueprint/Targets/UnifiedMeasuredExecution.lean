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
theorem UnifiedExecutionBudget.measured
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) (within : bytes < UInt32.size) :
    ∃ advances,
      (∀ fuel ≤ advances, ∃ state cost, cost ≤ bytes ∧
        measuredProgram fuel program entry args runtime = some (.outOfFuel state, cost)) ∧
      (∀ fuel > advances, measuredProgram fuel program entry args runtime =
        some (.done (ReturnedObservation final value), bytes)) := by
  obtain ⟨n, _, steps, terminal⟩ := execution.entryCharged source found code positive bound within
  refine ⟨n, ?_, fun _ enough => steps.finished localCharge?_exact terminal enough⟩
  intro fuel short
  obtain ⟨state, cost, path, fits⟩ := steps.take short
  exact ⟨state, cost, fits, path.measured localCharge?_exact⟩

/-- Among derivations fitting the interpreter's Array bound the full
final runtime, result and charge are unique, even if they were derived independently. -/
theorem UnifiedExecutionBudget.uniqueResult {other : RuntimeState} {otherValue : Value} {otherBytes : Nat}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (second : UnifiedExecutionBudget program [] runtime env body other (.returned otherValue) otherBytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body)
    (within : bytes < UInt32.size) (also : otherBytes < UInt32.size) :
    final = other ∧ value = otherValue ∧ bytes = otherBytes := by
  obtain ⟨n, _, _, path⟩ := execution.chargedYields source found code within []
  obtain ⟨m, _, _, path'⟩ := second.chargedYields source found code also []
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
  · rintro ⟨fuel, measured⟩
    obtain ⟨done, safe⟩ := measuredProgram_iff.mp ⟨bytes, Nat.le_refl _, measured⟩
    obtain ⟨final, used, execution, fits, same⟩ :=
      unifiedExecution_of_runProgram source found code positive bound within safe done returned
    obtain ⟨_, _, steps, terminal⟩ :=
      execution.entryCharged source found code positive bound (Nat.lt_of_le_of_lt fits within)
    have replay := steps.finished localCharge?_exact terminal (steps.count_lt_of_done done)
    have eq : bytes = used := congrArg Prod.snd (Option.some.inj (measured.symm.trans replay))
    exact ⟨final, eq.symm ▸ execution, same⟩
  · rintro ⟨final, execution, rfl⟩
    obtain ⟨n, _, last⟩ := execution.measured source found code positive bound within
    exact ⟨n + 1, last _ (Nat.lt_succ_self _)⟩

end FirBlueprint.Targets.UnifiedFragment
