import FirBlueprint.Targets.UnifiedArrayExtension
import FirBlueprint.Targets.UnifiedMeasuredExecution

/-! Exact observations and fuel thresholds for the mixed UInt64 example. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open private validationExternals from Fir.Validation.LCNF
open private someInfo from FirBlueprint.Targets.UnifiedFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ArrayExtension

/-- The box at zero is shared by the Array at one and the constructor at
two. Each of the six external requests has a specified response. -/
def mixedFinal (x : UInt64) : RuntimeState :=
  let zero := Value.object (.tagged 0)
  let one := Value.object (.tagged 1)
  let box := Value.object (.heap 0)
  let array := Value.object (.heap 1)
  { nextLocation := 3
    heap := [(2, semanticConstructorCell someInfo #[box]),
      (1, semanticArrayCell #[zero, box] 4), (0, { semanticBoxCell (.uint64 x) with rc := 2 })]
    trace := #[
      ⟨``Array.emptyWithCapacity, #[.erased, .object (.tagged 4)], array⟩,
      ⟨``Array.push, #[.erased, array, zero], array⟩,
      ⟨``Array.size, #[.erased, array], one⟩,
      ⟨``Array.push, #[.erased, array, box], array⟩,
      ⟨``Nat.add, #[one, zero], one⟩,
      ⟨``Array.get!Internal, #[.erased, zero, array, one], box⟩] }

def mixedStart (x : UInt64) : MachineState :=
  initialState mixedArrayScalarJoinRCProgram mixedArrayScalarJoinRCEntry #[.scalar (.uint64 x)] {}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The 30th advance has yielded the input word. The next inspection
reports the complete observation. -/
theorem mixedTrace (x : UInt64) :
    ∃ state, run 30 validationExternals (mixedStart x) = .outOfFuel state ∧
      state.runtime = mixedFinal x ∧ state.control = .yielded (.scalar (.uint64 x)) ∧
      executeStep validationExternals state =
        .done (ReturnedObservation (mixedFinal x) (.scalar (.uint64 x))) := by
  let last := match run 30 validationExternals (mixedStart x) with
    | .outOfFuel state => state
    | .done _ => mixedStart x
  refine ⟨last, ?_, ?_, ?_, ?_⟩ <;> unfold last <;> cbv

/-- The extra inspection is necessary and sufficient. Both the exact
observation and the sharp threshold hold independently of the input bits. -/
theorem mixedRun_iff (x : UInt64) {fuel : Nat} {obs : Observation} :
    runProgram fuel validationExternals mixedArrayScalarJoinRCProgram mixedArrayScalarJoinRCEntry
      #[.scalar (.uint64 x)] {} = .done obs ↔
      31 ≤ fuel ∧ obs = ReturnedObservation (mixedFinal x) (.scalar (.uint64 x)) := by
  obtain ⟨last, prefixRun, _, _, finish⟩ := mixedTrace x
  have path := SourceFuel.exhausted_iff.mp prefixRun
  have completes (n : Nat) (enough : 31 ≤ n) :
      run n validationExternals (mixedStart x) =
        .done (ReturnedObservation (mixedFinal x) (.scalar (.uint64 x))) :=
    SourceFuel.done_iff.mpr ⟨30, enough, last, path, finish⟩
  constructor
  · intro done
    have enough : 31 ≤ fuel := by
      by_contra insufficient
      have impossible := SourceFuel.done_mono (start := mixedStart x) (more := 30) done (by omega)
      rw [prefixRun] at impossible
      contradiction
    exact ⟨enough, RunResult.done.inj (done.symm.trans (completes fuel enough))⟩
  · rintro ⟨enough, rfl⟩
    exact completes fuel enough

open private mixedExecution mixedDecl mixedBody mixedBytes mixedInitial Compiles
  from FirBlueprint.Targets.UnifiedArrayExtension

/-- Identify even the fields of the runtime that do not appear in the
observation by comparing the terminal machine states. -/
theorem mixedExact (x : UInt64) :
    UnifiedExecutionBudget mixedArrayScalarJoinRCProgram [] {}
      [(⟨`input⟩, .scalar (.uint64 x))] mixedBody (mixedFinal x) (.returned (.scalar (.uint64 x))) 144 := by
  obtain ⟨final, execution⟩ := mixedExecution x
  obtain ⟨last, prefixRun, exactRuntime, _, finish⟩ := mixedTrace x
  obtain ⟨count, _, _, path⟩ := execution.chargedYields (decl := mixedDecl)
    (name := mixedArrayScalarJoinRCEntry) mixedArrayScalarJoinRC_unifiedProgram rfl rfl (by decide +kernel) []
  have same := FirTalos.Correctness.ExecSteps.final_eq_of_done
    (leftObservation := ReturnedObservation final (.scalar (.uint64 x)))
    (ExecSteps.step (first := mixedStart x) (by cbv) path.execSteps) rfl
    (SourceFuel.exhausted_iff.mp prefixRun) finish
  have eq : final = mixedFinal x := (congrArg MachineState.runtime same).trans exactRuntime
  subst final
  exact execution

/-- Below 31 fuel the runner cannot report success. From 31 onward the
exact charge is the box (40), the Array (64) and the constructor (40). -/
theorem mixedMeasured_iff (x : UInt64) {fuel bytes : Nat} {obs : Observation} :
    measuredProgram fuel mixedArrayScalarJoinRCProgram mixedArrayScalarJoinRCEntry
      #[.scalar (.uint64 x)] {} = some (.done obs, bytes) ↔
      31 ≤ fuel ∧ obs = ReturnedObservation (mixedFinal x) (.scalar (.uint64 x)) ∧ bytes = 144 := by
  obtain ⟨_, _, steps, terminal⟩ := (mixedExact x).entryCharged (decl := mixedDecl)
    (name := mixedArrayScalarJoinRCEntry) (args := #[.scalar (.uint64 x)])
    mixedArrayScalarJoinRC_unifiedProgram rfl rfl (by decide) rfl (by decide +kernel)
  constructor
  · intro measured
    have done := SourceMeter.run_eq measured
    obtain ⟨enough, same⟩ := (mixedRun_iff x).mp done
    have replay := steps.finished localCharge?_exact terminal (steps.count_lt_of_done done)
    exact ⟨enough, same, congrArg Prod.snd (Option.some.inj (measured.symm.trans replay))⟩
  · rintro ⟨enough, rfl, rfl⟩
    exact steps.finished localCharge?_exact terminal
      (steps.count_lt_of_done ((mixedRun_iff x).mpr ⟨enough, rfl⟩))

theorem mixedReserve_iff (x : UInt64) {fuel reserve : Nat} (enough : 31 ≤ fuel) :
    SafeInvocation fuel reserve mixedArrayScalarJoinRCProgram mixedArrayScalarJoinRCEntry
      #[.scalar (.uint64 x)] {} ↔ 144 ≤ reserve :=
  SourceMeter.sufficient_iff localCharge?_exact ((mixedMeasured_iff x).mpr ⟨enough, rfl, rfl⟩)

/-- One compiled export realizes the specified heap and six requests,
including the exact heap cursor and the two owners of the original box. -/
theorem mixedExport :
    ∃ symbolic target hosts, Compiles mixedArrayScalarJoinRCProgram symbolic target hosts ∧
      ∀ x : UInt64, ConcreteExportTerminatesWith hosts.env target.wasmModule mixedArrayScalarJoinRCEntry.toString
        mixedInitial [.i64 x] (RefinedReturnPost (mixedFinal x) (.scalar (.uint64 x)) .uint64 []) := by
  obtain ⟨sym, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution (decl := mixedDecl) (body := mixedBody)
      (paramKinds := #[.uint64]) (resultKind := .uint64)
      mixedArrayScalarJoinRC_unifiedProgram rfl rfl (by decide) (by cbv) rfl
  refine ⟨sym, target, hosts, ⟨lowered, validated, adapted, resolved⟩, ?_⟩
  intro x
  have state : ExecutionState unifiedProvider {} mixedInitial (initialWitness #[] #[]) 144 :=
    ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [], by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields],
      rfl, rfl, ⟨rfl, rfl⟩, by constructor <;> decide +kernel⟩
  exact (agree (args := #[.scalar (.uint64 x)]) (physical := [.i64 x])
    state rfl (.cons (.word64 .uint64) .nil) (mixedExact x)).2

end FirBlueprint.Targets.UnifiedFragment.ArrayExtension
