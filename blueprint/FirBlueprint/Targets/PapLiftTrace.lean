import FirBlueprint.Targets.PapLiftCapture
import FirBlueprint.Targets.PapLiftMetadata
import FirBlueprint.Targets.PapLiftMatch
import FirBlueprint.Targets.PapLiftField
import FirBlueprint.Targets.PapLiftUpdates
import FirBlueprint.Targets.PapLiftCountTape
import FirBlueprint.Targets.PapLiftCountSlot
import FirBlueprint.Targets.PapRunExecution

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- Replace the two tables affected by relocation. All runtime data stays fixed. -/
def relocateStore (d : ClosureDispatchTable) (funcs : List Nat) (st : Wasm.Store Host) : Wasm.Store Host :=
  { st with functionIds := funcs, host := { st.host with closureDispatch := d } }

/-- A successful projection trace can be replayed after appending any
dispatch entries. Every earlier target id remains valid. -/
theorem ProjectionTrace.extend (q : Invocation) (i : ScheduleIndices q)
    {hosts : ResolvedHosts} {start final : Wasm.Store Host} {a : Wasm.Value}
    (resolved : resolveHosts (pairModule q) = .ok hosts)
    (trace : ProjectionTrace (filteredPhysical q (filteredBody q i)) hosts.env i.counts
      start final a)
    (extra : ClosureDispatchTable) (funcs : List Nat) :
    let d := start.host.closureDispatch ++ extra
    ProjectionTrace (filteredPhysical q (filteredBody q i)) hosts.env i.counts
      (relocateStore d funcs start) (relocateStore d funcs final) a := by
  intro d
  obtain ⟨addr, live, counted, capture, counts, same, miss, hit, field⟩ := trace
  have pref : counted.host.closureDispatch.toList <+: d.toList := by
    rw [same]
    exact ⟨extra.toList, by simp [d]⟩
  have metadataEq := fun addr metadata => readClosureMetadata_of_dispatchPrefix
    counted.host.runtime.heap counted.host.closureDispatch d
      counted.host.closureDescriptors addr metadata pref
  refine ⟨addr, relocateStore d funcs live, relocateStore d funcs counted, ?_, ?_, rfl,
    closureMatchesStep_redispatch metadataEq miss, closureMatchesStep_redispatch metadataEq hit,
    closureProjStep_return_redispatch _ _ _ _ _ _ _ field d funcs⟩
  · obtain ⟨_, _, _, _, _, alloc, _, _⟩ := partialApplyStep_return_iff.mp capture
    obtain ⟨n, _, _, _, ok, _, _⟩ := allocateClosure_guards alloc
    exact partialApplyStep_redispatch_return _ _ d funcs _ _ _ _ _ _ _ capture
      ((closureTargetId_append_of_ok _ extra _ n ok).trans ok.symm)
  · intro f
    apply countRuns_filteredPhysical_lift_redispatch q i _ resolved (d := d) (funcs := funcs) (counts f)
    intro st next step idx call success
    apply filtered_count_step q _ resolved (step := step) call _ f []
    split at success <;> rename_i h
    · rw [ite_eq_left h]
      exact incrementStep_return_closureDispatch d funcs success
    · rw [ite_eq_right h]
      exact decrementStep_return_closureDispatch d funcs success


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
