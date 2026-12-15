import FirBlueprint.Targets.PapPhysicalCallee
import FirBlueprint.Targets.PapPhysicalHost
import FirBlueprint.Targets.PapPhysicalDispatch
import FirBlueprint.Targets.PapPhysicalCapture
import FirBlueprint.Targets.PapPhysicalFuel
import FirBlueprint.Targets.PapPhysicalDomain
import FirBlueprint.Targets.PapPhysicalResources
import FirBlueprint.Targets.PapPhysicalCheck

open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- All the calls in the count tape execute at the same nesting depth.
With the indicated concrete host behavior, the fuel cutoff depends only
on the depth of the successful saturated arm and the projection call. -/
theorem filtered_run (q : Invocation) (i : ScheduleIndices q)
    {env : Wasm.HostEnv Host} {start live counted final : Wasm.Store Host}
    {a b addr x : Wasm.Value} :
    let m := filteredPhysical q (filteredBody q i)
    (∀ f, Wasm.run f m i.projPartial start [a] env = .Success [addr] live) →
    (∀ f, CountRuns m env addr f i.counts live counted) →
    (∀ f, Wasm.run f m i.projMatch0 counted [addr] env = .Success [.i32 0] counted) →
    (∀ f, Wasm.run f m i.projMatch1 counted [addr] env = .Success [.i32 1] final) →
    (∀ f, Wasm.run f m i.projField final [addr] env = .Success [x] final) →
    ∀ tail fuel, Wasm.run fuel m ((pairModule q).imports.size + 1)
      start (b :: a :: tail) env =
      if fuel < 4 then .OutOfFuel else .Success ((if q.first then x else b) :: tail) final := by
  intro m capture counts miss hit field tail fuel
  have toDispatch (f : Nat) :
      Wasm.exec (f+1) m start ⟨[a,b], [.i32 0, .i32 0], []⟩ (filteredBody q i) env =
      Wasm.exec (f+1) m counted ⟨[a,b], [addr, .i32 0], []⟩
        (dispatchBranchTape i.projMatch0 i.projPartial i.projMatch1 i.projField
          (pairModule q).imports.size [.unreachable] ++
          [.localGet 3, .localSet 3, .localGet 3, .ret]) env := by
    unfold filteredBody
    rw [List.append_assoc, List.append_assoc, exec_capture_prefix (capture f),
      exec_count_tape (counts f), pairDispatchTape, List.append_assoc]
    rfl
  split
  · rename_i low
    apply filteredPhysical_run_main_outOfFuel
    cases fuel with
    | zero => simp only [filteredBody, List.cons_append, Wasm.exec, Wasm.execOne.eq_def]
    | succ f =>
      rw [toDispatch]
      exact dispatchBranch_outOfFuel _ _ _ low miss hit field
        (filteredPhysical_callee_run_zero q _ _ final env)
  · rename_i high
    obtain ⟨f, eq⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
    subst fuel
    apply filteredPhysical_run_main_return
    rw [toDispatch (f+3)]
    exact dispatch_saturated_exec f _ _ (miss _) (hit _) (field _)
      (filteredPhysical_callee_run q _ f x b [] final env)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
