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

/-- The selected projection does not inspect the fallback program. Its
body runs at depth four for any callee index with the stated behaviour. -/
theorem projection_body (q : Invocation) (i : ScheduleIndices q)
    {m : Wasm.Module} {env : Wasm.HostEnv Host} {start live counted final : Wasm.Store Host}
    {a b addr x : Wasm.Value} (fn : Nat) (fallback : Wasm.Program) :
    (∀ f, Wasm.run f m i.projPartial start [a] env = .Success [addr] live) →
    (∀ f, CountRuns m env addr f i.counts live counted) →
    (∀ f, Wasm.run f m i.projMatch0 counted [addr] env = .Success [.i32 0] counted) →
    (∀ f, Wasm.run f m i.projMatch1 counted [addr] env = .Success [.i32 1] final) →
    (∀ f, Wasm.run f m i.projField final [addr] env = .Success [x] final) →
    Wasm.run 0 m fn final [b,x] env = .OutOfFuel →
    (∀ f, Wasm.run (f+1) m fn final [b,x] env =
      .Success [if q.first then x else b] final) →
    ∀ fuel, Wasm.exec fuel m start ⟨[a,b], [.i32 0, .i32 0], []⟩
      ([.localGet 0, .call i.projPartial, .localSet 2] ++
        i.counts.flatMap (fun j => [Wasm.Instruction.localGet 2, .call j]) ++
        (dispatchBranchTape i.projMatch0 i.projPartial i.projMatch1 i.projField fn fallback ++
         [.localGet 3]) ++ [.localSet 3, .localGet 3, .ret]) env =
      if fuel < 4 then .OutOfFuel else .Return final [if q.first then x else b] := by
  intro capture counts miss hit field zero callee fuel
  cases fuel with
  | zero => simp only [List.cons_append, Wasm.exec, Wasm.execOne.eq_def, Nat.zero_lt_succ, ↓reduceIte]
  | succ f =>
    rw [List.append_assoc, List.append_assoc, exec_capture_prefix (capture f),
      exec_count_tape (counts f), List.append_assoc]
    split
    · rename_i low
      exact dispatchBranch_outOfFuel _ _ _ low miss hit field zero
    · rename_i high
      obtain ⟨n, rfl⟩ : ∃ n, f = n+3 := ⟨f-3, by omega⟩
      exact dispatch_saturated_exec n _ _ (miss _) (hit _) (field _) (callee n)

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
  have body : Wasm.exec fuel m start ⟨[a,b], [.i32 0, .i32 0], []⟩ (filteredBody q i) env =
      if fuel < 4 then .OutOfFuel else .Return final [if q.first then x else b] :=
    projection_body q i (pairModule q).imports.size [.unreachable] capture counts miss hit field
      (filteredPhysical_callee_run_zero q _ _ final env)
      (fun f => filteredPhysical_callee_run q _ f x b [] final env) fuel
  by_cases low : fuel < 4 <;> simp only [low, ↓reduceIte] at body ⊢
  · exact filteredPhysical_run_main_outOfFuel q _ tail body
  · exact filteredPhysical_run_main_return q _ tail body


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
