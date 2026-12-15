import FirBlueprint.Targets.PapLiftEntry
import FirBlueprint.Targets.PapLiftCallee
import FirBlueprint.Targets.PapLiftFixed
import FirBlueprint.Targets.PapLiftDomain
import FirBlueprint.Targets.PapLiftHosts
import FirBlueprint.Targets.PapRunExecution

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

private theorem transfer_counts {m m' : Wasm.Module} {env env' : Wasm.HostEnv Host}
    {addr : Wasm.Value} {f : Nat} {ids : List Nat} {s last : Wasm.Store Host}
    (runs : CountRuns m env addr f ids s last)
    (agree : ∀ j ∈ ids, ∀ st, Wasm.run f m j st [addr] env = Wasm.run f m' j st [addr] env') :
    CountRuns m' env' addr f ids s last := by
  induction runs with
  | nil => exact .nil _
  | cons step _ ih =>
    exact .cons ((agree _ List.mem_cons_self _).symm.trans step)
      (ih fun _ mem => agree _ (List.mem_cons_of_mem _ mem))

/-- The ordinary caller can use any host environment agreeing with the
ordinary resolution on the retained prefix. The four omitted imports
are never called along this trace. -/
theorem ProjectionTrace.ordinary (q : Invocation) (i : ScheduleIndices q)
    {small full : ResolvedHosts} {start final : Wasm.Store Host} {a : Wasm.Value}
    (filtered : resolveHosts (pairModule q) = .ok small)
    (resolved : resolveHosts q.symbolicModule = .ok full)
    (trace : ProjectionTrace (filteredPhysical q (filteredBody q i)) small.env i.counts
      start final a)
    (env : Wasm.HostEnv Host)
    (agree : ∀ j, j < (pairModule q).imports.size → env.funcs[j]? = full.env.funcs[j]?)
    (b : Wasm.Value) (tail : List Wasm.Value) (fuel : Nat) :
    Wasm.run fuel (q.physicalModule i.body) (q.symbolicModule.imports.size + 1)
      start (b :: a :: tail) env =
      if fuel < 4 then .OutOfFuel else .Success ((if q.first then a else b) :: tail) final := by
  have move (j : Nat)
      (mem : j ∈ [i.projPartial, i.projMatch0, i.projMatch1, i.projField] ++ i.counts)
      (f : Nat) (s : Wasm.Store Host) (x : Wasm.Value) :
      Wasm.run f (filteredPhysical q (filteredBody q i)) j s [x] small.env =
      Wasm.run f (q.physicalModule i.body) j s [x] env := by
    have lt := (pairModule_import_slot_iff_mem_visited q i j).mpr mem
    rw [filteredPhysical_run_import_eq q _ i.body filtered resolved lt]
    apply run_import_slot_env_congr _ _ _ _ (agree j lt).symm
    rw [show (q.physicalModule i.body).imports.length = q.symbolicModule.imports.size by
      simp [physicalModule], symbolicModule_imports_size_eq_pairModule_add_four]
    omega
  obtain ⟨addr, live, counted, capture, counts, _, miss, hit, field⟩ := trace
  have body : Wasm.exec fuel (q.physicalModule i.body) start
      ⟨[a,b], [.i32 0, .i32 0], []⟩ i.body env =
      if fuel < 4 then .OutOfFuel else .Return final [if q.first then a else b] := by
    apply projection_body q i q.symbolicModule.imports.size
      (dispatchBranchTape i.mainMatch0 i.mainPartial i.mainMatch1 i.mainField
        (q.symbolicModule.imports.size + 1) [.unreachable])
      (live := live) (counted := counted) (addr := addr)
    · intro f
      rw [← move _ (by simp)]
      exact filteredPhysical_run_projPartial_tail q i _ [] filtered capture f
    · exact fun f => transfer_counts (counts f)
        (fun j mem st => move j (List.mem_append_right _ mem) f st addr)
    · intro f
      rw [← move _ (by simp)]
      exact filteredPhysical_run_projMatch0_tail q i _ [] filtered miss f
    · intro f
      rw [← move _ (by simp)]
      exact filteredPhysical_run_projMatch1_tail q i _ [] filtered hit f
    · intro f
      rw [← move _ (by simp)]
      exact filteredPhysical_run_projField_tail q i _ [] filtered field f
    · exact physicalModule_callee_run_zero q _ _ final env
    · exact fun f => physicalModule_callee_run q _ f a b [] final env
  by_cases low : fuel < 4 <;> simp only [low, ↓reduceIte] at body ⊢
  · exact physicalModule_run_main_outOfFuel q _ tail body
  · exact physicalModule_run_main_return q _ tail body


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
