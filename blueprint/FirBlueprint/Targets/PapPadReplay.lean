import FirBlueprint.Targets.PapRunExecution

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation
open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness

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

/-- A filtered projection trace replays verbatim on any relocated physical module
`m` carrying the adapted imports of `pairModule q`, provided function index `k`
implements the projection callee on `(final, [b, a])` under `small.env`. -/
theorem ProjectionTrace.replay (q : PairProgram.Invocation) (i : ScheduleIndices q)
    {small : ResolvedHosts} {start final : Wasm.Store Host} {a b : Wasm.Value}
    (filtered : FirTalos.Concrete.resolveHosts (pairModule q) = .ok small)
    (trace : ProjectionTrace (filteredPhysical q (filteredBody q i)) small.env i.counts
      start final a)
    {m : Wasm.Module}
    (hImports : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    (k : Nat)
    (hCallee : ∀ fuel, Wasm.run fuel m k final [b, a] small.env =
      if fuel = 0 then .OutOfFuel else .Success [if q.first then a else b] final)
    (fuel : Nat) :
    Wasm.exec fuel m start ⟨[a, b], [.i32 0, .i32 0], []⟩
      ([.localGet 0, .call i.projPartial, .localSet 2] ++
        i.counts.flatMap (fun id => [Wasm.Instruction.localGet 2, .call id]) ++
        pairDispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField k ++
        [.localSet 3, .localGet 3, .ret]) small.env =
      if fuel < 4 then .OutOfFuel else .Return final [if q.first then a else b] := by
  have move (j : Nat)
      (mem : j ∈ [i.projPartial, i.projMatch0, i.projMatch1, i.projField] ++ i.counts)
      (f : Nat) (s : Wasm.Store Host) (x : Wasm.Value) :
      Wasm.run f (filteredPhysical q (filteredBody q i)) j s [x] small.env =
      Wasm.run f m j s [x] small.env := by
    have lt : j < (pairModule q).imports.size :=
      (pairModule_import_slot_iff_mem_visited q i j).mpr mem
    have hLen : j < (filteredPhysical q (filteredBody q i)).imports.length := by
      simpa [filteredPhysical] using lt
    have hAt :
        (filteredPhysical q (filteredBody q i)).imports[j]? =
          some ((filteredPhysical q (filteredBody q i)).imports[j]'hLen) :=
      List.getElem?_eq_getElem hLen
    have hAt' :
        m.imports[j]? =
          some ((filteredPhysical q (filteredBody q i)).imports[j]'hLen) := by
      simpa [filteredPhysical, hImports] using hAt
    simp only [Wasm.run, hAt, hAt']
  obtain ⟨addr, live, counted, capture, counts, _, miss, hit, field⟩ := trace
  apply projection_body q i k [.unreachable]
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
  · simpa using hCallee 0
  · intro f
    simpa using hCallee (f + 1)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
