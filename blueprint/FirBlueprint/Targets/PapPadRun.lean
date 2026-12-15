import FirBlueprint.Targets.PapPadInitial
import FirBlueprint.Targets.PapPadReplay
import FirBlueprint.Targets.PapPadCallee
import FirBlueprint.Targets.PapPadMain
import FirBlueprint.Targets.PapPadExport

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- Moving the entry to the front and the projection to the end of
the function table leaves dispatch at depth four. The statement
compares stores, including the saved application and the entire heap. -/
theorem padded_run (q : Invocation) (i : ScheduleIndices q)
    (extras : List (Name × Bool)) {hosts : ResolvedHosts}
    (resolved : resolveHosts (pairModule q) = .ok hosts)
    (provider : ConcreteExternalImpl) (share : Bool) :
    let original := filteredPhysical q (filteredBody q i)
    let moved := paddedPhysical q i extras
    let atStart := initialStore (pairModule q) original provider
    let relocated := initialStore (paddedModule q extras) moved provider
    moved.findExport "main" = some (pairModule q).imports.size ∧
    ∃ (heap : MemoryState) (x y : Word32) (final : Wasm.Store Host),
      let a := physicalOfLane (.word32 x)
      let b := physicalOfLane (.word32 y)
      let out := if q.first then a else b
      let after := { final with
        functionIds := List.range ((pairModule q).imports.size + (extras.length + 2)) }
      prepareTags atStart.host.runtime.heap share q.a q.b = .ok (heap, x, y) ∧
      prepareTags relocated.host.runtime.heap share q.a q.b = .ok (heap, x, y) ∧
      (∀ tail, RefinedReturnPost q.consumed q.answer .tobject tail after (out :: tail)) ∧
      ∀ tail fuel,
        Wasm.run fuel original ((pairModule q).imports.size + 1)
          (replaceHeap atStart heap) (b :: a :: tail) hosts.env =
          (if fuel < 4 then .OutOfFuel else .Success (out :: tail) final) ∧
        Wasm.run fuel moved (pairModule q).imports.size
          (replaceHeap relocated heap) (b :: a :: tail) hosts.env =
          if fuel < 4 then .OutOfFuel else .Success (out :: tail) after := by
  intro original moved atStart relocated
  let ids := List.range ((pairModule q).imports.size + (extras.length + 2))
  obtain ⟨heap, x, y, final, prep, post, trace, run⟩ :=
    projection_with_ids q i resolved provider share ids
  have init : relocated = { atStart with functionIds := ids } := padded_initial q i extras provider
  have imports : moved.imports.length = (pairModule q).imports.size := by
    simp [moved, paddedPhysical, paddedModule]
  refine ⟨pad_findExport_main q extras moved rfl, heap, x, y, final, prep, ?_, post,
    fun tail fuel => ⟨run tail fuel, ?_⟩⟩
  · rw [init]
    exact prep
  let a := physicalOfLane (.word32 x)
  let b := physicalOfLane (.word32 y)
  let after := { final with functionIds := ids }
  have call (f : Nat) :
      Wasm.run f moved ((pairModule q).imports.size + (extras.length + 1)) after [b, a] hosts.env =
        if f = 0 then .OutOfFuel else .Success [if q.first then a else b] after := by
    rw [← imports]
    exact run_pad_project_callee q f moved (paddedBody q i extras.length) extras
      after a b [] hosts.env rfl
  have body := ProjectionTrace.replay q i resolved trace (m := moved) rfl _ call
  rw [init]
  have result := wasmModule_run_main0_exact (m := moved) (b := paddedBody q i extras.length)
    rfl tail body fuel
  rw [imports] at result
  exact result

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
