import FirBlueprint.Targets.PapPadRun
import FirBlueprint.Targets.PapPadCompile
import FirBlueprint.Targets.PapFuelSource

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- Fix the caller and arbitrary intervening projections before choosing
inputs. Lowering, symbolic validation and host resolution succeed.
The sole open acceptance condition is validation of the predicted
physical module. A successful adaptation gives the exact main export
and both the source and target fuel laws, even on shared inputs. -/
theorem padded_export (first : Bool) (steps : List (Bool × Nat))
    {owners : Nat} (balance : rcBalance 1 steps = some owners)
    (extras : List (Name × Bool)) (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst) (fresh : `project ∉ extras.map Prod.fst) :
    let template : Invocation := ⟨first, steps, 0, 0, owners, balance⟩
    let prog := resumeFilteredProgram first steps extras
    let sym := paddedModule template extras
    ∃ (i : ScheduleIndices template) (hosts : ResolvedHosts),
      lowerSupportedWithClosureTargets prog (targets prog) = .ok sym ∧
      validateModule sym = .ok () ∧ resolveHosts sym = .ok hosts ∧
      ((∃ t, FirTalos.adapt sym = .ok t) ↔ (paddedPhysical template i extras).validate = .ok ()) ∧
      ∀ t, FirTalos.adapt sym = .ok t →
        t.wasmModule.findExport "main" = some sym.imports.size ∧
        ∀ (a b : UInt64) (provider : ConcreteExternalImpl) (share : Bool) (impl : ExternalImpl),
          let q : Invocation := ⟨first, steps, a, b, owners, balance⟩
          let start := initialStore sym t.wasmModule provider
          ∃ (heap : MemoryState) (x y : Word32) (final : Wasm.Store Host),
            let ax := physicalOfLane (.word32 x)
            let bx := physicalOfLane (.word32 y)
            let out := if first then ax else bx
            prepareTags start.host.runtime.heap share a b = .ok (heap, x, y) ∧
            (∀ fuel obs, runProgram fuel impl prog `main q.args = .done obs ↔
              steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer) ∧
            (∀ tail, RefinedReturnPost q.consumed q.answer .tobject tail final (out :: tail)) ∧
            ∀ tail fuel, Wasm.run fuel t.wasmModule sym.imports.size (replaceHeap start heap)
              (bx :: ax :: tail) hosts.env =
              if fuel < 4 then .OutOfFuel else .Success (out :: tail) final := by
  intro template prog sym
  obtain ⟨i, _, hosts, _, _, _, _, resolved, _⟩ := filtered_accepted template
  have valid := padded_valid template extras distinct caller fresh
  have equal := resolveHosts_eq_of_imports_eq valid (pairModule_valid template) rfl
  obtain ⟨accepts, exactModule⟩ := padded_adapt_iff template i extras distinct caller fresh
  refine ⟨i, hosts, padded_lower template extras fresh, valid, equal.trans resolved, accepts, ?_⟩
  intro t adapted
  rw [exactModule t adapted]
  refine ⟨pad_findExport_main template extras _ rfl, ?_⟩
  intro a b provider share impl q
  obtain ⟨j, _⟩ := q.numeric_schedule
  have same := (padded_adapt_iff q j extras distinct caller fresh).2 t adapted
  rw [← exactModule t adapted, same]
  obtain ⟨_, heap, x, y, final, _, prep, post, run⟩ :=
    padded_run q j extras resolved provider share
  refine ⟨heap, x, y, _, prep, resumeFilteredProgram_runProgram_done_obs_iff q extras fresh impl,
    post, fun tail fuel => (run tail fuel).2⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
