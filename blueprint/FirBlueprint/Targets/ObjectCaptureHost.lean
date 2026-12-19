import FirBlueprint.Targets.ObjectPhysicalErasure
import FirBlueprint.Targets.UnifiedReuseClosureExtension
import FirBlueprint.Targets.PapInitialState
import FirBlueprint.Targets.WarmCapture
import FirBlueprint.Targets.ObjectModuleShape
import FirBlueprint.Targets.ObjectBoundaryValues
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open private closureDispatch_eq closureDescriptors_eq from FirBlueprint.Targets.ObjectModuleShape

/-- Executing the `partialApply` host step for `` `project `` at module entry
allocates the singleton live closure cell `(pair a b).liveHeap 1` and binds
location `0` in the initial refinement witness for every `Shape`, external
provider, and immediate-admissible payload `a`. -/
theorem capture_host (s : Shape) (provider : ConcreteExternalImpl) (a b : UInt64)
    (ha : a.toNat ≤ maxImmediatePayload) :
    let initial := initialStore s.symbolic (s.physical s.symbolic) provider
    ∃ live word w,
      partialApplyStep `project 2 1 #[.tobject] .tobject initial
        [.i32 (UInt32.ofNat (a.toNat * 2 + 1))] =
        .Return [.i32 (UInt32.ofNat word.value)] live ∧
      ExecutionState provider ((pair a b).liveHeap 1) live w 0 ∧
      w = (initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors).bindClosure
        0 word `project 2 #[.tobject] := by
  let w := initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors
  obtain ⟨live, word, step, state, _⟩ :=
    warm_capture provider a b _ w _ (papInitial_state s.symbolic (s.physical s.symbolic)
      s.source provider 40 (by decide)).1 (closureDispatch_eq s) (closureDescriptors_eq s)
      (physicalValueRel_tagged_immediate w false a ha)
  exact ⟨live, word, _, step, state, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
