import FirBlueprint.Targets.ObjectPhysicalErasure
import FirBlueprint.Targets.UnifiedReuseClosureExtension
import FirBlueprint.Targets.UnifiedUnderapplicationDispatch
import FirBlueprint.Targets.PapInitialState
import FirBlueprint.Targets.ClosureTableIds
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
open private targetLookupOfId descriptorLookupOfId
  from FirBlueprint.Targets.UnifiedUnderapplicationDispatch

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
  dsimp only
  let initial := initialStore s.symbolic (s.physical s.symbolic) provider
  let w0 := initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors
  have hState : ExecutionState provider {} initial w0
      ((ClosureLayout.ofCaptures #[.tobject]).allocationBytes + 0) :=
    (papInitial_state s.symbolic (s.physical s.symbolic) s.source provider
      ((ClosureLayout.ofCaptures #[.tobject]).allocationBytes + 0) (by decide)).1
  have hDispatch : initial.host.closureDispatch = #[`project, `main] :=
    closureDispatch_eq s
  have hDescriptors : initial.host.closureDescriptors = #[#[.tobject]] :=
    closureDescriptors_eq s
  have hMemFn : `project ∈ initial.host.closureDispatch := by
    rw [hDispatch]
    simp
  have hMemFields : #[.tobject] ∈ initial.host.closureDescriptors := by
    rw [hDescriptors]
    simp
  have hDispBound : initial.host.closureDispatch.size ≤ UInt32.size := by
    rw [hDispatch]
    decide
  have hDescBound : initial.host.closureDescriptors.size ≤ UInt32.size := by
    rw [hDescriptors]
    decide
  obtain ⟨targetId, descriptorId, hTargetId, hDescriptorId⟩ :=
    closureIds_of_membership hMemFn hMemFields hDispBound hDescBound
  have hOperands : ConstructorArgumentsRelated w0 (#[.tobject] : Array AbiKind).toList
      [.i32 (UInt32.ofNat (a.toNat * 2 + 1))] (#[(pair a b).left] : Array Value).toList :=
    .cons (physicalValueRel_tagged_immediate w0 false a ha) .nil
  obtain ⟨live, word, w, hInvoke, hExec, _, _, _, hBind⟩ :=
    partialApply_preservesExecutionState (reserve := 0) (function := `project) (arity := 2)
      (fieldKinds := #[.tobject]) (resultKind := .tobject)
      hState (.inr rfl) hOperands (by decide) (by decide)
      hTargetId (targetLookupOfId hTargetId)
      hDescriptorId (descriptorLookupOfId hDescriptorId)
  exact ⟨live, word, w, hInvoke, hExec, hBind⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
