import FirBlueprint.Targets.ObjectCaptureHost

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open private targetLookupOfId descriptorLookupOfId
  from FirBlueprint.Targets.UnifiedUnderapplicationDispatch

/-- Executing the `partialApply` host step for `` `project `` from any warm
`ExecutionState` with 40 bytes of allocation reserve, the shape's closure tables,
and any `.tobject`-related capture value `ax` allocates the singleton live
closure cell `(pair a b).liveHeap 1`, binds location `0` in an extending
refinement witness, and preserves `ExecutionState` with `0` remaining reserve. -/
theorem warm_capture
    (provider : ConcreteExternalImpl) (a b : UInt64)
    (st : Wasm.Store Host) (w : RefinementWitness) (ax : Wasm.Value)
    (hState : ExecutionState provider {} st w 40)
    (hDispatch : st.host.closureDispatch = #[`project, `main])
    (hDescriptors : st.host.closureDescriptors = #[#[.tobject]])
    (hAx : PhysicalValueRel w .tobject ax (pair a b).left) :
    ∃ live addr,
      partialApplyStep `project 2 1 #[.tobject] .tobject st [ax] =
        .Return [.i32 (UInt32.ofNat addr.value)] live ∧
      ExecutionState provider ((pair a b).liveHeap 1) live
        (w.bindClosure 0 addr `project 2 #[.tobject]) 0 ∧
      w.Extends (w.bindClosure 0 addr `project 2 #[.tobject]) := by
  have hMemFn : `project ∈ st.host.closureDispatch := by
    rw [hDispatch]
    simp
  have hMemFields : #[.tobject] ∈ st.host.closureDescriptors := by
    rw [hDescriptors]
    simp
  have hDispBound : st.host.closureDispatch.size ≤ UInt32.size := by
    rw [hDispatch]
    decide
  have hDescBound : st.host.closureDescriptors.size ≤ UInt32.size := by
    rw [hDescriptors]
    decide
  obtain ⟨targetId, descriptorId, hTargetId, hDescriptorId⟩ :=
    closureIds_of_membership hMemFn hMemFields hDispBound hDescBound
  have hOperands : ConstructorArgumentsRelated w (#[.tobject] : Array AbiKind).toList
      [ax] (#[(pair a b).left] : Array Value).toList :=
    .cons hAx .nil
  obtain ⟨live, addr, w', hInvoke, hExec, _, hExt, _, hBind⟩ :=
    partialApply_preservesExecutionState (reserve := 0) (function := `project) (arity := 2)
      (fieldKinds := #[.tobject]) (resultKind := .tobject)
      hState (.inr rfl) hOperands (by decide) (by decide)
      hTargetId (targetLookupOfId hTargetId)
      hDescriptorId (descriptorLookupOfId hDescriptorId)
  rw [hBind] at hExec hExt
  exact ⟨live, addr, hInvoke, hExec, hExt⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
