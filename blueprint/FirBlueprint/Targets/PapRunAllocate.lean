import FirBlueprint.Targets.PairCaptureStore
import FirBlueprint.Targets.UnifiedReuseClosureExtension
import FirBlueprint.Targets.WarmCursor

/-! Warm closure-capture step for the filtered `PairProgram` module with
singleton closure dispatch `#[`project]` and descriptor table `#[#[.tobject]]`,
without any compilation or lowering premises. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram PairProgram.Invocation

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Executing the `partialApply` host step for `` `project `` from any warm
`ExecutionState` with 40 bytes of allocation reserve, singleton closure dispatch
`#[`project]`, descriptor table `#[#[.tobject]]`, and any `.tobject`-related
capture value `ax` for `q.left` allocates the singleton live closure cell
`q.liveHeap 1` at the current heap cursor, advances the heap cursor by 40 bytes,
extends the refinement witness with location `0` and its closure descriptor, and
preserves `ExecutionState` (with `0` remaining reserve) and both closure tables,
with no compilation or lowering premises. -/
theorem papRun_warm_capture
    (provider : ConcreteExternalImpl) (q : Invocation)
    (st : Wasm.Store Host) (w : RefinementWitness) (ax : Wasm.Value)
    (hState : ExecutionState provider {} st w 40)
    (hDispatch : st.host.closureDispatch = #[`project])
    (hDescriptors : st.host.closureDescriptors = #[#[.tobject]])
    (hAx : PhysicalValueRel w .tobject ax q.left) :
    ∃ (addr : Word32) (live : Wasm.Store Host),
      let w' := w.bindClosure 0 addr `project 2 #[.tobject]
      partialApplyStep `project 2 1 #[.tobject] .tobject st [ax] =
        .Return [.i32 (UInt32.ofNat addr.value)] live ∧
      addr.value = st.host.runtime.heap.heapCursor ∧
      live.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + 40 ∧
      ExecutionState provider (q.liveHeap 1) live w' 0 ∧
      PhysicalValueRel w' .tobject (.i32 (UInt32.ofNat addr.value)) (.object (.heap 0)) ∧
      w.Extends w' ∧
      w'.locations.lookup? 0 = some addr ∧
      w'.descriptors.lookup? addr = some (.closure `project 2 #[.tobject]) ∧
      live.host.closureDispatch = #[`project] ∧
      live.host.closureDescriptors = #[#[.tobject]] := by
  have hTargetId : closureTargetId st.host.closureDispatch `project = .ok 0 := by
    rw [hDispatch]
    simp [closureTargetId, ClosureDispatchTable.resolve?, uint32Field]
  have hTargetLookup : st.host.closureDispatch.lookup? 0 = some `project := by
    rw [hDispatch]
    rfl
  have hDescriptorId : closureDescriptorId st.host.closureDescriptors #[.tobject] = .ok 0 := by
    rw [hDescriptors]
    simp [closureDescriptorId, ClosureDescriptorTable.resolve?, uint32Field]
  have hDescriptorLookup : st.host.closureDescriptors.lookup? 0 = some #[.tobject] := by
    rw [hDescriptors]
    rfl
  have hOperands : ConstructorArgumentsRelated w (#[.tobject] : Array AbiKind).toList
      [ax] (#[q.left] : Array Value).toList :=
    .cons hAx .nil
  obtain ⟨live, addr, w', hInvoke, hExec, hVal, hExt, _, hBind⟩ :=
    partialApply_preservesExecutionState (reserve := 0) (function := `project) (arity := 2)
      (fieldKinds := #[.tobject]) (resultKind := .tobject)
      hState (.inr rfl) hOperands (by decide) (by decide)
      hTargetId hTargetLookup hDescriptorId hDescriptorLookup
  obtain ⟨⟨heap, hReplace⟩, _, _, _⟩ := partialApplyFn_return_replaceHeap hInvoke
  change partialApplyStep `project 2 1 #[.tobject] .tobject st [ax] =
    .Return [.i32 (UInt32.ofNat addr.value)] live at hInvoke
  rw [hBind] at hExec hVal hExt
  obtain ⟨hAddr, hCursor, hLoc, hDesc⟩ :=
    ObjectBoundary.Shape.warm_cursor w hState.related.heap.frontier hInvoke
  have hLiveDispatch : live.host.closureDispatch = #[`project] := by
    rw [hReplace]
    exact hDispatch
  have hLiveDescriptors : live.host.closureDescriptors = #[#[.tobject]] := by
    rw [hReplace]
    exact hDescriptors
  exact ⟨addr, live, hInvoke, hAddr, hCursor, hExec, hVal, hExt, hLoc, hDesc,
    hLiveDispatch, hLiveDescriptors⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
