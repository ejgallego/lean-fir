import FirBlueprint.Targets.PairCountGlobals
import FirBlueprint.Targets.PairCountStep
import FirBlueprint.Targets.UnifiedFragmentPreservationCore

/-! Single concrete decrement step on the pair-program live closure heap. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CoreFragment FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem allObjectFields_liveHeap (q : Invocation) (m : Nat) :
    AllObjectFields (q.liveHeap m) := by
  intro _ cell ctor hMem hObj
  simp only [liveHeap, List.mem_singleton, Prod.mk.injEq] at hMem
  rcases hMem with ⟨_, rfl⟩
  simp [semanticClosureCell] at hObj

/-- Executing one checked concrete decrement `decrementStep amt true none` on the
mapped closure address of `q.liveHeap n` succeeds whenever `amt < n`, advances
the unified `ExecutionState` to `q.liveHeap (n - amt)` at the same witness and
zero reserve, and leaves the concrete heap cursor unchanged. -/
theorem papRunDec_step
    (q : Invocation) {n amt : Nat} {addr : Word32} {w : RefinementWitness}
    {provider : ConcreteExternalImpl} {st : Wasm.Store Host}
    (hAddr : w.locations.lookup? 0 = some addr)
    (hState : ExecutionState provider (q.liveHeap n) st w 0)
    (hLt : amt < n)
    (_hFits : n < UInt32.size) :
    ∃ next,
      decrementStep amt true none st [.i32 (UInt32.ofNat addr.value)] = .Return [] next ∧
      ExecutionState provider (q.liveHeap (n - amt)) next w 0 ∧
      next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor := by
  have hVal : ValueRel w .tobject (.word32 addr) (.object (.heap 0)) :=
    .tobject (.heap (.mapped hAddr))
  have hDec : decValue (q.liveHeap n) (.object (.heap 0)) amt true = .ok (q.liveHeap (n - amt)) :=
    q.decValue_liveHeap hLt
  obtain ⟨heap, hStep, hRel, _, _⟩ :=
    decrementStep_of_refines_with_capacity (objectFields? := none)
      hState.related hVal hState.tables.descriptors hDec
  have hCall :
      (decrementFn amt true none).invoke st [.i32 (UInt32.ofNat addr.value)] =
        .Return [] (replaceHeap st heap) := hStep
  have hPres := decCall_preserves_globals_externals_cursor hCall
  have hCursor :
      (replaceHeap st heap).host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor :=
    hPres.2.2.2
  refine ⟨replaceHeap st heap, hStep, ?_, hCursor⟩
  exact
    { related := hRel
      objects := allObjectFields_liveHeap q (n - amt)
      installed := hPres.2.2.1.trans hState.installed
      clear := rfl
      tables := ⟨hState.tables.dispatch, hState.tables.descriptors⟩
      budget := ⟨hCursor.symm ▸ hState.budget.cursorPositive,
        hCursor.symm ▸ hState.budget.endWithinAddressSpace⟩ }

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
