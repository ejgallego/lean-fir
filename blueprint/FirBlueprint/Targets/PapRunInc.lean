import FirBlueprint.Targets.PapPhysicalRun
import FirBlueprint.Targets.PairCountGlobals
import FirBlueprint.Targets.PairCountStep
import FirBlueprint.Targets.UnifiedFragmentPreservationCore

/-! Concrete checked reference-count increment step on the pair-program
closure `q.liveHeap n` and its `Wasm.run` lift on `filteredPhysical q b`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem allObjectFields_liveHeap (q : Invocation) (m : Nat) :
    FirBlueprint.Targets.CoreFragment.AllObjectFields (q.liveHeap m) := by
  intro id cell ctor member objectEq
  simp only [liveHeap, List.mem_singleton, Prod.mk.injEq] at member
  rcases member with ⟨_, rfl⟩
  simp [semanticClosureCell] at objectEq

/-- Concrete checked reference-count increment `incrementStep amt true` on the
singleton live closure heap `q.liveHeap n`, preserving `ExecutionState` at
reserve `0` and leaving the concrete heap cursor unchanged. -/
theorem papRun_incrementStep_liveHeap
    {q : Invocation} {n amt : Nat} {addr : Word32}
    {w : RefinementWitness} {provider : ConcreteExternalImpl}
    {st : Wasm.Store Host}
    (hAddr : w.locations.lookup? 0 = some addr)
    (hState : ExecutionState provider (q.liveHeap n) st w 0)
    (_hPos : 0 < n)
    (hFits : n + amt < UInt32.size) :
    ∃ next,
      incrementStep amt true st [.i32 (UInt32.ofNat addr.value)] = .Return [] next ∧
      ExecutionState provider (q.liveHeap (n + amt)) next w 0 ∧
      next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor := by
  have hObj : ValueRel w .tobject (.word32 addr) (.object (.heap 0)) :=
    .tobject (.heap (.mapped hAddr))
  have hInc : incValue (q.liveHeap n) (.object (.heap 0)) amt true =
      .ok (q.liveHeap (n + amt)) :=
    q.incValue_liveHeap n amt
  have hCellFits :
      ∀ (location : Location) (cell : HeapCell),
        (.object (.heap 0) : Value) = .object (.heap location) →
        findCell? (q.liveHeap n).heap location = some cell →
        cell.rc + amt < UInt32.size := by
    intro location cell hEq hFind
    have hLoc : location = 0 := by
      injection hEq with hRef
      injection hRef with hLoc
      exact hLoc.symm
    subst hLoc
    simp only [liveHeap, findCell?, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hFind
    subst cell
    exact hFits
  obtain ⟨heap, hStep, hRel, hCursor, _⟩ :=
    incrementStep_of_refines_with_capacity hState.related hObj hInc hCellFits
  have hInvoke :
      (incrementFn amt true).invoke st [.i32 (UInt32.ofNat addr.value)] =
        .Return [] (replaceHeap st heap) := hStep
  have hPres := incCall_preserves_globals_externals_cursor hInvoke
  have hNextState :
      ExecutionState provider (q.liveHeap (n + amt)) (replaceHeap st heap) w 0 :=
    { related := hRel
      objects := allObjectFields_liveHeap q (n + amt)
      installed := hPres.2.2.1.trans hState.installed
      clear := rfl
      tables := ⟨hState.tables.dispatch, hState.tables.descriptors⟩
      budget := ⟨hCursor.symm ▸ hState.budget.cursorPositive,
        hCursor.symm ▸ hState.budget.endWithinAddressSpace⟩ }
  exact ⟨replaceHeap st heap, hStep, hNextState, hPres.2.2.2⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
