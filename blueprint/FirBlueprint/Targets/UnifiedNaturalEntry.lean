import FirBlueprint.Targets.NatAddSpace
import FirBlueprint.Targets.UnifiedFragmentExecution

/-! Construct a concrete entry frame for two source-tagged natural inputs.

The target may promote either input to a heap object to represent its full
32-bit payload. The source values remain tagged, and the final address budget
is the caller's remaining charge after both input allocations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.CoreFragment
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

def taggedNatural (n : Nat) : Value := .object (.tagged (UInt64.ofNat n))

/-- Allocate two represented source naturals in a fresh module store.
The returned words are in source order. The concrete call stack reverses
them for the compiler's positive-arity entry convention. -/
theorem prepareNaturalPair (sym : Fir.Wasm.Module) (target : Wasm.Module)
    (a b cost : Nat)
    (space : heapBase +
      (naturalAllocationBytes a + naturalAllocationBytes b + cost) ≤ wordModulus)
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    let start := initialStore sym target unifiedProvider
    ∃ middle heap left right witness,
      allocateNatural start.host.runtime.heap a = .ok (middle, left) ∧
      allocateNatural middle b = .ok (heap, right) ∧
      heap.heapCursor = heapBase + naturalAllocationBytes a + naturalAllocationBytes b ∧
      ValueRel witness .tobject (.word32 left) (taggedNatural a) ∧
      ValueRel witness .tobject (.word32 right) (taggedNatural b) ∧
      ExecutionState unifiedProvider {} (replaceHeap start heap) witness cost := by
  let start := initialStore sym target unifiedProvider
  let initial := initialWitness (closureDispatch sym) (closureDescriptors sym)
  have old : ConcreteRuntimeRel start.host.runtime initial {} :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  have room : start.host.runtime.heap.AddressSpaceBudget
      (naturalAllocationBytes a + naturalAllocationBytes b + cost) :=
    ⟨show 0 < heapBase by decide, space⟩
  obtain ⟨middle, left, madeLeft, roomAfterLeft⟩ :=
    old.heap.frontier.allocateNatural_eq_ok_of_budget a room (by omega)
  obtain ⟨middleWitness, extendLeft, persistentLeft, afterLeft, leftRelated⟩ :=
    ConcreteRuntimeRel.allocateNatural old madeLeft
  have aTagged : a ≤ maxTaggedPayload := by
    unfold maxTaggedPayload
    omega
  simp only [literal, aTagged, ↓reduceIte] at afterLeft leftRelated
  have roomForRight : middle.AddressSpaceBudget
      (naturalAllocationBytes b + cost) := by
    simpa [Nat.add_assoc] using roomAfterLeft
  obtain ⟨heap, right, madeRight, roomAfterRight⟩ :=
    afterLeft.heap.frontier.allocateNatural_eq_ok_of_budget b roomForRight
      (Nat.le_add_right _ _)
  obtain ⟨witness, extendRight, persistentRight, afterRight, rightRelated⟩ :=
    ConcreteRuntimeRel.allocateNatural afterLeft madeRight
  have bTagged : b ≤ maxTaggedPayload := by
    unfold maxTaggedPayload
    omega
  simp only [literal, bTagged, ↓reduceIte] at afterRight rightRelated
  have leftCursor := NatAddRun.cursor old.heap.frontier madeLeft
  have rightCursor := NatAddRun.cursor afterLeft.heap.frontier madeRight
  have cursor : heap.heapCursor = heapBase + naturalAllocationBytes a +
      naturalAllocationBytes b := by
    rw [rightCursor]
    change middle.heapCursor + naturalAllocationBytes b = _
    rw [leftCursor]
    rfl
  have remaining : heap.AddressSpaceBudget cost := by
    simpa [Nat.add_assoc] using roomAfterRight
  let finalStore := replaceHeap start heap
  have tables : ClosureTablesAgree finalStore witness :=
    ⟨extendRight.closureDispatch.trans extendLeft.closureDispatch,
      (extendRight.closureDescriptors.trans extendLeft.closureDescriptors).symm⟩
  have finalRelated :
      ConcreteRuntimeRel finalStore.host.runtime witness ({} : RuntimeState) := by
    simpa [finalStore, replaceHeap, clearFailure] using afterRight
  have finalObjects : AllObjectFields ({} : RuntimeState) := by
    simp [AllObjectFields]
  have finalBudget : finalStore.host.runtime.heap.AddressSpaceBudget cost := by
    simpa [finalStore, replaceHeap] using remaining
  refine ⟨middle, heap, left, right, witness, madeLeft, madeRight, cursor,
    ?_, ?_, ?_⟩
  · simpa [taggedNatural] using leftRelated.witnessExtension extendRight
  · exact rightRelated
  · exact ⟨finalRelated, finalObjects, rfl, rfl, tables, finalBudget⟩

end FirBlueprint.Targets.UnifiedFragment
