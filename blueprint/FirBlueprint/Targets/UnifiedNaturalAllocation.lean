import FirBlueprint.Targets.NatAddSpace
import FirBlueprint.Targets.UnifiedFragmentExecution

/-! A fresh module and a natural marshalling step. The source may allocate
a large natural as well, so retain the runtime produced by the literal. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CoreFragment
open private AllObjectFields.literal from FirBlueprint.Targets.CoreFragmentUniversal

namespace FirBlueprint.Targets.UnifiedFragment

theorem fresh (sym : Fir.Wasm.Module) (m : Wasm.Module) {reserve : Nat}
    (room : heapBase + reserve ≤ wordModulus) :
    ExecutionState unifiedProvider {} (initialStore sym m unifiedProvider)
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) reserve := by
  refine ⟨ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym), ?_, rfl, rfl,
    ⟨rfl, rfl⟩, ⟨show 0 < heapBase by decide, room⟩⟩
  simp [AllObjectFields]

theorem marshal {rt st w n reserve}
    (state : ExecutionState unifiedProvider rt st w (naturalAllocationBytes n + reserve)) :
    ∃ heap word next, allocateNatural st.host.runtime.heap n = .ok (heap, word) ∧
      heap.heapCursor = st.host.runtime.heap.heapCursor + naturalAllocationBytes n ∧
      w.Extends next ∧
      ExecutionState unifiedProvider (literal rt (.nat n)).1 (replaceHeap st heap) next reserve ∧
      ValueRel next .tobject (.word32 word) (literal rt (.nat n)).2 := by
  obtain ⟨heap, word, made, rest⟩ :=
    state.related.heap.frontier.allocateNatural_eq_ok_of_budget n state.budget (Nat.le_add_right ..)
  obtain ⟨next, grow, _, after, val⟩ := ConcreteRuntimeRel.allocateNatural state.related made
  have room : heap.AddressSpaceBudget reserve := by simpa using rest
  exact ⟨heap, word, next, made, NatAddRun.cursor state.related.heap.frontier made, grow,
    ⟨after, AllObjectFields.literal state.objects n, state.installed, rfl,
      ⟨grow.closureDispatch.trans state.tables.dispatch,
       state.tables.descriptors.trans grow.closureDescriptors.symm⟩, room⟩, val⟩

/-- The order matters for large inputs since the second literal uses
the cursor left by the first. -/
def pairRuntime (a b : Nat) : RuntimeState :=
  (literal (literal {} (.nat a)).1 (.nat b)).1

def pairLeft (a : Nat) : Value := (literal {} (.nat a)).2

def pairRight (a b : Nat) : Value := (literal (literal {} (.nat a)).1 (.nat b)).2

theorem marshalPair (sym : Fir.Wasm.Module) (m : Wasm.Module) (a b cost : Nat)
    (room : heapBase + (naturalAllocationBytes a + naturalAllocationBytes b + cost) ≤ wordModulus) :
    let start := initialStore sym m unifiedProvider
    ∃ middle heap left right witness,
      allocateNatural start.host.runtime.heap a = .ok (middle, left) ∧
      allocateNatural middle b = .ok (heap, right) ∧
      heap.heapCursor = heapBase + naturalAllocationBytes a + naturalAllocationBytes b ∧
      ValueRel witness .tobject (.word32 left) (pairLeft a) ∧
      ValueRel witness .tobject (.word32 right) (pairRight a b) ∧
      ExecutionState unifiedProvider (pairRuntime a b) (replaceHeap start heap) witness cost ∧
      NatArgument (pairRuntime a b) (pairLeft a) a ∧
      NatArgument (pairRuntime a b) (pairRight a b) b := by
  rw [Nat.add_assoc (naturalAllocationBytes a)] at room
  have initial := fresh sym m room
  obtain ⟨mid, l, w, first, midCursor, _, ready, left⟩ := marshal initial
  obtain ⟨heap, r, next, second, lastCursor, grow, final, right⟩ := marshal ready
  refine ⟨mid, heap, l, r, next, first, second, ?_, left.witnessExtension grow, right, final,
    ?_, NatFragment.literalNatArgument _ _⟩
  · change heap.heapCursor = mid.heapCursor + naturalAllocationBytes b at lastCursor
    rw [lastCursor, midCursor]
    rfl
  · exact NatFragment.NatArgument.afterLiteral ready.related.heap.locationsBeforeNext
      (NatFragment.literalNatArgument {} a) b


end FirBlueprint.Targets.UnifiedFragment
