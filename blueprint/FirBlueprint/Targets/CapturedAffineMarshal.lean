import FirBlueprint.Targets.CapturedAffineBoundary

/-! Marshal a new pair into the existing module store. The runtime can
already contain previous arguments, released cells and earlier results. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

open NaturalHost
open private RuntimeExtension RuntimeExtension.trans RuntimeExtension.natural
  literalExtension from FirBlueprint.Targets.CapturedRealAlgorithms

variable {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
  {a b n : Nat}

def marshalAt (st : Wasm.Store Host) (a b : Nat) :
    Except ConcreteError (Wasm.Store Host × Word32 × Word32) := do
  let (mid, left) ← allocateNatural st.host.runtime.heap a
  let (heap, right) ← allocateNatural mid b
  return (replaceHeap st heap, left, right)

def inputBytes (a b : Nat) := naturalAllocationBytes a + naturalAllocationBytes b

/-- At the input boundary the limb count itself may exceed the size
of the header field. Return the allocator's error in that case. -/
def inputError (cursor a b : Nat) : ConcreteError :=
  let mid := cursor + naturalAllocationBytes a
  if wordModulus < mid then .target (NatAddRun.failedRequest {heapCursor := cursor} a)
  else .target (NatAddRun.failedRequest {heapCursor := mid} b)

private theorem pushNatural (state : Ready rt w st)
    (room : st.host.runtime.heap.heapCursor + naturalAllocationBytes n ≤ wordModulus) :
    ∃ heap word next, allocateNatural st.host.runtime.heap n = .ok (heap, word) ∧
      heap.heapCursor = st.host.runtime.heap.heapCursor + naturalAllocationBytes n ∧
      w.Extends next ∧ Ready (literal rt (.nat n)).1 next (replaceHeap st heap) ∧
      ValueRel next .tobject (.word32 word) (literal rt (.nat n)).2 := by
  have space : st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes n) :=
    ⟨state.budget.cursorPositive, room⟩
  obtain ⟨heap, word, made, _⟩ :=
    state.related.heap.frontier.allocateNatural_eq_ok_of_budget n space (Nat.le_refl _)
  obtain ⟨next, grow, _, after, val⟩ := ConcreteRuntimeRel.allocateNatural state.related made
  have cost := NatAddRun.cursor state.related.heap.frontier made
  have pos := state.budget.cursorPositive
  have budget : heap.AddressSpaceBudget 0 := ⟨by omega, by omega⟩
  exact ⟨heap, word, next, made, cost, grow,
    ⟨after, rfl, state.installed, state.descriptors.trans grow.closureDescriptors.symm, budget⟩, val⟩

theorem marshalAt_error (state : Ready rt w st)
    (short : wordModulus < st.host.runtime.heap.heapCursor + inputBytes a b) :
    marshalAt st a b = .error (inputError st.host.runtime.heap.heapCursor a b) := by
  unfold inputBytes at short
  unfold inputError
  dsimp only
  split
  · rename_i exceeded
    have failed := NatAddRun.exhausted (n := a) state.related.heap.frontier state.budget
      (fun h => (Nat.not_le.mpr exceeded) h.endWithinAddressSpace)
    rw [marshalAt, failed]
    rfl
  · rename_i fits
    obtain ⟨mid, _, _, made, cost, _, ready, _⟩ := pushNatural state (Nat.le_of_not_gt fits)
    have failed := NatAddRun.exhausted (n := b) ready.related.heap.frontier ready.budget
      (fun h => by
        have : mid.heapCursor + naturalAllocationBytes b ≤ wordModulus := h.endWithinAddressSpace
        omega)
    change allocateNatural mid b = _ at failed
    rw [marshalAt, made]
    simp only [Bind.bind, Except.bind, failed]
    rw [← cost]
    rfl

/-- Both new arguments coexist with earlier allocations, and marshalling
preserves the external trace. -/
theorem marshalAt_ok (state : Ready rt w st)
    (room : st.host.runtime.heap.heapCursor + inputBytes a b ≤ wordModulus) :
    ∃ after l r rt' w' x y, marshalAt st a b = .ok (after, l, r) ∧
      Ready rt' w' after ∧ RuntimeExtension rt rt' ∧ w.Extends w' ∧
      NatArgument rt' x a ∧ NatArgument rt' y b ∧
      ValueRel w' .tobject (.word32 l) x ∧ ValueRel w' .tobject (.word32 r) y ∧
      after.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + inputBytes a b ∧
      after.host.runtime.trace = st.host.runtime.trace := by
  unfold inputBytes at room
  obtain ⟨mid, l, next, first, cost, growth, ready, left⟩ :=
    pushNatural state (n := a) (by omega)
  obtain ⟨heap, r, last, second, cost₂, ext, final, right⟩ :=
    pushNatural ready (n := b) (by change mid.heapCursor + naturalAllocationBytes b ≤ _; omega)
  change allocateNatural mid b = _ at second
  change heap.heapCursor = mid.heapCursor + naturalAllocationBytes b at cost₂
  have allocated := literalExtension (literal rt (.nat a)).1 b
  refine ⟨_, l, r, _, last, _, _, ?_, final, RuntimeExtension.trans (literalExtension rt a) allocated,
    growth.trans ext, ?_, NatFragment.literalNatArgument _ _, left.witnessExtension ext, right, ?_, rfl⟩
  · simp only [marshalAt, first, second, Bind.bind, Except.bind]
    rfl
  · exact RuntimeExtension.natural allocated ready.related.heap.locationsBeforeNext
      (NatFragment.literalNatArgument rt a)
  · change heap.heapCursor = _
    rw [cost₂, cost, inputBytes, Nat.add_assoc]


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
