import FirBlueprint.Targets.EmbedExtent
import FirBlueprint.Targets.EmbedTotal
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- A portable row with the wrong arity or ABI never produces a partial
stack. A heap object or a nonempty reuse token fails independently of
its position, even after successful promotions. -/
theorem embedRow?_reject {ks : List AbiKind} {vs : List Value}
    (heap : MemoryState) (tail : List Wasm.Value)
    (bad : ¬ SemanticValuesAtAbi ks vs ∨ ∃ v ∈ vs, ¬ Portable v) :
    embedRow? heap ks vs tail = none := by
  cases h : embedRow? heap ks vs tail with
  | none => rfl
  | some pair =>
    obtain ⟨mid, stack⟩ := pair
    obtain ⟨typed, portable⟩ := embedRow?_typed h
    rcases bad with invalid | ⟨v, mem, borrowed⟩
    · exact (invalid typed).elim
    · exact (borrowed (portable v mem)).elim

/-- Classify all outcomes before constructing the proof witness. Even if
the encoder can finish, the remaining space must still cover the caller's
requested reserve. -/
theorem embedRow?_fits_iff {heap : MemoryState} (ks : List AbiKind)
    (vs : List Value) (tail : List Wasm.Value) (reserve : Nat)
    (valid : heap.FrontierInvariant) (budget : heap.AddressSpaceBudget 0) :
    (∃ next stack, embedRow? heap ks vs tail = some (next, stack) ∧
        next.AddressSpaceBudget reserve) ↔
      SemanticValuesAtAbi ks vs ∧ (∀ v ∈ vs, Portable v) ∧
      heap.heapCursor + (rowBytes vs + reserve) ≤ wordModulus := by
  constructor
  · rintro ⟨next, stack, ran, left⟩
    have extent := (embedRow?_extent valid budget ran).1
    have fits := left.endWithinAddressSpace
    rw [extent, Nat.add_assoc] at fits
    exact ⟨(embedRow?_typed ran).1, (embedRow?_typed ran).2, fits⟩
  · rintro ⟨typed, portable, fits⟩
    induction typed generalizing heap tail with
    | nil =>
      exact ⟨heap, tail, rfl, budget.cursorPositive, by simpa [rowBytes] using fits⟩
    | @cons k v ks vs head rest ih =>
      rw [rowBytes_cons, Nat.add_assoc (argumentBytes v)] at fits
      obtain ⟨mid, x, encoded, _, left, frontier⟩ :=
        embedLane?_total head (portable v (by simp)) valid
          (reserve := rowBytes vs + reserve) ⟨budget.cursorPositive, fits⟩
      obtain ⟨next, stack, ran, final⟩ := ih (x :: tail) frontier (left.weaken (Nat.zero_le _))
        (fun u hu => portable u (List.mem_cons_of_mem _ hu)) left.endWithinAddressSpace
      refine ⟨next, stack, ?_, final⟩
      simp only [embedRow?, encoded]
      exact ran

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
