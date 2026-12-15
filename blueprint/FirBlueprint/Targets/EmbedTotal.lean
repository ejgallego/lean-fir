import FirBlueprint.Targets.EmbedFrontier

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

open ObjectBoundary.Shape

private theorem embedTotal_argumentBytes_of_not_object
    {v : Value} (hnotObj : ∀ ref, v ≠ .object ref) :
    argumentBytes v = 0 := by
  unfold argumentBytes
  split
  · exact False.elim (hnotObj _ rfl)
  · rfl

private theorem embedTotal_embedLane?_of_not_object
    (heap : MemoryState) (k : AbiKind) {v : Value}
    (hnotObj : ∀ ref, v ≠ .object ref) :
    embedLane? heap k v = (basicLane? k v).map fun lane => (heap, physicalOfLane lane) := by
  unfold embedLane?
  split
  · exact False.elim (hnotObj _ rfl)
  · exact False.elim (hnotObj _ rfl)
  · rfl

/-- Embedding a single portable, ABI-typed value succeeds whenever the heap
satisfies the frontier invariant and has address-space budget for its exact
byte cost plus `reserve`, advancing the cursor by `argumentBytes v` while
preserving `reserve` and the frontier invariant. -/
theorem embedLane?_total
    {heap : MemoryState} {k : AbiKind} {v : Value} {reserve : Nat}
    (typed : SemanticValueAtAbi k v)
    (portable : Portable v)
    (valid : heap.FrontierInvariant)
    (budget : heap.AddressSpaceBudget (argumentBytes v + reserve)) :
    ∃ next x,
      embedLane? heap k v = some (next, x) ∧
      next.heapCursor = heap.heapCursor + argumentBytes v ∧
      next.AddressSpaceBudget reserve ∧
      next.FrontierInvariant := by
  by_cases hobj : ∃ ref, v = .object ref
  · obtain ⟨ref, rfl⟩ := hobj
    cases ref with
    | heap _ => exact False.elim portable
    | tagged n =>
        obtain ⟨next, word, encoded, cursorEq, remBudget, _, _⟩ :=
          encode_total_cost heap n reserve valid budget
        have nextValid : next.FrontierInvariant :=
          (encodeTagged_success_extent valid (budget.weaken (Nat.zero_le _)) encoded).2.1
        cases typed with
        | tagged | tobject =>
            refine ⟨next, physicalOfLane (.word32 word), ?_, cursorEq, remBudget, nextValid⟩
            simp only [embedLane?, encoded]
  · have hnotObj : ∀ ref, v ≠ .object ref := fun ref heq => hobj ⟨ref, heq⟩
    have hnotReuse : ∀ loc, v ≠ .reuseToken (some loc) := by
      intro loc heq
      subst heq
      exact portable
    obtain ⟨lane, hbasic, _⟩ :=
      exists_basicLane?_of_semanticValueAtAbi typed hnotObj hnotReuse
    have hbytes : argumentBytes v = 0 :=
      embedTotal_argumentBytes_of_not_object hnotObj
    refine ⟨heap, physicalOfLane lane, ?_, ?_, ?_, valid⟩
    · rw [embedTotal_embedLane?_of_not_object heap k hnotObj, hbasic]
      rfl
    · simp only [hbytes, Nat.add_zero]
    · simpa only [hbytes, Nat.zero_add] using budget

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
