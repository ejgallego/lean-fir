import FirBlueprint.Targets.ClosureOrigin

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {rule : ClosureRule} {heap : Heap} {rt : RuntimeState}

/-- Marking a live heap graph persistent only rewrites cell metadata (`rc` and
`persistent`) in place and preserves any closure payload invariant. -/
theorem ClosureHeap.markFuel (valid : ClosureHeap rule heap)
    (fuel : Nat) (l : Location) :
    ClosureHeap rule (markPersistentLocationFuel fuel heap l) := by
  induction fuel generalizing heap l with
  | zero => exact valid
  | succ fuel ih =>
      rw [markPersistentLocationFuel]
      cases found : findCell? heap l with
      | none => exact valid
      | some cell =>
          dsimp only
          split
          · exact valid
          · let replacement : HeapCell := { cell with rc := 0, persistent := true }
            obtain ⟨after, post⟩ := replaceCell_spec_of_find heap l cell replacement found
            rw [post.replaced]
            have afterValid : ClosureHeap rule after := by
              intro loc c fn arity fixed lookup live payload
              by_cases same : loc = l
              · subst loc
                cases Option.some.inj (post.target.symm.trans lookup)
                exact valid l cell fn arity fixed found live payload
              · rw [post.frame loc same] at lookup
                exact valid loc c fn arity fixed lookup live payload
            have foldValid (values : Array Value) (start : Heap)
                (startValid : ClosureHeap rule start) :
                ClosureHeap rule (values.foldl (init := start) fun next value =>
                  match value with
                  | .object (.heap child) =>
                      markPersistentLocationFuel fuel next child
                  | _ => next) := by
              rw [← Array.foldl_toList]
              generalize values.toList = items
              induction items generalizing start with
              | nil => exact startValid
              | cons value items itemsIH =>
                  simp only [List.foldl]
                  apply itemsIH
                  cases value with
                  | object reference =>
                      cases reference with
                      | tagged => exact startValid
                      | heap child => exact ih startValid child
                  | usize | scalar | erased | reuseToken => exact startValid
            exact foldValid cell.object.ownedValues after afterValid

/-- Marking any runtime value persistent preserves closure payload invariants
on the semantic heap. -/
theorem ClosureHeap.markSafe (valid : ClosureHeap rule rt.heap) (value : Value) :
    ClosureHeap rule (rt.markPersistent value).heap := by
  cases value with
  | object reference =>
      cases reference with
      | tagged => exact valid
      | heap l => exact valid.markFuel (rt.heap.length + 1) l
  | usize | scalar | erased | reuseToken => exact valid

/-- Caching a global value only marks the value persistent on the heap and
updates the global table, preserving closure payload invariants. -/
theorem ClosureHeap.cacheSafe (valid : ClosureHeap rule rt.heap)
    (name : Name) (value : Value) :
    ClosureHeap rule (rt.setGlobal name value).heap :=
  valid.markSafe value

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
