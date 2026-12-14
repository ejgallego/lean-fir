import FirBlueprint.Targets.ClosureOrigin

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {rule : ClosureRule} {rt after : RuntimeState}

private theorem incLocationSafe {l : Location} {amount : Nat}
    (valid : ClosureHeap rule rt.heap)
    (ok : incLocation rt l amount = .ok after) :
    ClosureHeap rule after.heap := by
  unfold incLocation at ok
  cases read : getLiveCell rt l with
  | error _ =>
    rw [read] at ok
    cases ok
  | ok cell =>
    rw [read] at ok
    cases persistent : cell.persistent with
    | true =>
      simp only [Bind.bind, Except.bind, persistent, ↓reduceIte, Pure.pure, Except.pure] at ok
      cases ok
      exact valid
    | false =>
      simp only [Bind.bind, Except.bind, persistent, Bool.false_eq_true, ↓reduceIte] at ok
      exact valid.metadata read ok rfl

theorem ClosureHeap.incSafe {v : Value} {amount : Nat} {check : Bool}
    (valid : ClosureHeap rule rt.heap)
    (ok : incValue rt v amount check = .ok after) :
    ClosureHeap rule after.heap := by
  cases v with
  | object ref =>
    cases ref with
    | tagged _ =>
      cases check with
      | true =>
        cases ok
        exact valid
      | false =>
        cases ok
    | heap _ =>
      exact incLocationSafe valid ok
  | usize _ | scalar _ | erased | reuseToken _ =>
    cases ok

theorem ClosureHeap.retainSafe {value : Value}
    (valid : ClosureHeap rule rt.heap)
    (ok : retainOwnedValue rt value = .ok after) :
    ClosureHeap rule after.heap := by
  cases value with
  | object ref =>
    cases ref with
    | tagged _ =>
      cases ok
      exact valid
    | heap _ =>
      exact incLocationSafe valid ok
  | usize _ | scalar _ | erased | reuseToken _ =>
    cases ok
    exact valid

theorem ClosureHeap.retainAll {values : Array Value}
    (valid : ClosureHeap rule rt.heap)
    (ok : values.foldlM (init := rt) retainOwnedValue = .ok after) :
    ClosureHeap rule after.heap := by
  rw [← Array.foldlM_toList] at ok
  exact valid.fold (fun _ h step => h.retainSafe step) ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
