import FirBlueprint.Targets.ClosureOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {rule : ClosureRule} {rt after : RuntimeState} {l : Location}

theorem ClosureHeap.decFuel {fuel : Nat}
    (valid : ClosureHeap rule rt.heap)
    (ok : decLocationFuel fuel rt l = .ok after) :
    ClosureHeap rule after.heap := by
  induction fuel generalizing rt l after with
  | zero =>
    contradiction
  | succ _ ih =>
    unfold decLocationFuel at ok
    cases read : getLiveCell rt l with
    | error _ =>
      rw [read] at ok
      contradiction
    | ok cell =>
      rw [read] at ok
      simp only [Bind.bind, Except.bind] at ok
      split at ok
      · cases ok
        exact valid
      · split at ok
        · contradiction
        · split at ok
          · exact valid.metadata read ok rfl
          · cases hset : setCell rt l { cell with rc := 0, live := false } with
            | error _ =>
              rw [hset] at ok
              contradiction
            | ok mid =>
              rw [hset] at ok
              dsimp only at ok
              have hmid : ClosureHeap rule mid.heap := valid.metadata read hset rfl
              rw [← Array.foldlM_toList] at ok
              refine ClosureHeap.fold hmid (fun value hs step => ?_) ok
              cases value with
              | object ref =>
                cases ref with
                | tagged _ =>
                  cases step
                  exact hs
                | heap _ =>
                  exact ih hs step
              | usize _ | scalar _ | erased | reuseToken _ =>
                cases step
                exact hs

theorem ClosureHeap.decLocationSafe
    (valid : ClosureHeap rule rt.heap)
    (ok : decLocation rt l = .ok after) :
    ClosureHeap rule after.heap :=
  valid.decFuel ok

theorem ClosureHeap.decValueOnceSafe {v : Value} {check : Bool}
    (valid : ClosureHeap rule rt.heap)
    (ok : decValueOnce rt v check = .ok after) :
    ClosureHeap rule after.heap := by
  unfold decValueOnce at ok
  cases v with
  | object ref =>
    cases ref with
    | heap _ => exact valid.decLocationSafe ok
    | tagged _ =>
      dsimp only at ok
      split at ok
      · cases ok
        exact valid
      · contradiction
  | usize _ | scalar _ | erased | reuseToken _ =>
    contradiction

theorem ClosureHeap.decSafe {v : Value} {amount : Nat} {check : Bool}
    (valid : ClosureHeap rule rt.heap)
    (ok : decValue rt v amount check = .ok after) :
    ClosureHeap rule after.heap :=
  ClosureHeap.fold valid (fun _ hs step => hs.decValueOnceSafe step) ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
