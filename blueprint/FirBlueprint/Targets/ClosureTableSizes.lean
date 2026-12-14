import Fir.Wasm.ABI

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Fir.Wasm

private theorem list_foldl_size_le {α β : Type}
    (step : Array β → α → Array β)
    (hstep : ∀ acc x, (step acc x).size ≤ acc.size + 1) :
    ∀ (xs : List α) (init : Array β),
      (xs.foldl step init).size ≤ init.size + xs.length
  | [], init => by
      simp
  | x :: xs, init => by
      simp only [List.foldl_cons, List.length_cons]
      have h1 := list_foldl_size_le step hstep xs (step init x)
      have h2 := hstep init x
      omega

private theorem array_foldl_size_le {α β : Type}
    (step : Array β → α → Array β)
    (hstep : ∀ acc x, (step acc x).size ≤ acc.size + 1)
    (xs : Array α) (init : Array β) :
    (xs.foldl step init).size ≤ init.size + xs.size := by
  rw [← Array.foldl_toList, ← Array.length_toList]
  exact list_foldl_size_le step hstep xs.toList init

theorem closureTableSizes_le (operations : Array RuntimeOp) :
    (collectClosureDispatch operations).size ≤ operations.size ∧
      (collectClosureDescriptors operations).size ≤ operations.size := by
  constructor
  · unfold collectClosureDispatch
    refine Nat.le_trans (array_foldl_size_le _ ?_ operations #[]) (by simp)
    intro acc op
    cases op.closureTarget? with
    | none => exact Nat.le_succ _
    | some target =>
        dsimp only
        split <;> simp
  · unfold collectClosureDescriptors
    refine Nat.le_trans (array_foldl_size_le _ ?_ operations #[]) (by simp)
    intro acc op
    cases op.closureDescriptor? with
    | none => exact Nat.le_succ _
    | some descriptor =>
        dsimp only
        split <;> simp

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
