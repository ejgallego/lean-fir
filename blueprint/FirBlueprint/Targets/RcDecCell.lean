import Fir.LeanIR.Runtime

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Decrementing a live, non-persistent heap cell by `amount < c.rc` succeeds
without releasing it, updates only the cell's reference count to `c.rc - amount`,
and preserves `nextLocation` and all other heap entries. -/
theorem rcDec_cell
    {rt : RuntimeState} {l : Location} {c : HeapCell} {amount : Nat}
    (found : findCell? rt.heap l = some c)
    (live : c.live = true)
    (ordinary : c.persistent = false)
    (amountLt : amount < c.rc) :
    ∃ after,
      decValue rt (.object (.heap l)) amount true = .ok after ∧
      findCell? after.heap l = some { c with rc := c.rc - amount } ∧
      after.nextLocation = rt.nextLocation ∧
      ∀ x, x ≠ l → findCell? after.heap x = findCell? rt.heap x := by
  induction amount generalizing rt c with
  | zero =>
      refine ⟨rt, ?_, ?_, rfl, fun _ _ => rfl⟩
      · rfl
      · simpa [Nat.sub_zero] using found
  | succ amount ih =>
      have oneLt : 1 < c.rc := by omega
      have decEq := decLocation_above_one rt l c found live ordinary oneLt
      obtain ⟨mid, hSet, hMidFind, hMidFrame, _, hMidNext, _, _, _⟩ :=
        setCell_spec_of_find rt l c { c with rc := c.rc - 1 } found
      obtain ⟨after, hAfterDec, hAfterFind, hAfterNext, hAfterFrame⟩ :=
        ih hMidFind live ordinary (by dsimp only; omega)
      refine ⟨after, ?_, ?_, hAfterNext.trans hMidNext, fun x hx => ?_⟩
      · simp only [decValue, List.replicate_succ, List.foldlM_cons, decValueOnce, decEq, hSet,
          Bind.bind, Except.bind]
        exact hAfterDec
      · simpa [Nat.sub_sub, Nat.add_comm] using hAfterFind
      · rw [hAfterFrame x hx, hMidFrame x hx]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
