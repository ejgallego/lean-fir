module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Indexed sums for the checked decrement analysis

Keep the finite-sum proof in the module system used by Mathlib. The
assignment counts that use it also depend on legacy compiler imports.
-/

set_option autoImplicit false

namespace FirTalos.DecrementPass

public theorem sum_index {α : Type} (c : α → Nat → Nat) (xs : List α) (k : Nat) :
    ((xs.zipIdx k).map fun e => c e.1 e.2).sum =
      ∑ i ∈ Finset.range xs.length, (xs[i]?.map fun e => c e (k + i)).getD 0 := by
  induction xs generalizing k with
  | nil => simp
  | cons e xs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ', Nat.add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + 1 + i = k + (i + 1) by omega]

end FirTalos.DecrementPass
