import Fir.LeanIR.Runtime

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem eq_of_nodup_map_getElem?
    {α β : Type} {f : α → β} {xs : List α} {i j : Nat} {a b : α}
    (nodup : (xs.map f).Nodup)
    (hi : xs[i]? = some a)
    (hj : xs[j]? = some b)
    (heq : f a = f b) :
    i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons head tail ih =>
      simp only [List.map_cons, List.nodup_cons] at nodup
      obtain ⟨hFresh, hTail⟩ := nodup
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          cases j with
          | zero => rfl
          | succ j =>
              simp only [List.getElem?_cons_succ] at hj
              have hMem : f b ∈ tail.map f := List.mem_map_of_mem (List.mem_of_getElem? hj)
              rw [← heq] at hMem
              exact absurd hMem hFresh
      | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
              subst hj
              have hMem : f a ∈ tail.map f := List.mem_map_of_mem (List.mem_of_getElem? hi)
              rw [heq] at hMem
              exact absurd hMem hFresh
          | succ j =>
              simp only [List.getElem?_cons_succ] at hj
              exact congrArg Nat.succ (ih hTail hi hj)

/-- Under duplicate-free target parameter names, if `target.params[j]? = some selected`
with `selected.fvarId = id`, then any positional witness for `id` in `target.params`
must locate index `j` and therefore read `value` at `(captures ++ values)[j]?`. -/
theorem projection_selected_at
    {target : LCNF.Decl .impure}
    {captures values : Array Value}
    {id : FVarId} {value : Value}
    {j : Nat} {selected : LCNF.Param .impure}
    (unique : (target.params.toList.map (·.fvarId.name)).Nodup)
    (atSelected : target.params[j]? = some selected)
    (selectedId : selected.fvarId = id)
    (witness : ∃ (i : Nat) (param : LCNF.Param .impure),
      target.params[i]? = some param ∧ param.fvarId = id ∧
      (captures ++ values)[i]? = some value) :
    (captures ++ values)[j]? = some value := by
  obtain ⟨i, param, atParam, paramId, read⟩ := witness
  have hi : target.params.toList[i]? = some param := by simpa using atParam
  have hj : target.params.toList[j]? = some selected := by simpa using atSelected
  have hName : param.fvarId.name = selected.fvarId.name :=
    congrArg FVarId.name (paramId.trans selectedId.symm)
  have hIdx : i = j := eq_of_nodup_map_getElem? unique hi hj hName
  subst hIdx
  exact read

/-- Prefix specialization of `projection_selected_at`: when the selected parameter's
index `j` lies in the capture prefix (`j < captures.size`), the positional witness
reads `captures[j]? = some value`. -/
theorem projection_selected_prefix
    {target : LCNF.Decl .impure}
    {captures values : Array Value}
    {id : FVarId} {value : Value}
    {j : Nat} {selected : LCNF.Param .impure}
    (unique : (target.params.toList.map (·.fvarId.name)).Nodup)
    (atSelected : target.params[j]? = some selected)
    (selectedId : selected.fvarId = id)
    (inPrefix : j < captures.size)
    (witness : ∃ (i : Nat) (param : LCNF.Param .impure),
      target.params[i]? = some param ∧ param.fvarId = id ∧
      (captures ++ values)[i]? = some value) :
    captures[j]? = some value := by
  have hAt := projection_selected_at unique atSelected selectedId witness
  rwa [Array.getElem?_append_left inPrefix] at hAt

/-- Suffix specialization of `projection_selected_at`: when the selected parameter's
index `j` lies at or beyond the capture prefix (`captures.size ≤ j`), the positional
witness reads `values[j - captures.size]? = some value`. -/
theorem projection_selected_suffix
    {target : LCNF.Decl .impure}
    {captures values : Array Value}
    {id : FVarId} {value : Value}
    {j : Nat} {selected : LCNF.Param .impure}
    (unique : (target.params.toList.map (·.fvarId.name)).Nodup)
    (atSelected : target.params[j]? = some selected)
    (selectedId : selected.fvarId = id)
    (inSuffix : captures.size ≤ j)
    (witness : ∃ (i : Nat) (param : LCNF.Param .impure),
      target.params[i]? = some param ∧ param.fvarId = id ∧
      (captures ++ values)[i]? = some value) :
    values[j - captures.size]? = some value := by
  have hAt := projection_selected_at unique atSelected selectedId witness
  rwa [Array.getElem?_append_right inSuffix] at hAt

/-- For a two-parameter declaration `target.params = #[a, b]` with distinct
parameter names and a single capture `captures = #[x]`, selecting `a.fvarId`
forces the positional witness to read `x` (for any supplied argument array `values`). -/
theorem projection_selected_first
    {target : LCNF.Decl .impure}
    {a b : LCNF.Param .impure}
    {captures values : Array Value}
    {x value : Value}
    {id : FVarId}
    (params : target.params = #[a, b])
    (distinct : a.fvarId.name ≠ b.fvarId.name)
    (hCaptures : captures = #[x])
    (selected : a.fvarId = id)
    (witness : ∃ (i : Nat) (param : LCNF.Param .impure),
      target.params[i]? = some param ∧ param.fvarId = id ∧
      (captures ++ values)[i]? = some value) :
    value = x := by
  have hUnique : (target.params.toList.map (·.fvarId.name)).Nodup := by
    simp [params, distinct]
  have hAt : target.params[0]? = some a := by
    simp [params]
  have hLt : 0 < captures.size := by
    simp [hCaptures]
  have hRead := projection_selected_prefix hUnique hAt selected hLt witness
  rw [hCaptures] at hRead
  exact (Option.some.inj hRead).symm

/-- For a two-parameter declaration `target.params = #[a, b]` with distinct
parameter names, a single capture `captures = #[x]`, and a single supplied
argument `values = #[y]`, selecting `b.fvarId` forces the positional witness
to read `y`. -/
theorem projection_selected_second
    {target : LCNF.Decl .impure}
    {a b : LCNF.Param .impure}
    {captures values : Array Value}
    {x y value : Value}
    {id : FVarId}
    (params : target.params = #[a, b])
    (distinct : a.fvarId.name ≠ b.fvarId.name)
    (hCaptures : captures = #[x])
    (hValues : values = #[y])
    (selected : b.fvarId = id)
    (witness : ∃ (i : Nat) (param : LCNF.Param .impure),
      target.params[i]? = some param ∧ param.fvarId = id ∧
      (captures ++ values)[i]? = some value) :
    value = y := by
  have hUnique : (target.params.toList.map (·.fvarId.name)).Nodup := by
    simp [params, distinct]
  have hAt : target.params[1]? = some b := by
    simp [params]
  have hGe : captures.size ≤ 1 := by
    simp [hCaptures]
  have hRead := projection_selected_suffix hUnique hAt selected hGe witness
  rw [hCaptures, hValues] at hRead
  exact (Option.some.inj hRead).symm

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
