import Fir.Wasm.ValidateLaws
import Batteries.Tactic.OpenPrivate

/-!
Symbolic-validator lemmas that inspect private helpers in `Fir.Wasm.Validate`.
-/

open Lean Fir.Wasm
open private firstDuplicateIndexed? insertDeclarationCall from Fir.Wasm.Validate

namespace FirTalos.ValidateLaws

/-- Duplicate-free arrays pass `firstDuplicateIndexed?` without blowing up
`HashSet` reduction in `cbv`/`whnf`. -/
theorem firstDuplicateIndexed_eq_none_of_nodup [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α]
    (values : Array α) (unique : values.toList.Nodup) :
    firstDuplicateIndexed? values = none := by
  let step (a : α) (state : Std.HashSet α × Std.HashSet α) : Id (ForInStep _) :=
    if state.1.contains a then pure (.yield (state.1, state.2.insert a))
    else pure (.yield (state.1.insert a, state.2))
  have scan (list : List α) (seen duplicates : Std.HashSet α)
      (unique : list.Nodup) (fresh : ∀ a ∈ list, a ∉ seen) :
      ((forIn list (seen, duplicates) step : Id _).run).2 = duplicates := by
    induction list generalizing seen with
    | nil => rfl
    | cons a rest ih =>
      have absent : seen.contains a = false := Std.HashSet.contains_eq_false_iff_not_mem.mpr
        (fresh a (by simp))
      have newFresh : ∀ b ∈ rest, b ∉ seen.insert a := by
        intro b member
        have different : a ≠ b := fun e => (List.nodup_cons.mp unique).1 (e ▸ member)
        simp only [Std.HashSet.mem_insert, not_or]
        exact ⟨fun e => different (LawfulBEq.eq_of_beq e), fresh b (List.mem_cons_of_mem _ member)⟩
      simp only [List.forIn_cons, step, absent, Bool.false_eq_true, ↓reduceIte,
        Id.run_bind, Id.run_pure]
      exact ih (seen.insert a) (List.nodup_cons.mp unique).2 newFresh
  let empty : Std.HashSet α := Std.HashSet.emptyWithCapacity values.size
  have scanned : ((forIn values (empty, empty) step : Id _).run).2 = empty := by
    rw [← Array.forIn_toList]
    exact scan _ _ _ unique (by simp [empty])
  unfold firstDuplicateIndexed?
  simp only [Id.run_bind]
  dsimp only [step, empty] at scanned
  rw [scanned, ← Array.forIn_toList]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, ↓reduceIte]
  have noHit (list : List α) :
      (forIn list ((none : Option (Option α)), ()) (fun _ _ =>
        pure (.yield (none, ()))) : Id _) = (none, ()) := by
    induction list with
    | nil => rfl
    | cons a rest ih => simpa only [List.forIn_cons, pure_bind] using ih
  rw [noHit]
  rfl

/-- Specialization of `firstDuplicateIndexed_eq_none_of_nodup` to `FVarId` arrays. -/
theorem firstDuplicateFVarIds_eq_none_of_nodup (values : Array FVarId) (unique : values.toList.Nodup) :
    firstDuplicateIndexed? values = none := by
  have : LawfulBEq FVarId := {
    eq_of_beq := by
      intro a b h
      cases a; cases b
      exact congrArg FVarId.mk (LawfulBEq.eq_of_beq (α := Name) h)
    rfl := by
      intro a
      cases a
      exact beq_self_eq_true (α := Name) _
  }
  have : LawfulHashable FVarId := {
    hash_eq := by
      intro a b h
      have : a = b := LawfulBEq.eq_of_beq h
      subst this
      rfl
  }
  exact firstDuplicateIndexed_eq_none_of_nodup values unique

/-- Folding runtime-only imports over the declaration-call index leaves it unchanged. -/
theorem runtimeDeclFold (rows : List Fir.Wasm.Import)
    (index : Std.HashMap Name Signature)
    (runtime : ∀ row ∈ rows, row.declaration? = none) :
    rows.foldl (fun calls imp =>
      match imp.declaration? with
      | some name => insertDeclarationCall calls name imp.signature
      | none => calls) index = index := by
  induction rows with
  | nil => rfl
  | cons imp rest ih =>
    simp only [List.foldl_cons, runtime imp (by simp)]
    exact ih fun row member => runtime _ (by simp [member])

end FirTalos.ValidateLaws
