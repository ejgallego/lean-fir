import FirTalos.ConcreteFinalLcnfTyping

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem mem_zip_fst {α β : Type} {as : List α} {bs : List β} {a : α} {b : β}
    (member : (a, b) ∈ as.zip bs) : a ∈ as := by
  induction as generalizing bs with
  | nil => simp at member
  | cons head _ ih =>
      cases bs with
      | nil => simp at member
      | cons _ _ =>
          simp only [List.zip_cons_cons, List.mem_cons] at member
          rcases member with headEq | tailMem
          · cases headEq
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem head (ih tailMem)

private theorem pairwise_zip_of_left {α β : Type} {R : α → α → Prop}
    {as : List α} {bs : List β}
    (distinct : as.Pairwise R) :
    (as.zip bs).Pairwise (fun x y => R x.fst y.fst) := by
  induction as generalizing bs with
  | nil => simp
  | cons _ _ ih =>
      cases bs with
      | nil => simp
      | cons _ _ =>
          rw [List.pairwise_cons] at distinct
          rw [List.zip_cons_cons, List.pairwise_cons]
          refine ⟨?_, ih distinct.2⟩
          intro y hy
          exact distinct.1 y.fst (mem_zip_fst hy)

private theorem getElem?_zip_eq_some_iff {α β : Type}
    (as : List α) (bs : List β) (i : Nat) (a : α) (b : β) :
    (as.zip bs)[i]? = some (a, b) ↔ as[i]? = some a ∧ bs[i]? = some b := by
  induction as generalizing bs i with
  | nil => simp
  | cons _ _ ih =>
      cases bs with
      | nil => simp
      | cons _ bs =>
          cases i with
          | zero => simp
          | succ i => simpa using ih bs i

private theorem findLocalKind?_foldl_insertLocal_of_avoids
    (pairs : List (LCNF.Param .impure × AbiKind))
    (acc : LocalKinds) (id : FVarId)
    (avoids : ∀ pair ∈ pairs, pair.fst.fvarId.name ≠ id.name) :
    findLocalKind?
        (pairs.foldl (init := acc) fun locals pair =>
          insertLocal locals pair.fst.fvarId pair.snd) id =
      findLocalKind? acc id := by
  induction pairs generalizing acc with
  | nil => rfl
  | cons pair _ ih =>
      simp only [List.foldl_cons]
      rw [ih (insertLocal acc pair.fst.fvarId pair.snd)
        (fun entry member => avoids entry (List.mem_cons_of_mem pair member))]
      have ne : pair.fst.fvarId.name ≠ id.name := avoids pair List.mem_cons_self
      simp [Fir.Wasm.findLocalKind?_insertLocal, ne]

private theorem findLocalKind?_foldl_insertLocal_at_index
    (pairs : List (LCNF.Param .impure × AbiKind))
    (acc : LocalKinds) {i : Nat} {param : LCNF.Param .impure} {kind : AbiKind}
    (distinct : pairs.Pairwise (fun a b => a.fst.fvarId.name ≠ b.fst.fvarId.name))
    (atIdx : pairs[i]? = some (param, kind)) :
    findLocalKind?
        (pairs.foldl (init := acc) fun locals pair =>
          insertLocal locals pair.fst.fvarId pair.snd) param.fvarId =
      some kind := by
  induction pairs generalizing acc i with
  | nil => simp at atIdx
  | cons head rest ih =>
      rw [List.pairwise_cons] at distinct
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at atIdx
          subst atIdx
          simp only [List.foldl_cons]
          rw [findLocalKind?_foldl_insertLocal_of_avoids rest
            (insertLocal acc param.fvarId kind) param.fvarId
            (fun entry member => (distinct.1 entry member).symm)]
          simp [Fir.Wasm.findLocalKind?_insertLocal]
      | succ i =>
          simp only [List.getElem?_cons_succ] at atIdx
          simp only [List.foldl_cons]
          exact ih (insertLocal acc head.fst.fvarId head.snd) distinct.2 atIdx

private theorem findLocalKind?_foldl_insertLocal_inv
    (pairs : List (LCNF.Param .impure × AbiKind))
    (acc : LocalKinds) {id : FVarId} {kind : AbiKind}
    (found :
      findLocalKind?
          (pairs.foldl (init := acc) fun locals pair =>
            insertLocal locals pair.fst.fvarId pair.snd) id =
        some kind) :
    (∃ (i : Nat) (param : LCNF.Param .impure),
        pairs[i]? = some (param, kind) ∧ param.fvarId.name = id.name) ∨
      findLocalKind? acc id = some kind := by
  induction pairs generalizing acc with
  | nil => exact Or.inr found
  | cons head _ ih =>
      rcases head with ⟨headParam, headKind⟩
      simp only [List.foldl_cons] at found
      rcases ih (insertLocal acc headParam.fvarId headKind) found with
        ⟨i, param, atIdx, nameEq⟩ | accFound
      · exact Or.inl ⟨i + 1, param, by simpa using atIdx, nameEq⟩
      · rw [Fir.Wasm.findLocalKind?_insertLocal] at accFound
        by_cases same : headParam.fvarId.name = id.name
        · simp only [same, ↓reduceIte, Option.some.injEq] at accFound
          subst accFound
          exact Or.inl ⟨0, headParam, rfl, same⟩
        · simp only [same, ↓reduceIte] at accFound
          exact Or.inr accFound

/-- Look up a declaration parameter's ABI kind in `semanticParameterLocalKinds`
by its positional index, preserving the left-to-right `insertLocal` fold order.
Pairwise distinct parameter names prevent later parameters from shadowing
earlier ones. -/
theorem parameter_kind_at_index
    {params : Array (LCNF.Param .impure)} {ks : Array AbiKind}
    {i : Nat} {param : LCNF.Param .impure} {kind : AbiKind}
    (distinct : params.toList.Pairwise (fun a b => a.fvarId.name ≠ b.fvarId.name))
    (paramAt : params[i]? = some param)
    (kindAt : ks[i]? = some kind) :
    findLocalKind? (semanticParameterLocalKinds params.toList ks.toList) param.fvarId =
      some kind := by
  unfold semanticParameterLocalKinds
  have pairAt : (params.toList.zip ks.toList)[i]? = some (param, kind) :=
    (getElem?_zip_eq_some_iff params.toList ks.toList i param kind).mpr
      ⟨by simpa using paramAt, by simpa using kindAt⟩
  exact findLocalKind?_foldl_insertLocal_at_index
    (params.toList.zip ks.toList) [] (pairwise_zip_of_left distinct) pairAt

/-- Invert any successful `findLocalKind?` lookup in
`semanticParameterLocalKinds` to recover the positional parameter and ABI kind
that produced it. -/
theorem findLocalKind?_semanticParameterLocalKinds_inv
    {params : Array (LCNF.Param .impure)} {ks : Array AbiKind}
    {id : FVarId} {kind : AbiKind}
    (found :
      findLocalKind? (semanticParameterLocalKinds params.toList ks.toList) id =
        some kind) :
    ∃ (i : Nat) (param : LCNF.Param .impure),
      params[i]? = some param ∧ param.fvarId.name = id.name ∧ ks[i]? = some kind := by
  unfold semanticParameterLocalKinds at found
  rcases findLocalKind?_foldl_insertLocal_inv (params.toList.zip ks.toList) [] found with
    ⟨i, param, pairAt, nameEq⟩ | emptyFound
  · obtain ⟨paramAt, kindAt⟩ :=
      (getElem?_zip_eq_some_iff params.toList ks.toList i param kind).mp pairAt
    exact ⟨i, param, by simpa using paramAt, nameEq, by simpa using kindAt⟩
  · simp [findLocalKind?] at emptyFound

/-- Bridge from impure phase hygiene (`BinderNamesUnique`) on `paramIds` to
the pairwise distinct parameter-name hypothesis of `parameter_kind_at_index`. -/
theorem parameter_names_pairwise_of_binderNamesUnique
    {params : Array (LCNF.Param .impure)}
    (unique : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
      (Fir.LeanIR.ImpureHygiene.paramIds params)) :
    params.toList.Pairwise (fun a b => a.fvarId.name ≠ b.fvarId.name) :=
  (List.pairwise_map (f := fun param : LCNF.Param .impure => param.fvarId)).mp unique

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
