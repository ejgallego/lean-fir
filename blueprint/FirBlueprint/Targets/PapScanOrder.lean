import FirBlueprint.Targets.PapTargets

/-! Scan-order invariants for the total proof-facing PAP target collector:
`collectCode` only appends to its accumulator and preserves duplicate-freeness,
so `targets p` has no duplicate names for any impure program `p`. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem list_foldl_prefix {β : Type _} (f : Array Name → β → Array Name)
    (xs : List β) (init : Array Name)
    (step : ∀ acc x, x ∈ xs → acc.toList <+: (f acc x).toList) :
    init.toList <+: (xs.foldl f init).toList := by
  induction xs generalizing init with
  | nil => exact List.prefix_refl _
  | cons x rest ih =>
    have hHead : init.toList <+: (f init x).toList := step init x (by simp)
    have hTail : (f init x).toList <+: (rest.foldl f (f init x)).toList :=
      ih (f init x) fun acc y hy => step acc y (List.mem_cons_of_mem x hy)
    exact hHead.trans hTail

private theorem array_foldl_prefix {β : Type _} (f : Array Name → β → Array Name)
    (xs : Array β) (init : Array Name)
    (step : ∀ acc x, x ∈ xs → acc.toList <+: (f acc x).toList) :
    init.toList <+: (xs.foldl f init).toList := by
  rw [← Array.foldl_toList]
  exact list_foldl_prefix f xs.toList init fun acc x hx =>
    step acc x (Array.mem_def.mpr hx)

private theorem list_foldl_nodup {β : Type _} (f : Array Name → β → Array Name)
    (xs : List β) (init : Array Name)
    (hInit : init.toList.Nodup)
    (step : ∀ acc x, x ∈ xs → acc.toList.Nodup → (f acc x).toList.Nodup) :
    (xs.foldl f init).toList.Nodup := by
  induction xs generalizing init with
  | nil => exact hInit
  | cons x rest ih =>
    have hHead : (f init x).toList.Nodup := step init x (by simp) hInit
    exact ih (f init x) hHead fun acc y hy hAcc =>
      step acc y (List.mem_cons_of_mem x hy) hAcc

private theorem array_foldl_nodup {β : Type _} (f : Array Name → β → Array Name)
    (xs : Array β) (init : Array Name)
    (hInit : init.toList.Nodup)
    (step : ∀ acc x, x ∈ xs → acc.toList.Nodup → (f acc x).toList.Nodup) :
    (xs.foldl f init).toList.Nodup := by
  rw [← Array.foldl_toList]
  exact list_foldl_nodup f xs.toList init hInit fun acc x hx hAcc =>
    step acc x (Array.mem_def.mpr hx) hAcc

/-- `addUniqueName` preserves the existing accumulator as a prefix. -/
theorem addUniqueName_prefix (names : Array Name) (name : Name) :
    names.toList <+: (addUniqueName names name).toList := by
  unfold addUniqueName
  cases hc : names.contains name with
  | true =>
    simp only [↓reduceIte]
    exact List.prefix_refl _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push]
    exact ⟨[name], rfl⟩

/-- `addUniqueName` preserves duplicate-freeness of the accumulator. -/
theorem addUniqueName_nodup {names : Array Name} (name : Name)
    (h : names.toList.Nodup) :
    (addUniqueName names name).toList.Nodup := by
  unfold addUniqueName
  cases hc : names.contains name with
  | true =>
    simp only [↓reduceIte]
    exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push]
    have hNotMem : name ∉ names.toList := by
      intro hMem
      have hTrue : names.contains name = true :=
        Array.contains_iff_mem.mpr (Array.mem_def.mpr hMem)
      rw [hc] at hTrue
      cases hTrue
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro x hx y hy hEq
    simp only [List.mem_singleton] at hy
    subst hy
    subst hEq
    exact hNotMem hx

/-- `collectCode` preserves the original accumulator as a list prefix. -/
theorem collectCode_prefix (names : Array Name) (code : LCNF.Code .impure) :
    names.toList <+: (collectCode names code).toList := by
  cases code with
  | «let» decl k =>
    simp only [collectCode]
    cases hVal : decl.value with
    | pap name args =>
      exact (addUniqueName_prefix names name).trans
        (collectCode_prefix (addUniqueName names name) k)
    | _ =>
      exact collectCode_prefix names k
  | «fun» _ _ h => nomatch h
  | jp decl k =>
    simp only [collectCode]
    exact (collectCode_prefix names decl.value).trans
      (collectCode_prefix (collectCode names decl.value) k)
  | cases cs =>
    simp only [collectCode]
    apply array_foldl_prefix (fun acc alt => collectAlt acc alt.val) cs.alts.attach names
    intro acc alt _
    cases hAlt : alt.val with
    | ctorAlt _ body =>
      simpa only [collectAlt] using collectCode_prefix acc body
    | default body =>
      simpa only [collectAlt] using collectCode_prefix acc body
    | alt _ _ _ h => nomatch h
  | oset _ _ _ k | uset _ _ _ k | sset _ _ _ _ _ k | setTag _ _ k
  | inc _ _ _ _ k | dec _ _ _ _ _ k | del _ k =>
    simpa only [collectCode] using collectCode_prefix names k
  | jmp | «return» | unreach =>
    simp only [collectCode]
    exact List.prefix_refl _
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · cases decl
    simp [LCNF.FunDecl.value]
    omega
  all_goals
    have smaller := Array.sizeOf_lt_of_mem alt.property
    rw [hAlt] at smaller
    cases cs
    simp [LCNF.Cases.alts] at smaller ⊢
    omega

/-- `collectAlt` preserves the original accumulator as a list prefix. -/
theorem collectAlt_prefix (names : Array Name) (alt : LCNF.Alt .impure) :
    names.toList <+: (collectAlt names alt).toList := by
  cases alt with
  | ctorAlt _ code | default code =>
    simpa only [collectAlt] using collectCode_prefix names code
  | alt _ _ _ h => nomatch h

/-- `collectDecl` preserves the original accumulator as a list prefix. -/
theorem collectDecl_prefix (names : Array Name) (decl : LCNF.Decl .impure) :
    names.toList <+: (collectDecl names decl).toList := by
  unfold collectDecl
  cases decl.value with
  | code code => exact collectCode_prefix names code
  | extern _ => exact List.prefix_refl _

/-- `collectCode` preserves duplicate-freeness of the accumulator. -/
theorem collectCode_nodup {names : Array Name} (code : LCNF.Code .impure)
    (h : names.toList.Nodup) :
    (collectCode names code).toList.Nodup := by
  cases code with
  | «let» decl k =>
    simp only [collectCode]
    cases hVal : decl.value with
    | pap name args =>
      exact collectCode_nodup k (addUniqueName_nodup name h)
    | _ =>
      exact collectCode_nodup k h
  | «fun» _ _ hImp => nomatch hImp
  | jp decl k =>
    simp only [collectCode]
    exact collectCode_nodup k (collectCode_nodup decl.value h)
  | cases cs =>
    simp only [collectCode]
    apply array_foldl_nodup (fun acc alt => collectAlt acc alt.val) cs.alts.attach names h
    intro acc alt _ hAcc
    cases hAlt : alt.val with
    | ctorAlt _ body =>
      simpa only [collectAlt] using collectCode_nodup body hAcc
    | default body =>
      simpa only [collectAlt] using collectCode_nodup body hAcc
    | alt _ _ _ hImp => nomatch hImp
  | oset _ _ _ k | uset _ _ _ k | sset _ _ _ _ _ k | setTag _ _ k
  | inc _ _ _ _ k | dec _ _ _ _ _ k | del _ k =>
    simpa only [collectCode] using collectCode_nodup k h
  | jmp | «return» | unreach =>
    simpa only [collectCode] using h
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · cases decl
    simp [LCNF.FunDecl.value]
    omega
  all_goals
    have smaller := Array.sizeOf_lt_of_mem alt.property
    rw [hAlt] at smaller
    cases cs
    simp [LCNF.Cases.alts] at smaller ⊢
    omega

/-- `collectAlt` preserves duplicate-freeness of the accumulator. -/
theorem collectAlt_nodup {names : Array Name} (alt : LCNF.Alt .impure)
    (h : names.toList.Nodup) :
    (collectAlt names alt).toList.Nodup := by
  cases alt with
  | ctorAlt _ code | default code =>
    simpa only [collectAlt] using collectCode_nodup code h
  | alt _ _ _ hImp => nomatch hImp

/-- `collectDecl` preserves duplicate-freeness of the accumulator. -/
theorem collectDecl_nodup {names : Array Name} (decl : LCNF.Decl .impure)
    (h : names.toList.Nodup) :
    (collectDecl names decl).toList.Nodup := by
  unfold collectDecl
  cases decl.value with
  | code code => exact collectCode_nodup code h
  | extern _ => exact h

/-- `targets p` contains no duplicate declaration names for any impure program `p`. -/
theorem targets_nodup (p : ImpureProgram) :
    (targets p).toList.Nodup := by
  unfold targets
  apply array_foldl_nodup collectDecl p.decls #[]
  · simp
  · intro acc decl _ hAcc
    exact collectDecl_nodup decl hAcc

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
