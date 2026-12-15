import FirBlueprint.Targets.PapTargets

/-! Exact membership law for the total PAP target scanner `collectCode`.
Every name in the output array either was already in the accumulator or occurs
syntactically as a partial application target in the code tree (including join
bodies and case alternatives). -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem mem_addUniqueName (names : Array Name) (name fn : Name) :
    fn ∈ addUniqueName names name ↔ fn ∈ names ∨ fn = name := by
  unfold addUniqueName
  cases h : names.contains name with
  | true =>
    simp only [↓reduceIte]
    have hmem : name ∈ names := Array.contains_iff_mem.mp h
    constructor
    · intro hfn
      exact Or.inl hfn
    · rintro (hfn | rfl)
      · exact hfn
      · exact hmem
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_push]

private theorem collectAlt_eq_collectCode (names : Array Name) (alt : LCNF.Alt .impure) :
    collectAlt names alt = collectCode names alt.getCode := by
  cases alt with
  | ctorAlt _ code =>
    rw [collectAlt]
    rfl
  | default code =>
    rw [collectAlt]
    rfl
  | alt _ _ _ h =>
    nomatch h

private theorem sizeOf_alt_getCode_lt (alt : LCNF.Alt .impure) :
    sizeOf alt.getCode < sizeOf alt := by
  cases alt with
  | ctorAlt _ code => simp [LCNF.Alt.getCode]; omega
  | default code => simp [LCNF.Alt.getCode]
  | alt _ _ _ h => nomatch h

private theorem sizeOf_alt_getCode_lt_cases {cs : LCNF.Cases .impure} {alt : LCNF.Alt .impure}
    (mem : alt ∈ cs.alts) :
    sizeOf alt.getCode < sizeOf (LCNF.Code.cases cs) := by
  have h1 : sizeOf alt.getCode < sizeOf alt := sizeOf_alt_getCode_lt alt
  have h2 : sizeOf alt < sizeOf cs.alts := Array.sizeOf_lt_of_mem mem
  cases cs
  simp [LCNF.Cases.alts] at h2 ⊢
  omega

private theorem mem_list_foldl_scan
    {α : Type _} {fn : Name} {P : α → Prop} {f : Array Name → α → Array Name}
    (step : ∀ (acc : Array Name) (x : α), fn ∈ f acc x ↔ fn ∈ acc ∨ P x)
    (l : List α) (init : Array Name) :
    fn ∈ l.foldl f init ↔ fn ∈ init ∨ ∃ x ∈ l, P x := by
  induction l generalizing init with
  | nil =>
    simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, step, List.mem_cons]
    constructor
    · rintro ((h | ha) | ⟨x, hx, hpx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, ha⟩
      · exact Or.inr ⟨x, Or.inr hx, hpx⟩
    · rintro (h | ⟨x, rfl | hx, hpx⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hpx)
      · exact Or.inr ⟨x, hx, hpx⟩

private theorem mem_array_foldl_attach_scan
    {α : Type _} {fn : Name} {P : α → Prop} {xs : Array α}
    {f : Array Name → { x // x ∈ xs } → Array Name}
    (step : ∀ (acc : Array Name) (x : { x // x ∈ xs }),
      fn ∈ f acc x ↔ fn ∈ acc ∨ P x.val)
    (init : Array Name) :
    fn ∈ xs.attach.foldl f init ↔ fn ∈ init ∨ ∃ x ∈ xs, P x := by
  rw [← Array.foldl_toList]
  rw [mem_list_foldl_scan (P := fun x : { x // x ∈ xs } => P x.val) step]
  constructor
  · rintro (h | ⟨x, _, hpx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x.val, x.property, hpx⟩
  · rintro (h | ⟨x, hx, hpx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨x, hx⟩, Array.mem_toList_iff.mpr (Array.mem_attach xs ⟨x, hx⟩), hpx⟩

/-- Exact membership characterization of `collectCode` over all impure LCNF code,
including join points and case alternatives. -/
theorem mem_collectCode_iff (names : Array Name) (code : LCNF.Code .impure) (fn : Name) :
    fn ∈ collectCode names code ↔ fn ∈ names ∨ PapSite fn code := by
  cases hcode : code with
  | «let» decl k =>
    rw [collectCode]
    dsimp only
    rw [mem_collectCode_iff _ k fn]
    cases hval : decl.value with
    | pap name _ =>
      simp only [mem_addUniqueName]
      constructor
      · rintro ((h | rfl) | hk)
        · exact Or.inl h
        · exact Or.inr (.here hval)
        · exact Or.inr (.letTail hk)
      · rintro (h | hsite)
        · exact Or.inl (Or.inl h)
        · cases hsite with
          | here atSite =>
            rw [hval] at atSite
            injection atSite with hname _
            exact Or.inl (Or.inr hname.symm)
          | letTail hk =>
            exact Or.inr hk
    | _ =>
      constructor
      · rintro (h | hk)
        · exact Or.inl h
        · exact Or.inr (.letTail hk)
      · rintro (h | hsite)
        · exact Or.inl h
        · cases hsite with
          | here atSite =>
            rw [hval] at atSite
            cases atSite
          | letTail hk =>
            exact Or.inr hk
  | «fun» _ _ h =>
    nomatch h
  | jp decl k =>
    rw [collectCode]
    rw [mem_collectCode_iff (collectCode names decl.value) k fn,
      mem_collectCode_iff names decl.value fn]
    constructor
    · rintro ((h | hbody) | hk)
      · exact Or.inl h
      · exact Or.inr (.joinBody hbody)
      · exact Or.inr (.joinTail hk)
    · rintro (h | hsite)
      · exact Or.inl (Or.inl h)
      · cases hsite with
        | joinBody hbody => exact Or.inl (Or.inr hbody)
        | joinTail hk => exact Or.inr hk
  | cases cs =>
    rw [collectCode]
    rw [mem_array_foldl_attach_scan (P := fun a => PapSite fn a.getCode)]
    · constructor
      · rintro (h | ⟨a, ha, hsite⟩)
        · exact Or.inl h
        · exact Or.inr (.branch ha hsite)
      · rintro (h | hsite)
        · exact Or.inl h
        · cases hsite with
          | branch ha hcode => exact Or.inr ⟨_, ha, hcode⟩
    · intro acc alt
      rw [collectAlt_eq_collectCode]
      exact mem_collectCode_iff acc alt.val.getCode fn
  | oset _ _ _ k =>
    rw [collectCode, mem_collectCode_iff names k fn]
    constructor
    · rintro (h | hk)
      · exact Or.inl h
      · exact Or.inr (.oset hk)
    · rintro (h | hsite)
      · exact Or.inl h
      · cases hsite with
        | oset hk => exact Or.inr hk
  | uset _ _ _ k =>
    rw [collectCode, mem_collectCode_iff names k fn]
    constructor
    · rintro (h | hk)
      · exact Or.inl h
      · exact Or.inr (.uset hk)
    · rintro (h | hsite)
      · exact Or.inl h
      · cases hsite with
        | uset hk => exact Or.inr hk
  | sset _ _ _ _ _ k =>
    rw [collectCode, mem_collectCode_iff names k fn]
    constructor
    · rintro (h | hk)
      · exact Or.inl h
      · exact Or.inr (.sset hk)
    · rintro (h | hsite)
      · exact Or.inl h
      · cases hsite with
        | sset hk => exact Or.inr hk
  | setTag _ _ k =>
    rw [collectCode, mem_collectCode_iff names k fn]
    constructor
    · rintro (h | hk)
      · exact Or.inl h
      · exact Or.inr (.setTag hk)
    · rintro (h | hsite)
      · exact Or.inl h
      · cases hsite with
        | setTag hk => exact Or.inr hk
  | inc _ _ _ _ k =>
    rw [collectCode, mem_collectCode_iff names k fn]
    constructor
    · rintro (h | hk)
      · exact Or.inl h
      · exact Or.inr (.inc hk)
    · rintro (h | hsite)
      · exact Or.inl h
      · cases hsite with
        | inc hk => exact Or.inr hk
  | dec _ _ _ _ _ k =>
    rw [collectCode, mem_collectCode_iff names k fn]
    constructor
    · rintro (h | hk)
      · exact Or.inl h
      · exact Or.inr (.dec hk)
    · rintro (h | hsite)
      · exact Or.inl h
      · cases hsite with
        | dec hk => exact Or.inr hk
  | del _ k =>
    rw [collectCode, mem_collectCode_iff names k fn]
    constructor
    · rintro (h | hk)
      · exact Or.inl h
      · exact Or.inr (.del hk)
    · rintro (h | hsite)
      · exact Or.inl h
      · cases hsite with
        | del hk => exact Or.inr hk
  | jmp _ _ | «return» _ | unreach _ =>
    rw [collectCode]
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | hsite)
      · exact h
      · cases hsite
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals subst hcode
  all_goals try exact sizeOf_alt_getCode_lt_cases alt.property
  all_goals try simp
  all_goals try omega
  cases decl
  simp [LCNF.FunDecl.value]
  omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
