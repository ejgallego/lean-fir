import FirBlueprint.Targets.CallMatcherCriterion

/-!
# Saturated-apply argument and return directional refinement

For a known target declaration at a saturated closure call site
(`fixed + site.argumentKinds.size = ks.size`), discharges compiled-matcher
membership directly from raw suffix-argument and effective-result
compatibility, characterizes paired directional refinement via
`CallMatcherCriterion`, and eliminates gap (and, for homogeneous `.tobject`
signatures, compatibility) obligations when every object-like receiving slot
is `.tobject`.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}

private theorem strict_of_saturated
    (site : SaturatedClosureCallSite context decl env)
    {ks : Array AbiKind} {fixed : Nat}
    (sat : fixed + site.argumentKinds.size = ks.size) :
    fixed < ks.size := by
  have hNonempty : site.args.size ≠ 0 := by
    simpa [Array.isEmpty] using site.nonempty
  have hPos : 0 < site.argumentKinds.size := by
    rw [site.argumentKinds_size]
    exact Nat.pos_of_ne_zero hNonempty
  omega

private theorem hasCallMatcher_of_compatible
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat} {result : AbiKind}
    (params : declarationParameterKinds? context.program target = some ks)
    (sat : fixed + site.argumentKinds.size = ks.size)
    (argsCompat : kindsLeanCompatible site.argumentKinds (ks.extract fixed ks.size) = true)
    (resFound : effectiveDeclarationResultKind? target = some result)
    (resCompat : result.leanCompatible site.resultKind = true) :
    HasCallMatcher site target ks.size fixed := by
  have strict := strict_of_saturated site sat
  unfold HasCallMatcher
  rw [saturated_matcher_mem_iff _ _ _ _ _ params strict sat,
    saturated_matcher_iff _ _ _ _ _ _ _ _ strict sat]
  exact ⟨argsCompat, result, resFound, resCompat⟩

private theorem not_objectGap_of_tobject
    {actual expected : AbiKind}
    (expectedTobject : expected.isObjectLike = true → expected = .tobject) :
    ¬ ObjectGap actual expected := by
  rintro ⟨_, expObj, expNe, _⟩
  exact expNe (expectedTobject expObj)

private theorem leanCompatible_tobject_of_isObjectLike
    {actual : AbiKind} (hObj : actual.isObjectLike = true) :
    actual.leanCompatible .tobject = true := by
  unfold AbiKind.leanCompatible
  rw [hObj]
  simp [AbiKind.isObjectLike]

private theorem mem_toList_of_mem_extract_toList
    {α : Type} {xs : Array α} {start stop : Nat} {x : α}
    (hMem : x ∈ (xs.extract start stop).toList) :
    x ∈ xs.toList := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
  have hi' : i < (xs.extract start stop).size := by
    rwa [Array.length_toList] at hi
  have hBound : start + i < xs.size := by
    have hSize := hi'
    rw [Array.size_extract] at hSize
    omega
  have hElem : (xs.extract start stop).toList[i]'hi = xs[start + i]'hBound := by
    rw [Array.getElem_toList]
    exact Array.getElem_extract hi'
  rw [hElem]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem hBound)

/-- For a complete saturated call on a known target whose argument suffix and
effective result are Lean-compatible with the call site, `CallRefinement` holds
if and only if there is no `CallGap`, without requiring a compiled matcher
membership hypothesis. -/
theorem saturated_apply_callRefinement_iff_no_gap
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat} {result : AbiKind}
    (params : declarationParameterKinds? context.program target = some ks)
    (sat : fixed + site.argumentKinds.size = ks.size)
    (argsCompat : kindsLeanCompatible site.argumentKinds (ks.extract fixed ks.size) = true)
    (resFound : effectiveDeclarationResultKind? target = some result)
    (resCompat : result.leanCompatible site.resultKind = true) :
    CallRefinement site target ks fixed ↔
      ¬ CallGap site target (ks.extract fixed ks.size) := by
  have strict := strict_of_saturated site sat
  have matcher := hasCallMatcher_of_compatible site params sat argsCompat resFound resCompat
  rw [callRefinement_iff_matcher_without_gap site params strict sat]
  exact ⟨fun h => h.2, fun h => ⟨matcher, h⟩⟩

/-- No-gap refinement criterion for a complete saturated call on a known target:
under raw argument-suffix and effective-result compatibility, paired directional
refinement holds if and only if neither a suffix argument index nor the result
slot exhibits an `ObjectGap`. -/
theorem saturated_apply_refinement_iff_no_gap
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat} {result : AbiKind}
    (params : declarationParameterKinds? context.program target = some ks)
    (sat : fixed + site.argumentKinds.size = ks.size)
    (argsCompat : kindsLeanCompatible site.argumentKinds (ks.extract fixed ks.size) = true)
    (resFound : effectiveDeclarationResultKind? target = some result)
    (resCompat : result.leanCompatible site.resultKind = true) :
    (kindsRefine site.argumentKinds (ks.extract fixed ks.size) = true ∧
      result.refines site.resultKind = true) ↔
      (¬ ∃ (i : Nat) (hi : i < site.argumentKinds.size)
        (hj : i < (ks.extract fixed ks.size).size),
        ObjectGap site.argumentKinds[i] (ks.extract fixed ks.size)[i]) ∧
      ¬ ObjectGap result site.resultKind := by
  have hCrit :=
    saturated_apply_callRefinement_iff_no_gap site params sat argsCompat resFound resCompat
  have hRef :
      (kindsRefine site.argumentKinds (ks.extract fixed ks.size) = true ∧
        result.refines site.resultKind = true) ↔
        CallRefinement site target ks fixed := by
    unfold CallRefinement
    constructor
    · rintro ⟨hArgs, hRes⟩
      exact ⟨hArgs, result, resFound, hRes⟩
    · rintro ⟨hArgs, other, otherFound, hRes⟩
      cases Option.some.inj (otherFound.symm.trans resFound)
      exact ⟨hArgs, hRes⟩
  have hGap :
      ¬ CallGap site target (ks.extract fixed ks.size) ↔
        (¬ ∃ (i : Nat) (hi : i < site.argumentKinds.size)
          (hj : i < (ks.extract fixed ks.size).size),
          ObjectGap site.argumentKinds[i] (ks.extract fixed ks.size)[i]) ∧
        ¬ ObjectGap result site.resultKind := by
    unfold CallGap
    constructor
    · intro hNoGap
      refine ⟨fun hArg => hNoGap (.inl hArg), fun hRes => hNoGap (.inr ⟨result, resFound, hRes⟩)⟩
    · rintro ⟨hNoArg, hNoRes⟩ (hArg | ⟨other, otherFound, hRes⟩)
      · exact hNoArg hArg
      · cases Option.some.inj (otherFound.symm.trans resFound)
        exact hNoRes hRes
  exact hRef.trans (hCrit.trans hGap)

/-- Paired directional refinement follows from raw compatibility alone whenever
every object-like receiving slot (the parameter suffix and `site.resultKind`) is
`.tobject`. -/
theorem saturated_apply_refinement_of_tobject_slots
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat} {result : AbiKind}
    (params : declarationParameterKinds? context.program target = some ks)
    (sat : fixed + site.argumentKinds.size = ks.size)
    (argsCompat : kindsLeanCompatible site.argumentKinds (ks.extract fixed ks.size) = true)
    (resFound : effectiveDeclarationResultKind? target = some result)
    (resCompat : result.leanCompatible site.resultKind = true)
    (suffixTobject :
      ∀ k ∈ (ks.extract fixed ks.size).toList, k.isObjectLike = true → k = .tobject)
    (resultTobject : site.resultKind.isObjectLike = true → site.resultKind = .tobject) :
    kindsRefine site.argumentKinds (ks.extract fixed ks.size) = true ∧
      result.refines site.resultKind = true := by
  refine (saturated_apply_refinement_iff_no_gap site params sat argsCompat resFound resCompat).mpr
    ⟨?_, not_objectGap_of_tobject resultTobject⟩
  rintro ⟨i, _, hj, gap⟩
  exact not_objectGap_of_tobject
    (suffixTobject _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj))) gap

/-- Eliminate the suffix-slice assumption when every object-like parameter of
the target declaration is `.tobject` (covering homogeneous `.tobject`,
all-scalar, and mixed scalar/`.tobject` target signatures). -/
theorem saturated_apply_refinement_of_tobject_target
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat} {result : AbiKind}
    (params : declarationParameterKinds? context.program target = some ks)
    (sat : fixed + site.argumentKinds.size = ks.size)
    (argsCompat : kindsLeanCompatible site.argumentKinds (ks.extract fixed ks.size) = true)
    (resFound : effectiveDeclarationResultKind? target = some result)
    (resCompat : result.leanCompatible site.resultKind = true)
    (targetParamsTobject : ∀ k ∈ ks.toList, k.isObjectLike = true → k = .tobject)
    (resultTobject : site.resultKind.isObjectLike = true → site.resultKind = .tobject) :
    kindsRefine site.argumentKinds (ks.extract fixed ks.size) = true ∧
      result.refines site.resultKind = true :=
  saturated_apply_refinement_of_tobject_slots site params sat argsCompat resFound resCompat
    (fun _ hMem => targetParamsTobject _ (mem_toList_of_mem_extract_toList hMem))
    resultTobject

/-- For a homogeneous `.tobject` target signature (`ks` all `.tobject`,
`site.resultKind = .tobject`) with object-like supplied arguments and effective
result, both compatibility and gap checks are discharged automatically. -/
theorem saturated_apply_refinement_of_homogeneous_tobject
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat} {result : AbiKind}
    (params : declarationParameterKinds? context.program target = some ks)
    (sat : fixed + site.argumentKinds.size = ks.size)
    (targetAllTobject : ∀ k ∈ ks.toList, k = .tobject)
    (argsObjectLike : ∀ k ∈ site.argumentKinds.toList, k.isObjectLike = true)
    (resFound : effectiveDeclarationResultKind? target = some result)
    (resObjectLike : result.isObjectLike = true)
    (siteResultTobject : site.resultKind = .tobject) :
    kindsRefine site.argumentKinds (ks.extract fixed ks.size) = true ∧
      result.refines site.resultKind = true := by
  have hSize : site.argumentKinds.size = (ks.extract fixed ks.size).size := by
    rw [Array.size_extract]
    omega
  have hArgsCompat :
      kindsLeanCompatible site.argumentKinds (ks.extract fixed ks.size) = true := by
    simp only [kindsLeanCompatible, Bool.and_eq_true, beq_iff_eq]
    refine ⟨hSize, ?_⟩
    rw [Array.all_eq_true]
    intro i hi
    have hPairMem := Array.of_mem_zip (Array.getElem_mem hi)
    have hFstObj :
        ((site.argumentKinds.zip (ks.extract fixed ks.size))[i]'hi).fst.isObjectLike = true :=
      argsObjectLike _ (Array.mem_toList_iff.mpr hPairMem.1)
    have hSndEq :
        ((site.argumentKinds.zip (ks.extract fixed ks.size))[i]'hi).snd = .tobject :=
      targetAllTobject _ (mem_toList_of_mem_extract_toList (Array.mem_toList_iff.mpr hPairMem.2))
    rw [hSndEq]
    exact leanCompatible_tobject_of_isObjectLike hFstObj
  have hResCompat : result.leanCompatible site.resultKind = true := by
    rw [siteResultTobject]
    exact leanCompatible_tobject_of_isObjectLike resObjectLike
  exact saturated_apply_refinement_of_tobject_target site params sat hArgsCompat resFound hResCompat
    (fun k hMem _ => targetAllTobject k hMem)
    (fun _ => siteResultTobject)

/-- For any single-kind homogeneous signature where the target parameters,
supplied arguments, effective result, and call-site result all share one
`AbiKind` `k` (whether `.object`, `.tagged`, `.tobject`, or scalar), both
compatibility and gap obligations are discharged automatically. -/
theorem saturated_apply_refinement_of_homogeneous_kind
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat} {k : AbiKind}
    (params : declarationParameterKinds? context.program target = some ks)
    (sat : fixed + site.argumentKinds.size = ks.size)
    (targetAll : ∀ x ∈ ks.toList, x = k)
    (argsAll : ∀ x ∈ site.argumentKinds.toList, x = k)
    (resFound : effectiveDeclarationResultKind? target = some k)
    (siteResult : site.resultKind = k) :
    kindsRefine site.argumentKinds (ks.extract fixed ks.size) = true ∧
      k.refines site.resultKind = true := by
  have hRefl : k.refines k = true := by cases k <;> rfl
  have hSize : site.argumentKinds.size = (ks.extract fixed ks.size).size := by
    rw [Array.size_extract]
    omega
  have hArgsCompat :
      kindsLeanCompatible site.argumentKinds (ks.extract fixed ks.size) = true := by
    simp only [kindsLeanCompatible, Bool.and_eq_true, beq_iff_eq]
    refine ⟨hSize, ?_⟩
    rw [Array.all_eq_true]
    intro i hi
    have hPairMem := Array.of_mem_zip (Array.getElem_mem hi)
    have hFstEq :
        ((site.argumentKinds.zip (ks.extract fixed ks.size))[i]'hi).fst = k :=
      argsAll _ (Array.mem_toList_iff.mpr hPairMem.1)
    have hSndEq :
        ((site.argumentKinds.zip (ks.extract fixed ks.size))[i]'hi).snd = k :=
      targetAll _ (mem_toList_of_mem_extract_toList (Array.mem_toList_iff.mpr hPairMem.2))
    rw [hFstEq, hSndEq]
    exact AbiKind.leanCompatible_of_refines hRefl
  have hResCompat : k.leanCompatible site.resultKind = true := by
    rw [siteResult]
    exact AbiKind.leanCompatible_of_refines hRefl
  refine (saturated_apply_refinement_iff_no_gap site params sat hArgsCompat resFound hResCompat).mpr
    ⟨?_, ?_⟩
  · rintro ⟨i, hi, hj, _, _, _, hNe⟩
    have hFst : site.argumentKinds[i] = k :=
      argsAll _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    have hSnd : (ks.extract fixed ks.size)[i] = k :=
      targetAll _ (mem_toList_of_mem_extract_toList (Array.mem_toList_iff.mpr (Array.getElem_mem hj)))
    exact hNe (hFst.trans hSnd.symm)
  · rintro ⟨_, _, _, hNe⟩
    exact hNe siteResult.symm

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
