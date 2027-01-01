import Fir.Compiler.LinkCoverage.Helpers

/-! Families of core helper names. -/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

/-! ### Part 5.3a: Core Linkable Operation Surface & Family Partition -/

/-- Exact core runtime operations covered by `ResidentLinker.closedApplicationAvailablePolicy`
(all core runtime ops including `.usizeProj`/`.usizeSet`, with the `< UInt32.size` metadata
bounds checked by the resident builders). -/
def CoreLinkableRuntimeOp (op : RuntimeOp) : Prop :=
  match op with
  | .getTag => True
  | .isShared => True
  | .objectProj idx res =>
      (ResidentRuntime.readProjectionName? (.objectProj idx res)).isSome = true ∧
      ConstructorField.slotOffset idx < UInt32.size
  | .usizeProj idx =>
      ConstructorField.slotOffset idx < UInt32.size
  | .scalarProj width byteOff res =>
      (ResidentRuntime.readProjectionName? (.scalarProj width byteOff res)).isSome = true ∧
      ConstructorField.scalarOffset width byteOff < UInt32.size
  | .closureProj _ _ _ idx res =>
      (ResidentRuntime.closureProjectionName? (.closureProj `r (idx + 2) (idx + 1) idx res)).isSome = true ∧
      Concrete.headerBytes + Concrete.captureSlotBytes * idx < UInt32.size
  | .closureMatches _ arity fixed =>
      arity < UInt32.size ∧ fixed < UInt32.size
  | .allocCtor info fields res =>
      (ResidentConstructor.constructorFunction 0 (.allocCtor info fields res)).isOk = true
  | .literal (.nat val) res =>
      ResidentLiteral.isNaturalLiteral (.literal (.nat val) res) = true ∧
      (ResidentLiteral.literalFunction 0 (.literal (.nat val) res)).isOk = true
  | .literal (.str val) res =>
      ResidentLiteral.isStringLiteral (.literal (.str val) res) = true ∧
      (ResidentLiteral.literalFunction 0 (.literal (.str val) res)).isOk = true
  | .partialApply _ arity _ fields res =>
      res.isObjectLike = true ∧
      arity < UInt32.size ∧ fields.size < UInt32.size ∧
      (Concrete.ClosureLayout.ofCaptures fields).allocationBytes < UInt32.size
  | .objectSet idx field =>
      (ResidentMutation.setterFunction 0 (.objectSet idx field)).isOk = true
  | .usizeSet idx =>
      (ResidentMutation.setterFunction 0 (.usizeSet idx)).isOk = true
  | .scalarSet width byteOff field =>
      (ResidentMutation.setterFunction 0 (.scalarSet width byteOff field)).isOk = true
  -- The increment builder uses the freeze path above stickyRefCountThreshold.
  -- Only the small branch encodes the amount as a UInt32 (see plan1_step_increments).
  | .inc .. => True
  | .dec amount _ _ =>
      amount < UInt32.size
  | .delete => True
  | .setTag tag => tag < UInt32.size
  | .cacheSet _ _ => True
  | .box scalar res =>
      (scalar == .uint8 && res == .tagged) ||
      (scalar == .uint16 && (res == .tobject || res == .tagged)) ||
      (scalar == .uint32 && res == .tobject) ||
      (scalar == .uint64 && (res == .tobject || res == .object)) ||
      (scalar == .usize && res == .tobject) ||
      (scalar == .float32 && res == .object) ||
      (scalar == .float && res == .object)
  | .unbox scalar =>
      scalar == .uint8 || scalar == .uint16 || scalar == .uint32 ||
      scalar == .uint64 || scalar == .usize || scalar == .float32 || scalar == .float
  | _ => False

/-- Pure `List Char` prefix predicate (avoids `String.Slice` lemmas). -/
def hasPrefix (s p : String) : Bool := p.toList.isPrefixOf s.toList

/-- Monotone family index partitioning every resident helper family into pairwise
disjoint namespaces strictly above `0` (source definitions, cached-export evaluators,
panic-report helpers, and the rewrite probe all have index `0`). -/
def coreFamilyOfName (n : Name) : Nat :=
  match n with
  | .str .anonymous s =>
      if s == "fir_getTag" then 1
      else if s == "fir_isShared" then 2
      else if hasPrefix s "fir_oproj_" || hasPrefix s "fir_uproj_" || hasPrefix s "fir_sproj_" then 3
      else if ResidentAllocator.installedFunctionNames.contains n then 4
      else if hasPrefix s "fir_cproj_" then 5
      else if s == "fir_take_closure_application" || hasPrefix s "fir_cmatch_" then 6
      else if hasPrefix s "fir_alloc_ctor_" then 7
      else if hasPrefix s "fir_nat_literal_" then 8
      else if hasPrefix s "fir_alloc_closure_" then 9
      else if hasPrefix s "fir_setter_" then 10
      else if s == "fir_inc_once" || hasPrefix s "fir_inc_" then 11
      else if s == "fir_release_header" || s == "fir_dec_once" || hasPrefix s "fir_release_" then 12
      else if hasPrefix s "fir_set_tag_" then 13
      else if s == "fir_mark_persistent" || hasPrefix s "fir_cache_set_" then 14
      else if [ResidentScalarBox.boxUInt8Name, ResidentScalarBox.boxUInt16Name,
               ResidentScalarBox.boxUInt16TaggedName, ResidentScalarBox.boxUInt32Name,
               ResidentScalarBox.boxUInt64Name, ResidentScalarBox.boxUInt64ObjectName,
               ResidentScalarBox.boxUSizeName, ResidentScalarBox.unboxUInt8Name,
               ResidentScalarBox.unboxUInt16Name, ResidentScalarBox.unboxUInt32Name,
               ResidentScalarBox.unboxUInt64Name, ResidentScalarBox.unboxUSizeName].contains n then 15
      else if lcRnumHelperNamesLit.contains n then 16
      else if lcRbnHelperNamesLit.contains n then 17
      else if [ResidentFloat.float32BoxName, ResidentFloat.float32UnboxName,
               ResidentFloat.boxName, ResidentFloat.unboxName].contains n then 18
      else if hasPrefix s "fir_string_literal_" then 19
      else 0
  | _ => 0

/-! ### Part 5.3b: Family Partition Lemmas, Runtime-Rewrite Lifting & `Plan1State` -/

theorem hasPrefix_append_self (p s : String) : hasPrefix (p ++ s) p = true := by
  unfold hasPrefix
  rw [List.isPrefixOf_iff_prefix, String.toList_append]
  exact ⟨s.toList, rfl⟩

theorem hasPrefix_append_ne (p q s : String)
    (hNe : (p.toList.zip q.toList).any (fun ab => ab.1 != ab.2) = true) :
    hasPrefix (p ++ s) q = false := by
  unfold hasPrefix
  cases hP : q.toList.isPrefixOf (p ++ s).toList with
  | false => rfl
  | true =>
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp hP
      rw [String.toList_append] at ht
      obtain ⟨ab, hMem, hDiff⟩ := List.any_eq_true.mp hNe
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
      have hi1 : i < p.toList.length := by simp at hi; omega
      have hi2 : i < q.toList.length := by simp at hi; omega
      have hGet := congrArg (fun l => l[i]?) ht
      rw [List.getElem?_append_left hi2, List.getElem?_append_left hi1,
        List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hi1] at hGet
      simp only [List.getElem_zip, bne_iff_ne, ne_eq] at hDiff
      exact absurd (Option.some.inj hGet).symm hDiff

theorem hasPrefix_eq_str_false (p s q : String)
    (hNe : (p.toList.zip q.toList).any (fun ab => ab.1 != ab.2) = true) :
    ((p ++ s) == q) = false := by
  cases hEq : ((p ++ s) == q) with
  | false => rfl
  | true =>
      have h := beq_iff_eq.mp hEq
      have hSw := hasPrefix_append_ne p q s hNe
      rw [h] at hSw
      have hRefl : hasPrefix q q = true := by
        unfold hasPrefix; rw [List.isPrefixOf_iff_prefix]; exact ⟨[], by simp⟩
      rw [hRefl] at hSw; cases hSw

theorem hasPrefix_not_in_list (p s : String) (xs : List Name)
    (hAll : (xs.all fun n => match n with
      | .str .anonymous q => (p.toList.zip q.toList).any (fun ab => ab.1 != ab.2)
      | _ => true) = true) :
    xs.contains (.str .anonymous (p ++ s)) = false := by
  cases hC : xs.contains (.str .anonymous (p ++ s)) with
  | false => rfl
  | true =>
      have hMem := List.contains_iff_mem.mp hC
      have hD := List.all_eq_true.mp hAll (.str .anonymous (p ++ s)) hMem
      have hEq := hasPrefix_eq_str_false p s (p ++ s) hD
      simp at hEq

theorem hasPrefix_not_in_array (p s : String) (xs : Array Name)
    (hAll : (xs.toList.all fun n => match n with
      | .str .anonymous q => (p.toList.zip q.toList).any (fun ab => ab.1 != ab.2)
      | _ => true) = true) :
    xs.contains (.str .anonymous (p ++ s)) = false := by
  rw [← Array.contains_toList]
  exact hasPrefix_not_in_list p s xs.toList hAll

theorem hasPrefix_trans_fir (p s : String)
    (hp : hasPrefix p "fir_" = true) (hs : hasPrefix s p = true) :
    ∃ suf, s = "fir_" ++ suf := by
  unfold hasPrefix at hp hs
  obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hp
  obtain ⟨v, hv⟩ := List.isPrefixOf_iff_prefix.mp hs
  refine ⟨String.ofList (u ++ v), ?_⟩
  apply String.toList_injective
  rw [String.toList_append, String.toList_ofList (l := u ++ v), ← List.append_assoc, hu, hv]

theorem list_all_simple_fir :
    (ResidentAllocator.installedFunctionNames.toList.all fun n =>
      match n with | .str .anonymous s => hasPrefix s "fir_" | _ => false) = true ∧
    ([ResidentScalarBox.boxUInt8Name, ResidentScalarBox.boxUInt16Name,
      ResidentScalarBox.boxUInt16TaggedName, ResidentScalarBox.boxUInt32Name,
      ResidentScalarBox.boxUInt64Name, ResidentScalarBox.boxUInt64ObjectName,
      ResidentScalarBox.boxUSizeName, ResidentScalarBox.unboxUInt8Name,
      ResidentScalarBox.unboxUInt16Name, ResidentScalarBox.unboxUInt32Name,
      ResidentScalarBox.unboxUInt64Name, ResidentScalarBox.unboxUSizeName].all fun n =>
      match n with | .str .anonymous s => hasPrefix s "fir_" | _ => false) = true ∧
    (lcRnumHelperNamesLit.all fun n =>
      match n with | .str .anonymous s => hasPrefix s "fir_" | _ => false) = true ∧
    (lcRbnHelperNamesLit.all fun n =>
      match n with | .str .anonymous s => hasPrefix s "fir_" | _ => false) = true ∧
    ([ResidentFloat.float32BoxName, ResidentFloat.float32UnboxName,
      ResidentFloat.boxName, ResidentFloat.unboxName].all fun n =>
      match n with | .str .anonymous s => hasPrefix s "fir_" | _ => false) = true := by
  decide +kernel

theorem coreFamilyOfName_pos_eq_fir (n : Name) (h : coreFamilyOfName n > 0) :
    ∃ suf, n = Name.mkSimple ("fir_" ++ suf) := by
  cases n with
  | anonymous => simp [coreFamilyOfName] at h
  | num _ _ => simp [coreFamilyOfName] at h
  | str p s =>
      cases p with
      | str _ _ => simp [coreFamilyOfName] at h
      | num _ _ => simp [coreFamilyOfName] at h
      | anonymous =>
          suffices ∃ suf, s = "fir_" ++ suf by
            obtain ⟨suf, rfl⟩ := this; exact ⟨suf, rfl⟩
          have hSelf : hasPrefix s "fir_" = true → ∃ suf, s = "fir_" ++ suf :=
            hasPrefix_trans_fir "fir_" s (by decide +kernel)
          unfold coreFamilyOfName at h
          by_cases h1 : (s == "fir_getTag") = true
          · have hEq := beq_iff_eq.mp h1; subst hEq; exact hSelf (by decide +kernel)
          simp only [h1] at h
          by_cases h2 : (s == "fir_isShared") = true
          · have hEq := beq_iff_eq.mp h2; subst hEq; exact hSelf (by decide +kernel)
          simp only [h2] at h
          by_cases h3 : (hasPrefix s "fir_oproj_" || hasPrefix s "fir_uproj_" || hasPrefix s "fir_sproj_") = true
          · simp only [Bool.or_eq_true] at h3
            rcases h3 with (ha | hb) | hc
            · exact hasPrefix_trans_fir _ s (by decide +kernel) ha
            · exact hasPrefix_trans_fir _ s (by decide +kernel) hb
            · exact hasPrefix_trans_fir _ s (by decide +kernel) hc
          simp only [h3] at h
          by_cases h4 : ResidentAllocator.installedFunctionNames.contains (Name.str .anonymous s) = true
          · exact hSelf (List.all_eq_true.mp list_all_simple_fir.1 _ (Array.mem_toList_iff.mpr (Array.mem_of_contains_eq_true h4)))
          simp only [h4] at h
          by_cases h5 : hasPrefix s "fir_cproj_" = true
          · exact hasPrefix_trans_fir _ s (by decide +kernel) h5
          simp only [h5] at h
          by_cases h6 : (s == "fir_take_closure_application" || hasPrefix s "fir_cmatch_") = true
          · rcases Bool.or_eq_true _ _ |>.mp h6 with ha | hb
            · have hEq := beq_iff_eq.mp ha; subst hEq; exact hSelf (by decide +kernel)
            · exact hasPrefix_trans_fir _ s (by decide +kernel) hb
          simp only [h6] at h
          by_cases h7 : hasPrefix s "fir_alloc_ctor_" = true
          · exact hasPrefix_trans_fir _ s (by decide +kernel) h7
          simp only [h7] at h
          by_cases h8 : hasPrefix s "fir_nat_literal_" = true
          · exact hasPrefix_trans_fir _ s (by decide +kernel) h8
          simp only [h8] at h
          by_cases h9 : hasPrefix s "fir_alloc_closure_" = true
          · exact hasPrefix_trans_fir _ s (by decide +kernel) h9
          simp only [h9] at h
          by_cases h10 : hasPrefix s "fir_setter_" = true
          · exact hasPrefix_trans_fir _ s (by decide +kernel) h10
          simp only [h10] at h
          by_cases h11 : (s == "fir_inc_once" || hasPrefix s "fir_inc_") = true
          · rcases Bool.or_eq_true _ _ |>.mp h11 with ha | hb
            · have hEq := beq_iff_eq.mp ha; subst hEq; exact hSelf (by decide +kernel)
            · exact hasPrefix_trans_fir _ s (by decide +kernel) hb
          simp only [h11] at h
          by_cases h12 : (s == "fir_release_header" || s == "fir_dec_once" || hasPrefix s "fir_release_") = true
          · simp only [Bool.or_eq_true, beq_iff_eq] at h12
            rcases h12 with (rfl | rfl) | hc
            · exact hSelf (by decide +kernel)
            · exact hSelf (by decide +kernel)
            · exact hasPrefix_trans_fir _ s (by decide +kernel) hc
          simp only [h12] at h
          by_cases h13 : hasPrefix s "fir_set_tag_" = true
          · exact hasPrefix_trans_fir _ s (by decide +kernel) h13
          simp only [h13] at h
          by_cases h14 : (s == "fir_mark_persistent" || hasPrefix s "fir_cache_set_") = true
          · rcases Bool.or_eq_true _ _ |>.mp h14 with ha | hb
            · have hEq := beq_iff_eq.mp ha; subst hEq; exact hSelf (by decide +kernel)
            · exact hasPrefix_trans_fir _ s (by decide +kernel) hb
          simp only [h14] at h
          by_cases h15 : [ResidentScalarBox.boxUInt8Name, ResidentScalarBox.boxUInt16Name,
              ResidentScalarBox.boxUInt16TaggedName, ResidentScalarBox.boxUInt32Name,
              ResidentScalarBox.boxUInt64Name, ResidentScalarBox.boxUInt64ObjectName,
              ResidentScalarBox.boxUSizeName, ResidentScalarBox.unboxUInt8Name,
              ResidentScalarBox.unboxUInt16Name, ResidentScalarBox.unboxUInt32Name,
              ResidentScalarBox.unboxUInt64Name, ResidentScalarBox.unboxUSizeName].contains (Name.str .anonymous s) = true
          · exact hSelf (List.all_eq_true.mp list_all_simple_fir.2.1 _ (List.contains_iff_mem.mp h15))
          simp only [h15] at h
          by_cases h16 : lcRnumHelperNamesLit.contains (Name.str .anonymous s) = true
          · exact hSelf (List.all_eq_true.mp list_all_simple_fir.2.2.1 _ (List.contains_iff_mem.mp h16))
          simp only [h16] at h
          by_cases h17 : lcRbnHelperNamesLit.contains (Name.str .anonymous s) = true
          · exact hSelf (List.all_eq_true.mp list_all_simple_fir.2.2.2.1 _ (List.contains_iff_mem.mp h17))
          simp only [h17] at h
          by_cases h18 : [ResidentFloat.float32BoxName, ResidentFloat.float32UnboxName,
              ResidentFloat.boxName, ResidentFloat.unboxName].contains (Name.str .anonymous s) = true
          · exact hSelf (List.all_eq_true.mp list_all_simple_fir.2.2.2.2 _ (List.contains_iff_mem.mp h18))
          simp only [h18] at h
          by_cases h19 : hasPrefix s "fir_string_literal_" = true
          · exact hasPrefix_trans_fir _ s (by decide +kernel) h19
          simp only [h19, Bool.false_eq_true, ↓reduceIte] at h; omega

theorem simple_name_toString_cases (s : String) :
    (Name.str .anonymous s).toString = s ∨ (Name.str .anonymous s).toString = nameEscape s := by
  unfold Name.toString Name.toStringWithToken
  simp only [Name.toStringWithSep, nameMaybeEscape]
  split
  · unfold Name.escapePart
    split
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · exact Or.inr rfl
    · exact Or.inr rfl
  · exact Or.inl rfl

theorem coreFamilyOfName_binaryName (n : Name) :
    coreFamilyOfName (binaryName n) = 0 := by
  cases hF : coreFamilyOfName (binaryName n) with
  | zero => rfl
  | succ k =>
      exfalso
      obtain ⟨suf, hEq⟩ := coreFamilyOfName_pos_eq_fir (binaryName n) (by omega)
      exact lcSimpleFirNeBinary n suf hEq

theorem coreFamilyOfName_evaluateName (n : Name) (hNoM : n.hasMacroScopes = false) :
    coreFamilyOfName (CachedExport.evaluateName n) = 0 := by
  cases hF : coreFamilyOfName (CachedExport.evaluateName n) with
  | zero => rfl
  | succ k =>
      exfalso
      obtain ⟨suf, hEq⟩ := coreFamilyOfName_pos_eq_fir (CachedExport.evaluateName n) (by omega)
      have hEv : CachedExport.evaluateName n = Name.str n "_fir_evaluate" := by
        unfold CachedExport.evaluateName
        change Name.append n (Name.str .anonymous "_fir_evaluate") = Name.str n "_fir_evaluate"
        rw [Name.append]
        have hM2 : (Name.str .anonymous "_fir_evaluate").hasMacroScopes = false := by decide
        simp only [hNoM, hM2]
        unfold Name.appendCore
        rfl
      rw [hEv] at hEq
      injection hEq with _ hS
      have h1 := congrArg String.toList hS
      simp [String.toList_append] at h1

theorem coreFamilyOfName_num (p : Name) (k : Nat) :
    coreFamilyOfName (.num p k) = 0 := rfl

theorem coreFamilyOfName_panicReport :
    coreFamilyOfName ResidentPanicReport.appendName = 0 ∧
    coreFamilyOfName ResidentPanicReport.resetName = 0 ∧
    coreFamilyOfName ResidentPanicReport.appendBoundsName = 0 := by
  decide +kernel

theorem coreFamilyOfName_rewriteProbe :
    coreFamilyOfName rlRewriteProbeName = 0 := by decide +kernel

theorem coreFamilyOfName_ne_memory {n : Name} (h : coreFamilyOfName n > 0) :
    n.toString ≠ "memory" := by
  obtain ⟨suf, rfl⟩ := coreFamilyOfName_pos_eq_fir n h
  intro hEq
  rcases simple_name_toString_cases ("fir_" ++ suf) with hS | hS
  · rw [Name.mkSimple, hS] at hEq
    have hL := congrArg String.toList hEq
    simp [String.toList_append] at hL
  · rw [Name.mkSimple, hS] at hEq
    have hL := congrArg String.toList hEq
    simp [nameEscape, Lean.idBeginEscape, Lean.idEndEscape] at hL

theorem coreFamilyOfName_getTag : coreFamilyOfName ResidentRuntime.getTagName = 1 := by decide +kernel
theorem coreFamilyOfName_isShared : coreFamilyOfName ResidentRuntime.isSharedName = 2 := by decide +kernel

theorem coreFamilyOfName_prefix_3_o (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_oproj_" ++ s)) = 3 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_oproj_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_oproj_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_self "fir_oproj_" s]
  rfl

theorem coreFamilyOfName_prefix_3_u (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_uproj_" ++ s)) = 3 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_uproj_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_uproj_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_uproj_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_self "fir_uproj_" s]
  rfl

theorem coreFamilyOfName_prefix_3_s (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_sproj_" ++ s)) = 3 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_sproj_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_sproj_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_sproj_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_sproj_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_self "fir_sproj_" s]
  rfl

theorem coreFamilyOfName_readProj (op : RuntimeOp) (nm : Name)
    (h : ResidentRuntime.readProjectionName? op = some nm) :
    coreFamilyOfName nm = 3 := by
  unfold ResidentRuntime.readProjectionName? at h
  cases op with
  | objectProj idx res =>
      dsimp only [RuntimeOp.constructorAccess] at h
      cases hS : rrObjProjSuffix? res with
      | none => simp [hS] at h
      | some suf =>
          simp only [hS, Option.map_some, Option.some.injEq] at h; subst h
          exact coreFamilyOfName_prefix_3_o (toString idx ++ "_" ++ suf)
  | usizeProj idx =>
      simp only [RuntimeOp.constructorAccess, Option.some.injEq] at h; subst h
      exact coreFamilyOfName_prefix_3_u (toString idx)
  | scalarProj w b res =>
      dsimp only [RuntimeOp.constructorAccess] at h
      cases hS : rrScalarProjSuffix? res with
      | none => simp [hS] at h
      | some suf =>
          simp only [hS, Option.map_some, Option.some.injEq] at h; subst h
          unfold ResidentRuntime.scalarReadName
          have hStr : (toString "fir_sproj_" ++ toString suf ++ toString "_" ++ toString w ++ toString "_" ++ toString b) =
              "fir_sproj_" ++ (suf ++ "_" ++ toString w ++ "_" ++ toString b) := by
            simp [toString, String.append_assoc]
          rw [hStr]
          exact coreFamilyOfName_prefix_3_s _
  | _ => cases h

theorem coreFamilyOfName_allocator (nm : Name)
    (h : nm ∈ ResidentAllocator.installedFunctionNames.toList) :
    coreFamilyOfName nm = 4 := by
  have hAll : (ResidentAllocator.installedFunctionNames.toList.all fun x => coreFamilyOfName x == 4) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hAll nm h)

theorem coreFamilyOfName_prefix_5 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_cproj_" ++ s)) = 5 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_cproj_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_cproj_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_cproj_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cproj_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cproj_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_cproj_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_self "fir_cproj_" s]
  rfl

theorem coreFamilyOfName_closureProj (op : RuntimeOp) (nm : Name)
    (h : ResidentRuntime.closureProjectionName? op = some nm) :
    coreFamilyOfName nm = 5 := by
  unfold ResidentRuntime.closureProjectionName? ResidentRuntime.closureProjectionCoordinate? at h
  cases op with
  | closureProj _ _ _ idx res =>
      cases hS : rrClosureProjSuffix? res with
      | none => simp [hS, Bind.bind, Option.bind] at h
      | some suf =>
          simp only [hS, Option.isSome_some, ↓reduceIte, Bind.bind, Option.bind,
            pure, Option.some.injEq] at h
          subst h
          exact coreFamilyOfName_prefix_5 (toString idx ++ "_" ++ suf)
  | _ => simp [Bind.bind, Option.bind] at h

theorem coreFamilyOfName_takeClosureApp :
    coreFamilyOfName rrTakeClosureAppName = 6 := by decide +kernel

theorem coreFamilyOfName_prefix_6 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_cmatch_" ++ s)) = 6 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_cmatch_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_cmatch_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_cmatch_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cmatch_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cmatch_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_cmatch_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_cmatch_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_append_self "fir_cmatch_" s]
  simp

theorem coreFamilyOfName_closureMatch (d : Array Name) (op : RuntimeOp) (nm : Name)
    (h : ResidentRuntime.closureMatchName? d op = some nm) :
    coreFamilyOfName nm = 6 := by
  unfold ResidentRuntime.closureMatchName? at h
  cases hC : ResidentRuntime.closureMatchCoordinate? d op with
  | none => rw [hC] at h; cases h
  | some c =>
      rw [hC] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact coreFamilyOfName_prefix_6 (toString c.1 ++ "_" ++ toString c.2.1 ++ "_" ++ toString c.2.2)

theorem coreFamilyOfName_prefix_7 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_alloc_ctor_" ++ s)) = 7 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_alloc_ctor_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_alloc_ctor_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_ctor_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_ctor_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_ctor_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_alloc_ctor_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_ctor_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_alloc_ctor_" s "fir_take_closure_application" (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_ctor_" "fir_cmatch_" s (by decide +kernel),
      hasPrefix_append_self "fir_alloc_ctor_" s]
  rfl

theorem coreFamilyOfName_ctor (ord : Nat) :
    coreFamilyOfName (ResidentConstructor.constructorName ord) = 7 :=
  coreFamilyOfName_prefix_7 (toString ord)

theorem coreFamilyOfName_prefix_8 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_nat_literal_" ++ s)) = 8 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_nat_literal_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_nat_literal_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_nat_literal_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_nat_literal_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_nat_literal_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_nat_literal_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_nat_literal_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_nat_literal_" s "fir_take_closure_application" (by decide +kernel),
      hasPrefix_append_ne "fir_nat_literal_" "fir_cmatch_" s (by decide +kernel),
      hasPrefix_append_ne "fir_nat_literal_" "fir_alloc_ctor_" s (by decide +kernel),
      hasPrefix_append_self "fir_nat_literal_" s]
  rfl

theorem coreFamilyOfName_natLit (ord : Nat) :
    coreFamilyOfName (ResidentLiteral.naturalName ord) = 8 :=
  coreFamilyOfName_prefix_8 (toString ord)

theorem coreFamilyOfName_prefix_9 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_alloc_closure_" ++ s)) = 9 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_alloc_closure_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_alloc_closure_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_closure_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_closure_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_closure_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_alloc_closure_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_closure_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_alloc_closure_" s "fir_take_closure_application" (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_closure_" "fir_cmatch_" s (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_closure_" "fir_alloc_ctor_" s (by decide +kernel),
      hasPrefix_append_ne "fir_alloc_closure_" "fir_nat_literal_" s (by decide +kernel),
      hasPrefix_append_self "fir_alloc_closure_" s]
  rfl

theorem coreFamilyOfName_pap (ord : Nat) :
    coreFamilyOfName (ResidentClosureAllocation.partialApplicationName ord) = 9 :=
  coreFamilyOfName_prefix_9 (toString ord)

theorem coreFamilyOfName_prefix_10 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_setter_" ++ s)) = 10 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_setter_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_setter_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_setter_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_setter_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_setter_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_setter_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_setter_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_setter_" s "fir_take_closure_application" (by decide +kernel),
      hasPrefix_append_ne "fir_setter_" "fir_cmatch_" s (by decide +kernel),
      hasPrefix_append_ne "fir_setter_" "fir_alloc_ctor_" s (by decide +kernel),
      hasPrefix_append_ne "fir_setter_" "fir_nat_literal_" s (by decide +kernel),
      hasPrefix_append_ne "fir_setter_" "fir_alloc_closure_" s (by decide +kernel),
      hasPrefix_append_self "fir_setter_" s]
  rfl

theorem coreFamilyOfName_setter (ord : Nat) :
    coreFamilyOfName (ResidentMutation.setterName ord) = 10 :=
  coreFamilyOfName_prefix_10 (toString ord)

theorem coreFamilyOfName_incOnce :
    coreFamilyOfName ResidentReferenceCount.incrementOnceName = 11 := by decide +kernel

theorem coreFamilyOfName_prefix_11 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_inc_" ++ s)) = 11 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_inc_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_inc_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_inc_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_inc_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_inc_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_inc_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_inc_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_inc_" s "fir_take_closure_application" (by decide +kernel),
      hasPrefix_append_ne "fir_inc_" "fir_cmatch_" s (by decide +kernel),
      hasPrefix_append_ne "fir_inc_" "fir_alloc_ctor_" s (by decide +kernel),
      hasPrefix_append_ne "fir_inc_" "fir_nat_literal_" s (by decide +kernel),
      hasPrefix_append_ne "fir_inc_" "fir_alloc_closure_" s (by decide +kernel),
      hasPrefix_append_ne "fir_inc_" "fir_setter_" s (by decide +kernel),
      hasPrefix_append_self "fir_inc_" s]
  simp

theorem coreFamilyOfName_inc (ord : Nat) :
    coreFamilyOfName (ResidentReferenceCount.incrementName ord) = 11 :=
  coreFamilyOfName_prefix_11 (toString ord)

theorem coreFamilyOfName_relHdr :
    coreFamilyOfName ResidentRelease.releaseHeaderName = 12 := by decide +kernel

theorem coreFamilyOfName_decOnce :
    coreFamilyOfName ResidentRelease.decrementOnceName = 12 := by decide +kernel

theorem coreFamilyOfName_prefix_12 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_release_" ++ s)) = 12 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_release_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_release_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_release_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_release_" s "fir_take_closure_application" (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_cmatch_" s (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_alloc_ctor_" s (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_nat_literal_" s (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_alloc_closure_" s (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_setter_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_release_" s "fir_inc_once" (by decide +kernel),
      hasPrefix_append_ne "fir_release_" "fir_inc_" s (by decide +kernel),
      hasPrefix_append_self "fir_release_" s]
  simp

theorem coreFamilyOfName_release (ord : Nat) :
    coreFamilyOfName (ResidentRelease.releaseName ord) = 12 :=
  coreFamilyOfName_prefix_12 (toString ord)

theorem coreFamilyOfName_prefix_13 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_set_tag_" ++ s)) = 13 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_set_tag_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_set_tag_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_set_tag_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_set_tag_" s "fir_take_closure_application" (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_cmatch_" s (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_alloc_ctor_" s (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_nat_literal_" s (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_alloc_closure_" s (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_setter_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_set_tag_" s "fir_inc_once" (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_inc_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_set_tag_" s "fir_release_header" (by decide +kernel),
      hasPrefix_eq_str_false "fir_set_tag_" s "fir_dec_once" (by decide +kernel),
      hasPrefix_append_ne "fir_set_tag_" "fir_release_" s (by decide +kernel),
      hasPrefix_append_self "fir_set_tag_" s]
  rfl

theorem coreFamilyOfName_tagSetter (ord : Nat) :
    coreFamilyOfName (ResidentMutation.tagSetterName ord) = 13 :=
  coreFamilyOfName_prefix_13 (toString ord)

theorem coreFamilyOfName_markPersistent :
    coreFamilyOfName rcaMarkPersistentName = 14 := by decide +kernel

theorem coreFamilyOfName_prefix_14 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_cache_set_" ++ s)) = 14 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_cache_set_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_cache_set_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_cache_set_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_cache_set_" s "fir_take_closure_application" (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_cmatch_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_alloc_ctor_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_nat_literal_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_alloc_closure_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_setter_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_cache_set_" s "fir_inc_once" (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_inc_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_cache_set_" s "fir_release_header" (by decide +kernel),
      hasPrefix_eq_str_false "fir_cache_set_" s "fir_dec_once" (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_release_" s (by decide +kernel),
      hasPrefix_append_ne "fir_cache_set_" "fir_set_tag_" s (by decide +kernel),
      hasPrefix_append_self "fir_cache_set_" s]
  simp

theorem coreFamilyOfName_cacheSet (ord : Nat) :
    coreFamilyOfName (ResidentCache.cacheSetName ord) = 14 :=
  coreFamilyOfName_prefix_14 (toString ord)

theorem coreFamilyOfName_scalarBox (op : RuntimeOp) (nm : Name)
    (h : rsbRuntimeName? op = some nm) : coreFamilyOfName nm = 15 := by
  unfold rsbRuntimeName? at h
  cases op with
  | box s r =>
      cases s <;> cases r <;> simp at h <;> subst h <;> decide +kernel
  | unbox s =>
      cases s <;> simp at h <;> subst h <;> decide +kernel
  | _ => cases h

theorem coreFamilyOfName_numeric (nm : Name)
    (h : nm ∈ ResidentNumeric.helperNames.toList) : coreFamilyOfName nm = 16 := by
  rw [lcRnumHelperNamesEqLit] at h
  have hAll : (lcRnumHelperNamesLit.all fun x => coreFamilyOfName x == 16) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hAll nm h)

theorem coreFamilyOfName_bigNumeric (nm : Name)
    (h : nm ∈ ResidentBigNumeric.helperNames.toList) : coreFamilyOfName nm = 17 := by
  rw [lcRbnHelperNamesEqLit] at h
  have hAll : (lcRbnHelperNamesLit.all fun x => coreFamilyOfName x == 17) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hAll nm h)

theorem coreFamilyOfName_floatBoxUnbox (op : RuntimeOp) (nm : Name)
    (h : rfRuntimeName? op = some nm) (hNotSp : ∀ w b k, op ≠ .scalarProj w b k) :
    coreFamilyOfName nm = 18 := by
  unfold rfRuntimeName? at h
  cases op with
  | box s r =>
      cases s <;> cases r <;> simp at h <;> subst h <;> decide +kernel
  | unbox s =>
      cases s <;> simp at h <;> subst h <;> decide +kernel
  | scalarProj w b k => exact absurd rfl (hNotSp w b k)
  | _ => cases h

theorem coreFamilyOfName_prefix_19 (s : String) :
    coreFamilyOfName (Name.mkSimple ("fir_string_literal_" ++ s)) = 19 := by
  unfold coreFamilyOfName Name.mkSimple; dsimp only
  rw [hasPrefix_eq_str_false "fir_string_literal_" s "fir_getTag" (by decide +kernel),
      hasPrefix_eq_str_false "fir_string_literal_" s "fir_isShared" (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_oproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_uproj_" s (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_sproj_" s (by decide +kernel),
      hasPrefix_not_in_array "fir_string_literal_" s ResidentAllocator.installedFunctionNames (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_cproj_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_string_literal_" s "fir_take_closure_application" (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_cmatch_" s (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_alloc_ctor_" s (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_nat_literal_" s (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_alloc_closure_" s (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_setter_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_string_literal_" s "fir_inc_once" (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_inc_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_string_literal_" s "fir_release_header" (by decide +kernel),
      hasPrefix_eq_str_false "fir_string_literal_" s "fir_dec_once" (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_release_" s (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_set_tag_" s (by decide +kernel),
      hasPrefix_eq_str_false "fir_string_literal_" s "fir_mark_persistent" (by decide +kernel),
      hasPrefix_append_ne "fir_string_literal_" "fir_cache_set_" s (by decide +kernel),
      hasPrefix_not_in_list "fir_string_literal_" s
        [ResidentScalarBox.boxUInt8Name, ResidentScalarBox.boxUInt16Name,
         ResidentScalarBox.boxUInt16TaggedName, ResidentScalarBox.boxUInt32Name,
         ResidentScalarBox.boxUInt64Name, ResidentScalarBox.boxUInt64ObjectName,
         ResidentScalarBox.boxUSizeName, ResidentScalarBox.unboxUInt8Name,
         ResidentScalarBox.unboxUInt16Name, ResidentScalarBox.unboxUInt32Name,
         ResidentScalarBox.unboxUInt64Name, ResidentScalarBox.unboxUSizeName] (by decide +kernel),
      hasPrefix_not_in_list "fir_string_literal_" s lcRnumHelperNamesLit (by decide +kernel),
      hasPrefix_not_in_list "fir_string_literal_" s lcRbnHelperNamesLit (by decide +kernel),
      hasPrefix_not_in_list "fir_string_literal_" s
        [ResidentFloat.float32BoxName, ResidentFloat.float32UnboxName,
         ResidentFloat.boxName, ResidentFloat.unboxName] (by decide +kernel),
      hasPrefix_append_self "fir_string_literal_" s]
  rfl

theorem coreFamilyOfName_strLit (ord : Nat) :
    coreFamilyOfName (ResidentLiteral.stringName ord) = 19 :=
  coreFamilyOfName_prefix_19 (toString ord)

/-- Ordinal invariance for `ResidentConstructor.constructorFunction`, `ResidentLiteral.literalFunction`,
and `ResidentMutation.setterFunction`: if ordinal `0` succeeds, every ordinal succeeds with the
same signature and `name` given by the ordinal name builder. -/
theorem constructorFunction_ordinal_inv (ord : Nat) (op : RuntimeOp)
    (h0 : (ResidentConstructor.constructorFunction 0 op).isOk = true) :
    ∃ f, ResidentConstructor.constructorFunction ord op = .ok f ∧
      f.name = ResidentConstructor.constructorName ord ∧ f.signature = op.signature := by
  cases h : ResidentConstructor.constructorFunction 0 op with
  | error _ => rw [h] at h0; cases h0
  | ok f0 =>
      unfold ResidentConstructor.constructorFunction at h ⊢
      cases op with
      | allocCtor info fields result =>
          cases hWf : (RuntimeOp.allocCtor info fields result).abiWellFormed with
          | false => simp [hWf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
          | true =>
              simp only [hWf, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
              have hParamSnd : (fields.mapIdx fun index kind => (rctorFieldId index, kind)).map (·.snd) = fields := by
                apply Array.ext (by simp)
                intro i h1 h2; simp
              by_cases hImm : (decide (info.size = 0) && decide (info.usize = 0) && decide (info.ssize = 0)) = true
              · simp only [hImm] at h ⊢
                by_cases hTag : info.cidx ≤ Concrete.maxImmediatePayload
                · simp only [hTag, ↓reduceIte] at h ⊢
                  cases hE : rctorCheckedWord "immediate constructor tag" (info.cidx * 2 + 1) with
                  | error _ => rw [hE] at h; cases h
                  | ok enc =>
                      refine ⟨_, rfl, rfl, ?_⟩
                      simp [Function.signature, RuntimeOp.signature, hParamSnd]
                · simp [hTag, throw, throwThe, MonadExceptOf.throw] at h
              · simp only [hImm] at h ⊢
                cases h1 : rctorCheckedWord "constructor allocation bytes"
                    (Concrete.ConstructorLayout.ofInfo info).allocationBytes with
                | error _ => rw [h1] at h; cases h
                | ok ab =>
                    rw [h1] at h; dsimp only at h ⊢
                    cases h2 : rctorCheckedWord "constructor tag" info.cidx with
                    | error _ => rw [h2] at h; cases h
                    | ok _ =>
                        rw [h2] at h; dsimp only at h ⊢
                        cases h3 : rctorCheckedWord "constructor object-field count" info.size with
                        | error _ => rw [h3] at h; cases h
                        | ok _ =>
                            rw [h3] at h; dsimp only at h ⊢
                            cases h4 : rctorCheckedWord "constructor usize-field count" info.usize with
                            | error _ => rw [h4] at h; cases h
                            | ok _ =>
                                rw [h4] at h; dsimp only at h ⊢
                                cases h5 : rctorCheckedWord "constructor scalar byte count" info.ssize with
                                | error _ => rw [h5] at h; cases h
                                | ok _ =>
                                    refine ⟨_, rfl, rfl, ?_⟩
                                    simp [Function.signature, RuntimeOp.signature, hParamSnd]
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at h

theorem literalFunction_ordinal_inv (ord : Nat) (op : RuntimeOp)
    (h0 : (ResidentLiteral.literalFunction 0 op).isOk = true) :
    ∃ f, ResidentLiteral.literalFunction ord op = .ok f ∧
      f.name = rlitOpName ord op ∧ f.signature = op.signature := by
  cases h : ResidentLiteral.literalFunction 0 op with
  | error _ => rw [h] at h0; cases h0
  | ok f0 =>
      unfold ResidentLiteral.literalFunction at h ⊢
      cases hWf : op.abiWellFormed with
      | false => simp [hWf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
          simp only [hWf, ↓reduceIte] at h ⊢
          cases op with
          | literal lit result =>
              cases lit with
              | nat val =>
                  unfold rlitNaturalFn at h ⊢
                  cases hNat : ResidentLiteral.isNaturalLiteral (.literal (.nat val) result) with
                  | false => simp [hNat, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
                  | true =>
                      simp only [hNat, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
                      by_cases hImm : val ≤ Concrete.maxImmediatePayload
                      · simp only [hImm] at h ⊢
                        cases hW : rlitCheckedWord "immediate natural literal" (val * 2 + 1) with
                        | error _ => rw [hW] at h; cases h
                        | ok enc =>
                            exact ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature]⟩
                      · simp only [hImm] at h ⊢
                        cases hW1 : rlitCheckedWord "natural literal limb count" (Concrete.naturalLimbs val).length with
                        | error _ => rw [hW1] at h; cases h
                        | ok lc =>
                            rw [hW1] at h; dsimp only at h ⊢
                            cases hW2 : rlitCheckedWord "natural allocation bytes"
                                (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs val).length)) with
                            | error _ => rw [hW2] at h; cases h
                            | ok ab =>
                                exact ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature]⟩
              | str val =>
                  unfold rlitStringFn at h ⊢
                  cases hRes : (result == .object || result == .tobject) with
                  | false => simp [hRes, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
                  | true =>
                      simp only [hRes, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
                      cases hW1 : rlitCheckedByteCount val.toUTF8.data.toList.length with
                      | error _ => rw [hW1] at h; cases h
                      | ok bc =>
                          rw [hW1] at h; dsimp only at h ⊢
                          cases hW2 : rlitCheckedWord "string allocation bytes"
                              (Concrete.align8 (Concrete.headerBytes + val.toUTF8.data.toList.length)) with
                          | error _ => rw [hW2] at h; cases h
                          | ok ab =>
                              exact ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature]⟩
              | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at h

theorem setterFunction_ordinal_inv (ord : Nat) (op : RuntimeOp)
    (h0 : (ResidentMutation.setterFunction 0 op).isOk = true) :
    ∃ f, ResidentMutation.setterFunction ord op = .ok f ∧
      f.name = ResidentMutation.setterName ord ∧ f.signature = op.signature := by
  cases h : ResidentMutation.setterFunction 0 op with
  | error _ => rw [h] at h0; cases h0
  | ok f0 =>
      unfold ResidentMutation.setterFunction at h ⊢
      cases hWf : op.abiWellFormed with
      | false => simp [hWf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
          simp only [hWf, ↓reduceIte] at h ⊢
          cases op with
          | objectSet idx field =>
              dsimp only [RuntimeOp.constructorAccess] at h ⊢
              unfold rmutObjectSetFn at h ⊢
              simp only [Bind.bind, Except.bind, pure, Except.pure] at h ⊢
              cases h1 : rmutCheckedOffset (ConstructorField.slotOffset idx) with
              | error _ => rw [h1] at h; cases h
              | ok off =>
                  rw [h1] at h; dsimp only at h ⊢
                  cases h2 : rmutCheckedOffset idx with
                  | error _ => rw [h2] at h; cases h
                  | ok idxW =>
                      exact ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature]⟩
          | usizeSet idx =>
              dsimp only [RuntimeOp.constructorAccess] at h ⊢
              unfold rmutUsizeSetFn at h ⊢
              simp only [Bind.bind, Except.bind, pure, Except.pure] at h ⊢
              cases h1 : rmutCheckedOffset (ConstructorField.slotOffset idx) with
              | error _ => rw [h1] at h; cases h
              | ok off =>
                  rw [h1] at h; dsimp only at h ⊢
                  cases h2 : rmutCheckedOffset idx with
                  | error _ => rw [h2] at h; cases h
                  | ok idxW =>
                      exact ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature]⟩
          | scalarSet w b field =>
              dsimp only [RuntimeOp.constructorAccess] at h ⊢
              unfold rmutScalarSetFn at h ⊢
              cases hB : rmutScalarBytes field with
              | none => simp [hB, throw, throwThe, MonadExceptOf.throw] at h
              | some sb =>
                  simp only [hB, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
                  cases h1 : rmutCheckedOffset (ConstructorField.scalarOffset w b) with
                  | error _ => rw [h1] at h; cases h
                  | ok off =>
                      rw [h1] at h; dsimp only at h ⊢
                      cases h2 : rmutCheckedOffset w with
                      | error _ => rw [h2] at h; cases h
                      | ok ww =>
                          rw [h2] at h; dsimp only at h ⊢
                          cases h3 : rmutCheckedOffset (b + sb) with
                          | error _ => rw [h3] at h; cases h
                          | ok rw_ =>
                              rw [h3] at h; dsimp only at h ⊢
                              cases hSt : rmutScalarStore field off with
                              | error _ => rw [hSt] at h; cases h
                              | ok st =>
                                  exact ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature]⟩
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at h

end Fir.Compiler.LinkCoverageGeneral
