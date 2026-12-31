import Fir.Compiler.LinkCoverage.Helpers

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
  | .inc amount _ =>
      amount < UInt32.size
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

/-- Module-level linkability predicate for core runtime operations under
`ResidentLinker.closedApplicationAvailablePolicy`. -/
def CoreLinkableModule (m : Fir.Wasm.Module) : Prop :=
  (∀ op ∈ m.runtimeOperations, CoreLinkableRuntimeOp op) ∧
  m.closureDispatch.size < UInt32.size ∧
  m.closureDescriptors.size < UInt32.size ∧
  (∀ d ∈ m.closureDescriptors, d.size < UInt32.size)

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

/-- Universal validation lifting under ANY structural runtime-call-to-declaration map
`f : Instruction → Instruction`: if every `.call (.runtime op)` is either kept or
replaced by `.call (.declaration nm)` with matching signature, `validateFunctionWithIndex`
is preserved! -/
abbrev IsRuntimeCallMap (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction) : Prop :=
  ∀ (i : Instruction),
    match i with
    | .call (.runtime op) =>
        match lookup op with
        | some nm => f i = .call (.declaration nm)
        | none => f i = .call (.runtime op)
    | .block l b => f i = .block l (b.map f)
    | .loop l b => f i = .loop l (b.map f)
    | .ifElse t e => f i = .ifElse (t.map f) (e.map f)
    | _ => f i = i

theorem instruction_mapCalls_isRuntimeCallMap (lookup : RuntimeOp → Option Name) :
    IsRuntimeCallMap lookup (Instruction.mapCalls id lookup) := fun i => by
  cases i with
  | call t => cases t with
      | declaration _ => simp [Instruction.mapCalls]
      | runtime op => cases h : lookup op <;> simp [Instruction.mapCalls, h]
  | _ => simp [Instruction.mapCalls]

theorem collectLabels_map_runtimeCallMap (lookup : RuntimeOp → Option Name)
    (f : Instruction → Instruction) (hf : IsRuntimeCallMap lookup f) (xs : List Instruction) :
    collectLabels (xs.map f) = collectLabels xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons i rest =>
          simp only [List.map_cons, collectLabels_eq_flatMap, List.flatMap_cons]
          congr 1
          · have hi := hf i
            cases i with
            | call t =>
                cases t with
                | declaration _ => rw [hi]
                | runtime op =>
                    cases hL : lookup op <;> simp only [hL] at hi <;> rw [hi] <;> simp [collectLabelsInstruction]
            | block l b =>
                rw [hi]; simp only [collectLabelsInstruction]; congr 1
                exact ih (sizeOf b) (by simp +arith) b rfl
            | loop l b =>
                rw [hi]; simp only [collectLabelsInstruction]; congr 1
                exact ih (sizeOf b) (by simp +arith) b rfl
            | ifElse t e =>
                rw [hi]; simp only [collectLabelsInstruction]; congr 1
                · exact ih (sizeOf t) (by simp +arith) t rfl
                · exact ih (sizeOf e) (by simp +arith) e rfl
            | _ => rw [hi]
          · rw [← collectLabels_eq_flatMap, ← collectLabels_eq_flatMap]
            exact ih (sizeOf rest) (by simp +arith) rest rfl

theorem noCacheGlobal_map_runtimeCallMap (lookup : RuntimeOp → Option Name)
    (f : Instruction → Instruction) (hf : IsRuntimeCallMap lookup f) (c : Nat) (xs : List Instruction)
    (h : NoCacheGlobalAccessInInstrs c xs) : NoCacheGlobalAccessInInstrs c (xs.map f) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => trivial
      | cons i rest =>
          rw [List.map_cons]
          have hi := hf i
          unfold NoCacheGlobalAccessInInstrs at h ⊢
          have hRest := ih (sizeOf rest) (by simp +arith) rest h.2 rfl
          cases i with
          | call t =>
              cases t with
              | declaration _ => rw [hi]; exact ⟨trivial, hRest⟩
              | runtime op => cases hL : lookup op <;> simp only [hL] at hi <;> rw [hi] <;> exact ⟨trivial, hRest⟩
          | block l b =>
              rw [hi]; exact ⟨ih (sizeOf b) (by simp +arith) b h.1 rfl, hRest⟩
          | loop l b =>
              rw [hi]; exact ⟨ih (sizeOf b) (by simp +arith) b h.1 rfl, hRest⟩
          | ifElse t e =>
              rw [hi]; exact ⟨⟨ih (sizeOf t) (by simp +arith) t h.1.1 rfl,
                ih (sizeOf e) (by simp +arith) e h.1.2 rfl⟩, hRest⟩
          | globalGet _ _ => rw [hi]; exact ⟨h.1, hRest⟩
          | globalSet _ _ => rw [hi]; exact ⟨h.1, hRest⟩
          | _ => rw [hi]; exact ⟨trivial, hRest⟩

theorem noRuntimeOp_map_runtimeCallMap_id (lookup : RuntimeOp → Option Name)
    (f : Instruction → Instruction) (hf : IsRuntimeCallMap lookup f) (xs : List Instruction)
    (h : ∀ x ∈ xs, NoRuntimeOpInstr x) : xs.map f = xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons i rest =>
          rw [List.map_cons, ih (sizeOf rest) (by simp +arith) rest (fun x hx => h x (List.mem_cons_of_mem _ hx)) rfl]
          congr 1
          have hi := hf i
          have hNo := h i List.mem_cons_self
          unfold NoRuntimeOpInstr at hNo
          cases i with
          | call t =>
              cases t with
              | declaration _ => exact hi
              | runtime _ => cases hNo
          | block l b => rw [hi, ih (sizeOf b) (by simp +arith) b hNo rfl]
          | loop l b => rw [hi, ih (sizeOf b) (by simp +arith) b hNo rfl]
          | ifElse t e =>
              rw [hi, ih (sizeOf t) (by simp +arith) t hNo.1 rfl, ih (sizeOf e) (by simp +arith) e hNo.2 rfl]
          | _ => exact hi

theorem hasRuntimeOp_map_runtimeCallMap_iff (lookup : RuntimeOp → Option Name)
    (f : Instruction → Instruction) (hf : IsRuntimeCallMap lookup f) (op : RuntimeOp) (xs : List Instruction) :
    (∃ i ∈ xs.map f, HasRuntimeOpInstr op i) ↔
      lookup op = none ∧ ∃ i ∈ xs, HasRuntimeOpInstr op i := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => simp
      | cons a rest =>
          rw [List.map_cons]
          have ha := hf a
          have hRest := ih (sizeOf rest) (by simp +arith) rest rfl
          have hOne : HasRuntimeOpInstr op (f a) ↔ lookup op = none ∧ HasRuntimeOpInstr op a := by
            cases a with
            | call t =>
                cases t with
                | declaration _ => rw [ha]; simp [HasRuntimeOpInstr]
                | runtime op1 =>
                    cases hL : lookup op1 with
                    | some nm =>
                        simp only [hL] at ha; rw [ha]; simp only [HasRuntimeOpInstr, false_iff, not_and]
                        intro hN hEq; subst hEq; rw [hL] at hN; cases hN
                    | none =>
                        simp only [hL] at ha; rw [ha]; simp only [HasRuntimeOpInstr]
                        constructor
                        · intro hEq; subst hEq; exact ⟨hL, rfl⟩
                        · exact fun h => h.2
            | block l b =>
                rw [ha]; unfold HasRuntimeOpInstr
                have hB := ih (sizeOf b) (by simp +arith) b rfl
                exact ⟨fun ⟨i, hi, h⟩ => let ⟨hN, j, hj, hJ⟩ := hB.mp ⟨i, hi, h⟩; ⟨hN, j, hj, hJ⟩,
                  fun ⟨hN, j, hj, hJ⟩ => let ⟨i, hi, h⟩ := hB.mpr ⟨hN, j, hj, hJ⟩; ⟨i, hi, h⟩⟩
            | loop l b =>
                rw [ha]; unfold HasRuntimeOpInstr
                have hB := ih (sizeOf b) (by simp +arith) b rfl
                exact ⟨fun ⟨i, hi, h⟩ => let ⟨hN, j, hj, hJ⟩ := hB.mp ⟨i, hi, h⟩; ⟨hN, j, hj, hJ⟩,
                  fun ⟨hN, j, hj, hJ⟩ => let ⟨i, hi, h⟩ := hB.mpr ⟨hN, j, hj, hJ⟩; ⟨i, hi, h⟩⟩
            | ifElse t e =>
                rw [ha]; unfold HasRuntimeOpInstr
                have hT := ih (sizeOf t) (by simp +arith) t rfl
                have hE := ih (sizeOf e) (by simp +arith) e rfl
                constructor
                · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
                  · obtain ⟨hN, j, hj, hJ⟩ := hT.mp ⟨i, hi, h⟩; exact ⟨hN, Or.inl ⟨j, hj, hJ⟩⟩
                  · obtain ⟨hN, j, hj, hJ⟩ := hE.mp ⟨i, hi, h⟩; exact ⟨hN, Or.inr ⟨j, hj, hJ⟩⟩
                · rintro ⟨hN, ⟨j, hj, hJ⟩ | ⟨j, hj, hJ⟩⟩
                  · obtain ⟨i, hi, h⟩ := hT.mpr ⟨hN, j, hj, hJ⟩; exact Or.inl ⟨i, hi, h⟩
                  · obtain ⟨i, hi, h⟩ := hE.mpr ⟨hN, j, hj, hJ⟩; exact Or.inr ⟨i, hi, h⟩
            | _ => rw [ha]; simp [HasRuntimeOpInstr]
          constructor
          · rintro ⟨i, hi, hOp⟩
            rcases List.mem_cons.mp hi with rfl | hInR
            · have ⟨hN, hA⟩ := hOne.mp hOp
              exact ⟨hN, a, List.mem_cons_self, hA⟩
            · have ⟨hN, x, hx, hX⟩ := hRest.mp ⟨i, hInR, hOp⟩
              exact ⟨hN, x, List.mem_cons_of_mem _ hx, hX⟩
          · rintro ⟨hN, x, hx, hX⟩
            rcases List.mem_cons.mp hx with rfl | hInR
            · exact ⟨f x, List.mem_cons_self, hOne.mpr ⟨hN, hX⟩⟩
            · obtain ⟨y, hy, hY⟩ := hRest.mpr ⟨hN, x, hInR, hX⟩
              exact ⟨y, List.mem_cons_of_mem _ hy, hY⟩

theorem checkInstructions_runtimeCallMap
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (ctx1 ctx2 : CheckContext)
    (hName : ctx1.function.name = ctx2.function.name)
    (hRes : ctx1.function.results = ctx2.function.results)
    (hLocs : ∀ v, ctx1.localKind? v = ctx2.localKind? v)
    (hLab : ctx1.labels = ctx2.labels)
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind), ctx1.globalKinds[idx]? = some k → ctx2.globalKinds[idx]? = some k)
    (hDecl : ∀ c s, ctx1.callSignature? (.declaration c) = some s → ctx2.callSignature? (.declaration c) = some s)
    (xs : List Instruction)
    (hRtKeep : ∀ op s, (∃ i ∈ xs, HasRuntimeOpInstr op i) → lookup op = none →
      ctx1.callSignature? (.runtime op) = some s → ctx2.callSignature? (.runtime op) = some s)
    (hRtMap : ∀ op nm s, (∃ i ∈ xs, HasRuntimeOpInstr op i) → lookup op = some nm →
      ctx1.callSignature? (.runtime op) = some s → ctx2.callSignature? (.declaration nm) = some s)
    (st : Option OperandStack) (fl : Flow)
    (hOk : checkInstructions ctx1 st xs = .ok fl) :
    checkInstructions ctx2 st (xs.map f) = .ok fl := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs st fl ctx1 ctx2 with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => exact hOk
      | cons i rest =>
          rw [List.map_cons, checkInstructions_cons]
          rw [checkInstructions_cons] at hOk
          cases h1 : checkInstruction ctx1 st i with
          | error _ => simp [h1, Bind.bind, Except.bind] at hOk
          | ok f1 =>
              simp only [h1, Bind.bind, Except.bind] at hOk
              cases h2 : checkInstructions ctx1 f1.fallthrough rest with
              | error _ => simp [h2] at hOk
              | ok f2 =>
                  simp only [h2, pure, Except.pure, Except.ok.injEq] at hOk
                  have hOne : checkInstruction ctx2 st (f i) = .ok f1 := by
                    have hNormEq : ∀ (op : Instruction),
                        checkInstruction ctx2 st (normRemapInstr id op) = checkInstruction ctx2 st op := by
                      intro op
                      have hL := checkInstructions_norm_id ctx2 st [op]
                      simp only [normRemapInstrs, checkInstructions_cons, checkInstructions_nil,
                        Bind.bind, Except.bind, pure, Except.pure] at hL
                      cases hA : checkInstruction ctx2 st (normRemapInstr id op) with
                      | error e =>
                          rw [hA] at hL
                          cases hB : checkInstruction ctx2 st op with
                          | error _ => rw [hB] at hL; exact hL
                          | ok _ => rw [hB] at hL; cases hL
                      | ok fa =>
                          rw [hA] at hL
                          cases hB : checkInstruction ctx2 st op with
                          | error _ => rw [hB] at hL; cases hL
                          | ok fb =>
                              rw [hB] at hL; simp only [List.append_nil, Except.ok.injEq] at hL
                              cases fa; cases fb; simp only [Flow.mk.injEq] at hL; simp [hL]
                    have hi := hf i
                    cases i with
                    | call t =>
                        cases t with
                        | declaration c =>
                            rw [hi]
                            simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                            cases hS : ctx1.callSignature? (.declaration c) with
                            | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
                            | some sig =>
                                rw [hS] at h1; rw [hDecl c sig hS]
                                simpa [hName] using h1
                        | runtime op =>
                            cases hL : lookup op with
                            | some nm =>
                                simp only [hL] at hi; rw [hi]
                                simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                                cases hS : ctx1.callSignature? (.runtime op) with
                                | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
                                | some sig =>
                                    rw [hS] at h1
                                    rw [hRtMap op nm sig ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩ hL hS]
                                    simpa [hName] using h1
                            | none =>
                                simp only [hL] at hi; rw [hi]
                                simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                                cases hS : ctx1.callSignature? (.runtime op) with
                                | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
                                | some sig =>
                                    rw [hS] at h1
                                    rw [hRtKeep op sig ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩ hL hS]
                                    simpa [hName] using h1
                    | block l b =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hB : checkInstructions { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels } st b with
                        | error _ => rw [hB] at h1; cases h1
                        | ok bf =>
                            rw [hB] at h1
                            have hB2 := ih (sizeOf b) (by simp +arith)
                              { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels }
                              { ctx2 with labels := { fvarId := l, stack? := st } :: ctx2.labels }
                              hName hRes hLocs (by simp [hLab]) hMem hGlobs hDecl b
                              (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              st bf hB rfl
                            rw [hB2]; simpa [hName] using h1
                    | loop l b =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hB : checkInstructions { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels } st b with
                        | error _ => rw [hB] at h1; cases h1
                        | ok bf =>
                            rw [hB] at h1
                            have hB2 := ih (sizeOf b) (by simp +arith)
                              { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels }
                              { ctx2 with labels := { fvarId := l, stack? := st } :: ctx2.labels }
                              hName hRes hLocs (by simp [hLab]) hMem hGlobs hDecl b
                              (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              st bf hB rfl
                            rw [hB2]; simpa [hName] using h1
                    | ifElse t e =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hP : st.mapM (fun s => popKinds ctx1.function.name s [.uint32]) with
                        | error _ => rw [hP] at h1; cases h1
                        | ok bIn =>
                            rw [hP] at h1; dsimp only at h1
                            have hP2 : st.mapM (fun s => popKinds ctx2.function.name s [.uint32]) = .ok bIn := by
                              rw [← hName]; exact hP
                            rw [hP2]; dsimp only
                            cases ht : checkInstructions ctx1 bIn t with
                            | error _ => rw [ht] at h1; cases h1
                            | ok tf =>
                                rw [ht] at h1; dsimp only at h1
                                rw [ih (sizeOf t) (by simp +arith) ctx1 ctx2 hName hRes hLocs hLab hMem hGlobs hDecl t
                                  (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩)
                                  (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩)
                                  bIn tf ht rfl]
                                dsimp only
                                cases he : checkInstructions ctx1 bIn e with
                                | error _ => rw [he] at h1; cases h1
                                | ok ef =>
                                    rw [he] at h1; dsimp only at h1
                                    rw [ih (sizeOf e) (by simp +arith) ctx1 ctx2 hName hRes hLocs hLab hMem hGlobs hDecl e
                                      (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩)
                                      (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩)
                                      bIn ef he rfl]
                                    simpa [hName] using h1
                    | i32Const _ _ | i64Const _ _ | br _ | ret | i32Eq =>
                        rw [hi]
                        simp only [checkInstruction, CheckContext.findLabel?, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        simpa [hName, hRes, hLab] using h1
                    | localGet v | localGetObject v | localSet v =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        rw [← hLocs v]; simpa [hName] using h1
                    | globalGet idx _ | globalSet idx _ =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        cases hG : ctx1.globalKinds[idx]? with
                        | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at h1
                        | some kg => rw [hG] at h1; rw [hGlobs idx kg hG]; simpa [hName] using h1
                    | memorySize | memoryGrow =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        cases hM1 : ctx1.module.memory.isSome with
                        | false => simp [hM1, throw, throwThe, MonadExceptOf.throw] at h1
                        | true => rw [hM1] at h1; rw [hMem hM1]; simpa [hName] using h1
                    | _ =>
                        rw [hi, ← hNormEq]
                        exact checkInstruction_normRemap_num id hMem h1
                          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                          (fun _ h => by cases h) (fun _ h => by cases h)
                          (fun _ h => by cases h) (fun _ _ h => by cases h)
                          (fun _ _ h => by cases h) (fun _ h => by cases h)
                          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                          (fun _ _ h => by cases h) (fun _ h => by cases h)
                          (fun h => by cases h) (fun h => by cases h)
                          (fun h => by cases h) (fun h => by cases h)
                  rw [hOne]; dsimp only [Bind.bind, Except.bind]
                  rw [ih (sizeOf rest) (by simp +arith) ctx1 ctx2 hName hRes hLocs hLab hMem hGlobs hDecl rest
                    (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
                    (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
                    f1.fallthrough f2 h2 rfl]
                  simp [hOk, pure, Except.pure]

theorem validateFunction_runtimeCallMap
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (res1 res2 : Fir.Wasm.Module) (fn : Function)
    (hMem : res1.memory.isSome = true → res2.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind), res1.globalKinds[idx]? = some k → res2.globalKinds[idx]? = some k)
    (hDecl : ∀ c s, res1.checkIndex.callSignature? (.declaration c) = some s →
      res2.checkIndex.callSignature? (.declaration c) = some s)
    (hRtKeep : ∀ op s, (∃ i ∈ fn.body, HasRuntimeOpInstr op i) → lookup op = none →
      res1.checkIndex.callSignature? (.runtime op) = some s →
      res2.checkIndex.callSignature? (.runtime op) = some s)
    (hRtMap : ∀ op nm s, (∃ i ∈ fn.body, HasRuntimeOpInstr op i) → lookup op = some nm →
      res1.checkIndex.callSignature? (.runtime op) = some s →
      res2.checkIndex.callSignature? (.declaration nm) = some s)
    (hVal : validateFunctionWithIndex res1.checkIndex res1 fn = .ok ()) :
    validateFunctionWithIndex res2.checkIndex res2 { fn with body := fn.body.map f } = .ok () := by
  unfold validateFunctionWithIndex at hVal ⊢
  simp only [Bind.bind, Except.bind] at hVal ⊢
  cases hLD : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
  | some _ => rw [hLD] at hVal; simp [throw, throwThe, MonadExceptOf.throw] at hVal
  | none =>
      rw [hLD] at hVal; dsimp only at hVal ⊢
      rw [collectLabels_map_runtimeCallMap lookup f hf fn.body]
      cases hLab : firstDuplicateIndexed? (collectLabels fn.body).toArray with
      | some _ => simp [hLab, throw, throwThe, MonadExceptOf.throw] at hVal
      | none =>
          rw [hLab] at hVal; dsimp only at hVal ⊢
          cases hCk : checkInstructions (validationContext res1.checkIndex res1 fn) (some []) fn.body with
          | error _ => simp [hCk] at hVal
          | ok fl =>
              rw [hCk] at hVal
              have hCk2 := checkInstructions_runtimeCallMap lookup f hf
                (validationContext res1.checkIndex res1 fn)
                (validationContext res2.checkIndex res2 { fn with body := fn.body.map f })
                rfl rfl (fun _ => rfl) rfl hMem
                (fun idx k hg => by simpa [validationContext, CheckContext.globalKinds, Module.checkIndex] using hGlobs idx k hg)
                (fun c s hc => by simpa [validationContext, CheckContext.callSignature?] using hDecl c s hc)
                fn.body
                (fun op s hIn hN hc => by simpa [validationContext, CheckContext.callSignature?] using hRtKeep op s hIn hN hc)
                (fun op nm s hIn hS hc => by simpa [validationContext, CheckContext.callSignature?] using hRtMap op nm s hIn hS hc)
                (some []) fl hCk
              rw [hCk2]; exact hVal

/-! ### Part 5.3c: Collection Helpers, `Plan1State`, and `batch1` Steps -/

theorem hashSet_contains_foldl_insert [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (xs : List α) (s : Std.HashSet α) (x : α) :
    (xs.foldl (fun acc a => acc.insert a) s).contains x = (s.contains x || xs.any (· == x)) := by
  induction xs generalizing s with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, Std.HashSet.contains_insert]
      cases h1 : s.contains x <;> cases h2 : (hd == x) <;> cases h3 : tl.any (· == x) <;> simp

theorem hashMap_get?_foldl_insert [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : List (α × β)) (m : Std.HashMap α β) (k : α) :
    (xs.foldl (fun acc p => acc.insert p.1 p.2) m).get? k =
      match xs.reverse.find? (fun p => p.1 == k) with
      | some p => some p.2
      | none => m.get? k := by
  induction xs generalizing m with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.reverse_cons]
      rw [ih, List.find?_append]
      cases hR : tl.reverse.find? (fun p => p.1 == k) with
      | some p => rfl
      | none =>
          simp only [List.find?_cons, List.find?_nil, Std.HashMap.get?_insert]
          cases hEq : (hd.1 == k) <;> simp

theorem hashMap_get?_foldl_insert_consistent [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : List (α × β)) (m : Std.HashMap α β)
    (hCons : ∀ p ∈ xs, ∀ q ∈ xs, p.1 = q.1 → p.2 = q.2) :
    (∀ p ∈ xs, (xs.foldl (fun acc q => acc.insert q.1 q.2) m).get? p.1 = some p.2) ∧
    (∀ k, (∀ p ∈ xs, p.1 ≠ k) → (xs.foldl (fun acc q => acc.insert q.1 q.2) m).get? k = m.get? k) := by
  constructor
  · intro p hp
    rw [hashMap_get?_foldl_insert]
    cases hF : xs.reverse.find? (fun q => q.1 == p.1) with
    | none =>
        have hNo := List.find?_eq_none.mp hF p (List.mem_reverse.mpr hp)
        simp at hNo
    | some q =>
        have hMem : q ∈ xs := List.mem_reverse.mp (List.mem_of_find?_eq_some hF)
        have hEq : q.1 = p.1 := beq_iff_eq.mp (List.find?_some (p := fun (q : α × β) => q.1 == p.1) hF)
        exact congrArg some (hCons q hMem p hp hEq)
  · intro k hk
    rw [hashMap_get?_foldl_insert]
    have hNone : xs.reverse.find? (fun q => q.1 == k) = none := by
      rw [List.find?_eq_none]
      intro q hq hEq
      exact hk q (List.mem_reverse.mp hq) (beq_iff_eq.mp hEq)
    rw [hNone]

theorem array_contains_iff_mem [BEq α] [LawfulBEq α] (arr : Array α) (x : α) :
    arr.contains x = true ↔ x ∈ arr.toList := by
  simp only [Array.contains, ← Array.any_toList, List.any_eq_true]
  exact ⟨fun ⟨y, hy, hEq⟩ => (beq_iff_eq.mp hEq) ▸ hy, fun hx => ⟨x, hx, beq_self_eq_true _⟩⟩

theorem addUnique_mem_iff [BEq α] [LawfulBEq α] (arr : Array α) (x y : α) :
    y ∈ (Fir.Wasm.addUnique arr x).toList ↔ y ∈ arr.toList ∨ y = x := by
  unfold Fir.Wasm.addUnique
  by_cases hC : arr.contains x = true
  · simp only [hC, ↓reduceIte]
    have hx : x ∈ arr.toList := (array_contains_iff_mem arr x).mp hC
    exact ⟨Or.inl, fun h => h.elim id (fun hy => hy ▸ hx)⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]

theorem addUnique_nodup [BEq α] [LawfulBEq α] (arr : Array α) (x : α)
    (hNd : arr.toList.Nodup) : (Fir.Wasm.addUnique arr x).toList.Nodup := by
  unfold Fir.Wasm.addUnique
  by_cases hC : arr.contains x = true
  · simp only [hC, ↓reduceIte]; exact hNd
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.nodup_append]
    refine ⟨hNd, by simp, fun a ha b hb hEq => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; subst hEq
    exact hC ((array_contains_iff_mem arr a).mpr ha)

theorem foldl_addUnique_nodup_and_mem (xs : List Name) (init : Array Name)
    (hInit : firstDuplicateIndexed? init = none) :
    firstDuplicateIndexed? (xs.foldl Fir.Wasm.addUnique init) = none ∧
    ∀ e, e ∈ (xs.foldl Fir.Wasm.addUnique init).toList ↔ e ∈ init.toList ∨ e ∈ xs := by
  have hNd : init.toList.Nodup := firstDuplicateIndexed?_none_nodup _ hInit
  clear hInit
  suffices h : (xs.foldl Fir.Wasm.addUnique init).toList.Nodup ∧
      ∀ e, e ∈ (xs.foldl Fir.Wasm.addUnique init).toList ↔ e ∈ init.toList ∨ e ∈ xs from
    ⟨firstDuplicateIndexed?_none_of_nodup_poly _ h.1, h.2⟩
  induction xs generalizing init with
  | nil => exact ⟨hNd, fun e => by simp⟩
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      have h1 := ih (Fir.Wasm.addUnique init hd) (addUnique_nodup init hd hNd)
      refine ⟨h1.1, fun e => ?_⟩
      rw [h1.2 e, addUnique_mem_iff, List.mem_cons]
      exact ⟨fun h => by rcases h with (hI | rfl) | hT; exact Or.inl hI; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hT),
        fun h => by rcases h with hI | (rfl | hT); exact Or.inl (Or.inl hI); exact Or.inl (Or.inr rfl); exact Or.inr hT⟩

theorem collectRuntimeOpsFrom_eq_of_noRuntimeOp
    (ops : Array RuntimeOp) (fns : Array Function)
    (hNo : ∀ fn ∈ fns.toList, ∀ i ∈ fn.body, NoRuntimeOpInstr i) :
    Fir.Wasm.collectRuntimeOpsFrom ops fns = ops := by
  have hStep : ∀ (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ i ∈ xs, NoRuntimeOpInstr i) →
      xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st = st := by
    intro xs
    induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ sz ih =>
        subst hSz; intro st hX
        cases xs with
        | nil => rfl
        | cons i rest =>
            rw [List.foldl_cons]
            have h1 : Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st i = st := by
              have hi := hX i List.mem_cons_self
              unfold NoRuntimeOpInstr at hi
              cases i with
              | call t =>
                  cases t with
                  | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; rfl
                  | runtime _ => cases hi
              | block _ b =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  exact ih (sizeOf b) (by simp +arith) b rfl st hi
              | loop _ b =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  exact ih (sizeOf b) (by simp +arith) b rfl st hi
              | ifElse t e =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  rw [ih (sizeOf t) (by simp +arith) t rfl st hi.1]
                  exact ih (sizeOf e) (by simp +arith) e rfl st hi.2
              | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; rfl
            rw [h1]
            exact ih (sizeOf rest) (by simp +arith) rest rfl st (fun y hy => hX y (List.mem_cons_of_mem _ hy))
  unfold Fir.Wasm.collectRuntimeOpsFrom
  dsimp only
  have hGo : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ fn ∈ fs, ∀ i ∈ fn.body, NoRuntimeOpInstr i) →
      fs.foldl (fun state function => function.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro fs; induction fs with
    | nil => intro _ _; rfl
    | cons f rest ih =>
        intro st hF
        rw [List.foldl_cons, hStep f.body st (hF f List.mem_cons_self)]
        exact ih st (fun g hg => hF g (List.mem_cons_of_mem _ hg))
  rw [← Array.foldl_toList (xs := fns), hGo fns.toList _ hNo]

theorem updateRuntimeOps_of_noRuntimeOp
    (ops removed : Array RuntimeOp) (helpers : Array Function)
    (hNo : ∀ fn ∈ helpers.toList, ∀ i ∈ fn.body, NoRuntimeOpInstr i) :
    Fir.Wasm.updateRuntimeOps ops removed helpers =
      ops.filter (fun op => !removed.contains op) := by
  unfold Fir.Wasm.updateRuntimeOps
  rw [collectRuntimeOpsFrom_eq_of_noRuntimeOp _ helpers hNo]
  congr 1; funext op
  rw [← Array.foldl_toList, hashSet_contains_foldl_insert]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or]
  congr 1
  cases hC : removed.contains op with
  | true =>
      have hMem := (array_contains_iff_mem removed op).mp hC
      exact List.any_eq_true.mpr ⟨op, hMem, beq_self_eq_true _⟩
  | false =>
      cases hA : removed.toList.any (· == op) with
      | false => rfl
      | true =>
          obtain ⟨r, hr, hEq⟩ := List.any_eq_true.mp hA
          have hT : removed.contains op = true :=
            (array_contains_iff_mem removed op).mpr ((beq_iff_eq.mp hEq) ▸ hr)
          rw [hT] at hC; cases hC

theorem runtimeOps_filter_nodup (ops : Array RuntimeOp) (p : RuntimeOp → Bool)
    (hNd : ops.toList.Nodup) : (ops.filter p).toList.Nodup := by
  rw [Array.toList_filter]
  exact hNd.filter p

theorem extract_append_self_left {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp

theorem list_filter_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l <;> simp [*]

theorem forIn_array_eq_ok_of_inv {α β ε : Type}
    (xs : Array α) (init : β) (body : α → β → Except ε (ForInStep β))
    (P : List α → β → Prop)
    (hInit : P [] init)
    (hStep : ∀ (pre : List α) (x : α) (suf : List α) (s : β),
      xs.toList = pre ++ x :: suf → P pre s →
      ∃ s', body x s = .ok (.yield s') ∧ P (pre ++ [x]) s') :
    ∃ res, ForIn.forIn (m := Except ε) xs init body = .ok res ∧ P xs.toList res := by
  rw [← Array.forIn_toList]
  have hGo : ∀ (pre rest : List α) (s : β), xs.toList = pre ++ rest → P pre s →
      ∃ res, ForIn.forIn (m := Except ε) rest s body = .ok res ∧ P (pre ++ rest) res := by
    intro pre rest; induction rest generalizing pre with
    | nil => intro s _ hP; exact ⟨s, rfl, by simpa using hP⟩
    | cons x suf ih =>
        intro s hEq hP
        obtain ⟨s', hB, hP'⟩ := hStep pre x suf s hEq hP
        rw [List.forIn_cons, hB]
        simp only [Bind.bind, Except.bind]
        obtain ⟨res, hR, hPR⟩ := ih (pre ++ [x]) s' (by simpa [List.append_assoc] using hEq) hP'
        exact ⟨res, hR, by simpa [List.append_assoc] using hPR⟩
  exact hGo [] xs.toList init rfl hInit

theorem array_getElem_eq_of_eq {α : Type} {a b : Array α} (h : a = b) (i : Nat)
    (h1 : i < a.size) (h2 : i < b.size) : a[i]'h1 = b[i]'h2 := by
  subst h; rfl

theorem exists_except_forIn_bind {α β γ ε : Type}
    (xs : Array α) (init : β) (body : α → β → Except ε (ForInStep β))
    (cont : β → Except ε γ) (Q : γ → Prop)
    (P : List α → β → Prop)
    (hInit : P [] init)
    (hStep : ∀ (pre : List α) (x : α) (suf : List α) (s : β),
      xs.toList = pre ++ x :: suf → P pre s →
      ∃ s', body x s = .ok (.yield s') ∧ P (pre ++ [x]) s')
    (hCont : ∀ res, P xs.toList res → ∃ out, cont res = .ok out ∧ Q out) :
    ∃ out, Except.bind (ForIn.forIn (m := Except ε) xs init body) cont = .ok out ∧ Q out := by
  obtain ⟨res, hRes, hP⟩ := forIn_array_eq_ok_of_inv xs init body P hInit hStep
  obtain ⟨out, hOut, hQ⟩ := hCont res hP
  exact ⟨out, by rw [hRes]; exact hOut, hQ⟩

theorem rrRewriteRuntimeInstrBatch_isRuntimeCallMap (names : Std.HashMap RuntimeOp Name) :
    IsRuntimeCallMap names.get? (rrRewriteRuntimeInstrBatch names) :=
  instruction_mapCalls_isRuntimeCallMap names.get?

theorem rrInternalizeOpsUnchecked_ok
    (bindings : Array rrRuntimeBinding) (pm : Fir.Wasm.Module)
    (hOpsIn : ∀ b ∈ bindings.toList,
      match b with | rrRuntimeBindingMk op _ _ => op ∈ pm.runtimeOperations.toList)
    (hImps : ∃ ops0 : Array RuntimeOp, pm.imports = ops0.mapIdx runtimeImport)
    (hImpsEmp : bindings.isEmpty = true → pm.imports = pm.runtimeOperations.mapIdx runtimeImport)
    (hMem : pm.memory = none ∨ pm.memory = some ResidentRuntime.residentMemory)
    (hFresh : ∀ b ∈ bindings.toList,
      match b with | rrRuntimeBindingMk _ nm _ => ∀ fn ∈ pm.functions.toList, fn.name ≠ nm)
    (hConsistentFn : ∀ b1 ∈ bindings.toList, ∀ b2 ∈ bindings.toList,
      match b1, b2 with
      | rrRuntimeBindingMk _ n1 f1, rrRuntimeBindingMk _ n2 f2 => n1 = n2 → f1 = f2)
    (hConsistentNm : ∀ b1 ∈ bindings.toList, ∀ b2 ∈ bindings.toList,
      match b1, b2 with
      | rrRuntimeBindingMk o1 n1 _, rrRuntimeBindingMk o2 n2 _ => o1 = o2 → n1 = n2)
    (hFnMeta : ∀ b ∈ bindings.toList,
      match b with | rrRuntimeBindingMk _ nm fn => fn.name = nm ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i)
    (hExpNd : firstDuplicateIndexed? pm.exports = none) :
    ∃ (pm' : Fir.Wasm.Module) (added : Array Function) (names : Std.HashMap RuntimeOp Name),
      rrInternalizeOpsUnchecked bindings pm = .ok pm' ∧
      (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op nm _ => names.get? op = some nm) ∧
      (∀ op, (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op) → names.get? op = none) ∧
      pm'.functions =
        (pm.functions.map fun f => { f with body := f.body.map (rrRewriteRuntimeInstrBatch names) }) ++ added ∧
      (added.map (·.name)).toList.Nodup ∧
      (∀ af ∈ added.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => af = fn) ∧
      (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => fn ∈ added.toList) ∧
      pm'.runtimeOperations =
        pm.runtimeOperations.filter (fun op => !(bindings.map (fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0)).contains op) ∧
      pm'.imports = pm'.runtimeOperations.mapIdx runtimeImport ∧
      firstDuplicateIndexed? pm'.exports = none ∧
      (∀ e, e ∈ pm'.exports.toList ↔ e ∈ pm.exports.toList ∨
        e ∈ (bindings.map (fun b => match b with | rrRuntimeBindingMk _ nm _ => nm)).toList) ∧
      (bindings.isEmpty = true → pm' = pm) ∧
      (bindings.isEmpty = false → pm'.memory = some ResidentRuntime.residentMemory) ∧
      pm'.globals = pm.globals ∧
      pm'.initializers = pm.initializers ∧
      pm'.closureDispatch = pm.closureDispatch ∧
      pm'.closureDescriptors = pm.closureDescriptors ∧
      pm'.dataSegments = pm.dataSegments := by
  by_cases hEmp : bindings.isEmpty = true
  · have hEqE : bindings = #[] := Array.isEmpty_iff.mp hEmp
    subst hEqE
    refine ⟨pm, #[], ∅, ?_, fun _ h => by simp at h, fun _ _ => by simp, ?_, by simp,
      fun _ h => by simp at h, fun _ h => by simp at h, ?_, hImpsEmp hEmp, hExpNd, fun e => by simp,
      fun _ => rfl, (fun h => by cases h), rfl, rfl, rfl, rfl, rfl⟩
    · unfold rrInternalizeOpsUnchecked; simp [pure, Except.pure]
    · simp only [Array.append_empty]
      have hId : ∀ (xs : List Instruction), xs.map (rrRewriteRuntimeInstrBatch ∅) = xs := by
        intro xs
        induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
        | _ sz ih =>
            subst hSz; cases xs with
            | nil => rfl
            | cons i rest =>
                rw [List.map_cons, ih (sizeOf rest) (by simp +arith) rest rfl]
                congr 1
                have hi := rrRewriteRuntimeInstrBatch_isRuntimeCallMap ∅ i
                cases i with
                | call t =>
                    cases t with
                    | declaration _ => exact hi
                    | runtime op =>
                        have hN : (∅ : Std.HashMap RuntimeOp Name).get? op = none := by simp
                        simp only [hN] at hi; exact hi
                | block l b => rw [hi, ih (sizeOf b) (by simp +arith) b rfl]
                | loop l b => rw [hi, ih (sizeOf b) (by simp +arith) b rfl]
                | ifElse t e => rw [hi, ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]
                | _ => exact hi
      apply Array.ext (by simp)
      intro i h1 h2; simp only [Array.getElem_map]
      cases hFi : pm.functions[i]
      simp [hId]
    · apply Array.toList_inj.mp
      rw [Array.toList_filter]
      simpa using (list_filter_true pm.runtimeOperations.toList).symm
  · have hEmpF : bindings.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    -- Step 1: check `for binding in bindings` (availableOperations & importedDeclarations)
    let availOps := pm.runtimeOperations.foldl
      (init := Std.HashSet.emptyWithCapacity pm.runtimeOperations.size)
      fun operations operation => operations.insert operation
    let impDecls := pm.imports.foldl
      (init := Std.HashSet.emptyWithCapacity pm.imports.size)
      fun declarations import_ =>
        match import_.declaration? with
        | some name => declarations.insert name
        | none => declarations
    have hImpEmpty : ∀ nm, impDecls.contains nm = false := by
      intro nm
      have hGo : ∀ (xs : List Fir.Wasm.Import) (s : Std.HashSet Name),
          (∀ imp ∈ xs, imp.declaration? = none) → s.contains nm = false →
          (xs.foldl (fun acc imp => match imp.declaration? with | some n => acc.insert n | none => acc) s).contains nm = false := by
        intro xs; induction xs with
        | nil => intro s _ hs; exact hs
        | cons hd tl ih =>
            intro s hAll hs
            rw [List.foldl_cons, hAll hd List.mem_cons_self]
            exact ih s (fun y hy => hAll y (List.mem_cons_of_mem _ hy)) hs
      dsimp only [impDecls]; rw [← Array.foldl_toList]
      apply hGo
      · intro imp hImp; obtain ⟨ops0, hImpsEq⟩ := hImps; rw [hImpsEq] at hImp
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp
        simp [runtimeImport, Import.declaration?]
      · exact Std.HashSet.contains_emptyWithCapacity
    have hAvailIn : ∀ b ∈ bindings.toList,
        availOps.contains (match b with | rrRuntimeBindingMk op _ _ => op) = true := by
      intro b hb; rcases b with ⟨op, nm, fn⟩
      dsimp only [availOps]; rw [← Array.foldl_toList, hashSet_contains_foldl_insert]
      simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or, List.any_eq_true]
      exact ⟨op, hOpsIn _ hb, beq_self_eq_true _⟩
    -- Step 3: build `names` map
    let names := bindings.foldl
      (init := Std.HashMap.emptyWithCapacity bindings.size)
      fun names binding => names.insert (match binding with | rrRuntimeBindingMk op _ _ => op)
        (match binding with | rrRuntimeBindingMk _ nm _ => nm)
    have hNamesSpec : (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op nm _ => names.get? op = some nm) ∧
        (∀ op, (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op) → names.get? op = none) := by
      let pairs := bindings.toList.map fun b => match b with | rrRuntimeBindingMk op nm _ => (op, nm)
      have hFoldEq : names = pairs.foldl (fun acc p => acc.insert p.1 p.2) (Std.HashMap.emptyWithCapacity bindings.size) := by
        dsimp only [names, pairs]; rw [← Array.foldl_toList, List.foldl_map]
      rw [hFoldEq]
      have hC := hashMap_get?_foldl_insert_consistent pairs (Std.HashMap.emptyWithCapacity bindings.size) (by
        intro p hp q hq hEq
        obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hp
        obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hq
        rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
        exact hConsistentNm _ hb1 _ hb2 hEq)
      constructor
      · intro b hb; rcases b with ⟨op, nm, fn⟩
        exact hC.1 (op, nm) (List.mem_map.mpr ⟨rrRuntimeBindingMk op nm fn, hb, rfl⟩)
      · intro op hNot
        rw [hC.2 op (by
          intro p hp; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
          rcases b with ⟨op0, nm0, fn0⟩; exact hNot _ hb)]
        simp
    -- Step 4: rewrite functions and deduplicate/append `addedFunctions`
    let baseFns := pm.functions.map fun f => { f with body := f.body.map (rrRewriteRuntimeInstrBatch names) }
    let initByName := baseFns.foldl
      (init := Std.HashMap.emptyWithCapacity (baseFns.size + bindings.size))
      fun byName fn => byName.insert fn.name fn
    have hInitByNameFresh : ∀ b ∈ bindings.toList,
        match b with | rrRuntimeBindingMk _ nm _ => initByName.get? nm = none := by
      intro b hb; rcases b with ⟨op, nm, fn⟩; dsimp only
      let pairs := baseFns.toList.map fun f => (f.name, f)
      have hEqF : initByName = pairs.foldl (fun acc p => acc.insert p.1 p.2)
          (Std.HashMap.emptyWithCapacity (baseFns.size + bindings.size)) := by
        dsimp only [initByName, pairs]; rw [← Array.foldl_toList, List.foldl_map]
      rw [hEqF, hashMap_get?_foldl_insert]
      have hNone : pairs.reverse.find? (fun p => p.1 == nm) = none := by
        rw [List.find?_eq_none]
        intro p hp hEq
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
        rw [show baseFns.toList = pm.functions.toList.map (fun f => { f with body := f.body.map (rrRewriteRuntimeInstrBatch names) }) from Array.toList_map] at hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        exact hFresh _ hb g hg (beq_iff_eq.mp hEq)
      rw [hNone]; simp
    have hExtEmp : pm.imports.filter (·.operation?.isNone) = #[] := by
      obtain ⟨ops0, hImpsEq⟩ := hImps; rw [hImpsEq]; exact runtimeImports_filter_none _
    -- Evaluate all 3 `forIn` loops directly on `rrInternalizeOpsUnchecked` via `exists_except_forIn_bind`!
    let P2 : List rrRuntimeBinding → Array Function × Std.HashMap Name Function × Array Function → Prop :=
      fun pre st =>
        let (fns, byNm, accAdd) := st
        fns = baseFns ++ accAdd ∧
        (accAdd.map (·.name)).toList.Nodup ∧
        (∀ af ∈ accAdd.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => af = fn) ∧
        (∀ b ∈ pre, match b with | rrRuntimeBindingMk _ _ fn => fn ∈ accAdd.toList) ∧
        (∀ nm f, byNm.get? nm = some f →
          (nm ∉ (bindings.map (fun b => match b with | rrRuntimeBindingMk _ n _ => n)).toList) ∨
          (f ∈ accAdd.toList ∧ f.name = nm ∧ ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ n fn => n = nm ∧ fn = f)) ∧
        (∀ af ∈ accAdd.toList, byNm.get? af.name = some af)
    have hP2Init : P2 [] (baseFns, initByName, #[]) :=
      ⟨by simp, by simp, (fun _ h => by simp at h), (fun _ h => by cases h),
        (fun nm f hG => Or.inl (fun hIn => by
          rw [Array.toList_map] at hIn
          obtain ⟨b, hb, hNm⟩ := List.mem_map.mp hIn
          rcases b with ⟨o, n, fn⟩; dsimp only at hNm; subst hNm
          have := hInitByNameFresh _ hb; rw [this] at hG; cases hG)),
        (fun _ h => by simp at h)⟩
    have hP2Step : ∀ (body : rrRuntimeBinding → Array Function × Std.HashMap Name Function × Array Function →
          Except ResidentRuntime.LinkError (ForInStep (Array Function × Std.HashMap Name Function × Array Function))),
        (∀ b (fns : Array Function) (byNm : Std.HashMap Name Function) (accAdd : Array Function),
          match b with
          | rrRuntimeBindingMk _ nm fn =>
              (byNm.get? nm = none → body b (fns, byNm, accAdd) = Except.ok (ForInStep.yield (fns.push fn, byNm.insert nm fn, accAdd.push fn))) ∧
              (byNm.get? nm = some fn → body b (fns, byNm, accAdd) = Except.ok (ForInStep.yield (fns, byNm, accAdd)))) →
        ∀ pre b suf st, bindings.toList = pre ++ b :: suf → P2 pre st →
          ∃ s', body b st = .ok (.yield s') ∧ P2 (pre ++ [b]) s' := by
      intro body hBody pre b suf st hEq ⟨hFns, hNd, hSub, hPreIn, hByNm, hAccIn⟩
      rcases st with ⟨fns, byNm, accAdd⟩
      have hbIn : b ∈ bindings.toList := by rw [hEq]; simp
      rcases b with ⟨op, nm, fn⟩
      have hFnNm : fn.name = nm := (hFnMeta _ hbIn).1
      cases hG : byNm.get? nm with
      | none =>
          have hNotInAcc : nm ∉ (accAdd.map (·.name)).toList := by
            intro hM; rw [Array.toList_map] at hM
            obtain ⟨af, haf, hAfEq⟩ := List.mem_map.mp hM
            have := hAccIn af haf; rw [hAfEq, hG] at this; cases this
          refine ⟨(fns.push fn, byNm.insert nm fn, accAdd.push fn), (hBody _ fns byNm accAdd).1 hG, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only at hFns ⊢; rw [hFns, Array.push_append]
          · rw [Array.map_push, Array.toList_push, List.nodup_append]
            refine ⟨hNd, by simp, fun a ha b0 hb0 hEq0 => ?_⟩
            simp only [List.mem_singleton] at hb0; subst hb0; subst hEq0
            rw [hFnNm] at ha; exact hNotInAcc ha
          · intro af haf; rw [Array.toList_push, List.mem_append, List.mem_singleton] at haf
            rcases haf with hO | hEqAf
            · exact hSub af hO
            · exact ⟨rrRuntimeBindingMk op nm fn, hbIn, hEqAf⟩
          · intro b0 hb0; rw [List.mem_append, List.mem_singleton] at hb0
            rcases hb0 with hP0 | rfl
            · rcases b0 with ⟨o0, n0, f0⟩
              rw [Array.toList_push]; exact List.mem_append_left _ (hPreIn _ hP0)
            · rw [Array.toList_push]; exact List.mem_append_right _ List.mem_cons_self
          · intro nm0 f0 hG0
            rw [Std.HashMap.get?_insert] at hG0
            by_cases hEq0 : (nm == nm0) = true
            · simp only [hEq0, ↓reduceIte, Option.some.injEq] at hG0
              have hNmEq := beq_iff_eq.mp hEq0; subst hNmEq; subst hG0
              exact Or.inr ⟨by rw [Array.toList_push]; exact List.mem_append_right _ List.mem_cons_self,
                hFnNm, rrRuntimeBindingMk op nm fn, hbIn, rfl, rfl⟩
            · simp only [hEq0, Bool.false_eq_true, ↓reduceIte] at hG0
              rcases hByNm nm0 f0 hG0 with hL | ⟨hA, hN, hEx⟩
              · exact Or.inl hL
              · exact Or.inr ⟨by rw [Array.toList_push]; exact List.mem_append_left _ hA, hN, hEx⟩
          · intro af haf; rw [Array.toList_push, List.mem_append, List.mem_singleton] at haf
            rw [Std.HashMap.get?_insert]
            rcases haf with hO | hEqAf
            · have hNe : (nm == af.name) = false := by
                cases hb : (nm == af.name)
                · rfl
                · have hE := beq_iff_eq.mp hb
                  exact absurd (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨af, hO, hE.symm⟩) hNotInAcc
              simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hAccIn af hO
            · subst hEqAf; simp [hFnNm]
      | some existing =>
          have hInNames : nm ∈ (bindings.map (fun b => match b with | rrRuntimeBindingMk _ n _ => n)).toList := by
            rw [Array.toList_map]; exact List.mem_map.mpr ⟨rrRuntimeBindingMk op nm fn, hbIn, rfl⟩
          rcases hByNm nm existing hG with hNot | ⟨hExIn, _, b0, hb0, hNm0, hFn0⟩
          · exact absurd hInNames hNot
          · have hEqEx : existing = fn := by
              rcases b0 with ⟨o0, n0, f0⟩
              have := hConsistentFn _ hb0 _ hbIn hNm0
              rw [← hFn0, this]
            subst hEqEx
            refine ⟨(fns, byNm, accAdd), (hBody _ fns byNm accAdd).2 hG, hFns, hNd, hSub, ?_, hByNm, hAccIn⟩
            intro b1 hb1; rw [List.mem_append, List.mem_singleton] at hb1
            rcases hb1 with hP1 | rfl
            · exact hPreIn _ hP1
            · exact hExIn
    let P3 : List rrRuntimeBinding → Array Name × Std.HashSet Name → Prop :=
      fun pre st =>
        let (exps, es) := st
        exps.toList.Nodup ∧
        (∀ x, es.contains x = true ↔ x ∈ exps.toList) ∧
        (∀ e, e ∈ exps.toList ↔ e ∈ pm.exports.toList ∨
          e ∈ pre.map (fun b => match b with | rrRuntimeBindingMk _ nm _ => nm))
    have hP3Init : P3 [] (pm.exports, pm.exports.foldl
        (init := Std.HashSet.emptyWithCapacity (pm.exports.size + bindings.size))
        fun names name => names.insert name) :=
      ⟨firstDuplicateIndexed?_none_nodup _ hExpNd, fun x => by
        rw [← Array.foldl_toList, hashSet_contains_foldl_insert]
        simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or, List.any_eq_true, beq_iff_eq]
        exact ⟨fun ⟨y, hy, hEq⟩ => hEq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩, fun e => by simp⟩
    have hP3Step : ∀ (body : rrRuntimeBinding → Array Name × Std.HashSet Name →
          Except ResidentRuntime.LinkError (ForInStep (Array Name × Std.HashSet Name))),
        (∀ b (exps : Array Name) (es : Std.HashSet Name),
          match b with
          | rrRuntimeBindingMk _ nm _ =>
              (es.contains nm = true → body b (exps, es) = Except.ok (ForInStep.yield (exps, es))) ∧
              (es.contains nm = false → body b (exps, es) = Except.ok (ForInStep.yield (exps.push nm, es.insert nm)))) →
        ∀ pre b suf st, bindings.toList = pre ++ b :: suf → P3 pre st →
          ∃ s', body b st = .ok (.yield s') ∧ P3 (pre ++ [b]) s' := by
      intro body hBody pre b suf st _ ⟨hNd, hEs, hMem⟩
      rcases st with ⟨exps, es⟩; rcases b with ⟨op, nm, fn⟩
      by_cases hC : es.contains nm = true
      · refine ⟨(exps, es), (hBody _ exps es).1 hC, hNd, hEs, fun e => ?_⟩
        rw [hMem e, List.map_append, List.mem_append]
        have hIn : nm ∈ exps.toList := (hEs nm).mp hC
        have hIn0 := (hMem nm).mp hIn
        constructor
        · intro h; rcases h with hO | hP; exact Or.inl hO; exact Or.inr (Or.inl hP)
        · intro h; rcases h with hO | (hP | hEq)
          · exact Or.inl hO
          · exact Or.inr hP
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hEq; subst hEq; exact hIn0
      · have hCF : es.contains nm = false := Bool.eq_false_iff.mpr hC
        refine ⟨(exps.push nm, es.insert nm), (hBody _ exps es).2 hCF, ?_, ?_, fun e => ?_⟩
        · rw [Array.toList_push, List.nodup_append]
          refine ⟨hNd, by simp, fun a ha b0 hb0 hEq => ?_⟩
          simp only [List.mem_singleton] at hb0; subst hb0; subst hEq
          exact hC ((hEs a).mpr ha)
        · intro x; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hEs x,
            Array.toList_push, List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.elim (fun hEq => Or.inr hEq.symm) Or.inl,
            fun h => h.elim Or.inr (fun hEq => Or.inl hEq.symm)⟩
        · rw [Array.toList_push, List.mem_append, List.mem_singleton, hMem e,
            List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
          constructor
          · rintro ((hO | hP) | rfl)
            · exact Or.inl hO
            · exact Or.inr (Or.inl hP)
            · exact Or.inr (Or.inr rfl)
          · rintro (hO | (hP | rfl))
            · exact Or.inl (Or.inl hO)
            · exact Or.inl (Or.inr hP)
            · exact Or.inr rfl
    let Q : Fir.Wasm.Module → Prop := fun pm' =>
      ∃ added : Array Function,
        pm'.functions = baseFns ++ added ∧
        (added.map (·.name)).toList.Nodup ∧
        (∀ af ∈ added.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => af = fn) ∧
        (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => fn ∈ added.toList) ∧
        pm'.runtimeOperations =
          pm.runtimeOperations.filter (fun op => !(bindings.map (fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0)).contains op) ∧
        pm'.imports = pm'.runtimeOperations.mapIdx runtimeImport ∧
        firstDuplicateIndexed? pm'.exports = none ∧
        (∀ e, e ∈ pm'.exports.toList ↔ e ∈ pm.exports.toList ∨
          e ∈ (bindings.map (fun b => match b with | rrRuntimeBindingMk _ nm _ => nm)).toList) ∧
        pm'.memory = some ResidentRuntime.residentMemory ∧
        pm'.globals = pm.globals ∧ pm'.initializers = pm.initializers ∧
        pm'.closureDispatch = pm.closureDispatch ∧ pm'.closureDescriptors = pm.closureDescriptors ∧
        pm'.dataSegments = pm.dataSegments
    have hRun : ∃ pm', rrInternalizeOpsUnchecked bindings pm = .ok pm' ∧ Q pm' := by
      unfold rrInternalizeOpsUnchecked
      simp only [hEmpF, Bool.false_eq_true, ↓reduceIte, Bind.bind]
      apply exists_except_forIn_bind (P := fun _ _ => True)
      · trivial
      · intro pre b suf _ hEq _
        have hb : b ∈ bindings.toList := by rw [hEq]; simp
        have hAv := hAvailIn b hb
        rcases b with ⟨op, nm, fn⟩
        have hFoldNone : ∀ (f : Std.HashSet Name → Fir.Wasm.Import → Std.HashSet Name) (s : Std.HashSet Name),
            (∀ acc imp, imp.declaration? = none → f acc imp = acc) →
            pm.imports.foldl f s = s := by
          intro f s hf
          obtain ⟨ops0, hImpsEq⟩ := hImps
          rw [← Array.foldl_toList, hImpsEq]
          have hGo : ∀ (l : List Fir.Wasm.Import) (acc : Std.HashSet Name),
              (∀ imp ∈ l, imp.declaration? = none) → l.foldl f acc = acc := by
            intro l; induction l with
            | nil => intro acc _; rfl
            | cons a tl ih =>
                intro acc hA; rw [List.foldl_cons, hf acc a (hA a List.mem_cons_self)]
                exact ih acc (fun x hx => hA x (List.mem_cons_of_mem _ hx))
          exact hGo _ s (fun imp himp => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp himp
            simp [runtimeImport, Fir.Wasm.Import.declaration?])
        dsimp only [availOps] at hAv
        exact ⟨PUnit.unit, by
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          rw [hAv, hFoldNone _ _ (fun acc imp hN => by rw [hN])]
          simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, ↓reduceIte], trivial⟩
      · intro _ _
        rcases hMem with hMemN | hMemR
        · simp only [hMemN, pure, Except.pure]
          dsimp only [Except.bind]
          change ∃ pm', Except.bind (ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings _ _) _ = .ok pm' ∧ Q pm'
          apply exists_except_forIn_bind (P := P2)
          · exact hP2Init
          · exact hP2Step _ (fun b fns byNm accAdd => by
              rcases b with ⟨op, nm, fn⟩
              refine ⟨fun hN => by simp [← Std.HashMap.get?_eq_getElem?, hN, Bind.bind, Except.bind, pure, Except.pure], fun hS => ?_⟩
              have hRefl : (fn == fn) = true := beq_self_eq_true _
              simp [← Std.HashMap.get?_eq_getElem?, hS, hRefl, Bind.bind, Except.bind, pure, Except.pure])
          · intro res2 ⟨hFns2, hAddNd, hAddSub, hAllInAdd, _, _⟩
            change ∃ pm', Except.bind (ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings _ _) _ = .ok pm' ∧ Q pm'
            apply exists_except_forIn_bind (P := P3)
            · exact hP3Init
            · exact hP3Step _ (fun b exps es => by
                rcases b with ⟨op, nm, fn⟩
                exact ⟨fun hT => by simp [hT, Bind.bind, Except.bind, pure, Except.pure], fun hF => by simp [hF, Bind.bind, Except.bind, pure, Except.pure]⟩)
            · intro res3 ⟨hNd3, _, hMem3⟩
              have hAddNoRt : ∀ af ∈ res2.2.2.toList, ∀ i ∈ af.body, NoRuntimeOpInstr i := by
                intro af haf; obtain ⟨b, hb, hEq⟩ := hAddSub af haf
                rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq; exact (hFnMeta _ hb).2
              have hRtEq := updateRuntimeOps_of_noRuntimeOp pm.runtimeOperations
                (bindings.map fun b => match b with | rrRuntimeBindingMk op _ _ => op) res2.2.2 hAddNoRt
              refine ⟨_, rfl, res2.2.2, hFns2, hAddNd, hAddSub, hAllInAdd, hRtEq, by simp [hExtEmp],
                firstDuplicateIndexed?_none_of_nodup_poly _ hNd3,
                fun e => by simpa [Array.toList_map] using hMem3 e,
                rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have hReflM : (ResidentRuntime.residentMemory == ResidentRuntime.residentMemory) = true := by decide
          simp only [hMemR, hReflM, ↓reduceIte, pure, Except.pure]
          dsimp only [Except.bind]
          change ∃ pm', Except.bind (ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings _ _) _ = .ok pm' ∧ Q pm'
          apply exists_except_forIn_bind (P := P2)
          · exact hP2Init
          · exact hP2Step _ (fun b fns byNm accAdd => by
              rcases b with ⟨op, nm, fn⟩
              refine ⟨fun hN => by simp [← Std.HashMap.get?_eq_getElem?, hN, Bind.bind, Except.bind, pure, Except.pure], fun hS => ?_⟩
              have hRefl : (fn == fn) = true := beq_self_eq_true _
              simp [← Std.HashMap.get?_eq_getElem?, hS, hRefl, Bind.bind, Except.bind, pure, Except.pure])
          · intro res2 ⟨hFns2, hAddNd, hAddSub, hAllInAdd, _, _⟩
            change ∃ pm', Except.bind (ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings _ _) _ = .ok pm' ∧ Q pm'
            apply exists_except_forIn_bind (P := P3)
            · exact hP3Init
            · exact hP3Step _ (fun b exps es => by
                rcases b with ⟨op, nm, fn⟩
                exact ⟨fun hT => by simp [hT, Bind.bind, Except.bind, pure, Except.pure], fun hF => by simp [hF, Bind.bind, Except.bind, pure, Except.pure]⟩)
            · intro res3 ⟨hNd3, _, hMem3⟩
              have hAddNoRt : ∀ af ∈ res2.2.2.toList, ∀ i ∈ af.body, NoRuntimeOpInstr i := by
                intro af haf; obtain ⟨b, hb, hEq⟩ := hAddSub af haf
                rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq; exact (hFnMeta _ hb).2
              have hRtEq := updateRuntimeOps_of_noRuntimeOp pm.runtimeOperations
                (bindings.map fun b => match b with | rrRuntimeBindingMk op _ _ => op) res2.2.2 hAddNoRt
              refine ⟨_, rfl, res2.2.2, hFns2, hAddNd, hAddSub, hAllInAdd, hRtEq, by simp [hExtEmp],
                firstDuplicateIndexed?_none_of_nodup_poly _ hNd3,
                fun e => by simpa [Array.toList_map] using hMem3 e,
                rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨pm', hOk, added, hFns, hAddNd, hAddSub, hAllInAdd, hRtEq, hImpsEq, hExpNd', hExpMem,
      hMem', hGlobs, hInits, hCD, hCDesc, hDS⟩ := hRun
    exact ⟨pm', added, names, hOk, hNamesSpec.1, hNamesSpec.2, hFns, hAddNd, hAddSub, hAllInAdd,
      hRtEq, hImpsEq, hExpNd', hExpMem, (fun h => by rw [hEmpF] at h; cases h),
      fun _ => hMem', hGlobs, hInits, hCD, hCDesc, hDS⟩

/-! ### `Plan1State`: Staged Persistent-Planning Invariant for `batch1` (Stages 0..13) -/

def plan1Keep (stage : Nat) (op : RuntimeOp) : Bool :=
  (if 1 ≤ stage then op != .getTag else true) &&
  (if 2 ≤ stage then op != .isShared else true) &&
  (if 3 ≤ stage then !ResidentRuntime.supportsReadProjection op else true) &&
  (if 5 ≤ stage then !ResidentRuntime.supportsClosureProjection op else true) &&
  (if 6 ≤ stage then !ResidentRuntime.isClosureMatch op else true) &&
  (if 7 ≤ stage then !ResidentConstructor.isConstructor op else true) &&
  (if 8 ≤ stage then !ResidentLiteral.isNaturalLiteral op else true) &&
  (if 9 ≤ stage then !ResidentClosureAllocation.isPartialApplication op else true) &&
  (if 10 ≤ stage then !ResidentMutation.isSetter op else true) &&
  (if 11 ≤ stage then !ResidentReferenceCount.isIncrement op else true) &&
  (if 12 ≤ stage then !ResidentRelease.isRelease op else true) &&
  (if 13 ≤ stage then !ResidentMutation.isTagSetter op else true)

theorem plan1Keep_zero (op : RuntimeOp) : plan1Keep 0 op = true := by
  simp [plan1Keep]

/-- True iff `ResidentRuntime.internalizeClosureMatches` (`35ee1743a`) introduces a fresh
`.inc 1 true` runtime operation at stage 6 that remains in `pm.runtimeOperations` through
stage 10 until `.increments` eliminates it at stage 11. -/
def plan1ExtraInc (m : Fir.Wasm.Module) (stage : Nat) : Bool :=
  decide (6 ≤ stage ∧ stage < 11) &&
  m.runtimeOperations.any ResidentRuntime.isClosureMatch &&
  m.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) &&
  !m.runtimeOperations.contains (.inc 1 true)

def plan1RtOps (m : Fir.Wasm.Module) (stage : Nat) : Array RuntimeOp :=
  let base := m.runtimeOperations.filter (plan1Keep stage)
  if plan1ExtraInc m stage then base.push (.inc 1 true) else base

theorem plan1ExtraInc_false_of_lt6 (m : Fir.Wasm.Module) {stage : Nat} (h : stage < 6) :
    plan1ExtraInc m stage = false := by
  unfold plan1ExtraInc
  have hD : decide (6 ≤ stage ∧ stage < 11) = false := decide_eq_false (by omega)
  simp [hD]

theorem plan1ExtraInc_false_of_ge11 (m : Fir.Wasm.Module) {stage : Nat} (h : 11 ≤ stage) :
    plan1ExtraInc m stage = false := by
  unfold plan1ExtraInc
  have hD : decide (6 ≤ stage ∧ stage < 11) = false := decide_eq_false (by omega)
  simp [hD]

theorem plan1RtOps_of_noExtra (m : Fir.Wasm.Module) {stage : Nat}
    (h : plan1ExtraInc m stage = false) :
    plan1RtOps m stage = m.runtimeOperations.filter (plan1Keep stage) := by
  unfold plan1RtOps; simp [h]

theorem mem_plan1RtOps_iff (m : Fir.Wasm.Module) (stage : Nat) (op : RuntimeOp) :
    op ∈ (plan1RtOps m stage).toList ↔
      (op ∈ m.runtimeOperations.toList ∧ plan1Keep stage op = true) ∨
      (plan1ExtraInc m stage = true ∧ op = .inc 1 true) := by
  unfold plan1RtOps
  cases hE : plan1ExtraInc m stage with
  | false => simp [Array.toList_filter, List.mem_filter]
  | true =>
      simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton,
        Array.toList_filter, List.mem_filter, true_and]

theorem plan1ExtraInc_not_mem_m (m : Fir.Wasm.Module) {stage : Nat}
    (h : plan1ExtraInc m stage = true) : RuntimeOp.inc 1 true ∉ m.runtimeOperations.toList := by
  unfold plan1ExtraInc at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hIn
  have hC : m.runtimeOperations.contains (.inc 1 true) = true :=
    (array_contains_iff_mem m.runtimeOperations (.inc 1 true)).mpr hIn
  rw [hC] at h; cases h.2

theorem plan1ExtraInc_same_of_range (m : Fir.Wasm.Module) {s1 s2 : Nat}
    (h1 : 6 ≤ s1 ∧ s1 < 11) (h2 : 6 ≤ s2 ∧ s2 < 11) :
    plan1ExtraInc m s1 = plan1ExtraInc m s2 := by
  unfold plan1ExtraInc
  have hd1 : decide (6 ≤ s1 ∧ s1 < 11) = true := decide_eq_true h1
  have hd2 : decide (6 ≤ s2 ∧ s2 < 11) = true := decide_eq_true h2
  rw [hd1, hd2]

theorem array_filter_filter_eq {α : Type} (xs : Array α) (p q r : α → Bool)
    (h : ∀ x ∈ xs.toList, (p x && q x) = r x) :
    (xs.filter p).filter q = xs.filter r := by
  apply Array.toList_inj.mp
  rw [Array.toList_filter, Array.toList_filter, Array.toList_filter, List.filter_filter]
  have hGo : ∀ (l : List α), (∀ x ∈ l, (q x && p x) = r x) →
      l.filter (fun x => q x && p x) = l.filter r := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro ha; simp only [List.filter_cons, ha a List.mem_cons_self]
        split <;> simp [ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
  exact hGo xs.toList (fun x hx => by rw [Bool.and_comm]; exact h x hx)

theorem plan1RtOps_filter_eq (m : Fir.Wasm.Module) {stage stage' : Nat} (p : RuntimeOp → Bool)
    (hLt : stage < stage')
    (hNot56 : stage < 6 → stage' < 6)
    (hKeepEq : ∀ op ∈ m.runtimeOperations.toList, (plan1Keep stage op && p op) = plan1Keep stage' op)
    (hIncKeep : plan1ExtraInc m stage = true → stage' < 11 → p (.inc 1 true) = true)
    (hIncDrop : plan1ExtraInc m stage = true → 11 ≤ stage' → p (.inc 1 true) = false) :
    (plan1RtOps m stage).filter p = plan1RtOps m stage' := by
  have hBase := array_filter_filter_eq m.runtimeOperations (plan1Keep stage) p (plan1Keep stage') hKeepEq
  by_cases hLt6 : stage < 6
  · have hLt6' := hNot56 hLt6
    rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m hLt6),
        plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m hLt6')]
    exact hBase
  · by_cases hLt11 : stage < 11
    · by_cases hLt11' : stage' < 11
      · have hSame := plan1ExtraInc_same_of_range m ⟨by omega, hLt11⟩ ⟨by omega, hLt11'⟩
        unfold plan1RtOps
        rw [← hSame]
        cases hE : plan1ExtraInc m stage with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hBase
        | true =>
            simp only [↓reduceIte]
            apply Array.toList_inj.mp
            rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil,
                hIncKeep hE hLt11']
            simp only [↓reduceIte, Array.toList_push]
            rw [← Array.toList_filter, hBase]
      · have hGe11' : 11 ≤ stage' := by omega
        rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m hGe11')]
        unfold plan1RtOps
        cases hE : plan1ExtraInc m stage with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hBase
        | true =>
            simp only [↓reduceIte]
            apply Array.toList_inj.mp
            rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil,
                hIncDrop hE hGe11']
            simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
            rw [← Array.toList_filter, hBase]
    · have hGe11 : 11 ≤ stage := by omega
      have hGe11' : 11 ≤ stage' := by omega
      rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m hGe11),
          plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m hGe11')]
      exact hBase

structure Plan1State (m pm : Fir.Wasm.Module) (stage : Nat) : Prop where
  prefixSizeLe : m.functions.size + 1 ≤ pm.functions.size
  skeletonsKept : ∀ (i : Nat) (h1 : i < m.functions.size) (h2 : i < pm.functions.size),
    pm.functions[i].name = m.functions[i].name ∧
    pm.functions[i].params = m.functions[i].params ∧
    pm.functions[i].results = m.functions[i].results ∧
    pm.functions[i].locals = m.functions[i].locals ∧
    pm.functions[i].body = []
  probeKept : ∃ (hP : m.functions.size < pm.functions.size),
    pm.functions[m.functions.size].name = rlRewriteProbeName ∧
    pm.functions[m.functions.size].body.length = m.runtimeOperations.size ∧
    ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size)
        (h2 : idx < pm.functions[m.functions.size].body.length),
      ∃ body,
        pm.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body ∧
        collectLabels body = [] ∧
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount body ∧
        (∀ op', (∃ k ∈ body, HasRuntimeOpInstr op' k) →
          op' = m.runtimeOperations[idx] ∧ op' ∈ pm.runtimeOperations.toList) ∧
        (body = [.call (.runtime m.runtimeOperations[idx])] ∨
          (m.runtimeOperations[idx] ∉ pm.runtimeOperations.toList ∧
            ∀ (fn' : Function) (res : Fir.Wasm.Module),
              (∀ c, c ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList →
                res.checkIndex.callSignature? (.declaration c.name) = some c.signature) →
              (∀ op, (∃ k ∈ body, HasRuntimeOpInstr op k) →
                res.checkIndex.callSignature? (.runtime op) = some op.signature) →
              (pm.memory.isSome = true → res.memory.isSome = true) →
              (∀ (gIdx : Nat) (k : AbiKind), pm.globalKinds[gIdx]? = some k → res.globalKinds[gIdx]? = some k) →
              (m.runtimeOperations[idx] = .getTag →
                (validationContext res.checkIndex res fn').localKind? rrInlineGetTagObjectLocal = some .tobject ∧
                (validationContext res.checkIndex res fn').localKind? rrInlineGetTagResultLocal = some .uint64) →
              StackPolymorphicFor (validationContext res.checkIndex res fn')
                m.runtimeOperations[idx].signature body))
  newFnsNodup : ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map (·.name)).toList.Nodup
  newFnsMeta : ∀ nf ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
    1 ≤ coreFamilyOfName nf.name ∧ coreFamilyOfName nf.name ≤ stage ∧
    NoCacheGlobalAccessInInstrs m.cacheGlobalCount nf.body ∧
    (∀ op, (∃ i ∈ nf.body, HasRuntimeOpInstr op i) →
      op = .inc 1 true ∧ stage < 11 ∧ op ∈ pm.runtimeOperations.toList)
  newFnsValid : ∀ (res : Fir.Wasm.Module),
    (∀ fn ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
      res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
    (∀ fn ∈ m.functions.toList,
      res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
    (∀ op, (∃ nf ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
      ∃ i ∈ nf.body, HasRuntimeOpInstr op i) →
      res.checkIndex.callSignature? (.runtime op) = some op.signature) →
    (pm.memory.isSome = true → res.memory.isSome = true) →
    (∀ (gIdx : Nat) (k : AbiKind), pm.globalKinds[gIdx]? = some k → res.globalKinds[gIdx]? = some k) →
    ∀ nf ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
      validateFunctionWithIndex res.checkIndex res nf = .ok ()
  importsEq : pm.imports = pm.runtimeOperations.mapIdx runtimeImport
  mRtNodup : m.runtimeOperations.toList.Nodup
  rtOpsEq : pm.runtimeOperations = plan1RtOps m stage
  rtOpsInProbe : ∀ op ∈ pm.runtimeOperations.toList, op ∈ m.runtimeOperations.toList →
    ∃ (idx : Nat) (h1 : idx < m.runtimeOperations.size) (hP : m.functions.size < pm.functions.size)
      (h2 : idx < pm.functions[m.functions.size].body.length),
      m.runtimeOperations[idx] = op ∧
      pm.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) [.call (.runtime op)]
  hasIncInNewFns : plan1ExtraInc m stage = true →
    ∃ nf ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
      ∃ i ∈ nf.body, HasRuntimeOpInstr (.inc 1 true) i
  exportsOk : firstDuplicateIndexed? pm.exports = none ∧
    ∀ e ∈ pm.exports.toList,
      e ∈ m.exports.toList ∨
      e ∈ ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map (·.name)).toList
  initializersSame : pm.initializers = m.initializers
  closureDispatchSame : pm.closureDispatch = m.closureDispatch
  closureDescriptorsSame : pm.closureDescriptors = m.closureDescriptors
  dataSegmentsSame : pm.dataSegments = m.dataSegments
  globalsExtend : pm.globals.size ≥ m.globals.size ∧
    (∀ i, i < m.globals.size → pm.globals[i]? = m.globals[i]?) ∧
    (∀ g ∈ pm.globals.toList, g.kind.valueType = g.init.valueType)
  memoryShape : (pm.memory = none ∨ pm.memory = some ResidentRuntime.residentMemory) ∧
    (m.memory.isSome = true → pm.memory = some ResidentRuntime.residentMemory) ∧
    (pm.memory = none → pm.dataSegments.isEmpty = true) ∧
    (4 ≤ stage → pm.memory = some ResidentRuntime.residentMemory)
  allocatorPresent : 4 ≤ stage →
    ∃ frontierIdx,
      (∃ f ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
        f.name = ResidentAllocator.frontierName ∧
        f.signature = { params := #[], results := #[.uint32] } ∧
        f.body = [.globalGet frontierIdx .uint32, .ret]) ∧
      (∃ f ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
        f.name = ResidentAllocator.allocateName ∧
        f.signature = { params := #[.uint32], results := #[.uint32] }) ∧
      (∃ f ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
        f.name = ResidentAllocator.recycleName ∧
        f.signature = { params := #[.uint32], results := #[] }) ∧
      (∃ f ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
        f.name = ResidentAllocator.rewindName ∧
        f.signature = { params := #[.uint32], results := #[] }) ∧
      pm.globalKinds[frontierIdx]? = some .uint32 ∧ m.cacheGlobalCount ≤ frontierIdx
  closureGlobalsPresent : stage = 5 →
    m.runtimeOperations.any rrIsClosureAppOp = true →
    2 ≤ pm.globals.size ∧
    pm.globals.extract (pm.globals.size - 2) pm.globals.size = rrClosureAppGlobalDecls

theorem plan1State_rtOpsSub_of_ne_inc {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage) (op : RuntimeOp) (h : op ∈ pm.runtimeOperations.toList)
    (hNe : op ≠ .inc 1 true) :
    op ∈ m.runtimeOperations.toList := by
  rw [hSt.rtOpsEq, mem_plan1RtOps_iff] at h
  rcases h with ⟨hIn, _⟩ | ⟨_, hEq⟩
  · exact hIn
  · exact absurd hEq hNe

theorem plan1State_rtOpsSub_of_noExtra {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage) (hNo : plan1ExtraInc m stage = false)
    (op : RuntimeOp) (h : op ∈ pm.runtimeOperations.toList) :
    op ∈ m.runtimeOperations.toList := by
  rw [hSt.rtOpsEq, plan1RtOps_of_noExtra m hNo, Array.toList_filter, List.mem_filter] at h; exact h.1

theorem plan1State_rtOpsNodup {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage) : pm.runtimeOperations.toList.Nodup := by
  rw [hSt.rtOpsEq]; unfold plan1RtOps
  cases hE : plan1ExtraInc m stage with
  | false => exact runtimeOps_filter_nodup m.runtimeOperations _ hSt.mRtNodup
  | true =>
      simp only [↓reduceIte, Array.toList_push, List.nodup_append]
      refine ⟨runtimeOps_filter_nodup m.runtimeOperations _ hSt.mRtNodup, by simp, fun a ha b hb hEq => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb; subst hEq
      rw [Array.toList_filter, List.mem_filter] at ha
      exact plan1ExtraInc_not_mem_m m hE ha.1

theorem plan1State_fn_coreFamily_le {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage)
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (fn : Function) (hFn : fn ∈ pm.functions.toList) :
    coreFamilyOfName fn.name ≤ stage := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hFn
  by_cases h1 : i < m.functions.size
  · have hSk := hSt.skeletonsKept i h1 hi
    rw [Array.getElem_toList, hSk.1, hSrcZero _ (Array.getElem_mem_toList h1)]
    exact Nat.zero_le _
  · by_cases hEq : i = m.functions.size
    · obtain ⟨hP, hPNm, _, _⟩ := hSt.probeKept
      subst hEq
      rw [Array.getElem_toList, hPNm, coreFamilyOfName_rewriteProbe]
      exact Nat.zero_le _
    · have hGe : m.functions.size + 1 ≤ i := by omega
      have hiPm : i < pm.functions.size := by simpa using hi
      have hInExt : pm.functions[i] ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList := by
        rw [Array.mem_toList_iff, Array.mem_iff_getElem]
        exact ⟨i - (m.functions.size + 1), by simp; omega, by simp [Array.getElem_extract]; congr 1; omega⟩
      exact (hSt.newFnsMeta _ hInExt).2.1

theorem plan1State_exp_coreFamily_le {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage)
    (hVal : validateModule m = .ok ())
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (e : Name) (he : e ∈ pm.exports.toList) :
    coreFamilyOfName e ≤ stage := by
  rcases hSt.exportsOk.2 e he with hInMExp | hNew
  · have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
    have hDef := hFacts.exportsInFns e hInMExp
    rw [Array.toList_map] at hDef
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hDef
    rw [hSrcZero fn hfn]; exact Nat.zero_le _
  · rw [Array.toList_map] at hNew
    obtain ⟨nf, hnf, rfl⟩ := List.mem_map.mp hNew
    exact (hSt.newFnsMeta nf hnf).2.1

theorem plan1State_name_fresh {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage)
    (hVal : validateModule m = .ok ())
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (nm : Name) (hGt : stage < coreFamilyOfName nm) :
    pm.imports.any (·.declaration? == some nm) = false ∧
    pm.functions.any (·.name == nm) = false ∧
    pm.exports.contains nm = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hSt.importsEq, ← Array.any_toList]
    cases hA : (pm.runtimeOperations.mapIdx runtimeImport).toList.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨imp, hImp, hEq⟩ := List.any_eq_true.mp hA
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp
        simp [runtimeImport, Import.declaration?] at hEq
  · rw [← Array.any_toList]
    cases hA : pm.functions.toList.any (·.name == nm) with
    | false => rfl
    | true =>
        obtain ⟨fn, hFn, hEq⟩ := List.any_eq_true.mp hA
        have hLe := plan1State_fn_coreFamily_le hSt hSrcZero fn hFn
        rw [beq_iff_eq.mp hEq] at hLe; omega
  · cases hC : pm.exports.contains nm with
    | false => rfl
    | true =>
        have hIn := (array_contains_iff_mem pm.exports nm).mp hC
        have hLe := plan1State_exp_coreFamily_le hSt hVal hSrcZero nm hIn
        omega

theorem plan1State_init (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hMem : m.memory = none ∨ m.memory = some ResidentRuntime.residentMemory) :
    let targets := m.runtimeOperations.map CallTarget.runtime
    let probe : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
      body := targets.toList.zipIdx.map fun (target, index) =>
        .block (rlRewriteProbeLabel index) [.call target] }
    let skeletons := m.functions.map fun f => { f with body := [] }
    Plan1State m { m with functions := skeletons.push probe } 0 := by
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp hParts.1
  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
  have hRtNd : m.runtimeOperations.toList.Nodup := by
    have hK := firstDuplicateIndexed?_none_nodup _ hFacts.importKeysNodup
    rw [hMImps] at hK
    have hEq : ((m.runtimeOperations.mapIdx runtimeImport).map (·.key)) =
        m.runtimeOperations.map ImportKey.runtime := by
      apply Array.ext (by simp); intro i _ _; simp [runtimeImport]
    rw [hEq, Array.toList_map] at hK
    exact list_nodup_of_map ImportKey.runtime hK
  intro targets probe skeletons
  have hExtEmpty : (skeletons.push probe).extract (m.functions.size + 1) (skeletons.push probe).size = #[] := by
    apply Array.ext (by simp [skeletons])
    intro i h1 _; simp [skeletons] at h1
  refine {
    prefixSizeLe := by simp [skeletons]
    skeletonsKept := fun i h1 h2 => by
      have h1' : i < skeletons.size := by simpa [skeletons] using h1
      rw [Array.getElem_push_lt h1']; simp [skeletons]
    probeKept := ⟨by simp [skeletons], by
      have hEq : m.functions.size = skeletons.size := by simp [skeletons]
      simp [hEq, probe], by
      have hEq : m.functions.size = skeletons.size := by simp [skeletons]
      simp [hEq, probe, targets], fun idx h1 h2 => by
        have hEq : m.functions.size = skeletons.size := by simp [skeletons]
        refine ⟨[.call (.runtime m.runtimeOperations[idx])], ?_, by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
          by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩,
          fun op' ⟨k, hk, hK⟩ => by
            simp only [List.mem_singleton] at hk; subst hk; simp only [HasRuntimeOpInstr] at hK; subst hK
            exact ⟨rfl, Array.getElem_mem_toList h1⟩, Or.inl rfl⟩
        simp only [hEq, Array.getElem_push_eq, probe, targets, List.getElem_map, List.getElem_zipIdx,
          Nat.zero_add, Array.getElem_toList, Array.getElem_map]⟩
    newFnsNodup := by
      have hE : (skeletons.push probe).extract (m.functions.size + 1) (skeletons.push probe).size = #[] := hExtEmpty
      rw [hE]; simp
    newFnsMeta := fun nf hnf => by
      have hE : (skeletons.push probe).extract (m.functions.size + 1) (skeletons.push probe).size = #[] := hExtEmpty
      rw [hE] at hnf; cases hnf
    newFnsValid := fun _ _ _ _ _ _ nf hnf => by
      have hE : (skeletons.push probe).extract (m.functions.size + 1) (skeletons.push probe).size = #[] := hExtEmpty
      rw [hE] at hnf; cases hnf
    importsEq := hMImps
    mRtNodup := hRtNd
    rtOpsEq := by
      rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]
      apply Array.toList_inj.mp; rw [Array.toList_filter]
      have hT : (plan1Keep 0) = fun _ => true := funext plan1Keep_zero
      rw [hT]; exact (list_filter_true m.runtimeOperations.toList).symm
    rtOpsInProbe := fun op hOp _ => by
      obtain ⟨idx, h1, rfl⟩ := List.mem_iff_getElem.mp hOp
      have hEq : m.functions.size = skeletons.size := by simp [skeletons]
      refine ⟨idx, h1, by simp [skeletons], by simp [hEq, probe, targets]; exact h1, rfl, ?_⟩
      simp only [hEq, Array.getElem_push_eq, probe, targets, List.getElem_map, List.getElem_zipIdx,
        Nat.zero_add, Array.getElem_toList, Array.getElem_map]
    hasIncInNewFns := fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h
    exportsOk := ⟨hFacts.exportsNodup, fun e he => Or.inl he⟩
    initializersSame := rfl
    closureDispatchSame := rfl
    closureDescriptorsSame := rfl
    dataSegmentsSame := rfl
    globalsExtend := ⟨Nat.le_refl _, fun _ _ => rfl, hFacts.globalsValid⟩
    memoryShape := ⟨hMem, fun hS => by rcases hMem with hN | hR; rw [hN] at hS; cases hS; exact hR,
      fun hN => hFacts.noDataWithoutMem hN, fun h => by omega⟩
    allocatorPresent := fun h => by omega
    closureGlobalsPresent := fun h => by omega
  }

theorem plan1State_cacheGlobalKinds {m pm : Fir.Wasm.Module} {stage : Nat}
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSt : Plan1State m pm stage) :
    pm.cacheGlobalKinds = m.cacheGlobalKinds := by
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
  have hFnNd : (m.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
  have hCS : ∀ init ∈ m.initializers.toList,
      pm.callSignature? (.declaration init) = m.callSignature? (.declaration init) := by
    intro init hInit
    obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
    have hMImpNone : m.imports.find? (·.declaration? == some init) = none := by
      rw [hMImps, ← Array.find?_toList, List.find?_eq_none]
      intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp
      simp [runtimeImport, Import.declaration?]
    have hPmImpNone : pm.imports.find? (·.declaration? == some init) = none := by
      rw [hSt.importsEq, ← Array.find?_toList, List.find?_eq_none]
      intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp
      simp [runtimeImport, Import.declaration?]
    have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
    rw [hDeclM] at hSig
    cases hFindM : m.functions.find? (·.name == init) with
    | none => rw [hFindM] at hSig; cases hSig
    | some fnM =>
        rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
        obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
        have hi' : i < m.functions.size := hi
        have hiPm : i < pm.functions.size := by have := hSt.prefixSizeLe; omega
        have hSk := hSt.skeletonsKept i hi' hiPm
        have hFindPm : pm.functions.find? (·.name == init) = some pm.functions[i] := by
          rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
          refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, hiPm, rfl, fun j hj => ?_⟩
          have hj' : j < m.functions.size := by omega
          have hSkJ := hSt.skeletonsKept j hj' (by omega)
          rw [Array.getElem_toList, hSkJ.1]
          exact hPrevM j hj
        have hFindM' : m.functions.find? (·.name == init) = some m.functions[i] := by
          rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
          exact ⟨by subst hGetM; exact hNmM, i, hi', rfl, hPrevM⟩
        simp only [Module.callSignature?, hPmImpNone, hMImpNone, hFindPm, hFindM', Option.map_some]
        congr 1; simp [Function.signature, hSk.2.1, hSk.2.2.1]
  unfold Module.cacheGlobalKinds
  rw [hSt.initializersSame, ← Array.foldl_toList, ← Array.foldl_toList]
  have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
      (∀ x ∈ xs, pm.callSignature? (.declaration x) = m.callSignature? (.declaration x)) →
      xs.foldl (fun kinds name =>
        match pm.callSignature? (.declaration name) with
        | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
        | none => kinds) acc =
      xs.foldl (fun kinds name =>
        match m.callSignature? (.declaration name) with
        | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
        | none => kinds) acc := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
        intro acc hEq
        simp only [List.foldl_cons, hEq hd List.mem_cons_self]
        exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
  exact hGo m.initializers.toList #[] hCS

theorem plan1State_to_outcome (steps : Array ResidentLinker.Step)
    (m pm : Fir.Wasm.Module) (stage : Nat)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hExpNoMem : m.exports.any (·.toString == "memory") = false)
    (hMMem : m.memory = none ∨ m.memory = some ResidentRuntime.residentMemory)
    (hStepsOk :
      let targets := m.runtimeOperations.map CallTarget.runtime
      let probe : Function := {
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
        body := targets.toList.zipIdx.map fun (target, index) =>
          .block (rlRewriteProbeLabel index) [.call target] }
      let skeletons := m.functions.map fun f => { f with body := [] }
      rlApplySteps false steps.toList { m with functions := skeletons.push probe } = .ok pm)
    (hGetTagStep : m.runtimeOperations.contains .getTag = true → .getTag ∈ steps.toList)
    (hStage11 : 11 ≤ stage)
    (hSt : Plan1State m pm stage) :
    ProbePlanOutcome steps m pm := by
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp hParts.1
  have hPmCK : pm.cacheGlobalKinds = m.cacheGlobalKinds :=
    plan1State_cacheGlobalKinds hVal hNoExt hSt
  refine {
    probeStepsOk := hStepsOk
    prefixSizeLe := hSt.prefixSizeLe
    skeletonsKept := hSt.skeletonsKept
    probeKept := by
      obtain ⟨hP, hNm, hLen, hIdx⟩ := hSt.probeKept
      refine ⟨hP, hNm, hLen, fun idx h1 h2 => ?_⟩
      obtain ⟨bd, hBlk, hLab, hNoC, _, hDisj⟩ := hIdx idx h1 h2
      exact ⟨bd, hBlk, hLab, hNoC, hDisj.imp_right (fun h => h.2)⟩
    noExtImports := by rw [hSt.importsEq]; exact runtimeImports_filter_none _
    newFnsNodup := hSt.newFnsNodup
    newFnsDisjoint := fun nf hnf hInM => by
      rw [Array.toList_map] at hInM
      obtain ⟨f, hf, hEq⟩ := List.mem_map.mp hInM
      have h0 := hSrcZero f hf
      rw [hEq] at h0
      have h1 := (hSt.newFnsMeta nf hnf).1
      omega
    newFnsNoCache := fun nf hnf => (hSt.newFnsMeta nf hnf).2.2.1
    newFnsValid := fun res _ hNewS hMS hRtS hMem hGlob hInit hCK =>
      hSt.newFnsValid res hNewS hMS hRtS (fun h => by rw [hMem]; exact h)
        (fun gIdx k hG => by simpa [Module.globalKinds, hMem, hGlob, hCK, hPmCK] using hG)
    allSurvivingRtValid := fun op hSurv => by
      have hInM : op ∈ m.runtimeOperations.toList := by
        rcases hSurv with ⟨nf, hnf, i, hi, hHas⟩ | ⟨idx, h1, hP, h2, bd, hBlk, k, hk, hK⟩
        · exact plan1State_rtOpsSub_of_noExtra hSt (plan1ExtraInc_false_of_ge11 m hStage11) op ((hSt.newFnsMeta nf hnf).2.2.2 op ⟨i, hi, hHas⟩).2.2
        · obtain ⟨_, _, _, hIdx⟩ := hSt.probeKept
          obtain ⟨bd', hBlk', _, _, hOpIn, _⟩ := hIdx idx h1 h2
          rw [hBlk] at hBlk'; injection hBlk' with _ hEq; subst hEq
          exact plan1State_rtOpsSub_of_noExtra hSt (plan1ExtraInc_false_of_ge11 m hStage11) op (hOpIn op ⟨k, hk, hK⟩).2
      have hOpVal := (validateOperations_iff m.runtimeOperations.toList 0).mp hFacts.rtOpsValid op hInM
      have hCloVal := hFacts.rtOpsClosures op hInM
      exact ⟨hOpVal.1, hOpVal.2,
        fun nm hT => by rw [hSt.closureDispatchSame]; exact hCloVal.1 nm hT,
        fun d hD => by rw [hSt.closureDescriptorsSame]; exact hCloVal.2 d hD⟩
    initializersSame := hSt.initializersSame
    closureDispatchSame := hSt.closureDispatchSame
    closureDescriptorsSame := hSt.closureDescriptorsSame
    dataSegmentsSame := hSt.dataSegmentsSame
    globalsExtend := hSt.globalsExtend
    memoryOk := ⟨fun hM => by rw [hSt.memoryShape.2.1 hM]; rfl,
      fun hN => hSt.memoryShape.2.2.1 hN,
      fun mem hMem => by
        have hEqR : mem = ResidentRuntime.residentMemory := by
          rcases hSt.memoryShape.1 with hN | hR
          · rw [hN] at hMem; cases hMem
          · rw [hR] at hMem; exact (Option.some.inj hMem).symm
        subst hEqR
        refine ⟨by decide, (fun pmMax hMax => by cases hMax), fun en hEn => ?_, fun seg hSeg => ?_⟩
        · have hEnEq : en = "memory" := Option.some.inj hEn.symm
          subst hEnEq
          rw [← Array.any_toList]
          cases hA : pm.exports.toList.any (·.toString == "memory") with
          | false => rfl
          | true =>
              obtain ⟨e, he, hEqS⟩ := List.any_eq_true.mp hA
              rcases hSt.exportsOk.2 e he with hInMExp | hInNew
              · have hMTrue : m.exports.any (·.toString == "memory") = true := by
                  rw [← Array.any_toList, List.any_eq_true]; exact ⟨e, hInMExp, hEqS⟩
                rw [hMTrue] at hExpNoMem; cases hExpNoMem
              · rw [Array.toList_map] at hInNew
                obtain ⟨nf, hnf, rfl⟩ := List.mem_map.mp hInNew
                exact absurd (beq_iff_eq.mp hEqS) (coreFamilyOfName_ne_memory (hSt.newFnsMeta nf hnf).1)
        · rw [hSt.dataSegmentsSame] at hSeg
          rcases hMMem with hMN | hMR
          · have hEmp := hFacts.noDataWithoutMem hMN
            rw [Array.isEmpty_iff] at hEmp; rw [hEmp] at hSeg; cases hSeg
          · exact (hFacts.memValid _ hMR).2.2.2 seg hSeg⟩
    exportsOk := ⟨hSt.exportsOk.1, fun e he => (hSt.exportsOk.2 e he).imp_left (hFacts.exportsInFns e)⟩
    getTagInStepsIfRewritten := fun idx h1 _ _ _ hGT _ _ => by
      apply hGetTagStep
      exact (array_contains_iff_mem m.runtimeOperations .getTag).mpr (hGT ▸ Array.getElem_mem_toList h1)
  }

theorem map_runtimeCallMap_id_of_lookup_none
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f) (xs : List Instruction)
    (hNone : ∀ op, (∃ i ∈ xs, HasRuntimeOpInstr op i) → lookup op = none) :
    xs.map f = xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons i rest =>
          rw [List.map_cons, ih (sizeOf rest) (by simp +arith) rest
            (fun op ⟨j, hj, hJ⟩ => hNone op ⟨j, List.mem_cons_of_mem _ hj, hJ⟩) rfl]
          congr 1
          have hi := hf i
          cases i with
          | call t =>
              cases t with
              | declaration _ => exact hi
              | runtime op =>
                  have hN := hNone op ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                  simp only [hN] at hi; exact hi
          | block l b =>
              rw [hi, ih (sizeOf b) (by simp +arith) b
                (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl]
          | loop l b =>
              rw [hi, ih (sizeOf b) (by simp +arith) b
                (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl]
          | ifElse t e =>
              rw [hi,
                ih (sizeOf t) (by simp +arith) t
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩) rfl,
                ih (sizeOf e) (by simp +arith) e
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩) rfl]
          | _ => exact hi

theorem checkIndex_push_runtimeImport (res : Fir.Wasm.Module) (op : RuntimeOp) :
    let res1 : Fir.Wasm.Module := { res with imports := res.imports.push (runtimeImport 0 op) }
    (∀ c, res1.checkIndex.callSignature? (.declaration c) = res.checkIndex.callSignature? (.declaration c)) ∧
    res1.checkIndex.callSignature? (.runtime op) = some op.signature ∧
    res1.globalKinds = res.globalKinds := by
  intro res1
  have hContIff : ∀ (m1 m2 : Std.HashMap Name Signature) (nm : Name),
      m1.get? nm = m2.get? nm → m1.contains nm = m2.contains nm := by
    intro m1 m2 nm hEq
    rw [← Std.HashMap.isSome_getElem?_eq_contains, ← Std.HashMap.isSome_getElem?_eq_contains,
      ← Std.HashMap.get?_eq_getElem?, ← Std.HashMap.get?_eq_getElem?, hEq]
  have hMapEq : ∀ (xs : List Fir.Wasm.Import) (m1 m2 : Std.HashMap Name Signature),
      (∀ c, m1.get? c = m2.get? c) →
      ∀ c, (xs.foldl (fun sigs imp => match imp.declaration? with | some nm => insertDeclarationCall sigs nm imp.signature | none => sigs) m1).get? c =
           (xs.foldl (fun sigs imp => match imp.declaration? with | some nm => insertDeclarationCall sigs nm imp.signature | none => sigs) m2).get? c := by
    intro xs; induction xs with
    | nil => intro m1 m2 hEq c; exact hEq c
    | cons hd tl ih =>
        intro m1 m2 hEq c
        simp only [List.foldl_cons]
        apply ih
        intro k
        cases hD : hd.declaration? with
        | none => exact hEq k
        | some nm =>
            dsimp only; unfold insertDeclarationCall
            have hC : m1.contains nm = m2.contains nm := hContIff m1 m2 nm (hEq nm)
            rw [hC]
            cases m2.contains nm with
            | true => simp only [↓reduceIte]; exact hEq k
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert]
                split
                · rfl
                · exact hEq k
  have hFnEq : ∀ (fs : List Function) (m1 m2 : Std.HashMap Name Signature),
      (∀ c, m1.get? c = m2.get? c) →
      ∀ c, (fs.foldl (fun sigs fn => insertDeclarationCall sigs fn.name fn.signature) m1).get? c =
           (fs.foldl (fun sigs fn => insertDeclarationCall sigs fn.name fn.signature) m2).get? c := by
    intro fs; induction fs with
    | nil => intro m1 m2 hEq c; exact hEq c
    | cons hd tl ih =>
        intro m1 m2 hEq c
        simp only [List.foldl_cons]
        apply ih
        intro k
        unfold insertDeclarationCall
        have hC : m1.contains hd.name = m2.contains hd.name := hContIff m1 m2 hd.name (hEq hd.name)
        rw [hC]
        cases m2.contains hd.name with
        | true => simp only [↓reduceIte]; exact hEq k
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert]
            split
            · rfl
            · exact hEq k
  refine ⟨?_, ?_, ?_⟩
  · intro c
    simp only [Module.checkIndex, CheckIndex.callSignature?, res1]
    rw [← Array.foldl_toList (xs := res.functions), ← Array.foldl_toList (xs := res.functions)]
    apply hFnEq res.functions.toList
    intro k
    rw [Array.foldl_push]; simp only [runtimeImport, Import.declaration?]
    rw [← Array.foldl_toList (xs := res.imports), ← Array.foldl_toList (xs := res.imports)]
    exact hMapEq res.imports.toList _ _ (fun _ => by simp) k
  · simp only [Module.checkIndex, CheckIndex.callSignature?, res1, Array.foldl_push,
      runtimeImport, Import.operation?, Std.HashSet.contains_insert, beq_self_eq_true,
      Bool.true_or, ↓reduceIte]
  · have hCS : ∀ name, res1.callSignature? (.declaration name) = res.callSignature? (.declaration name) := by
      intro name
      simp only [Module.callSignature?, res1]
      have hFindEq : (res.imports.push (runtimeImport 0 op)).find? (·.declaration? == some name) =
          res.imports.find? (·.declaration? == some name) := by
        rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_push, List.find?_append]
        cases res.imports.toList.find? (·.declaration? == some name) with
        | some x => rfl
        | none => simp [runtimeImport, Import.declaration?]
      rw [hFindEq]
    have hCK : res1.cacheGlobalKinds = res.cacheGlobalKinds := by
      unfold Module.cacheGlobalKinds
      dsimp only [res1]
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
          xs.foldl (fun kinds name =>
            match res1.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
            | none => kinds) acc =
          xs.foldl (fun kinds name =>
            match res.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
            | none => kinds) acc := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons hd tl ih => intro acc; simp only [List.foldl_cons, hCS hd]; exact ih _
      exact hGo res.initializers.toList #[]
    simp only [Module.globalKinds, hCK, res1]

/-- Core generic lifting lemma for any `batch1` step that rewrites function bodies via an
`IsRuntimeCallMap lookup f` and appends a fresh family `added` at `stage' > stage`.
Supports both standard steps and Stage 5 → 6 (where `35ee1743a` may introduce `.inc 1 true`). -/
theorem plan1State_step_runtimeMap_core
    {m pm pm' : Fir.Wasm.Module} {stage stage' : Nat}
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSt : Plan1State m pm stage)
    (hLt : stage < stage') (hLe13 : stage' ≤ 13)
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (added : Array Function)
    (hFnsEq : pm'.functions =
      (pm.functions.map fun fn => { fn with body := fn.body.map f }) ++ added)
    (hAddNd : (added.map (·.name)).toList.Nodup)
    (hAddMeta : ∀ af ∈ added.toList,
      coreFamilyOfName af.name = stage' ∧
      NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧
      (∀ op, (∃ i ∈ af.body, HasRuntimeOpInstr op i) →
        op = .inc 1 true ∧ stage' < 11 ∧ op ∈ pm'.runtimeOperations.toList))
    (hLookupInAdded : ∀ op nm, lookup op = some nm →
      op ∈ pm.runtimeOperations.toList →
      ∃ af ∈ added.toList, af.name = nm ∧ af.signature = op.signature)
    (hIncElim : 11 ≤ stage' → stage < 11 → .inc 1 true ∈ pm.runtimeOperations.toList →
      (lookup (.inc 1 true)).isSome = true)
    (hRtEq : pm'.runtimeOperations = plan1RtOps m stage')
    (hRtSurv : ∀ op, op ∈ pm.runtimeOperations.toList → lookup op = none → op ∈ pm'.runtimeOperations.toList)
    (hRtSubM : ∀ op, op ∈ m.runtimeOperations.toList → op ∈ pm'.runtimeOperations.toList →
      op ∈ pm.runtimeOperations.toList ∧ lookup op = none)
    (hHasIncNew : plan1ExtraInc m stage' = true →
      ∃ nf ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        ∃ i ∈ nf.body, HasRuntimeOpInstr (.inc 1 true) i)
    (hImpsEq : pm'.imports = pm'.runtimeOperations.mapIdx runtimeImport)
    (hExpNd : firstDuplicateIndexed? pm'.exports = none)
    (hExpSub : ∀ e ∈ pm'.exports.toList, e ∈ pm.exports.toList ∨ e ∈ (added.map (·.name)).toList)
    (hInits : pm'.initializers = pm.initializers)
    (hCD : pm'.closureDispatch = pm.closureDispatch)
    (hCDesc : pm'.closureDescriptors = pm.closureDescriptors)
    (hDS : pm'.dataSegments = pm.dataSegments)
    (hGlobs : ∃ extra : Array GlobalDecl, pm'.globals = pm.globals ++ extra ∧
      ∀ g ∈ extra.toList, g.kind.valueType = g.init.valueType)
    (hMem : (pm'.memory = pm.memory ∨ pm'.memory = some ResidentRuntime.residentMemory) ∧
      (4 ≤ stage' → pm'.memory = some ResidentRuntime.residentMemory))
    (hAddValid : ∀ (res : Fir.Wasm.Module),
      (∀ fn ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
      (∀ fn ∈ m.functions.toList,
        res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
      (∀ op, (∃ nf ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        ∃ i ∈ nf.body, HasRuntimeOpInstr op i) →
        res.checkIndex.callSignature? (.runtime op) = some op.signature) →
      (pm'.memory.isSome = true → res.memory.isSome = true) →
      (∀ (gIdx : Nat) (k : AbiKind), pm'.globalKinds[gIdx]? = some k → res.globalKinds[gIdx]? = some k) →
      ∀ af ∈ added.toList, validateFunctionWithIndex res.checkIndex res af = .ok ())
    (hAllocPres : stage < 4 → 4 ≤ stage' →
      ∃ frontierIdx,
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.frontierName ∧
          f.signature = { params := #[], results := #[.uint32] } ∧
          f.body = [.globalGet frontierIdx .uint32, .ret]) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.allocateName ∧
          f.signature = { params := #[.uint32], results := #[.uint32] }) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.recycleName ∧
          f.signature = { params := #[.uint32], results := #[] }) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.rewindName ∧
          f.signature = { params := #[.uint32], results := #[] }) ∧
        pm'.globalKinds[frontierIdx]? = some .uint32 ∧ m.cacheGlobalCount ≤ frontierIdx)
    (hCloPres : stage' = 5 →
      m.runtimeOperations.any rrIsClosureAppOp = true →
      2 ≤ pm'.globals.size ∧
      pm'.globals.extract (pm'.globals.size - 2) pm'.globals.size = rrClosureAppGlobalDecls) :
    Plan1State m pm' stage' := by
  have hPrefLe : m.functions.size + 1 ≤ pm'.functions.size := by
    rw [hFnsEq]; simp; have := hSt.prefixSizeLe; omega
  have hExtEq : pm'.functions.extract (m.functions.size + 1) pm'.functions.size =
      ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
        fun fn => { fn with body := fn.body.map f }) ++ added := by
    rw [hFnsEq]
    apply Array.ext (by simp only [Array.size_extract, Array.size_append, Array.size_map]; have := hSt.prefixSizeLe; omega)
    intro i h1 h2
    simp only [Array.getElem_extract, Array.size_append, Array.size_map] at h1 h2 ⊢
    by_cases hInOld : i < pm.functions.size - (m.functions.size + 1)
    · have hL1 : m.functions.size + 1 + i < (pm.functions.map fun fn => { fn with body := fn.body.map f }).size := by
        simp; omega
      have hL2 : i < ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
          fun fn => { fn with body := fn.body.map f }).size := by
        simp only [Array.size_map, Array.size_extract]; omega
      rw [Array.getElem_append_left hL1, Array.getElem_append_left hL2,
        Array.getElem_map, Array.getElem_map, Array.getElem_extract]
    · have hGe1 : (pm.functions.map fun fn => { fn with body := fn.body.map f }).size ≤ m.functions.size + 1 + i := by
        simp; omega
      have hGe2 : ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
          fun fn => { fn with body := fn.body.map f }).size ≤ i := by
        simp only [Array.size_map, Array.size_extract]; omega
      rw [Array.getElem_append_right hGe1, Array.getElem_append_right hGe2]
      congr 1; simp only [Array.size_map, Array.size_extract]; have := hSt.prefixSizeLe; omega
  have hMemMono : pm.memory.isSome = true → pm'.memory.isSome = true := by
    intro hM; rcases hMem.1 with hEq | hR
    · rw [hEq]; exact hM
    · rw [hR]; rfl
  obtain ⟨extra, hGlobEq, hExtraValid⟩ := hGlobs
  have hGlobMono : ∀ (gIdx : Nat) (k : AbiKind), pm.globalKinds[gIdx]? = some k → pm'.globalKinds[gIdx]? = some k := by
    intro gIdx k hG
    have hCK : pm'.cacheGlobalKinds = pm.cacheGlobalKinds := by
      have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
      have hFnNd : (m.functions.map (·.name)).toList.Nodup :=
        firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
      have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
        imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
      have hPmCK := plan1State_cacheGlobalKinds hVal hNoExt hSt
      rw [hPmCK]
      have hCS : ∀ init ∈ m.initializers.toList,
          pm'.callSignature? (.declaration init) = m.callSignature? (.declaration init) := by
        intro init hInit
        obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
        have hMImpNone : m.imports.find? (·.declaration? == some init) = none := by
          rw [hMImps, ← Array.find?_toList, List.find?_eq_none]
          intro imp hImp; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hImp
          simp [runtimeImport, Import.declaration?]
        have hPm'ImpNone : pm'.imports.find? (·.declaration? == some init) = none := by
          rw [hImpsEq, ← Array.find?_toList, List.find?_eq_none]
          intro imp hImp; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hImp
          simp [runtimeImport, Import.declaration?]
        have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
        rw [hDeclM] at hSig
        cases hFindM : m.functions.find? (·.name == init) with
        | none => rw [hFindM] at hSig; cases hSig
        | some fnM =>
            rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
            obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
            have hi' : i < m.functions.size := hi
            have hiPm : i < pm.functions.size := by have := hSt.prefixSizeLe; omega
            have hiPm' : i < pm'.functions.size := by omega
            have hSk := hSt.skeletonsKept i hi' hiPm
            have hAt' : pm'.functions[i] = { pm.functions[i] with body := pm.functions[i].body.map f } := by
              simp only [hFnsEq]; rw [Array.getElem_append_left (by simp; exact hiPm), Array.getElem_map]
            have hFindPm' : pm'.functions.find? (·.name == init) = some pm'.functions[i] := by
              rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
              refine ⟨by rw [hAt']; dsimp only; rw [hSk.1]; subst hGetM; exact hNmM, i, hiPm', rfl, fun j hj => ?_⟩
              have hj' : j < m.functions.size := by omega
              have hjPm : j < pm.functions.size := by have := hSt.prefixSizeLe; omega
              have hSkJ := hSt.skeletonsKept j hj' hjPm
              have hAtJ : pm'.functions[j] = { pm.functions[j] with body := pm.functions[j].body.map f } := by
                simp only [hFnsEq]; rw [Array.getElem_append_left (by simp; exact hjPm), Array.getElem_map]
              rw [Array.getElem_toList, hAtJ]; dsimp only; rw [hSkJ.1]
              exact hPrevM j hj
            have hFindM' : m.functions.find? (·.name == init) = some m.functions[i] := by
              rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
              exact ⟨by subst hGetM; exact hNmM, i, hi', rfl, hPrevM⟩
            simp only [Module.callSignature?, hPm'ImpNone, hMImpNone, hFindPm', hFindM', Option.map_some]
            congr 1; rw [hAt']; simp [Function.signature, hSk.2.1, hSk.2.2.1]
      unfold Module.cacheGlobalKinds
      rw [hInits, hSt.initializersSame, ← Array.foldl_toList, ← Array.foldl_toList]
      have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
          (∀ x ∈ xs, pm'.callSignature? (.declaration x) = m.callSignature? (.declaration x)) →
          xs.foldl (fun kinds name =>
            match pm'.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
            | none => kinds) acc =
          xs.foldl (fun kinds name =>
            match m.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
            | none => kinds) acc := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons hd tl ih => intro acc hEq; simp only [List.foldl_cons, hEq hd List.mem_cons_self]; exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
      exact hGo m.initializers.toList #[] hCS
    simp only [Module.globalKinds, hCK, hGlobEq, Array.map_append] at hG ⊢
    by_cases hLt : gIdx < pm.cacheGlobalKinds.size
    · rw [Array.getElem?_append_left hLt] at hG ⊢; exact hG
    · have hGe : pm.cacheGlobalKinds.size ≤ gIdx := Nat.le_of_not_lt hLt
      rw [Array.getElem?_append_right hGe] at hG ⊢
      have hSub : gIdx - pm.cacheGlobalKinds.size < (pm.globals.map (·.kind)).size := by
        cases h0 : (pm.globals.map (·.kind))[gIdx - pm.cacheGlobalKinds.size]? with
        | none => rw [h0] at hG; cases hG
        | some _ => exact (Array.getElem?_eq_some_iff.mp h0).1
      rw [Array.getElem?_append_left hSub]; exact hG
  refine {
    prefixSizeLe := hPrefLe
    skeletonsKept := fun i h1 h2 => by
      have hiPm : i < pm.functions.size := by have := hSt.prefixSizeLe; omega
      have hSk := hSt.skeletonsKept i h1 hiPm
      have hAt : pm'.functions[i] = { pm.functions[i] with body := pm.functions[i].body.map f } := by
        simp only [hFnsEq]
        rw [Array.getElem_append_left (by simp; exact hiPm), Array.getElem_map]
      rw [hAt, hSk.2.2.2.2]
      exact ⟨hSk.1, hSk.2.1, hSk.2.2.1, hSk.2.2.2.1, rfl⟩
    probeKept := by
      obtain ⟨hP, hPNm, hPLen, hPIdx⟩ := hSt.probeKept
      have hP' : m.functions.size < pm'.functions.size := by omega
      have hProbeAt : pm'.functions[m.functions.size] =
          { pm.functions[m.functions.size] with body := pm.functions[m.functions.size].body.map f } := by
        simp only [hFnsEq]
        rw [Array.getElem_append_left (by simp; exact hP), Array.getElem_map]
      refine ⟨hP', by rw [hProbeAt]; exact hPNm, by rw [hProbeAt]; simpa using hPLen, fun idx h1 h2 => ?_⟩
      have h2Old : idx < pm.functions[m.functions.size].body.length := by
        rw [hProbeAt] at h2; simpa using h2
      obtain ⟨bd, hBlk, hLab, hNoC, hOpIn, hDisj⟩ := hPIdx idx h1 h2Old
      have hBlk' : pm'.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) (bd.map f) := by
        have hBodyAt : pm'.functions[m.functions.size].body = pm.functions[m.functions.size].body.map f :=
          congrArg Function.body hProbeAt
        simp only [hBodyAt, List.getElem_map, hBlk]; exact hf (.block (rlRewriteProbeLabel idx) bd)
      refine ⟨bd.map f, hBlk', by rw [collectLabels_map_runtimeCallMap lookup f hf, hLab],
        noCacheGlobal_map_runtimeCallMap lookup f hf _ bd hNoC, ?_, ?_⟩
      · intro op' hHas
        obtain ⟨hN, k, hk, hK⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op' bd).mp hHas
        have ⟨hEqOp, hInPm⟩ := hOpIn op' ⟨k, hk, hK⟩
        exact ⟨hEqOp, hRtSurv op' hInPm hN⟩
      · rcases hDisj with rfl | ⟨hNotInPm, hPolyOld⟩
        · have hInPm : m.runtimeOperations[idx] ∈ pm.runtimeOperations.toList :=
            (hOpIn m.runtimeOperations[idx] ⟨.call (.runtime m.runtimeOperations[idx]), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩).2
          cases hL : lookup m.runtimeOperations[idx] with
          | none =>
              left
              rw [List.map_cons, List.map_nil]
              have hCall := hf (.call (.runtime m.runtimeOperations[idx]))
              simp only [hL] at hCall; rw [hCall]
          | some nm =>
              right
              have hCall := hf (.call (.runtime m.runtimeOperations[idx]))
              simp only [hL] at hCall
              have hMapEq : ([.call (.runtime m.runtimeOperations[idx])]).map f = [.call (.declaration nm)] := by
                rw [List.map_cons, List.map_nil, hCall]
              rw [hMapEq]
              refine ⟨(fun hIn' => by
                have hN := (hRtSubM _ (Array.getElem_mem_toList h1) hIn').2; rw [hL] at hN; cases hN), ?_⟩
              intro fn' res hNewS _ _ _ _
              obtain ⟨af, haf, hAfNm, hAfSig⟩ := hLookupInAdded m.runtimeOperations[idx] nm hL hInPm
              have hAfInNew : af ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                rw [hExtEq, Array.toList_append]; exact List.mem_append_right _ haf
              have hSig := hNewS af hAfInNew
              rw [hAfNm, hAfSig] at hSig
              exact stackPolymorphicFor_call_decl (validationContext res.checkIndex res fn')
                m.runtimeOperations[idx].signature nm (by simpa [validationContext, CheckContext.callSignature?] using hSig)
        · right
          have hNoRt : ∀ x ∈ bd, NoRuntimeOpInstr x := by
            intro x hx
            have hNoOp : ∀ op', ¬ HasRuntimeOpInstr op' x := fun op' hOp =>
              hNotInPm ((hOpIn op' ⟨x, hx, hOp⟩).1 ▸ (hOpIn op' ⟨x, hx, hOp⟩).2)
            clear hx
            induction hSzX : sizeOf x using Nat.strongRecOn generalizing x with
            | _ szX ihX =>
                subst hSzX
                cases x with
                | call t =>
                    cases t with
                    | declaration _ => unfold NoRuntimeOpInstr; trivial
                    | runtime op0 => exact absurd (by simp [HasRuntimeOpInstr]) (hNoOp op0)
                | block l b =>
                    unfold NoRuntimeOpInstr; intro y hy
                    exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.block.sizeOf_spec]; omega)
                      y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact ⟨y, hy, hY⟩)) rfl
                | loop l b =>
                    unfold NoRuntimeOpInstr; intro y hy
                    exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.loop.sizeOf_spec]; omega)
                      y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact ⟨y, hy, hY⟩)) rfl
                | ifElse t e =>
                    unfold NoRuntimeOpInstr; constructor
                    · intro y hy
                      exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
                        y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact Or.inl ⟨y, hy, hY⟩)) rfl
                    · intro y hy
                      exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
                        y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact Or.inr ⟨y, hy, hY⟩)) rfl
                | _ => unfold NoRuntimeOpInstr; trivial
          rw [noRuntimeOp_map_runtimeCallMap_id lookup f hf bd hNoRt]
          refine ⟨fun hIn' => hNotInPm (hRtSubM _ (Array.getElem_mem_toList h1) hIn').1, fun fn' res hNewS hRtS hMemR hGlobR hGTLoc => ?_⟩
          apply hPolyOld fn' res
          · intro c hc
            have hCInNew : { c with body := c.body.map f } ∈
                (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
              rw [hExtEq, Array.toList_append, Array.toList_map]
              exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
            exact hNewS { c with body := c.body.map f } hCInNew
          · exact hRtS
          · exact fun h => hMemR (hMemMono h)
          · exact fun gIdx k hg => hGlobR gIdx k (hGlobMono gIdx k hg)
          · exact hGTLoc
    newFnsNodup := by
      rw [hExtEq, Array.map_append, Array.toList_append, List.nodup_append]
      have hOldMap : (((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
          fun fn => { fn with body := fn.body.map f }).map (·.name)) =
          (pm.functions.extract (m.functions.size + 1) pm.functions.size).map (·.name) := by
        apply Array.ext (by simp); intro i h1 h2; simp
      rw [hOldMap]
      refine ⟨hSt.newFnsNodup, hAddNd, fun a ha b hb hEq => ?_⟩
      subst hEq
      rw [Array.toList_map] at ha hb
      obtain ⟨nf, hnf, rfl⟩ := List.mem_map.mp ha
      obtain ⟨af, haf, hNm⟩ := List.mem_map.mp hb
      have hLe := (hSt.newFnsMeta nf hnf).2.1
      have hEqF := (hAddMeta af haf).1
      rw [hNm] at hEqF; omega
    newFnsMeta := by
      intro nf hnf
      rw [hExtEq, Array.toList_append, List.mem_append] at hnf
      rcases hnf with hOld | hNew
      · rw [Array.toList_map] at hOld
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hOld
        obtain ⟨hGe1, hLeS, hNoC, hRtO⟩ := hSt.newFnsMeta o ho
        dsimp only
        refine ⟨hGe1, by omega, noCacheGlobal_map_runtimeCallMap lookup f hf _ o.body hNoC, fun op hHas => ?_⟩
        obtain ⟨hN, i, hi, hI⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op o.body).mp hHas
        obtain ⟨rfl, hSLt11, hInPm⟩ := hRtO op ⟨i, hi, hI⟩
        refine ⟨rfl, ?_, hRtSurv (.inc 1 true) hInPm hN⟩
        by_cases hLt11 : stage' < 11
        · exact hLt11
        · have hSome := hIncElim (by omega) hSLt11 hInPm
          rw [hN] at hSome; cases hSome
      · obtain ⟨hFam, hNoC, hRtA⟩ := hAddMeta nf hNew
        exact ⟨by omega, by omega, hNoC, hRtA⟩
    newFnsValid := by
      intro res hNewS hMS hRtS hMemR hGlobR nf hnf
      rw [hExtEq, Array.toList_append, List.mem_append] at hnf
      rcases hnf with hOld | hNew
      · rw [Array.toList_map] at hOld
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hOld
        cases hLI : lookup (.inc 1 true) with
        | none =>
            have hNoRew : ∀ op, (∃ i ∈ o.body, HasRuntimeOpInstr op i) → lookup op = none := by
              intro op hIn
              obtain ⟨rfl, _, _⟩ := (hSt.newFnsMeta o ho).2.2.2 op hIn
              exact hLI
            have hEqBody : o.body.map f = o.body := map_runtimeCallMap_id_of_lookup_none lookup f hf o.body hNoRew
            have hSelfEq : ({ o with body := o.body.map f } : Function) = o := by cases o; simp [hEqBody]
            rw [hSelfEq]
            apply hSt.newFnsValid res
            · intro fn hfn
              have hIn : { fn with body := fn.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                rw [hExtEq, Array.toList_append, Array.toList_map]
                exact List.mem_append_left _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
              exact hNewS { fn with body := fn.body.map f } hIn
            · exact hMS
            · intro op ⟨nf0, hnf0, i, hi, hI⟩
              obtain ⟨rfl, _, _⟩ := (hSt.newFnsMeta nf0 hnf0).2.2.2 op ⟨i, hi, hI⟩
              have hInNew0 : { nf0 with body := nf0.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                rw [hExtEq, Array.toList_append, Array.toList_map]
                exact List.mem_append_left _ (List.mem_map.mpr ⟨nf0, hnf0, rfl⟩)
              have hHas' := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf (.inc 1 true) nf0.body).mpr ⟨hLI, i, hi, hI⟩
              exact hRtS (.inc 1 true) ⟨_, hInNew0, hHas'⟩
            · exact fun h => hMemR (hMemMono h)
            · exact fun gIdx k hg => hGlobR gIdx k (hGlobMono gIdx k hg)
            · exact ho
        | some nmInc =>
            let res1 : Fir.Wasm.Module := { res with imports := res.imports.push (runtimeImport 0 (.inc 1 true)) }
            have hIdx1 := checkIndex_push_runtimeImport res (.inc 1 true)
            have hVal1 : validateFunctionWithIndex res1.checkIndex res1 o = .ok () := by
              apply hSt.newFnsValid res1
              · intro fn hfn
                rw [hIdx1.1]
                have hIn : { fn with body := fn.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                  rw [hExtEq, Array.toList_append, Array.toList_map]
                  exact List.mem_append_left _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
                exact hNewS { fn with body := fn.body.map f } hIn
              · intro fn hfn; rw [hIdx1.1]; exact hMS fn hfn
              · intro op ⟨nf0, hnf0, i, hi, hI⟩
                obtain ⟨rfl, _, _⟩ := (hSt.newFnsMeta nf0 hnf0).2.2.2 op ⟨i, hi, hI⟩
                exact hIdx1.2.1
              · exact fun h => hMemR (hMemMono h)
              · intro gIdx k hg; rw [hIdx1.2.2]; exact hGlobR gIdx k (hGlobMono gIdx k hg)
              · exact ho
            apply validateFunction_runtimeCallMap lookup f hf res1 res o
            · exact id
            · intro gIdx k h; rw [← hIdx1.2.2]; exact h
            · intro c s hS; rw [← hIdx1.1]; exact hS
            · intro op s hIn hN _
              obtain ⟨rfl, _, _⟩ := (hSt.newFnsMeta o ho).2.2.2 op hIn
              rw [hLI] at hN; cases hN
            · intro op nm s hIn hS hSig1
              obtain ⟨rfl, _, hInPm⟩ := (hSt.newFnsMeta o ho).2.2.2 op hIn
              have hNmEq : nm = nmInc := Option.some.inj (hS.symm.trans hLI)
              subst hNmEq
              have hSEq : s = (RuntimeOp.inc 1 true).signature := Option.some.inj (hSig1.symm.trans hIdx1.2.1)
              subst hSEq
              obtain ⟨af, haf, hAfNm, hAfSig⟩ := hLookupInAdded (.inc 1 true) nm hLI hInPm
              have hAfInNew : af ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                rw [hExtEq, Array.toList_append]; exact List.mem_append_right _ haf
              have hResSig := hNewS af hAfInNew
              rw [hAfNm, hAfSig] at hResSig
              exact hResSig
            · exact hVal1
      · exact hAddValid res hNewS hMS hRtS hMemR hGlobR nf hNew
    importsEq := hImpsEq
    mRtNodup := hSt.mRtNodup
    rtOpsEq := hRtEq
    rtOpsInProbe := fun op hOp hInM => by
      obtain ⟨hInPm, hN⟩ := hRtSubM op hInM hOp
      obtain ⟨idx, h1, hP, h2, hOpEq, hBlk⟩ := hSt.rtOpsInProbe op hInPm hInM
      have hP' : m.functions.size < pm'.functions.size := by omega
      have hProbeAt : pm'.functions[m.functions.size] =
          { pm.functions[m.functions.size] with body := pm.functions[m.functions.size].body.map f } := by
        simp only [hFnsEq]
        rw [Array.getElem_append_left (by simp; exact hP), Array.getElem_map]
      have hBodyAt : pm'.functions[m.functions.size].body = pm.functions[m.functions.size].body.map f :=
        congrArg Function.body hProbeAt
      refine ⟨idx, h1, hP', by rw [hBodyAt]; simpa using h2, hOpEq, ?_⟩
      simp only [hBodyAt, List.getElem_map, hBlk]
      have h1B := hf (.block (rlRewriteProbeLabel idx) [.call (.runtime op)])
      have h2B := hf (.call (.runtime op))
      simp only [hN] at h2B
      rw [h1B, List.map_cons, List.map_nil, h2B]
    hasIncInNewFns := hHasIncNew
    exportsOk := ⟨hExpNd, fun e he => by
      rcases hExpSub e he with hOldE | hNewE
      · rcases hSt.exportsOk.2 e hOldE with hM | hOldNew
        · exact Or.inl hM
        · right
          rw [hExtEq, Array.map_append, Array.toList_append, List.mem_append]
          left
          have hMapEq : (((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
              fun fn => { fn with body := fn.body.map f }).map (·.name)) =
              (pm.functions.extract (m.functions.size + 1) pm.functions.size).map (·.name) := by
            apply Array.ext (by simp); intro i _ _; simp
          rw [hMapEq]; exact hOldNew
      · right; rw [hExtEq, Array.map_append, Array.toList_append]; exact List.mem_append_right _ hNewE⟩
    initializersSame := hInits.trans hSt.initializersSame
    closureDispatchSame := hCD.trans hSt.closureDispatchSame
    closureDescriptorsSame := hCDesc.trans hSt.closureDescriptorsSame
    dataSegmentsSame := hDS.trans hSt.dataSegmentsSame
    globalsExtend := ⟨by rw [hGlobEq]; simp; have := hSt.globalsExtend.1; omega,
      fun i hi => by
        rw [hGlobEq, Array.getElem?_append_left (by have := hSt.globalsExtend.1; omega)]
        exact hSt.globalsExtend.2.1 i hi,
      fun g hg => by
        rw [hGlobEq, Array.toList_append, List.mem_append] at hg
        rcases hg with hOld | hEx
        · exact hSt.globalsExtend.2.2 g hOld
        · exact hExtraValid g hEx⟩
    memoryShape := ⟨(by rcases hMem.1 with hEq | hR; rw [hEq]; exact hSt.memoryShape.1; exact Or.inr hR),
      (fun hM => by rcases hMem.1 with hEq | hR; rw [hEq]; exact hSt.memoryShape.2.1 hM; exact hR),
      (fun hN => by
        rw [hDS]
        rcases hMem.1 with hEq | hR
        · exact hSt.memoryShape.2.2.1 (hEq ▸ hN)
        · rw [hR] at hN; cases hN),
      hMem.2⟩
    allocatorPresent := fun h4 => by
      by_cases hS4 : 4 ≤ stage
      · obtain ⟨fIdx, ⟨fFr, hFrIn, hFrNm, hFrSig, hFrBd⟩, ⟨fAl, hAlIn, hAlNm, hAlSig⟩,
          ⟨fRc, hRcIn, hRcNm, hRcSig⟩, ⟨fRw, hRwIn, hRwNm, hRwSig⟩, hFG, hFGe⟩ := hSt.allocatorPresent hS4
        have hMapIn : ∀ g ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
            { g with body := g.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
          intro g hg; rw [hExtEq, Array.toList_append, Array.toList_map]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
        refine ⟨fIdx, ⟨_, hMapIn fFr hFrIn, hFrNm, hFrSig, ?_⟩,
          ⟨_, hMapIn fAl hAlIn, hAlNm, hAlSig⟩,
          ⟨_, hMapIn fRc hRcIn, hRcNm, hRcSig⟩,
          ⟨_, hMapIn fRw hRwIn, hRwNm, hRwSig⟩, hGlobMono fIdx .uint32 hFG, hFGe⟩
        dsimp only; rw [hFrBd, List.map_cons, List.map_cons, List.map_nil, hf (.globalGet fIdx .uint32), hf .ret]
      · exact hAllocPres (by omega) h4
    closureGlobalsPresent := hCloPres
  }

/-- Standard `plan1State_step_runtimeMap` for all steps except Stage 5 → 6 (where `35ee1743a`
may introduce `.inc 1 true`). -/
theorem plan1State_step_runtimeMap
    {m pm pm' : Fir.Wasm.Module} {stage stage' : Nat}
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSt : Plan1State m pm stage)
    (hLt : stage < stage') (hLe13 : stage' ≤ 13)
    (hNot56 : stage < 6 → stage' < 6)
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (added : Array Function)
    (hFnsEq : pm'.functions =
      (pm.functions.map fun fn => { fn with body := fn.body.map f }) ++ added)
    (hAddNd : (added.map (·.name)).toList.Nodup)
    (hAddMeta : ∀ af ∈ added.toList,
      coreFamilyOfName af.name = stage' ∧
      NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧
      (∀ op, (∃ i ∈ af.body, HasRuntimeOpInstr op i) →
        op = .inc 1 true ∧ stage' < 11 ∧ op ∈ pm'.runtimeOperations.toList))
    (hLookupInAdded : ∀ op nm, lookup op = some nm →
      op ∈ pm.runtimeOperations.toList →
      ∃ af ∈ added.toList, af.name = nm ∧ af.signature = op.signature)
    (hIncElim : 11 ≤ stage' → stage < 11 → .inc 1 true ∈ pm.runtimeOperations.toList →
      (lookup (.inc 1 true)).isSome = true)
    (hIncKeep : plan1ExtraInc m stage = true → stage' < 11 → lookup (.inc 1 true) = none)
    (hRtEq : pm'.runtimeOperations = pm.runtimeOperations.filter (fun op => (lookup op).isNone))
    (hKeepEq : ∀ op ∈ m.runtimeOperations.toList,
      (plan1Keep stage op && (lookup op).isNone) = plan1Keep stage' op)
    (hImpsEq : pm'.imports = pm'.runtimeOperations.mapIdx runtimeImport)
    (hExpNd : firstDuplicateIndexed? pm'.exports = none)
    (hExpSub : ∀ e ∈ pm'.exports.toList, e ∈ pm.exports.toList ∨ e ∈ (added.map (·.name)).toList)
    (hInits : pm'.initializers = pm.initializers)
    (hCD : pm'.closureDispatch = pm.closureDispatch)
    (hCDesc : pm'.closureDescriptors = pm.closureDescriptors)
    (hDS : pm'.dataSegments = pm.dataSegments)
    (hGlobs : ∃ extra : Array GlobalDecl, pm'.globals = pm.globals ++ extra ∧
      ∀ g ∈ extra.toList, g.kind.valueType = g.init.valueType)
    (hMem : (pm'.memory = pm.memory ∨ pm'.memory = some ResidentRuntime.residentMemory) ∧
      (4 ≤ stage' → pm'.memory = some ResidentRuntime.residentMemory))
    (hAddValid : ∀ (res : Fir.Wasm.Module),
      (∀ fn ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
      (∀ fn ∈ m.functions.toList,
        res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
      (∀ op, (∃ nf ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        ∃ i ∈ nf.body, HasRuntimeOpInstr op i) →
        res.checkIndex.callSignature? (.runtime op) = some op.signature) →
      (pm'.memory.isSome = true → res.memory.isSome = true) →
      (∀ (gIdx : Nat) (k : AbiKind), pm'.globalKinds[gIdx]? = some k → res.globalKinds[gIdx]? = some k) →
      ∀ af ∈ added.toList, validateFunctionWithIndex res.checkIndex res af = .ok ())
    (hAllocPres : stage < 4 → 4 ≤ stage' →
      ∃ frontierIdx,
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.frontierName ∧
          f.signature = { params := #[], results := #[.uint32] } ∧
          f.body = [.globalGet frontierIdx .uint32, .ret]) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.allocateName ∧
          f.signature = { params := #[.uint32], results := #[.uint32] }) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.recycleName ∧
          f.signature = { params := #[.uint32], results := #[] }) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.rewindName ∧
          f.signature = { params := #[.uint32], results := #[] }) ∧
        pm'.globalKinds[frontierIdx]? = some .uint32 ∧ m.cacheGlobalCount ≤ frontierIdx)
    (hCloPres : stage' = 5 →
      m.runtimeOperations.any rrIsClosureAppOp = true →
      2 ≤ pm'.globals.size ∧
      pm'.globals.extract (pm'.globals.size - 2) pm'.globals.size = rrClosureAppGlobalDecls) :
    Plan1State m pm' stage' := by
  have hRtPlan : pm'.runtimeOperations = plan1RtOps m stage' := by
    rw [hRtEq, hSt.rtOpsEq]
    refine plan1RtOps_filter_eq m (fun op => (lookup op).isNone) hLt hNot56 hKeepEq
      (fun hE hLt11 => by rw [hIncKeep hE hLt11]; rfl)
      (fun hE hGe11 => by
        have hSLt11 : stage < 11 := by
          by_cases hLt11 : stage < 11
          · exact hLt11
          · have := plan1ExtraInc_false_of_ge11 m (stage := stage) (by omega); rw [this] at hE; cases hE
        have hInPm : RuntimeOp.inc 1 true ∈ pm.runtimeOperations.toList := by
          rw [hSt.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inr ⟨hE, rfl⟩
        have hSome := hIncElim hGe11 hSLt11 hInPm
        cases hL : lookup (.inc 1 true) with
        | none => rw [hL] at hSome; cases hSome
        | some _ => rfl)
  refine plan1State_step_runtimeMap_core hVal hNoExt hSt hLt hLe13 lookup f hf added hFnsEq
    hAddNd hAddMeta hLookupInAdded hIncElim hRtPlan
    (fun op hInPm hN => by rw [hRtEq, Array.toList_filter, List.mem_filter]; exact ⟨hInPm, by rw [hN]; rfl⟩)
    (fun op _ hInPm' => by rw [hRtEq, Array.toList_filter, List.mem_filter, Option.isNone_iff_eq_none] at hInPm'; exact hInPm')
    (fun hE' => by
      have hLt11' : stage' < 11 := by
        by_cases hLt11 : stage' < 11
        · exact hLt11
        · have := plan1ExtraInc_false_of_ge11 m (stage := stage') (by omega); rw [this] at hE'; cases hE'
      have hGe6' : 6 ≤ stage' := by
        by_cases hGe6 : 6 ≤ stage'
        · exact hGe6
        · have := plan1ExtraInc_false_of_lt6 m (stage := stage') (by omega); rw [this] at hE'; cases hE'
      have hGe6 : 6 ≤ stage := by
        by_cases hGe : 6 ≤ stage
        · exact hGe
        · have := hNot56 (by omega); omega
      have hE : plan1ExtraInc m stage = true := by
        rw [plan1ExtraInc_same_of_range m ⟨hGe6, by omega⟩ ⟨hGe6', hLt11'⟩]; exact hE'
      obtain ⟨nf, hnf, i, hi, hHas⟩ := hSt.hasIncInNewFns hE
      have hInExt' : { nf with body := nf.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hnf
        have hPre := hSt.prefixSizeLe
        have hkLt : k < pm.functions.size - (m.functions.size + 1) := by simpa [Array.size_extract] using hk
        rw [Array.mem_toList_iff, Array.mem_iff_getElem]
        refine ⟨k, by rw [hFnsEq]; simp only [Array.size_extract, Array.size_append, Array.size_map, Nat.min_self]; omega, ?_⟩
        rw [Array.getElem_extract, array_getElem_eq_of_eq hFnsEq _ _ (by simp; omega),
          Array.getElem_append_left (by simp; omega), Array.getElem_map]
        simp [Array.getElem_extract]
      obtain ⟨j, hj, hJ⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf (.inc 1 true) nf.body).mpr
        ⟨hIncKeep hE hLt11', i, hi, hHas⟩
      exact ⟨{ nf with body := nf.body.map f }, hInExt', j, hj, hJ⟩)
    hImpsEq hExpNd hExpSub hInits hCD hCDesc hDS hGlobs hMem hAddValid hAllocPres hCloPres

/-! ### Decidable `NoRuntimeOp` / `NoGlobalAccess` Checkers, `collectRuntimeOps` Exact Order & `batch1` Steps 1–5 -/

def noRuntimeOpBool : Instruction → Bool
  | .call (.runtime _) => false
  | .block _ b | .loop _ b => b.all noRuntimeOpBool
  | .ifElse t e => t.all noRuntimeOpBool && e.all noRuntimeOpBool
  | _ => true
termination_by i => sizeOf i
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_›
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at *
    omega

theorem noRuntimeOp_of_bool (i : Instruction) (h : noRuntimeOpBool i = true) :
    NoRuntimeOpInstr i := by
  induction hSz : sizeOf i using Nat.strongRecOn generalizing i with
  | _ _ ih =>
      subst hSz; unfold NoRuntimeOpInstr
      cases i with
      | call t => cases t with | declaration _ => trivial | runtime _ => unfold noRuntimeOpBool at h; cases h
      | block _ b =>
          unfold noRuntimeOpBool at h; intro y hy
          exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.block.sizeOf_spec]; omega)
            y (List.all_eq_true.mp h y hy) rfl
      | loop _ b =>
          unfold noRuntimeOpBool at h; intro y hy
          exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.loop.sizeOf_spec]; omega)
            y (List.all_eq_true.mp h y hy) rfl
      | ifElse t e =>
          unfold noRuntimeOpBool at h; rw [Bool.and_eq_true] at h
          exact ⟨fun y hy => ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
              y (List.all_eq_true.mp h.1 y hy) rfl,
            fun y hy => ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
              y (List.all_eq_true.mp h.2 y hy) rfl⟩
      | _ => trivial

theorem noRuntimeOp_not_hasRuntimeOp (x : Instruction) (hN : NoRuntimeOpInstr x) (op : RuntimeOp) :
    ¬ HasRuntimeOpInstr op x := by
  intro hX
  induction hSz : sizeOf x using Nat.strongRecOn generalizing x with
  | _ _ ih =>
      subst hSz; unfold NoRuntimeOpInstr at hN
      cases x with
      | call t => cases t with | declaration _ => simp [HasRuntimeOpInstr] at hX | runtime _ => cases hN
      | block _ b =>
          unfold HasRuntimeOpInstr at hX; obtain ⟨y, hy, hY⟩ := hX
          exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.block.sizeOf_spec]; omega)
            y (hN y hy) hY rfl
      | loop _ b =>
          unfold HasRuntimeOpInstr at hX; obtain ⟨y, hy, hY⟩ := hX
          exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.loop.sizeOf_spec]; omega)
            y (hN y hy) hY rfl
      | ifElse t e =>
          unfold HasRuntimeOpInstr at hX; rcases hX with ⟨y, hy, hY⟩ | ⟨y, hy, hY⟩
          · exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
              y (hN.1 y hy) hY rfl
          · exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
              y (hN.2 y hy) hY rfl
      | _ => simp [HasRuntimeOpInstr] at hX

def noGlobalAccessBool : Instruction → Bool
  | .globalGet _ _ | .globalSet _ _ => false
  | .block _ b | .loop _ b => b.all noGlobalAccessBool
  | .ifElse t e => t.all noGlobalAccessBool && e.all noGlobalAccessBool
  | _ => true
termination_by i => sizeOf i
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_›
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at *
    omega

theorem noCacheGlobal_of_noGlobalAccess (c : Nat) (xs : List Instruction)
    (h : xs.all noGlobalAccessBool = true) : NoCacheGlobalAccessInInstrs c xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => unfold NoCacheGlobalAccessInInstrs; trivial
      | cons i rest =>
          rw [List.all_cons, Bool.and_eq_true] at h
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest h.2 rfl⟩
          have h1 := h.1
          cases i with
          | globalGet _ _ | globalSet _ _ => unfold noGlobalAccessBool at h1; cases h1
          | block _ b => unfold noGlobalAccessBool at h1; exact ih (sizeOf b) (by simp +arith) b h1 rfl
          | loop _ b => unfold noGlobalAccessBool at h1; exact ih (sizeOf b) (by simp +arith) b h1 rfl
          | ifElse t e =>
              unfold noGlobalAccessBool at h1; rw [Bool.and_eq_true] at h1
              exact ⟨ih (sizeOf t) (by simp +arith) t h1.1 rfl, ih (sizeOf e) (by simp +arith) e h1.2 rfl⟩
          | _ => trivial

def globalIndicesGeBool (c : Nat) : Instruction → Bool
  | .globalGet idx _ | .globalSet idx _ => decide (c ≤ idx)
  | .block _ b | .loop _ b => b.all (globalIndicesGeBool c)
  | .ifElse t e => t.all (globalIndicesGeBool c) && e.all (globalIndicesGeBool c)
  | _ => true
termination_by i => sizeOf i
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_›
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at *
    omega

theorem noCacheGlobal_of_globalIndicesGeBool (c : Nat) (xs : List Instruction)
    (h : xs.all (globalIndicesGeBool c) = true) : NoCacheGlobalAccessInInstrs c xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => unfold NoCacheGlobalAccessInInstrs; trivial
      | cons i rest =>
          rw [List.all_cons, Bool.and_eq_true] at h
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest h.2 rfl⟩
          have h1 := h.1
          cases i with
          | globalGet idx _ | globalSet idx _ =>
              unfold globalIndicesGeBool at h1; exact of_decide_eq_true h1
          | block _ b => unfold globalIndicesGeBool at h1; exact ih (sizeOf b) (by simp +arith) b h1 rfl
          | loop _ b => unfold globalIndicesGeBool at h1; exact ih (sizeOf b) (by simp +arith) b h1 rfl
          | ifElse t e =>
              unfold globalIndicesGeBool at h1; rw [Bool.and_eq_true] at h1
              exact ⟨ih (sizeOf t) (by simp +arith) t h1.1 rfl, ih (sizeOf e) (by simp +arith) e h1.2 rfl⟩
          | _ => trivial

theorem normRemapInstrs_cons (gMap : Nat → Nat) (i : Instruction) (rest : List Instruction) :
    normRemapInstrs gMap (i :: rest) = normRemapInstr gMap i :: normRemapInstrs gMap rest := rfl

theorem noCacheGlobal_of_normRemap (gMap : Nat → Nat) (c : Nat) (xs : List Instruction)
    (hMap : ∀ idx, c ≤ gMap idx) :
    NoCacheGlobalAccessInInstrs c (normRemapInstrs gMap xs) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => unfold normRemapInstrs NoCacheGlobalAccessInInstrs; trivial
      | cons i rest =>
          rw [normRemapInstrs_cons]
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl⟩
          cases i with
          | globalGet idx _ | globalSet idx _ => exact hMap idx
          | block _ b => exact ih (sizeOf b) (by simp +arith) b rfl
          | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl
          | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl⟩
          | _ => trivial

theorem noRuntimeOp_of_normRemap (gMap : Nat → Nat) (xs : List Instruction)
    (h : ∀ i ∈ xs, NoRuntimeOpInstr i) :
    ∀ i ∈ normRemapInstrs gMap xs, NoRuntimeOpInstr i := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => intro _ hi; unfold normRemapInstrs at hi; cases hi
      | cons a rest =>
          intro x hx; rw [normRemapInstrs_cons, List.mem_cons] at hx
          rcases hx with rfl | hInR
          · have ha := h a List.mem_cons_self
            unfold NoRuntimeOpInstr at ha
            cases a with
            | call t => cases t with | declaration _ => unfold NoRuntimeOpInstr; trivial | runtime _ => cases ha
            | block _ b => unfold NoRuntimeOpInstr; exact ih (sizeOf b) (by simp +arith) b ha rfl
            | loop _ b => unfold NoRuntimeOpInstr; exact ih (sizeOf b) (by simp +arith) b ha rfl
            | ifElse t e =>
                unfold NoRuntimeOpInstr
                exact ⟨ih (sizeOf t) (by simp +arith) t ha.1 rfl, ih (sizeOf e) (by simp +arith) e ha.2 rfl⟩
            | _ => unfold NoRuntimeOpInstr; trivial
          · exact ih (sizeOf rest) (by simp +arith) rest (fun y hy => h y (List.mem_cons_of_mem _ hy)) rfl x hInR

theorem collectInstruction_eq_of_all_seen
    (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hSeen : ∀ op, (∃ i ∈ xs, HasRuntimeOpInstr op i) → st.2.contains op = true) :
    xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st = st := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons i rest =>
          rw [List.foldl_cons]
          have h1 : Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st i = st := by
            cases i with
            | call t =>
                cases t with
                | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; rfl
                | runtime op =>
                    unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                    have hC := hSeen op ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                    simp [hC]
            | block l b =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                exact ih (sizeOf b) (by simp +arith) b
                  (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl
            | loop l b =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                exact ih (sizeOf b) (by simp +arith) b
                  (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl
            | ifElse t e =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                rw [ih (sizeOf t) (by simp +arith) t
                  (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩) rfl]
                exact ih (sizeOf e) (by simp +arith) e
                  (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩) rfl
            | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; rfl
          rw [h1]
          exact ih (sizeOf rest) (by simp +arith) rest
            (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨j, List.mem_cons_of_mem _ hj, hJ⟩) rfl

theorem collectRuntimeOps_plan1_eq
    (m : Fir.Wasm.Module) (fns : Array Function) (keep : RuntimeOp → Bool)
    (hSz : m.functions.size + 1 ≤ fns.size)
    (hSk : ∀ (i : Nat) (_h1 : i < m.functions.size) (h2 : i < fns.size), fns[i].body = [])
    (hProbeLen : fns[m.functions.size].body.length = m.runtimeOperations.size)
    (hProbeIdx : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size) (h2 : idx < fns[m.functions.size].body.length),
      ∃ body, fns[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body ∧
        (keep m.runtimeOperations[idx] = true → body = [.call (.runtime m.runtimeOperations[idx])]) ∧
        (keep m.runtimeOperations[idx] = false → ∀ i ∈ body, NoRuntimeOpInstr i))
    (hTail : ∀ (i : Nat) (hi : i < fns.size), m.functions.size + 1 ≤ i →
      ∀ op, (∃ x ∈ fns[i].body, HasRuntimeOpInstr op x) → op ∈ (m.runtimeOperations.filter keep).toList)
    (hMRtNd : m.runtimeOperations.toList.Nodup) :
    Fir.Wasm.collectRuntimeOps fns = m.runtimeOperations.filter keep := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  dsimp only
  simp only [Array.size_empty]
  rw [← Array.foldl_toList (xs := fns)]
  have hSplit : fns.toList = (fns.toList.take m.functions.size) ++
      [fns[m.functions.size]] ++ (fns.toList.drop (m.functions.size + 1)) := by
    have hP : m.functions.size < fns.toList.length := by simp; omega
    have h1 := (List.take_append_drop m.functions.size fns.toList).symm
    have h2 : fns.toList.drop m.functions.size = fns[m.functions.size] :: fns.toList.drop (m.functions.size + 1) := by
      rw [List.drop_eq_getElem_cons hP]; rfl
    rw [h2] at h1; simpa [List.append_assoc] using h1
  rw [hSplit, List.foldl_append, List.foldl_append]
  -- 1. Skeleton prefix has empty bodies
  have hSkFold : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, f.body = []) →
      fs.foldl (fun state function => function.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro fs; induction fs with
    | nil => intro _ _; rfl
    | cons f rest ih => intro st hB; rw [List.foldl_cons, hB f List.mem_cons_self]; exact ih st (fun g hg => hB g (List.mem_cons_of_mem _ hg))
  have hSkEmpty : ∀ f ∈ fns.toList.take m.functions.size, f.body = [] := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    have hi1 : i < m.functions.size := by simp at hi; omega
    have hi2 : i < fns.size := by omega
    rw [List.getElem_take, Array.getElem_toList]; exact hSk i hi1 hi2
  rw [hSkFold _ _ hSkEmpty, List.foldl_cons, List.foldl_nil]
  -- 2. Probe body collects exact `m.runtimeOperations.filter keep`
  have hProbeFold : ∀ (k : Nat) (hk : k ≤ m.runtimeOperations.size),
      let st := (fns[m.functions.size].body.take k).foldl
        Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
        (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))
      st.1 = ((m.runtimeOperations.toList.take k).filter keep).toArray ∧
      ∀ op, st.2.contains op = true ↔ op ∈ st.1.toList := by
    intro k; induction k with
    | zero =>
        intro _; dsimp only; refine ⟨rfl, fun op => ?_⟩
        simp [Std.HashSet.contains_emptyWithCapacity]
    | succ k ih =>
        intro hk
        obtain ⟨h1, h2⟩ := ih (by omega)
        have hkLt : k < m.runtimeOperations.size := by omega
        have hkLen : k < fns[m.functions.size].body.length := by omega
        have hTakeBody : fns[m.functions.size].body.take (k + 1) =
            fns[m.functions.size].body.take k ++ [fns[m.functions.size].body[k]] := by
          rw [List.take_succ_eq_append_getElem hkLen]
        have hTakeOps : m.runtimeOperations.toList.take (k + 1) =
            m.runtimeOperations.toList.take k ++ [m.runtimeOperations[k]] := by
          rw [List.take_succ_eq_append_getElem (by simpa using hkLt)]; rfl
        obtain ⟨bd, hBlk, hKeepT, hKeepF⟩ := hProbeIdx k hkLt hkLen
        dsimp only at h1 h2 ⊢
        rw [hTakeBody, List.foldl_append, List.foldl_cons, List.foldl_nil, hBlk, hTakeOps, List.filter_append]
        unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
        cases hK : keep m.runtimeOperations[k] with
        | false =>
            have hNo := hKeepF hK
            have hId : bd.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                ((fns[m.functions.size].body.take k).foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))) =
                (fns[m.functions.size].body.take k).foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  (#[], Std.HashSet.emptyWithCapacity (0 + fns.size)) := by
              apply collectInstruction_eq_of_all_seen
              intro op ⟨x, hx, hX⟩
              exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNo x hx) op)
            rw [hId]; exact ⟨by rw [h1]; simp [hK], h2⟩
        | true =>
            rw [hKeepT hK, List.foldl_cons, List.foldl_nil]
            unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
            have hNotSeen : ((fns[m.functions.size].body.take k).foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))).2.contains m.runtimeOperations[k] = false := by
              cases hC : ((fns[m.functions.size].body.take k).foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))).2.contains m.runtimeOperations[k] with
              | false => rfl
              | true =>
                  have hIn := (h2 m.runtimeOperations[k]).mp hC
                  rw [h1, List.toList_toArray, List.mem_filter] at hIn
                  obtain ⟨j, hj, hJEq⟩ := List.mem_iff_getElem.mp hIn.1
                  have hjLt : j < k := by simp at hj; omega
                  rw [List.getElem_take] at hJEq
                  have hInj := (list_nodup_iff_getElem_inj _).mp hMRtNd
                  have := hInj j k (by simp; omega) (by simp; omega) (by simpa using hJEq)
                  omega
            simp only [hNotSeen, Bool.false_eq_true, ↓reduceIte, hK, List.filter_cons, List.filter_nil]
            refine ⟨by rw [h1]; simp, fun op => ?_⟩
            rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, h2 op, Array.toList_push,
              List.mem_append, List.mem_singleton]
            exact ⟨fun h => h.elim (fun hEq => Or.inr hEq.symm) Or.inl,
              fun h => h.elim Or.inr (fun hEq => Or.inl hEq.symm)⟩
  obtain ⟨hP1, hP2⟩ := hProbeFold m.runtimeOperations.size (Nat.le_refl _)
  have hTakeB : fns[m.functions.size].body.take m.runtimeOperations.size = fns[m.functions.size].body := by
    rw [← hProbeLen, List.take_length]
  rw [hTakeB] at hP1 hP2
  have hP1' : (fns[m.functions.size].body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))).1 = m.runtimeOperations.filter keep := by
    rw [hP1]
    have hT : m.runtimeOperations.toList.take m.runtimeOperations.size = m.runtimeOperations.toList := by
      rw [← Array.length_toList, List.take_length]
    rw [hT]; apply Array.toList_inj.mp; simp
  -- 3. Tail functions only contain ops already seen
  have hTailFold : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ fn ∈ fs, ∀ op, (∃ x ∈ fn.body, HasRuntimeOpInstr op x) → st.2.contains op = true) →
      fs.foldl (fun state function => function.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro fs; induction fs with
    | nil => intro _ _; rfl
    | cons f rest ih =>
        intro st hAll
        rw [List.foldl_cons, collectInstruction_eq_of_all_seen f.body st (hAll f List.mem_cons_self)]
        exact ih st (fun g hg => hAll g (List.mem_cons_of_mem _ hg))
  rw [hTailFold _ _ (by
    intro fn hfn op hHas
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfn
    have hj' : m.functions.size + 1 + j < fns.size := by simp at hj; omega
    rw [List.getElem_drop, Array.getElem_toList] at hHas
    have hIn := hTail (m.functions.size + 1 + j) hj' (by omega) op hHas
    exact (hP2 op).mpr (by rw [hP1']; exact hIn))]
  exact hP1'

/-- Stage 0 → 1: `.getTag` (run iff `.getTag ∈ m.runtimeOperations`). -/
theorem plan1_step_getTag
    (m pm0 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hSt0 : Plan1State m pm0 0)
    (hPm0Eq : pm0 = { m with functions := (m.functions.map fun f => { f with body := [] }).push ({
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := (m.runtimeOperations.map CallTarget.runtime).toList.zipIdx.map fun (t, i) =>
          .block (rlRewriteProbeLabel i) [.call t] }) }) :
    ∃ pm1,
      rlApplySteps false (if m.runtimeOperations.contains .getTag then [.getTag] else []) pm0 = .ok pm1 ∧
      Plan1State m pm1 1 := by
  by_cases hGT : m.runtimeOperations.contains .getTag = true
  · simp only [hGT, ↓reduceIte, rlApplySteps, rlApplyStep, rlTransform, Except.mapError,
      Bind.bind, Except.bind, pure, Except.pure, ResidentRuntime.internalizeGetTag,
      rrInternalizeOpCS, rrValidateInput, rrValidateOutput, ResidentCallSite.rewriteModuleFunctions]
    have hGTMem : RuntimeOp.getTag ∈ m.runtimeOperations.toList :=
      (array_contains_iff_mem m.runtimeOperations .getTag).mp hGT
    -- 1. `ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites pm0 = .ok ()`
    have hCSVal : ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites pm0 = .ok () := by
      have hAvail : rlAvailableCallSiteRewrites #[.getTag] pm0 = ResidentRuntime.callSiteRewrites := by
        rw [hPm0Eq]
        simp [rlAvailableCallSiteRewrites, rlCallSiteRewritesForStep, rlCallSitePolicyForStep,
          ResidentRuntime.callSiteRewrites, rrGetTagCallSiteRewrite, Array.mem_toList_iff.mp hGTMem]
      exact hAvail ▸ validateRewrites_closed_ok #[.getTag] pm0 hSt0.importsEq (by decide)
    -- 2. `pm0.functions.mapM (rcsRewriteFn ResidentRuntime.callSiteRewrites)`
    let skeletons := m.functions.map fun f => { f with body := [] }
    let targets := m.runtimeOperations.map CallTarget.runtime
    let probe0 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := targets.toList.zipIdx.map fun (t, i) => .block (rlRewriteProbeLabel i) [.call t] }
    let probeCS : Function := {
      probe0 with
      locals := #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)]
      body := rcsRewriteInstrs ResidentRuntime.callSiteRewrites probe0.body }
    have hNoRef : ∀ rw ∈ ResidentRuntime.callSiteRewrites, rw.conditionalResultRefinement? = none := by
      intro rw hrw
      have hEq : rw = rrGetTagCallSiteRewrite := by
        have hRws : ResidentRuntime.callSiteRewrites = #[rrGetTagCallSiteRewrite] := rfl
        rw [hRws] at hrw; simpa using hrw
      rw [hEq]; rfl
    have hSkelCS : ∀ sk ∈ skeletons.toList,
        rcsRewriteFn ResidentRuntime.callSiteRewrites sk = .ok sk := by
      intro sk hsk
      rw [show skeletons.toList = m.functions.toList.map (fun f => { f with body := [] }) from Array.toList_map] at hsk
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hsk
      unfold rcsRewriteFn
      rw [refineFunctionLocals_eq_self_of_no_refinement _ _ hNoRef]
      unfold ResidentCallSite.reserveLocals
      dsimp only
      rw [← Array.forIn_toList]
      have hRws : ResidentRuntime.callSiteRewrites.toList = [rrGetTagCallSiteRewrite] := rfl
      rw [hRws]
      simp [List.forIn_cons, List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure, rcsRewriteInstrs]
    have hProbeCallsGT : probe0.body.any (rcsInstructionCalls (.runtime .getTag)) = true := by
      rw [List.any_eq_true]
      obtain ⟨idx, h1, hOpEq⟩ := List.mem_iff_getElem.mp hGTMem
      refine ⟨.block (rlRewriteProbeLabel idx) [.call (.runtime .getTag)], ?_, by
        unfold rcsInstructionCalls; simp [rcsInstructionCalls]⟩
      have hMemIdx : probe0.body[idx]'(by simp [probe0, targets]; exact h1) ∈ probe0.body :=
        List.getElem_mem _
      simpa [probe0, targets, hOpEq] using hMemIdx
    have hProbeCS : rcsRewriteFn ResidentRuntime.callSiteRewrites probe0 = .ok probeCS := by
      unfold rcsRewriteFn
      rw [refineFunctionLocals_eq_self_of_no_refinement _ _ hNoRef]
      unfold ResidentCallSite.reserveLocals
      dsimp only
      rw [← Array.forIn_toList]
      have hRws : ResidentRuntime.callSiteRewrites.toList = [rrGetTagCallSiteRewrite] := rfl
      rw [hRws]
      have hLocs : rrGetTagCallSiteRewrite.locals.toList =
          [(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)] := rfl
      simp only [List.forIn_cons, List.forIn_nil, hProbeCallsGT, ↓reduceIte,
        ← Array.forIn_toList, hLocs, rrGetTagCallSiteRewrite, Bind.bind, Except.bind, pure, Except.pure]
      have hNe : (rrInlineGetTagObjectLocal == rrInlineGetTagResultLocal) = false := by decide
      simp [probe0, probeCS, rrInlineGetTagObjectLocal, rrInlineGetTagResultLocal, hNe]
    have hMapM : pm0.functions.mapM (rcsRewriteFn ResidentRuntime.callSiteRewrites) =
        .ok (skeletons.push probeCS) := by
      rw [hPm0Eq]; dsimp only
      have hSkM : skeletons.toList.mapM (rcsRewriteFn ResidentRuntime.callSiteRewrites) = .ok skeletons.toList := by
        have hGo : ∀ (xs : List Function), (∀ x ∈ xs, rcsRewriteFn ResidentRuntime.callSiteRewrites x = .ok x) →
            xs.mapM (rcsRewriteFn ResidentRuntime.callSiteRewrites) = .ok xs := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons hd tl ih =>
              intro hA; rw [List.mapM_cons, hA hd List.mem_cons_self]
              simp only [Bind.bind, Except.bind, ih (fun y hy => hA y (List.mem_cons_of_mem _ hy)), pure, Except.pure]
        exact hGo skeletons.toList hSkelCS
      rw [Array.mapM_eq_mapM_toList, Array.toList_push, List.mapM_append, hSkM]
      have hEqP : ({
          name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
          body := (m.runtimeOperations.map CallTarget.runtime).toList.zipIdx.map (fun (t, i) =>
            .block (rlRewriteProbeLabel i) [.call t]) } : Function) = probe0 := rfl
      rw [hEqP, List.mapM_cons, List.mapM_nil, hProbeCS]
      simp only [Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      congr 1; apply Array.toList_inj.mp; simp [Array.toList_push]
    -- Characterize `probeCS.body` blocks
    have hProbeCSBlk : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size),
        rcsRewriteInstr ResidentRuntime.callSiteRewrites
          (.block (rlRewriteProbeLabel idx) [.call (.runtime m.runtimeOperations[idx])]) =
        [.block (rlRewriteProbeLabel idx)
          (if m.runtimeOperations[idx] == .getTag then rrGetTagCallSiteBody else [.call (.runtime m.runtimeOperations[idx])])] := by
      intro idx h1
      unfold rcsRewriteInstr rcsRewriteInstrs
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1; congr 1
      unfold rcsRewriteInstr
      have hRws : ResidentRuntime.callSiteRewrites = #[rrGetTagCallSiteRewrite] := rfl
      rw [hRws, ← Array.find?_toList]
      simp only [List.find?_cons, List.find?_nil, rrGetTagCallSiteRewrite]
      cases hEq : (CallTarget.runtime RuntimeOp.getTag == CallTarget.runtime m.runtimeOperations[idx]) with
      | true =>
          have hO : RuntimeOp.getTag = m.runtimeOperations[idx] := by
            have := beq_iff_eq.mp hEq; injection this
          simp [← hO]
      | false =>
          have hNe : (m.runtimeOperations[idx] == .getTag) = false := by
            cases hb : (m.runtimeOperations[idx] == .getTag)
            · rfl
            · rw [beq_iff_eq.mp hb] at hEq; simp at hEq
          simp [hNe]
    have hProbeCSBody : probeCS.body =
        (List.range m.runtimeOperations.size).map fun idx =>
          if h1 : idx < m.runtimeOperations.size then
            .block (rlRewriteProbeLabel idx)
              (if m.runtimeOperations[idx] == .getTag then rrGetTagCallSiteBody else [.call (.runtime m.runtimeOperations[idx])])
          else .unreachable := by
      dsimp only [probeCS, probe0, targets]
      unfold rcsRewriteInstrs
      have hZip : (m.runtimeOperations.map CallTarget.runtime).toList.zipIdx.map
          (fun (t, i) => Instruction.block (rlRewriteProbeLabel i) [.call t]) =
          (List.range m.runtimeOperations.size).map (fun idx =>
            if h1 : idx < m.runtimeOperations.size then
              Instruction.block (rlRewriteProbeLabel idx) [.call (.runtime m.runtimeOperations[idx])]
            else .unreachable) := by
        apply List.ext_getElem (by simp)
        intro idx h1 h2; simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
          List.getElem_range, Array.getElem_toList, Array.getElem_map]
        have h1' : idx < m.runtimeOperations.size := by simpa using h1
        simp [h1']
      rw [hZip, List.flatMap_map]
      have hGo : ∀ (xs : List Nat), (∀ idx ∈ xs, idx < m.runtimeOperations.size) →
          xs.flatMap (fun idx => rcsRewriteInstr ResidentRuntime.callSiteRewrites
            (if h1 : idx < m.runtimeOperations.size then
              Instruction.block (rlRewriteProbeLabel idx) [.call (.runtime m.runtimeOperations[idx])]
            else .unreachable)) =
          xs.map (fun idx =>
            if h1 : idx < m.runtimeOperations.size then
              .block (rlRewriteProbeLabel idx)
                (if m.runtimeOperations[idx] == .getTag then rrGetTagCallSiteBody else [.call (.runtime m.runtimeOperations[idx])])
            else .unreachable) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons hd tl ih =>
            intro hIn
            have h1 := hIn hd List.mem_cons_self
            rw [List.flatMap_cons, List.map_cons, dite_eq_left h1, dite_eq_left h1, hProbeCSBlk hd h1]
            simp only [List.singleton_append]
            congr 1; exact ih (fun y hy => hIn y (List.mem_cons_of_mem _ hy))
      exact hGo (List.range m.runtimeOperations.size) (fun _ h => List.mem_range.mp h)
    -- Show `collectRuntimeOps (skeletons.push probeCS)` contains `.getTag`
    have hRewHasGT : (Fir.Wasm.collectRuntimeOps (skeletons.push probeCS)).contains .getTag = true := by
      rw [array_contains_iff_mem, (collectRuntimeOps_nodup_and_mem _).2]
      obtain ⟨idx, h1, hOpEq⟩ := List.mem_iff_getElem.mp hGTMem
      have h1' : idx < m.runtimeOperations.size := by simpa using h1
      have hOpEq' : m.runtimeOperations[idx]'h1' = .getTag := by simpa using hOpEq
      refine ⟨probeCS, by simp, .block (rlRewriteProbeLabel idx) rrGetTagCallSiteBody, ?_, ?_⟩
      · rw [hProbeCSBody]
        exact List.mem_map.mpr ⟨idx, List.mem_range.mpr h1', by simp only [h1', ↓reduceDIte, hOpEq', beq_self_eq_true, ↓reduceIte]⟩
      · simp [rrGetTagCallSiteBody, HasRuntimeOpInstr]
    -- 3. `rrInternalizeOpUnchecked .getTag ResidentRuntime.getTagName ResidentRuntime.getTagFunction rewritten`
    have hFreshGT := plan1State_name_fresh hSt0 hVal hSrcZero ResidentRuntime.getTagName (by rw [coreFamilyOfName_getTag]; omega)
    have hSkelRew : (skeletons.push probeCS).map (rrRewriteRuntimeFn .getTag ResidentRuntime.getTagName) =
        skeletons.push { probeCS with body := probeCS.body.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName) } := by
      rw [Array.map_push]
      congr 1
      apply Array.ext (by simp)
      intro i h1 h2; simp only [Array.getElem_map, skeletons, rrRewriteRuntimeFn, List.map_nil]
    let probe1 : Function := { probeCS with body := probeCS.body.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName) }
    have hFindGTNone : (skeletons.push probe1).find? (·.name == ResidentRuntime.getTagName) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      intro fn hfn hEq
      have hNmEq := beq_iff_eq.mp hEq
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hfn
      rcases hfn with hSk | rfl
      · rw [show skeletons.toList = m.functions.toList.map (fun f => { f with body := [] }) from Array.toList_map] at hSk
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hSk
        have h0 := hSrcZero f hf; rw [hNmEq, coreFamilyOfName_getTag] at h0; cases h0
      · simp [probe1, probeCS, probe0, rlRewriteProbeName, ResidentRuntime.getTagName] at hNmEq
    -- Characterize `probe1.body` and `collectRuntimeOps ((skeletons.push probe1).push getTagFunction)`
    have hGTInstrMap : IsRuntimeCallMap
        (fun op => if op == .getTag then some ResidentRuntime.getTagName else none)
        (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName) :=
      instruction_mapCalls_isRuntimeCallMap _
    have hGTBodyProps :
        collectLabels (rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)) = [] ∧
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount
          (rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)) ∧
        (∀ i ∈ rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName), NoRuntimeOpInstr i) := by
      have hEqB : rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName) = [
        .localSet rrInlineGetTagObjectLocal,
        .localGet rrInlineGetTagObjectLocal,
        .i32Const .uint32 1,
        .i32And,
        .ifElse
          [.localGet rrInlineGetTagObjectLocal, .i32Const .uint32 1, .i32ShrU,
            .i64ExtendI32U .uint64, .localSet rrInlineGetTagResultLocal]
          [.localGet rrInlineGetTagObjectLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset),
            .i32Const .uint32 Concrete.ObjectKind.constructor.code, .i32Eq,
            .ifElse
              [.localGet rrInlineGetTagObjectLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux0Offset),
                .i64ExtendI32U .uint64, .localSet rrInlineGetTagResultLocal]
              [.localGet rrInlineGetTagObjectLocal, .call (.declaration ResidentRuntime.getTagName),
                .localSet rrInlineGetTagResultLocal]],
        .localGet rrInlineGetTagResultLocal] := by
        simp only [rrGetTagCallSiteBody, List.map, rrRewriteRuntimeInstr, Instruction.mapCalls, beq_self_eq_true, ↓reduceIte]; rfl
      rw [hEqB]
      refine ⟨by simp [collectLabels_eq_flatMap, collectLabelsInstruction], ?_, ?_⟩
      · repeat (unfold NoCacheGlobalAccessInInstrs; constructor <;> try trivial)
        all_goals repeat (unfold NoCacheGlobalAccessInInstrs; constructor <;> try trivial)
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | (unfold NoRuntimeOpInstr; trivial)
          | (unfold NoRuntimeOpInstr; constructor
             · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
               rcases hx with rfl | rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
             · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
               rcases hx with rfl | rfl | rfl | rfl | rfl
               all_goals first
                 | (unfold NoRuntimeOpInstr; trivial)
                 | (unfold NoRuntimeOpInstr; constructor <;> (intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))))
    have hProbe1Len : probe1.body.length = m.runtimeOperations.size := by
      simp [probe1, hProbeCSBody]
    have hProbe1Idx : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size) (h2 : idx < probe1.body.length),
        probe1.body[idx] = .block (rlRewriteProbeLabel idx)
          (if m.runtimeOperations[idx] == .getTag then
            rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)
          else [.call (.runtime m.runtimeOperations[idx])]) := by
      intro idx h1 h2
      simp only [probe1, List.getElem_map, hProbeCSBody, List.getElem_range, h1, ↓reduceDIte]
      have hB := hGTInstrMap (.block (rlRewriteProbeLabel idx)
        (if m.runtimeOperations[idx] == .getTag then rrGetTagCallSiteBody else [.call (.runtime m.runtimeOperations[idx])]))
      rw [hB]; congr 1
      cases hE : (m.runtimeOperations[idx] == .getTag) with
      | true => rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
          have hC := hGTInstrMap (.call (.runtime m.runtimeOperations[idx]))
          simp only [hE, Bool.false_eq_true, ↓reduceIte] at hC; rw [hC]
    have hGTFnNoRt : ∀ i ∈ ResidentRuntime.getTagFunction.body, NoRuntimeOpInstr i :=
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)
    -- Assemble `pm1`
    let fns1 := (skeletons.push probe1).push ResidentRuntime.getTagFunction
    have hAtPFns1 : fns1[m.functions.size]'(by simp [fns1, skeletons]; omega) = probe1 := by
      have hEqS : m.functions.size = skeletons.size := by simp [skeletons]
      dsimp only [fns1]
      rw [Array.getElem_push_lt (by simp [skeletons])]
      simp [hEqS]
    have hBodyPFns1 : (fns1[m.functions.size]'(by simp [fns1, skeletons]; omega)).body = probe1.body :=
      congrArg Function.body hAtPFns1
    have hRt1Eq : Fir.Wasm.collectRuntimeOps fns1 = m.runtimeOperations.filter (· != .getTag) := by
      refine collectRuntimeOps_plan1_eq m fns1 (· != .getTag) (by simp [fns1, skeletons]) ?_ ?_ ?_ ?_ hSt0.mRtNodup
      · intro i h1 h2
        have h1' : i < (skeletons.push probe1).size := by simp [skeletons]; omega
        have h1'' : i < skeletons.size := by simpa [skeletons] using h1
        have hAtI : fns1[i] = skeletons[i] := by
          dsimp only [fns1]; rw [Array.getElem_push_lt h1', Array.getElem_push_lt h1'']
        rw [hAtI]; simp [skeletons]
      · rw [hBodyPFns1]; exact hProbe1Len
      · intro idx h1 h2
        have h2' : idx < probe1.body.length := by rw [← hBodyPFns1]; exact h2
        have hBlkAt : (fns1[m.functions.size]'(by simp [fns1, skeletons]; omega)).body[idx]'h2 =
            .block (rlRewriteProbeLabel idx)
              (if m.runtimeOperations[idx] == .getTag then
                rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)
              else [.call (.runtime m.runtimeOperations[idx])]) := by
          simpa [hBodyPFns1] using hProbe1Idx idx h1 h2'
        refine ⟨_, hBlkAt, fun hK => ?_, fun hK => ?_⟩
        · have hF : (m.runtimeOperations[idx] == .getTag) = false := by simpa [bne] using hK
          simp [hF]
        · have hT : (m.runtimeOperations[idx] == .getTag) = true := by
            cases hb : (m.runtimeOperations[idx] == .getTag); simp [bne, hb] at hK; rfl
          simp only [hT, ↓reduceIte]; exact hGTBodyProps.2.2
      · intro i hi hGe op ⟨x, hx, hX⟩
        have hIEq : i = (skeletons.push probe1).size := by simp [fns1, skeletons] at hi ⊢; omega
        have hAt : fns1[i] = ResidentRuntime.getTagFunction := by
          have : fns1[i] = fns1[(skeletons.push probe1).size]'(by simp [fns1]) := by congr 1
          rw [this]; dsimp only [fns1]; exact Array.getElem_push_eq
        rw [hAt] at hx
        exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (hGTFnNoRt x hx) op)
    have hExtEmp : pm0.imports.filter (·.operation?.isNone) = #[] := by
      rw [hSt0.importsEq]; exact runtimeImports_filter_none _
    let rt1 := m.runtimeOperations.filter (· != .getTag)
    let pm1 : Fir.Wasm.Module := {
      pm0 with
      imports := rt1.mapIdx runtimeImport
      functions := fns1
      exports := Fir.Wasm.addUnique pm0.exports ResidentRuntime.getTagName
      runtimeOperations := rt1
      memory := some ResidentRuntime.residentMemory }
    have hExt1 : pm1.functions.extract (m.functions.size + 1) pm1.functions.size =
        #[ResidentRuntime.getTagFunction] := by
      have hSzS : (skeletons.push probe1).size = m.functions.size + 1 := by simp [skeletons]
      change ((skeletons.push probe1).push ResidentRuntime.getTagFunction).extract (m.functions.size + 1) _ = _
      rw [← hSzS]
      apply Array.ext (by simp [pm1, fns1, skeletons])
      intro i h1 h2
      have hi0 : i = 0 := by simp at h2; omega
      subst hi0; simp only [Array.getElem_extract, Nat.add_zero]
      exact Array.getElem_push_eq
    refine ⟨pm1, ?_, ?_⟩
    · rw [hCSVal]; dsimp only
      rw [hMapM]; dsimp only
      unfold rrInternalizeOpUnchecked
      simp only [hRewHasGT, Bool.false_eq_true, ↓reduceIte,
        hFreshGT.1, Bind.bind, Except.bind]
      rcases hSt0.memoryShape.1 with hMemN | hMemR
      · simp only [hMemN, pure, Except.pure, hSkelRew]
        dsimp only [probe1] at hFindGTNone
        rw [hFindGTNone]; dsimp only
        simp [pm1, fns1, probe1, rt1, hRt1Eq, hExtEmp]
      · have hRefl : (ResidentRuntime.residentMemory == ResidentRuntime.residentMemory) = true := by decide
        simp only [hMemR, hRefl, ↓reduceIte, pure, Except.pure, hSkelRew]
        dsimp only [probe1] at hFindGTNone
        rw [hFindGTNone]; dsimp only
        simp [pm1, fns1, probe1, rt1, hRt1Eq, hExtEmp]
    · have hExpNd1 : firstDuplicateIndexed? pm1.exports = none :=
        firstDuplicateIndexed?_none_of_nodup_poly _ (addUnique_nodup _ _ (firstDuplicateIndexed?_none_nodup _ hSt0.exportsOk.1))
      refine {
        prefixSizeLe := by simp [pm1, fns1, skeletons]
        skeletonsKept := fun i h1 h2 => by
          have h1' : i < (skeletons.push probe1).size := by simp [skeletons]; omega
          have h1'' : i < skeletons.size := by simpa [skeletons] using h1
          simp [pm1, fns1, Array.getElem_push_lt h1', Array.getElem_push_lt h1'', skeletons]
        probeKept := by
          have hP1 : m.functions.size < pm1.functions.size := by simp [pm1, fns1, skeletons]; omega
          refine ⟨hP1, by simp only [pm1]; rw [hAtPFns1], by simp only [pm1]; rw [hBodyPFns1]; exact hProbe1Len, fun idx h1 h2 => ?_⟩
          have h2' : idx < probe1.body.length := by simp only [pm1] at h2; rw [← hBodyPFns1]; exact h2
          have hBlk1 : pm1.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx)
              (if m.runtimeOperations[idx] == .getTag then
                rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)
              else [.call (.runtime m.runtimeOperations[idx])]) := by
            simp only [pm1, hBodyPFns1]; exact hProbe1Idx idx h1 h2'
          cases hE : (m.runtimeOperations[idx] == .getTag) with
          | false =>
              simp only [hE, Bool.false_eq_true, ↓reduceIte] at hBlk1
              refine ⟨[.call (.runtime m.runtimeOperations[idx])], hBlk1,
                by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
                by simp only [NoCacheGlobalAccessInInstrs, and_self],
                fun op' ⟨k, hk, hK⟩ => by
                  simp only [List.mem_singleton] at hk; subst hk; simp only [HasRuntimeOpInstr] at hK; subst hK
                  refine ⟨rfl, ?_⟩
                  simp only [pm1, rt1, Array.toList_filter, List.mem_filter, bne, hE, Bool.not_false]
                  exact ⟨Array.getElem_mem_toList h1, trivial⟩,
                Or.inl rfl⟩
          | true =>
              have hOpGT : m.runtimeOperations[idx] = .getTag := beq_iff_eq.mp hE
              simp only [hE, ↓reduceIte] at hBlk1
              refine ⟨rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName),
                hBlk1, hGTBodyProps.1, hGTBodyProps.2.1,
                fun op' ⟨k, hk, hK⟩ => absurd hK (noRuntimeOp_not_hasRuntimeOp k (hGTBodyProps.2.2 k hk) op'),
                Or.inr ⟨by simp [pm1, rt1, hOpGT, Array.toList_filter], fun fn' res hNewS _ hMemR _ hGTLoc => by
                  rw [hOpGT]
                  have ⟨hObj, hRes⟩ := hGTLoc hOpGT
                  have hCall := hNewS ResidentRuntime.getTagFunction (by rw [hExt1]; simp)
                  exact stackPolymorphicFor_getTag_inline (validationContext res.checkIndex res fn')
                    (hMemR rfl) hObj hRes (by simpa [validationContext, CheckContext.callSignature?, ResidentRuntime.getTagFunction, Function.signature, RuntimeOp.signature] using hCall)⟩⟩
        newFnsNodup := by rw [hExt1]; simp
        newFnsMeta := fun nf hnf => by
          rw [hExt1] at hnf; simp only [List.mem_singleton] at hnf; subst hnf
          refine ⟨by rw [show ResidentRuntime.getTagFunction.name = ResidentRuntime.getTagName from rfl, coreFamilyOfName_getTag]; omega,
            by rw [show ResidentRuntime.getTagFunction.name = ResidentRuntime.getTagName from rfl, coreFamilyOfName_getTag]; omega,
            noCacheGlobal_of_noGlobalAccess _ _ (by decide +kernel),
            fun op ⟨i, hi, hI⟩ => absurd hI (noRuntimeOp_not_hasRuntimeOp i (hGTFnNoRt i hi) op)⟩
        newFnsValid := fun res _ _ _ hMemR _ nf hnf => by
          rw [hExt1] at hnf; simp only [List.mem_singleton] at hnf; subst hnf
          exact validateFunction_getTag res (hMemR rfl)
        importsEq := rfl
        mRtNodup := hSt0.mRtNodup
        rtOpsEq := by
          rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]
          simp only [pm1, rt1]
          congr 1; funext op; simp [plan1Keep]
        rtOpsInProbe := fun op hOp _ => by
          simp only [pm1, rt1, Array.toList_filter, List.mem_filter] at hOp
          obtain ⟨idx, h1, hOpEq⟩ := List.mem_iff_getElem.mp hOp.1
          have hP1 : m.functions.size < pm1.functions.size := by simp [pm1, fns1, skeletons]; omega
          have h2 : idx < pm1.functions[m.functions.size].body.length := by simp only [pm1]; rw [hBodyPFns1, hProbe1Len]; exact h1
          have hBlk1 : pm1.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx)
              (if m.runtimeOperations[idx] == .getTag then
                rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)
              else [.call (.runtime m.runtimeOperations[idx])]) := by
            simp only [pm1, hBodyPFns1]; exact hProbe1Idx idx h1 (by rw [hProbe1Len]; exact h1)
          have hF : (m.runtimeOperations[idx] == .getTag) = false := by
            have hEqA : m.runtimeOperations[idx] = op := by simpa using hOpEq
            rw [hEqA]; simpa [bne] using hOp.2
          simp only [hF, Bool.false_eq_true, ↓reduceIte] at hBlk1
          have hOpEq' : m.runtimeOperations[idx] = op := by simpa using hOpEq
          rw [hOpEq'] at hBlk1
          exact ⟨idx, h1, hP1, h2, hOpEq', hBlk1⟩
        hasIncInNewFns := fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h
        exportsOk := ⟨hExpNd1, fun e he => by
          rw [show pm1.exports = Fir.Wasm.addUnique pm0.exports ResidentRuntime.getTagName from rfl, addUnique_mem_iff] at he
          rcases he with hOld | rfl
          · exact Or.inl (by rw [hPm0Eq] at hOld; exact hOld)
          · right; rw [hExt1]; simp [ResidentRuntime.getTagFunction]⟩
        initializersSame := hSt0.initializersSame
        closureDispatchSame := hSt0.closureDispatchSame
        closureDescriptorsSame := hSt0.closureDescriptorsSame
        dataSegmentsSame := hSt0.dataSegmentsSame
        globalsExtend := hSt0.globalsExtend
        memoryShape := ⟨Or.inr rfl, fun _ => rfl, (fun h => by cases h), fun h => by omega⟩
        allocatorPresent := fun h => by omega
        closureGlobalsPresent := fun h => by omega
      }
  · simp only [hGT, Bool.false_eq_true, ↓reduceIte, rlApplySteps, pure, Except.pure]
    refine ⟨pm0, rfl, {
      hSt0 with
      newFnsMeta := fun nf hnf =>
        let ⟨h1, h2, h3, h4⟩ := hSt0.newFnsMeta nf hnf
        ⟨h1, by omega, h3, fun op hHas => let ⟨hA, _, hC⟩ := h4 op hHas; ⟨hA, by omega, hC⟩⟩
      rtOpsEq := by
        rw [hSt0.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)),
            plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]
        apply Array.toList_inj.mp; rw [Array.toList_filter, Array.toList_filter]
        have hGo : ∀ (l : List RuntimeOp), (∀ op ∈ l, op ≠ .getTag) →
            l.filter (plan1Keep 0) = l.filter (plan1Keep 1) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hNe
              have hNeA : (a != .getTag) = true := by
                simp [bne, hNe a List.mem_cons_self]
              simp only [List.filter_cons, plan1Keep, hNeA]
              simp [ih (fun y hy => hNe y (List.mem_cons_of_mem _ hy))]
        exact hGo m.runtimeOperations.toList (fun op hOp hEq => by
          subst hEq; exact hGT ((array_contains_iff_mem m.runtimeOperations .getTag).mpr hOp))
      hasIncInNewFns := fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h
      memoryShape := ⟨hSt0.memoryShape.1, hSt0.memoryShape.2.1, hSt0.memoryShape.2.2.1, fun h => by omega⟩
      allocatorPresent := fun h => by omega
      closureGlobalsPresent := fun h => by omega
    }⟩

/-- Helper: `collectRuntimeOps` of a `Plan1State` module rewritten by an `IsRuntimeCallMap` + `added`
(handles both standard stages and Stages 6..10 where `takeClosureApplicationFunction` may hold `.inc 1 true`). -/
theorem collectRuntimeOps_plan1_after_map
    {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage)
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (added : Array Function)
    (hAddNoRt : ∀ af ∈ added.toList, ∀ i ∈ af.body, NoRuntimeOpInstr i) :
    let fns' := (pm.functions.map fun fn => { fn with body := fn.body.map f }) ++ added
    Fir.Wasm.collectRuntimeOps fns' = pm.runtimeOperations.filter (fun op => (lookup op).isNone) := by
  intro fns'
  let keep : RuntimeOp → Bool := fun op => plan1Keep stage op && (lookup op).isNone
  have hBaseEq : m.runtimeOperations.filter keep =
      (m.runtimeOperations.filter (plan1Keep stage)).filter (fun op => (lookup op).isNone) :=
    (array_filter_filter_eq m.runtimeOperations (plan1Keep stage) (fun op => (lookup op).isNone) keep
      (fun _ _ => rfl)).symm
  have hSz : m.functions.size + 1 ≤ fns'.size := by simp [fns']; have := hSt.prefixSizeLe; omega
  have hSk : ∀ (i : Nat) (_h1 : i < m.functions.size) (h2 : i < fns'.size), fns'[i].body = [] := by
    intro i h1 h2
    have hiPm : i < pm.functions.size := by have := hSt.prefixSizeLe; omega
    dsimp only [fns']
    rw [Array.getElem_append_left (by simp; exact hiPm), Array.getElem_map]
    simp [(hSt.skeletonsKept i h1 hiPm).2.2.2.2]
  have hProbeLen : fns'[m.functions.size].body.length = m.runtimeOperations.size := by
    obtain ⟨hP, _, hPLen, _⟩ := hSt.probeKept
    have hAt : fns'[m.functions.size]'hSz =
        { pm.functions[m.functions.size] with body := pm.functions[m.functions.size].body.map f } := by
      dsimp only [fns']; rw [Array.getElem_append_left (by simp; exact hP), Array.getElem_map]
    rw [hAt]; simp [hPLen]
  have hProbeIdx : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size) (h2 : idx < fns'[m.functions.size].body.length),
      ∃ body, fns'[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body ∧
        (keep m.runtimeOperations[idx] = true → body = [.call (.runtime m.runtimeOperations[idx])]) ∧
        (keep m.runtimeOperations[idx] = false → ∀ i ∈ body, NoRuntimeOpInstr i) := by
    intro idx h1 h2
    obtain ⟨hP, _, hPLen, hPIdx⟩ := hSt.probeKept
    have hProbeAt : fns'[m.functions.size]'hSz =
        { pm.functions[m.functions.size] with body := pm.functions[m.functions.size].body.map f } := by
      dsimp only [fns']; rw [Array.getElem_append_left (by simp; exact hP), Array.getElem_map]
    have hBodyAt : (fns'[m.functions.size]'hSz).body =
        pm.functions[m.functions.size].body.map f := congrArg Function.body hProbeAt
    have h2Old : idx < pm.functions[m.functions.size].body.length := by rw [hBodyAt] at h2; simpa using h2
    obtain ⟨bd, hBlk, _, _, hOpIn, hDisj⟩ := hPIdx idx h1 h2Old
    refine ⟨bd.map f, ?_, fun hK => ?_, fun hK => ?_⟩
    · simp only [hBodyAt, List.getElem_map, hBlk]; exact hf (.block (rlRewriteProbeLabel idx) bd)
    · have hK1 : plan1Keep stage m.runtimeOperations[idx] = true := (Bool.and_eq_true _ _).mp hK |>.1
      have hK2 : lookup m.runtimeOperations[idx] = none := Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp hK).2
      have hInPm : m.runtimeOperations[idx] ∈ pm.runtimeOperations.toList := by
        rw [hSt.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨Array.getElem_mem_toList h1, hK1⟩
      rcases hDisj with rfl | ⟨hNotIn, _⟩
      · rw [List.map_cons, List.map_nil]
        have hC := hf (.call (.runtime m.runtimeOperations[idx]))
        simp only [hK2] at hC; rw [hC]
      · exact absurd hInPm hNotIn
    · intro x hx
      have hNoOp : ∀ op', ¬ HasRuntimeOpInstr op' x := by
        intro op' hHas
        obtain ⟨hN, k, hk, hK'⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op' bd).mp ⟨x, hx, hHas⟩
        have ⟨hEqOp, hInPm⟩ := hOpIn op' ⟨k, hk, hK'⟩
        subst hEqOp
        rw [hSt.rtOpsEq, mem_plan1RtOps_iff] at hInPm
        rcases hInPm with ⟨_, hK1⟩ | ⟨hE, hEqI⟩
        · have hKT : keep m.runtimeOperations[idx] = true := by simp [keep, hK1, hN]
          rw [hKT] at hK; cases hK
        · exact plan1ExtraInc_not_mem_m m hE (hEqI ▸ Array.getElem_mem_toList h1)
      clear hx
      induction hSzX : sizeOf x using Nat.strongRecOn generalizing x with
      | _ _ ihX =>
          subst hSzX; unfold NoRuntimeOpInstr
          cases x with
          | call t => cases t with | declaration _ => trivial | runtime op0 => exact absurd (by simp [HasRuntimeOpInstr]) (hNoOp op0)
          | block _ b =>
              intro y hy
              exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.block.sizeOf_spec]; omega)
                y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact ⟨y, hy, hY⟩)) rfl
          | loop _ b =>
              intro y hy
              exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.loop.sizeOf_spec]; omega)
                y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact ⟨y, hy, hY⟩)) rfl
          | ifElse t e =>
              exact ⟨fun y hy => ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
                  y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact Or.inl ⟨y, hy, hY⟩)) rfl,
                fun y hy => ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
                  y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact Or.inr ⟨y, hy, hY⟩)) rfl⟩
          | _ => trivial
  by_cases hPushInc : plan1ExtraInc m stage = true ∧ lookup (.inc 1 true) = none
  · obtain ⟨hE, hLNone⟩ := hPushInc
    have hTarget : pm.runtimeOperations.filter (fun op => (lookup op).isNone) =
        (m.runtimeOperations.filter keep).push (.inc 1 true) := by
      rw [hSt.rtOpsEq]; unfold plan1RtOps; simp only [hE, ↓reduceIte]
      apply Array.toList_inj.mp
      rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil, hLNone]
      simp only [Option.isNone_none, ↓reduceIte, Array.toList_push]
      rw [← Array.toList_filter, ← hBaseEq]
    rw [hTarget]
    have hNoIncInBase : RuntimeOp.inc 1 true ∉ (m.runtimeOperations.filter keep).toList := by
      rw [Array.toList_filter, List.mem_filter]; intro hIn; exact plan1ExtraInc_not_mem_m m hE hIn.1
    have hTailOnly : ∀ fn ∈ fns'.toList.drop (m.functions.size + 1), ∀ op,
        (∃ x ∈ fn.body, HasRuntimeOpInstr op x) → op = .inc 1 true := by
      intro fn hfn op ⟨x, hx, hX⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfn
      have hj' : m.functions.size + 1 + j < fns'.size := by simp at hj; omega
      rw [List.getElem_drop, Array.getElem_toList] at hx
      by_cases hLt : m.functions.size + 1 + j < pm.functions.size
      · have hAt : fns'[m.functions.size + 1 + j] = { pm.functions[m.functions.size + 1 + j] with body := pm.functions[m.functions.size + 1 + j].body.map f } := by
          dsimp only [fns']; rw [Array.getElem_append_left (by simp; exact hLt), Array.getElem_map]
        rw [hAt] at hx; dsimp only at hx
        obtain ⟨_, y, hy, hY⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op pm.functions[m.functions.size + 1 + j].body).mp ⟨x, hx, hX⟩
        have hInExt : pm.functions[m.functions.size + 1 + j] ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList := by
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          exact ⟨j, by simp; omega, by simp [Array.getElem_extract]⟩
        exact ((hSt.newFnsMeta _ hInExt).2.2.2 op ⟨y, hy, hY⟩).1
      · have hGePm : (pm.functions.map fun fn => { fn with body := fn.body.map f }).size ≤ m.functions.size + 1 + j := by simp; omega
        have hAt : fns'[m.functions.size + 1 + j] = added[m.functions.size + 1 + j - (pm.functions.map fun fn => { fn with body := fn.body.map f }).size]'(by
            simp only [fns', Array.size_append] at hj'; omega) := by
          dsimp only [fns']; rw [Array.getElem_append_right hGePm]
        rw [hAt] at hx
        exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (hAddNoRt _ (Array.getElem_mem_toList _) x hx) op)
    have hTailHas : ∃ fn ∈ fns'.toList.drop (m.functions.size + 1), ∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x := by
      obtain ⟨nf, hnf, i, hi, hHas⟩ := hSt.hasIncInNewFns hE
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hnf
      have hPre := hSt.prefixSizeLe
      have hkLt : k < pm.functions.size - (m.functions.size + 1) := by simpa [Array.size_extract] using hk
      have hInDrop : fns'[m.functions.size + 1 + k]'(by simp [fns']; omega) ∈ fns'.toList.drop (m.functions.size + 1) := by
        have hG := List.getElem_mem (l := fns'.toList.drop (m.functions.size + 1)) (n := k) (by simp [fns']; omega)
        simpa [List.getElem_drop, Array.getElem_toList] using hG
      have hAt : fns'[m.functions.size + 1 + k]'(by simp [fns']; omega) =
          { pm.functions[m.functions.size + 1 + k] with body := pm.functions[m.functions.size + 1 + k].body.map f } := by
        dsimp only [fns']; rw [Array.getElem_append_left (by simp; omega), Array.getElem_map]
      obtain ⟨j, hj, hJ⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf (.inc 1 true) pm.functions[m.functions.size + 1 + k].body).mpr
        ⟨hLNone, i, by simpa [Array.getElem_extract] using hi, hHas⟩
      exact ⟨_, hInDrop, j, by rw [hAt]; exact hj, hJ⟩
    have hPreEq : Fir.Wasm.collectRuntimeOps (fns'.extract 0 (m.functions.size + 1)) = m.runtimeOperations.filter keep := by
      refine collectRuntimeOps_plan1_eq m (fns'.extract 0 (m.functions.size + 1)) keep
        (by simp [Array.size_extract]; omega)
        (fun i h1 h2 => by simpa [Array.getElem_extract] using hSk i h1 (by omega))
        (by simpa [Array.getElem_extract] using hProbeLen)
        (fun idx h1 h2 => by simpa [Array.getElem_extract] using hProbeIdx idx h1 (by simpa [Array.getElem_extract] using h2))
        (fun i hi hGe => by simp [Array.size_extract] at hi; omega)
        hSt.mRtNodup
    have hSplitFns : fns'.toList = (fns'.extract 0 (m.functions.size + 1)).toList ++ fns'.toList.drop (m.functions.size + 1) := by
      have hE1 : (fns'.extract 0 (m.functions.size + 1)).toList = fns'.toList.take (m.functions.size + 1) := by
        apply List.ext_getElem (by simp [Array.size_extract])
        intro i h1 h2; simp [Array.getElem_extract]
      rw [hE1, List.take_append_drop]
    have hCollectPrefix : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
        (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
        (∀ fn ∈ fs, ∀ op, (∃ x ∈ fn.body, HasRuntimeOpInstr op x) → op = .inc 1 true) →
        let res := fs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) st
        ((∃ fn ∈ fs, ∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x) →
          res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
        (¬ (∃ fn ∈ fs, ∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
        (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
      have hInstrOnly : ∀ (ins : Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
          (∀ op, HasRuntimeOpInstr op ins → op = .inc 1 true) →
          let res := Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st ins
          (HasRuntimeOpInstr (.inc 1 true) ins →
            res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
          (¬ HasRuntimeOpInstr (.inc 1 true) ins → res.1 = st.1) ∧
          (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
        intro ins; induction hSzI : sizeOf ins using Nat.strongRecOn generalizing ins with
        | _ _ ihI =>
            subst hSzI
            have hListOnly : ∀ (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
                sizeOf xs < sizeOf ins →
                (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
                (∀ x ∈ xs, ∀ op, HasRuntimeOpInstr op x → op = .inc 1 true) →
                let res := xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st
                ((∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) →
                  res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
                (¬ (∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
                (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
              intro xs; induction xs with
              | nil => intro st _ hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
              | cons hd tl ihL =>
                  intro st hLt hStI hOnly
                  have hHd := ihI (sizeOf hd) (by simp only [List.cons.sizeOf_spec] at hLt; omega) hd rfl st hStI
                    (fun op hO => hOnly hd List.mem_cons_self op hO)
                  have hTl := ihL (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd)
                    (by simp only [List.cons.sizeOf_spec] at hLt; omega) hHd.2.2
                    (fun x hx => hOnly x (List.mem_cons_of_mem _ hx))
                  dsimp only at hHd hTl ⊢; rw [List.foldl_cons]
                  refine ⟨fun hEx => ?_, fun hNo => ?_, hTl.2.2⟩
                  · by_cases hH : HasRuntimeOpInstr (.inc 1 true) hd
                    · have hSt1 := hHd.1 hH
                      have hCont1 : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = true := by
                        rw [hHd.2.2, hSt1]; split
                        · exact (hStI _).mp ‹_›
                        · simp
                      by_cases hT : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x
                      · rw [hTl.1 hT, hCont1]; simp [hSt1]
                      · rw [hTl.2.1 hT, hSt1]
                    · have hSt1 := hHd.2.1 hH
                      have hT : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x := by
                        rcases hEx with ⟨x, hx, hX⟩; simp only [List.mem_cons] at hx
                        rcases hx with rfl | hInT; exact absurd hX hH; exact ⟨x, hInT, hX⟩
                      have hContEq : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                        rw [Bool.eq_iff_iff, hHd.2.2, hSt1, hStI]
                      rw [hTl.1 hT, hContEq, hSt1]
                  · have hNH : ¬ HasRuntimeOpInstr (.inc 1 true) hd := fun h => hNo ⟨hd, List.mem_cons_self, h⟩
                    have hNT : ¬ (∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨x, hx, hX⟩ => hNo ⟨x, List.mem_cons_of_mem _ hx, hX⟩
                    rw [hTl.2.1 hNT, hHd.2.1 hNH]
            intro st hStI hOnly; cases ins with
            | call t => cases t with
                | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨(fun h => by unfold HasRuntimeOpInstr at h; cases h), fun _ => rfl, hStI⟩
                | runtime op =>
                    unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                    have hEqI : op = .inc 1 true := hOnly op (by simp [HasRuntimeOpInstr]); subst hEqI
                    refine ⟨fun _ => by split <;> rfl, fun h => absurd (by simp [HasRuntimeOpInstr]) h, fun o => ?_⟩
                    split
                    · exact hStI o
                    · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push,
                        List.mem_append, List.mem_singleton, hStI o]
                      exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩
            | block l b =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                have hB := hListOnly b st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩))
                exact ⟨fun h => hB.1 (by unfold HasRuntimeOpInstr at h; obtain ⟨x, hx, hX⟩ := h; exact ⟨x, hx, hX⟩),
                  fun h => hB.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩)), hB.2.2⟩
            | loop l b =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                have hB := hListOnly b st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩))
                exact ⟨fun h => hB.1 (by unfold HasRuntimeOpInstr at h; obtain ⟨x, hx, hX⟩ := h; exact ⟨x, hx, hX⟩),
                  fun h => hB.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩)), hB.2.2⟩
            | ifElse t e =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                have hT := hListOnly t st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact Or.inl ⟨x, hx, hX⟩))
                have hE := hListOnly e (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st) (by simp +arith) hT.2.2
                  (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact Or.inr ⟨x, hx, hX⟩))
                refine ⟨fun h => ?_, fun h => ?_, hE.2.2⟩
                · by_cases hHT : ∃ x ∈ t, HasRuntimeOpInstr (.inc 1 true) x
                  · have h1 := hT.1 hHT
                    have hC1 : (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = true := by
                      rw [hT.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                    by_cases hHE : ∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x
                    · rw [hE.1 hHE, hC1]; simp [h1]
                    · rw [hE.2.1 hHE, h1]
                  · have h1 := hT.2.1 hHT
                    have hHE : ∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x := by
                      unfold HasRuntimeOpInstr at h
                      rcases h with ⟨x, hx, hX⟩ | ⟨x, hx, hX⟩
                      · exact absurd ⟨x, hx, hX⟩ hHT
                      · exact ⟨x, hx, hX⟩
                    have hCEq : (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                      rw [Bool.eq_iff_iff, hT.2.2, h1, hStI]
                    rw [hE.1 hHE, hCEq, h1]
                · have hNT : ¬ (∃ x ∈ t, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact Or.inl ⟨x, hx, hX⟩)
                  have hNE : ¬ (∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact Or.inr ⟨x, hx, hX⟩)
                  rw [hE.2.1 hNE, hT.2.1 hNT]
            | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨(fun h => by unfold HasRuntimeOpInstr at h; cases h), fun _ => rfl, hStI⟩
      have hBodyOnly : ∀ (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
          (∀ x ∈ xs, ∀ op, HasRuntimeOpInstr op x → op = .inc 1 true) →
          let res := xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st
          ((∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) →
            res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
          (¬ (∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
          (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
        intro xs; induction xs with
        | nil => intro st hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
        | cons hd tl ihL =>
            intro st hStI hOnly
            have hHd := hInstrOnly hd st hStI (fun op hO => hOnly hd List.mem_cons_self op hO)
            have hTl := ihL (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd) hHd.2.2
              (fun x hx => hOnly x (List.mem_cons_of_mem _ hx))
            dsimp only at hHd hTl ⊢; rw [List.foldl_cons]
            refine ⟨fun hEx => ?_, fun hNo => ?_, hTl.2.2⟩
            · by_cases hH : HasRuntimeOpInstr (.inc 1 true) hd
              · have h1 := hHd.1 hH
                have hC1 : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = true := by
                  rw [hHd.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                by_cases hT : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x
                · rw [hTl.1 hT, hC1]; simp [h1]
                · rw [hTl.2.1 hT, h1]
              · have h1 := hHd.2.1 hH
                have hT : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x := by
                  rcases hEx with ⟨x, hx, hX⟩; simp only [List.mem_cons] at hx
                  rcases hx with rfl | hInT; exact absurd hX hH; exact ⟨x, hInT, hX⟩
                have hCEq : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                  rw [Bool.eq_iff_iff, hHd.2.2, h1, hStI]
                rw [hTl.1 hT, hCEq, h1]
            · have hNH : ¬ HasRuntimeOpInstr (.inc 1 true) hd := fun h => hNo ⟨hd, List.mem_cons_self, h⟩
              have hNT : ¬ (∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨x, hx, hX⟩ => hNo ⟨x, List.mem_cons_of_mem _ hx, hX⟩
              rw [hTl.2.1 hNT, hHd.2.1 hNH]
      intro fs; induction fs with
      | nil => intro st hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
      | cons fn tl ihF =>
          intro st hStI hOnly
          have hHd := hBodyOnly fn.body st hStI (fun x hx op hO => hOnly fn List.mem_cons_self op ⟨x, hx, hO⟩)
          have hTl := ihF (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st) hHd.2.2
            (fun g hg => hOnly g (List.mem_cons_of_mem _ hg))
          dsimp only at hHd hTl ⊢; rw [List.foldl_cons]
          refine ⟨fun hEx => ?_, fun hNo => ?_, hTl.2.2⟩
          · by_cases hH : ∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x
            · have h1 := hHd.1 hH
              have hC1 : (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = true := by
                rw [hHd.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
              by_cases hT : ∃ g ∈ tl, ∃ x ∈ g.body, HasRuntimeOpInstr (.inc 1 true) x
              · rw [hTl.1 hT, hC1]; simp [h1]
              · rw [hTl.2.1 hT, h1]
            · have h1 := hHd.2.1 hH
              have hT : ∃ g ∈ tl, ∃ x ∈ g.body, HasRuntimeOpInstr (.inc 1 true) x := by
                rcases hEx with ⟨g, hg, hG⟩; simp only [List.mem_cons] at hg
                rcases hg with rfl | hInT; exact absurd hG hH; exact ⟨g, hInT, hG⟩
              have hCEq : (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                rw [Bool.eq_iff_iff, hHd.2.2, h1, hStI]
              rw [hTl.1 hT, hCEq, h1]
          · have hNH : ¬ (∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x) := fun h => hNo ⟨fn, List.mem_cons_self, h⟩
            have hNT : ¬ (∃ g ∈ tl, ∃ x ∈ g.body, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨g, hg, hG⟩ => hNo ⟨g, List.mem_cons_of_mem _ hg, hG⟩
            rw [hTl.2.1 hNT, hHd.2.1 hNH]
    unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
    dsimp only; simp only [Array.size_empty]; rw [← Array.foldl_toList, hSplitFns, List.foldl_append]
    let stPre := (fns'.extract 0 (m.functions.size + 1)).toList.foldl
      (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state)
      (#[], Std.HashSet.emptyWithCapacity (0 + fns'.size))
    have hPreCap : stPre.1 = m.runtimeOperations.filter keep ∧ ∀ op, stPre.2.contains op = true ↔ op ∈ stPre.1.toList := by
      have hCapEq : ∀ (xs : List Function) (n1 n2 : Nat),
          let r1 := xs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state)
            (#[], Std.HashSet.emptyWithCapacity n1)
          let r2 := xs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state)
            (#[], Std.HashSet.emptyWithCapacity n2)
          r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) := by
        have hGen : ∀ (xs : List Function) (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp),
            s1.1 = s2.1 →
            (∀ op, s1.2.contains op = true ↔ op ∈ s1.1.toList) →
            (∀ op, s2.2.contains op = true ↔ op ∈ s2.1.toList) →
            let r1 := xs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) s1
            let r2 := xs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) s2
            r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) ∧
            (∀ op, r2.2.contains op = true ↔ op ∈ r2.1.toList) := by
          have hStepI : ∀ (ins : Instruction) (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp),
              s1.1 = s2.1 →
              (∀ op, s1.2.contains op = true ↔ op ∈ s1.1.toList) →
              (∀ op, s2.2.contains op = true ↔ op ∈ s2.1.toList) →
              let r1 := Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s1 ins
              let r2 := Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s2 ins
              r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) ∧
              (∀ op, r2.2.contains op = true ↔ op ∈ r2.1.toList) := by
            intro ins; induction hSzI : sizeOf ins using Nat.strongRecOn generalizing ins with
            | _ _ ihI =>
                subst hSzI
                have hStepL : ∀ (l : List Instruction) (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp),
                    sizeOf l < sizeOf ins → s1.1 = s2.1 →
                    (∀ op, s1.2.contains op = true ↔ op ∈ s1.1.toList) →
                    (∀ op, s2.2.contains op = true ↔ op ∈ s2.1.toList) →
                    let r1 := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s1
                    let r2 := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s2
                    r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) ∧
                    (∀ op, r2.2.contains op = true ↔ op ∈ r2.1.toList) := by
                  intro l; induction l with
                  | nil => intro s1 s2 _ hE h1 h2; exact ⟨hE, h1, h2⟩
                  | cons hd tl ihL =>
                      intro s1 s2 hLt hE h1 h2; rw [List.foldl_cons, List.foldl_cons]
                      have hH := ihI (sizeOf hd) (by simp only [List.cons.sizeOf_spec] at hLt; omega) hd rfl s1 s2 hE h1 h2
                      exact ihL _ _ (by simp only [List.cons.sizeOf_spec] at hLt; omega) hH.1 hH.2.1 hH.2.2
                intro s1 s2 hE h1 h2; cases ins with
                | call t => cases t with
                    | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨hE, h1, h2⟩
                    | runtime op =>
                        unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                        have hCEq : s1.2.contains op = s2.2.contains op := by rw [Bool.eq_iff_iff, h1, h2, hE]
                        rw [hCEq]; cases hC : s2.2.contains op with
                        | true => exact ⟨hE, h1, h2⟩
                        | false =>
                            refine ⟨by simp [hE], fun o => ?_, fun o => ?_⟩
                            · simp only [Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push, List.mem_append, List.mem_singleton, h1 o]
                              exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩
                            · simp only [Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push, List.mem_append, List.mem_singleton, h2 o]
                              exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩
                | block _ b => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact hStepL b s1 s2 (by simp +arith) hE h1 h2
                | loop _ b => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact hStepL b s1 s2 (by simp +arith) hE h1 h2
                | ifElse t e =>
                    unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                    have hT := hStepL t s1 s2 (by simp +arith) hE h1 h2
                    exact hStepL e _ _ (by simp +arith) hT.1 hT.2.1 hT.2.2
                | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨hE, h1, h2⟩
          have hStepB : ∀ (l : List Instruction) (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp),
              s1.1 = s2.1 → (∀ op, s1.2.contains op = true ↔ op ∈ s1.1.toList) →
              (∀ op, s2.2.contains op = true ↔ op ∈ s2.1.toList) →
              let r1 := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s1
              let r2 := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s2
              r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) ∧
              (∀ op, r2.2.contains op = true ↔ op ∈ r2.1.toList) := by
            intro l; induction l with
            | nil => intro s1 s2 hE h1 h2; exact ⟨hE, h1, h2⟩
            | cons hd tl ihL =>
                intro s1 s2 hE h1 h2; rw [List.foldl_cons, List.foldl_cons]
                have hH := hStepI hd s1 s2 hE h1 h2; exact ihL _ _ hH.1 hH.2.1 hH.2.2
          intro xs; induction xs with
          | nil => intro s1 s2 hE h1 h2; exact ⟨hE, h1, h2⟩
          | cons fn tl ih =>
              intro s1 s2 hE h1 h2; rw [List.foldl_cons, List.foldl_cons]
              have hH := hStepB fn.body s1 s2 hE h1 h2; exact ih _ _ hH.1 hH.2.1 hH.2.2
        intro xs n1 n2
        have h := hGen xs (#[], Std.HashSet.emptyWithCapacity n1) (#[], Std.HashSet.emptyWithCapacity n2) rfl
          (fun _ => by simp [Std.HashSet.contains_emptyWithCapacity]) (fun _ => by simp [Std.HashSet.contains_emptyWithCapacity])
        exact ⟨h.1, h.2.1⟩
      have hC := hCapEq (fns'.extract 0 (m.functions.size + 1)).toList (0 + fns'.size) (0 + (fns'.extract 0 (m.functions.size + 1)).size)
      refine ⟨?_, hC.2⟩
      rw [hC.1]
      unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom at hPreEq
      dsimp only at hPreEq; simp only [Array.size_empty] at hPreEq
      rw [← Array.foldl_toList] at hPreEq
      exact hPreEq
    have hRes := hCollectPrefix (fns'.toList.drop (m.functions.size + 1)) stPre hPreCap.2 hTailOnly
    have hNotC : stPre.2.contains (.inc 1 true) = false := by
      cases hC : stPre.2.contains (.inc 1 true)
      · rfl
      · exact absurd ((hPreCap.2 _).mp hC) (by rw [hPreCap.1]; exact hNoIncInBase)
    have hFin := hRes.1 hTailHas
    rw [hNotC] at hFin; simp only [Bool.false_eq_true, ↓reduceIte, hPreCap.1] at hFin
    exact hFin
  · have hTarget : pm.runtimeOperations.filter (fun op => (lookup op).isNone) = m.runtimeOperations.filter keep := by
      rw [hSt.rtOpsEq]; unfold plan1RtOps
      cases hE : plan1ExtraInc m stage with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hBaseEq.symm
      | true =>
          simp only [↓reduceIte]
          have hLSome : (lookup (.inc 1 true)).isNone = false := by
            cases hL : lookup (.inc 1 true) with
            | none => exact absurd ⟨hE, hL⟩ hPushInc
            | some _ => rfl
          apply Array.toList_inj.mp
          rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil, hLSome]
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          rw [← Array.toList_filter, ← hBaseEq]
    rw [hTarget]
    refine collectRuntimeOps_plan1_eq m fns' keep hSz hSk hProbeLen hProbeIdx ?_ hSt.mRtNodup
    intro i hi hGe op ⟨x, hx, hX⟩
    by_cases hLt : i < pm.functions.size
    · have hAt : fns'[i] = { pm.functions[i] with body := pm.functions[i].body.map f } := by
        dsimp only [fns']; rw [Array.getElem_append_left (by simp; exact hLt), Array.getElem_map]
      rw [hAt] at hx; dsimp only at hx
      obtain ⟨hN, y, hy, hY⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op pm.functions[i].body).mp ⟨x, hx, hX⟩
      have hInExt : pm.functions[i] ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList := by
        rw [Array.mem_toList_iff, Array.mem_iff_getElem]
        exact ⟨i - (m.functions.size + 1), by simp; omega, by simp [Array.getElem_extract]; congr 1; omega⟩
      have ⟨hEqI, _, hInPm⟩ := (hSt.newFnsMeta _ hInExt).2.2.2 op ⟨y, hy, hY⟩
      subst hEqI
      rw [hSt.rtOpsEq, mem_plan1RtOps_iff] at hInPm
      rcases hInPm with ⟨hInM, hK1⟩ | ⟨hE, _⟩
      · rw [Array.toList_filter, List.mem_filter]; exact ⟨hInM, by simp [keep, hK1, hN]⟩
      · exact absurd ⟨hE, hN⟩ hPushInc
    · have hGePm : (pm.functions.map fun fn => { fn with body := fn.body.map f }).size ≤ i := by simp; omega
      have hAt : fns'[i] = added[i - (pm.functions.map fun fn => { fn with body := fn.body.map f }).size]'(by
          simp only [fns', Array.size_append] at hi; omega) := by
        dsimp only [fns']; rw [Array.getElem_append_right hGePm]
      rw [hAt] at hx
      exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (hAddNoRt _ (Array.getElem_mem_toList _) x hx) op)

/-- Stage 1 → 2: `.isShared` (run iff `.isShared ∈ m.runtimeOperations`). -/
theorem plan1_step_isShared
    (m pm1 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hSt1 : Plan1State m pm1 1) :
    ∃ pm2,
      rlApplySteps false (if m.runtimeOperations.contains .isShared then [.isShared] else []) pm1 = .ok pm2 ∧
      Plan1State m pm2 2 := by
  by_cases hIS : m.runtimeOperations.contains .isShared = true
  · simp only [hIS, ↓reduceIte, rlApplySteps, rlApplyStep, rlTransform, Except.mapError,
      Bind.bind, Except.bind, pure, Except.pure, ResidentRuntime.internalizeIsShared,
      rrInternalizeOp, rrValidateInput, rrValidateOutput]
    have hISInM : RuntimeOp.isShared ∈ m.runtimeOperations.toList :=
      (array_contains_iff_mem m.runtimeOperations .isShared).mp hIS
    have hISIn1 : RuntimeOp.isShared ∈ pm1.runtimeOperations.toList := by
      rw [hSt1.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]
      exact ⟨hISInM, by decide⟩
    have hISCont : pm1.runtimeOperations.contains .isShared = true :=
      (array_contains_iff_mem pm1.runtimeOperations .isShared).mpr hISIn1
    have hFresh := plan1State_name_fresh hSt1 hVal hSrcZero ResidentRuntime.isSharedName
      (by rw [coreFamilyOfName_isShared]; omega)
    let lookup : RuntimeOp → Option Name := fun op =>
      if op == .isShared then some ResidentRuntime.isSharedName else none
    let fMap := rrRewriteRuntimeInstr .isShared ResidentRuntime.isSharedName
    have hfMap : IsRuntimeCallMap lookup fMap :=
      instruction_mapCalls_isRuntimeCallMap lookup
    have hFindNone : (pm1.functions.map (rrRewriteRuntimeFn .isShared ResidentRuntime.isSharedName)).find?
        (·.name == ResidentRuntime.isSharedName) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      intro fn hfn hEq
      rw [Array.toList_map] at hfn
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
      have hT : pm1.functions.any (·.name == ResidentRuntime.isSharedName) = true := by
        rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, by simpa [rrRewriteRuntimeFn] using hEq⟩
      rw [hT] at hFresh; exact absurd hFresh.2.1 (by decide)
    have hISNoRt : ∀ i ∈ ResidentRuntime.isSharedFunction.body, NoRuntimeOpInstr i :=
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)
    let fns2 := (pm1.functions.map (rrRewriteRuntimeFn .isShared ResidentRuntime.isSharedName)).push ResidentRuntime.isSharedFunction
    have hFns2Eq : fns2 = (pm1.functions.map fun fn => { fn with body := fn.body.map fMap }) ++ #[ResidentRuntime.isSharedFunction] := by
      apply Array.toList_inj.mp; simp [fns2, fMap, rrRewriteRuntimeFn]
    have hRt2Eq : Fir.Wasm.collectRuntimeOps fns2 = pm1.runtimeOperations.filter (fun op => (lookup op).isNone) := by
      rw [hFns2Eq]
      exact collectRuntimeOps_plan1_after_map hSt1 lookup fMap hfMap #[ResidentRuntime.isSharedFunction]
        (fun af haf => by simp only [List.mem_singleton] at haf; subst haf; exact hISNoRt)
    have hExtEmp : pm1.imports.filter (·.operation?.isNone) = #[] := by
      rw [hSt1.importsEq]; exact runtimeImports_filter_none _
    let rt2 := pm1.runtimeOperations.filter (fun op => (lookup op).isNone)
    let pm2 : Fir.Wasm.Module := {
      pm1 with
      imports := rt2.mapIdx runtimeImport
      functions := fns2
      exports := Fir.Wasm.addUnique pm1.exports ResidentRuntime.isSharedName
      runtimeOperations := rt2
      memory := some ResidentRuntime.residentMemory }
    refine ⟨pm2, ?_, ?_⟩
    · unfold rrInternalizeOpUnchecked
      simp only [hISCont, Bool.false_eq_true, ↓reduceIte, hFresh.1,
        Bind.bind, Except.bind]
      rcases hSt1.memoryShape.1 with hMemN | hMemR
      · simp only [hMemN, pure, Except.pure, hFindNone]
        simp [pm2, fns2, rt2, hRt2Eq, hExtEmp]
      · have hRefl : (ResidentRuntime.residentMemory == ResidentRuntime.residentMemory) = true := by decide
        simp only [hMemR, hRefl, ↓reduceIte, pure, Except.pure, hFindNone]
        simp [pm2, fns2, rt2, hRt2Eq, hExtEmp]
    · exact plan1State_step_runtimeMap hVal hNoExt hSt1 (by omega) (by omega) (fun _ => by omega) lookup fMap hfMap
        #[ResidentRuntime.isSharedFunction] hFns2Eq (by simp)
        (fun af haf => by
          simp only [List.mem_singleton] at haf; subst haf
          exact ⟨by rw [show ResidentRuntime.isSharedFunction.name = ResidentRuntime.isSharedName from rfl, coreFamilyOfName_isShared],
            noCacheGlobal_of_noGlobalAccess _ _ (by decide +kernel),
            fun op ⟨i, hi, hI⟩ => absurd hI (noRuntimeOp_not_hasRuntimeOp i (hISNoRt i hi) op)⟩)
        (fun op nm hL _ => by
          dsimp only [lookup] at hL
          cases hE : (op == .isShared) with
          | false => simp [hE] at hL
          | true =>
              simp only [hE, ↓reduceIte, Option.some.injEq] at hL
              have hOpEq := beq_iff_eq.mp hE; subst hOpEq; subst hL
              exact ⟨ResidentRuntime.isSharedFunction, by simp, rfl, by simp [ResidentRuntime.isSharedFunction, Function.signature, RuntimeOp.signature]⟩)
        (fun h => by omega) (fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h) rfl
        (fun op _ => by simp only [plan1Keep, lookup]; cases hE : (op == .isShared) <;> simp [hE, bne])
        rfl
        (firstDuplicateIndexed?_none_of_nodup_poly _ (addUnique_nodup _ _ (firstDuplicateIndexed?_none_nodup _ hSt1.exportsOk.1)))
        (fun e he => by
          rw [show pm2.exports = Fir.Wasm.addUnique pm1.exports ResidentRuntime.isSharedName from rfl, addUnique_mem_iff] at he
          rcases he with hO | rfl
          · exact Or.inl hO
          · exact Or.inr (by simp [ResidentRuntime.isSharedFunction]))
        rfl rfl rfl rfl ⟨#[], by simp [pm2], fun _ h => by simp at h⟩
        ⟨Or.inr rfl, fun h => by omega⟩
        (fun res _ _ _ hMemR _ af haf => by
          simp only [List.mem_singleton] at haf; subst haf
          exact validateFunction_isShared res (hMemR rfl))
        (fun _ h => by omega) (fun h => by omega)
  · simp only [hIS, Bool.false_eq_true, ↓reduceIte, rlApplySteps, pure, Except.pure]
    refine ⟨pm1, rfl, {
      hSt1 with
      newFnsMeta := fun nf hnf =>
        let ⟨h1, h2, h3, h4⟩ := hSt1.newFnsMeta nf hnf
        ⟨h1, by omega, h3, fun op hHas => let ⟨hA, _, hC⟩ := h4 op hHas; ⟨hA, by omega, hC⟩⟩
      rtOpsEq := by
        rw [hSt1.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)),
            plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]
        apply Array.toList_inj.mp; rw [Array.toList_filter, Array.toList_filter]
        have hGo : ∀ (l : List RuntimeOp), (∀ op ∈ l, op ≠ .isShared) →
            l.filter (plan1Keep 1) = l.filter (plan1Keep 2) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hNe
              have hNeA : (a != .isShared) = true := by simp [bne, hNe a List.mem_cons_self]
              simp only [List.filter_cons, plan1Keep, hNeA]
              simp [ih (fun y hy => hNe y (List.mem_cons_of_mem _ hy))]
        exact hGo m.runtimeOperations.toList (fun op hOp hEq => by
          subst hEq; exact hIS ((array_contains_iff_mem m.runtimeOperations .isShared).mpr hOp))
      hasIncInNewFns := fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h
      memoryShape := ⟨hSt1.memoryShape.1, hSt1.memoryShape.2.1, hSt1.memoryShape.2.2.1, fun h => by omega⟩
      allocatorPresent := fun h => by omega
      closureGlobalsPresent := fun h => by omega
    }⟩

/-- Stage 2 → 2: `.getObjTagNatAvailable` is a no-op on closed modules (zero external imports). -/
theorem plan1_step_getObjTagNat
    {m pm : Fir.Wasm.Module} {stage : Nat} (hSt : Plan1State m pm stage) :
    rlApplyStep false .getObjTagNatAvailable pm = .ok pm := by
  unfold rlApplyStep rlTransform ResidentRuntime.internalizeGetObjTagNat rrValidateInput
  have hEmpty : pm.imports.filter (·.declaration? == some ResidentRuntime.getObjTagNatDeclaration) = #[] := by
    rw [hSt.importsEq]
    apply Array.toList_inj.mp; rw [Array.toList_filter]
    have hGo : ∀ (xs : List Fir.Wasm.Import), (∀ x ∈ xs, x.declaration? = none) →
        xs.filter (·.declaration? == some ResidentRuntime.getObjTagNatDeclaration) = [] := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hAll; rw [List.filter_cons, hAll hd List.mem_cons_self]
          exact ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
    exact hGo _ (fun imp hImp => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?])
  simp [hEmpty, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]

/-- `Nat.repr` digits never contain `'_'`, and `Nat.repr` is injective on `Nat`. -/
theorem nat_toDigitsCore_digits (fuel n : Nat) (acc : List Char)
    (hAcc : ∀ c ∈ acc, '0' ≤ c ∧ c ≤ '9') :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n acc, '0' ≤ c ∧ c ≤ '9' := by
  induction fuel generalizing n acc with
  | zero => exact hAcc
  | succ f ih =>
      unfold Nat.toDigitsCore
      have hDig : '0' ≤ Nat.digitChar (n % 10) ∧ Nat.digitChar (n % 10) ≤ '9' := by
        have hLt : n % 10 < 10 := Nat.mod_lt n (by omega)
        have hCases : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
            n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
        rcases hCases with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      by_cases h0 : n / 10 = 0
      · simp only [h0, ↓reduceIte, List.mem_cons]
        rintro c (rfl | hIn)
        · exact hDig
        · exact hAcc c hIn
      · simp only [h0, ↓reduceIte]
        exact ih (n / 10) (Nat.digitChar (n % 10) :: acc) (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hIn
          · exact hDig
          · exact hAcc c hIn)

theorem nat_repr_no_underscore (n : Nat) : '_' ∉ (Nat.repr n).toList := by
  intro hMem
  have hEq : (Nat.repr n).toList = Nat.toDigits 10 n := by
    unfold Nat.repr; exact String.toList_ofList
  rw [hEq] at hMem
  have hRng := nat_toDigitsCore_digits (n + 1) n [] (fun _ h => by cases h) '_' hMem
  exact absurd hRng (by decide)

theorem list_append_split_sep {α : Type} [DecidableEq α] (sep : α)
    (a1 a2 b1 b2 : List α) (h1 : sep ∉ a1) (h2 : sep ∉ a2)
    (hEq : a1 ++ sep :: b1 = a2 ++ sep :: b2) : a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
      cases a2 with
      | nil => simp only [List.nil_append, List.cons.injEq] at hEq; exact ⟨rfl, hEq.2⟩
      | cons x xs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
          exact absurd (hEq.1 ▸ List.mem_cons_self) h2
  | cons x xs ih =>
      cases a2 with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
          exact absurd (hEq.1.symm ▸ List.mem_cons_self) h1
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          have ⟨hXs, hBs⟩ := ih ys (fun h => h1 (List.mem_cons_of_mem _ h))
            (fun h => h2 (List.mem_cons_of_mem _ h)) hEq.2
          exact ⟨by rw [hEq.1, hXs], hBs⟩

theorem nat_repr_inj (a b : Nat) (h : Nat.repr a = Nat.repr b) : a = b := by
  have hParse : ∀ (fuel n : Nat) (acc : List Char), n < fuel →
      (Nat.toDigitsCore 10 fuel n acc).foldl (fun v c => v * 10 + (c.toNat - '0'.toNat)) 0 =
        acc.foldl (fun v c => v * 10 + (c.toNat - '0'.toNat)) n := by
    intro fuel; induction fuel with
    | zero => intro _ _ hLt; omega
    | succ f ih =>
        intro n acc hLt
        unfold Nat.toDigitsCore
        have hDigVal : (Nat.digitChar (n % 10)).toNat - '0'.toNat = n % 10 := by
          have hM : n % 10 < 10 := Nat.mod_lt n (by omega)
          have hC : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
              n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
          rcases hC with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
        by_cases h0 : n / 10 = 0
        · simp only [h0, ↓reduceIte, List.foldl_cons, Nat.zero_mul, Nat.zero_add, hDigVal]
          have hEqN : n % 10 = n := Nat.mod_eq_of_lt (by omega)
          rw [hEqN]
        · simp only [h0, ↓reduceIte]
          rw [ih (n / 10) (Nat.digitChar (n % 10) :: acc) (by omega), List.foldl_cons, hDigVal]
          have hDivMod : n / 10 * 10 + n % 10 = n := by omega
          rw [hDivMod]
  have h1 := hParse (a + 1) a [] (Nat.lt_succ_self a)
  have h2 := hParse (b + 1) b [] (Nat.lt_succ_self b)
  have hL : (Nat.repr a).toList = (Nat.repr b).toList := congrArg String.toList h
  have hEqA : (Nat.repr a).toList = Nat.toDigits 10 a := by unfold Nat.repr; exact String.toList_ofList
  have hEqB : (Nat.repr b).toList = Nat.toDigits 10 b := by unfold Nat.repr; exact String.toList_ofList
  rw [hEqA, hEqB] at hL
  unfold Nat.toDigits at hL
  have hF := congrArg (List.foldl (fun v c => v * 10 + (c.toNat - '0'.toNat)) 0) hL
  rw [h1, h2] at hF
  exact hF

theorem noGlobalAccessBool_normRemap (gMap : Nat → Nat) (i : Instruction) :
    noGlobalAccessBool (normRemapInstr gMap i) = noGlobalAccessBool i := by
  induction hSz : sizeOf i using Nat.strongRecOn generalizing i with
  | _ _ ih =>
      subst hSz
      cases i with
      | block _ b =>
          unfold normRemapInstr noGlobalAccessBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noGlobalAccessBool (normRemapInstr gMap x) = noGlobalAccessBool x) →
              (normRemapInstrs gMap l).all noGlobalAccessBool = l.all noGlobalAccessBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          exact hGo b (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.block.sizeOf_spec]; omega) x rfl)
      | loop _ b =>
          unfold normRemapInstr noGlobalAccessBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noGlobalAccessBool (normRemapInstr gMap x) = noGlobalAccessBool x) →
              (normRemapInstrs gMap l).all noGlobalAccessBool = l.all noGlobalAccessBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          exact hGo b (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.loop.sizeOf_spec]; omega) x rfl)
      | ifElse t e =>
          unfold normRemapInstr noGlobalAccessBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noGlobalAccessBool (normRemapInstr gMap x) = noGlobalAccessBool x) →
              (normRemapInstrs gMap l).all noGlobalAccessBool = l.all noGlobalAccessBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          rw [hGo t (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.ifElse.sizeOf_spec]; omega) x rfl),
            hGo e (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.ifElse.sizeOf_spec]; omega) x rfl)]
      | _ => unfold normRemapInstr noGlobalAccessBool; rfl

theorem noRuntimeOpBool_normRemap (gMap : Nat → Nat) (i : Instruction) :
    noRuntimeOpBool (normRemapInstr gMap i) = noRuntimeOpBool i := by
  induction hSz : sizeOf i using Nat.strongRecOn generalizing i with
  | _ _ ih =>
      subst hSz
      cases i with
      | call t => cases t <;> (unfold normRemapInstr noRuntimeOpBool; rfl)
      | block _ b =>
          unfold normRemapInstr noRuntimeOpBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noRuntimeOpBool (normRemapInstr gMap x) = noRuntimeOpBool x) →
              (normRemapInstrs gMap l).all noRuntimeOpBool = l.all noRuntimeOpBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          exact hGo b (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.block.sizeOf_spec]; omega) x rfl)
      | loop _ b =>
          unfold normRemapInstr noRuntimeOpBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noRuntimeOpBool (normRemapInstr gMap x) = noRuntimeOpBool x) →
              (normRemapInstrs gMap l).all noRuntimeOpBool = l.all noRuntimeOpBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          exact hGo b (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.loop.sizeOf_spec]; omega) x rfl)
      | ifElse t e =>
          unfold normRemapInstr noRuntimeOpBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noRuntimeOpBool (normRemapInstr gMap x) = noRuntimeOpBool x) →
              (normRemapInstrs gMap l).all noRuntimeOpBool = l.all noRuntimeOpBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          rw [hGo t (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.ifElse.sizeOf_spec]; omega) x rfl),
            hGo e (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.ifElse.sizeOf_spec]; omega) x rfl)]
      | _ => unfold normRemapInstr noRuntimeOpBool; rfl

theorem noGlobalAccess_of_normRemap_eq (gMap : Nat → Nat) (xs ys : List Instruction)
    (hEq : normRemapInstrs id xs = normRemapInstrs gMap ys) (hY : ys.all noGlobalAccessBool = true) :
    xs.all noGlobalAccessBool = true := by
  have hAll : ∀ (g : Nat → Nat) (l : List Instruction),
      (normRemapInstrs g l).all noGlobalAccessBool = l.all noGlobalAccessBool := by
    intro g l; induction l with
    | nil => rfl
    | cons a tl ih => rw [normRemapInstrs_cons, List.all_cons, List.all_cons, noGlobalAccessBool_normRemap, ih]
  rw [← hAll id xs, hEq, hAll gMap ys]; exact hY

theorem noRuntimeOp_of_normRemap_eq (gMap : Nat → Nat) (xs ys : List Instruction)
    (hEq : normRemapInstrs id xs = normRemapInstrs gMap ys) (hY : ys.all noRuntimeOpBool = true) :
    xs.all noRuntimeOpBool = true := by
  have hAll : ∀ (g : Nat → Nat) (l : List Instruction),
      (normRemapInstrs g l).all noRuntimeOpBool = l.all noRuntimeOpBool := by
    intro g l; induction l with
    | nil => rfl
    | cons a tl ih => rw [normRemapInstrs_cons, List.all_cons, List.all_cons, noRuntimeOpBool_normRemap, ih]
  rw [← hAll id xs, hEq, hAll gMap ys]; exact hY

theorem noCacheGlobal_of_normRemap_eq (gMap : Nat → Nat) (c : Nat) (xs ys : List Instruction)
    (hEq : normRemapInstrs id xs = normRemapInstrs gMap ys) (hMap : ∀ idx, c ≤ gMap idx) :
    NoCacheGlobalAccessInInstrs c xs := by
  have hId : ∀ (l : List Instruction),
      NoCacheGlobalAccessInInstrs c (normRemapInstrs id l) → NoCacheGlobalAccessInInstrs c l := by
    intro l
    induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
    | _ _ ih =>
        subst hSz; cases l with
        | nil => intro _; unfold NoCacheGlobalAccessInInstrs; trivial
        | cons a rest =>
            rw [normRemapInstrs_cons]; intro hN
            unfold NoCacheGlobalAccessInInstrs at hN ⊢
            refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl hN.2⟩
            cases a with
            | globalGet _ _ | globalSet _ _ => exact hN.1
            | block _ b => exact ih (sizeOf b) (by simp +arith) b rfl hN.1
            | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hN.1
            | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hN.1.1, ih (sizeOf e) (by simp +arith) e rfl hN.1.2⟩
            | _ => trivial
  exact hId xs (hEq ▸ noCacheGlobal_of_normRemap gMap c ys hMap)

theorem readProjectionName?_inj (op1 op2 : RuntimeOp) (nm : Name)
    (h1 : ResidentRuntime.readProjectionName? op1 = some nm)
    (h2 : ResidentRuntime.readProjectionName? op2 = some nm) :
    op1 = op2 := by
  cases op1 with
  | objectProj i1 r1 =>
      unfold ResidentRuntime.readProjectionName? at h1
      dsimp only [RuntimeOp.constructorAccess] at h1
      cases hs1 : rrObjProjSuffix? r1 with
      | none => simp [hs1] at h1
      | some s1 =>
          simp only [hs1, Option.map_some, Option.some.injEq] at h1
          cases op2 with
          | objectProj i2 r2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              dsimp only [RuntimeOp.constructorAccess] at h2
              cases hs2 : rrObjProjSuffix? r2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs2, Option.map_some, Option.some.injEq] at h2
                  have hEq := h1.trans h2.symm
                  unfold Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg String.toList hStr
                  simp only [toString, id_eq, String.toList_append] at hL
                  have hDrop := congrArg (List.drop 10) hL
                  have hSp : (Nat.repr i1).toList ++ '_' :: s1.toList = (Nat.repr i2).toList ++ '_' :: s2.toList := by
                    simpa [List.append_assoc, Nat.repr] using hDrop
                  have ⟨hI, hS⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore i1) (nat_repr_no_underscore i2) hSp
                  have hIEq : i1 = i2 := nat_repr_inj i1 i2 (by rw [← String.ofList_toList (s := Nat.repr i1), ← String.ofList_toList (s := Nat.repr i2), hI])
                  have hSEq : s1 = s2 := by rw [← String.ofList_toList (s := s1), ← String.ofList_toList (s := s2), hS]
                  subst hIEq; subst hSEq
                  cases r1 <;> cases r2 <;> simp [rrObjProjSuffix?] at hs1 hs2 <;> try rfl
                  all_goals (rw [← hs1] at hs2; contradiction)
          | usizeProj i2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              simp only [RuntimeOp.constructorAccess, Option.some.injEq] at h2
              have hEq := h1.trans h2.symm
              unfold Name.mkSimple at hEq; injection hEq with _ hStr
              have hL := congrArg (fun s => (s.toList)[4]?) hStr
              simp [toString, id_eq, String.toList_append] at hL
          | scalarProj w2 b2 r2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              dsimp only [RuntimeOp.constructorAccess] at h2
              cases hs2 : rrScalarProjSuffix? r2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs2, Option.map_some, Option.some.injEq] at h2
                  have hEq := h1.trans h2.symm
                  unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg (fun s => (s.toList)[4]?) hStr
                  simp [toString, id_eq, String.toList_append] at hL
          | _ => simp [ResidentRuntime.readProjectionName?] at h2
  | usizeProj i1 =>
      unfold ResidentRuntime.readProjectionName? at h1
      simp only [RuntimeOp.constructorAccess, Option.some.injEq] at h1
      cases op2 with
      | objectProj i2 r2 =>
          unfold ResidentRuntime.readProjectionName? at h2
          dsimp only [RuntimeOp.constructorAccess] at h2
          cases hs2 : rrObjProjSuffix? r2 with
          | none => simp [hs2] at h2
          | some s2 =>
              simp only [hs2, Option.map_some, Option.some.injEq] at h2
              have hEq := h1.trans h2.symm
              unfold Name.mkSimple at hEq; injection hEq with _ hStr
              have hL := congrArg (fun s => (s.toList)[4]?) hStr
              simp [toString, id_eq, String.toList_append] at hL
      | usizeProj i2 =>
          unfold ResidentRuntime.readProjectionName? at h2
          simp only [RuntimeOp.constructorAccess, Option.some.injEq] at h2
          have hEq := h1.trans h2.symm
          unfold Name.mkSimple at hEq; injection hEq with _ hStr
          have hL := congrArg String.toList hStr
          simp only [toString, id_eq, String.toList_append] at hL
          have hDrop := congrArg (List.drop 10) hL
          have hR : (Nat.repr i1).toList = (Nat.repr i2).toList := by simpa [Nat.repr] using hDrop
          have hIEq : i1 = i2 := nat_repr_inj i1 i2 (by rw [← String.ofList_toList (s := Nat.repr i1), ← String.ofList_toList (s := Nat.repr i2), hR])
          subst hIEq; rfl
      | scalarProj w2 b2 r2 =>
          unfold ResidentRuntime.readProjectionName? at h2
          dsimp only [RuntimeOp.constructorAccess] at h2
          cases hs2 : rrScalarProjSuffix? r2 with
          | none => simp [hs2] at h2
          | some s2 =>
              simp only [hs2, Option.map_some, Option.some.injEq] at h2
              have hEq := h1.trans h2.symm
              unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
              have hL := congrArg (fun s => (s.toList)[4]?) hStr
              simp [toString, id_eq, String.toList_append] at hL
      | _ => simp [ResidentRuntime.readProjectionName?] at h2
  | scalarProj w1 b1 r1 =>
      unfold ResidentRuntime.readProjectionName? at h1
      dsimp only [RuntimeOp.constructorAccess] at h1
      cases hs1 : rrScalarProjSuffix? r1 with
      | none => simp [hs1] at h1
      | some s1 =>
          simp only [hs1, Option.map_some, Option.some.injEq] at h1
          cases op2 with
          | objectProj i2 r2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              dsimp only [RuntimeOp.constructorAccess] at h2
              cases hs2 : rrObjProjSuffix? r2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs2, Option.map_some, Option.some.injEq] at h2
                  have hEq := h1.trans h2.symm
                  unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg (fun s => (s.toList)[4]?) hStr
                  simp [toString, id_eq, String.toList_append] at hL
          | usizeProj i2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              simp only [RuntimeOp.constructorAccess, Option.some.injEq] at h2
              have hEq := h1.trans h2.symm
              unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
              have hL := congrArg (fun s => (s.toList)[4]?) hStr
              simp [toString, id_eq, String.toList_append] at hL
          | scalarProj w2 b2 r2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              dsimp only [RuntimeOp.constructorAccess] at h2
              cases hs2 : rrScalarProjSuffix? r2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs2, Option.map_some, Option.some.injEq] at h2
                  have hNoU1 : '_' ∉ s1.toList := by cases r1 <;> simp [rrScalarProjSuffix?] at hs1 <;> subst hs1 <;> decide
                  have hNoU2 : '_' ∉ s2.toList := by cases r2 <;> simp [rrScalarProjSuffix?] at hs2 <;> subst hs2 <;> decide
                  have hEq := h1.trans h2.symm
                  unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg String.toList hStr
                  simp only [toString, id_eq, String.toList_append] at hL
                  have hDrop := congrArg (List.drop 10) hL
                  have hSp1 : s1.toList ++ '_' :: ((Nat.repr w1).toList ++ '_' :: (Nat.repr b1).toList) =
                      s2.toList ++ '_' :: ((Nat.repr w2).toList ++ '_' :: (Nat.repr b2).toList) := by
                    simpa [List.append_assoc, Nat.repr] using hDrop
                  have ⟨hS, hRest⟩ := list_append_split_sep '_' _ _ _ _ hNoU1 hNoU2 hSp1
                  have ⟨hW, hB⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore w1) (nat_repr_no_underscore w2) hRest
                  have hSEq : s1 = s2 := by rw [← String.ofList_toList (s := s1), ← String.ofList_toList (s := s2), hS]
                  have hWEq : w1 = w2 := nat_repr_inj w1 w2 (by rw [← String.ofList_toList (s := Nat.repr w1), ← String.ofList_toList (s := Nat.repr w2), hW])
                  have hBEq : b1 = b2 := nat_repr_inj b1 b2 (by rw [← String.ofList_toList (s := Nat.repr b1), ← String.ofList_toList (s := Nat.repr b2), hB])
                  subst hSEq; subst hWEq; subst hBEq
                  cases r1 <;> cases r2 <;> simp [rrScalarProjSuffix?] at hs1 hs2 <;> try rfl
                  all_goals (rw [← hs1] at hs2; contradiction)
          | _ => simp [ResidentRuntime.readProjectionName?] at h2
  | _ => simp [ResidentRuntime.readProjectionName?] at h1

theorem list_mapM_ok_of_forall {α β ε : Type} (f : α → Except ε β)
    (P : α → β → Prop) (xs : List α)
    (h : ∀ x ∈ xs, ∃ y, f x = .ok y ∧ P x y) :
    ∃ ys, xs.mapM f = .ok ys ∧ ys.length = xs.length ∧
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), P xs[i] ys[i] := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, fun i h1 _ => by simp at h1⟩
  | cons a tl ih =>
      obtain ⟨b, hb, hP⟩ := h a List.mem_cons_self
      obtain ⟨bs, hbs, hLen, hIdx⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨b :: bs, ?_, by simp [hLen], fun i h1 h2 => ?_⟩
      · rw [List.mapM_cons, hb]; simp only [Bind.bind, Except.bind, hbs, pure, Except.pure]
      · cases i with
        | zero => exact hP
        | succ k => exact hIdx k (by simpa using h1) (by simpa using h2)

theorem array_mapM_eq_ok_of_forall {ε α β : Type} (xs : Array α) (ys : Array β)
    (f : α → Except ε β)
    (hSz : xs.size = ys.size)
    (hElem : ∀ (i : Nat) (h1 : i < xs.size) (h2 : i < ys.size), f xs[i] = .ok ys[i]) :
    xs.mapM f = .ok ys := by
  rw [Array.mapM_eq_mapM_toList]
  have hGo : ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), f l1[i] = .ok l2[i]) →
      l1.mapM f = .ok l2 := by
    intro l1; induction l1 with
    | nil => intro l2 hL _; cases l2 with | nil => rfl | cons _ _ => simp at hL
    | cons a t1 ih =>
        intro l2 hL hE; cases l2 with
        | nil => simp at hL
        | cons b t2 =>
            have h0 : f a = .ok b := hE 0 (by simp) (by simp)
            rw [List.mapM_cons, h0]
            simp only [Bind.bind, Except.bind, ih t2 (by simpa using hL) (fun i h1 h2 => hE (i + 1) (by simpa using h1) (by simpa using h2)), pure, Except.pure]
  rw [hGo xs.toList ys.toList (by simpa using hSz) (fun i h1 h2 => by simpa using hElem i h1 h2)]
  simp [Functor.map, Except.map]

/-- Stage 2 → 3: `.readProjections`. -/
theorem plan1_step_readProjections
    (m pm2 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt2 : Plan1State m pm2 2) :
    ∃ pm3,
      rlApplyStep false .readProjections pm2 = .ok pm3 ∧
      Plan1State m pm3 3 := by
  unfold rlApplyStep rlTransform ResidentRuntime.internalizeReadProjections rrValidateInput rrValidateOutput
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  let ops := pm2.runtimeOperations.filter ResidentRuntime.supportsReadProjection
  have hBuildOne : ∀ op ∈ ops.toList,
      ∃ (nm : Name) (fn : Function),
        ResidentRuntime.readProjectionName? op = some nm ∧
        rrReadProjectionFn op = .ok fn ∧
        fn.name = nm ∧ fn.signature = op.signature ∧
        coreFamilyOfName nm = 3 ∧
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧
        (∀ i ∈ fn.body, NoRuntimeOpInstr i) := by
    intro op hOp
    simp only [ops, Array.toList_filter, List.mem_filter] at hOp
    have hInM := plan1State_rtOpsSub_of_noExtra hSt2 (plan1ExtraInc_false_of_lt6 m (by omega)) op hOp.1
    have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
    cases op with
    | objectProj idx res =>
        obtain ⟨hNmSome, hOff⟩ := hC
        unfold ResidentRuntime.readProjectionName? at hNmSome ⊢
        dsimp only [RuntimeOp.constructorAccess] at hNmSome ⊢
        cases hSuf : rrObjProjSuffix? res with
        | none => simp [hSuf] at hNmSome
        | some suf =>
            simp only [hSuf, Option.map_some]
            have hOffOk : rrCheckedProjOffset (ConstructorField.slotOffset idx) =
                .ok (UInt32.ofNat (ConstructorField.slotOffset idx)) := by
              unfold rrCheckedProjOffset; simp only [hOff, ↓reduceIte]; rfl
            have hNmEq : ResidentRuntime.readProjectionName? (.objectProj idx res) = some (Name.mkSimple s!"fir_oproj_{idx}_{suf}") := by
              unfold ResidentRuntime.readProjectionName?; dsimp only [RuntimeOp.constructorAccess]; rw [hSuf]; rfl
            cases hFn : rrObjectProjectionFn idx res with
            | error e =>
                unfold rrObjectProjectionFn at hFn
                simp only [hNmEq, hOffOk, Bind.bind, Except.bind, pure, Except.pure] at hFn
                cases hFn
            | ok fn =>
                have hFnSpec : fn.name = Name.mkSimple s!"fir_oproj_{idx}_{suf}" ∧
                    fn.signature = (RuntimeOp.objectProj idx res).signature := by
                  unfold rrObjectProjectionFn at hFn
                  simp only [hNmEq, hOffOk, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                  have hP : fn.params = #[(⟨`object⟩, .tobject)] := by rw [← hFn]; rfl
                  have hR : fn.results = #[res] := by rw [← hFn]; rfl
                  exact ⟨by rw [← hFn]; rfl, by simp [Function.signature, RuntimeOp.signature, hP, hR]⟩
                have hNorm : ∃ ref : Function, rrObjectProjectionFn 0 res = .ok ref ∧
                    normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                    ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                  have hStepK : (match rrObjectProjectionFn 0 res with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true →
                      ∃ ref, rrObjectProjectionFn 0 res = .ok ref ∧
                        normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                        ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                    intro hDec
                    cases h0 : rrObjectProjectionFn 0 res with
                    | error _ => rw [h0] at hDec; cases hDec
                    | ok ref =>
                        rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
                        refine ⟨ref, rfl, ?_, hDec.1, hDec.2⟩
                        unfold rrObjectProjectionFn at h0 hFn
                        have hNm0 : ResidentRuntime.readProjectionName? (.objectProj 0 res) = some (Name.mkSimple s!"fir_oproj_{0}_{suf}") := by
                          unfold ResidentRuntime.readProjectionName?; dsimp only [RuntimeOp.constructorAccess]; rw [hSuf]; rfl
                        have h0Off : rrCheckedProjOffset (ConstructorField.slotOffset 0) = .ok (UInt32.ofNat 32) := by
                          unfold rrCheckedProjOffset; rfl
                        simp only [hNm0, h0Off, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                        simp only [hNmEq, hOffOk, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                        rw [← hFn, ← h0]; cases res <;> simp [rrObjProjSuffix?] at hSuf <;> rfl
                  cases res <;> simp [rrObjProjSuffix?] at hSuf <;> exact hStepK (by decide +kernel)
                obtain ⟨ref, _, hNormEq, hRefNoG, hRefNoRt⟩ := hNorm
                refine ⟨Name.mkSimple s!"fir_oproj_{idx}_{suf}", fn, rfl, hFn, hFnSpec.1, hFnSpec.2,
                  coreFamilyOfName_readProj (.objectProj idx res) _ hNmEq,
                  noCacheGlobal_of_noGlobalAccess _ _ (noGlobalAccess_of_normRemap_eq id _ _ hNormEq hRefNoG),
                  fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hNormEq hRefNoRt) i hi)⟩
    | usizeProj idx =>
        have hOff : ConstructorField.slotOffset idx < UInt32.size := hC
        have hOffOk : rrCheckedProjOffset (ConstructorField.slotOffset idx) =
            .ok (UInt32.ofNat (ConstructorField.slotOffset idx)) := by
          unfold rrCheckedProjOffset; simp only [hOff, ↓reduceIte]; rfl
        have hNmEq : ResidentRuntime.readProjectionName? (.usizeProj idx) = some (Name.mkSimple s!"fir_uproj_{idx}") := rfl
        cases hFn : rrUsizeProjectionFn idx with
        | error e =>
            unfold rrUsizeProjectionFn at hFn
            simp only [hNmEq, hOffOk, Bind.bind, Except.bind, pure, Except.pure] at hFn
            cases hFn
        | ok fn =>
            have hFnSpec : fn.name = Name.mkSimple s!"fir_uproj_{idx}" ∧
                fn.signature = (RuntimeOp.usizeProj idx).signature := by
              unfold rrUsizeProjectionFn at hFn
              simp only [hNmEq, hOffOk, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
              have hP : fn.params = #[(⟨`object⟩, .tobject)] := by rw [← hFn]; rfl
              have hR : fn.results = #[.usize] := by rw [← hFn]; rfl
              exact ⟨by rw [← hFn]; rfl, by simp [Function.signature, RuntimeOp.signature, hP, hR]⟩
            have hNorm : ∃ ref : Function, rrUsizeProjectionFn 0 = .ok ref ∧
                normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
              have hDec : (match rrUsizeProjectionFn 0 with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true := by decide +kernel
              cases h0 : rrUsizeProjectionFn 0 with
              | error _ => rw [h0] at hDec; cases hDec
              | ok ref =>
                  rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
                  refine ⟨ref, rfl, ?_, hDec.1, hDec.2⟩
                  unfold rrUsizeProjectionFn at h0 hFn
                  have hNm0 : ResidentRuntime.readProjectionName? (.usizeProj 0) = some (Name.mkSimple s!"fir_uproj_{0}") := rfl
                  have h0Off : rrCheckedProjOffset (ConstructorField.slotOffset 0) = .ok (UInt32.ofNat 32) := by
                    unfold rrCheckedProjOffset; rfl
                  simp only [hNm0, h0Off, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                  simp only [hNmEq, hOffOk, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                  rw [← hFn, ← h0]; rfl
            obtain ⟨ref, _, hNormEq, hRefNoG, hRefNoRt⟩ := hNorm
            refine ⟨Name.mkSimple s!"fir_uproj_{idx}", fn, hNmEq, hFn, hFnSpec.1, hFnSpec.2,
              coreFamilyOfName_readProj (.usizeProj idx) _ hNmEq,
              noCacheGlobal_of_noGlobalAccess _ _ (noGlobalAccess_of_normRemap_eq id _ _ hNormEq hRefNoG),
              fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hNormEq hRefNoRt) i hi)⟩
    | scalarProj w b res =>
        obtain ⟨hNmSome, hOff⟩ := hC
        unfold ResidentRuntime.readProjectionName? at hNmSome ⊢
        dsimp only [RuntimeOp.constructorAccess] at hNmSome ⊢
        cases hSuf : rrScalarProjSuffix? res with
        | none => simp [hSuf] at hNmSome
        | some suf =>
            simp only [hSuf, Option.map_some]
            have hOffOk : rrCheckedProjOffset (ConstructorField.scalarOffset w b) =
                .ok (UInt32.ofNat (ConstructorField.scalarOffset w b)) := by
              unfold rrCheckedProjOffset; simp only [hOff, ↓reduceIte]; rfl
            have hNmEq : ResidentRuntime.readProjectionName? (.scalarProj w b res) = some (ResidentRuntime.scalarReadName suf w b) := by
              unfold ResidentRuntime.readProjectionName?; dsimp only [RuntimeOp.constructorAccess]; rw [hSuf]; rfl
            cases hFn : rrScalarProjectionFn w b res with
            | error e =>
                unfold rrScalarProjectionFn at hFn
                simp only [hNmEq, hOffOk, Bind.bind, Except.bind, pure, Except.pure] at hFn
                cases hFn
            | ok fn =>
                have hFnSpec : fn.name = ResidentRuntime.scalarReadName suf w b ∧
                    fn.signature = (RuntimeOp.scalarProj w b res).signature := by
                  unfold rrScalarProjectionFn at hFn
                  simp only [hNmEq, hOffOk, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                  rw [← hFn]; exact ⟨rfl, by simp [Function.signature, RuntimeOp.signature]⟩
                have hNorm : ∃ ref : Function, rrScalarProjectionFn 0 0 res = .ok ref ∧
                    normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                    ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                  have hStepK : (match rrScalarProjectionFn 0 0 res with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true →
                      ∃ ref, rrScalarProjectionFn 0 0 res = .ok ref ∧
                        normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                        ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                    intro hDec
                    cases h0 : rrScalarProjectionFn 0 0 res with
                    | error _ => rw [h0] at hDec; cases hDec
                    | ok ref =>
                        rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
                        refine ⟨ref, rfl, ?_, hDec.1, hDec.2⟩
                        unfold rrScalarProjectionFn at h0 hFn
                        have hNm0 : ResidentRuntime.readProjectionName? (.scalarProj 0 0 res) = some (ResidentRuntime.scalarReadName suf 0 0) := by
                          unfold ResidentRuntime.readProjectionName?; dsimp only [RuntimeOp.constructorAccess]; rw [hSuf]; rfl
                        have h0Off : rrCheckedProjOffset (ConstructorField.scalarOffset 0 0) = .ok (UInt32.ofNat 32) := by
                          unfold rrCheckedProjOffset; rfl
                        simp only [hNm0, h0Off, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                        simp only [hNmEq, hOffOk, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                        rw [← hFn, ← h0]; cases res <;> simp [rrScalarProjSuffix?] at hSuf <;> rfl
                  cases res <;> simp [rrScalarProjSuffix?] at hSuf <;> exact hStepK (by decide +kernel)
                obtain ⟨ref, _, hNormEq, hRefNoG, hRefNoRt⟩ := hNorm
                refine ⟨ResidentRuntime.scalarReadName suf w b, fn, rfl, hFn, hFnSpec.1, hFnSpec.2,
                  coreFamilyOfName_readProj (.scalarProj w b res) _ hNmEq,
                  noCacheGlobal_of_noGlobalAccess _ _ (noGlobalAccess_of_normRemap_eq id _ _ hNormEq hRefNoG),
                  fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hNormEq hRefNoRt) i hi)⟩
    | _ => simp [ResidentRuntime.supportsReadProjection, ResidentRuntime.readProjectionName?] at hOp
  let buildFn : RuntimeOp → Except ResidentRuntime.LinkError rrRuntimeBinding := fun operation => do
    let some name := ResidentRuntime.readProjectionName? operation |
      throw (.unsupportedProjection 0 0 .erased)
    let function ← rrReadProjectionFn operation
    return rrRuntimeBindingMk operation name function
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun op b => match b with
      | rrRuntimeBindingMk op0 nm fn =>
          op0 = op ∧ ResidentRuntime.readProjectionName? op = some nm ∧ rrReadProjectionFn op = .ok fn ∧
          fn.name = nm ∧ fn.signature = op.signature ∧ coreFamilyOfName nm = 3 ∧
          NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i)
    ops.toList (fun op hOp => by
      obtain ⟨nm, fn, hNm, hFn, hFNm, hFSig, hFam, hNoC, hNoRt⟩ := hBuildOne op hOp
      exact ⟨rrRuntimeBindingMk op nm fn, by simp [buildFn, hNm, hFn, Bind.bind, Except.bind, pure, Except.pure],
        rfl, hNm, hFn, hFNm, hFSig, hFam, hNoC, hNoRt⟩)
  let bindings : Array rrRuntimeBinding := bsList.toArray
  have hMapMArr : ops.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList, hMapML]; rfl
  have hBProps : ∀ b ∈ bindings.toList, match b with
      | rrRuntimeBindingMk op nm fn =>
          op ∈ ops.toList ∧ ResidentRuntime.readProjectionName? op = some nm ∧ rrReadProjectionFn op = .ok fn ∧
          fn.name = nm ∧ fn.signature = op.signature ∧ coreFamilyOfName nm = 3 ∧
          NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (by simpa [bindings] using hb)
    have h1 : i < ops.toList.length := by omega
    have hP := hBsIdx i h1 hi
    rcases hB : bsList[i] with ⟨op0, nm0, fn0⟩
    rw [hB] at hP; obtain ⟨rfl, hRest⟩ := hP
    exact ⟨List.getElem_mem h1, hRest⟩
  have hOpsInB : ∀ op ∈ ops.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 = op := by
    intro op hOp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hOp
    have h2 : i < bsList.length := by omega
    have hP := hBsIdx i hi h2
    refine ⟨bsList[i], by simp [bindings], ?_⟩
    rcases hB : bsList[i] with ⟨op0, nm0, fn0⟩
    rw [hB] at hP; exact hP.1
  obtain ⟨pm3, added, names, hIntOk, hNamesSome, hNamesNone, hFnsEq, hAddNd, hAddSub, hAllInAdd,
      hRtEq, hImpsEq, hExpNd, hExpMem, hMemEmp, hMemNonEmp, hGlobs, hInits, hCD, hCDesc, hDS⟩ :=
    rrInternalizeOpsUnchecked_ok bindings pm2
      (fun b hb => by
        rcases b with ⟨op, nm, fn⟩; have hIn := (hBProps _ hb).1
        simp only [ops, Array.toList_filter, List.mem_filter] at hIn; exact hIn.1)
      ⟨_, hSt2.importsEq⟩ (fun _ => hSt2.importsEq) hSt2.memoryShape.1
      (fun b hb => by
        rcases b with ⟨op, nm, fn⟩
        have hFam := (hBProps _ hb).2.2.2.2.2.1
        have hFr := plan1State_name_fresh hSt2 hVal hSrcZero nm (by rw [hFam]; omega)
        intro g hg hEq
        have hT : pm2.functions.any (·.name == nm) = true := by
          rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, beq_iff_eq.mpr hEq⟩
        rw [hT] at hFr; cases hFr.2.1)
      (fun b1 hb1 b2 hb2 => by
        rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
        intro hNmEq; subst hNmEq
        have hP1 := hBProps _ hb1; have hP2 := hBProps _ hb2
        have hOpEq := readProjectionName?_inj o1 o2 n1 hP1.2.1 hP2.2.1
        subst hOpEq; exact Except.ok.inj (hP1.2.2.1.symm.trans hP2.2.2.1))
      (fun b1 hb1 b2 hb2 => by
        rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
        intro hOpEq; subst hOpEq
        exact Option.some.inj ((hBProps _ hb1).2.1.symm.trans (hBProps _ hb2).2.1))
      (fun b hb => by
        rcases b with ⟨op, nm, fn⟩; have hP := hBProps _ hb
        exact ⟨hP.2.2.2.1, hP.2.2.2.2.2.2.2⟩)
      hSt2.exportsOk.1
  refine ⟨pm3, ?_, ?_⟩
  · rw [array_mapM_eq_ok_of_forall ops bindings _ (by simp [bindings, hBsLen]) (fun i h1 h2 => by
      have hP := hBsIdx i (by simpa using h1) (by simpa [bindings] using h2)
      rcases hB : bindings[i] with ⟨o, n, f⟩
      have hBi : bsList[i]'(by simpa [bindings] using h2) = rrRuntimeBindingMk o n f := by simpa [bindings] using hB
      rw [hBi] at hP
      simp only [Array.getElem_toList] at hP
      obtain ⟨rfl, hNm, hFn, _⟩ := hP
      simp only [hNm, hFn])]
    dsimp only; rw [hIntOk]
  · have hRtEq' : pm3.runtimeOperations = pm2.runtimeOperations.filter (fun op => (names.get? op).isNone) := by
      rw [hRtEq]; congr 1; funext op
      cases hC : (bindings.map fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0).contains op with
      | true =>
          have hIn := (array_contains_iff_mem _ op).mp hC
          rw [Array.toList_map] at hIn
          obtain ⟨b, hb, hEqB⟩ := List.mem_map.mp hIn
          rcases b with ⟨op0, nm0, fn0⟩; dsimp only at hEqB; subst hEqB
          rw [hNamesSome _ hb]; rfl
      | false =>
          have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
            intro b hb; rcases b with ⟨op0, nm0, fn0⟩; intro hEq
            subst hEq
            have hT : (bindings.map fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0).contains op0 = true :=
              (array_contains_iff_mem _ op0).mpr (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨_, hb, rfl⟩)
            rw [hT] at hC; cases hC
          rw [hNamesNone op hNot]; rfl
    exact plan1State_step_runtimeMap hVal hNoExt hSt2 (by omega) (by omega) (fun _ => by omega) names.get?
      (rrRewriteRuntimeInstrBatch names) (rrRewriteRuntimeInstrBatch_isRuntimeCallMap names)
      added hFnsEq hAddNd
      (fun af haf => by
        obtain ⟨b, hb, hEq⟩ := hAddSub af haf
        rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq
        have hP := hBProps _ hb
        exact ⟨by rw [hP.2.2.2.1]; exact hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
          fun op ⟨i, hi, hI⟩ => absurd hI (noRuntimeOp_not_hasRuntimeOp i (hP.2.2.2.2.2.2.2 i hi) op)⟩)
      (fun op nm hL hInPm => by
        by_cases hInOps : op ∈ ops.toList
        · obtain ⟨b, hb, hEqO⟩ := hOpsInB op hInOps
          rcases b with ⟨o0, n0, f0⟩; dsimp only at hEqO; subst hEqO
          have hNmEq : n0 = nm := Option.some.inj ((hNamesSome _ hb).symm.trans hL)
          subst hNmEq
          have hP := hBProps _ hb
          exact ⟨f0, hAllInAdd _ hb, hP.2.2.2.1, hP.2.2.2.2.1⟩
        · have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
            intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq
            exact hInOps (hBProps _ hb).1
          rw [hNamesNone op hNot] at hL; cases hL)
      (fun h => by omega) (fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h) hRtEq'
      (fun op hOpM => by
        by_cases hK2 : plan1Keep 2 op = true
        · have hIn2 : op ∈ pm2.runtimeOperations.toList := by
            rw [hSt2.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOpM, hK2⟩
          cases hSup : ResidentRuntime.supportsReadProjection op with
          | true =>
              have hInOps : op ∈ ops.toList := by
                simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn2, hSup⟩
              obtain ⟨b, hb, hEqO⟩ := hOpsInB op hInOps
              rcases b with ⟨o0, n0, f0⟩; dsimp only at hEqO; subst hEqO
              rw [hK2, hNamesSome _ hb]; simp [plan1Keep, hSup]
          | false =>
              have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
                intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq
                have hInO := (hBProps _ hb).1
                simp only [ops, Array.toList_filter, List.mem_filter] at hInO
                rw [hSup] at hInO; cases hInO.2
              rw [hK2, hNamesNone op hNot]
              simp only [plan1Keep, hSup] at hK2 ⊢
              simpa [plan1Keep] using hK2
        · have hK2F : plan1Keep 2 op = false := Bool.eq_false_iff.mpr hK2
          rw [hK2F, Bool.false_and]
          simp only [plan1Keep] at hK2F ⊢
          cases h1 : (op != .getTag) <;> cases h2 : (op != .isShared) <;> simp [h1, h2] at hK2F ⊢)
      hImpsEq hExpNd
      (fun e he => by
        rcases (hExpMem e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; rw [Array.toList_map] at hNew ⊢
          obtain ⟨b, hb, hEqN⟩ := List.mem_map.mp hNew
          rcases b with ⟨o, n, f⟩; dsimp only at hEqN; subst hEqN
          exact List.mem_map.mpr ⟨f, hAllInAdd _ hb, (hBProps _ hb).2.2.2.1⟩)
      hInits hCD hCDesc hDS ⟨#[], by simp [hGlobs], fun _ h => by simp at h⟩
      ⟨(by by_cases hE : bindings.isEmpty = true
           · exact Or.inl (by rw [hMemEmp hE])
           · exact Or.inr (hMemNonEmp (Bool.eq_false_iff.mpr hE))),
        fun h => by omega⟩
      (fun res _ _ _ hMemR _ af haf => by
        obtain ⟨b, hb, hEq⟩ := hAddSub af haf
        rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq
        have hNonEmp : bindings.isEmpty = false := by
          cases hE : bindings.isEmpty
          · rfl
          · have hA : bindings = #[] := Array.isEmpty_iff.mp hE
            rw [hA] at hb; cases hb
        exact validateFunction_readProjection res o af (hMemR (by rw [hMemNonEmp hNonEmp]; rfl)) (hBProps _ hb).2.2.1)
      (fun _ h => by omega) (fun h => by omega)

/-- Stage 3 → 4: `.allocator` (`ResidentAllocator.install`). -/
theorem plan1_step_allocator
    (m pm3 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hSt3 : Plan1State m pm3 3) :
    ∃ pm4,
      rlApplyStep false .allocator pm3 = .ok pm4 ∧
      Plan1State m pm4 4 := by
  unfold rlApplyStep rlTransform ResidentAllocator.install
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError]
  have hLoopOk : ∀ (body : Name → PUnit → Except ResidentAllocator.LinkError (ForInStep PUnit)),
      (∀ nm ∈ ResidentAllocator.installedFunctionNames.toList, body nm PUnit.unit = .ok (.yield PUnit.unit)) →
      ForIn.forIn (m := Except ResidentAllocator.LinkError) ResidentAllocator.installedFunctionNames PUnit.unit body = .ok PUnit.unit := by
    intro body hB
    obtain ⟨u, hU, _⟩ := forIn_array_eq_ok_of_inv ResidentAllocator.installedFunctionNames PUnit.unit body
      (fun _ _ => True) trivial (fun pre nm suf _ hEq _ => ⟨PUnit.unit, hB nm (by rw [hEq]; simp), trivial⟩)
    cases u; exact hU
  let frontierIdx := pm3.cacheGlobalCount + pm3.globals.size
  let added := ResidentAllocator.functions frontierIdx
  let newGlob : GlobalDecl := { kind := .uint32, init := .i32 (UInt32.ofNat Concrete.heapBase) }
  let pm4 : Fir.Wasm.Module := {
    pm3 with
    functions := pm3.functions ++ added
    exports := pm3.exports ++ ResidentAllocator.helperNames
    memory := some ResidentRuntime.residentMemory
    globals := pm3.globals.push newGlob }
  have hFnsEq : pm4.functions = (pm3.functions.map fun fn => { fn with body := fn.body.map id }) ++ added := by
    simp only [pm4]; congr 1
    apply Array.ext (by simp)
    intro i h1 h2; simp only [Array.getElem_map, List.map_id]
  have hExpNd4 : firstDuplicateIndexed? pm4.exports = none := by
    apply firstDuplicateIndexed?_none_of_nodup_poly
    rw [show pm4.exports = pm3.exports ++ ResidentAllocator.helperNames from rfl, Array.toList_append, List.nodup_append]
    refine ⟨firstDuplicateIndexed?_none_nodup _ hSt3.exportsOk.1, by decide, fun a ha b hb hEq => ?_⟩
    subst hEq
    have hFam : coreFamilyOfName a = 4 := coreFamilyOfName_allocator a (by
      have hSub : ∀ x ∈ ResidentAllocator.helperNames.toList, x ∈ ResidentAllocator.installedFunctionNames.toList := by decide
      exact hSub a hb)
    have hLe := plan1State_exp_coreFamily_le hSt3 hVal hSrcZero a ha
    omega
  have hPm3CK : pm3.cacheGlobalKinds = m.cacheGlobalKinds := plan1State_cacheGlobalKinds hVal hNoExt hSt3
  have hPm3CC : pm3.cacheGlobalCount = m.cacheGlobalCount := by
    unfold Module.cacheGlobalCount; rw [hSt3.initializersSame]
  have hPm3CKSz : pm3.cacheGlobalKinds.size = pm3.cacheGlobalCount := by
    rw [hPm3CK, hPm3CC]; exact Module.cacheGlobalKinds_size_of_validateModule hVal
  have hFIdxGe : m.cacheGlobalCount ≤ frontierIdx := by
    dsimp only [frontierIdx]; rw [hPm3CC]; omega
  have hExt4 : pm4.functions.extract (m.functions.size + 1) pm4.functions.size =
      pm3.functions.extract (m.functions.size + 1) pm3.functions.size ++ added := by
    simp only [pm4]; apply Array.ext (by simp; have := hSt3.prefixSizeLe; omega)
    intro i h1 h2; simp only [Array.getElem_extract]
    by_cases hLt : i < (pm3.functions.extract (m.functions.size + 1) pm3.functions.size).size
    · rw [Array.getElem_append_left hLt, Array.getElem_extract,
        Array.getElem_append_left (by simp only [Array.size_extract] at hLt; have := hSt3.prefixSizeLe; omega)]
    · have hGe : (pm3.functions.extract (m.functions.size + 1) pm3.functions.size).size ≤ i := Nat.le_of_not_lt hLt
      rw [Array.getElem_append_right hGe,
        Array.getElem_append_right (by simp only [Array.size_extract] at hGe; have := hSt3.prefixSizeLe; omega)]
      congr 1; simp only [Array.size_extract]; have := hSt3.prefixSizeLe; omega
  have hInNew4 : ∀ f ∈ added.toList, f ∈ (pm4.functions.extract (m.functions.size + 1) pm4.functions.size).toList := by
    intro f hf; rw [hExt4, Array.toList_append]; exact List.mem_append_right _ hf
  have hFGlob : pm4.globalKinds[frontierIdx]? = some .uint32 := by
    have hPm4CK : pm4.cacheGlobalKinds = pm3.cacheGlobalKinds := by
      have hCS : ∀ init ∈ m.initializers.toList,
          pm4.callSignature? (.declaration init) = pm3.callSignature? (.declaration init) := by
        intro init hInit
        have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
        have hFnNd : (m.functions.map (·.name)).toList.Nodup :=
          firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
        have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
          imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
        obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
        have hImpNone : pm3.imports.find? (·.declaration? == some init) = none := by
          rw [hSt3.importsEq, ← Array.find?_toList, List.find?_eq_none]
          intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
        have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
        rw [hDeclM] at hSig
        cases hFindM : m.functions.find? (·.name == init) with
        | none => rw [hFindM] at hSig; cases hSig
        | some fnM =>
            rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
            obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
            have hi' : i < m.functions.size := hi
            have hiPm3 : i < pm3.functions.size := by have := hSt3.prefixSizeLe; omega
            have hSk := hSt3.skeletonsKept i hi' hiPm3
            have hFind3 : pm3.functions.find? (·.name == init) = some pm3.functions[i] := by
              rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
              refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, hiPm3, rfl, fun j hj => ?_⟩
              have hSkJ := hSt3.skeletonsKept j (by omega) (by omega)
              rw [Array.getElem_toList, hSkJ.1]; exact hPrevM j hj
            have hFind4 : (pm3.functions ++ added).find? (·.name == init) = some pm3.functions[i] := by
              rw [← Array.find?_toList, Array.toList_append, List.find?_append, Array.find?_toList, hFind3]; rfl
            simp only [Module.callSignature?, pm4, hImpNone, hFind4, hFind3]
      rw [cacheGlobalKinds_eq_foldl pm4, cacheGlobalKinds_eq_foldl pm3,
        show pm4.initializers = pm3.initializers from rfl, hSt3.initializersSame]
      have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
          (∀ x ∈ xs, pm4.callSignature? (.declaration x) = pm3.callSignature? (.declaration x)) →
          xs.foldl (fun kinds name =>
            match pm4.callSignature? (.declaration name) with
            | some signature =>
                match signature.results[0]? with
                | some result => (kinds.push .uint32).push result
                | none => kinds
            | none => kinds) acc =
          xs.foldl (fun kinds name =>
            match pm3.callSignature? (.declaration name) with
            | some signature =>
                match signature.results[0]? with
                | some result => (kinds.push .uint32).push result
                | none => kinds
            | none => kinds) acc := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons hd tl ih => intro acc hEq; simp only [List.foldl_cons, hEq hd List.mem_cons_self]; exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
      exact hGo m.initializers.toList #[] hCS
    simp only [Module.globalKinds, hPm4CK, pm4, Array.map_push]
    have hGe : pm3.cacheGlobalKinds.size ≤ frontierIdx := by
      dsimp only [frontierIdx]; rw [hPm3CKSz]; omega
    rw [Array.getElem?_append_right hGe]
    have hSub : frontierIdx - pm3.cacheGlobalKinds.size = (pm3.globals.map (·.kind)).size := by
      simp only [Array.size_map, frontierIdx, hPm3CKSz]; omega
    rw [hSub, Array.getElem?_push_size]
  have hAllocNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧
      ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf
    have hStep : ∀ (ref : Function),
        normRemapInstrs id af.body = normRemapInstrs (fun _ => frontierIdx) ref.body →
        ref.body.all noRuntimeOpBool = true →
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
      intro ref hN hRt
      exact ⟨noCacheGlobal_of_normRemap_eq (fun _ => frontierIdx) m.cacheGlobalCount af.body ref.body hN (fun _ => hFIdxGe),
        fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq (fun _ => frontierIdx) af.body ref.body hN hRt) i hi)⟩
    simp only [added, ResidentAllocator.functions, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at haf
    rcases haf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hStep (ResidentAllocator.frontierFunction 0) rfl (by decide +kernel)
    · exact hStep (ResidentAllocator.setFrontierFunction 0) rfl (by decide +kernel)
    · exact hStep (ResidentAllocator.rewindFunction 0) rfl (by decide +kernel)
    · exact hStep (ResidentAllocator.allocateFunction 0) rfl (by decide +kernel)
    · exact hStep (ResidentAllocator.recycleFunction 0) rfl (by decide +kernel)
    · exact hStep (ResidentAllocator.oomTrapFunction 0) rfl (by decide +kernel)
    · exact hStep ResidentAllocator.store8Function rfl (by decide +kernel)
    · exact hStep ResidentAllocator.store16Function rfl (by decide +kernel)
    · exact hStep ResidentAllocator.store32Function rfl (by decide +kernel)
    · exact hStep ResidentAllocator.store64Function rfl (by decide +kernel)
  refine ⟨pm4, ?_, ?_⟩
  · rcases hSt3.memoryShape.1 with hMemN | hMemR
    · simp only [hMemN, pure, Except.pure, Bind.bind, Except.bind]
      rw [hLoopOk _ (fun nm hnm => by
        have hFr := plan1State_name_fresh hSt3 hVal hSrcZero nm (by rw [coreFamilyOfName_allocator nm hnm]; omega)
        rw [hFr.1, hFr.2.1, hFr.2.2]; rfl)]
      rfl
    · have hRefl : (ResidentRuntime.residentMemory == ResidentRuntime.residentMemory) = true := by decide
      simp only [hMemR, hRefl, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
      rw [hLoopOk _ (fun nm hnm => by
        have hFr := plan1State_name_fresh hSt3 hVal hSrcZero nm (by rw [coreFamilyOfName_allocator nm hnm]; omega)
        rw [hFr.1, hFr.2.1, hFr.2.2]; rfl)]
      rfl
  · have hRtId : pm4.runtimeOperations = pm3.runtimeOperations.filter (fun _ => true) := by
      apply Array.toList_inj.mp; rw [Array.toList_filter]
      exact (list_filter_true pm3.runtimeOperations.toList).symm
    exact plan1State_step_runtimeMap hVal hNoExt hSt3 (by omega) (by omega) (fun _ => by omega) (fun _ => none) id
      (fun i => by cases i with | call t => cases t <;> rfl | block _ _ => simp | loop _ _ => simp | ifElse _ _ => simp | _ => rfl)
      added hFnsEq (by
        rw [Array.toList_map]
        simp only [added, ResidentAllocator.functions, List.toList_toArray, List.map_cons, List.map_nil,
          ResidentAllocator.frontierFunction, ResidentAllocator.setFrontierFunction, ResidentAllocator.rewindFunction,
          ResidentAllocator.allocateFunction, ResidentAllocator.recycleFunction, ResidentAllocator.oomTrapFunction,
          ResidentAllocator.store8Function, ResidentAllocator.store16Function, ResidentAllocator.store32Function,
          ResidentAllocator.store64Function]
        decide)
      (fun af haf => by
        have hFam : coreFamilyOfName af.name = 4 := by
          apply coreFamilyOfName_allocator
          simp only [added, ResidentAllocator.functions, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at haf
          rcases haf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals (
            simp only [ResidentAllocator.frontierFunction, ResidentAllocator.setFrontierFunction, ResidentAllocator.rewindFunction,
              ResidentAllocator.allocateFunction, ResidentAllocator.recycleFunction, ResidentAllocator.oomTrapFunction,
              ResidentAllocator.store8Function, ResidentAllocator.store16Function, ResidentAllocator.store32Function,
              ResidentAllocator.store64Function]
            decide)
        have ⟨hNoC, hNoRt⟩ := hAllocNoRt af haf
        exact ⟨hFam, hNoC, fun op ⟨i, hi, hI⟩ => absurd hI (noRuntimeOp_not_hasRuntimeOp i (hNoRt i hi) op)⟩)
      (fun _ _ h => by cases h) (fun h => by omega) (fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h) hRtId
      (fun op _ => by simp [plan1Keep])
      hSt3.importsEq hExpNd4
      (fun e he => by
        rw [show pm4.exports = pm3.exports ++ ResidentAllocator.helperNames from rfl, Array.toList_append, List.mem_append] at he
        rcases he with hOld | hNew
        · exact Or.inl hOld
        · right
          have hSub : ∀ x ∈ ResidentAllocator.helperNames.toList, x ∈ (added.map (·.name)).toList := by
            intro x hx
            simp only [ResidentAllocator.helperNames, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [added, ResidentAllocator.functions, ResidentAllocator.frontierFunction,
                ResidentAllocator.setFrontierFunction, ResidentAllocator.rewindFunction,
                ResidentAllocator.allocateFunction, ResidentAllocator.store8Function,
                ResidentAllocator.store16Function, ResidentAllocator.store32Function,
                ResidentAllocator.store64Function]
          exact hSub e hNew)
      rfl rfl rfl rfl ⟨#[newGlob], by simp [pm4], fun g hg => by
        simp only [List.mem_singleton] at hg; subst hg; rfl⟩
      ⟨Or.inr rfl, fun _ => rfl⟩
      (fun res hNewS _ _ hMemR hGlobR af haf =>
        validateFunction_allocator_mem res frontierIdx (hMemR rfl) (hGlobR frontierIdx .uint32 hFGlob)
          (fun f hf => hNewS f (hInNew4 f hf)) af haf)
      (fun _ _ =>
        ⟨frontierIdx,
          ⟨ResidentAllocator.frontierFunction frontierIdx, hInNew4 _ (by simp [added, ResidentAllocator.functions]), rfl, by simp [ResidentAllocator.frontierFunction, Function.signature], rfl⟩,
          ⟨ResidentAllocator.allocateFunction frontierIdx, hInNew4 _ (by simp [added, ResidentAllocator.functions]), rfl, by simp [ResidentAllocator.allocateFunction, Function.signature]⟩,
          ⟨ResidentAllocator.recycleFunction frontierIdx, hInNew4 _ (by simp [added, ResidentAllocator.functions]), rfl, by simp [ResidentAllocator.recycleFunction, Function.signature]⟩,
          ⟨ResidentAllocator.rewindFunction frontierIdx, hInNew4 _ (by simp [added, ResidentAllocator.functions]), rfl, by simp [ResidentAllocator.rewindFunction, Function.signature]⟩,
          hFGlob, hFIdxGe⟩)
      (fun h => by omega)

/-! ### Part 5.3c (continued): Shared Step Helpers & Steps 6–14 (`batch1`) -/

theorem abiWellFormed_of_validateOperations (ops : List RuntimeOp) (idx : Nat)
    (h : validateOperations ops idx = .ok ()) :
    ∀ op ∈ ops, op.abiWellFormed = true := by
  induction ops generalizing idx with
  | nil => intro _ hIn; cases hIn
  | cons op tl ih =>
      unfold validateOperations at h
      cases hWf : op.abiWellFormed with
      | false => simp [hWf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
          simp only [hWf, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at h
          cases hCl : op.isClosure with
          | true => simp [hCl, throw, throwThe, MonadExceptOf.throw] at h
          | false =>
              simp only [hCl, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
              intro x hx; rcases List.mem_cons.mp hx with rfl | hTl
              · exact hWf
              · exact ih (idx + 1) h x hTl

theorem mkSimple_prefix_ord_inj (p : String) (a b : Nat)
    (h : Name.mkSimple (p ++ toString a) = Name.mkSimple (p ++ toString b)) : a = b := by
  unfold Name.mkSimple at h; injection h with _ hStr
  have hL := congrArg String.toList hStr
  simp only [String.toList_append] at hL
  have hR := List.append_cancel_left hL
  exact nat_repr_inj a b (by
    change Nat.repr a = Nat.repr b
    rw [← String.ofList_toList (s := Nat.repr a), ← String.ofList_toList (s := Nat.repr b)]
    simpa [toString] using congrArg String.ofList hR)

theorem foldl_addUnique_props (ns : List Name) (exps : Array Name)
    (hNd : firstDuplicateIndexed? exps = none) :
    firstDuplicateIndexed? (ns.foldl Fir.Wasm.addUnique exps) = none ∧
    ∀ e, e ∈ (ns.foldl Fir.Wasm.addUnique exps).toList ↔ e ∈ exps.toList ∨ e ∈ ns := by
  induction ns generalizing exps with
  | nil => exact ⟨hNd, fun e => by simp⟩
  | cons nm tl ih =>
      rw [List.foldl_cons]
      have hNd1 : firstDuplicateIndexed? (Fir.Wasm.addUnique exps nm) = none :=
        firstDuplicateIndexed?_none_of_nodup_poly _
          (addUnique_nodup exps nm (firstDuplicateIndexed?_none_nodup _ hNd))
      obtain ⟨hR, hMem⟩ := ih (Fir.Wasm.addUnique exps nm) hNd1
      refine ⟨hR, fun e => ?_⟩
      rw [hMem e, addUnique_mem_iff, List.mem_cons]
      constructor
      · rintro ((hE | rfl) | hT)
        · exact Or.inl hE
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hT)
      · rintro (hE | (rfl | hT))
        · exact Or.inl (Or.inl hE)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hT

theorem foldlM_push_distinct_ok {α ε : Type}
    (bs : List α) (getNm : α → Name) (getFn : α → Function)
    (install : Array Function → α → Except ε (Array Function))
    (hInst : ∀ (fns : Array Function) (b : α),
      fns.any (·.name == getNm b) = false → install fns b = .ok (fns.push (getFn b)))
    (baseFns : Array Function)
    (hFnNm : ∀ b ∈ bs, (getFn b).name = getNm b)
    (hNd : (bs.map getNm).Nodup)
    (hFresh : ∀ b ∈ bs, baseFns.any (·.name == getNm b) = false) :
    bs.foldlM install baseFns = .ok (baseFns ++ (bs.map getFn).toArray) := by
  induction bs generalizing baseFns with
  | nil => simp [pure, Except.pure]
  | cons b tl ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rw [List.foldlM_cons, hInst baseFns b (hFresh b List.mem_cons_self)]
      simp only [Bind.bind, Except.bind]
      have hFresh' : ∀ x ∈ tl, (baseFns.push (getFn b)).any (·.name == getNm x) = false := by
        intro x hx
        rw [← Array.any_toList, Array.toList_push, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false, Array.any_toList, hFresh x (List.mem_cons_of_mem _ hx), Bool.false_or,
          hFnNm b List.mem_cons_self]
        cases hEq : (getNm b == getNm x) with
        | false => rfl
        | true =>
            have hE := beq_iff_eq.mp hEq
            exact absurd (hE ▸ List.mem_map.mpr ⟨x, hx, rfl⟩) hNd.1
      rw [ih (baseFns.push (getFn b)) (fun x hx => hFnNm x (List.mem_cons_of_mem _ hx)) hNd.2 hFresh']
      congr 1; apply Array.toList_inj.mp; simp [Array.toList_push]

theorem closureProjectionName?_inj (op1 op2 : RuntimeOp) (nm : Name)
    (h1 : ResidentRuntime.closureProjectionName? op1 = some nm)
    (h2 : ResidentRuntime.closureProjectionName? op2 = some nm) :
    ResidentRuntime.closureProjectionCoordinate? op1 =
    ResidentRuntime.closureProjectionCoordinate? op2 := by
  unfold ResidentRuntime.closureProjectionName? at h1 h2
  cases hc1 : ResidentRuntime.closureProjectionCoordinate? op1 with
  | none => simp [hc1] at h1
  | some p1 =>
      rcases p1 with ⟨i1, k1⟩
      cases hc2 : ResidentRuntime.closureProjectionCoordinate? op2 with
      | none => simp [hc2] at h2
      | some p2 =>
          rcases p2 with ⟨i2, k2⟩
          simp only [hc1, hc2] at h1 h2
          cases hs1 : rrClosureProjSuffix? k1 with
          | none => simp [hs1] at h1
          | some s1 =>
              cases hs2 : rrClosureProjSuffix? k2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs1, hs2, Bind.bind, Option.bind, pure, Pure.pure, Option.some.injEq] at h1 h2
                  have hEq := h1.trans h2.symm
                  unfold Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg String.toList hStr
                  simp only [toString, id_eq, String.toList_append] at hL
                  have hDrop := congrArg (List.drop 10) hL
                  have hSp : (Nat.repr i1).toList ++ '_' :: s1.toList = (Nat.repr i2).toList ++ '_' :: s2.toList := by
                    simpa [List.append_assoc, Nat.repr] using hDrop
                  have ⟨hI, hS⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore i1) (nat_repr_no_underscore i2) hSp
                  have hIEq : i1 = i2 := nat_repr_inj i1 i2 (by rw [← String.ofList_toList (s := Nat.repr i1), ← String.ofList_toList (s := Nat.repr i2), hI])
                  have hSEq : s1 = s2 := by rw [← String.ofList_toList (s := s1), ← String.ofList_toList (s := s2), hS]
                  subst hIEq; subst hSEq
                  have hKEq : k1 = k2 := by
                    cases k1 <;> cases k2 <;> unfold rrClosureProjSuffix? at hs1 hs2 <;> simp at hs1 hs2 <;> try rfl
                    all_goals (rw [← hs1] at hs2; exact absurd hs2 (by decide))
                  subst hKEq; rfl

theorem closureMatchName?_inj (dispatch : Array Name) (op1 op2 : RuntimeOp) (nm : Name)
    (h1 : ResidentRuntime.closureMatchName? dispatch op1 = some nm)
    (h2 : ResidentRuntime.closureMatchName? dispatch op2 = some nm) :
    ResidentRuntime.closureMatchCoordinate? dispatch op1 =
    ResidentRuntime.closureMatchCoordinate? dispatch op2 := by
  unfold ResidentRuntime.closureMatchName? at h1 h2
  cases hc1 : ResidentRuntime.closureMatchCoordinate? dispatch op1 with
  | none => simp [hc1] at h1
  | some p1 =>
      rcases p1 with ⟨t1, a1, f1⟩
      cases hc2 : ResidentRuntime.closureMatchCoordinate? dispatch op2 with
      | none => simp [hc2] at h2
      | some p2 =>
          rcases p2 with ⟨t2, a2, f2⟩
          simp only [hc1, hc2, Option.map_some, Option.some.injEq] at h1 h2
          have hEq := h1.trans h2.symm
          unfold Name.mkSimple at hEq; injection hEq with _ hStr
          have hL := congrArg String.toList hStr
          simp only [toString, id_eq, String.toList_append] at hL
          have hDrop := congrArg (List.drop 11) hL
          have hSp : (Nat.repr t1).toList ++ '_' :: ((Nat.repr a1).toList ++ '_' :: (Nat.repr f1).toList) =
              (Nat.repr t2).toList ++ '_' :: ((Nat.repr a2).toList ++ '_' :: (Nat.repr f2).toList) := by
            simpa [List.append_assoc, Nat.repr] using hDrop
          have ⟨hT, hRest⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore t1) (nat_repr_no_underscore t2) hSp
          have ⟨hA, hF⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore a1) (nat_repr_no_underscore a2) hRest
          have hTEq : t1 = t2 := nat_repr_inj t1 t2 (by rw [← String.ofList_toList (s := Nat.repr t1), ← String.ofList_toList (s := Nat.repr t2), hT])
          have hAEq : a1 = a2 := nat_repr_inj a1 a2 (by rw [← String.ofList_toList (s := Nat.repr a1), ← String.ofList_toList (s := Nat.repr a2), hA])
          have hFEq : f1 = f2 := nat_repr_inj f1 f2 (by rw [← String.ofList_toList (s := Nat.repr f1), ← String.ofList_toList (s := Nat.repr f2), hF])
          subst hTEq; subst hAEq; subst hFEq; rfl

theorem noCacheGlobal_append (c : Nat) (xs ys : List Instruction)
    (hx : NoCacheGlobalAccessInInstrs c xs) (hy : NoCacheGlobalAccessInInstrs c ys) :
    NoCacheGlobalAccessInInstrs c (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
      unfold NoCacheGlobalAccessInInstrs at hx ⊢
      exact ⟨hx.1, ih hx.2⟩

theorem noCacheGlobal_flatMap {α : Type} (c : Nat) (f : α → List Instruction) (xs : List α)
    (h : ∀ x ∈ xs, NoCacheGlobalAccessInInstrs c (f x)) :
    NoCacheGlobalAccessInInstrs c (xs.flatMap f) := by
  induction xs with
  | nil => unfold NoCacheGlobalAccessInInstrs; trivial
  | cons a tl ih =>
      rw [List.flatMap_cons]
      exact noCacheGlobal_append c _ _ (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem noRuntimeOp_append (xs ys : List Instruction)
    (hx : ∀ i ∈ xs, NoRuntimeOpInstr i) (hy : ∀ i ∈ ys, NoRuntimeOpInstr i) :
    ∀ i ∈ xs ++ ys, NoRuntimeOpInstr i := by
  intro i hi; rcases List.mem_append.mp hi with h1 | h2
  · exact hx i h1
  · exact hy i h2

theorem noRuntimeOp_flatMap {α : Type} (f : α → List Instruction) (xs : List α)
    (h : ∀ x ∈ xs, ∀ i ∈ f x, NoRuntimeOpInstr i) :
    ∀ i ∈ xs.flatMap f, NoRuntimeOpInstr i := by
  intro i hi; obtain ⟨x, hx, hI⟩ := List.mem_flatMap.mp hi; exact h x hx i hI

theorem takeClosureApp_ok_and_meta
    (descriptors : Array (Array AbiKind)) (gObj gRem c : Nat) (recycle : Bool)
    (hDescSz : descriptors.size < UInt32.size)
    (hDSz : ∀ d ∈ descriptors, d.size < UInt32.size)
    (hG0 : c ≤ gObj) (hG1 : c ≤ gRem) :
    ∃ fn : Function,
      rrTakeClosureAppFn descriptors (rrClosureAppGlobalsMk gObj gRem) recycle = .ok fn ∧
      fn.name = rrTakeClosureAppName ∧
      fn.signature = { params := #[.tobject], results := #[] } ∧
      NoCacheGlobalAccessInInstrs c fn.body ∧
      (∀ op, (∃ i ∈ fn.body, HasRuntimeOpInstr op i) →
        op = .inc 1 true ∧ descriptors.any (fun d => d.any AbiKind.isObjectField) = true) := by
  have hRetCap : ∀ (d : Array AbiKind), d ∈ descriptors.toList →
      NoCacheGlobalAccessInInstrs c (rrRetainClosureCaptures d) ∧
      (∀ op, (∃ i ∈ rrRetainClosureCaptures d, HasRuntimeOpInstr op i) →
        op = .inc 1 true ∧ descriptors.any (fun d0 => d0.any AbiKind.isObjectField) = true) := by
    intro d hdIn
    constructor
    · refine noCacheGlobal_flatMap c _ _ fun p _ => ?_
      obtain ⟨k, idx⟩ := p; dsimp only
      cases k.isObjectField
      · unfold NoCacheGlobalAccessInInstrs; trivial
      · exact noCacheGlobal_of_noGlobalAccess c _ (by
          unfold rrRetainClosureCapture rrEqualsConst
          simp [noGlobalAccessBool])
    · intro op ⟨i, hi, hI⟩
      obtain ⟨p, hp, hInP⟩ := List.mem_flatMap.mp hi
      rcases p with ⟨k, idx⟩; dsimp only at hInP
      cases hObjK : k.isObjectField with
      | false => simp [hObjK] at hInP
      | true =>
          simp only [hObjK, ↓reduceIte] at hInP
          have hAny : descriptors.any (fun d0 => d0.any AbiKind.isObjectField) = true := by
            rw [← Array.any_toList, List.any_eq_true]
            refine ⟨d, hdIn, ?_⟩
            rw [← Array.any_toList, List.any_eq_true]
            exact ⟨k, mem_fst_of_mem_zipIdx hp, hObjK⟩
          unfold rrRetainClosureCapture rrEqualsConst at hInP
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hInP
          rcases hInP with rfl | rfl | rfl | rfl | rfl
          · simp [HasRuntimeOpInstr] at hI
          · simp [HasRuntimeOpInstr] at hI
          · simp [HasRuntimeOpInstr] at hI
          · simp [HasRuntimeOpInstr] at hI
          · unfold HasRuntimeOpInstr at hI
            rcases hI with ⟨x, hx, _⟩ | ⟨x, hx, hX⟩
            · cases hx
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · simp [HasRuntimeOpInstr] at hX
              · simp [HasRuntimeOpInstr] at hX
              · simp only [HasRuntimeOpInstr] at hX; exact ⟨hX, hAny⟩
  have hBegin : ∀ (d : Array AbiKind), d ∈ descriptors.toList →
      ∃ bb, rrBeginClosureApp (rrClosureAppGlobalsMk gObj gRem) d recycle = .ok bb ∧
        NoCacheGlobalAccessInInstrs c bb ∧
        (∀ op, (∃ i ∈ bb, HasRuntimeOpInstr op i) →
          op = .inc 1 true ∧ descriptors.any (fun d0 => d0.any AbiKind.isObjectField) = true) := by
    intro d hdIn
    have hDLe : d.size < UInt32.size := hDSz d (Array.mem_toList_iff.mp hdIn)
    have hProjLe : (d.foldl (init := 0) fun count kind => if kind == .erased then count else count + 1) ≤ d.size := by
      rw [← Array.foldl_toList]
      have hGo : ∀ (l : List AbiKind) (acc : Nat),
          l.foldl (fun cnt k => if k == .erased then cnt else cnt + 1) acc ≤ acc + l.length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons a tl ih =>
            intro acc; rw [List.foldl_cons]
            by_cases hE : (a == .erased) = true
            · simp only [hE, ↓reduceIte]; have := ih acc; simp at this ⊢; omega
            · simp only [hE, Bool.false_eq_true, ↓reduceIte]; have := ih (acc + 1); simp at this ⊢; omega
      have := hGo d.toList 0; simpa using this
    have hPWord : rrCheckedClosureWord (d.foldl (init := 0) fun count kind => if kind == .erased then count else count + 1) =
        .ok (UInt32.ofNat (d.foldl (init := 0) fun count kind => if kind == .erased then count else count + 1)) := by
      have hLt : (d.foldl (init := 0) fun count kind => if kind == .erased then count else count + 1) < UInt32.size := by omega
      unfold rrCheckedClosureWord; simp only [hLt, ↓reduceIte]; rfl
    unfold rrBeginClosureApp rrProjectedCaptureCount
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hPWord]
    refine ⟨_, rfl, ?_, ?_⟩
    · have hGMap : ∀ idx, c ≤ (fun k => if k == 0 then gObj else gRem) idx := by
        intro idx; cases idx <;> simp [hG0, hG1]
      have hClr : NoCacheGlobalAccessInInstrs c (rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem)) :=
        noCacheGlobal_of_normRemap_eq (fun k => if k == 0 then gObj else gRem) c _ (rrClearClosureApp (rrClosureAppGlobalsMk 0 1)) rfl hGMap
      have hCan : NoCacheGlobalAccessInInstrs c (ResidentRuntime.canonicalClosureApplicationRelease recycle) :=
        noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel)
      have hShPre : NoCacheGlobalAccessInInstrs c
          [.i32Const .uint32 Concrete.stickyRefCountThresholdU32, .localGet ResidentRuntime.closureRefCountLocal, .i32LtU,
            .ifElse [] [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add,
              .localGet ResidentRuntime.closureRefCountLocal, .i32Const .uint32 1, .i32Sub,
              .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]] :=
        noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
      have hClrIf : ∀ (b : Bool), NoCacheGlobalAccessInInstrs c (if b = true then rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem) else []) := by
        intro b; cases b; unfold NoCacheGlobalAccessInInstrs; trivial; exact hClr
      have hExcl : ∀ (b : Bool), NoCacheGlobalAccessInInstrs c
          (if b = true then ResidentRuntime.canonicalClosureApplicationRelease recycle ++ rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem)
           else [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add, .i32Const .uint32 0,
             .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]) := by
        intro b; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
        · simp only [↓reduceIte]
          exact noCacheGlobal_append c _ _ hCan hClr
      have hSh : ∀ (b : Bool), NoCacheGlobalAccessInInstrs c
          ([.i32Const .uint32 Concrete.stickyRefCountThresholdU32, .localGet ResidentRuntime.closureRefCountLocal, .i32LtU,
            .ifElse [] [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add,
              .localGet ResidentRuntime.closureRefCountLocal, .i32Const .uint32 1, .i32Sub,
              .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]] ++ rrRetainClosureCaptures d ++
            (if b = true then rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem) else [])) :=
        fun b => noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ hShPre (hRetCap d hdIn).1) (hClrIf b)
      have hTop : ∀ (pCnt : UInt32), NoCacheGlobalAccessInInstrs c
          ([.globalGet gObj .tobject] ++ rrEqualsConst .tobject 0 ++
            [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet gObj .tobject,
             .i32Const .uint32 pCnt, .globalSet gRem .uint32] ++
            rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag) :=
        fun pCnt => noCacheGlobal_of_normRemap_eq (fun k => if k == 0 then gObj else gRem) c _
          ([.globalGet 0 .tobject] ++ rrEqualsConst .tobject 0 ++
            [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet 0 .tobject,
             .i32Const .uint32 0, .globalSet 1 .uint32] ++
            rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag)
          rfl hGMap
      refine noCacheGlobal_append c _ _ (hTop _) ?_
      unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hClrIf _, ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
      unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩, ?_⟩,
        by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
      unfold NoCacheGlobalAccessInInstrs
      exact ⟨⟨hExcl _, hSh _⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    · intro op ⟨i, hi, hI⟩
      have hNoRt : ∀ (xs : List Instruction), xs.all noRuntimeOpBool = true → ∀ j ∈ xs, ¬ HasRuntimeOpInstr op j :=
        fun xs hAll j hj => noRuntimeOp_not_hasRuntimeOp j (noRuntimeOp_of_bool j (List.all_eq_true.mp hAll j hj)) op
      have hNoClr : ∀ j ∈ rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem), ¬ HasRuntimeOpInstr op j :=
        fun j hj => noRuntimeOp_not_hasRuntimeOp j (noRuntimeOp_of_bool j (List.all_eq_true.mp
          (noRuntimeOp_of_normRemap_eq (fun k => if k == 0 then gObj else gRem) _ (rrClearClosureApp (rrClosureAppGlobalsMk 0 1)) rfl (by decide +kernel)) j hj)) op
      have hNoCan : ∀ j ∈ ResidentRuntime.canonicalClosureApplicationRelease recycle, ¬ HasRuntimeOpInstr op j :=
        hNoRt _ (by cases recycle <;> decide +kernel)
      have hNoTop : ∀ (pCnt : UInt32), ∀ j ∈ ([.globalGet gObj .tobject] ++ rrEqualsConst .tobject 0 ++
            [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet gObj .tobject,
             .i32Const .uint32 pCnt, .globalSet gRem .uint32] ++
            rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag),
          ¬ HasRuntimeOpInstr op j :=
        fun pCnt j hj => noRuntimeOp_not_hasRuntimeOp j (noRuntimeOp_of_bool j (List.all_eq_true.mp
          (noRuntimeOp_of_normRemap_eq (fun k => if k == 0 then gObj else gRem) _
            ([.globalGet 0 .tobject] ++ rrEqualsConst .tobject 0 ++
              [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet 0 .tobject,
               .i32Const .uint32 0, .globalSet 1 .uint32] ++
              rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag)
            rfl (by decide +kernel)) j hj)) op
      rcases List.mem_append.mp hi with hInTop | hInIf
      · exact absurd hI (hNoTop _ i hInTop)
      · simp only [List.mem_singleton] at hInIf; subst hInIf
        unfold HasRuntimeOpInstr at hI
        rcases hI with ⟨j, hj, hJ⟩ | ⟨j, hj, hJ⟩
        · split at hj
          · exact absurd hJ (hNoClr j hj)
          · cases hj
        · rcases List.mem_append.mp hj with hOrdP | hOrdIf
          · exact absurd hJ (hNoRt _ (by decide +kernel) j hOrdP)
          · simp only [List.mem_singleton] at hOrdIf; subst hOrdIf
            unfold HasRuntimeOpInstr at hJ
            rcases hJ with ⟨k, hk, hK⟩ | ⟨k, hk, hK⟩
            · simp only [List.mem_singleton] at hk; subst hk; simp [HasRuntimeOpInstr] at hK
            · rcases List.mem_append.mp hk with hOrd2P | hOrd2If
              · exact absurd hK (hNoRt _ (by decide +kernel) k hOrd2P)
              · simp only [List.mem_singleton] at hOrd2If; subst hOrd2If
                unfold HasRuntimeOpInstr at hK
                rcases hK with ⟨l, hl, hL⟩ | ⟨l, hl, hL⟩
                · split at hl
                  · rcases List.mem_append.mp hl with hC1 | hC2
                    · exact absurd hL (hNoCan l hC1)
                    · exact absurd hL (hNoClr l hC2)
                  · exact absurd hL (hNoRt _ (by decide +kernel) l hl)
                · rcases List.mem_append.mp hl with hSh12 | hSh3
                  · rcases List.mem_append.mp hSh12 with hSh1 | hSh2
                    · exact absurd hL (hNoRt _ (by decide +kernel) l hSh1)
                    · exact (hRetCap d hdIn).2 op ⟨l, hSh2, hL⟩
                  · split at hSh3
                    · exact absurd hL (hNoClr l hSh3)
                    · cases hSh3
  have hDesc : ∀ (n idx : Nat), descriptors.size - idx = n →
      ∃ db, rrClosureDescAppBody descriptors (rrClosureAppGlobalsMk gObj gRem) idx recycle = .ok db ∧
        NoCacheGlobalAccessInInstrs c db ∧
        (∀ op, (∃ i ∈ db, HasRuntimeOpInstr op i) →
          op = .inc 1 true ∧ descriptors.any (fun d0 => d0.any AbiKind.isObjectField) = true) := by
    intro n; induction n with
    | zero =>
        intro idx hN
        have hGe : ¬ idx < descriptors.size := by omega
        unfold rrClosureDescAppBody
        simp only [hGe, ↓reduceDIte, pure, Except.pure]
        exact ⟨[.unreachable], rfl, by simp only [NoCacheGlobalAccessInInstrs, and_self],
          fun _ ⟨i, hi, hI⟩ => by simp only [List.mem_singleton] at hi; subst hi; simp [HasRuntimeOpInstr] at hI⟩
    | succ k ih =>
        intro idx hN
        have hLt : idx < descriptors.size := by omega
        unfold rrClosureDescAppBody
        simp only [hLt, ↓reduceDIte, Bind.bind, Except.bind, pure, Except.pure]
        have hW1 : rrCheckedClosureWord idx = .ok (UInt32.ofNat idx) := by
          have hIdxLt : idx < UInt32.size := by omega
          unfold rrCheckedClosureWord; simp only [hIdxLt, ↓reduceIte]; rfl
        have hW2 : rrCheckedClosureWord descriptors[idx].size = .ok (UInt32.ofNat descriptors[idx].size) := by
          have hDLt := hDSz descriptors[idx] (Array.getElem_mem hLt)
          unfold rrCheckedClosureWord; simp only [hDLt, ↓reduceIte]; rfl
        obtain ⟨bb, hBB, hBNoC, hBOps⟩ := hBegin descriptors[idx] (Array.getElem_mem_toList hLt)
        obtain ⟨rdb, hRDB, hRNoC, hROps⟩ := ih (idx + 1) (by omega)
        rw [hW1, hW2, hBB, hRDB]
        refine ⟨_, rfl, ?_, ?_⟩
        · refine noCacheGlobal_append c _ _ (by simp only [rrEqualsConst, List.cons_append, List.nil_append, NoCacheGlobalAccessInInstrs, and_self]) ?_
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨⟨?_, hRNoC⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
          refine noCacheGlobal_append c _ _ (by simp only [rrEqualsConst, List.cons_append, List.nil_append, NoCacheGlobalAccessInInstrs, and_self]) ?_
          unfold NoCacheGlobalAccessInInstrs
          exact ⟨⟨hBNoC, by simp only [NoCacheGlobalAccessInInstrs, and_self]⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
        · intro op ⟨i, hi, hI⟩
          rcases List.mem_append.mp hi with hP1 | hIf1
          · simp only [rrEqualsConst, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hP1
            rcases hP1 with rfl | rfl | rfl | rfl <;> simp [HasRuntimeOpInstr] at hI
          · simp only [List.mem_singleton] at hIf1; subst hIf1
            unfold HasRuntimeOpInstr at hI
            rcases hI with ⟨j, hj, hJ⟩ | ⟨j, hj, hJ⟩
            · rcases List.mem_append.mp hj with hP2 | hIf2
              · simp only [rrEqualsConst, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hP2
                rcases hP2 with rfl | rfl | rfl | rfl <;> simp [HasRuntimeOpInstr] at hJ
              · simp only [List.mem_singleton] at hIf2; subst hIf2
                unfold HasRuntimeOpInstr at hJ
                rcases hJ with ⟨x, hx, hX⟩ | ⟨x, hx, hX⟩
                · exact hBOps op ⟨x, hx, hX⟩
                · simp only [List.mem_singleton] at hx; subst hx; simp [HasRuntimeOpInstr] at hX
            · exact hROps op ⟨j, hj, hJ⟩
  obtain ⟨db, hDB, hDNoC, hDOps⟩ := hDesc descriptors.size 0 (Nat.sub_zero _)
  unfold rrTakeClosureAppFn
  simp only [hDB, Bind.bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, rfl, by simp [Function.signature], ?_, ?_⟩
  · refine noCacheGlobal_append c _ _ ?_ (by simp only [NoCacheGlobalAccessInInstrs, and_self])
    unfold rrClosureHeapBody rrLiveClosureBody rrRequireFlag rrLoadFlags rrEqualsConst
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨by simp only [NoCacheGlobalAccessInInstrs, and_self], ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨?_, by simp only [NoCacheGlobalAccessInInstrs, and_self]⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨?_, by simp only [NoCacheGlobalAccessInInstrs, and_self]⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    exact ⟨⟨hDNoC, by simp only [NoCacheGlobalAccessInInstrs, and_self]⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
  · intro op ⟨i, hi, hI⟩
    rcases List.mem_append.mp hi with hBody | hRet
    · unfold rrClosureHeapBody rrLiveClosureBody rrRequireFlag rrLoadFlags rrEqualsConst at hBody
      rcases List.mem_append.mp hBody with h1 | h1
      · exact absurd hI (noRuntimeOp_not_hasRuntimeOp i (noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i h1)) op)
      · simp only [List.mem_singleton] at h1; subst h1
        unfold HasRuntimeOpInstr at hI
        rcases hI with ⟨a, ha, hA⟩ | ⟨a, ha, hA⟩
        · simp only [List.mem_singleton] at ha; subst ha; simp [HasRuntimeOpInstr] at hA
        · rcases List.mem_append.mp ha with h2 | h2
          · exact absurd hA (noRuntimeOp_not_hasRuntimeOp a (noRuntimeOp_of_bool a (List.all_eq_true.mp (by decide +kernel) a h2)) op)
          · simp only [List.mem_singleton] at h2; subst h2
            unfold HasRuntimeOpInstr at hA
            rcases hA with ⟨b, hb, hB⟩ | ⟨b, hb, hB⟩
            · rcases List.mem_append.mp hb with h3 | h3
              · exact absurd hB (noRuntimeOp_not_hasRuntimeOp b (noRuntimeOp_of_bool b (List.all_eq_true.mp (by decide +kernel) b h3)) op)
              · simp only [List.mem_singleton] at h3; subst h3
                unfold HasRuntimeOpInstr at hB
                rcases hB with ⟨x, hx, hX⟩ | ⟨x, hx, hX⟩
                · rcases List.mem_append.mp hx with h4 | h4
                  · exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (noRuntimeOp_of_bool x (List.all_eq_true.mp (by decide +kernel) x h4)) op)
                  · simp only [List.mem_singleton] at h4; subst h4
                    unfold HasRuntimeOpInstr at hX
                    rcases hX with ⟨y, hy, hY⟩ | ⟨y, hy, hY⟩
                    · exact hDOps op ⟨y, hy, hY⟩
                    · simp only [List.mem_singleton] at hy; subst hy; simp [HasRuntimeOpInstr] at hY
                · simp only [List.mem_singleton] at hx; subst hx; simp [HasRuntimeOpInstr] at hX
            · simp only [List.mem_singleton] at hb; subst hb; simp [HasRuntimeOpInstr] at hB
    · simp only [List.mem_singleton] at hRet; subst hRet; simp [HasRuntimeOpInstr] at hI

/-- Stage 4 → 5: `.closureProjections`. -/
theorem plan1_step_closureProjections
    (m pm4 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt4 : Plan1State m pm4 4) :
    ∃ pm5,
      rlApplyStep false .closureProjections pm4 = .ok pm5 ∧
      Plan1State m pm5 5 := by
  unfold rlApplyStep rlTransform ResidentRuntime.internalizeClosureProjections rrValidateInput rrValidateOutput
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  have hAnyEq : pm4.runtimeOperations.any rrIsClosureAppOp = m.runtimeOperations.any rrIsClosureAppOp := by
    rw [hSt4.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), ← Array.any_toList, ← Array.any_toList, Array.toList_filter]
    have hGo : ∀ (l : List RuntimeOp), (l.filter (plan1Keep 4)).any rrIsClosureAppOp = l.any rrIsClosureAppOp := by
      intro l; induction l with
      | nil => rfl
      | cons op tl ih =>
          cases hApp : rrIsClosureAppOp op with
          | true =>
              have hK4 : plan1Keep 4 op = true := by cases op <;> simp [rrIsClosureAppOp] at hApp <;> rfl
              simp [List.filter_cons, hK4, hApp]
          | false =>
              simp only [List.filter_cons, List.any_cons, hApp, Bool.false_or]
              cases plan1Keep 4 op <;> simp [hApp, ih]
    exact hGo m.runtimeOperations.toList
  have hRecycle : pm4.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) = true := by
    obtain ⟨_, _, _, ⟨recFn, hRecIn, hRecNm, _⟩, _, _, _⟩ := hSt4.allocatorPresent (by omega)
    rw [← Array.any_toList, List.any_eq_true]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hRecIn
    have hkLt : m.functions.size + 1 + k < pm4.functions.size := by simp at hk; omega
    exact ⟨pm4.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by
      have hEq := hRecNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
  let hasApp := pm4.runtimeOperations.any rrIsClosureAppOp
  let gBase := pm4.cacheGlobalCount + pm4.globals.size
  let mod4' : Fir.Wasm.Module := if hasApp then { pm4 with globals := pm4.globals ++ rrClosureAppGlobalDecls } else pm4
  let globals : rrClosureAppGlobals := if hasApp then rrClosureAppGlobalsMk gBase (gBase + 1) else rrClosureAppGlobalsMk 0 1
  have hInstallEq : (if pm4.runtimeOperations.any rrIsClosureAppOp = true then rrInstallClosureAppGlobals pm4
      else (pm4, rrClosureAppGlobalsMk 0 1)) = (mod4', globals) := by
    cases hA : pm4.runtimeOperations.any rrIsClosureAppOp <;> simp [hasApp, mod4', globals, gBase, rrInstallClosureAppGlobals, hA]
  have hRec' : mod4'.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) = true := by
    have : mod4'.functions = pm4.functions := by dsimp only [mod4']; cases hasApp <;> rfl
    rw [this]; exact hRecycle
  have hMod4'Rt : mod4'.runtimeOperations = pm4.runtimeOperations := by dsimp only [mod4']; cases hasApp <;> rfl
  have hMod4'Imps : mod4'.imports = pm4.imports := by dsimp only [mod4']; cases hasApp <;> rfl
  have hMod4'Mem : mod4'.memory = pm4.memory := by dsimp only [mod4']; cases hasApp <;> rfl
  have hMod4'Fns : mod4'.functions = pm4.functions := by dsimp only [mod4']; cases hasApp <;> rfl
  have hMod4'Exps : mod4'.exports = pm4.exports := by dsimp only [mod4']; cases hasApp <;> rfl
  have hPm4CK : pm4.cacheGlobalKinds = m.cacheGlobalKinds := plan1State_cacheGlobalKinds hVal hNoExt hSt4
  have hPm4CC : pm4.cacheGlobalCount = m.cacheGlobalCount := by
    unfold Module.cacheGlobalCount; rw [hSt4.initializersSame]
  have hPm4CKSz : pm4.cacheGlobalKinds.size = pm4.cacheGlobalCount := by
    rw [hPm4CK, hPm4CC]; exact Module.cacheGlobalKinds_size_of_validateModule hVal
  have hMod4'CK : mod4'.cacheGlobalKinds = pm4.cacheGlobalKinds := by
    dsimp only [mod4']; cases hasApp <;> rfl
  have hGObjGe : hasApp = true → m.cacheGlobalCount ≤ rrCAGObj globals ∧ m.cacheGlobalCount ≤ rrCAGRem globals := by
    intro hA; simp only [globals, hA, ↓reduceIte, gBase, rrCAGObj, rrCAGRem]; rw [hPm4CC]; omega
  have hGKinds : hasApp = true →
      mod4'.globalKinds[rrCAGObj globals]? = some AbiKind.tobject ∧
      mod4'.globalKinds[rrCAGRem globals]? = some AbiKind.uint32 := by
    intro hA
    rw [Module.globalKinds, hMod4'CK]
    simp only [mod4', globals, hA, ↓reduceIte, gBase, rrCAGObj, rrCAGRem,
      Array.map_append, rrClosureAppGlobalDecls]
    have hGe0 : pm4.cacheGlobalKinds.size ≤ pm4.cacheGlobalCount + pm4.globals.size := by rw [hPm4CKSz]; omega
    have hGe1 : pm4.cacheGlobalKinds.size ≤ pm4.cacheGlobalCount + pm4.globals.size + 1 := by rw [hPm4CKSz]; omega
    rw [Array.getElem?_append_right hGe0, Array.getElem?_append_right hGe1]
    have hS0 : pm4.cacheGlobalCount + pm4.globals.size - pm4.cacheGlobalKinds.size = (pm4.globals.map (·.kind)).size := by
      simp [hPm4CKSz]
    have hS1 : pm4.cacheGlobalCount + pm4.globals.size + 1 - pm4.cacheGlobalKinds.size = (pm4.globals.map (·.kind)).size + 1 := by
      simp [hPm4CKSz]; omega
    rw [hS0, hS1, Array.getElem?_append_right (Nat.le_refl _), Array.getElem?_append_right (by omega)]
    simp
  let ops := pm4.runtimeOperations.filter ResidentRuntime.supportsClosureProjection
  have hBuildOne : ∀ op ∈ ops.toList,
      ∃ (nm : Name) (idx : Nat) (res : AbiKind) (fn : Function),
        ResidentRuntime.closureProjectionName? op = some nm ∧
        ResidentRuntime.closureProjectionCoordinate? op = some (idx, res) ∧
        rrClosureProjFn globals true idx res true = .ok fn ∧
        fn.name = nm ∧ fn.signature = op.signature ∧
        coreFamilyOfName nm = 5 ∧
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧
        (∀ i ∈ fn.body, NoRuntimeOpInstr i) := by
    intro op hOp
    simp only [ops, Array.toList_filter, List.mem_filter] at hOp
    have hInM := plan1State_rtOpsSub_of_noExtra hSt4 (plan1ExtraInc_false_of_lt6 m (by omega)) op hOp.1
    have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
    cases op with
    | closureProj fNm arity fixed idx res =>
        obtain ⟨hNmSome, hOff⟩ := hC
        have hHasAppT : hasApp = true := by
          dsimp only [hasApp]; rw [← Array.any_toList, List.any_eq_true]
          exact ⟨.closureProj fNm arity fixed idx res, hOp.1, rfl⟩
        cases hSuf : rrClosureProjSuffix? res with
        | none => simp [ResidentRuntime.closureProjectionName?, ResidentRuntime.closureProjectionCoordinate?, hSuf] at hNmSome
        | some suf =>
            have hCoord : ResidentRuntime.closureProjectionCoordinate? (.closureProj fNm arity fixed idx res) = some (idx, res) := by
              simp [ResidentRuntime.closureProjectionCoordinate?, hSuf]
            have hNm : ResidentRuntime.closureProjectionName? (.closureProj fNm arity fixed idx res) = some (Name.mkSimple s!"fir_cproj_{idx}_{suf}") := by
              simp [ResidentRuntime.closureProjectionName?, hCoord, hSuf]
            have hProbeNm : ResidentRuntime.closureProjectionName? (.closureProj `resident (idx + 2) (idx + 1) idx res) =
                some (Name.mkSimple s!"fir_cproj_{idx}_{suf}") := by
              simp [ResidentRuntime.closureProjectionName?, ResidentRuntime.closureProjectionCoordinate?, hSuf]
            have hOffOk : rrCheckedProjOffset (Concrete.headerBytes + Concrete.captureSlotBytes * idx) =
                .ok (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * idx)) := by
              unfold rrCheckedProjOffset; simp only [hOff, ↓reduceIte]; rfl
            cases hFn : rrClosureProjFn globals true idx res true with
            | error _ =>
                unfold rrClosureProjFn at hFn
                simp only [hProbeNm, hOffOk, Bind.bind, Except.bind, pure, Except.pure] at hFn
                cases hFn
            | ok fn =>
                have hFnSpec : fn.name = Name.mkSimple s!"fir_cproj_{idx}_{suf}" ∧
                    fn.signature = (RuntimeOp.closureProj fNm arity fixed idx res).signature := by
                  unfold rrClosureProjFn at hFn
                  simp only [hProbeNm, hOffOk, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                  rw [← hFn]; exact ⟨rfl, by simp [Function.signature, RuntimeOp.signature]⟩
                let gMap : Nat → Nat := fun k => if k == 0 then rrCAGObj globals else rrCAGRem globals
                have hGMapGe : ∀ k, m.cacheGlobalCount ≤ gMap k := by
                  intro k; have ⟨h0, h1⟩ := hGObjGe hHasAppT; cases k <;> simp [gMap, h0, h1]
                have hNorm : ∃ ref : Function, rrClosureProjFn (rrClosureAppGlobalsMk 0 1) true 0 res true = .ok ref ∧
                    normRemapInstrs id fn.body = normRemapInstrs gMap ref.body ∧
                    ref.body.all noRuntimeOpBool = true := by
                  have hStepK : (match rrClosureProjFn (rrClosureAppGlobalsMk 0 1) true 0 res true with
                      | .ok r => r.body.all noRuntimeOpBool | .error _ => false) = true →
                      ∃ ref, rrClosureProjFn (rrClosureAppGlobalsMk 0 1) true 0 res true = .ok ref ∧
                        normRemapInstrs id fn.body = normRemapInstrs gMap ref.body ∧
                        ref.body.all noRuntimeOpBool = true := by
                    intro hDec
                    cases h0 : rrClosureProjFn (rrClosureAppGlobalsMk 0 1) true 0 res true with
                    | error _ => rw [h0] at hDec; cases hDec
                    | ok ref =>
                        rw [h0] at hDec
                        refine ⟨ref, rfl, ?_, hDec⟩
                        unfold rrClosureProjFn at h0 hFn
                        have hProbe0 : ResidentRuntime.closureProjectionName? (.closureProj `resident 2 1 0 res) =
                            some (Name.mkSimple s!"fir_cproj_{0}_{suf}") := by
                          simp [ResidentRuntime.closureProjectionName?, ResidentRuntime.closureProjectionCoordinate?, hSuf]
                        have h0Off : rrCheckedProjOffset (Concrete.headerBytes + Concrete.captureSlotBytes * 0) = .ok (UInt32.ofNat 32) := by
                          unfold rrCheckedProjOffset; simp [Concrete.headerBytes, Concrete.captureSlotBytes, UInt32.size, pure, Except.pure]
                        simp only [hProbe0, h0Off, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                        simp only [hProbeNm, hOffOk, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                        rw [← hFn, ← h0]; cases res <;> simp [rrClosureProjSuffix?] at hSuf <;> rfl
                  cases res <;> simp [rrClosureProjSuffix?] at hSuf <;> exact hStepK (by decide +kernel)
                obtain ⟨ref, _, hNormEq, hRefNoRt⟩ := hNorm
                refine ⟨Name.mkSimple s!"fir_cproj_{idx}_{suf}", idx, res, fn, hNm, hCoord, hFn, hFnSpec.1, hFnSpec.2,
                  coreFamilyOfName_closureProj (.closureProj fNm arity fixed idx res) _ hNm,
                  noCacheGlobal_of_normRemap_eq gMap m.cacheGlobalCount fn.body ref.body hNormEq hGMapGe,
                  fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq gMap _ _ hNormEq hRefNoRt) i hi)⟩
    | _ => simp [ResidentRuntime.supportsClosureProjection, ResidentRuntime.closureProjectionName?, ResidentRuntime.closureProjectionCoordinate?] at hOp
  let buildFn : RuntimeOp → Except ResidentRuntime.LinkError rrRuntimeBinding := fun operation => do
    let some name := ResidentRuntime.closureProjectionName? operation |
      throw (ResidentRuntime.LinkError.unsupportedClosureProjection 0 .erased)
    let some (index, kind) := ResidentRuntime.closureProjectionCoordinate? operation |
      throw (ResidentRuntime.LinkError.unsupportedClosureProjection 0 .erased)
    let function ← rrClosureProjFn globals true index kind true
    return rrRuntimeBindingMk operation name function
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun op b => match b with
      | rrRuntimeBindingMk op0 nm fn =>
          op0 = op ∧ ResidentRuntime.closureProjectionName? op = some nm ∧
          (∃ idx kind, ResidentRuntime.closureProjectionCoordinate? op = some (idx, kind) ∧
            rrClosureProjFn globals true idx kind true = .ok fn) ∧
          fn.name = nm ∧ fn.signature = op.signature ∧ coreFamilyOfName nm = 5 ∧
          NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i)
    ops.toList (fun op hOp => by
      obtain ⟨nm, idx, res, fn, hNm, hCoord, hFn, hFNm, hFSig, hFam, hNoC, hNoRt⟩ := hBuildOne op hOp
      exact ⟨rrRuntimeBindingMk op nm fn, by simp [buildFn, hNm, hCoord, hFn, Bind.bind, Except.bind, pure, Except.pure],
        rfl, hNm, ⟨idx, res, hCoord, hFn⟩, hFNm, hFSig, hFam, hNoC, hNoRt⟩)
  let bindings : Array rrRuntimeBinding := bsList.toArray
  have hMapMArr : ops.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList, hMapML]; rfl
  have hBProps : ∀ b ∈ bindings.toList, match b with
      | rrRuntimeBindingMk op nm fn =>
          op ∈ ops.toList ∧ ResidentRuntime.closureProjectionName? op = some nm ∧
          (∃ idx kind, ResidentRuntime.closureProjectionCoordinate? op = some (idx, kind) ∧
            rrClosureProjFn globals true idx kind true = .ok fn) ∧
          fn.name = nm ∧ fn.signature = op.signature ∧ coreFamilyOfName nm = 5 ∧
          NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (by simpa [bindings] using hb)
    have h1 : i < ops.toList.length := by omega
    have hP := hBsIdx i h1 hi
    rcases hB : bsList[i] with ⟨op0, nm0, fn0⟩
    rw [hB] at hP; obtain ⟨rfl, hRest⟩ := hP
    exact ⟨List.getElem_mem h1, hRest⟩
  have hOpsInB : ∀ op ∈ ops.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 = op := by
    intro op hOp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hOp
    have h2 : i < bsList.length := by omega
    have hP := hBsIdx i hi h2
    refine ⟨bsList[i], by simp [bindings], ?_⟩
    rcases hB : bsList[i] with ⟨op0, nm0, fn0⟩
    rw [hB] at hP; exact hP.1
  obtain ⟨pm5, added, names, hIntOk, hNamesSome, hNamesNone, hFnsEq, hAddNd, hAddSub, hAllInAdd,
      hRtEq, hImpsEq, hExpNd, hExpMem, hMemEmp, hMemNonEmp, hGlobs, hInits, hCD, hCDesc, hDS⟩ :=
    rrInternalizeOpsUnchecked_ok bindings mod4'
      (fun b hb => by
        rcases b with ⟨op, nm, fn⟩; have hIn := (hBProps _ hb).1
        rw [hMod4'Rt]; simp only [ops, Array.toList_filter, List.mem_filter] at hIn; exact hIn.1)
      ⟨pm4.runtimeOperations, by rw [hMod4'Imps]; exact hSt4.importsEq⟩
      (fun _ => by rw [hMod4'Imps, hMod4'Rt]; exact hSt4.importsEq)
      (by rw [hMod4'Mem]; exact hSt4.memoryShape.1)
      (fun b hb => by
        rcases b with ⟨op, nm, fn⟩
        have hFam := (hBProps _ hb).2.2.2.2.2.1
        have hFr := plan1State_name_fresh hSt4 hVal hSrcZero nm (by rw [hFam]; omega)
        intro g hg hEq; rw [hMod4'Fns] at hg
        have hT : pm4.functions.any (·.name == nm) = true := by
          rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, beq_iff_eq.mpr hEq⟩
        rw [hT] at hFr; cases hFr.2.1)
      (fun b1 hb1 b2 hb2 => by
        rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
        intro hNmEq; subst hNmEq
        have hP1 := hBProps _ hb1; have hP2 := hBProps _ hb2
        have hCoordEq := closureProjectionName?_inj o1 o2 n1 hP1.2.1 hP2.2.1
        obtain ⟨i1, k1, hC1, hF1⟩ := hP1.2.2.1
        obtain ⟨i2, k2, hC2, hF2⟩ := hP2.2.2.1
        have hPair : (i1, k1) = (i2, k2) := Option.some.inj (hC1.symm.trans (hCoordEq.trans hC2))
        injection hPair with hIEq hKEq; subst hIEq; subst hKEq
        exact Except.ok.inj (hF1.symm.trans hF2))
      (fun b1 hb1 b2 hb2 => by
        rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
        intro hOpEq; subst hOpEq
        exact Option.some.inj ((hBProps _ hb1).2.1.symm.trans (hBProps _ hb2).2.1))
      (fun b hb => by
        rcases b with ⟨op, nm, fn⟩; have hP := hBProps _ hb
        exact ⟨hP.2.2.2.1, hP.2.2.2.2.2.2.2⟩)
      (by rw [hMod4'Exps]; exact hSt4.exportsOk.1)
  refine ⟨pm5, ?_, ?_⟩
  · rw [hInstallEq]; dsimp only
    rw [hMod4'Rt, hRec']
    rw [array_mapM_eq_ok_of_forall ops bindings _ (by simp [bindings, hBsLen]) (fun i h1 h2 => by
      have hP := hBsIdx i (by simpa using h1) (by simpa [bindings] using h2)
      rcases hB : bindings[i] with ⟨o, n, f⟩
      have hBi : bsList[i]'(by simpa [bindings] using h2) = rrRuntimeBindingMk o n f := by simpa [bindings] using hB
      rw [hBi] at hP; simp only [Array.getElem_toList] at hP
      obtain ⟨rfl, hNm, ⟨idx, kind, hCoord, hFn⟩, _⟩ := hP
      simp only [hNm, hCoord, hFn])]
    dsimp only; rw [hIntOk]
  · have hRtEq' : pm5.runtimeOperations = pm4.runtimeOperations.filter (fun op => (names.get? op).isNone) := by
      rw [hRtEq, hMod4'Rt]; congr 1; funext op
      cases hC : (bindings.map fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0).contains op with
      | true =>
          have hIn := (array_contains_iff_mem _ op).mp hC; rw [Array.toList_map] at hIn
          obtain ⟨b, hb, hEqB⟩ := List.mem_map.mp hIn; rcases b with ⟨op0, nm0, fn0⟩; dsimp only at hEqB; subst hEqB
          rw [hNamesSome _ hb]; rfl
      | false =>
          have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
            intro b hb; rcases b with ⟨op0, nm0, fn0⟩; intro hEq; subst hEq
            have hT : (bindings.map fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0).contains op0 = true :=
              (array_contains_iff_mem _ op0).mpr (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨_, hb, rfl⟩)
            rw [hT] at hC; cases hC
          rw [hNamesNone op hNot]; rfl
    have hAlloc4 := hSt4.allocatorPresent (by omega)
    exact plan1State_step_runtimeMap hVal hNoExt hSt4 (by omega) (by omega) (fun _ => by omega) names.get?
      (rrRewriteRuntimeInstrBatch names) (rrRewriteRuntimeInstrBatch_isRuntimeCallMap names)
      added (by rw [hFnsEq, hMod4'Fns]) hAddNd
      (fun af haf => by
        obtain ⟨b, hb, hEq⟩ := hAddSub af haf; rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq
        have hP := hBProps _ hb
        exact ⟨by rw [hP.2.2.2.1]; exact hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
          fun op ⟨i, hi, hI⟩ => absurd hI (noRuntimeOp_not_hasRuntimeOp i (hP.2.2.2.2.2.2.2 i hi) op)⟩)
      (fun op nm hL _ => by
        by_cases hInOps : op ∈ ops.toList
        · obtain ⟨b, hb, hEqO⟩ := hOpsInB op hInOps
          rcases b with ⟨o0, n0, f0⟩; dsimp only at hEqO; subst hEqO
          have hNmEq : n0 = nm := Option.some.inj ((hNamesSome _ hb).symm.trans hL)
          subst hNmEq; have hP := hBProps _ hb
          exact ⟨f0, hAllInAdd _ hb, hP.2.2.2.1, hP.2.2.2.2.1⟩
        · have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
            intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq; exact hInOps (hBProps _ hb).1
          rw [hNamesNone op hNot] at hL; cases hL)
      (fun h => by omega) (fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h) hRtEq'
      (fun op hOpM => by
        by_cases hK4 : plan1Keep 4 op = true
        · have hIn4 : op ∈ pm4.runtimeOperations.toList := by
            rw [hSt4.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOpM, hK4⟩
          cases hSup : ResidentRuntime.supportsClosureProjection op with
          | true =>
              have hInOps : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn4, hSup⟩
              obtain ⟨b, hb, hEqO⟩ := hOpsInB op hInOps; rcases b with ⟨o0, n0, f0⟩; dsimp only at hEqO; subst hEqO
              rw [hK4, hNamesSome _ hb]; simp [plan1Keep, hSup]
          | false =>
              have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
                intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq
                have hInO := (hBProps _ hb).1; simp only [ops, Array.toList_filter, List.mem_filter] at hInO
                rw [hSup] at hInO; cases hInO.2
              rw [hK4, hNamesNone op hNot]; simp only [plan1Keep, hSup] at hK4 ⊢; simpa [plan1Keep] using hK4
        · have hK4F : plan1Keep 4 op = false := Bool.eq_false_iff.mpr hK4
          rw [hK4F, Bool.false_and]
          simp only [plan1Keep] at hK4F ⊢
          cases h1 : (op != .getTag) <;> cases h2 : (op != .isShared) <;> cases h3 : (!ResidentRuntime.supportsReadProjection op) <;> simp [h1, h2, h3] at hK4F ⊢)
      hImpsEq hExpNd
      (fun e he => by
        rcases (hExpMem e).mp he with hOld | hNew
        · exact Or.inl (by rw [hMod4'Exps] at hOld; exact hOld)
        · right; rw [Array.toList_map] at hNew ⊢
          obtain ⟨b, hb, hEqN⟩ := List.mem_map.mp hNew; rcases b with ⟨o, n, f⟩; dsimp only at hEqN; subst hEqN
          exact List.mem_map.mpr ⟨f, hAllInAdd _ hb, (hBProps _ hb).2.2.2.1⟩)
      (by rw [hInits]; dsimp only [mod4']; cases hasApp <;> rfl)
      (by rw [hCD]; dsimp only [mod4']; cases hasApp <;> rfl)
      (by rw [hCDesc]; dsimp only [mod4']; cases hasApp <;> rfl)
      (by rw [hDS]; dsimp only [mod4']; cases hasApp <;> rfl)
      ⟨if hasApp then rrClosureAppGlobalDecls else #[],
        by rw [hGlobs]; dsimp only [mod4']; cases hasApp <;> simp,
        fun g hg => by
          cases hA : hasApp
          · simp [hA] at hg
          · simp [hA, rrClosureAppGlobalDecls] at hg; rcases hg with rfl | rfl <;> rfl⟩
      ⟨Or.inr (by
        by_cases hE : bindings.isEmpty = true
        · rw [hMemEmp hE, hMod4'Mem]; exact hSt4.memoryShape.2.2.2 (by omega)
        · exact hMemNonEmp (Bool.eq_false_iff.mpr hE)), fun _ => by
        by_cases hE : bindings.isEmpty = true
        · rw [hMemEmp hE, hMod4'Mem]; exact hSt4.memoryShape.2.2.2 (by omega)
        · exact hMemNonEmp (Bool.eq_false_iff.mpr hE)⟩
      (fun res hNewS _ _ hMemR hGlobR af haf => by
        obtain ⟨b, hb, hEq⟩ := hAddSub af haf; rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq
        have hP := hBProps _ hb
        obtain ⟨idx, kind, hCoord, hFn⟩ := hP.2.2.1
        have hHasAppT : hasApp = true := by
          dsimp only [hasApp]; rw [← Array.any_toList, List.any_eq_true]
          have hInO := hP.1; simp only [ops, Array.toList_filter, List.mem_filter] at hInO
          refine ⟨o, hInO.1, ?_⟩; cases o <;> simp [ResidentRuntime.closureProjectionCoordinate?] at hCoord; rfl
        have ⟨hGK0, hGK1⟩ := hGKinds hHasAppT
        have hMem5 : pm5.memory = some ResidentRuntime.residentMemory := by
          by_cases hE : bindings.isEmpty = true
          · rw [hMemEmp hE, hMod4'Mem]; exact hSt4.memoryShape.2.2.2 (by omega)
          · exact hMemNonEmp (Bool.eq_false_iff.mpr hE)
        have hGK5Eq : pm5.globalKinds = mod4'.globalKinds := by
          have hCK5 : pm5.cacheGlobalKinds = pm4.cacheGlobalKinds := by
            have hCS : ∀ init ∈ m.initializers.toList, pm5.callSignature? (.declaration init) = pm4.callSignature? (.declaration init) := by
              intro init hInit
              have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
              have hFnNd : (m.functions.map (·.name)).toList.Nodup := firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
              have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport := imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
              obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
              have hImpNone4 : pm4.imports.find? (·.declaration? == some init) = none := by
                rw [hSt4.importsEq, ← Array.find?_toList, List.find?_eq_none]
                intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
              have hImpNone5 : pm5.imports.find? (·.declaration? == some init) = none := by
                rw [hImpsEq, ← Array.find?_toList, List.find?_eq_none]
                intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
              have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
              rw [hDeclM] at hSig
              cases hFindM : m.functions.find? (·.name == init) with
              | none => rw [hFindM] at hSig; cases hSig
              | some fnM =>
                  rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
                  obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
                  have hPre4 := hSt4.prefixSizeLe
                  have hiM : i < m.functions.size := by simpa using hi
                  have hi4 : i < pm4.functions.size := by omega
                  have hSk := hSt4.skeletonsKept i hiM hi4
                  have hFind4 : pm4.functions.find? (·.name == init) = some pm4.functions[i] := by
                    rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
                    refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, hi4, rfl, fun j hj => ?_⟩
                    have hSkJ := hSt4.skeletonsKept j (by omega) (by omega)
                    have hPrevJ := hPrevM j hj
                    rw [Array.getElem_toList, hSkJ.1]; exact hPrevJ
                  have hFind5 : pm5.functions.find? (·.name == init) = some { pm4.functions[i] with body := pm4.functions[i].body.map (rrRewriteRuntimeInstrBatch names) } := by
                    rw [hFnsEq, hMod4'Fns, ← Array.find?_toList, Array.toList_append, List.find?_append]
                    have hMapF : (pm4.functions.map fun fn => { fn with body := fn.body.map (rrRewriteRuntimeInstrBatch names) }).toList.find? (·.name == init) =
                        some { pm4.functions[i] with body := pm4.functions[i].body.map (rrRewriteRuntimeInstrBatch names) } := by
                      rw [List.find?_eq_some_iff_getElem]
                      refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, by simp; exact hi4, by simp, fun j hj => ?_⟩
                      have hSkJ := hSt4.skeletonsKept j (by omega) (by omega)
                      have hPrevJ := hPrevM j hj
                      simp only [Array.toList_map, List.getElem_map, Array.getElem_toList, hSkJ.1]; exact hPrevJ
                    rw [hMapF]; rfl
                  simp only [Module.callSignature?, hImpNone4, hImpNone5, hFind4, hFind5, Option.map_some, Function.signature]
            rw [cacheGlobalKinds_eq_foldl pm5, cacheGlobalKinds_eq_foldl pm4,
              show pm5.initializers = pm4.initializers from by rw [hInits]; dsimp only [mod4']; cases hasApp <;> rfl, hSt4.initializersSame]
            have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
                (∀ x ∈ xs, pm5.callSignature? (.declaration x) = pm4.callSignature? (.declaration x)) →
                xs.foldl (fun kinds name => match pm5.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc =
                xs.foldl (fun kinds name => match pm4.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc := by
              intro xs; induction xs with
              | nil => intro _ _; rfl
              | cons hd tl ih => intro acc hEq; simp only [List.foldl_cons, hEq hd List.mem_cons_self]; exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
            exact hGo m.initializers.toList #[] hCS
          simp only [Module.globalKinds, hCK5, hMod4'CK, hGlobs]
        obtain ⟨_, _, _, ⟨recFn, hRecIn, hRecNm, hRecSig⟩, _, _, _⟩ := hAlloc4
        have hRecInNew5 : { recFn with body := recFn.body.map (rrRewriteRuntimeInstrBatch names) } ∈
            (pm5.functions.extract (m.functions.size + 1) pm5.functions.size).toList := by
          obtain ⟨k, hk, hRecEq⟩ := List.mem_iff_getElem.mp hRecIn
          have hkLt : m.functions.size + 1 + k < pm4.functions.size := by simp at hk; omega
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          refine ⟨k, by rw [Array.size_extract, hFnsEq, hMod4'Fns, Array.size_append, Array.size_map]; omega, ?_⟩
          rw [Array.getElem_extract, array_getElem_eq_of_eq (hFnsEq.trans (by rw [hMod4'Fns])) _ _ (by simp; omega),
            Array.getElem_append_left (by simp; exact hkLt), Array.getElem_map]
          have hGet := hRecEq.symm; rw [Array.getElem_toList, Array.getElem_extract] at hGet
          rw [hGet]
        exact validateFunction_closureProjection res (rrCAGObj globals) (rrCAGRem globals) idx kind true af
          (hMemR (by rw [hMem5]; rfl))
          (hGlobR _ .tobject (by rw [hGK5Eq]; exact hGK0))
          (hGlobR _ .uint32 (by rw [hGK5Eq]; exact hGK1))
          (fun _ => by
            have hCS := hNewS _ hRecInNew5
            have hRecNmEq : ResidentRuntime.releasedBlockRecyclerName = ResidentAllocator.recycleName := rfl
            have hRecSigEq : (ResidentAllocator.recycleFunction 0).signature = { params := #[.uint32], results := #[] } := by
              simp [Function.signature, ResidentAllocator.recycleFunction]
            rw [hRecNmEq, hRecSigEq, ← hRecNm]
            exact hCS.trans (congrArg some hRecSig))
          hFn)
      (fun h => by omega)
      (fun _ hAnyM => by
        have hHasT : hasApp = true := by rw [← hAnyEq] at hAnyM; exact hAnyM
        have hSz2 : rrClosureAppGlobalDecls.size = 2 := rfl
        rw [hGlobs]; simp only [mod4', hHasT, ↓reduceIte, Array.size_append, hSz2]
        refine ⟨by omega, ?_⟩
        apply Array.ext (by simp [hSz2])
        intro i h1 h2; simp only [Array.getElem_extract]
        rw [Array.getElem_append_right (by omega)]
        congr 1; omega)

/-- Stage 5 → 6: `.closureMatches`. -/
theorem plan1_step_closureMatches
    (m pm5 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt5 : Plan1State m pm5 5) :
    ∃ pm6,
      rlApplyStep false .closureMatches pm5 = .ok pm6 ∧
      Plan1State m pm6 6 := by
  unfold rlApplyStep rlTransform ResidentRuntime.internalizeClosureMatches rrValidateInput rrValidateOutput
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, pure, Except.pure]
  let ops := pm5.runtimeOperations.filter ResidentRuntime.isClosureMatch
  by_cases hEmp : ops.isEmpty = true
  · have hEmp' : (pm5.runtimeOperations.filter ResidentRuntime.isClosureMatch).isEmpty = true := hEmp
    simp only [hEmp', ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    have hNoCM : ∀ op ∈ m.runtimeOperations.toList, ResidentRuntime.isClosureMatch op = false := by
      intro op hOp
      cases hCM : ResidentRuntime.isClosureMatch op with
      | false => rfl
      | true =>
          have hK5 : plan1Keep 5 op = true := by cases op <;> simp [ResidentRuntime.isClosureMatch] at hCM <;> rfl
          have hIn5 : op ∈ pm5.runtimeOperations.toList := by
            rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOp, hK5⟩
          have hInOps : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn5, hCM⟩
          have hE : ops = #[] := Array.isEmpty_iff.mp hEmp
          rw [hE] at hInOps; cases hInOps
    have hAnyCMFalse : m.runtimeOperations.any ResidentRuntime.isClosureMatch = false := by
      rw [← Array.any_toList]
      cases hA : m.runtimeOperations.toList.any ResidentRuntime.isClosureMatch
      · rfl
      · obtain ⟨op, hOp, hCM⟩ := List.any_eq_true.mp hA; rw [hNoCM op hOp] at hCM; cases hCM
    have hExtra6F : plan1ExtraInc m 6 = false := by unfold plan1ExtraInc; simp [hAnyCMFalse]
    refine ⟨pm5, rfl, {
      hSt5 with
      newFnsMeta := fun nf hnf =>
        let ⟨h1, h2, h3, h4⟩ := hSt5.newFnsMeta nf hnf
        ⟨h1, by omega, h3, fun op hHas => let ⟨hA, _, hC⟩ := h4 op hHas; ⟨hA, by omega, hC⟩⟩
      rtOpsEq := by
        rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)),
            plan1RtOps_of_noExtra m hExtra6F]
        apply Array.toList_inj.mp; rw [Array.toList_filter, Array.toList_filter]
        have hGo : ∀ (l : List RuntimeOp), (∀ op ∈ l, ResidentRuntime.isClosureMatch op = false) →
            l.filter (plan1Keep 5) = l.filter (plan1Keep 6) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hA; simp only [List.filter_cons]
              have hEqK : plan1Keep 5 a = plan1Keep 6 a := by simp [plan1Keep, hA a List.mem_cons_self]
              rw [hEqK, ih (fun y hy => hA y (List.mem_cons_of_mem _ hy))]
        exact hGo m.runtimeOperations.toList hNoCM
      hasIncInNewFns := fun h => by rw [hExtra6F] at h; cases h
      memoryShape := ⟨hSt5.memoryShape.1, hSt5.memoryShape.2.1, hSt5.memoryShape.2.2.1, fun _ => hSt5.memoryShape.2.2.2 (by omega)⟩
      allocatorPresent := fun _ => hSt5.allocatorPresent (by omega)
      closureGlobalsPresent := fun h => by omega
    }⟩
  · have hEmpF : ops.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    have hEmpF' : (pm5.runtimeOperations.filter ResidentRuntime.isClosureMatch).isEmpty = false := hEmpF
    simp only [hEmpF', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    have hNonEmpty : 0 < ops.size := by
      cases hSz : ops.size with
      | zero => exact absurd (Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero hSz)) hEmp
      | succ _ => omega
    have hAnyCM : m.runtimeOperations.any ResidentRuntime.isClosureMatch = true := by
      rw [← Array.any_toList, List.any_eq_true]
      have h0 : ops[0] ∈ ops.toList := Array.getElem_mem_toList hNonEmpty
      simp only [ops, Array.toList_filter, List.mem_filter] at h0
      exact ⟨ops[0], plan1State_rtOpsSub_of_noExtra hSt5 (plan1ExtraInc_false_of_lt6 m (by omega)) _ h0.1, h0.2⟩
    have hAnyApp : m.runtimeOperations.any rrIsClosureAppOp = true := by
      rw [← Array.any_toList, List.any_eq_true] at hAnyCM ⊢
      obtain ⟨op, hOp, hCM⟩ := hAnyCM
      exact ⟨op, hOp, by cases op <;> simp [ResidentRuntime.isClosureMatch] at hCM; rfl⟩
    obtain ⟨hGGe2, hGExt⟩ := hSt5.closureGlobalsPresent rfl hAnyApp
    let physBase := pm5.cacheGlobalCount + (pm5.globals.size - 2)
    let globals : rrClosureAppGlobals := rrClosureAppGlobalsMk physBase (physBase + 1)
    have hExGlobs : rrExistingClosureAppGlobals pm5 = .ok globals := by
      unfold rrExistingClosureAppGlobals
      have hSz2 : rrClosureAppGlobalDecls.size = 2 := rfl
      have hLtF : ¬ pm5.globals.size < 2 := by omega
      have hEqExt : (pm5.globals.extract (pm5.globals.size - 2) pm5.globals.size == rrClosureAppGlobalDecls) = true := by
        rw [hGExt]; decide
      simp [hSz2, hLtF, hEqExt, globals, physBase, pure, Except.pure, Bind.bind, Except.bind]
    have hRecycle : pm5.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) = true := by
      obtain ⟨_, _, _, ⟨recFn, hRecIn, hRecNm, _⟩, _, _, _⟩ := hSt5.allocatorPresent (by omega)
      rw [← Array.any_toList, List.any_eq_true]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hRecIn
      have hkLt : m.functions.size + 1 + k < pm5.functions.size := by simp at hk; omega
      exact ⟨pm5.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by
        have hEq := hRecNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
    have hFreshTake := plan1State_name_fresh hSt5 hVal hSrcZero rrTakeClosureAppName (by rw [coreFamilyOfName_takeClosureApp]; omega)
    have hPm5CC : pm5.cacheGlobalCount = m.cacheGlobalCount := by
      unfold Module.cacheGlobalCount; rw [hSt5.initializersSame]
    have hPm5CK : pm5.cacheGlobalKinds = m.cacheGlobalKinds := plan1State_cacheGlobalKinds hVal hNoExt hSt5
    have hPm5CKSz : pm5.cacheGlobalKinds.size = pm5.cacheGlobalCount := by
      rw [hPm5CK, hPm5CC]; exact Module.cacheGlobalKinds_size_of_validateModule hVal
    have hPhysGe : m.cacheGlobalCount ≤ physBase := by dsimp only [physBase]; rw [hPm5CC]; omega
    obtain ⟨appFn, hAppOk, hAppNm, hAppSig, hAppNoC, hAppOps⟩ :=
      takeClosureApp_ok_and_meta pm5.closureDescriptors physBase (physBase + 1) m.cacheGlobalCount true
        (by rw [hSt5.closureDescriptorsSame]; exact hCore.2.2.1)
        (by rw [hSt5.closureDescriptorsSame]; exact hCore.2.2.2)
        hPhysGe (by omega)
    have hAppHasInc : pm5.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true →
        ∃ i ∈ appFn.body, HasRuntimeOpInstr (.inc 1 true) i := by
      intro hAnyObj
      rw [← Array.any_toList, List.any_eq_true] at hAnyObj
      obtain ⟨d, hdIn, hDObj⟩ := hAnyObj
      obtain ⟨dIdx, hDLt, rfl⟩ := List.mem_iff_getElem.mp hdIn
      rw [← Array.any_toList, List.any_eq_true] at hDObj
      obtain ⟨k, hkIn, hKObj⟩ := hDObj
      obtain ⟨kIdx, hKLt, rfl⟩ := List.mem_iff_getElem.mp hkIn
      have hDLt' : dIdx < pm5.closureDescriptors.size := by simpa using hDLt
      have hHasInDesc : ∀ (n start : Nat) (db : List Instruction),
          pm5.closureDescriptors.size - start = n → start ≤ dIdx →
          rrClosureDescAppBody pm5.closureDescriptors globals start true = .ok db →
          ∃ i ∈ db, HasRuntimeOpInstr (.inc 1 true) i := by
        intro n; induction n with
        | zero => intro start _ hN hLe _; omega
        | succ r ih =>
            intro start db hN hLe hdb
            have hSLt : start < pm5.closureDescriptors.size := by omega
            unfold rrClosureDescAppBody at hdb
            simp only [hSLt, ↓reduceDIte, Bind.bind, Except.bind, pure, Except.pure] at hdb
            cases hW1 : rrCheckedClosureWord start with
            | error _ => rw [hW1] at hdb; cases hdb
            | ok _ =>
                rw [hW1] at hdb; dsimp only at hdb
                cases hW2 : rrCheckedClosureWord pm5.closureDescriptors[start].size with
                | error _ => rw [hW2] at hdb; cases hdb
                | ok _ =>
                    rw [hW2] at hdb; dsimp only at hdb
                    cases hB : rrBeginClosureApp globals pm5.closureDescriptors[start] true with
                    | error _ => rw [hB] at hdb; cases hdb
                    | ok bb =>
                        rw [hB] at hdb; dsimp only at hdb
                        cases hR : rrClosureDescAppBody pm5.closureDescriptors globals (start + 1) true with
                        | error _ => rw [hR] at hdb; cases hdb
                        | ok rdb =>
                            rw [hR] at hdb; simp only [Except.ok.injEq] at hdb; subst hdb
                            by_cases hEqD : start = dIdx
                            · subst hEqD
                              unfold rrBeginClosureApp at hB; simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
                              cases hP : rrCheckedClosureWord _ with
                              | error _ => rw [hP] at hB; cases hB
                              | ok _ =>
                                  rw [hP] at hB; simp only [Except.ok.injEq] at hB; subst hB
                                  have hRetIn : .ifElse [] [.localGet ResidentRuntime.objectParam,
                                      .i32Load .tobject (rrOffset (Concrete.headerBytes + Concrete.captureSlotBytes * kIdx)),
                                      .call (.runtime (.inc 1 true))] ∈ rrRetainClosureCaptures pm5.closureDescriptors[start] := by
                                    unfold rrRetainClosureCaptures; rw [List.mem_flatMap]
                                    refine ⟨(pm5.closureDescriptors[start][kIdx]'(by simpa using hKLt), kIdx), ?_, ?_⟩
                                    · have hZ := List.getElem_mem (l := pm5.closureDescriptors[start].toList.zipIdx) (n := kIdx) (by simpa using hKLt)
                                      simpa [List.getElem_zipIdx] using hZ
                                    · have hKObj' : (pm5.closureDescriptors[start][kIdx]'(by simpa using hKLt)).isObjectField = true := by simpa using hKObj
                                      simp [hKObj', rrRetainClosureCapture, rrEqualsConst]
                                  have hHasRet : ∃ x ∈ rrRetainClosureCaptures pm5.closureDescriptors[start], HasRuntimeOpInstr (.inc 1 true) x :=
                                    ⟨_, hRetIn, by unfold HasRuntimeOpInstr; exact Or.inr ⟨.call (.runtime (.inc 1 true)), by simp, by simp [HasRuntimeOpInstr]⟩⟩
                                  obtain ⟨x, hx, hX⟩ := hHasRet
                                  have hInIfL : ∀ (pre : List Instruction) (t e : List Instruction),
                                      (∃ z ∈ t, HasRuntimeOpInstr (.inc 1 true) z) →
                                      ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
                                    fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
                                      by unfold HasRuntimeOpInstr; exact Or.inl ⟨z, hz, hZ⟩⟩
                                  have hInIfR : ∀ (pre : List Instruction) (t e : List Instruction),
                                      (∃ z ∈ e, HasRuntimeOpInstr (.inc 1 true) z) →
                                      ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
                                    fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
                                      by unfold HasRuntimeOpInstr; exact Or.inr ⟨z, hz, hZ⟩⟩
                                  refine hInIfL _ _ rdb (hInIfL _ _ [.unreachable] (hInIfR _ _ _ (hInIfR _ _ _ (hInIfR _ _ _ ?_))))
                                  exact ⟨x, List.mem_append_left _ (List.mem_append_right _ hx), hX⟩
                            · obtain ⟨x, hx, hX⟩ := ih (start + 1) rdb (by omega) (by omega) hR
                              have hInIfR : ∀ (pre : List Instruction) (t e : List Instruction),
                                  (∃ z ∈ e, HasRuntimeOpInstr (.inc 1 true) z) →
                                  ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
                                fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
                                  by unfold HasRuntimeOpInstr; exact Or.inr ⟨z, hz, hZ⟩⟩
                              exact hInIfR _ _ rdb ⟨x, hx, hX⟩
      have hAppOk' := hAppOk
      unfold rrTakeClosureAppFn at hAppOk'; simp only [Bind.bind, Except.bind, pure, Except.pure] at hAppOk'
      cases hD : rrClosureDescAppBody pm5.closureDescriptors globals 0 true with
      | error _ => rw [hD] at hAppOk'; cases hAppOk'
      | ok db =>
          rw [hD] at hAppOk'; simp only [Except.ok.injEq] at hAppOk'; subst hAppOk'
          obtain ⟨x, hx, hX⟩ := hHasInDesc pm5.closureDescriptors.size 0 db (Nat.sub_zero _) (Nat.zero_le _) hD
          have hInIfL : ∀ (pre : List Instruction) (t e : List Instruction),
              (∃ z ∈ t, HasRuntimeOpInstr (.inc 1 true) z) →
              ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
            fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
              by unfold HasRuntimeOpInstr; exact Or.inl ⟨z, hz, hZ⟩⟩
          have hInIfR : ∀ (pre : List Instruction) (t e : List Instruction),
              (∃ z ∈ e, HasRuntimeOpInstr (.inc 1 true) z) →
              ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
            fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
              by unfold HasRuntimeOpInstr; exact Or.inr ⟨z, hz, hZ⟩⟩
          have ⟨i, hi, hI⟩ : ∃ i ∈ rrClosureHeapBody db, HasRuntimeOpInstr (.inc 1 true) i := by
            unfold rrClosureHeapBody rrLiveClosureBody rrRequireFlag
            exact hInIfR _ [.unreachable] _ (hInIfL _ _ [.unreachable] (hInIfL _ _ [.unreachable] (hInIfL _ db [.unreachable] ⟨x, hx, hX⟩)))
          exact ⟨i, List.mem_append_left _ hi, hI⟩
    have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
    let mod5' : Fir.Wasm.Module := {
      pm5 with
      functions := pm5.functions.push appFn
      runtimeOperations := Fir.Wasm.collectRuntimeOpsFrom pm5.runtimeOperations #[appFn] }
    have hMod5'Rt : mod5'.runtimeOperations =
        if plan1ExtraInc m 6 then pm5.runtimeOperations.push (.inc 1 true) else pm5.runtimeOperations := by
      have hIncMem5 : RuntimeOp.inc 1 true ∈ pm5.runtimeOperations.toList ↔ RuntimeOp.inc 1 true ∈ m.runtimeOperations.toList := by
        rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]
        exact ⟨fun h => h.1, fun h => ⟨h, by decide⟩⟩
      have hBodyStep : ∀ (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
          (∀ x ∈ xs, ∀ op, HasRuntimeOpInstr op x → op = .inc 1 true) →
          let res := xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st
          ((∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) →
            res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
          (¬ (∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
          (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
        have hInstr : ∀ (ins : Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
            (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
            (∀ op, HasRuntimeOpInstr op ins → op = .inc 1 true) →
            let res := Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st ins
            (HasRuntimeOpInstr (.inc 1 true) ins →
              res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
            (¬ HasRuntimeOpInstr (.inc 1 true) ins → res.1 = st.1) ∧
            (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
          intro ins; induction hSzI : sizeOf ins using Nat.strongRecOn generalizing ins with
          | _ _ ihI =>
              subst hSzI
              have hL : ∀ (l : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
                  sizeOf l < sizeOf ins → (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
                  (∀ x ∈ l, ∀ op, HasRuntimeOpInstr op x → op = .inc 1 true) →
                  let res := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st
                  ((∃ x ∈ l, HasRuntimeOpInstr (.inc 1 true) x) →
                    res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
                  (¬ (∃ x ∈ l, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
                  (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
                intro l; induction l with
                | nil => intro st _ hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
                | cons hd tl ihL =>
                    intro st hLt hStI hOnly
                    have hH := ihI (sizeOf hd) (by simp only [List.cons.sizeOf_spec] at hLt; omega) hd rfl st hStI (fun op hO => hOnly hd List.mem_cons_self op hO)
                    have hT := ihL _ (by simp only [List.cons.sizeOf_spec] at hLt; omega) hH.2.2 (fun x hx => hOnly x (List.mem_cons_of_mem _ hx))
                    dsimp only at hH hT ⊢; rw [List.foldl_cons]
                    refine ⟨fun hEx => ?_, fun hNo => ?_, hT.2.2⟩
                    · by_cases hA : HasRuntimeOpInstr (.inc 1 true) hd
                      · have h1 := hH.1 hA
                        have hC1 : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = true := by
                          rw [hH.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                        by_cases hB : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x
                        · rw [hT.1 hB, hC1]; simp [h1]
                        · rw [hT.2.1 hB, h1]
                      · have h1 := hH.2.1 hA
                        have hB : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x := by
                          rcases hEx with ⟨x, hx, hX⟩; simp only [List.mem_cons] at hx
                          rcases hx with rfl | hIn; exact absurd hX hA; exact ⟨x, hIn, hX⟩
                        have hCEq : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                          rw [Bool.eq_iff_iff, hH.2.2, h1, hStI]
                        rw [hT.1 hB, hCEq, h1]
                    · rw [hT.2.1 (fun ⟨x, hx, hX⟩ => hNo ⟨x, List.mem_cons_of_mem _ hx, hX⟩),
                          hH.2.1 (fun hA => hNo ⟨hd, List.mem_cons_self, hA⟩)]
              intro st hStI hOnly; cases ins with
              | call t => cases t with
                  | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨(fun h => by unfold HasRuntimeOpInstr at h; cases h), fun _ => rfl, hStI⟩
                  | runtime op =>
                      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                      have hEq := hOnly op (by simp [HasRuntimeOpInstr]); subst hEq
                      refine ⟨fun _ => by split <;> rfl, fun h => absurd (by simp [HasRuntimeOpInstr]) h, fun o => ?_⟩
                      split
                      · exact hStI o
                      · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push, List.mem_append, List.mem_singleton, hStI o]
                        exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩
              | block _ b =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  have hB := hL b st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩))
                  exact ⟨fun h => hB.1 (by unfold HasRuntimeOpInstr at h; obtain ⟨x, hx, hX⟩ := h; exact ⟨x, hx, hX⟩),
                    fun h => hB.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩)), hB.2.2⟩
              | loop _ b =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  have hB := hL b st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩))
                  exact ⟨fun h => hB.1 (by unfold HasRuntimeOpInstr at h; obtain ⟨x, hx, hX⟩ := h; exact ⟨x, hx, hX⟩),
                    fun h => hB.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩)), hB.2.2⟩
              | ifElse t e =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  have hT := hL t st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact Or.inl ⟨x, hx, hX⟩))
                  have hE := hL e _ (by simp +arith) hT.2.2 (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact Or.inr ⟨x, hx, hX⟩))
                  refine ⟨fun h => ?_, fun h => ?_, hE.2.2⟩
                  · by_cases hA : ∃ x ∈ t, HasRuntimeOpInstr (.inc 1 true) x
                    · have h1 := hT.1 hA
                      have hC1 : (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = true := by
                        rw [hT.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                      by_cases hB : ∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x
                      · rw [hE.1 hB, hC1]; simp [h1]
                      · rw [hE.2.1 hB, h1]
                    · have h1 := hT.2.1 hA
                      have hB : ∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x := by
                        unfold HasRuntimeOpInstr at h
                        rcases h with ⟨x, hx, hX⟩ | ⟨x, hx, hX⟩
                        · exact absurd ⟨x, hx, hX⟩ hA
                        · exact ⟨x, hx, hX⟩
                      have hCEq : (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                        rw [Bool.eq_iff_iff, hT.2.2, h1, hStI]
                      rw [hE.1 hB, hCEq, h1]
                  · rw [hE.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact Or.inr ⟨x, hx, hX⟩)),
                        hT.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact Or.inl ⟨x, hx, hX⟩))]
              | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨(fun h => by unfold HasRuntimeOpInstr at h; cases h), fun _ => rfl, hStI⟩
        intro xs; induction xs with
        | nil => intro st hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
        | cons hd tl ih =>
            intro st hStI hOnly
            have hH := hInstr hd st hStI (fun op hO => hOnly hd List.mem_cons_self op hO)
            have hT := ih _ hH.2.2 (fun x hx => hOnly x (List.mem_cons_of_mem _ hx))
            dsimp only at hH hT ⊢; rw [List.foldl_cons]
            refine ⟨fun hEx => ?_, fun hNo => ?_, hT.2.2⟩
            · by_cases hA : HasRuntimeOpInstr (.inc 1 true) hd
              · have h1 := hH.1 hA
                have hC1 : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = true := by
                  rw [hH.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                by_cases hB : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x
                · rw [hT.1 hB, hC1]; simp [h1]
                · rw [hT.2.1 hB, h1]
              · have h1 := hH.2.1 hA
                have hB : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x := by
                  rcases hEx with ⟨x, hx, hX⟩; simp only [List.mem_cons] at hx
                  rcases hx with rfl | hIn; exact absurd hX hA; exact ⟨x, hIn, hX⟩
                have hCEq : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                  rw [Bool.eq_iff_iff, hH.2.2, h1, hStI]
                rw [hT.1 hB, hCEq, h1]
            · rw [hT.2.1 (fun ⟨x, hx, hX⟩ => hNo ⟨x, List.mem_cons_of_mem _ hx, hX⟩),
                  hH.2.1 (fun hA => hNo ⟨hd, List.mem_cons_self, hA⟩)]
      have hSeenInit : ∀ (xs : List RuntimeOp) (acc : Std.HashSet RuntimeOp),
          ∀ op, (xs.foldl (fun s o => s.insert o) acc).contains op = true ↔ acc.contains op = true ∨ op ∈ xs := by
        intro xs; induction xs with
        | nil => intro acc op; simp
        | cons hd tl ih =>
            intro acc op; rw [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
            exact ⟨fun h => by rcases h with (hEq | h1) | h2; exact Or.inr (Or.inl hEq.symm); exact Or.inl h1; exact Or.inr (Or.inr h2),
              fun h => by rcases h with h1 | (hEq | h2); exact Or.inl (Or.inr h1); exact Or.inl (Or.inl hEq.symm); exact Or.inr h2⟩
      have hInitSet : ∀ op, (pm5.runtimeOperations.foldl
          (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1))
          (fun s o => s.insert o)).contains op = true ↔ op ∈ pm5.runtimeOperations.toList := by
        intro op; rw [← Array.foldl_toList, hSeenInit]; simp [Std.HashSet.contains_emptyWithCapacity]
      have hStep := hBodyStep appFn.body (pm5.runtimeOperations,
          pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o))
        hInitSet (fun x hx op hO => (hAppOps op ⟨x, hx, hO⟩).1)
      have hUnf : mod5'.runtimeOperations = (appFn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
          (pm5.runtimeOperations, pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o))).1 := by
        dsimp only [mod5', Fir.Wasm.collectRuntimeOpsFrom]
        rw [← Array.foldl_toList (xs := #[appFn])]; rfl
      rw [hUnf]
      by_cases hObj : pm5.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true
      · have hObjM : m.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true := by
          rw [← hSt5.closureDescriptorsSame]; exact hObj
        rw [hStep.1 (hAppHasInc hObj)]
        by_cases hInM : m.runtimeOperations.contains (.inc 1 true) = true
        · have hC5 : (pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o)).contains (.inc 1 true) = true :=
            (hInitSet _).mpr (hIncMem5.mpr ((array_contains_iff_mem _ _).mp hInM))
          have hEF : plan1ExtraInc m 6 = false := by simp only [plan1ExtraInc, hInM, Bool.not_true, Bool.and_false]
          simp [hC5, hEF]
        · have hInMF : m.runtimeOperations.contains (.inc 1 true) = false := Bool.eq_false_iff.mpr hInM
          have hC5 : (pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o)).contains (.inc 1 true) = false := by
            cases hC : (pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o)).contains (.inc 1 true)
            · rfl
            · exact absurd ((array_contains_iff_mem _ _).mpr (hIncMem5.mp ((hInitSet _).mp hC))) hInM
          have hET : plan1ExtraInc m 6 = true := by
            unfold plan1ExtraInc; rw [hAnyCM, hObjM, hInMF]; rfl
          simp [hC5, hET]
      · have hObjF : pm5.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = false := Bool.eq_false_iff.mpr hObj
        have hObjMF : m.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = false := by
          rw [← hSt5.closureDescriptorsSame]; exact hObjF
        have hNoH : ¬ (∃ x ∈ appFn.body, HasRuntimeOpInstr (.inc 1 true) x) := fun hEx =>
          hObj (hAppOps (.inc 1 true) hEx).2
        have hEF : plan1ExtraInc m 6 = false := by
          simp only [plan1ExtraInc, Nat.reduceLeDiff, decide_true, Bool.true_and, hObjMF, Bool.and_false, Bool.false_and]
        rw [hStep.2.1 hNoH]; simp [hEF]
    have hBuildOne : ∀ op ∈ ops.toList,
        ∃ (nm : Name) (fn : Function),
          ResidentRuntime.closureMatchName? pm5.closureDispatch op = some nm ∧
          rrClosureMatchFn pm5.closureDispatch true op = .ok fn ∧
          fn.name = nm ∧ fn.signature = op.signature ∧
          coreFamilyOfName nm = 6 ∧
          NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧
          (∀ i ∈ fn.body, NoRuntimeOpInstr i) := by
      intro op hOp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOp
      have hInM := plan1State_rtOpsSub_of_noExtra hSt5 (plan1ExtraInc_false_of_lt6 m (by omega)) op hOp.1
      have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
      cases op with
      | closureMatches target arity fixed =>
          obtain ⟨hAr, hFix⟩ := hC
          have hTgtIn : target ∈ m.closureDispatch.toList := (hFacts.rtOpsClosures _ hInM).1 target rfl
          have hFindSome : (m.closureDispatch.findIdx? (· == target)).isSome = true := by
            cases hF : m.closureDispatch.findIdx? (· == target) with
            | some _ => rfl
            | none =>
                rw [Array.findIdx?_eq_none_iff] at hF
                exact absurd (beq_self_eq_true target) (by simpa using hF target (Array.mem_toList_iff.mp hTgtIn))
          cases hF : pm5.closureDispatch.findIdx? (· == target) with
          | none => rw [hSt5.closureDispatchSame] at hF; rw [hF] at hFindSome; cases hFindSome
          | some tid =>
              have hTidLt : tid < UInt32.size := by
                have ⟨hLt, _, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hF
                have hSz := hCore.2.1; rw [← hSt5.closureDispatchSame] at hSz; omega
              have hCoord : ResidentRuntime.closureMatchCoordinate? pm5.closureDispatch (.closureMatches target arity fixed) =
                  some (tid, arity, fixed) := by simp [ResidentRuntime.closureMatchCoordinate?, hF]
              have hNm : ResidentRuntime.closureMatchName? pm5.closureDispatch (.closureMatches target arity fixed) =
                  some (Name.mkSimple s!"fir_cmatch_{tid}_{arity}_{fixed}") := by
                simp [ResidentRuntime.closureMatchName?, hCoord]
              have hWT : rrCheckedClosureWord tid = .ok (UInt32.ofNat tid) := by unfold rrCheckedClosureWord; simp only [hTidLt, ↓reduceIte]; rfl
              have hWA : rrCheckedClosureWord arity = .ok (UInt32.ofNat arity) := by unfold rrCheckedClosureWord; simp only [hAr, ↓reduceIte]; rfl
              have hWF : rrCheckedClosureWord fixed = .ok (UInt32.ofNat fixed) := by unfold rrCheckedClosureWord; simp only [hFix, ↓reduceIte]; rfl
              cases hFn : rrClosureMatchFn pm5.closureDispatch true (.closureMatches target arity fixed) with
              | error _ =>
                  unfold rrClosureMatchFn at hFn
                  simp only [hCoord, hNm, hWT, hWA, hWF, Bind.bind, Except.bind, pure, Except.pure] at hFn
                  cases hFn
              | ok fn =>
                  have hFnSpec : fn.name = Name.mkSimple s!"fir_cmatch_{tid}_{arity}_{fixed}" ∧
                      fn.signature = (RuntimeOp.closureMatches target arity fixed).signature := by
                    unfold rrClosureMatchFn at hFn
                    simp only [hCoord, hNm, hWT, hWA, hWF, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                    rw [← hFn]; exact ⟨rfl, by simp [Function.signature, RuntimeOp.signature]⟩
                  have hRefOk : ∃ ref : Function, rrClosureMatchFn #[`t] true (.closureMatches `t 0 0) = .ok ref ∧
                      normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                      ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                    have hDec : (match rrClosureMatchFn #[`t] true (.closureMatches `t 0 0) with
                        | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true := by decide +kernel
                    cases h0 : rrClosureMatchFn #[`t] true (.closureMatches `t 0 0) with
                    | error _ => rw [h0] at hDec; cases hDec
                    | ok ref =>
                        rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
                        refine ⟨ref, rfl, ?_, hDec.1, hDec.2⟩
                        unfold rrClosureMatchFn at h0 hFn
                        have hC0 : ResidentRuntime.closureMatchCoordinate? #[`t] (.closureMatches `t 0 0) = some (0, 0, 0) := by decide +kernel
                        have hN0 : ResidentRuntime.closureMatchName? #[`t] (.closureMatches `t 0 0) = some (Name.mkSimple "fir_cmatch_0_0_0") := by decide +kernel
                        have hW0 : rrCheckedClosureWord 0 = .ok 0 := by unfold rrCheckedClosureWord; simp [UInt32.size, pure, Except.pure]
                        simp only [hC0, hN0, hW0, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                        simp only [hCoord, hNm, hWT, hWA, hWF, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                        rw [← hFn, ← h0]; rfl
                  obtain ⟨ref, _, hNormEq, hNoG, hNoRt⟩ := hRefOk
                  refine ⟨Name.mkSimple s!"fir_cmatch_{tid}_{arity}_{fixed}", fn, hNm, rfl, hFnSpec.1, hFnSpec.2,
                    coreFamilyOfName_closureMatch pm5.closureDispatch (.closureMatches target arity fixed) _ hNm,
                    noCacheGlobal_of_noGlobalAccess _ _ (noGlobalAccess_of_normRemap_eq id _ _ hNormEq hNoG),
                    fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hNormEq hNoRt) i hi)⟩
      | _ => simp [ResidentRuntime.isClosureMatch] at hOp
    let buildFn : RuntimeOp → Except ResidentRuntime.LinkError rrRuntimeBinding := fun operation => do
      let some name := ResidentRuntime.closureMatchName? pm5.closureDispatch operation |
        match operation.closureTarget? with
        | some function => throw (.missingClosureTarget function)
        | none => throw .unsupportedClosureMatch
      let function ← rrClosureMatchFn pm5.closureDispatch true operation
      return rrRuntimeBindingMk operation name function
    obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
      (fun op b => match b with
        | rrRuntimeBindingMk op0 nm fn =>
            op0 = op ∧ ResidentRuntime.closureMatchName? pm5.closureDispatch op = some nm ∧
            rrClosureMatchFn pm5.closureDispatch true op = .ok fn ∧
            fn.name = nm ∧ fn.signature = op.signature ∧ coreFamilyOfName nm = 6 ∧
            NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i)
      ops.toList (fun op hOp => by
        obtain ⟨nm, fn, hNm, hFn, hFNm, hFSig, hFam, hNoC, hNoRt⟩ := hBuildOne op hOp
        exact ⟨rrRuntimeBindingMk op nm fn, by simp [buildFn, hNm, hFn, Bind.bind, Except.bind, pure, Except.pure],
          rfl, hNm, hFn, hFNm, hFSig, hFam, hNoC, hNoRt⟩)
    let bindings : Array rrRuntimeBinding := bsList.toArray
    have hMapMArr : ops.mapM buildFn = .ok bindings := by
      rw [Array.mapM_eq_mapM_toList, hMapML]; rfl
    have hBProps : ∀ b ∈ bindings.toList, match b with
        | rrRuntimeBindingMk op nm fn =>
            op ∈ ops.toList ∧ ResidentRuntime.closureMatchName? pm5.closureDispatch op = some nm ∧
            rrClosureMatchFn pm5.closureDispatch true op = .ok fn ∧
            fn.name = nm ∧ fn.signature = op.signature ∧ coreFamilyOfName nm = 6 ∧
            NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (by simpa [bindings] using hb)
      have h1 : i < ops.toList.length := by omega
      have hP := hBsIdx i h1 hi
      rcases hB : bsList[i] with ⟨op0, nm0, fn0⟩
      rw [hB] at hP; obtain ⟨rfl, hRest⟩ := hP
      exact ⟨List.getElem_mem h1, hRest⟩
    have hOpsInB : ∀ op ∈ ops.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 = op := by
      intro op hOp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hOp
      have h2 : i < bsList.length := by omega
      have hP := hBsIdx i hi h2
      refine ⟨bsList[i], by simp [bindings], ?_⟩
      rcases hB : bsList[i] with ⟨op0, nm0, fn0⟩; rw [hB] at hP; exact hP.1
    have hNeTake : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ nm _ => appFn.name ≠ nm := by
      intro b hb; rcases b with ⟨op, nm, fn⟩; intro hEq
      have hNm := (hBProps _ hb).2.1
      rw [hAppNm] at hEq; subst hEq
      unfold ResidentRuntime.closureMatchName? at hNm
      cases hc : ResidentRuntime.closureMatchCoordinate? pm5.closureDispatch op with
      | none => simp [hc] at hNm
      | some p =>
          simp only [hc, Option.map_some, Option.some.injEq] at hNm
          unfold rrTakeClosureAppName Name.mkSimple at hNm; injection hNm with _ hS
          have hC := congrArg (fun s => (s.toList)[4]?) hS
          simp [toString, String.toList_append] at hC
    obtain ⟨pm6, added, names, hIntOk, hNamesSome, hNamesNone, hFnsEq, hAddNd, hAddSub, hAllInAdd,
        hRtEq, hImpsEq, hExpNd, hExpMem, hMemEmp, hMemNonEmp, hGlobs, hInits, hCD, hCDesc, hDS⟩ :=
      rrInternalizeOpsUnchecked_ok bindings mod5'
        (fun b hb => by
          rcases b with ⟨op, nm, fn⟩; have hIn := (hBProps _ hb).1
          simp only [ops, Array.toList_filter, List.mem_filter] at hIn
          change op ∈ mod5'.runtimeOperations.toList; rw [hMod5'Rt]; split
          · rw [Array.toList_push, List.mem_append]; exact Or.inl hIn.1
          · exact hIn.1)
        ⟨pm5.runtimeOperations, hSt5.importsEq⟩
        (fun hE => by
          have hSz0 : bindings.size = 0 := Array.isEmpty_iff.mp hE |>.symm ▸ rfl
          have : bindings.size = ops.size := by simp [bindings, hBsLen]
          omega)
        hSt5.memoryShape.1
        (fun b hb => by
          rcases b with ⟨op, nm, fn⟩
          have hFam := (hBProps _ hb).2.2.2.2.2.1
          have hFr := plan1State_name_fresh hSt5 hVal hSrcZero nm (by rw [hFam]; omega)
          intro g hg hEq
          simp only [mod5', Array.toList_push, List.mem_append, List.mem_singleton] at hg
          rcases hg with hOld | rfl
          · have hT : pm5.functions.any (·.name == nm) = true := by
              rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hOld, beq_iff_eq.mpr hEq⟩
            rw [hT] at hFr; cases hFr.2.1
          · exact hNeTake _ hb hEq)
        (fun b1 hb1 b2 hb2 => by
          rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
          intro hNmEq; subst hNmEq
          have hP1 := hBProps _ hb1; have hP2 := hBProps _ hb2
          have hCoordEq := closureMatchName?_inj pm5.closureDispatch o1 o2 n1 hP1.2.1 hP2.2.1
          have hF1 := hP1.2.2.1; have hF2 := hP2.2.2.1
          unfold rrClosureMatchFn at hF1 hF2
          cases hc1 : ResidentRuntime.closureMatchCoordinate? pm5.closureDispatch o1 with
          | none =>
              simp only [hc1, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF1
              cases hT : o1.closureTarget? <;> rw [hT] at hF1 <;> cases hF1
          | some p1 =>
              have hc2 : ResidentRuntime.closureMatchCoordinate? pm5.closureDispatch o2 = some p1 := hCoordEq.symm.trans hc1
              simp only [hc1, hP1.2.1] at hF1; simp only [hc2, hP2.2.1] at hF2
              exact Except.ok.inj (hF1.symm.trans hF2))
        (fun b1 hb1 b2 hb2 => by
          rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
          intro hOpEq; subst hOpEq
          exact Option.some.inj ((hBProps _ hb1).2.1.symm.trans (hBProps _ hb2).2.1))
        (fun b hb => by
          rcases b with ⟨op, nm, fn⟩; have hP := hBProps _ hb
          exact ⟨hP.2.2.2.1, hP.2.2.2.2.2.2.2⟩)
        hSt5.exportsOk.1
    have hAppRewId : appFn.body.map (rrRewriteRuntimeInstrBatch names) = appFn.body := by
      apply map_runtimeCallMap_id_of_lookup_none names.get? (rrRewriteRuntimeInstrBatch names)
        (rrRewriteRuntimeInstrBatch_isRuntimeCallMap names)
      intro op hHas
      have hIncEq := (hAppOps op hHas).1; subst hIncEq
      apply hNamesNone
      intro b hb; rcases b with ⟨o0, n0, f0⟩
      have hInO := (hBProps _ hb).1; simp only [ops, Array.toList_filter, List.mem_filter] at hInO
      intro hEq; subst hEq; cases hInO.2
    let added' : Array Function := #[appFn] ++ added
    have hFns6Eq : pm6.functions =
        (pm5.functions.map fun f => { f with body := f.body.map (rrRewriteRuntimeInstrBatch names) }) ++ added' := by
      rw [hFnsEq]; apply Array.toList_inj.mp
      simp [mod5', added', Array.toList_push, hAppRewId]
    have hAdd'Nd : (added'.map (·.name)).toList.Nodup := by
      simp only [added', Array.map_append, Array.toList_append, List.nodup_append]
      refine ⟨by simp, hAddNd, fun a ha b0 hb0 hEq => ?_⟩
      simp only [Array.toList_map, List.toList_toArray, List.map_cons, List.map_nil, List.mem_singleton] at ha; subst ha; subst hEq
      rw [Array.toList_map] at hb0
      obtain ⟨af, haf, hAfNm⟩ := List.mem_map.mp hb0
      obtain ⟨b, hb, hEqB⟩ := hAddSub af haf; rcases b with ⟨o, n, f⟩; dsimp only at hEqB; subst hEqB
      exact hNeTake _ hb (hAfNm.symm.trans (hBProps _ hb).2.2.2.1)
    have hNotBInc : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ .inc 1 true := by
      intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq
      have hInO := (hBProps _ hb).1; simp only [ops, Array.toList_filter, List.mem_filter] at hInO; cases hInO.2
    have hNamesIncNone : names.get? (.inc 1 true) = none := hNamesNone (.inc 1 true) hNotBInc
    have hRtEq' : pm6.runtimeOperations = mod5'.runtimeOperations.filter (fun op => (names.get? op).isNone) := by
      rw [hRtEq]; congr 1; funext op
      cases hC : (bindings.map fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0).contains op with
      | true =>
          have hIn := (array_contains_iff_mem _ op).mp hC; rw [Array.toList_map] at hIn
          obtain ⟨b, hb, hEqB⟩ := List.mem_map.mp hIn; rcases b with ⟨op0, nm0, fn0⟩; dsimp only at hEqB; subst hEqB
          rw [hNamesSome _ hb]; rfl
      | false =>
          have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
            intro b hb; rcases b with ⟨op0, nm0, fn0⟩; intro hEq; subst hEq
            have hT : (bindings.map fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0).contains op0 = true :=
              (array_contains_iff_mem _ op0).mpr (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨_, hb, rfl⟩)
            rw [hT] at hC; cases hC
          rw [hNamesNone op hNot]; rfl
    have hKeep56 : ∀ op ∈ m.runtimeOperations.toList, (plan1Keep 5 op && (names.get? op).isNone) = plan1Keep 6 op := by
      intro op hOpM
      by_cases hK5 : plan1Keep 5 op = true
      · have hIn5 : op ∈ pm5.runtimeOperations.toList := by
          rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOpM, hK5⟩
        cases hCM : ResidentRuntime.isClosureMatch op with
        | true =>
            have hInOps : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn5, hCM⟩
            obtain ⟨b, hb, hEqO⟩ := hOpsInB op hInOps; rcases b with ⟨o0, n0, f0⟩; dsimp only at hEqO; subst hEqO
            rw [hK5, hNamesSome _ hb]; simp [plan1Keep, hCM]
        | false =>
            have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
              intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq
              have hInO := (hBProps _ hb).1; simp only [ops, Array.toList_filter, List.mem_filter] at hInO
              rw [hCM] at hInO; cases hInO.2
            rw [hK5, hNamesNone op hNot]; simp only [plan1Keep, hCM] at hK5 ⊢; simpa [plan1Keep] using hK5
      · have hK5F : plan1Keep 5 op = false := Bool.eq_false_iff.mpr hK5
        rw [hK5F, Bool.false_and]
        simp only [plan1Keep] at hK5F ⊢
        cases h1 : (op != .getTag) <;> cases h2 : (op != .isShared) <;>
          cases h3 : (!ResidentRuntime.supportsReadProjection op) <;>
          cases h4 : (!ResidentRuntime.supportsClosureProjection op) <;>
          simp [h1, h2, h3, h4] at hK5F ⊢
    have hRt6Plan : pm6.runtimeOperations = plan1RtOps m 6 := by
      have hBase := array_filter_filter_eq m.runtimeOperations (plan1Keep 5) (fun op => (names.get? op).isNone) (plan1Keep 6) hKeep56
      rw [hRtEq', hMod5'Rt]; unfold plan1RtOps
      cases hE6 : plan1ExtraInc m 6 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]; exact hBase
      | true =>
          simp only [↓reduceIte]
          apply Array.toList_inj.mp
          rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil, hNamesIncNone]
          simp only [Option.isNone_none, ↓reduceIte, Array.toList_push]
          rw [← Array.toList_filter, hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), hBase]
    refine ⟨pm6, ?_, ?_⟩
    · rw [hExGlobs, hRecycle]; dsimp only
      rw [hFreshTake.1, hFreshTake.2.1, hFreshTake.2.2]; simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [hAppOk]; dsimp only
      rw [array_mapM_eq_ok_of_forall ops bindings _ (by simp [bindings, hBsLen]) (fun i h1 h2 => by
        have hP := hBsIdx i (by simpa using h1) (by simpa [bindings] using h2)
        rcases hB : bindings[i] with ⟨o, n, f⟩
        have hBi : bsList[i]'(by simpa [bindings] using h2) = rrRuntimeBindingMk o n f := by simpa [bindings] using hB
        rw [hBi] at hP; simp only [Array.getElem_toList] at hP
        obtain ⟨rfl, hNm, hFn, _⟩ := hP
        simp only [hNm, hFn])]
      dsimp only
      rw [show { pm5 with functions := pm5.functions.push appFn, runtimeOperations := Fir.Wasm.collectRuntimeOpsFrom pm5.runtimeOperations #[appFn] } = mod5' from rfl, hIntOk]
    · have hGK5 : pm5.globalKinds[physBase]? = some .tobject ∧ pm5.globalKinds[physBase + 1]? = some .uint32 := by
        have hExt0 : pm5.globals[pm5.globals.size - 2]'(by omega) = rrClosureAppGlobalDecls[0]'(by decide) := by
          have h0 : 0 < pm5.globals.size - (pm5.globals.size - 2) := by omega
          have := congrArg (fun a => a[0]?) hGExt
          simp [Array.getElem?_extract, h0, show pm5.globals.size - 2 < pm5.globals.size by omega] at this
          exact Option.some.inj this
        have hExt1 : pm5.globals[pm5.globals.size - 1]'(by omega) = rrClosureAppGlobalDecls[1]'(by decide) := by
          have h1 : 1 < pm5.globals.size - (pm5.globals.size - 2) := by omega
          have := congrArg (fun a => a[1]?) hGExt
          simp [Array.getElem?_extract, h1, show pm5.globals.size - 2 + 1 < pm5.globals.size by omega,
            show pm5.globals.size - 2 + 1 = pm5.globals.size - 1 by omega] at this
          exact Option.some.inj this
        simp only [Module.globalKinds, physBase]
        have hGe0 : pm5.cacheGlobalKinds.size ≤ pm5.cacheGlobalCount + (pm5.globals.size - 2) := by rw [hPm5CKSz]; omega
        have hGe1 : pm5.cacheGlobalKinds.size ≤ pm5.cacheGlobalCount + (pm5.globals.size - 2) + 1 := by rw [hPm5CKSz]; omega
        rw [Array.getElem?_append_right hGe0, Array.getElem?_append_right hGe1]
        have hS0 : pm5.cacheGlobalCount + (pm5.globals.size - 2) - pm5.cacheGlobalKinds.size = pm5.globals.size - 2 := by
          rw [hPm5CKSz]; omega
        have hS1 : pm5.cacheGlobalCount + (pm5.globals.size - 2) + 1 - pm5.cacheGlobalKinds.size = pm5.globals.size - 1 := by
          rw [hPm5CKSz]; omega
        rw [hS0, hS1, Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem (by simp; omega)]
        simp [hExt0, hExt1, rrClosureAppGlobalDecls]
      have hExt6 : ∀ f ∈ added'.toList, f ∈ (pm6.functions.extract (m.functions.size + 1) pm6.functions.size).toList := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        rw [Array.mem_toList_iff, Array.mem_iff_getElem]
        have hPre := hSt5.prefixSizeLe
        refine ⟨pm5.functions.size - (m.functions.size + 1) + k,
          by simp only [Array.size_extract, hFns6Eq, Array.size_append, Array.size_map, Nat.min_self]; simp at hk; omega, ?_⟩
        rw [Array.getElem_extract, array_getElem_eq_of_eq hFns6Eq _ _ (by simp at hk ⊢; omega),
          Array.getElem_append_right (by simp; omega)]
        simp only [Array.size_map, Array.getElem_toList]
        congr 1; omega
      exact plan1State_step_runtimeMap_core hVal hNoExt hSt5 (by omega) (by omega) names.get?
        (rrRewriteRuntimeInstrBatch names) (rrRewriteRuntimeInstrBatch_isRuntimeCallMap names)
        added' hFns6Eq hAdd'Nd
        (fun af haf => by
          simp only [added', Array.toList_append, List.mem_append, List.mem_singleton] at haf
          rcases haf with rfl | hInA
          · refine ⟨by rw [hAppNm, coreFamilyOfName_takeClosureApp], hAppNoC, fun op hHas => ?_⟩
            obtain ⟨hEqInc, hAnyObj⟩ := hAppOps op hHas
            subst hEqInc
            refine ⟨rfl, by omega, ?_⟩
            rw [hRt6Plan, mem_plan1RtOps_iff]
            by_cases hInM : m.runtimeOperations.contains (.inc 1 true) = true
            · exact Or.inl ⟨(array_contains_iff_mem _ _).mp hInM, by decide⟩
            · have hInMF : m.runtimeOperations.contains (.inc 1 true) = false := Bool.eq_false_iff.mpr hInM
              have hObjM : m.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true := by
                rw [← hSt5.closureDescriptorsSame]; exact hAnyObj
              exact Or.inr ⟨by unfold plan1ExtraInc; rw [hAnyCM, hObjM, hInMF]; rfl, rfl⟩
          · obtain ⟨b, hb, hEq⟩ := hAddSub af hInA; rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq
            have hP := hBProps _ hb
            exact ⟨by rw [hP.2.2.2.1]; exact hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
              fun op ⟨i, hi, hI⟩ => absurd hI (noRuntimeOp_not_hasRuntimeOp i (hP.2.2.2.2.2.2.2 i hi) op)⟩)
        (fun op nm hL _ => by
          by_cases hInOps : op ∈ ops.toList
          · obtain ⟨b, hb, hEqO⟩ := hOpsInB op hInOps; rcases b with ⟨o0, n0, f0⟩; dsimp only at hEqO; subst hEqO
            have hNmEq : n0 = nm := Option.some.inj ((hNamesSome _ hb).symm.trans hL)
            subst hNmEq; have hP := hBProps _ hb
            exact ⟨f0, by simp only [added', Array.toList_append, List.mem_append]; exact Or.inr (hAllInAdd _ hb),
              hP.2.2.2.1, hP.2.2.2.2.1⟩
          · have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
              intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq; exact hInOps (hBProps _ hb).1
            rw [hNamesNone op hNot] at hL; cases hL)
        (fun h => by omega) hRt6Plan
        (fun op hInPm hN => by
          rw [hRtEq', Array.toList_filter, List.mem_filter]
          refine ⟨?_, by rw [hN]; rfl⟩
          change op ∈ mod5'.runtimeOperations.toList; rw [hMod5'Rt]; split
          · rw [Array.toList_push, List.mem_append]; exact Or.inl hInPm
          · exact hInPm)
        (fun op hInM hIn6 => by
          rw [hRtEq', Array.toList_filter, List.mem_filter, Option.isNone_iff_eq_none] at hIn6
          refine ⟨?_, hIn6.2⟩
          have h1 := hIn6.1; rw [hMod5'Rt] at h1
          cases hE6 : plan1ExtraInc m 6 with
          | false => simp only [hE6, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
          | true =>
              simp only [hE6, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at h1
              rcases h1 with hIn5 | rfl
              · exact hIn5
              · exact absurd hInM (plan1ExtraInc_not_mem_m m hE6))
        (fun hE6 => by
          have hObj5 : pm5.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true := by
            unfold plan1ExtraInc at hE6
            simp only [Bool.and_eq_true] at hE6
            rw [hSt5.closureDescriptorsSame]; exact hE6.1.2
          exact ⟨appFn, hExt6 appFn (by simp [added']), hAppHasInc hObj5⟩)
        hImpsEq hExpNd
        (fun e he => by
          rcases (hExpMem e).mp he with hOld | hNew
          · exact Or.inl hOld
          · right; rw [Array.toList_map] at hNew ⊢
            obtain ⟨b, hb, hEqN⟩ := List.mem_map.mp hNew; rcases b with ⟨o, n, f⟩; dsimp only at hEqN; subst hEqN
            exact List.mem_map.mpr ⟨f, by simp only [added', Array.toList_append, List.mem_append]; exact Or.inr (hAllInAdd _ hb),
              (hBProps _ hb).2.2.2.1⟩)
        hInits hCD hCDesc hDS ⟨#[], by simp [hGlobs, mod5'], fun _ h => by simp at h⟩
        ⟨Or.inr (by
          by_cases hE : bindings.isEmpty = true
          · rw [hMemEmp hE]; exact hSt5.memoryShape.2.2.2 (by omega)
          · exact hMemNonEmp (Bool.eq_false_iff.mpr hE)), fun _ => by
          by_cases hE : bindings.isEmpty = true
          · rw [hMemEmp hE]; exact hSt5.memoryShape.2.2.2 (by omega)
          · exact hMemNonEmp (Bool.eq_false_iff.mpr hE)⟩
        (fun res hNewS _ hRtS hMemR hGlobR af haf => by
          have hMem6 : pm6.memory = some ResidentRuntime.residentMemory := by
            by_cases hE : bindings.isEmpty = true
            · rw [hMemEmp hE]; exact hSt5.memoryShape.2.2.2 (by omega)
            · exact hMemNonEmp (Bool.eq_false_iff.mpr hE)
          have hExt6 : ∀ f ∈ added'.toList, f ∈ (pm6.functions.extract (m.functions.size + 1) pm6.functions.size).toList := by
            intro f hf
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
            rw [Array.mem_toList_iff, Array.mem_iff_getElem]
            have hPre := hSt5.prefixSizeLe
            refine ⟨pm5.functions.size - (m.functions.size + 1) + k,
              by rw [Array.size_extract, hFns6Eq, Array.size_append, Array.size_map]; simp at hk; omega, ?_⟩
            rw [Array.getElem_extract, array_getElem_eq_of_eq hFns6Eq _ _ (by simp at hk ⊢; omega),
              Array.getElem_append_right (by simp; omega)]
            simp only [Array.size_map, Array.getElem_toList]
            congr 1; omega
          simp only [added', Array.toList_append, List.mem_append, List.mem_singleton] at haf
          rcases haf with rfl | hInA
          · obtain ⟨_, _, _, ⟨recFn, hRecIn, hRecNm, hRecSig⟩, _, _, _⟩ := hSt5.allocatorPresent (by omega)
            have hRecInNew6 : { recFn with body := recFn.body.map (rrRewriteRuntimeInstrBatch names) } ∈
                (pm6.functions.extract (m.functions.size + 1) pm6.functions.size).toList := by
              obtain ⟨k, hk, hRecEq⟩ := List.mem_iff_getElem.mp hRecIn
              have hkLt : m.functions.size + 1 + k < pm5.functions.size := by simp at hk; omega
              rw [Array.mem_toList_iff, Array.mem_iff_getElem]
              refine ⟨k, by rw [Array.size_extract, hFns6Eq, Array.size_append, Array.size_map]; omega, ?_⟩
              rw [Array.getElem_extract, array_getElem_eq_of_eq hFns6Eq _ _ (by simp; omega),
                Array.getElem_append_left (by simp; exact hkLt), Array.getElem_map]
              have hGet := hRecEq.symm; rw [Array.getElem_toList, Array.getElem_extract] at hGet; rw [hGet]
            have hGK6Eq : pm6.globalKinds = pm5.globalKinds := by
              have hCK6 : pm6.cacheGlobalKinds = pm5.cacheGlobalKinds := by
                have hCS : ∀ init ∈ m.initializers.toList, pm6.callSignature? (.declaration init) = pm5.callSignature? (.declaration init) := by
                  intro init hInit
                  have hFnNd : (m.functions.map (·.name)).toList.Nodup := firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
                  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport := imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
                  obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
                  have hImpNone5 : pm5.imports.find? (·.declaration? == some init) = none := by
                    rw [hSt5.importsEq, ← Array.find?_toList, List.find?_eq_none]
                    intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
                  have hImpNone6 : pm6.imports.find? (·.declaration? == some init) = none := by
                    rw [hImpsEq, ← Array.find?_toList, List.find?_eq_none]
                    intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
                  have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
                  rw [hDeclM] at hSig
                  cases hFindM : m.functions.find? (·.name == init) with
                  | none => rw [hFindM] at hSig; cases hSig
                  | some fnM =>
                      rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
                      obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
                      have hPre5 := hSt5.prefixSizeLe
                      have hiM : i < m.functions.size := by simpa using hi
                      have hi5 : i < pm5.functions.size := by omega
                      have hSk := hSt5.skeletonsKept i hiM hi5
                      have hFind5 : pm5.functions.find? (·.name == init) = some pm5.functions[i] := by
                        rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
                        refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, hi5, rfl, fun j hj => ?_⟩
                        have hSkJ := hSt5.skeletonsKept j (by omega) (by omega)
                        have hPrevJ := hPrevM j hj
                        rw [Array.getElem_toList, hSkJ.1]; exact hPrevJ
                      have hFind6 : pm6.functions.find? (·.name == init) = some { pm5.functions[i] with body := pm5.functions[i].body.map (rrRewriteRuntimeInstrBatch names) } := by
                        rw [hFns6Eq, ← Array.find?_toList, Array.toList_append, List.find?_append]
                        have hMapF : (pm5.functions.map fun fn => { fn with body := fn.body.map (rrRewriteRuntimeInstrBatch names) }).toList.find? (·.name == init) =
                            some { pm5.functions[i] with body := pm5.functions[i].body.map (rrRewriteRuntimeInstrBatch names) } := by
                          rw [List.find?_eq_some_iff_getElem]
                          refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, by simp; exact hi5, by simp, fun j hj => ?_⟩
                          have hSkJ := hSt5.skeletonsKept j (by omega) (by omega)
                          have hPrevJ := hPrevM j hj
                          simp only [Array.toList_map, List.getElem_map, Array.getElem_toList, hSkJ.1]; exact hPrevJ
                        rw [hMapF]; rfl
                      simp only [Module.callSignature?, hImpNone5, hImpNone6, hFind5, hFind6, Option.map_some, Function.signature]
                rw [cacheGlobalKinds_eq_foldl pm6, cacheGlobalKinds_eq_foldl pm5, hInits, hSt5.initializersSame]
                have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
                    (∀ x ∈ xs, pm6.callSignature? (.declaration x) = pm5.callSignature? (.declaration x)) →
                    xs.foldl (fun kinds name => match pm6.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc =
                    xs.foldl (fun kinds name => match pm5.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc := by
                  intro xs; induction xs with
                  | nil => intro _ _; rfl
                  | cons hd tl ih => intro acc hEq; simp only [List.foldl_cons, hEq hd List.mem_cons_self]; exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
                exact hGo m.initializers.toList #[] hCS
              simp only [Module.globalKinds, hCK6, hGlobs, mod5']
            exact validateFunction_takeClosureApplication res pm5.closureDescriptors physBase (physBase + 1) true af
              (hMemR (by rw [hMem6]; rfl))
              (hGlobR _ .tobject (by rw [hGK6Eq]; exact hGK5.1))
              (hGlobR _ .uint32 (by rw [hGK6Eq]; exact hGK5.2))
              (fun hAnyObj => hRtS (.inc 1 true) ⟨af, hExt6 af (by simp [added']), hAppHasInc hAnyObj⟩)
              (fun _ => by
                have hCS := hNewS _ hRecInNew6
                have hRecNmEq : ResidentRuntime.releasedBlockRecyclerName = ResidentAllocator.recycleName := rfl
                have hRecSigEq : (ResidentAllocator.recycleFunction 0).signature = { params := #[.uint32], results := #[] } := by
                  simp [Function.signature, ResidentAllocator.recycleFunction]
                rw [hRecNmEq, hRecSigEq, ← hRecNm]
                exact hCS.trans (congrArg some hRecSig))
              hAppOk
          · obtain ⟨b, hb, hEq⟩ := hAddSub af hInA; rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq
            exact validateFunction_closureMatch res pm5.closureDispatch o af
              (hMemR (by rw [hMem6]; rfl))
              (by
                have hCS := hNewS appFn (hExt6 appFn (by simp [added']))
                rw [hAppNm, hAppSig] at hCS; exact hCS)
              (hBProps _ hb).2.2.1)
        (fun h => by omega) (fun h => by omega)

/-! ### Part 5.3c (continued): Steps 8–14 (`constructors`..`tagSetters`) & `plan1_ok_of_core_linkable` -/

theorem noCacheGlobal_and_noRt_rctor (c ord : Nat) (op : RuntimeOp) (fn : Function)
    (hFn : ResidentConstructor.constructorFunction ord op = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  cases op with
  | allocCtor info fields res =>
      unfold ResidentConstructor.constructorFunction at hFn
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
      split at hFn
      · split at hFn
        · split at hFn
          · cases hW : rctorCheckedWord _ _ with
            | error _ => rw [hW] at hFn; cases hFn
            | ok enc =>
                rw [hW] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                exact ⟨by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                  fun i hi => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                    rcases hi with rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
          · cases hFn
        · cases hW1 : rctorCheckedWord _ _ with
          | error _ => rw [hW1] at hFn; cases hFn
          | ok ab =>
              rw [hW1] at hFn; dsimp only at hFn
              cases hW2 : rctorCheckedWord _ info.cidx with
              | error _ => rw [hW2] at hFn; cases hFn
              | ok _ =>
                  rw [hW2] at hFn; dsimp only at hFn
                  cases hW3 : rctorCheckedWord _ info.size with
                  | error _ => rw [hW3] at hFn; cases hFn
                  | ok _ =>
                      rw [hW3] at hFn; dsimp only at hFn
                      cases hW4 : rctorCheckedWord _ info.usize with
                      | error _ => rw [hW4] at hFn; cases hFn
                      | ok _ =>
                          rw [hW4] at hFn; dsimp only at hFn
                          cases hW5 : rctorCheckedWord _ info.ssize with
                          | error _ => rw [hW5] at hFn; cases hFn
                          | ok _ =>
                              rw [hW5] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                              have hPre : NoCacheGlobalAccessInInstrs c
                                  [.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rctorAddressLocal] ∧
                                  ∀ i ∈ [.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rctorAddressLocal], NoRuntimeOpInstr i :=
                                ⟨by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                                  fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
                              have hZero : NoCacheGlobalAccessInInstrs c (rctorZeroUnwritten (Concrete.ConstructorLayout.ofInfo info)) ∧
                                  ∀ i ∈ rctorZeroUnwritten (Concrete.ConstructorLayout.ofInfo info), NoRuntimeOpInstr i :=
                                ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [rctorStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
                                  noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
                                    unfold rctorStore32 at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                                    rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
                              have hHdr : NoCacheGlobalAccessInInstrs c (rctorHeaderStores info ab) ∧
                                  ∀ i ∈ rctorHeaderStores info ab, NoRuntimeOpInstr i :=
                                ⟨by unfold rctorHeaderStores rctorStore32; repeat (first | apply noCacheGlobal_append | (unfold NoCacheGlobalAccessInInstrs; constructor <;> try trivial)),
                                  fun i hi => by
                                    unfold rctorHeaderStores rctorStore32 at hi
                                    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                                    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                                      (unfold NoRuntimeOpInstr; trivial)⟩
                              have hFlds : NoCacheGlobalAccessInInstrs c (rctorFieldStores fields) ∧
                                  ∀ i ∈ rctorFieldStores fields, NoRuntimeOpInstr i :=
                                ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [rctorStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
                                  noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
                                    unfold rctorStore32 at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                                    rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
                              have hRes : NoCacheGlobalAccessInInstrs c (rctorTypedAddrRes res) ∧
                                  ∀ i ∈ rctorTypedAddrRes res, NoRuntimeOpInstr i :=
                                ⟨by simp only [rctorTypedAddrRes, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                                  fun i hi => by
                                    unfold rctorTypedAddrRes at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                                    rcases hi with rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
                              exact ⟨noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ hPre.1 hZero.1) hHdr.1) hFlds.1) hRes.1,
                                noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ hPre.2 hZero.2) hHdr.2) hFlds.2) hRes.2⟩
      · cases hFn
  | _ => unfold ResidentConstructor.constructorFunction at hFn; cases hFn

theorem noCacheGlobal_and_noRt_rlit (c ord : Nat) (op : RuntimeOp) (fn : Function)
    (hFn : ResidentLiteral.literalFunction ord op = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  have hZero : ∀ (n : Nat), NoCacheGlobalAccessInInstrs c (rlitZeroAlloc n) ∧ ∀ i ∈ rlitZeroAlloc n, NoRuntimeOpInstr i := fun n =>
    ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [rlitStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
      noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
        unfold rlitStore32 at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
  have hRetag : ∀ (res : AbiKind), NoCacheGlobalAccessInInstrs c (rlitRetagAddr res) ∧ ∀ i ∈ rlitRetagAddr res, NoRuntimeOpInstr i := fun res =>
    ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases res <;> decide +kernel),
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases res <;> decide +kernel) i hi)⟩
  unfold ResidentLiteral.literalFunction at hFn
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
  split at hFn
  · cases op with
    | literal lit res =>
        cases lit with
        | nat val =>
            unfold rlitNaturalFn at hFn
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
            split at hFn
            · split at hFn
              · cases hW : rlitCheckedWord _ _ with
                | error _ => rw [hW] at hFn; cases hFn
                | ok enc =>
                    rw [hW] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                    exact ⟨by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                      fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
              · cases hW1 : rlitCheckedWord _ _ with
                | error _ => rw [hW1] at hFn; cases hFn
                | ok lc =>
                    rw [hW1] at hFn; dsimp only at hFn
                    cases hW2 : rlitCheckedWord _ _ with
                    | error _ => rw [hW2] at hFn; cases hFn
                    | ok ab =>
                        rw [hW2] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                        have hLimbs : NoCacheGlobalAccessInInstrs c
                            ((Concrete.naturalLimbs val).zipIdx.flatMap fun (limb, index) =>
                              [.localGet rlitAddressLocal, .i64Const .uint64 limb, .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.naturalLimbBytes * index))]) ∧
                            ∀ i ∈ ((Concrete.naturalLimbs val).zipIdx.flatMap fun (limb, index) =>
                              [.localGet rlitAddressLocal, .i64Const .uint64 limb, .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.naturalLimbBytes * index))]),
                              NoRuntimeOpInstr i :=
                          ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
                            noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
                        have hPre : NoCacheGlobalAccessInInstrs c
                            ([.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal] ++
                              rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs val).length)) ++
                              rlitStore32 [.i32Const .uint32 Concrete.ObjectKind.natural.code] (UInt32.ofNat Concrete.headerKindOffset) ++
                              rlitStore32 [.i32Const .uint32 Concrete.liveFlag] (UInt32.ofNat Concrete.headerFlagsOffset) ++
                              rlitStore32 [.i32Const .uint32 1] (UInt32.ofNat Concrete.headerRefCountOffset) ++
                              rlitStore32 [.i32Const .uint32 ab] (UInt32.ofNat Concrete.headerAllocationBytesOffset) ++
                              rlitStore32 [.i32Const .uint32 Concrete.bigNaturalMarker] (UInt32.ofNat Concrete.headerAux0Offset) ++
                              rlitStore32 [.i32Const .uint32 lc] (UInt32.ofNat Concrete.headerAux1Offset) ++
                              rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux2Offset) ++
                              rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux3Offset)) := by
                          have hS3 : ∀ v o, NoCacheGlobalAccessInInstrs c (rlitStore32 [.i32Const .uint32 v] o) := fun _ _ => by
                            simp only [rlitStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]
                          repeat first | apply noCacheGlobal_append | exact (hZero _).1 | exact hS3 _ _ | (simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self])
                        have hPreRt : ∀ i ∈ ([.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal] ++
                              rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs val).length)) ++
                              rlitStore32 [.i32Const .uint32 Concrete.ObjectKind.natural.code] (UInt32.ofNat Concrete.headerKindOffset) ++
                              rlitStore32 [.i32Const .uint32 Concrete.liveFlag] (UInt32.ofNat Concrete.headerFlagsOffset) ++
                              rlitStore32 [.i32Const .uint32 1] (UInt32.ofNat Concrete.headerRefCountOffset) ++
                              rlitStore32 [.i32Const .uint32 ab] (UInt32.ofNat Concrete.headerAllocationBytesOffset) ++
                              rlitStore32 [.i32Const .uint32 Concrete.bigNaturalMarker] (UInt32.ofNat Concrete.headerAux0Offset) ++
                              rlitStore32 [.i32Const .uint32 lc] (UInt32.ofNat Concrete.headerAux1Offset) ++
                              rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux2Offset) ++
                              rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux3Offset)), NoRuntimeOpInstr i := by
                          have hS3 : ∀ v o, ∀ i ∈ rlitStore32 [.i32Const .uint32 v] o, NoRuntimeOpInstr i := fun _ _ i hi => by
                            unfold rlitStore32 at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                            rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
                          repeat first | apply noRuntimeOp_append | exact (hZero _).2 | exact hS3 _ _ |
                            (intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))
                        exact ⟨noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ hPre hLimbs.1) (hRetag res).1,
                          noRuntimeOp_append _ _ (noRuntimeOp_append _ _ hPreRt hLimbs.2) (hRetag res).2⟩
            · cases hFn
        | str val =>
            unfold rlitStringFn at hFn
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
            split at hFn
            · cases hW1 : rlitCheckedByteCount _ with
              | error _ => rw [hW1] at hFn; cases hFn
              | ok bc =>
                  rw [hW1] at hFn; dsimp only at hFn
                  cases hW2 : rlitCheckedWord _ _ with
                  | error _ => rw [hW2] at hFn; cases hFn
                  | ok ab =>
                      rw [hW2] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                      have hHdr : NoCacheGlobalAccessInInstrs c (rlitStringHeaderStores ab bc) ∧
                          ∀ i ∈ rlitStringHeaderStores ab bc, NoRuntimeOpInstr i :=
                        ⟨by simp only [rlitStringHeaderStores, rlitStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                          fun i hi => by
                            unfold rlitStringHeaderStores rlitStore32 at hi
                            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                              (unfold NoRuntimeOpInstr; trivial)⟩
                      have hBytes : NoCacheGlobalAccessInInstrs c (rlitStringByteStores val.toUTF8.data.toList) ∧
                          ∀ i ∈ rlitStringByteStores val.toUTF8.data.toList, NoRuntimeOpInstr i :=
                        ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
                          noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
                      have hPre : NoCacheGlobalAccessInInstrs c
                          [.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal] ∧
                          ∀ i ∈ [.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal], NoRuntimeOpInstr i :=
                        ⟨by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                          fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
                      exact ⟨noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ hPre.1 (hZero _).1) hHdr.1) hBytes.1) (hRetag res).1,
                        noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ hPre.2 (hZero _).2) hHdr.2) hBytes.2) (hRetag res).2⟩
            · cases hFn
        | _ => cases hFn
    | _ => cases hFn
  · cases hFn

/-- Reusable step driver for `zipIdx`-indexed ordinal families (`.constructors`, `.immediateNaturals`,
`.setters`, `.tagSetters`). -/
theorem plan1_step_zipIdx_names_spec
    {α : Type} (ops : Array RuntimeOp) (bs : Array α)
    (getOp : α → RuntimeOp) (getNm : α → Name)
    (hLen : bs.size = ops.size)
    (hIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bs.size), getOp bs[i] = ops[i])
    (hOpsNd : ops.toList.Nodup) :
    let names := bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size) fun m b => m.insert (getOp b) (getNm b)
    (∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bs.size), names.get? ops[i] = some (getNm bs[i])) ∧
    (∀ op, op ∉ ops.toList → names.get? op = none) := by
  intro names
  let pairs := bs.toList.map fun b => (getOp b, getNm b)
  have hFoldEq : names = pairs.foldl (fun acc p => acc.insert p.1 p.2) (Std.HashMap.emptyWithCapacity bs.size) := by
    dsimp only [names, pairs]; rw [← Array.foldl_toList, List.foldl_map]
  rw [hFoldEq]
  have hCons : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p.2 = q.2 := by
    intro p hp q hq hEq
    obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hq
    obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hb1
    obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hb2
    have h1 : i1 < ops.size := by simp at hi1; omega
    have h2 : i2 < ops.size := by simp at hi2; omega
    simp only [Array.getElem_toList] at hEq ⊢
    rw [hIdx i1 h1 hi1, hIdx i2 h2 hi2] at hEq
    have hIEq : i1 = i2 := (list_nodup_iff_getElem_inj ops.toList).mp hOpsNd i1 i2 (by simpa using h1) (by simpa using h2) (by simpa using hEq)
    subst hIEq; rfl
  have hC := hashMap_get?_foldl_insert_consistent pairs (Std.HashMap.emptyWithCapacity bs.size) hCons
  constructor
  · intro i h1 h2
    rw [← hIdx i h1 h2]
    exact hC.1 (getOp bs[i], getNm bs[i]) (List.mem_map.mpr ⟨bs[i], Array.getElem_mem_toList h2, rfl⟩)
  · intro op hNot
    rw [hC.2 op (by
      intro p hp; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have h1 : i < ops.size := by simp at hi; omega
      simp only [Array.getElem_toList, hIdx i h1 hi]
      intro hEq; subst hEq; exact hNot (Array.getElem_mem_toList h1))]
    simp

/-- Stage 6 → 7: `.constructors`. -/
theorem plan1_step_constructors
    (m pm6 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt6 : Plan1State m pm6 6) :
    ∃ pm7,
      rlApplyStep false .constructors pm6 = .ok pm7 ∧
      Plan1State m pm7 7 := by
  unfold rlApplyStep rlTransform ResidentConstructor.internalizeConstructors
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  obtain ⟨_, _, ⟨allocFn, hAllocIn, hAllocNm, hAllocSig⟩, _, _, _, _⟩ := hSt6.allocatorPresent (by omega)
  have hHasAlloc : pm6.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [← Array.any_toList, List.any_eq_true]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hAllocIn
    have hkLt : m.functions.size + 1 + k < pm6.functions.size := by simp at hk; omega
    exact ⟨pm6.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by have hEq := hAllocNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
  have hMem6 : pm6.memory = some ResidentRuntime.residentMemory := hSt6.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm6.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem6]; decide
  let ops := pm6.runtimeOperations.filter ResidentConstructor.isConstructor
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm6.runtimeOperations _ (plan1State_rtOpsNodup hSt6)
  let buildFn : RuntimeOp × Nat → Except ResidentConstructor.LinkError rctorBinding := fun (operation, ordinal) => do
    let name := ResidentConstructor.constructorName ordinal
    if pm6.imports.any (·.declaration? == some name) ||
        pm6.functions.any (·.name == name) || pm6.exports.contains name then
      throw (.reservedDeclaration name)
    let function ← ResidentConstructor.constructorFunction ordinal operation
    return rctorBindingMk operation name function
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rctorBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentConstructor.constructorName p.2 ∧
          ResidentConstructor.constructorFunction p.2 p.1 = .ok fn ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_ne_inc hSt6 op hOpIn.1
        (by intro hEq; subst hEq; simp [ResidentConstructor.isConstructor] at hOpIn)
      have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
      have h0Ok : (ResidentConstructor.constructorFunction 0 op).isOk = true := by
        cases op <;> simp [ResidentConstructor.isConstructor] at hOpIn; exact hC
      obtain ⟨fn, hFn, hFNm, hFSig⟩ := constructorFunction_ordinal_inv ord op h0Ok
      have hFr := plan1State_name_fresh hSt6 hVal hSrcZero (ResidentConstructor.constructorName ord)
        (by rw [coreFamilyOfName_ctor ord]; omega)
      refine ⟨rctorBindingMk op (ResidentConstructor.constructorName ord) fn, ?_, rfl, rfl, hFn, hFNm, hFSig⟩
      dsimp only [buildFn]; rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])
  let bindings : Array rctorBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rctorBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentConstructor.constructorName i ∧
          ResidentConstructor.constructorFunction i ops[i] = .ok fn ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rctorBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_alloc_ctor_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rctorBindingMk op _ _ => op) (match b with | rctorBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rctorBindingMk op _ _ => op)
    (fun b => match b with | rctorBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rctorRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  let baseFns := pm6.functions.map (rctorRewriteFn names)
  let added := bindings.map fun b => match b with | rctorBindingMk _ _ fn => fn
  have hFoldInst : bindings.foldlM rctorInstallBinding baseFns = .ok (baseFns ++ added) := by
    rw [← Array.foldlM_toList]
    have hR := foldlM_push_distinct_ok bindings.toList
      (fun b => match b with | rctorBindingMk _ nm _ => nm)
      (fun b => match b with | rctorBindingMk _ _ fn => fn)
      rctorInstallBinding
      (fun fns b hF => by unfold rctorInstallBinding; rcases b with ⟨o, n, f⟩; simp [hF, pure, Except.pure])
      baseFns
      (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1)
      hNmNd
      (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        have hFr := plan1State_name_fresh hSt6 hVal hSrcZero n (by rw [hP.2.1, coreFamilyOfName_ctor i]; omega)
        rw [← Array.any_toList]
        cases hA : baseFns.toList.any (·.name == n) with
        | false => rfl
        | true =>
            obtain ⟨fn, hfn, hEq⟩ := List.any_eq_true.mp hA
            rw [show baseFns.toList = pm6.functions.toList.map (rctorRewriteFn names) from Array.toList_map] at hfn
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
            have hT : pm6.functions.any (·.name == n) = true := by
              rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, by simpa [rctorRewriteFn] using hEq⟩
            rw [hT] at hFr; cases hFr.2.1)
    have hEqA : (bindings.toList.map fun b => match b with | rctorBindingMk _ _ fn => fn).toArray = added :=
      Array.toList_inj.mp (by simp [added])
    rw [← hEqA]; exact hR
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; rw [Array.toList_map] at haf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
    exact noCacheGlobal_and_noRt_rctor m.cacheGlobalCount i ops[i] f hP.2.2.1
  have hRtEq : Fir.Wasm.updateRuntimeOps pm6.runtimeOperations ops added =
      pm6.runtimeOperations.filter (fun op => (names.get? op).isNone) := by
    rw [updateRuntimeOps_of_noRuntimeOp pm6.runtimeOperations ops added (fun af haf => (hAddNoRt af haf).2)]
    congr 1; funext op
    cases hC : ops.contains op with
    | true =>
        have hIn := (array_contains_iff_mem ops op).mp hC
        obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hIn
        have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
        have hG := hNamesSpec.1 i h1 h2
        rw [show ops[i] = op from hEq] at hG; rw [hG]; rfl
    | false =>
        have hNot : op ∉ ops.toList := fun h => by rw [(array_contains_iff_mem ops op).mpr h] at hC; cases hC
        rw [hNamesSpec.2 op hNot]; rfl
  have hExtEmp : pm6.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt6.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rctorBindingMk _ nm _ => nm)
    pm6.exports hSt6.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rctorBindingMk _ nm _ => nm)) pm6.exports =
      (bindings.toList.map fun b => match b with | rctorBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm6.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt7 := pm6.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm7 : Fir.Wasm.Module := {
    pm6 with
    imports := rt7.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rctorBindingMk _ nm _ => nm)) pm6.exports
    runtimeOperations := rt7 }
  refine ⟨pm7, ?_, ?_⟩
  · rw [hHasAlloc, hMemEq]; simp only [↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, hFn, _⟩ := hP
      have hFr := plan1State_name_fresh hSt6 hVal hSrcZero (ResidentConstructor.constructorName i)
        (by rw [coreFamilyOfName_ctor i]; omega)
      rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    rw [hFoldInst]
    have hAddedEq2 : ∀ (g : rctorBinding → Function),
        (∀ o n f, g (rctorBindingMk o n f) = f) → bindings.map g = added := by
      intro g hg
      apply Array.ext (by simp [added])
      intro i h1 h2
      have h1' : i < bindings.size := by simpa using h1
      simp only [added, Array.getElem_map]
      rcases bindings[i]'h1' with ⟨o, n, f⟩
      exact hg o n f
    rw [hAddedEq2 _ (fun _ _ _ => rfl), hRtEq, hExtEmp, Array.append_empty]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hEq : (added.map (·.name)).toList = bindings.toList.map (fun b => match b with | rctorBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      rw [hEq]; exact hNmNd
    exact plan1State_step_runtimeMap hVal hNoExt hSt6 (by omega) (by omega) (fun h => by omega) names.get?
      (rctorRewriteInstr names) hMapRW added
      (by simp only [pm7, baseFns]; rfl) hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
        exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_ctor i], hNoC,
          fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩
          rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun h => by omega)
      (fun _ _ => hNamesSpec.2 (.inc 1 true) (by simp [ops, Array.toList_filter, ResidentConstructor.isConstructor]))
      rfl
      (fun op hOpM => by
        by_cases hK6 : plan1Keep 6 op = true
        · have hIn6 : op ∈ pm6.runtimeOperations.toList := by
            rw [hSt6.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨hOpM, hK6⟩
          cases hCtor : ResidentConstructor.isConstructor op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn6, hCtor⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK6, hG]; simp [plan1Keep, hCtor]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hCtor]
              rw [hK6, hNamesSpec.2 op hNot]; simp only [plan1Keep, hCtor] at hK6 ⊢; simpa [plan1Keep] using hK6
        · have hK6F : plan1Keep 6 op = false := Bool.eq_false_iff.mpr hK6
          rw [hK6F, Bool.false_and]
          simp only [plan1Keep] at hK6F ⊢
          cases h1 : (op != .getTag) <;> cases h2 : (op != .isShared) <;>
            cases h3 : (!ResidentRuntime.supportsReadProjection op) <;>
            cases h4 : (!ResidentRuntime.supportsClosureProjection op) <;>
            cases h5 : (!ResidentRuntime.isClosureMatch op) <;>
            simp [h1, h2, h3, h4, h5] at hK6F ⊢)
      rfl (by simp only [pm7, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm7, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm7], fun _ h => by simp at h⟩
      ⟨Or.inr hMem6, fun _ => hMem6⟩
      (fun res hNewS _ _ hMemR _ af haf => by
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        have hAllocInNew7 : { allocFn with body := allocFn.body.map (rctorRewriteInstr names) } ∈
            (pm7.functions.extract (m.functions.size + 1) pm7.functions.size).toList := by
          obtain ⟨k, hk, hAEq⟩ := List.mem_iff_getElem.mp hAllocIn
          have hkLt : m.functions.size + 1 + k < pm6.functions.size := by simp at hk; omega
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          refine ⟨k, by simp [pm7, baseFns]; omega, ?_⟩
          dsimp only [pm7]; rw [Array.getElem_extract, Array.getElem_append_left (by simp [baseFns]; exact hkLt)]
          dsimp only [baseFns]; rw [Array.getElem_map]
          have hGet := hAEq.symm; rw [Array.getElem_toList, Array.getElem_extract] at hGet; rw [← hGet]; rfl
        exact validateFunction_constructor res i ops[i] f (hMemR (by simp [pm7, hMem6]))
          (by
            have hCS := hNewS _ hAllocInNew7
            have hAllocSigEq : (ResidentAllocator.allocateFunction 0).signature = { params := #[.uint32], results := #[.uint32] } := by
              simp [Function.signature, ResidentAllocator.allocateFunction]
            rw [hAllocSigEq, ← hAllocNm]
            exact hCS.trans (congrArg some hAllocSig))
          hP.2.2.1)
      (fun h => by omega) (fun h => by omega)

/-- Stage 7 → 8: `.immediateNaturals`. -/
theorem plan1_step_immediateNaturals
    (m pm7 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt7 : Plan1State m pm7 7) :
    ∃ pm8,
      rlApplyStep false .immediateNaturals pm7 = .ok pm8 ∧
      Plan1State m pm8 8 := by
  unfold rlApplyStep rlTransform ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  obtain ⟨_, _, ⟨allocFn, hAllocIn, hAllocNm, hAllocSig⟩, _, _, _, _⟩ := hSt7.allocatorPresent (by omega)
  have hHasAlloc : pm7.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [← Array.any_toList, List.any_eq_true]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hAllocIn
    have hkLt : m.functions.size + 1 + k < pm7.functions.size := by simp at hk; omega
    exact ⟨pm7.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by have hEq := hAllocNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
  have hMem7 : pm7.memory = some ResidentRuntime.residentMemory := hSt7.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm7.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem7]; decide
  let ops := pm7.runtimeOperations.filter ResidentLiteral.isNaturalLiteral
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm7.runtimeOperations _ (plan1State_rtOpsNodup hSt7)
  let buildFn : RuntimeOp × Nat → Except ResidentLiteral.LinkError rlitBinding := fun (operation, ordinal) => do
    let name := rlitOpName ordinal operation
    if pm7.imports.any (·.declaration? == some name) ||
        pm7.functions.any (·.name == name) || pm7.exports.contains name then
      throw (.reservedDeclaration name)
    let function ← ResidentLiteral.literalFunction ordinal operation
    return rlitBindingMk operation name function
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rlitBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentLiteral.naturalName p.2 ∧
          ResidentLiteral.literalFunction p.2 p.1 = .ok fn ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_ne_inc hSt7 op hOpIn.1
        (by intro hEq; subst hEq; simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hOpIn)
      have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
      have hNmEq : rlitOpName ord op = ResidentLiteral.naturalName ord := by
        cases op with | literal lit _ => cases lit <;> simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hOpIn; rfl | _ => simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hOpIn
      have h0Ok : (ResidentLiteral.literalFunction 0 op).isOk = true := by
        cases op with | literal lit _ => cases lit <;> simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hOpIn; exact hC.2 | _ => simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hOpIn
      obtain ⟨fn, hFn, hFNm, hFSig⟩ := literalFunction_ordinal_inv ord op h0Ok
      have hFr := plan1State_name_fresh hSt7 hVal hSrcZero (ResidentLiteral.naturalName ord)
        (by rw [coreFamilyOfName_natLit ord]; omega)
      refine ⟨rlitBindingMk op (ResidentLiteral.naturalName ord) fn, ?_, rfl, rfl, hFn, by rw [hFNm, hNmEq], hFSig⟩
      dsimp only [buildFn]; rw [hNmEq, hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])
  let bindings : Array rlitBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rlitBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentLiteral.naturalName i ∧
          ResidentLiteral.literalFunction i ops[i] = .ok fn ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rlitBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_nat_literal_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rlitBindingMk op _ _ => op) (match b with | rlitBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rlitBindingMk op _ _ => op)
    (fun b => match b with | rlitBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rlitRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  let baseFns := pm7.functions.map (rlitRewriteFn names)
  let added := bindings.map fun b => match b with | rlitBindingMk _ _ fn => fn
  have hFoldInst : bindings.foldlM rlitInstallBinding baseFns = .ok (baseFns ++ added) := by
    rw [← Array.foldlM_toList]
    have hR := foldlM_push_distinct_ok bindings.toList
      (fun b => match b with | rlitBindingMk _ nm _ => nm)
      (fun b => match b with | rlitBindingMk _ _ fn => fn)
      rlitInstallBinding
      (fun fns b hF => by unfold rlitInstallBinding; rcases b with ⟨o, n, f⟩; simp [hF, pure, Except.pure])
      baseFns
      (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1)
      hNmNd
      (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        have hFr := plan1State_name_fresh hSt7 hVal hSrcZero n (by rw [hP.2.1, coreFamilyOfName_natLit i]; omega)
        rw [← Array.any_toList]
        cases hA : baseFns.toList.any (·.name == n) with
        | false => rfl
        | true =>
            obtain ⟨fn, hfn, hEq⟩ := List.any_eq_true.mp hA
            rw [show baseFns.toList = pm7.functions.toList.map (rlitRewriteFn names) from Array.toList_map] at hfn
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
            have hT : pm7.functions.any (·.name == n) = true := by
              rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, by simpa [rlitRewriteFn] using hEq⟩
            rw [hT] at hFr; cases hFr.2.1)
    have hEqA : (bindings.toList.map fun b => match b with | rlitBindingMk _ _ fn => fn).toArray = added :=
      Array.toList_inj.mp (by simp [added])
    rw [← hEqA]; exact hR
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; rw [Array.toList_map] at haf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
    exact noCacheGlobal_and_noRt_rlit m.cacheGlobalCount i ops[i] f hP.2.2.1
  have hRtEq : Fir.Wasm.updateRuntimeOps pm7.runtimeOperations ops added =
      pm7.runtimeOperations.filter (fun op => (names.get? op).isNone) := by
    rw [updateRuntimeOps_of_noRuntimeOp pm7.runtimeOperations ops added (fun af haf => (hAddNoRt af haf).2)]
    congr 1; funext op
    cases hC : ops.contains op with
    | true =>
        have hIn := (array_contains_iff_mem ops op).mp hC
        obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hIn
        have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEq] at hG; rw [hG]; rfl
    | false =>
        have hNot : op ∉ ops.toList := fun h => by rw [(array_contains_iff_mem ops op).mpr h] at hC; cases hC
        rw [hNamesSpec.2 op hNot]; rfl
  have hExtEmp : pm7.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt7.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rlitBindingMk _ nm _ => nm)
    pm7.exports hSt7.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rlitBindingMk _ nm _ => nm)) pm7.exports =
      (bindings.toList.map fun b => match b with | rlitBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm7.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt8 := pm7.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm8 : Fir.Wasm.Module := {
    pm7 with
    imports := rt8.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rlitBindingMk _ nm _ => nm)) pm7.exports
    runtimeOperations := rt8 }
  refine ⟨pm8, ?_, ?_⟩
  · rw [hHasAlloc, hMemEq]; simp only [↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, hFn, _⟩ := hP
      have hIsNat : ResidentLiteral.isNaturalLiteral ops[i] = true := by
        have hM := Array.getElem_mem_toList h1'; simp only [ops, Array.toList_filter, List.mem_filter] at hM; exact hM.2
      have hOpNmEq : rlitOpName i ops[i] = ResidentLiteral.naturalName i := by
        cases hO : ops[i] with
        | literal v r =>
            cases v <;> simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural, hO] at hIsNat
            rfl
        | _ => simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural, hO] at hIsNat
      have hFr := plan1State_name_fresh hSt7 hVal hSrcZero (ResidentLiteral.naturalName i)
        (by rw [coreFamilyOfName_natLit i]; omega)
      rw [hOpNmEq, hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    rw [hFoldInst]
    have hAddedEq2 : ∀ (g : rlitBinding → Function),
        (∀ o n f, g (rlitBindingMk o n f) = f) → bindings.map g = added := by
      intro g hg
      apply Array.ext (by simp [added])
      intro i h1 h2
      have h1' : i < bindings.size := by simpa using h1
      simp only [added, Array.getElem_map]
      rcases bindings[i]'h1' with ⟨o, n, f⟩
      exact hg o n f
    rw [hAddedEq2 _ (fun _ _ _ => rfl), hRtEq, hExtEmp, Array.append_empty]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hEq : (added.map (·.name)).toList = bindings.toList.map (fun b => match b with | rlitBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      rw [hEq]; exact hNmNd
    exact plan1State_step_runtimeMap hVal hNoExt hSt7 (by omega) (by omega) (fun h => by omega) names.get?
      (rlitRewriteInstr names) hMapRW added
      (by simp only [pm8, baseFns]; rfl) hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
        exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_natLit i], hNoC,
          fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩
          rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun h => by omega)
      (fun _ _ => hNamesSpec.2 (.inc 1 true) (by simp [ops, Array.toList_filter, ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural]))
      rfl
      (fun op hOpM => by
        by_cases hK7 : plan1Keep 7 op = true
        · have hIn7 : op ∈ pm7.runtimeOperations.toList := by
            rw [hSt7.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨hOpM, hK7⟩
          cases hNL : ResidentLiteral.isNaturalLiteral op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn7, hNL⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK7, hG]; simp [plan1Keep, hNL]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hNL]
              rw [hK7, hNamesSpec.2 op hNot]; simp only [plan1Keep, hNL] at hK7 ⊢; simpa [plan1Keep] using hK7
        · have hK7F : plan1Keep 7 op = false := Bool.eq_false_iff.mpr hK7
          rw [hK7F, Bool.false_and]
          simp only [plan1Keep] at hK7F ⊢
          cases h1 : (op != .getTag) <;> cases h2 : (op != .isShared) <;>
            cases h3 : (!ResidentRuntime.supportsReadProjection op) <;>
            cases h4 : (!ResidentRuntime.supportsClosureProjection op) <;>
            cases h5 : (!ResidentRuntime.isClosureMatch op) <;>
            cases h6 : (!ResidentConstructor.isConstructor op) <;>
            simp [h1, h2, h3, h4, h5, h6] at hK7F ⊢)
      rfl (by simp only [pm8, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm8, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm8], fun _ h => by simp at h⟩
      ⟨Or.inr hMem7, fun _ => hMem7⟩
      (fun res hNewS _ _ hMemR _ af haf => by
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        have hAllocInNew8 : { allocFn with body := allocFn.body.map (rlitRewriteInstr names) } ∈
            (pm8.functions.extract (m.functions.size + 1) pm8.functions.size).toList := by
          obtain ⟨k, hk, hAEq⟩ := List.mem_iff_getElem.mp hAllocIn
          have hkLt : m.functions.size + 1 + k < pm7.functions.size := by simp at hk; omega
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          refine ⟨k, by simp [pm8, baseFns]; omega, ?_⟩
          dsimp only [pm8]; rw [Array.getElem_extract, Array.getElem_append_left (by simp [baseFns]; exact hkLt)]
          dsimp only [baseFns]; rw [Array.getElem_map]
          have hGet := hAEq.symm; rw [Array.getElem_toList, Array.getElem_extract] at hGet; rw [← hGet]; rfl
        exact validateFunction_literal res i ops[i] f (hMemR (by simp [pm8, hMem7]))
          (by
            have hCS := hNewS _ hAllocInNew8
            have hAllocSigEq : (ResidentAllocator.allocateFunction 0).signature = { params := #[.uint32], results := #[.uint32] } := by
              simp [Function.signature, ResidentAllocator.allocateFunction]
            rw [hAllocSigEq, ← hAllocNm]
            exact hCS.trans (congrArg some hAllocSig))
          hP.2.2.1)
      (fun h => by omega) (fun h => by omega)

/-- Helper: `ResidentClosureAllocation.rewriteInstructions` leaves bodies containing no key in `rewrites` unchanged. -/
theorem rcaRewriteInstrs_id_of_none
    (rewrites : Std.HashMap RuntimeOp rcaRewriteBinding) (xs : List Instruction)
    (hNone : ∀ op, (∃ i ∈ xs, HasRuntimeOpInstr op i) → rewrites.get? op = none) :
    rcaRewriteInstrs rewrites xs = xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => unfold rcaRewriteInstrs; rfl
      | cons i rest =>
          unfold rcaRewriteInstrs; rw [List.flatMap_cons]
          have hRest : rcaRewriteInstrs rewrites rest = rest :=
            ih (sizeOf rest) (by simp +arith) rest
              (fun op ⟨j, hj, hJ⟩ => hNone op ⟨j, List.mem_cons_of_mem _ hj, hJ⟩) rfl
          unfold rcaRewriteInstrs at hRest
          rw [hRest]
          have h1 : rcloRewriteInstr rewrites i = [i] := by
            cases i with
            | call t =>
                cases t with
                | declaration _ => unfold rcloRewriteInstr; rfl
                | runtime op =>
                    unfold rcloRewriteInstr
                    have hN := hNone op ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                    simp [← Std.HashMap.get?_eq_getElem?, hN]
            | block l b =>
                unfold rcloRewriteInstr
                rw [ih (sizeOf b) (by simp +arith) b
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl]
            | loop l b =>
                unfold rcloRewriteInstr
                rw [ih (sizeOf b) (by simp +arith) b
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl]
            | ifElse t e =>
                unfold rcloRewriteInstr
                rw [ih (sizeOf t) (by simp +arith) t
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩) rfl,
                  ih (sizeOf e) (by simp +arith) e
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩) rfl]
            | _ => unfold rcloRewriteInstr; rfl
          rw [h1]; rfl

/-- Stage 8 → 9: `.partialApplications`. -/
theorem plan1_step_partialApplications
    (m pm8 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt8 : Plan1State m pm8 8) :
    ∃ pm9,
      rlApplyStep false .partialApplications pm8 = .ok pm9 ∧
      Plan1State m pm9 9 := by
  unfold rlApplyStep rlTransform ResidentClosureAllocation.internalizePartialApplications
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
  obtain ⟨_, _, ⟨allocFn, hAllocIn, hAllocNm, hAllocSig⟩, _, _, _, _⟩ := hSt8.allocatorPresent (by omega)
  have hHasAlloc : pm8.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [← Array.any_toList, List.any_eq_true]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hAllocIn
    have hkLt : m.functions.size + 1 + k < pm8.functions.size := by simp at hk; omega
    exact ⟨pm8.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by have hEq := hAllocNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
  have hMem8 : pm8.memory = some ResidentRuntime.residentMemory := hSt8.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm8.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem8]; decide
  let ops := pm8.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication
  let targetIndices := (pm8.closureDispatch.mapIdx fun index name => (name, index)).foldl
    (init := Std.HashMap.emptyWithCapacity pm8.closureDispatch.size) fun indices entry => indices.insert entry.1 entry.2
  let descriptorIndices := (pm8.closureDescriptors.mapIdx fun index descriptor => (descriptor, index)).foldl
    (init := Std.HashMap.emptyWithCapacity pm8.closureDescriptors.size) fun indices entry => indices.insert entry.1 entry.2
  have hTargetIdx : ∀ nm ∈ pm8.closureDispatch.toList, ∃ idx, idx < pm8.closureDispatch.size ∧ targetIndices.get? nm = some idx := by
    intro nm hnm
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hnm
    have hNd := firstDuplicateIndexed?_none_nodup pm8.closureDispatch (by rw [hSt8.closureDispatchSame]; exact hFacts.closureDispatchNodup)
    let pairs := (pm8.closureDispatch.mapIdx fun index name => (name, index)).toList
    have hC := hashMap_get?_foldl_insert_consistent pairs (Std.HashMap.emptyWithCapacity pm8.closureDispatch.size) (by
      intro p hp q hq hEqK
      obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hq
      simp only [pairs, Array.getElem_toList, Array.getElem_mapIdx] at hEqK ⊢
      have hPairsLen : pairs.length = pm8.closureDispatch.size := by simp [pairs]
      have hIEq := (list_nodup_iff_getElem_inj pm8.closureDispatch.toList).mp hNd i1 i2 (by simp; omega) (by simp; omega) (by simpa using hEqK)
      exact hIEq)
    refine ⟨i, hi, ?_⟩
    dsimp only [targetIndices]; rw [← Array.foldl_toList]
    have hMemP : (nm, i) ∈ pairs := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [pairs]; exact hi, by simp [pairs, hEq]⟩
    exact hC.1 (nm, i) hMemP
  have hDescIdx : ∀ d ∈ pm8.closureDescriptors.toList, ∃ idx, idx < pm8.closureDescriptors.size ∧ descriptorIndices.get? d = some idx := by
    intro d hd
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hd
    have hNd := firstDuplicateIndexed?_none_nodup pm8.closureDescriptors (by rw [hSt8.closureDescriptorsSame]; exact hFacts.closureDescriptorsNodup)
    let pairs := (pm8.closureDescriptors.mapIdx fun index descriptor => (descriptor, index)).toList
    have hC := hashMap_get?_foldl_insert_consistent pairs (Std.HashMap.emptyWithCapacity pm8.closureDescriptors.size) (by
      intro p hp q hq hEqK
      obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hq
      simp only [pairs, Array.getElem_toList, Array.getElem_mapIdx] at hEqK ⊢
      have hPairsLen : pairs.length = pm8.closureDescriptors.size := by simp [pairs]
      exact (list_nodup_iff_getElem_inj pm8.closureDescriptors.toList).mp hNd i1 i2 (by simp; omega) (by simp; omega) (by simpa using hEqK))
    refine ⟨i, hi, ?_⟩
    dsimp only [descriptorIndices]; rw [← Array.foldl_toList]
    have hMemP : (d, i) ∈ pairs := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [pairs]; exact hi, by simp [pairs, hEq]⟩
    exact hC.1 (d, i) hMemP
  -- Characterize `keys := rcaCollectHelperKeys ops`
  let keys := rcaCollectHelperKeys ops
  have hKeysProps : keys.toList.Nodup ∧
      (∀ k ∈ keys.toList, ∃ op ∈ ops.toList, rcaHelperKey? op = some k) ∧
      (∀ op ∈ ops.toList, ∀ k, rcaHelperKey? op = some k → k ∈ keys.toList) := by
    have hGo : ∀ (os : List RuntimeOp) (acc : Array rcaHelperKey) (seen : Std.HashSet rcaHelperKey),
        acc.toList.Nodup →
        (∀ x, seen.contains x = true ↔ x ∈ acc.toList) →
        (∀ k ∈ acc.toList, ∃ op ∈ ops.toList, rcaHelperKey? op = some k) →
        (∀ op ∈ os, op ∈ ops.toList) →
        let res := os.foldl (fun (ks, sn) op => match rcaHelperKey? op with
          | none => (ks, sn) | some key => if sn.contains key then (ks, sn) else (ks.push key, sn.insert key)) (acc, seen)
        res.1.toList.Nodup ∧
        (∀ k ∈ res.1.toList, ∃ op ∈ ops.toList, rcaHelperKey? op = some k) ∧
        (∀ k ∈ acc.toList, k ∈ res.1.toList) ∧
        (∀ op ∈ os, ∀ k, rcaHelperKey? op = some k → k ∈ res.1.toList) := by
      intro os; induction os with
      | nil => intro acc seen hNd _ hSub _; exact ⟨hNd, hSub, fun _ h => h, fun _ h => by cases h⟩
      | cons op tl ih =>
          intro acc seen hNd hSeen hSub hIn
          rw [List.foldl_cons]
          cases hK : rcaHelperKey? op with
          | none =>
              obtain ⟨h1, h2, h3, h4⟩ := ih acc seen hNd hSeen hSub (fun x hx => hIn x (List.mem_cons_of_mem _ hx))
              refine ⟨h1, h2, h3, fun o ho k hk => ?_⟩
              rcases List.mem_cons.mp ho with rfl | hT
              · rw [hK] at hk; cases hk
              · exact h4 o hT k hk
          | some key =>
              by_cases hC : seen.contains key = true
              · simp only [hC, ↓reduceIte]
                obtain ⟨h1, h2, h3, h4⟩ := ih acc seen hNd hSeen hSub (fun x hx => hIn x (List.mem_cons_of_mem _ hx))
                refine ⟨h1, h2, h3, fun o ho k hk => ?_⟩
                rcases List.mem_cons.mp ho with rfl | hT
                · rw [hK] at hk; cases hk; exact h3 key ((hSeen key).mp hC)
                · exact h4 o hT k hk
              · have hCF : seen.contains key = false := Bool.eq_false_iff.mpr hC
                simp only [hCF, Bool.false_eq_true, ↓reduceIte]
                have hNd' : (acc.push key).toList.Nodup := by
                  rw [Array.toList_push, List.nodup_append]
                  refine ⟨hNd, by simp, fun a ha b0 hb0 hEq => ?_⟩
                  simp only [List.mem_singleton] at hb0; subst hb0; subst hEq; exact hC ((hSeen a).mpr ha)
                have hSeen' : ∀ x, (seen.insert key).contains x = true ↔ x ∈ (acc.push key).toList := by
                  intro x; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hSeen x, Array.toList_push, List.mem_append, List.mem_singleton]
                  exact ⟨fun h => h.elim (fun hE => Or.inr hE.symm) Or.inl, fun h => h.elim Or.inr (fun hE => Or.inl hE.symm)⟩
                have hSub' : ∀ k ∈ (acc.push key).toList, ∃ o ∈ ops.toList, rcaHelperKey? o = some k := by
                  intro k hk; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hk
                  rcases hk with hO | rfl
                  · exact hSub k hO
                  · exact ⟨op, hIn op List.mem_cons_self, hK⟩
                obtain ⟨h1, h2, h3, h4⟩ := ih (acc.push key) (seen.insert key) hNd' hSeen' hSub' (fun x hx => hIn x (List.mem_cons_of_mem _ hx))
                refine ⟨h1, h2, fun k hk => h3 k (by rw [Array.toList_push]; exact List.mem_append_left _ hk), fun o ho k hk => ?_⟩
                rcases List.mem_cons.mp ho with rfl | hT
                · rw [hK] at hk; cases hk; exact h3 key (by rw [Array.toList_push]; exact List.mem_append_right _ List.mem_cons_self)
                · exact h4 o hT k hk
    dsimp only [keys, rcaCollectHelperKeys]; rw [← Array.foldl_toList]
    obtain ⟨h1, h2, _, h4⟩ := hGo ops.toList #[] (Std.HashSet.emptyWithCapacity ops.size) (by simp)
      (fun x => by simp [Std.HashSet.contains_emptyWithCapacity]) (fun _ h => by simp at h) (fun _ h => h)
    exact ⟨h1, h2, h4⟩
  -- Sets of imported/defined/exported names never contain family-9 names
  let impDecls := pm8.imports.foldl (init := Std.HashSet.emptyWithCapacity pm8.imports.size)
    fun d imp => match imp.declaration? with | some n => d.insert n | none => d
  let fnNames := pm8.functions.foldl (init := Std.HashSet.emptyWithCapacity (pm8.functions.size + ops.size))
    fun s fn => s.insert fn.name
  let expNames := pm8.exports.foldl (init := Std.HashSet.emptyWithCapacity (pm8.exports.size + ops.size))
    fun s nm => s.insert nm
  have hSetsFresh : ∀ (ord : Nat),
      let nm := ResidentClosureAllocation.partialApplicationName ord
      impDecls.contains nm = false ∧ fnNames.contains nm = false ∧ expNames.contains nm = false := by
    intro ord nm
    have hFr := plan1State_name_fresh hSt8 hVal hSrcZero nm (by rw [coreFamilyOfName_pap ord]; omega)
    refine ⟨?_, ?_, ?_⟩
    · have hGo : ∀ (xs : List Fir.Wasm.Import) (s : Std.HashSet Name),
          (∀ imp ∈ xs, imp.declaration? = none) → s.contains nm = false →
          (xs.foldl (fun acc imp => match imp.declaration? with | some n => acc.insert n | none => acc) s).contains nm = false := by
        intro xs; induction xs with
        | nil => intro _ _ hs; exact hs
        | cons hd tl ih => intro s hA hs; rw [List.foldl_cons, hA hd List.mem_cons_self]; exact ih s (fun y hy => hA y (List.mem_cons_of_mem _ hy)) hs
      dsimp only [impDecls]; rw [← Array.foldl_toList]
      exact hGo _ _ (fun imp hImp => by
        rw [hSt8.importsEq] at hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?])
        Std.HashSet.contains_emptyWithCapacity
    · dsimp only [fnNames]; rw [← Array.foldl_toList]
      have hEq : pm8.functions.toList.foldl (fun s fn => s.insert fn.name) (Std.HashSet.emptyWithCapacity (pm8.functions.size + ops.size)) =
          (pm8.functions.toList.map (·.name)).foldl (fun s n => s.insert n) (Std.HashSet.emptyWithCapacity (pm8.functions.size + ops.size)) := by
        rw [List.foldl_map]
      rw [hEq, hashSet_contains_foldl_insert]
      simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or]
      cases hA : (pm8.functions.toList.map (·.name)).any (· == nm) with
      | false => rfl
      | true =>
          obtain ⟨x, hx, hEqX⟩ := List.any_eq_true.mp hA
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
          have hT : pm8.functions.any (·.name == nm) = true := by rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, hEqX⟩
          rw [hT] at hFr; cases hFr.2.1
    · dsimp only [expNames]; rw [← Array.foldl_toList, hashSet_contains_foldl_insert]
      simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or]
      cases hA : pm8.exports.toList.any (· == nm) with
      | false => rfl
      | true =>
          obtain ⟨x, hx, hEqX⟩ := List.any_eq_true.mp hA
          have hIn : nm ∈ pm8.exports.toList := beq_iff_eq.mp hEqX ▸ hx
          have hT : pm8.exports.contains nm = true := (array_contains_iff_mem pm8.exports nm).mpr hIn
          rw [hT] at hFr; cases hFr.2.2
  -- Build bindings via `keys.mapIdxM`
  have hBuildKey : ∀ (ord : Nat) (key : rcaHelperKey), key ∈ keys.toList →
      ∃ fn : Function,
        ResidentClosureAllocation.partialApplicationFunction descriptorIndices ord (rcaHKFields key) (rcaHKResult key) = .ok fn ∧
        fn.name = ResidentClosureAllocation.partialApplicationName ord ∧
        fn.signature = { params := rcaHKFields key ++ #[.uint32, .uint32], results := #[rcaHKResult key] } ∧
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧
        (∀ i ∈ fn.body, NoRuntimeOpInstr i) := by
    intro ord key hKIn
    obtain ⟨op, hOpIn, hKeyEq⟩ := hKeysProps.2.1 key hKIn
    simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
    have hInM := plan1State_rtOpsSub_of_ne_inc hSt8 op hOpIn.1
      (by intro hEq; subst hEq; simp [ResidentClosureAllocation.isPartialApplication] at hOpIn)
    have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
    cases op with
    | partialApply tgt arity fixed fields res =>
        simp only [rcaHelperKey?, Option.some.injEq] at hKeyEq; subst hKeyEq
        obtain ⟨hResObj, _, hFixLt, hAllocLt⟩ := hC
        have hDIn : fields ∈ pm8.closureDescriptors.toList := by
          rw [hSt8.closureDescriptorsSame]; exact (hFacts.rtOpsClosures _ hInM).2 fields rfl
        obtain ⟨dIdx, hDLt, hDGet⟩ := hDescIdx fields hDIn
        have hDLt32 : dIdx < UInt32.size := by have := hCore.2.2.1; rw [← hSt8.closureDescriptorsSame] at this; omega
        have hCapOk : ∃ stores, ResidentClosureAllocation.captureStores fields = .ok stores ∧
            NoCacheGlobalAccessInInstrs m.cacheGlobalCount stores ∧ ∀ i ∈ stores, NoRuntimeOpInstr i := by
          rw [ResidentClosureAllocation.captureStores_eq]
          obtain ⟨ss, hML, _, hMIdx⟩ := list_mapM_ok_of_forall (fun p : AbiKind × Nat => ResidentClosureAllocation.captureStore p.1 p.2)
            (fun p s => NoCacheGlobalAccessInInstrs m.cacheGlobalCount s ∧ ∀ i ∈ s, NoRuntimeOpInstr i)
            fields.toList.zipIdx (fun p _ => by
              rcases p with ⟨k, i⟩
              refine ⟨_, ResidentClosureAllocation.captureStore_eq k i, ?_, ?_⟩
              · cases hVT : k.valueType <;> simp only [hVT, NoCacheGlobalAccessInInstrs, and_self]
              · intro x hx; cases hVT : k.valueType <;>
                  (simp only [hVT, List.mem_cons, List.not_mem_nil, or_false] at hx;
                   rcases hx with rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)))
          refine ⟨ss.flatten, by simp [hML, Bind.bind, Except.bind, pure, Except.pure], ?_, ?_⟩
          · rw [List.flatten_eq_flatMap]
            refine noCacheGlobal_flatMap m.cacheGlobalCount id ss fun s hs => ?_
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
            exact (hMIdx i (by omega) hi).1
          · rw [List.flatten_eq_flatMap]
            refine noRuntimeOp_flatMap id ss fun s hs => ?_
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
            exact (hMIdx i (by omega) hi).2
        obtain ⟨stores, hStores, hStNoC, hStNoRt⟩ := hCapOk
        have hFn := ResidentClosureAllocation.partialApplicationFunction_eq_ok descriptorIndices ord fields res dIdx stores
          hResObj (by rw [← Std.HashMap.get?_eq_getElem?]; exact hDGet) hDLt32 hFixLt hAllocLt hStores
        refine ⟨_, hFn, rfl, ?_, ?_, ?_⟩
        · simp only [Function.signature, Array.map_append]
          congr 1
          have hMapIdx : (fields.mapIdx fun index kind => (ResidentClosureAllocation.captureId index, kind)).map Prod.snd = fields := by
            apply Array.ext (by simp)
            intro i h1 h2; simp
          dsimp only [rcaHKFields]; simp [hMapIdx]
        · have hPre : NoCacheGlobalAccessInInstrs m.cacheGlobalCount
              [.i32Const .uint32 (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes),
               .call (.declaration ResidentAllocator.allocateName), .localSet ResidentClosureAllocation.addressLocal] := by
            simp only [NoCacheGlobalAccessInInstrs, and_self]
          have hZero : NoCacheGlobalAccessInInstrs m.cacheGlobalCount (ResidentClosureAllocation.zeroUnwrittenBytes fields) := by
            rw [ResidentClosureAllocation.zeroUnwrittenBytes_eq]
            refine noCacheGlobal_flatMap _ _ _ fun p _ => ?_
            rcases p with ⟨k, idx⟩
            cases hVT : k.valueType <;> simp [hVT, NoCacheGlobalAccessInInstrs]
          have hHdr : NoCacheGlobalAccessInInstrs m.cacheGlobalCount
              (ResidentClosureAllocation.headerStores (UInt32.ofNat fields.size) (UInt32.ofNat dIdx)
                (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes)) := by
            rw [ResidentClosureAllocation.headerStores_eq]; simp only [NoCacheGlobalAccessInInstrs, and_self]
          have hResT : NoCacheGlobalAccessInInstrs m.cacheGlobalCount (ResidentClosureAllocation.typedAddressResult res) := by
            rw [ResidentClosureAllocation.typedAddressResult_eq]; simp only [NoCacheGlobalAccessInInstrs, and_self]
          exact noCacheGlobal_append _ _ _ (noCacheGlobal_append _ _ _ (noCacheGlobal_append _ _ _ (noCacheGlobal_append _ _ _ hPre hZero) hHdr) hStNoC) hResT
        · have hPre : ∀ i ∈ [.i32Const .uint32 (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes),
              .call (.declaration ResidentAllocator.allocateName), .localSet ResidentClosureAllocation.addressLocal], NoRuntimeOpInstr i := by
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
          have hZero : ∀ i ∈ ResidentClosureAllocation.zeroUnwrittenBytes fields, NoRuntimeOpInstr i := by
            rw [ResidentClosureAllocation.zeroUnwrittenBytes_eq]
            refine noRuntimeOp_flatMap _ _ fun p _ i hi => ?_
            rcases p with ⟨k, idx⟩
            cases hVT : k.valueType with
            | i32 => simp only [hVT, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
            | i64 => simp only [hVT] at hi; cases hi
            | f32 => simp only [hVT, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
            | f64 => simp only [hVT] at hi; cases hi
          have hHdr : ∀ i ∈ ResidentClosureAllocation.headerStores (UInt32.ofNat fields.size) (UInt32.ofNat dIdx) (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes), NoRuntimeOpInstr i := by
            rw [ResidentClosureAllocation.headerStores_eq]
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
          have hResT : ∀ i ∈ ResidentClosureAllocation.typedAddressResult res, NoRuntimeOpInstr i := by
            rw [ResidentClosureAllocation.typedAddressResult_eq]
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
          exact noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ hPre hZero) hHdr) hStNoRt) hResT
    | _ => simp [ResidentClosureAllocation.isPartialApplication] at hOpIn
  -- Evaluate `keys.mapIdxM`
  let keyStep : Nat → rcaHelperKey → Except ResidentClosureAllocation.LinkError rcaBinding := fun ordinal key => do
    let name := ResidentClosureAllocation.partialApplicationName ordinal
    if impDecls.contains name || fnNames.contains name || expNames.contains name then
      throw (.reservedDeclaration name)
    let function ← ResidentClosureAllocation.partialApplicationFunction descriptorIndices ordinal (rcaHKFields key) (rcaHKResult key)
    return rcaBindingMk key name function
  have hMapIdxM : ∃ bindings : Array rcaBinding,
      keys.mapIdxM keyStep = .ok bindings ∧
      bindings.size = keys.size ∧
      ∀ (i : Nat) (h1 : i < keys.size) (h2 : i < bindings.size),
        match bindings[i] with
        | rcaBindingMk k nm fn =>
            k = keys[i] ∧ nm = ResidentClosureAllocation.partialApplicationName i ∧
            ResidentClosureAllocation.partialApplicationFunction descriptorIndices i (rcaHKFields keys[i]) (rcaHKResult keys[i]) = .ok fn ∧
            fn.name = nm ∧ fn.signature = { params := rcaHKFields keys[i] ++ #[.uint32, .uint32], results := #[rcaHKResult keys[i]] } ∧
            NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ x ∈ fn.body, NoRuntimeOpInstr x := by
    have hRec : ∀ (rem n : Nat) (hn : rem + n = keys.size) (acc : Array rcaBinding),
        acc.size = n →
        (∀ (i : Nat) (h1 : i < n) (h2 : i < acc.size),
          match acc[i] with
          | rcaBindingMk k nm fn =>
              k = keys[i]'(by omega) ∧ nm = ResidentClosureAllocation.partialApplicationName i ∧
              ResidentClosureAllocation.partialApplicationFunction descriptorIndices i (rcaHKFields (keys[i]'(by omega))) (rcaHKResult (keys[i]'(by omega))) = .ok fn ∧
              fn.name = nm ∧ fn.signature = { params := rcaHKFields (keys[i]'(by omega)) ++ #[.uint32, .uint32], results := #[rcaHKResult (keys[i]'(by omega))] } ∧
              NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ x ∈ fn.body, NoRuntimeOpInstr x) →
        ∃ res : Array rcaBinding,
          Array.mapFinIdxM.map keys (fun i a _ => keyStep i a) rem n hn acc = Except.ok res ∧
          res.size = keys.size ∧
          ∀ (i : Nat) (h1 : i < keys.size) (h2 : i < res.size),
            match res[i] with
            | rcaBindingMk k nm fn =>
                k = keys[i] ∧ nm = ResidentClosureAllocation.partialApplicationName i ∧
                ResidentClosureAllocation.partialApplicationFunction descriptorIndices i (rcaHKFields keys[i]) (rcaHKResult keys[i]) = .ok fn ∧
                fn.name = nm ∧ fn.signature = { params := rcaHKFields keys[i] ++ #[.uint32, .uint32], results := #[rcaHKResult keys[i]] } ∧
                NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ x ∈ fn.body, NoRuntimeOpInstr x := by
      intro rem; induction rem with
      | zero =>
          intro n hn acc hSz hAcc
          have hNEq : n = keys.size := by omega
          subst hNEq; exact ⟨acc, rfl, hSz, hAcc⟩
      | succ r ih =>
          intro n hn acc hSz hAcc
          have hnLt : n < keys.size := by omega
          obtain ⟨fn, hFn, hFNm, hFSig, hNoC, hNoRt⟩ := hBuildKey n keys[n] (Array.getElem_mem_toList hnLt)
          have ⟨hF1, hF2, hF3⟩ := hSetsFresh n
          have hStepN : keyStep n keys[n] = .ok (rcaBindingMk keys[n] (ResidentClosureAllocation.partialApplicationName n) fn) := by
            dsimp only [keyStep]; rw [hF1, hF2, hF3]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure]
          rw [Array.mapFinIdxM.map.eq_def]; dsimp only
          rw [hStepN]; simp only [Bind.bind, Except.bind]
          exact ih (n + 1) (by omega) (acc.push (rcaBindingMk keys[n] (ResidentClosureAllocation.partialApplicationName n) fn))
            (by simp [hSz]) (fun i h1 h2 => by
              by_cases hLt : i < n
              · rw [Array.getElem_push_lt (by omega)]; exact hAcc i hLt (by omega)
              · have hEq : i = n := by omega
                subst hEq; subst hSz
                rw [Array.getElem_push_eq]
                exact ⟨rfl, rfl, hFn, hFNm, hFSig, hNoC, hNoRt⟩)
    unfold Array.mapIdxM Array.mapFinIdxM
    exact hRec keys.size 0 (Nat.add_zero _) (Array.emptyWithCapacity keys.size) (by simp) (fun i h1 _ => by omega)
  obtain ⟨bindings, hMapIdxOk, hBsSz, hBIdx⟩ := hMapIdxM
  let helperNames := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rcaBindingMk k _ _ => k) (match b with | rcaBindingMk _ nm _ => nm)
  have hHelperNames : ∀ (i : Nat) (h1 : i < keys.size) (h2 : i < bindings.size),
      helperNames.get? keys[i] = some (ResidentClosureAllocation.partialApplicationName i) := by
    let pairs := bindings.toList.map fun b => match b with | rcaBindingMk k nm _ => (k, nm)
    have hFoldEq : helperNames = pairs.foldl (fun acc p => acc.insert p.1 p.2) (Std.HashMap.emptyWithCapacity bindings.size) := by
      dsimp only [helperNames, pairs]; rw [← Array.foldl_toList, List.foldl_map]
    rw [hFoldEq]
    have hC := hashMap_get?_foldl_insert_consistent pairs (Std.HashMap.emptyWithCapacity bindings.size) (by
      intro p hp q hq hEqK
      obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hp
      obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hb1
      obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hb2
      have hP1 := hBIdx i1 (by rw [← hBsSz]; simpa using hi1) hi1
      have hP2 := hBIdx i2 (by rw [← hBsSz]; simpa using hi2) hi2
      rcases h1 : bindings[i1] with ⟨k1, n1, f1⟩; rcases h2 : bindings[i2] with ⟨k2, n2, f2⟩
      simp only [Array.getElem_toList, h1, h2] at hP1 hP2 hEqK ⊢
      rw [hP1.1, hP2.1] at hEqK
      have hIEq := (list_nodup_iff_getElem_inj keys.toList).mp hKeysProps.1 i1 i2
        (by rw [Array.length_toList, ← hBsSz]; simpa using hi1)
        (by rw [Array.length_toList, ← hBsSz]; simpa using hi2) (by simpa using hEqK)
      subst hIEq; rw [hP1.2.1, hP2.2.1])
    intro i h1 h2
    have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨k, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
    rw [← hP.1, ← hP.2.1]
    exact hC.1 (k, n) (List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩)
  -- Evaluate `rewrites ← ops.foldlM ...`
  let rewStep : Std.HashMap RuntimeOp rcaRewriteBinding → RuntimeOp → Except ResidentClosureAllocation.LinkError (Std.HashMap RuntimeOp rcaRewriteBinding) :=
    fun rewrites operation => do
      let .partialApply targetName arity _fixed _fields _result := operation | throw .unsupportedOperation
      unless operation.abiWellFormed do throw .unsupportedOperation
      let some targetIndex := targetIndices.get? targetName | throw (.missingClosureTarget targetName)
      let some key := rcaHelperKey? operation | throw .unsupportedOperation
      let some name := helperNames.get? key | throw .unsupportedOperation
      let targetId ← rcaCheckedWord "closure target id" targetIndex
      let arity ← rcaCheckedWord "closure arity" arity
      return rewrites.insert operation (rcaRewriteBindingMk name targetId arity)
  have hRewOk : ∃ rewrites : Std.HashMap RuntimeOp rcaRewriteBinding,
      ops.foldlM rewStep (Std.HashMap.emptyWithCapacity ops.size) = .ok rewrites ∧
      (∀ op ∈ ops.toList, ∃ (ord : Nat) (hOrd : ord < keys.size) (tid ar : UInt32),
        rcaHelperKey? op = some keys[ord] ∧
        rewrites.get? op = some (rcaRewriteBindingMk (ResidentClosureAllocation.partialApplicationName ord) tid ar)) ∧
      (∀ op, op ∉ ops.toList → rewrites.get? op = none) := by
    rw [← Array.foldlM_toList]
    have hGo : ∀ (os : List RuntimeOp) (acc : Std.HashMap RuntimeOp rcaRewriteBinding),
        (∀ op ∈ os, op ∈ ops.toList) →
        (∀ op, op ∉ ops.toList → acc.get? op = none) →
        (∀ op b, acc.get? op = some b → op ∈ ops.toList ∧ ∃ (ord : Nat) (hOrd : ord < keys.size) (tid ar : UInt32),
          rcaHelperKey? op = some keys[ord] ∧ b = rcaRewriteBindingMk (ResidentClosureAllocation.partialApplicationName ord) tid ar) →
        ∃ res : Std.HashMap RuntimeOp rcaRewriteBinding,
          os.foldlM rewStep acc = .ok res ∧
          (∀ op, op ∉ ops.toList → res.get? op = none) ∧
          (∀ op b, acc.get? op = some b → ∃ b', res.get? op = some b') ∧
          (∀ op ∈ os, ∃ (ord : Nat) (hOrd : ord < keys.size) (tid ar : UInt32),
            rcaHelperKey? op = some keys[ord] ∧
            res.get? op = some (rcaRewriteBindingMk (ResidentClosureAllocation.partialApplicationName ord) tid ar)) ∧
          (∀ op b, res.get? op = some b → op ∈ ops.toList ∧ ∃ (ord : Nat) (hOrd : ord < keys.size) (tid ar : UInt32),
            rcaHelperKey? op = some keys[ord] ∧ b = rcaRewriteBindingMk (ResidentClosureAllocation.partialApplicationName ord) tid ar) := by
      intro os; induction os with
      | nil => intro acc _ hN hAcc; exact ⟨acc, rfl, hN, (fun _ _ h => ⟨_, h⟩), (fun _ h => by cases h), hAcc⟩
      | cons op tl ih =>
          intro acc hIn hN hAcc
          have hOpIn : op ∈ ops.toList := hIn op List.mem_cons_self
          have hOpInF := hOpIn; simp only [ops, Array.toList_filter, List.mem_filter] at hOpInF
          have hInM := plan1State_rtOpsSub_of_ne_inc hSt8 op hOpInF.1
            (by intro hEq; subst hEq; simp [ResidentClosureAllocation.isPartialApplication] at hOpInF)
          have hWf := abiWellFormed_of_validateOperations m.runtimeOperations.toList 0 hFacts.rtOpsValid op hInM
          have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
          cases op with
          | partialApply tgt arity fixed fields res =>
              obtain ⟨_, hArLt, _, _⟩ := hC
              have hTgtIn : tgt ∈ pm8.closureDispatch.toList := by
                rw [hSt8.closureDispatchSame]; exact (hFacts.rtOpsClosures _ hInM).1 tgt rfl
              obtain ⟨tIdx, hTLt, hTGet⟩ := hTargetIdx tgt hTgtIn
              have hTLt32 : tIdx < UInt32.size := by have := hCore.2.1; rw [← hSt8.closureDispatchSame] at this; omega
              have hKIn := hKeysProps.2.2 _ hOpIn (rcaHelperKeyMk fields res) rfl
              obtain ⟨ord, hOrd, hKEq⟩ := List.mem_iff_getElem.mp hKIn
              have hHGet : helperNames.get? (rcaHelperKeyMk fields res) = some (ResidentClosureAllocation.partialApplicationName ord) := by
                rw [← hKEq]; exact hHelperNames ord hOrd (by rw [hBsSz]; exact hOrd)
              have hWT : rcaCheckedWord "closure target id" tIdx = .ok (UInt32.ofNat tIdx) := by unfold rcaCheckedWord; simp only [hTLt32, ↓reduceIte]; rfl
              have hWA : rcaCheckedWord "closure arity" arity = .ok (UInt32.ofNat arity) := by unfold rcaCheckedWord; simp only [hArLt, ↓reduceIte]; rfl
              let rb := rcaRewriteBindingMk (ResidentClosureAllocation.partialApplicationName ord) (UInt32.ofNat tIdx) (UInt32.ofNat arity)
              have hStepOp : rewStep acc (.partialApply tgt arity fixed fields res) = .ok (acc.insert (.partialApply tgt arity fixed fields res) rb) := by
                dsimp only [rewStep]; rw [hWf, hTGet]
                simp only [rcaHelperKey?, hHGet, hWT, hWA, rb, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
              rw [List.foldlM_cons, hStepOp]; simp only [Bind.bind, Except.bind]
              have hN' : ∀ x, x ∉ ops.toList → (acc.insert (.partialApply tgt arity fixed fields res) rb).get? x = none := by
                intro x hx; rw [Std.HashMap.get?_insert]
                have hNe : (RuntimeOp.partialApply tgt arity fixed fields res == x) = false := by
                  cases hb : (RuntimeOp.partialApply tgt arity fixed fields res == x); rfl; exact absurd (beq_iff_eq.mp hb ▸ hOpIn) hx
                simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hN x hx
              have hAcc' : ∀ x b, (acc.insert (.partialApply tgt arity fixed fields res) rb).get? x = some b →
                  x ∈ ops.toList ∧ ∃ (ord0 : Nat) (hOrd0 : ord0 < keys.size) (tid ar : UInt32),
                    rcaHelperKey? x = some keys[ord0] ∧ b = rcaRewriteBindingMk (ResidentClosureAllocation.partialApplicationName ord0) tid ar := by
                intro x b hG; rw [Std.HashMap.get?_insert] at hG
                by_cases hE : (RuntimeOp.partialApply tgt arity fixed fields res == x) = true
                · simp only [hE, ↓reduceIte, Option.some.injEq] at hG
                  have hXEq := beq_iff_eq.mp hE; subst hXEq; subst hG
                  exact ⟨hOpIn, ord, hOrd, UInt32.ofNat tIdx, UInt32.ofNat arity, by unfold rcaHelperKey?; exact congrArg some hKEq.symm, rfl⟩
                · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hG; exact hAcc x b hG
              obtain ⟨resMap, hRes, hRN, hRAcc, hROs, hRSpec⟩ := ih (acc.insert _ rb) (fun x hx => hIn x (List.mem_cons_of_mem _ hx)) hN' hAcc'
              refine ⟨resMap, hRes, hRN, fun x b hG => ?_, fun x hx => ?_, hRSpec⟩
              · by_cases hE : (RuntimeOp.partialApply tgt arity fixed fields res == x) = true
                · have hXEq := beq_iff_eq.mp hE; subst hXEq
                  exact hRAcc _ rb (by rw [Std.HashMap.get?_insert]; simp only [beq_self_eq_true, ↓reduceIte])
                · have hEF : (RuntimeOp.partialApply tgt arity fixed fields res == x) = false := Bool.eq_false_iff.mpr hE
                  exact hRAcc x b (by rw [Std.HashMap.get?_insert]; simp only [hEF, Bool.false_eq_true, ↓reduceIte]; exact hG)
              · rcases List.mem_cons.mp hx with rfl | hTl
                · obtain ⟨b', hb'⟩ := hRAcc (RuntimeOp.partialApply tgt arity fixed fields res) rb
                    (by rw [Std.HashMap.get?_insert]; simp only [beq_self_eq_true, ↓reduceIte])
                  obtain ⟨_, ord0, hOrd0, tid, ar, hK0, rfl⟩ := hRSpec _ b' hb'
                  exact ⟨ord0, hOrd0, tid, ar, hK0, hb'⟩
                · exact hROs x hTl
          | _ => simp [ResidentClosureAllocation.isPartialApplication] at hOpInF
    obtain ⟨resMap, hRes, hRN, _, hROs, _⟩ := hGo ops.toList (Std.HashMap.emptyWithCapacity ops.size) (fun _ h => h)
      (fun _ _ => by simp) (fun _ _ h => by simp at h)
    exact ⟨resMap, hRes, hROs, hRN⟩
  obtain ⟨rewrites, hRewFold, hRewSome, hRewNone⟩ := hRewOk
  let added := bindings.map fun b => match b with | rcaBindingMk _ _ fn => fn
  let addedNames := bindings.map fun b => match b with | rcaBindingMk _ nm _ => nm
  let baseFns := pm8.functions.map fun fn => { fn with body := rcaRewriteInstrs rewrites fn.body }
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨k, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.2.2
  have hRtEq : Fir.Wasm.updateRuntimeOps pm8.runtimeOperations ops added =
      pm8.runtimeOperations.filter (fun op => !ResidentClosureAllocation.isPartialApplication op) := by
    rw [updateRuntimeOps_of_noRuntimeOp pm8.runtimeOperations ops added (fun af haf => (hAddNoRt af haf).2)]
    apply Array.toList_inj.mp; rw [Array.toList_filter, Array.toList_filter]
    have hGo : ∀ (l : List RuntimeOp), (∀ op ∈ l, op ∈ pm8.runtimeOperations.toList) →
        l.filter (fun op => !ops.contains op) = l.filter (fun op => !ResidentClosureAllocation.isPartialApplication op) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons op tl ih =>
          intro hIn
          have hOpIn : op ∈ pm8.runtimeOperations.toList := hIn op List.mem_cons_self
          have hEqB : (!ops.contains op) = (!ResidentClosureAllocation.isPartialApplication op) := by
            cases hP : ResidentClosureAllocation.isPartialApplication op with
            | true =>
                have hC : ops.contains op = true := (array_contains_iff_mem ops op).mpr (by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hOpIn, hP⟩)
                simp only [hC]
            | false =>
                have hNot : ops.contains op = false := by
                  cases hC : ops.contains op; rfl
                  have hM := (array_contains_iff_mem ops op).mp hC; simp only [ops, Array.toList_filter, List.mem_filter, hP] at hM; cases hM.2
                simp only [hNot]
          simp only [List.filter_cons, hEqB]
          rw [ih (fun y hy => hIn y (List.mem_cons_of_mem _ hy))]
    exact hGo pm8.runtimeOperations.toList (fun _ h => h)
  have hExtEmp : pm8.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt8.importsEq]; exact runtimeImports_filter_none _
  have hNewFnsId : ∀ (i : Nat) (hi : i < pm8.functions.size), m.functions.size + 1 ≤ i →
      rcaRewriteInstrs rewrites pm8.functions[i].body = pm8.functions[i].body := by
    intro i hi hGe
    apply rcaRewriteInstrs_id_of_none rewrites
    intro op hHas
    have hInExt : pm8.functions[i] ∈ (pm8.functions.extract (m.functions.size + 1) pm8.functions.size).toList := by
      rw [Array.mem_toList_iff, Array.mem_iff_getElem]
      exact ⟨i - (m.functions.size + 1), by simp; omega, by simp [Array.getElem_extract]; congr 1; omega⟩
    have hIncEq := ((hSt8.newFnsMeta _ hInExt).2.2.2 op hHas).1
    subst hIncEq
    exact hRewNone (.inc 1 true) (by simp [ops, Array.toList_filter, ResidentClosureAllocation.isPartialApplication])
  have hAddNd : (added.map (·.name)).toList.Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < keys.size := by simp [added] at hi; omega
    have h2 : j < keys.size := by simp [added] at hj; omega
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    simp only [added, Array.toList_map, List.getElem_map, Array.getElem_toList] at hEq
    rcases hiB : bindings[i]'(by omega) with ⟨ki, ni, fi⟩; rcases hjB : bindings[j]'(by omega) with ⟨kj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.2.2.1, hPj.2.2.2.1, hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_alloc_closure_" i j hEq
  have hExpNd9 : firstDuplicateIndexed? (pm8.exports ++ addedNames) = none := by
    apply firstDuplicateIndexed?_none_of_nodup_poly
    rw [Array.toList_append, List.nodup_append]
    refine ⟨firstDuplicateIndexed?_none_nodup _ hSt8.exportsOk.1, ?_, fun a ha b hb hEq => ?_⟩
    · have hEqN : addedNames.toList = (added.map (·.name)).toList := by
        rw [Array.toList_map, Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨k, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1.symm
      rw [hEqN]; exact hAddNd
    · subst hEq
      rw [Array.toList_map] at hb; obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb0
      have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨k, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ha ⊢
      have hLe := plan1State_exp_coreFamily_le hSt8 hVal hSrcZero n ha
      rw [hP.2.1, coreFamilyOfName_pap i] at hLe; omega
  let rt9 := pm8.runtimeOperations.filter (fun op => !ResidentClosureAllocation.isPartialApplication op)
  let pm9 : Fir.Wasm.Module := {
    pm8 with
    imports := rt9.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := pm8.exports ++ addedNames
    runtimeOperations := rt9 }
  have hExt9 : pm9.functions.extract (m.functions.size + 1) pm9.functions.size =
      pm8.functions.extract (m.functions.size + 1) pm8.functions.size ++ added := by
    apply Array.ext (by simp [pm9, baseFns]; have := hSt8.prefixSizeLe; omega)
    intro i h1 h2; simp only [pm9, Array.getElem_extract]
    by_cases hLt : i < (pm8.functions.extract (m.functions.size + 1) pm8.functions.size).size
    · have hiLt : m.functions.size + 1 + i < pm8.functions.size := by simp only [Array.size_extract] at hLt; have := hSt8.prefixSizeLe; omega
      rw [Array.getElem_append_left hLt, Array.getElem_extract,
        Array.getElem_append_left (by simp [baseFns]; exact hiLt)]
      simp only [baseFns, Array.getElem_map, hNewFnsId _ hiLt (by omega)]
    · have hGe : (pm8.functions.extract (m.functions.size + 1) pm8.functions.size).size ≤ i := Nat.le_of_not_lt hLt
      rw [Array.getElem_append_right hGe,
        Array.getElem_append_right (by simp only [baseFns, Array.size_map, Array.size_extract] at hGe ⊢; have := hSt8.prefixSizeLe; omega)]
      congr 1; simp only [baseFns, Array.size_map, Array.size_extract]; have := hSt8.prefixSizeLe; omega
  refine ⟨pm9, ?_, ?_⟩
  · rw [hHasAlloc, hMemEq]; simp only [↓reduceIte]
    have hMapIdxPoly : ∀ (f : Nat → rcaHelperKey → Except ResidentClosureAllocation.LinkError rcaBinding),
        (∀ i k, f i k = keyStep i k) → keys.mapIdxM f = .ok bindings := fun f hf => by
      rw [show f = keyStep from funext fun i => funext fun k => hf i k]; exact hMapIdxOk
    rw [hMapIdxPoly _ (fun i k => by rcases k with ⟨fs, r⟩; rfl)]
    simp only [Bind.bind, Except.bind]
    have hHNamesPoly : ∀ (g : Std.HashMap rcaHelperKey Name → rcaBinding → Std.HashMap rcaHelperKey Name),
        (∀ acc k n f, g acc (rcaBindingMk k n f) = acc.insert k n) →
        bindings.foldl g (Std.HashMap.emptyWithCapacity bindings.size) = helperNames := fun g hg => by
      dsimp only [helperNames]; congr 1; funext acc b; rcases b with ⟨k, n, f⟩; exact hg acc k n f
    rw [hHNamesPoly _ (fun _ _ _ _ => rfl)]
    have hRewPoly : ∀ (g : Std.HashMap RuntimeOp rcaRewriteBinding → RuntimeOp → Except ResidentClosureAllocation.LinkError (Std.HashMap RuntimeOp rcaRewriteBinding)),
        (∀ acc op, g acc op = rewStep acc op) →
        ops.foldlM g (Std.HashMap.emptyWithCapacity ops.size) = .ok rewrites := fun g hg => by
      rw [show g = rewStep from funext fun acc => funext fun op => hg acc op]; exact hRewFold
    rw [hRewPoly _ (fun acc op => by cases op <;> rfl)]
    simp only [Bind.bind, Except.bind]
    have hAddFnsPoly : ∀ (g : rcaBinding → Function),
        (∀ k n f, g (rcaBindingMk k n f) = f) → bindings.map g = added := fun g hg => by
      apply Array.ext (by simp [added]); intro i h1 h2
      have h1' : i < bindings.size := by simpa using h1
      simp only [added, Array.getElem_map]; rcases bindings[i]'h1' with ⟨k, n, f⟩; exact hg k n f
    have hAddNmsPoly : ∀ (g : rcaBinding → Name),
        (∀ k n f, g (rcaBindingMk k n f) = n) → bindings.map g = addedNames := fun g hg => by
      apply Array.ext (by simp [addedNames]); intro i h1 h2
      have h1' : i < bindings.size := by simpa using h1
      simp only [addedNames, Array.getElem_map]; rcases bindings[i]'h1' with ⟨k, n, f⟩; exact hg k n f
    rw [hAddFnsPoly _ (fun _ _ _ => rfl), hAddNmsPoly _ (fun _ _ _ => rfl), hRtEq, hExtEmp, Array.append_empty]
  · have hRt9Eq : pm9.runtimeOperations = plan1RtOps m 9 := by
      simp only [pm9, rt9, hSt8.rtOpsEq]
      exact plan1RtOps_filter_eq m (fun op => !ResidentClosureAllocation.isPartialApplication op)
        (by omega) (fun h => by omega)
        (fun op _ => by simp only [plan1Keep]; cases h1 : (op != .getTag) <;> cases h2 : (op != .isShared) <;>
          cases h3 : (!ResidentRuntime.supportsReadProjection op) <;> cases h4 : (!ResidentRuntime.supportsClosureProjection op) <;>
          cases h5 : (!ResidentRuntime.isClosureMatch op) <;> cases h6 : (!ResidentConstructor.isConstructor op) <;>
          cases h7 : (!ResidentLiteral.isNaturalLiteral op) <;> cases h8 : (!ResidentClosureAllocation.isPartialApplication op) <;> simp)
        (fun _ _ => by decide) (fun _ h => by omega)
    have hNewFnsNd9 : ((pm9.functions.extract (m.functions.size + 1) pm9.functions.size).map (·.name)).toList.Nodup := by
      rw [hExt9, Array.map_append, Array.toList_append, List.nodup_append]
      refine ⟨hSt8.newFnsNodup, hAddNd, fun a ha b hb hEq => ?_⟩
      subst hEq
      rw [Array.toList_map] at ha hb
      obtain ⟨f1, hf1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨f2, hf2, hEqN⟩ := List.mem_map.mp hb
      have hLe := (hSt8.newFnsMeta f1 hf1).2.1
      rw [Array.toList_map] at hf2; obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hf2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb0
      have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨k, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hEqN ⊢
      rw [← hEqN, hP.2.2.2.1, hP.2.1, coreFamilyOfName_pap i] at hLe; omega
    have hProbeBlk : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size) (hP8 : m.functions.size < pm8.functions.size)
        (h2 : idx < pm8.functions[m.functions.size].body.length),
        let bd8 := match pm8.functions[m.functions.size].body[idx] with | .block _ b => b | _ => []
        ∃ bd9, (rcaRewriteInstrs rewrites pm8.functions[m.functions.size].body)[idx]? =
            some (.block (rlRewriteProbeLabel idx) bd9) ∧
          (ResidentClosureAllocation.isPartialApplication m.runtimeOperations[idx] = false →
            pm8.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) bd9) ∧
          (ResidentClosureAllocation.isPartialApplication m.runtimeOperations[idx] = true →
            m.runtimeOperations[idx] ∈ ops.toList →
            ∃ (ord : Nat) (hOrd : ord < keys.size) (tid ar : UInt32),
              rcaHelperKey? m.runtimeOperations[idx] = some keys[ord] ∧
              bd9 = [.i32Const .uint32 tid, .i32Const .uint32 ar, .call (.declaration (ResidentClosureAllocation.partialApplicationName ord))]) := by
      intro idx h1 hP8 h2
      obtain ⟨hP8', _, hPLen8, hPIdx8⟩ := hSt8.probeKept
      have hAtIdx : ∀ (l : List Instruction) (k : Nat) (hk : k < l.length) (lab : FVarId) (bd : List Instruction),
          (∀ i ∈ l, ∃ lab0 b0, i = .block lab0 b0) → l[k] = .block lab bd →
          (rcaRewriteInstrs rewrites l)[k]? = some (.block lab (rcaRewriteInstrs rewrites bd)) := by
        intro l; induction l with
        | nil => intro _ hk; simp at hk
        | cons hd tl ih =>
            intro k hk lab bd hA hEq
            obtain ⟨lab0, b0, rfl⟩ := hA hd List.mem_cons_self
            unfold rcaRewriteInstrs; rw [List.flatMap_cons]
            have hTail : List.flatMap (rcloRewriteInstr rewrites) tl = rcaRewriteInstrs rewrites tl := by unfold rcaRewriteInstrs; rfl
            rw [hTail]; unfold rcloRewriteInstr; simp only [List.singleton_append]
            cases k with
            | zero =>
                simp only [List.getElem_cons_zero] at hEq; injection hEq with hL hB; subst hL; subst hB
                simp only [List.getElem?_cons_zero]; unfold rcaRewriteInstrs; rfl
            | succ k' =>
                simp only [List.getElem?_cons_succ]
                have hIH := ih k' (by simpa using hk) lab bd (fun y hy => hA y (List.mem_cons_of_mem _ hy)) hEq
                simpa only [rcaRewriteInstrs] using hIH
      obtain ⟨bd, hBlk, _, _, hOpIn, hDisj⟩ := hPIdx8 idx h1 h2
      have hAt := hAtIdx pm8.functions[m.functions.size].body idx h2 (rlRewriteProbeLabel idx) bd
        (fun i hi => by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi; obtain ⟨b0, hB0, _⟩ := hPIdx8 j (by omega) hj; exact ⟨rlRewriteProbeLabel j, b0, hB0⟩) hBlk
      refine ⟨rcaRewriteInstrs rewrites bd, hAt, fun hNotPap => ?_, fun hPap hInOps => ?_⟩
      · have hId : rcaRewriteInstrs rewrites bd = bd := by
          apply rcaRewriteInstrs_id_of_none rewrites
          intro op hHas
          have hEqO := (hOpIn op hHas).1; subst hEqO
          exact hRewNone _ (by simp [ops, Array.toList_filter, hNotPap])
        rw [hId]; exact hBlk
      · rcases hDisj with rfl | ⟨hNotIn8, _⟩
        · obtain ⟨ord, hOrd, tid, ar, hK, hG⟩ := hRewSome _ hInOps
          refine ⟨ord, hOrd, tid, ar, hK, ?_⟩
          unfold rcaRewriteInstrs; rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          unfold rcloRewriteInstr; rw [hG]
        · simp only [ops, Array.toList_filter, List.mem_filter] at hInOps
          exact absurd hInOps.1 hNotIn8
    have hCK9 : pm9.cacheGlobalKinds = pm8.cacheGlobalKinds := by
      have hCS : ∀ init ∈ m.initializers.toList, pm9.callSignature? (.declaration init) = pm8.callSignature? (.declaration init) := by
        intro init hInit
        have hFnNd : (m.functions.map (·.name)).toList.Nodup := firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
        have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport := imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
        obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
        have hImpNone8 : pm8.imports.find? (·.declaration? == some init) = none := by
          rw [hSt8.importsEq, ← Array.find?_toList, List.find?_eq_none]
          intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
        have hImpNone9 : pm9.imports.find? (·.declaration? == some init) = none := by
          simp only [pm9, ← Array.find?_toList, List.find?_eq_none]
          intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
        have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
        rw [hDeclM] at hSig
        cases hFindM : m.functions.find? (·.name == init) with
        | none => rw [hFindM] at hSig; cases hSig
        | some fnM =>
            rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
            obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
            have hiM : i < m.functions.size := by simpa using hi
            have hi8 : i < pm8.functions.size := by have := hSt8.prefixSizeLe; omega
            have hSk := hSt8.skeletonsKept i hiM hi8
            have hFind8 : pm8.functions.find? (·.name == init) = some pm8.functions[i] := by
              rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
              refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, hi8, rfl, fun j hj => ?_⟩
              have hSkJ := hSt8.skeletonsKept j (by omega) (by omega)
              have hPrevJ := hPrevM j hj
              rw [Array.getElem_toList, hSkJ.1]; exact hPrevJ
            have hFind9 : pm9.functions.find? (·.name == init) = some { pm8.functions[i] with body := rcaRewriteInstrs rewrites pm8.functions[i].body } := by
              simp only [pm9, ← Array.find?_toList, Array.toList_append, List.find?_append]
              have hMapF : baseFns.toList.find? (·.name == init) = some { pm8.functions[i] with body := rcaRewriteInstrs rewrites pm8.functions[i].body } := by
                rw [List.find?_eq_some_iff_getElem]
                refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, by simp [baseFns]; exact hi8, by simp [baseFns], fun j hj => ?_⟩
                have hSkJ := hSt8.skeletonsKept j (by omega) (by omega)
                have hPrevJ := hPrevM j hj
                simp only [baseFns, Array.toList_map, List.getElem_map, Array.getElem_toList, hSkJ.1]; exact hPrevJ
              rw [hMapF]; rfl
            simp only [Module.callSignature?, hImpNone8, hImpNone9, hFind8, hFind9, Option.map_some, Function.signature]
      rw [cacheGlobalKinds_eq_foldl pm9, cacheGlobalKinds_eq_foldl pm8, show pm9.initializers = pm8.initializers from rfl, hSt8.initializersSame]
      have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
          (∀ x ∈ xs, pm9.callSignature? (.declaration x) = pm8.callSignature? (.declaration x)) →
          xs.foldl (fun kinds name => match pm9.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc =
          xs.foldl (fun kinds name => match pm8.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons hd tl ih => intro acc hEq; simp only [List.foldl_cons, hEq hd List.mem_cons_self]; exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
      exact hGo m.initializers.toList #[] hCS
    refine {
      prefixSizeLe := by simp [pm9, baseFns]; have := hSt8.prefixSizeLe; omega
      skeletonsKept := fun i h1 h2 => by
        have hi8 : i < pm8.functions.size := by have := hSt8.prefixSizeLe; omega
        have hSk := hSt8.skeletonsKept i h1 hi8
        have hGet9 : pm9.functions[i] = { pm8.functions[i] with body := rcaRewriteInstrs rewrites pm8.functions[i].body } := by
          dsimp only [pm9]; rw [Array.getElem_append_left (by simp [baseFns]; exact hi8)]; dsimp only [baseFns]; rw [Array.getElem_map]
        rw [hGet9]
        exact ⟨hSk.1, hSk.2.1, hSk.2.2.1, hSk.2.2.2.1, by rw [hSk.2.2.2.2]; unfold rcaRewriteInstrs; rfl⟩
      probeKept := by
        obtain ⟨hP8, hPNm8, hPLen8, hPIdx8⟩ := hSt8.probeKept
        have hP9 : m.functions.size < pm9.functions.size := by simp [pm9, baseFns]; omega
        have hAt9 : pm9.functions[m.functions.size]'hP9 =
            { pm8.functions[m.functions.size] with body := rcaRewriteInstrs rewrites pm8.functions[m.functions.size].body } := by
          dsimp only [pm9]; rw [Array.getElem_append_left (by simp [baseFns]; exact hP8)]; dsimp only [baseFns]; rw [Array.getElem_map]
        have hLen9 : pm9.functions[m.functions.size].body.length = m.runtimeOperations.size := by
          rw [hAt9]; dsimp only
          have hGo : ∀ (l : List Instruction), (∀ i ∈ l, ∃ lab b, i = .block lab b) →
              (rcaRewriteInstrs rewrites l).length = l.length := by
            intro l; induction l with
            | nil => intro _; unfold rcaRewriteInstrs; rfl
            | cons hd tl ih =>
                intro hA; obtain ⟨lab, b, rfl⟩ := hA hd List.mem_cons_self
                unfold rcaRewriteInstrs; rw [List.flatMap_cons]
                have hTail : List.flatMap (rcloRewriteInstr rewrites) tl = rcaRewriteInstrs rewrites tl := by unfold rcaRewriteInstrs; rfl
                rw [hTail]; unfold rcloRewriteInstr; simp [ih (fun y hy => hA y (List.mem_cons_of_mem _ hy))]
          rw [hGo _ (fun i hi => by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi; obtain ⟨b0, hB0, _⟩ := hPIdx8 j (by omega) hj; exact ⟨rlRewriteProbeLabel j, b0, hB0⟩), hPLen8]
        refine ⟨hP9, by rw [hAt9]; exact hPNm8, hLen9, fun idx h1 h2 => ?_⟩
        have h2Old : idx < pm8.functions[m.functions.size].body.length := by omega
        obtain ⟨bd8, hBlk8, hLab8, hNoC8, hOpIn8, hDisj8⟩ := hPIdx8 idx h1 h2Old
        obtain ⟨bd9, hAt9Idx, hNotPap, hIsPap⟩ := hProbeBlk idx h1 hP8 h2Old
        have hBlk9 : pm9.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) bd9 := by
          have hG : (pm9.functions[m.functions.size].body)[idx]? = some (.block (rlRewriteProbeLabel idx) bd9) := by
            rw [hAt9]; exact hAt9Idx
          rw [List.getElem?_eq_getElem h2] at hG; exact Option.some.inj hG
        by_cases hPap : ResidentClosureAllocation.isPartialApplication m.runtimeOperations[idx] = true
        · by_cases hIn8 : m.runtimeOperations[idx] ∈ pm8.runtimeOperations.toList
          · have hInOps : m.runtimeOperations[idx] ∈ ops.toList := by
              simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn8, hPap⟩
            obtain ⟨ord, hOrd, tid, ar, hK, rfl⟩ := hIsPap hPap hInOps
            refine ⟨_, hBlk9, by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
              by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
              fun op' ⟨k, hk, hK'⟩ => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl | rfl <;> simp [HasRuntimeOpInstr] at hK',
              Or.inr ⟨by simp [pm9, rt9, Array.toList_filter, hPap], fun fn' res hNewS _ _ _ _ => by
                have hOrdB : ord < bindings.size := by rw [hBsSz]; exact hOrd
                have hP := hBIdx ord hOrd hOrdB
                rcases hB : bindings[ord]'hOrdB with ⟨k0, n0, f0⟩; simp only [Array.getElem_toList, hB] at hP ⊢
                have hF0In : f0 ∈ (pm9.functions.extract (m.functions.size + 1) pm9.functions.size).toList := by
                  rw [hExt9, Array.toList_append]; apply List.mem_append_right
                  rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[ord]'hOrdB, Array.getElem_mem_toList hOrdB, by rw [hB]⟩
                have hCall := hNewS f0 hF0In
                rw [hP.2.2.2.1, hP.2.1, hP.2.2.2.2.1] at hCall
                have hOpShape : ∃ tgt a fx flds r, m.runtimeOperations[idx] = .partialApply tgt a fx flds r := by
                  cases hO : m.runtimeOperations[idx] <;> simp [ResidentClosureAllocation.isPartialApplication, hO] at hPap
                  exact ⟨_, _, _, _, _, rfl⟩
                obtain ⟨tgt, a, fx, flds, r, hOpEq⟩ := hOpShape
                rw [hOpEq] at hK ⊢
                simp only [rcaHelperKey?, Option.some.injEq] at hK
                have hKF : rcaHKFields keys[ord] = flds := by rw [← hK]; rfl
                have hKR : rcaHKResult keys[ord] = r := by rw [← hK]; rfl
                rw [hKF, hKR] at hCall
                exact stackPolymorphicFor_const2_call_decl (validationContext res.checkIndex res fn')
                  flds r tid ar (ResidentClosureAllocation.partialApplicationName ord)
                  (by simpa [validationContext, CheckContext.callSignature?] using hCall)⟩⟩
          · -- Already rewritten before stage 8 (impossible since `plan1Keep 8 (.partialApply ..) = true`, so `hIn8` always holds)
            have hK8 : plan1Keep 8 m.runtimeOperations[idx] = true := by
              cases hO : m.runtimeOperations[idx] <;> simp [ResidentClosureAllocation.isPartialApplication, hO] at hPap
              simp [plan1Keep, ResidentRuntime.supportsReadProjection, ResidentRuntime.readProjectionName?,
                ResidentRuntime.supportsClosureProjection, ResidentRuntime.closureProjectionName?,
                ResidentRuntime.closureProjectionCoordinate?, ResidentRuntime.isClosureMatch,
                ResidentConstructor.isConstructor, ResidentLiteral.isNaturalLiteral,
                ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural]
            exact absurd (by rw [hSt8.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨Array.getElem_mem_toList h1, hK8⟩) hIn8
        · have hPapF : ResidentClosureAllocation.isPartialApplication m.runtimeOperations[idx] = false := Bool.eq_false_iff.mpr hPap
          have hEqBd : bd9 = bd8 := by
            have := hNotPap hPapF; rw [hBlk8] at this; injection this with _ hEqB; exact hEqB.symm
          subst hEqBd
          refine ⟨bd9, hBlk9, hLab8, hNoC8, fun op' hHas => ?_, ?_⟩
          · obtain ⟨hEqO, hIn8⟩ := hOpIn8 op' hHas
            exact ⟨hEqO, by simp only [pm9, rt9, Array.toList_filter, List.mem_filter]; exact ⟨hIn8, by rw [hEqO, hPapF]; rfl⟩⟩
          · rcases hDisj8 with rfl | ⟨hNotIn8, hPoly8⟩
            · exact Or.inl rfl
            · right; refine ⟨fun hIn9 => hNotIn8 (by simp only [pm9, rt9, Array.toList_filter, List.mem_filter] at hIn9; exact hIn9.1),
                fun fn' res hNewS hRtS hMemR hGlobR hGTLoc => hPoly8 fn' res
                  (fun c hc => hNewS c (by rw [hExt9, Array.toList_append]; exact List.mem_append_left _ hc))
                  hRtS (fun _ => hMemR (by simp [pm9, hMem8]))
                  (fun gIdx k hG => hGlobR gIdx k (by simpa [Module.globalKinds, hCK9, pm9] using hG))
                  hGTLoc⟩
      newFnsNodup := hNewFnsNd9
      newFnsMeta := fun nf hnf => by
        rw [hExt9, Array.toList_append, List.mem_append] at hnf
        rcases hnf with hOld | hNew
        · obtain ⟨h1, h2, h3, h4⟩ := hSt8.newFnsMeta nf hOld
          refine ⟨h1, by omega, h3, fun op hHas => ?_⟩
          obtain ⟨hInc, _, hIn8⟩ := h4 op hHas
          exact ⟨hInc, by omega, by simp only [pm9, rt9, Array.toList_filter, List.mem_filter]; exact ⟨hIn8, by rw [hInc]; decide⟩⟩
        · have ⟨hNoC, hNoRt⟩ := hAddNoRt nf hNew
          rw [Array.toList_map] at hNew; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨k, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
          exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_pap i]; omega,
            by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_pap i]; omega, hNoC,
            fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩
      newFnsValid := fun res hNewS hSrcS hRtS hMemR hGlobR nf hnf => by
        rw [hExt9, Array.toList_append, List.mem_append] at hnf
        rcases hnf with hOld | hNew
        · exact hSt8.newFnsValid res
            (fun f hf => hNewS f (by rw [hExt9, Array.toList_append]; exact List.mem_append_left _ hf))
            hSrcS
            (fun op ⟨f, hf, hHas⟩ => hRtS op ⟨f, by rw [hExt9, Array.toList_append]; exact List.mem_append_left _ hf, hHas⟩)
            (fun _ => hMemR (by simp [pm9, hMem8]))
            (fun gIdx k hG => hGlobR gIdx k (by simpa [Module.globalKinds, hCK9, pm9] using hG))
            nf hOld
        · rw [Array.toList_map] at hNew; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨k, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
          exact validateFunction_partialApplication res descriptorIndices i (rcaHKFields keys[i]) (rcaHKResult keys[i]) f
            (hMemR (by simp [pm9, hMem8]))
            (by
              have hCS := hNewS allocFn (by rw [hExt9, Array.toList_append]; exact List.mem_append_left _ hAllocIn)
              have hAllocSigEq : (ResidentAllocator.allocateFunction 0).signature = { params := #[.uint32], results := #[.uint32] } := by
                simp [Function.signature, ResidentAllocator.allocateFunction]
              rw [hAllocSigEq, ← hAllocNm]
              exact hCS.trans (congrArg some hAllocSig))
            hP.2.2.1
      importsEq := rfl
      mRtNodup := hSt8.mRtNodup
      rtOpsEq := hRt9Eq
      rtOpsInProbe := fun op hOp hInM => by
        simp only [pm9, rt9, Array.toList_filter, List.mem_filter] at hOp
        obtain ⟨idx, h1, hP8, h2, hOpEq, hBlk8⟩ := hSt8.rtOpsInProbe op hOp.1 hInM
        obtain ⟨bd9, hAt9Idx, hNotPap, _⟩ := hProbeBlk idx h1 hP8 h2
        have hNotP : ResidentClosureAllocation.isPartialApplication m.runtimeOperations[idx] = false := by
          rw [hOpEq]; simpa using hOp.2
        have hEqBd := hNotPap hNotP; rw [hBlk8] at hEqBd; injection hEqBd with _ hEqB
        have hP9 : m.functions.size < pm9.functions.size := by simp [pm9, baseFns]; omega
        have hAt9 : pm9.functions[m.functions.size]'hP9 =
            { pm8.functions[m.functions.size] with body := rcaRewriteInstrs rewrites pm8.functions[m.functions.size].body } := by
          dsimp only [pm9]; rw [Array.getElem_append_left (by simp [baseFns]; exact hP8)]; dsimp only [baseFns]; rw [Array.getElem_map]
        have h2' : idx < pm9.functions[m.functions.size].body.length := by
          have hG : (pm9.functions[m.functions.size].body)[idx]? = some (.block (rlRewriteProbeLabel idx) bd9) := by rw [hAt9]; exact hAt9Idx
          cases hLt : decide (idx < pm9.functions[m.functions.size].body.length)
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt (by simpa using hLt))] at hG; cases hG
          · exact of_decide_eq_true hLt
        refine ⟨idx, h1, hP9, h2', hOpEq, ?_⟩
        have hG : (pm9.functions[m.functions.size].body)[idx]? = some (.block (rlRewriteProbeLabel idx) bd9) := by rw [hAt9]; exact hAt9Idx
        rw [List.getElem?_eq_getElem h2'] at hG
        rw [Option.some.inj hG, ← hEqB]
      hasIncInNewFns := fun hE9 => by
        have hE8 : plan1ExtraInc m 8 = true := by
          rw [plan1ExtraInc_same_of_range m (s1 := 8) (s2 := 9) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]; exact hE9
        obtain ⟨nf, hnf, i, hi, hHas⟩ := hSt8.hasIncInNewFns hE8
        exact ⟨nf, by rw [hExt9, Array.toList_append]; exact List.mem_append_left _ hnf, i, hi, hHas⟩
      exportsOk := ⟨hExpNd9, fun e he => by
        simp only [pm9, Array.toList_append, List.mem_append] at he
        rcases he with hOld | hNew
        · rcases hSt8.exportsOk.2 e hOld with hM | hNew8
          · exact Or.inl hM
          · right; rw [hExt9, Array.map_append, Array.toList_append]; exact List.mem_append_left _ hNew8
        · right; rw [hExt9, Array.map_append, Array.toList_append]; apply List.mem_append_right
          rw [Array.toList_map] at hNew ⊢
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨k, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩⟩
      initializersSame := hSt8.initializersSame
      closureDispatchSame := hSt8.closureDispatchSame
      closureDescriptorsSame := hSt8.closureDescriptorsSame
      dataSegmentsSame := hSt8.dataSegmentsSame
      globalsExtend := hSt8.globalsExtend
      memoryShape := ⟨Or.inr hMem8, fun _ => hMem8, (fun h => by simp [pm9, hMem8] at h), fun _ => hMem8⟩
      allocatorPresent := fun _ => by
        obtain ⟨fIdx, ⟨f1, hf1, h1⟩, ⟨f2, hf2, h2⟩, ⟨f3, hf3, h3⟩, ⟨f4, hf4, h4⟩, hFG, hFGe⟩ := hSt8.allocatorPresent (by omega)
        exact ⟨fIdx,
          ⟨f1, by rw [hExt9, Array.toList_append]; exact List.mem_append_left _ hf1, h1⟩,
          ⟨f2, by rw [hExt9, Array.toList_append]; exact List.mem_append_left _ hf2, h2⟩,
          ⟨f3, by rw [hExt9, Array.toList_append]; exact List.mem_append_left _ hf3, h3⟩,
          ⟨f4, by rw [hExt9, Array.toList_append]; exact List.mem_append_left _ hf4, h4⟩,
          by simpa [Module.globalKinds, hCK9, pm9] using hFG, hFGe⟩
      closureGlobalsPresent := fun h => by omega
    }

/-- Helper: `noCacheGlobal` and `noRt` for `ResidentMutation.setterFunction` and `tagSetterFunction`. -/
theorem noCacheGlobal_and_noRt_rmut_setter (c ord : Nat) (op : RuntimeOp) (fn : Function)
    (hFn : ResidentMutation.setterFunction ord op = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  unfold ResidentMutation.setterFunction at hFn
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
  split at hFn
  · cases op with
    | objectSet idx fld =>
        simp only [RuntimeOp.constructorAccess] at hFn
        unfold rmutObjectSetFn at hFn; simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
        cases hOff : rmutCheckedOffset (ConstructorField.slotOffset idx) with
        | error _ => rw [hOff] at hFn; cases hFn
        | ok off =>
            rw [hOff] at hFn; dsimp only at hFn
            cases hIdxW : rmutCheckedOffset idx with
            | error _ => rw [hIdxW] at hFn; cases hFn
            | ok idxW =>
                rw [hIdxW] at hFn; simp only [Except.ok.injEq] at hFn
                have hNorm : ∃ ref : Function, rmutObjectSetFn 0 0 fld = .ok ref ∧
                    normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                    ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                  have hStep : (match rmutObjectSetFn 0 0 fld with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true →
                      ∃ ref : Function, rmutObjectSetFn 0 0 fld = .ok ref ∧
                        normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                        ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                    intro hD; cases h0 : rmutObjectSetFn 0 0 fld with
                    | error _ => rw [h0] at hD; cases hD
                    | ok ref =>
                        rw [h0] at hD; rw [Bool.and_eq_true] at hD; refine ⟨ref, rfl, ?_, hD.1, hD.2⟩
                        unfold rmutObjectSetFn at h0
                        have h0Off : rmutCheckedOffset (ConstructorField.slotOffset 0) = .ok (UInt32.ofNat 32) := by
                          unfold rmutCheckedOffset ConstructorField.slotOffset; rfl
                        have h0Idx : rmutCheckedOffset 0 = .ok (UInt32.ofNat 0) := by
                          unfold rmutCheckedOffset; rfl
                        simp only [h0Off, h0Idx, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                        rw [← hFn, ← h0]; cases fld <;> rfl
                  cases fld <;> exact hStep (by decide +kernel)
                obtain ⟨ref, _, hN, hG, hR⟩ := hNorm
                exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hG),
                  fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hR) i hi)⟩
    | usizeSet idx =>
        simp only [RuntimeOp.constructorAccess] at hFn
        unfold rmutUsizeSetFn at hFn; simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
        cases hOff : rmutCheckedOffset (ConstructorField.slotOffset idx) with
        | error _ => rw [hOff] at hFn; cases hFn
        | ok off =>
            rw [hOff] at hFn; dsimp only at hFn
            cases hIdxW : rmutCheckedOffset idx with
            | error _ => rw [hIdxW] at hFn; cases hFn
            | ok idxW =>
                rw [hIdxW] at hFn; simp only [Except.ok.injEq] at hFn
                have hDec : (match rmutUsizeSetFn 0 0 with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true := by
                  decide +kernel
                cases h0 : rmutUsizeSetFn 0 0 with
                | error _ => rw [h0] at hDec; cases hDec
                | ok ref =>
                    rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
                    have hN : normRemapInstrs id fn.body = normRemapInstrs id ref.body := by
                      unfold rmutUsizeSetFn at h0
                      have h0Off : rmutCheckedOffset (ConstructorField.slotOffset 0) = .ok (UInt32.ofNat 32) := by
                        unfold rmutCheckedOffset ConstructorField.slotOffset; rfl
                      have h0Idx : rmutCheckedOffset 0 = .ok (UInt32.ofNat 0) := by
                        unfold rmutCheckedOffset; rfl
                      simp only [h0Off, h0Idx, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                      rw [← hFn, ← h0]; rfl
                    exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hDec.1),
                      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hDec.2) i hi)⟩
    | scalarSet w b fld =>
        simp only [RuntimeOp.constructorAccess] at hFn
        unfold rmutScalarSetFn at hFn; simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
        cases hB : rmutScalarBytes fld with
        | none => simp [hB] at hFn
        | some sz =>
            simp only [hB] at hFn
            cases hOff : rmutCheckedOffset (ConstructorField.scalarOffset w b) with
            | error _ => rw [hOff] at hFn; cases hFn
            | ok off =>
                rw [hOff] at hFn; dsimp only at hFn
                cases hWW : rmutCheckedOffset w with
                | error _ => rw [hWW] at hFn; cases hFn
                | ok ww =>
                    rw [hWW] at hFn; dsimp only at hFn
                    cases hRW : rmutCheckedOffset (b + sz) with
                    | error _ => rw [hRW] at hFn; cases hFn
                    | ok rw_ =>
                        rw [hRW] at hFn; dsimp only at hFn
                        cases hSt : rmutScalarStore fld off with
                        | error _ => rw [hSt] at hFn; cases hFn
                        | ok st =>
                            rw [hSt] at hFn; simp only [Except.ok.injEq] at hFn
                            have hNorm : ∃ ref : Function, rmutScalarSetFn 0 0 0 fld = .ok ref ∧
                                normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                                ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                              have hStep : (match rmutScalarSetFn 0 0 0 fld with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true →
                                  ∃ ref : Function, rmutScalarSetFn 0 0 0 fld = .ok ref ∧
                                    normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                                    ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                                intro hD; cases h0 : rmutScalarSetFn 0 0 0 fld with
                                | error _ => rw [h0] at hD; cases hD
                                | ok ref =>
                                    rw [h0] at hD; rw [Bool.and_eq_true] at hD; refine ⟨ref, rfl, ?_, hD.1, hD.2⟩
                                    unfold rmutScalarSetFn at h0
                                    have h0Off : rmutCheckedOffset (ConstructorField.scalarOffset 0 0) = .ok (UInt32.ofNat 32) := by
                                      unfold rmutCheckedOffset ConstructorField.scalarOffset; rfl
                                    have h0W : rmutCheckedOffset 0 = .ok (UInt32.ofNat 0) := by
                                      unfold rmutCheckedOffset; rfl
                                    have h0R : rmutCheckedOffset (0 + sz) = .ok (UInt32.ofNat sz) := by
                                      cases fld <;> simp [rmutScalarBytes] at hB <;> subst hB <;> rfl
                                    simp only [hB, h0Off, h0W, h0R, Bind.bind, Except.bind, pure, Except.pure] at h0
                                    cases fld <;> simp [rmutScalarBytes] at hB <;>
                                      (unfold rmutScalarStore at hSt h0; simp [pure, Except.pure, Bind.bind, Except.bind] at hSt h0; subst hSt; rw [← hFn, ← h0]; rfl)
                              cases fld <;> simp [rmutScalarBytes] at hB <;> exact hStep (by decide +kernel)
                            obtain ⟨ref, _, hN, hG, hR⟩ := hNorm
                            exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hG),
                              fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hR) i hi)⟩
    | _ => simp [RuntimeOp.constructorAccess] at hFn
  · cases hFn

theorem noCacheGlobal_and_noRt_rmut_tagSetter (c ord tag : Nat) (fn : Function)
    (hFn : ResidentMutation.tagSetterFunction ord (.setTag tag) = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  unfold ResidentMutation.tagSetterFunction at hFn
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
  split at hFn
  · split at hFn
    · cases hFn
    · simp only [Except.ok.injEq] at hFn
      have hDec : (match ResidentMutation.tagSetterFunction 0 (.setTag 0) with
          | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true := by decide +kernel
      cases h0 : ResidentMutation.tagSetterFunction 0 (.setTag 0) with
      | error _ => rw [h0] at hDec; cases hDec
      | ok ref =>
          rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
          have hN : normRemapInstrs id fn.body = normRemapInstrs id ref.body := by
            unfold ResidentMutation.tagSetterFunction at h0
            have hNotGe0 : ¬ (0 ≥ UInt32.size) := by decide
            simp only [RuntimeOp.abiWellFormed, hNotGe0, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at h0
            subst hFn; subst h0; rfl
          exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hDec.1),
            fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hDec.2) i hi)⟩
  · cases hFn

/-- Stage 9 → 10: `.setters`. -/
theorem plan1_step_setters
    (m pm9 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt9 : Plan1State m pm9 9) :
    ∃ pm10,
      rlApplyStep false .setters pm9 = .ok pm10 ∧
      Plan1State m pm10 10 := by
  unfold rlApplyStep rlTransform ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  have hMem9 : pm9.memory = some ResidentRuntime.residentMemory := hSt9.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm9.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem9]; decide
  let ops := pm9.runtimeOperations.filter ResidentMutation.isSetter
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm9.runtimeOperations _ (plan1State_rtOpsNodup hSt9)
  let buildFn : RuntimeOp × Nat → Except ResidentMutation.LinkError rmutBinding := fun (operation, ordinal) => do
    let name := ResidentMutation.setterName ordinal
    if pm9.imports.any (·.declaration? == some name) ||
        pm9.functions.any (·.name == name) || pm9.exports.contains name then
      throw (.reservedDeclaration name)
    return rmutBindingMk operation name (← ResidentMutation.setterFunction ordinal operation)
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rmutBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentMutation.setterName p.2 ∧
          ResidentMutation.setterFunction p.2 p.1 = .ok fn ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_ne_inc hSt9 op hOpIn.1
        (by intro hEq; subst hEq; simp [ResidentMutation.isSetter, RuntimeOp.constructorAccess] at hOpIn)
      have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
      have h0Ok : (ResidentMutation.setterFunction 0 op).isOk = true := by
        cases op <;> simp [ResidentMutation.isSetter, RuntimeOp.constructorAccess] at hOpIn <;> exact hC
      obtain ⟨fn, hFn, hFNm, hFSig⟩ := setterFunction_ordinal_inv ord op h0Ok
      have hFr := plan1State_name_fresh hSt9 hVal hSrcZero (ResidentMutation.setterName ord)
        (by rw [coreFamilyOfName_setter ord]; omega)
      refine ⟨rmutBindingMk op (ResidentMutation.setterName ord) fn, ?_, rfl, rfl, hFn, hFNm, hFSig⟩
      dsimp only [buildFn]; rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])
  let bindings : Array rmutBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rmutBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentMutation.setterName i ∧
          ResidentMutation.setterFunction i ops[i] = .ok fn ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_setter_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rmutBindingMk op _ _ => op) (match b with | rmutBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rmutBindingMk op _ _ => op)
    (fun b => match b with | rmutBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rmutRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  let baseFns := pm9.functions.map fun f => { f with body := f.body.map (rmutRewriteInstr names) }
  let added := bindings.map fun b => match b with | rmutBindingMk _ _ fn => fn
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
    exact noCacheGlobal_and_noRt_rmut_setter m.cacheGlobalCount i ops[i] f hP.2.2.1
  have hRtEq : Fir.Wasm.collectRuntimeOps (baseFns ++ added) = pm9.runtimeOperations.filter (fun op => (names.get? op).isNone) :=
    collectRuntimeOps_plan1_after_map hSt9 names.get? (rmutRewriteInstr names) hMapRW added (fun af haf => (hAddNoRt af haf).2)
  have hExtEmp : pm9.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt9.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm)
    pm9.exports hSt9.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rmutBindingMk _ nm _ => nm)) pm9.exports =
      (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm9.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt10 := pm9.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm10 : Fir.Wasm.Module := {
    pm9 with
    imports := rt10.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rmutBindingMk _ nm _ => nm)) pm9.exports
    runtimeOperations := rt10 }
  have hIntOk : rmutInternalizeBindings bindings pm9 = .ok pm10 := by
    have hRun : ∃ out, rmutInternalizeBindings bindings pm9 = .ok out ∧ out = pm10 := by
      unfold rmutInternalizeBindings
      have hNamesEq10 : ∀ (g : Std.HashMap RuntimeOp Name → rmutBinding → Std.HashMap RuntimeOp Name),
          (∀ acc o n f, g acc (rmutBindingMk o n f) = acc.insert o n) →
          bindings.foldl g (Std.HashMap.emptyWithCapacity bindings.size) = names := by
        intro g hg; dsimp only [names]; congr 1; funext acc b; rcases b with ⟨o, n, f⟩; exact hg acc o n f
      rw [hNamesEq10 _ (fun _ _ _ _ => rfl)]
      simp only [Bind.bind]
      apply exists_except_forIn_bind (P := fun pre fns => fns = baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray)
      · simp [baseFns]
      · intro pre b suf fns hEq hP
        subst hP
        have hbIn : b ∈ bindings.toList := by rw [hEq]; simp
        obtain ⟨i, hi, hBEq⟩ := List.mem_iff_getElem.mp hbIn
        have hPi := hBIdx i (by rw [← hBsSz]; simpa using hi) hi
        simp only [Array.getElem_toList] at hBEq
        rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hPi hBEq; subst hBEq
        have hNotAny : (baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray).any (·.name == n) = false := by
          rw [← Array.any_toList, Array.toList_append, List.any_append, Bool.or_eq_false_iff]
          constructor
          · cases hA : baseFns.toList.any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                rw [show baseFns.toList = pm9.functions.toList.map (fun g => { g with body := g.body.map (rmutRewriteInstr names) }) from Array.toList_map] at hfn
                obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
                have hFr := plan1State_name_fresh hSt9 hVal hSrcZero n (by rw [hPi.2.1, coreFamilyOfName_setter i]; omega)
                have hT : pm9.functions.any (·.name == n) = true := by rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, hEqN⟩
                rw [hT] at hFr; cases hFr.2.1
          · cases hA : (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hfn
                have hNdEq := hNmNd; rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hNdEq
                have hMemPre : b0 ∈ bindings.toList := by rw [hEq]; exact List.mem_append_left _ hb0
                obtain ⟨j, hj, hJEq⟩ := List.mem_iff_getElem.mp hMemPre
                have hPj := hBIdx j (by rw [← hBsSz]; simpa using hj) hj
                simp only [Array.getElem_toList] at hJEq
                rcases hBj : bindings[j] with ⟨oj, nj, fj⟩; rw [hBj] at hPj hJEq; subst hJEq
                have hNmEq : nj = n := by rw [← hPj.2.2.2.1]; exact beq_iff_eq.mp hEqN
                exact absurd (hNmEq ▸ List.mem_map.mpr ⟨rmutBindingMk oj nj fj, hb0, rfl⟩)
                  (fun hM => hNdEq.2.2 n hM n List.mem_cons_self rfl)
        refine ⟨(baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray).push f,
          by simp only [hNotAny, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure],
          by apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc]⟩
      · intro res hRes
        have hResEq : res = baseFns ++ added := by rw [hRes]; congr 1; apply Array.toList_inj.mp; simp [added]
        rw [hResEq]
        exact ⟨pm10, by simp [pm10, rt10, hRtEq, hExtEmp, pure, Except.pure], rfl⟩
    obtain ⟨out, hOut, rfl⟩ := hRun; exact hOut
  refine ⟨pm10, ?_, ?_⟩
  · rw [hMemEq]; simp only [↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, hFn, _⟩ := hP
      have hFr := plan1State_name_fresh hSt9 hVal hSrcZero (ResidentMutation.setterName i)
        (by rw [coreFamilyOfName_setter i]; omega)
      rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    rw [hIntOk]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hEq : (added.map (·.name)).toList = bindings.toList.map (fun b => match b with | rmutBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      rw [hEq]; exact hNmNd
    exact plan1State_step_runtimeMap hVal hNoExt hSt9 (by omega) (by omega) (fun h => by omega) names.get?
      (rmutRewriteInstr names) hMapRW added rfl hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
        exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_setter i], hNoC,
          fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩; rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun h => by omega)
      (fun _ _ => hNamesSpec.2 (.inc 1 true) (by simp [ops, Array.toList_filter, ResidentMutation.isSetter, RuntimeOp.constructorAccess]))
      rfl
      (fun op hOpM => by
        by_cases hK9 : plan1Keep 9 op = true
        · have hIn9 : op ∈ pm9.runtimeOperations.toList := by
            rw [hSt9.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨hOpM, hK9⟩
          cases hSet : ResidentMutation.isSetter op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn9, hSet⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK9, hG]; simp [plan1Keep, hSet]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hSet]
              rw [hK9, hNamesSpec.2 op hNot]; simp only [plan1Keep, hSet] at hK9 ⊢; simpa [plan1Keep] using hK9
        · have hK9F : plan1Keep 9 op = false := Bool.eq_false_iff.mpr hK9
          rw [hK9F, Bool.false_and]
          have hStep10 : plan1Keep 10 op = (plan1Keep 9 op && !ResidentMutation.isSetter op) := by
            simp only [plan1Keep, Nat.reduceLeDiff, ↓reduceIte, Bool.and_true]
          rw [hStep10, hK9F, Bool.false_and])
      rfl (by simp only [pm10, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm10, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm10], fun _ h => by simp at h⟩
      ⟨Or.inr hMem9, fun _ => hMem9⟩
      (fun res _ _ _ hMemR _ af haf => by
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        exact validateFunction_setter res i ops[i] f (hMemR (by simp [pm10, hMem9])) hP.2.2.1)
      (fun h => by omega) (fun h => by omega)

/-- Helper: `noCacheGlobal` and `noRt` for `ResidentReferenceCount.incrementFunction`. -/
theorem noCacheGlobal_and_noRt_rrc_inc (c ord amount : Nat) (check : Bool) (fn : Function)
    (hFn : ResidentReferenceCount.incrementFunction ord amount check = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  have hIncEq : ∀ a0, (a0 ≤ Concrete.stickyRefCountThreshold ↔ amount ≤ Concrete.stickyRefCountThreshold) →
      normRemapInstrs id (rrcIncrementBody amount) = normRemapInstrs id (rrcIncrementBody a0) := by
    intro a0 hIff
    have hNil : normRemapInstrs id [] = [] := rfl
    by_cases hA : amount ≤ Concrete.stickyRefCountThreshold
    · have h0 := hIff.mpr hA
      simp only [rrcIncrementBody, hA, h0, ↓reduceIte,
        normRemapInstrs_append, normRemapInstrs_cons, hNil, normRemapInstr]
    · have h0 : ¬ a0 ≤ Concrete.stickyRefCountThreshold := fun h => hA (hIff.mp h)
      simp only [rrcIncrementBody, hA, h0, ↓reduceIte,
        normRemapInstrs_append, normRemapInstrs_cons, hNil, normRemapInstr]
  have hStep : ∀ (a0 : Nat) (hIff : a0 ≤ Concrete.stickyRefCountThreshold ↔ amount ≤ Concrete.stickyRefCountThreshold),
      (match ResidentReferenceCount.incrementFunction 0 a0 check with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true →
      NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
    intro a0 hIff hDec
    cases h0 : ResidentReferenceCount.incrementFunction 0 a0 check with
    | error _ => rw [h0] at hDec; cases hDec
    | ok ref =>
        rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
        have hN : normRemapInstrs id fn.body = normRemapInstrs id ref.body := by
          unfold ResidentReferenceCount.incrementFunction at hFn h0
          simp only [pure, Except.pure, Except.ok.injEq] at hFn h0
          subst hFn; subst h0
          cases check <;>
            simp only [rrcHeapBody, rrcAlignedHeapBody, rrcLiveHeapBody, normRemapInstrs_append,
              normRemapInstrs_cons, normRemapInstr, hIncEq a0 hIff]
        exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hDec.1),
          fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hDec.2) i hi)⟩
  cases check <;> by_cases hLe : amount ≤ Concrete.stickyRefCountThreshold
  · exact hStep 0 (by unfold Concrete.stickyRefCountThreshold at hLe ⊢; constructor <;> intro <;> omega) (by decide +kernel)
  · exact hStep (Concrete.stickyRefCountThreshold + 1) (by unfold Concrete.stickyRefCountThreshold at hLe ⊢; constructor <;> intro <;> omega) (by decide +kernel)
  · exact hStep 0 (by unfold Concrete.stickyRefCountThreshold at hLe ⊢; constructor <;> intro <;> omega) (by decide +kernel)
  · exact hStep (Concrete.stickyRefCountThreshold + 1) (by unfold Concrete.stickyRefCountThreshold at hLe ⊢; constructor <;> intro <;> omega) (by decide +kernel)

/-- Stage 10 → 11: `.increments`. -/
theorem plan1_step_increments
    (m pm10 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hSt10 : Plan1State m pm10 10) :
    ∃ pm11,
      rlApplyStep false .increments pm10 = .ok pm11 ∧
      Plan1State m pm11 11 := by
  unfold rlApplyStep rlTransform ResidentReferenceCount.internalizeIncrements
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  have hMem10 : pm10.memory = some ResidentRuntime.residentMemory := hSt10.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm10.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem10]; decide
  have hFrOnce := plan1State_name_fresh hSt10 hVal hSrcZero ResidentReferenceCount.incrementOnceName
    (by rw [coreFamilyOfName_incOnce]; omega)
  let mod10' : Fir.Wasm.Module := { pm10 with functions := pm10.functions.push rrcIncOnceFn }
  let ops := pm10.runtimeOperations.filter ResidentReferenceCount.isIncrement
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm10.runtimeOperations _ (plan1State_rtOpsNodup hSt10)
  let buildFn : RuntimeOp × Nat → Except ResidentReferenceCount.LinkError rrcBinding := fun (operation, ordinal) => do
    let name := ResidentReferenceCount.incrementName ordinal
    if mod10'.imports.any (·.declaration? == some name) ||
        mod10'.functions.any (·.name == name) || mod10'.exports.contains name then
      throw (.reservedDeclaration name)
    let function ← match operation with
      | .inc amount check => ResidentReferenceCount.incrementFunction ordinal amount check
      | _ => throw .unsupportedOperation
    return rrcBindingMk operation name function
  have hNeOnce : ∀ (ord : Nat), rrcIncOnceFn.name ≠ ResidentReferenceCount.incrementName ord := by
    intro ord hEq
    change ResidentReferenceCount.incrementOnceName = Name.mkSimple s!"fir_inc_{ord}" at hEq
    unfold ResidentReferenceCount.incrementOnceName Name.mkSimple at hEq
    injection hEq with _ hS
    have hC := congrArg (fun s => (s.toList)[8]?) hS
    have hDig := nat_toDigitsCore_digits (ord + 1) ord [] (fun _ h => by cases h)
    have hHead : (Nat.repr ord).toList[0]? ≠ some 'o' := by
      cases hL : (Nat.repr ord).toList with
      | nil => simp
      | cons ch tl =>
          have hIn : ch ∈ Nat.toDigits 10 ord := by
            have : (Nat.repr ord).toList = Nat.toDigits 10 ord := by unfold Nat.repr; exact String.toList_ofList
            rw [← this, hL]; exact List.mem_cons_self
          have hR := hDig ch hIn
          intro hO; simp only [List.getElem?_cons_zero, Option.some.injEq] at hO; subst hO
          exact absurd hR (by decide)
    simp only [toString, id_eq, String.toList_append] at hC
    change some 'o' = (Nat.repr ord).toList[0]? at hC
    exact hHead hC.symm
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rrcBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentReferenceCount.incrementName p.2 ∧
          (∃ amt chk, p.1 = .inc amt chk ∧ ResidentReferenceCount.incrementFunction p.2 amt chk = .ok fn) ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      cases op with
      | inc amt chk =>
          have hFr := plan1State_name_fresh hSt10 hVal hSrcZero (ResidentReferenceCount.incrementName ord)
            (by rw [coreFamilyOfName_inc ord]; omega)
          have hModFns : mod10'.functions.any (·.name == ResidentReferenceCount.incrementName ord) = false := by
            simp only [mod10', ← Array.any_toList, Array.toList_push, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
            rw [Array.any_toList, hFr.2.1, Bool.false_or]
            cases hE : (rrcIncOnceFn.name == ResidentReferenceCount.incrementName ord)
            · rfl
            · exact absurd (beq_iff_eq.mp hE) (hNeOnce ord)
          refine ⟨rrcBindingMk (.inc amt chk) (ResidentReferenceCount.incrementName ord)
            (ResidentReferenceCount.incrementFunction ord amt chk |>.toOption.get!), ?_, rfl, rfl,
            ⟨amt, chk, rfl, rfl⟩, rfl, by simp [ResidentReferenceCount.incrementFunction, Function.signature, RuntimeOp.signature, Except.toOption, Option.get!, pure, Except.pure]⟩
          dsimp only [buildFn]
          change (if pm10.imports.any _ || mod10'.functions.any _ || pm10.exports.contains _ then _ else _) = _
          rw [hFr.1, hModFns, hFr.2.2]; rfl
      | _ => simp [ResidentReferenceCount.isIncrement] at hOpIn)
  let bindings : Array rrcBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rrcBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentReferenceCount.incrementName i ∧
          (∃ amt chk, ops[i] = .inc amt chk ∧ ResidentReferenceCount.incrementFunction i amt chk = .ok fn) ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rrcBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_inc_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rrcBindingMk op _ _ => op) (match b with | rrcBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rrcBindingMk op _ _ => op)
    (fun b => match b with | rrcBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rrcRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  have hOnceNoRt : NoCacheGlobalAccessInInstrs m.cacheGlobalCount rrcIncOnceFn.body ∧ ∀ i ∈ rrcIncOnceFn.body, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess _ _ (by decide +kernel),
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)⟩
  have hOnceRewId : rrcIncOnceFn.body.map (rrcRewriteInstr names) = rrcIncOnceFn.body :=
    noRuntimeOp_map_runtimeCallMap_id names.get? (rrcRewriteInstr names) hMapRW rrcIncOnceFn.body hOnceNoRt.2
  let baseFns := pm10.functions.map fun f => { f with body := f.body.map (rrcRewriteInstr names) }
  let addedWrappers := bindings.map fun b => match b with | rrcBindingMk _ _ fn => fn
  let added := #[rrcIncOnceFn] ++ addedWrappers
  have hBaseMod10' : mod10'.functions.map (fun f => { f with body := f.body.map (rrcRewriteInstr names) }) = baseFns.push rrcIncOnceFn := by
    apply Array.toList_inj.mp; simp [mod10', baseFns, Array.toList_push, hOnceRewId]
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; simp only [added, Array.toList_append, List.mem_append, List.mem_singleton] at haf
    rcases haf with rfl | hInW
    · exact hOnceNoRt
    · rw [Array.toList_map] at hInW; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hInW
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
      obtain ⟨amt, chk, _, hFn⟩ := hP.2.2.1
      exact noCacheGlobal_and_noRt_rrc_inc m.cacheGlobalCount i amt chk f hFn
  have hRtEq : Fir.Wasm.collectRuntimeOps (baseFns ++ added) = pm10.runtimeOperations.filter (fun op => (names.get? op).isNone) :=
    collectRuntimeOps_plan1_after_map hSt10 names.get? (rrcRewriteInstr names) hMapRW added (fun af haf => (hAddNoRt af haf).2)
  have hExtEmp : pm10.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt10.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rrcBindingMk _ nm _ => nm)
    pm10.exports hSt10.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rrcBindingMk _ nm _ => nm)) pm10.exports =
      (bindings.toList.map fun b => match b with | rrcBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm10.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt11 := pm10.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm11 : Fir.Wasm.Module := {
    pm10 with
    imports := rt11.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rrcBindingMk _ nm _ => nm)) pm10.exports
    runtimeOperations := rt11 }
  have hForInOk : ∀ (stepFn : rrcBinding → Array Function → Except ResidentReferenceCount.LinkError (ForInStep (Array Function))),
      (∀ o n f fns, stepFn (rrcBindingMk o n f) fns =
        if fns.any (·.name == n) then throw (ResidentReferenceCount.LinkError.reservedDeclaration n)
        else pure (ForInStep.yield (fns.push f))) →
      ForIn.forIn (m := Except ResidentReferenceCount.LinkError) bindings
        (mod10'.functions.map fun f => { f with body := f.body.map (rrcRewriteInstr names) })
        stepFn = .ok (baseFns ++ added) := by
    intro stepFn hStepFn
    have hInner : ∃ out,
        (ForIn.forIn (m := Except ResidentReferenceCount.LinkError) bindings
          (mod10'.functions.map fun f => { f with body := f.body.map (rrcRewriteInstr names) })
          stepFn >>= fun res => pure res) = .ok out ∧ out = baseFns ++ added := by
      rw [hBaseMod10']
      apply exists_except_forIn_bind (P := fun pre fns => fns = baseFns.push rrcIncOnceFn ++ (pre.map fun b => match b with | rrcBindingMk _ _ fn => fn).toArray)
      · simp
      · intro pre b suf fns hEq hP
        subst hP
        have hbIn : b ∈ bindings.toList := by rw [hEq]; simp
        obtain ⟨i, hi, hBEq⟩ := List.mem_iff_getElem.mp hbIn
        have hPi := hBIdx i (by rw [← hBsSz]; simpa using hi) hi
        simp only [Array.getElem_toList] at hBEq
        rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hPi hBEq; subst hBEq
        have hNotA : ((baseFns.push rrcIncOnceFn) ++ (pre.map fun b => match b with | rrcBindingMk _ _ fn => fn).toArray).any (·.name == n) = false := by
          rw [← Array.any_toList, Array.toList_append, Array.toList_push, List.any_append, List.any_append,
            List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · cases hA : baseFns.toList.any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                rw [show baseFns.toList = pm10.functions.toList.map (fun g => { g with body := g.body.map (rrcRewriteInstr names) }) from Array.toList_map] at hfn
                obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
                have hFr := plan1State_name_fresh hSt10 hVal hSrcZero n (by rw [hPi.2.1, coreFamilyOfName_inc i]; omega)
                have hT : pm10.functions.any (·.name == n) = true := by rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, hEqN⟩
                rw [hT] at hFr; cases hFr.2.1
          · cases hE : (rrcIncOnceFn.name == n)
            · rfl
            · exact absurd (beq_iff_eq.mp hE) (by rw [hPi.2.1]; exact hNeOnce i)
          · cases hA : (pre.map fun b => match b with | rrcBindingMk _ _ fn => fn).any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hfn
                have hNdEq := hNmNd; rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hNdEq
                have hMemPre : b0 ∈ bindings.toList := by rw [hEq]; exact List.mem_append_left _ hb0
                obtain ⟨j, hj, hJEq⟩ := List.mem_iff_getElem.mp hMemPre
                have hPj := hBIdx j (by rw [← hBsSz]; simpa using hj) hj
                simp only [Array.getElem_toList] at hJEq
                rcases hBj : bindings[j] with ⟨oj, nj, fj⟩; rw [hBj] at hPj hJEq; subst hJEq
                have hNmEq : nj = n := by rw [← hPj.2.2.2.1]; exact beq_iff_eq.mp hEqN
                exact absurd (hNmEq ▸ List.mem_map.mpr ⟨rrcBindingMk oj nj fj, hb0, rfl⟩)
                  (fun hM => hNdEq.2.2 n hM n List.mem_cons_self rfl)
        refine ⟨((baseFns.push rrcIncOnceFn) ++ (pre.map fun b => match b with | rrcBindingMk _ _ fn => fn).toArray).push f,
          by rw [hStepFn]; simp only [hNotA, Bool.false_eq_true, ↓reduceIte, pure, Except.pure],
          by apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc]⟩
      · intro res hRes
        have hResEq : res = baseFns ++ added := by
          rw [hRes]; apply Array.toList_inj.mp; simp [added, addedWrappers, Array.toList_push]
        exact ⟨baseFns ++ added, by rw [hResEq]; rfl, rfl⟩
    obtain ⟨out, hOut, rfl⟩ := hInner
    cases hF : ForIn.forIn (m := Except ResidentReferenceCount.LinkError) bindings
        (mod10'.functions.map fun f => { f with body := f.body.map (rrcRewriteInstr names) }) stepFn with
    | error e => rw [hF] at hOut; cases hOut
    | ok v => rw [hF] at hOut; simpa [Bind.bind, Except.bind, pure, Except.pure] using hOut
  refine ⟨pm11, ?_, ?_⟩
  · rw [hMemEq, hFrOnce.1, hFrOnce.2.1, hFrOnce.2.2]; simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, ⟨amt, chk, hOpEq, hFn⟩, _⟩ := hP
      have hFr := plan1State_name_fresh hSt10 hVal hSrcZero (ResidentReferenceCount.incrementName i)
        (by rw [coreFamilyOfName_inc i]; omega)
      have hModFns : mod10'.functions.any (·.name == ResidentReferenceCount.incrementName i) = false := by
        simp only [mod10', ← Array.any_toList, Array.toList_push, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        rw [Array.any_toList, hFr.2.1, Bool.false_or]
        cases hE : (rrcIncOnceFn.name == ResidentReferenceCount.incrementName i)
        · rfl
        · exact absurd (beq_iff_eq.mp hE) (hNeOnce i)
      rw [hOpEq]; dsimp only
      change (if pm10.imports.any _ || mod10'.functions.any _ || pm10.exports.contains _ then _ else _) = _
      rw [hFr.1, hModFns, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    have hNamesEq11 : ∀ (g : Std.HashMap RuntimeOp Name → rrcBinding → Std.HashMap RuntimeOp Name),
        (∀ acc o n f, g acc (rrcBindingMk o n f) = acc.insert o n) →
        bindings.foldl g (Std.HashMap.emptyWithCapacity bindings.size) = names := by
      intro g hg; dsimp only [names]; congr 1; funext acc b; rcases b with ⟨o, n, f⟩; exact hg acc o n f
    rw [hNamesEq11 _ (fun _ _ _ _ => rfl)]
    rw [hForInOk _ (fun o n f fns => by dsimp only; cases fns.any (·.name == n) <;> rfl)]
    simp only [pm11, rt11, hRtEq, hExtEmp, Array.append_empty]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hWEq : (addedWrappers.map (·.name)).toList = bindings.toList.map (fun b => match b with | rrcBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      dsimp only [added]
      rw [Array.map_append, Array.toList_append, List.nodup_append, hWEq]
      simp only [Array.toList_map, List.toList_toArray, List.map_cons, List.map_nil, List.nodup_cons,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, true_and]
      refine ⟨hNmNd, fun a ha b0 hb0 hEq => ?_⟩
      simp only [List.mem_singleton] at ha; subst ha; subst hEq
      obtain ⟨b, hb, hNmB⟩ := List.mem_map.mp hb0
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNmB ⊢
      exact hNeOnce i (by rw [← hP.2.1, ← hNmB])
    exact plan1State_step_runtimeMap hVal hNoExt hSt10 (by omega) (by omega) (fun h => by omega) names.get?
      (rrcRewriteInstr names) hMapRW added rfl hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        simp only [added, Array.toList_append, List.mem_append, List.mem_singleton] at haf
        rcases haf with rfl | hInW
        · exact ⟨by rw [show rrcIncOnceFn.name = ResidentReferenceCount.incrementOnceName from rfl, coreFamilyOfName_incOnce],
            hNoC, fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩
        · rw [Array.toList_map] at hInW; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hInW
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
          exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_inc i], hNoC,
            fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩; rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          simp only [added, Array.toList_append, List.mem_append]; right
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun _ _ hIn10 => by
        have hInO : RuntimeOp.inc 1 true ∈ ops.toList := by simp [ops, Array.toList_filter, ResidentReferenceCount.isIncrement, hIn10]
        obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
        have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = .inc 1 true from hEqO] at hG
        rw [hG]; rfl)
      (fun _ hLt => by omega)
      rfl
      (fun op hOpM => by
        by_cases hK10 : plan1Keep 10 op = true
        · have hIn10 : op ∈ pm10.runtimeOperations.toList := by
            rw [hSt10.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨hOpM, hK10⟩
          cases hInc : ResidentReferenceCount.isIncrement op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn10, hInc⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK10, hG]; simp [plan1Keep, hInc]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hInc]
              rw [hK10, hNamesSpec.2 op hNot]; simp only [plan1Keep, hInc] at hK10 ⊢; simpa [plan1Keep] using hK10
        · have hK10F : plan1Keep 10 op = false := Bool.eq_false_iff.mpr hK10
          rw [hK10F, Bool.false_and]
          have hStep11 : plan1Keep 11 op = (plan1Keep 10 op && !ResidentReferenceCount.isIncrement op) := by
            simp only [plan1Keep, Nat.reduceLeDiff, ↓reduceIte, Bool.and_true]
          rw [hStep11, hK10F, Bool.false_and])
      rfl (by simp only [pm11, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm11, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; simp only [added, Array.map_append, Array.toList_append, List.mem_append]; right
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm11], fun _ h => by simp at h⟩
      ⟨Or.inr hMem10, fun _ => hMem10⟩
      (fun res _ _ _ hMemR _ af haf => by
        simp only [added, Array.toList_append, List.mem_append, List.mem_singleton] at haf
        rcases haf with rfl | hInW
        · exact validateFunction_incrementOnce res (hMemR (by simp [pm11, hMem10]))
        · rw [Array.toList_map] at hInW; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hInW
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
          obtain ⟨amt, chk, _, hFn⟩ := hP.2.2.1
          exact validateFunction_increment res i amt chk f (hMemR (by simp [pm11, hMem10])) hFn)
      (fun h => by omega) (fun h => by omega)

/-- Helper: `decrementOnceFunction` succeeds and has zero globals and zero runtime ops. -/
theorem decrementOnce_ok_and_meta
    (descriptors : Array (Array AbiKind)) (c : Nat) (recycle : Bool)
    (hDescSz : descriptors.size < UInt32.size)
    (hDSz : ∀ d ∈ descriptors, d.size < UInt32.size) :
    ∃ fn : Function,
      ResidentRelease.decrementOnceFunction descriptors recycle = .ok fn ∧
      fn.name = ResidentRelease.decrementOnceName ∧
      fn.signature = { params := #[.tobject, .uint32], results := #[] } ∧
      NoCacheGlobalAccessInInstrs c fn.body ∧
      ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  have hDescBody : ∀ (ds : List (Array AbiKind)) (idx : Nat),
      idx + ds.length ≤ descriptors.size →
      (∀ d ∈ ds, d.size < UInt32.size) →
      ∃ b, ResidentRelease.descriptorReleaseBody recycle ds idx = .ok b ∧
        NoCacheGlobalAccessInInstrs c b ∧ ∀ i ∈ b, NoRuntimeOpInstr i := by
    intro ds; induction ds with
    | nil =>
        intro idx _ _
        refine ⟨[.unreachable], rfl, by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
          fun i hi => by simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr; trivial⟩
    | cons d tl ih =>
        intro idx hLe hDS
        unfold ResidentRelease.descriptorReleaseBody
        simp only [Bind.bind, Except.bind, pure, Except.pure]
        have hW1 : ResidentRelease.checkedWord idx = .ok (ResidentRelease.u32 idx) := by
          have hLt : idx < UInt32.size := by simp at hLe; omega
          unfold ResidentRelease.checkedWord; simp only [hLt, ↓reduceIte]; rfl
        have hW2 : ResidentRelease.checkedWord d.size = .ok (ResidentRelease.u32 d.size) := by
          have hLt : d.size < UInt32.size := hDS d List.mem_cons_self
          unfold ResidentRelease.checkedWord; simp only [hLt, ↓reduceIte]; rfl
        obtain ⟨rb, hRB, hRNoC, hRNoRt⟩ := ih (idx + 1) (by simp at hLe; omega) (fun y hy => hDS y (List.mem_cons_of_mem _ hy))
        rw [hW1, hW2, hRB]
        have hOwn : NoCacheGlobalAccessInInstrs c (ResidentRelease.descriptorOwnedFields d) ∧
            ∀ i ∈ ResidentRelease.descriptorOwnedFields d, NoRuntimeOpInstr i :=
          ⟨noCacheGlobal_flatMap c _ _ (fun p _ => by
            rcases p with ⟨k, j⟩
            cases hO : k.isObjectField
            · simp [hO, NoCacheGlobalAccessInInstrs]
            · simp only [hO, ↓reduceIte, ResidentRelease.releaseCaptureChild, NoCacheGlobalAccessInInstrs, and_self]),
           noRuntimeOp_flatMap _ _ (fun p _ i hi => by
            rcases p with ⟨k, j⟩
            cases hO : k.isObjectField
            · simp [hO] at hi
            · simp only [hO, ↓reduceIte, ResidentRelease.releaseCaptureChild, List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
        have hFin : NoCacheGlobalAccessInInstrs c (ResidentRelease.finishReleaseBody recycle) ∧
            ∀ i ∈ ResidentRelease.finishReleaseBody recycle, NoRuntimeOpInstr i :=
          ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
           fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
        refine ⟨_, rfl, ?_, ?_⟩
        · refine noCacheGlobal_append c _ _ (by simp only [ResidentRelease.equalsConst, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]) ?_
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨⟨?_, hRNoC⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
          refine noCacheGlobal_append c _ _ (by simp only [ResidentRelease.equalsConst, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]) ?_
          unfold NoCacheGlobalAccessInInstrs
          exact ⟨⟨noCacheGlobal_append c _ _ hOwn.1 hFin.1, by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]⟩,
            by unfold NoCacheGlobalAccessInInstrs; trivial⟩
        · refine noRuntimeOp_append _ _ (fun i hi => by
            unfold ResidentRelease.equalsConst at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)) (fun i hi => by
            simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr
            refine ⟨noRuntimeOp_append _ _ (fun j hj => by
              unfold ResidentRelease.equalsConst at hj; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)) (fun j hj => by
              simp only [List.mem_singleton] at hj; subst hj; unfold NoRuntimeOpInstr
              exact ⟨noRuntimeOp_append _ _ hOwn.2 hFin.2, fun k hk => by simp only [List.mem_singleton] at hk; subst hk; unfold NoRuntimeOpInstr; trivial⟩), hRNoRt⟩)
  obtain ⟨db, hDB, hDNoC, hDNoRt⟩ := hDescBody descriptors.toList 0 (by simp) (fun d hd => hDSz d (Array.mem_toList_iff.mp hd))
  have hNotGe : ¬ UInt32.size ≤ descriptors.size := by omega
  unfold ResidentRelease.decrementOnceFunction ResidentRelease.decrementOnceBody ResidentRelease.alignedReleaseBody
    ResidentRelease.liveReleaseBody ResidentRelease.ordinaryReleaseBody ResidentRelease.lastReferenceReleaseBody
    ResidentRelease.ownedReleaseBody
  simp only [hNotGe, ↓reduceIte, hDB, Bind.bind, Except.bind, pure, Except.pure]
  have hCtorNo : NoCacheGlobalAccessInInstrs c (ResidentRelease.constructorReleaseBody recycle) ∧
      ∀ i ∈ ResidentRelease.constructorReleaseBody recycle, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
     fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
  have hOpqNo : NoCacheGlobalAccessInInstrs c (ResidentRelease.opaqueReleaseBody recycle) ∧
      ∀ i ∈ ResidentRelease.opaqueReleaseBody recycle, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
     fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
  have hFinNo : NoCacheGlobalAccessInInstrs c (ResidentRelease.finishReleaseBody recycle) ∧
      ∀ i ∈ ResidentRelease.finishReleaseBody recycle, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
     fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
  have hOwnedNo : NoCacheGlobalAccessInInstrs c
      ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.constructor.code ++
        [.ifElse (ResidentRelease.constructorReleaseBody recycle)
          ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.closure.code ++
            [.ifElse db ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.opaque.code ++
              [.ifElse (ResidentRelease.opaqueReleaseBody recycle) (ResidentRelease.finishReleaseBody recycle)])])]) ∧
      ∀ i ∈ ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.constructor.code ++
        [.ifElse (ResidentRelease.constructorReleaseBody recycle)
          ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.closure.code ++
            [.ifElse db ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.opaque.code ++
              [.ifElse (ResidentRelease.opaqueReleaseBody recycle) (ResidentRelease.finishReleaseBody recycle)])])]), NoRuntimeOpInstr i := by
    have hKPre : ∀ v, NoCacheGlobalAccessInInstrs c ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 v) ∧
        ∀ i ∈ ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 v), NoRuntimeOpInstr i := fun _ =>
      ⟨by simp only [ResidentRelease.equalsConst, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
       fun i hi => by unfold ResidentRelease.equalsConst at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
    constructor
    · refine noCacheGlobal_append c _ _ (hKPre _).1 ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hCtorNo.1, noCacheGlobal_append c _ _ (hKPre _).1 ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hDNoC, noCacheGlobal_append c _ _ (hKPre _).1 ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      unfold NoCacheGlobalAccessInInstrs; exact ⟨⟨hOpqNo.1, hFinNo.1⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    · refine noRuntimeOp_append _ _ (hKPre _).2 (fun i hi => by
        simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr
        refine ⟨hCtorNo.2, noRuntimeOp_append _ _ (hKPre _).2 (fun j hj => by
          simp only [List.mem_singleton] at hj; subst hj; unfold NoRuntimeOpInstr
          exact ⟨hDNoRt, noRuntimeOp_append _ _ (hKPre _).2 (fun k hk => by
            simp only [List.mem_singleton] at hk; subst hk; unfold NoRuntimeOpInstr; exact ⟨hOpqNo.2, hFinNo.2⟩)⟩)⟩)
  refine ⟨_, rfl, rfl, by simp [Function.signature], ?_, ?_⟩
  · have hWrap : ∀ (inner : List Instruction), NoCacheGlobalAccessInInstrs c inner →
        NoCacheGlobalAccessInInstrs c ([.localGet rrelObjectParam, .i32Const .uint32 1, .i32And,
          .ifElse ResidentRelease.checkedNoop ([.localGet rrelObjectParam] ++ ResidentRelease.equalsConst .tobject 0 ++
            [.ifElse ResidentRelease.checkedNoop ([.localGet rrelObjectParam, .i32Const .uint32 (ResidentRelease.u32 (Concrete.target.heapAlignment - 1)), .i32And] ++
              ResidentRelease.equalsConst .uint32 0 ++ [.ifElse ([.localGet rrelObjectParam, .i32Const .uint32 0, .i32Add, .localSet rrelAddressLocal,
                .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerFlagsOffset), .localSet rrelFlagsLocal,
                .localGet rrelFlagsLocal, .i32Const .uint32 Concrete.liveFlag, .i32And] ++ ResidentRelease.equalsConst .uint32 Concrete.liveFlag ++
                [.ifElse (ResidentRelease.probeCompleteHeader ++ [.localGet rrelFlagsLocal, .i32Const .uint32 Concrete.persistentFlag, .i32And] ++
                  ResidentRelease.equalsConst .uint32 Concrete.persistentFlag ++
                  [.ifElse ResidentRelease.persistentReleaseBody ([.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerRefCountOffset),
                    .localSet rrelRefCountLocal, .localGet rrelRefCountLocal] ++ ResidentRelease.equalsConst .uint32 0 ++
                    [.ifElse [.unreachable] ([.i32Const .uint32 1, .localGet rrelRefCountLocal, .i32LtU,
                      .ifElse ResidentRelease.decrementAboveOneBody ([.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerKindOffset),
                        .localSet rrelKindLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux0Offset),
                        .localSet rrelMarkerLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux1Offset),
                        .localSet rrelCountLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux2Offset),
                        .localSet rrelCaptureCountLocal, .localGet rrelAddressLocal, .call (.declaration ResidentRelease.releaseHeaderName)] ++ inner)])])]) [.unreachable]]) [.unreachable]])])]) := by
      intro inner hIn
      have hDec : ∀ (xs : List Instruction), xs.all noGlobalAccessBool = true → NoCacheGlobalAccessInInstrs c xs := noCacheGlobal_of_noGlobalAccess c
      simp only [NoCacheGlobalAccessInInstrs, true_and, and_true]
      refine ⟨hDec _ (by decide +kernel), ?_⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hDec _ (by decide +kernel), ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨?_, hDec _ (by decide +kernel)⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨?_, hDec _ (by decide +kernel)⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hDec _ (by decide +kernel), ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hDec _ (by decide +kernel), ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      simp only [NoCacheGlobalAccessInInstrs, true_and, and_true]
      exact ⟨hDec _ (by decide +kernel), noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) hIn⟩
    exact hWrap _ hOwnedNo.1
  · have hWrapRt : ∀ (inner : List Instruction), (∀ i ∈ inner, NoRuntimeOpInstr i) →
        ∀ i ∈ ([.localGet rrelObjectParam, .i32Const .uint32 1, .i32And,
          .ifElse ResidentRelease.checkedNoop ([.localGet rrelObjectParam] ++ ResidentRelease.equalsConst .tobject 0 ++
            [.ifElse ResidentRelease.checkedNoop ([.localGet rrelObjectParam, .i32Const .uint32 (ResidentRelease.u32 (Concrete.target.heapAlignment - 1)), .i32And] ++
              ResidentRelease.equalsConst .uint32 0 ++ [.ifElse ([.localGet rrelObjectParam, .i32Const .uint32 0, .i32Add, .localSet rrelAddressLocal,
                .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerFlagsOffset), .localSet rrelFlagsLocal,
                .localGet rrelFlagsLocal, .i32Const .uint32 Concrete.liveFlag, .i32And] ++ ResidentRelease.equalsConst .uint32 Concrete.liveFlag ++
                [.ifElse (ResidentRelease.probeCompleteHeader ++ [.localGet rrelFlagsLocal, .i32Const .uint32 Concrete.persistentFlag, .i32And] ++
                  ResidentRelease.equalsConst .uint32 Concrete.persistentFlag ++
                  [.ifElse ResidentRelease.persistentReleaseBody ([.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerRefCountOffset),
                    .localSet rrelRefCountLocal, .localGet rrelRefCountLocal] ++ ResidentRelease.equalsConst .uint32 0 ++
                    [.ifElse [.unreachable] ([.i32Const .uint32 1, .localGet rrelRefCountLocal, .i32LtU,
                      .ifElse ResidentRelease.decrementAboveOneBody ([.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerKindOffset),
                        .localSet rrelKindLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux0Offset),
                        .localSet rrelMarkerLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux1Offset),
                        .localSet rrelCountLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux2Offset),
                        .localSet rrelCaptureCountLocal, .localGet rrelAddressLocal, .call (.declaration ResidentRelease.releaseHeaderName)] ++ inner)])])]) [.unreachable]]) [.unreachable]])])]), NoRuntimeOpInstr i := by
      intro inner hIn
      have hDec : ∀ (xs : List Instruction), xs.all noRuntimeOpBool = true → ∀ i ∈ xs, NoRuntimeOpInstr i :=
        fun xs hA i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp hA i hi)
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · unfold NoRuntimeOpInstr; trivial
      · unfold NoRuntimeOpInstr; trivial
      · unfold NoRuntimeOpInstr; trivial
      · unfold NoRuntimeOpInstr; constructor
        · exact hDec _ (by decide +kernel)
        · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun j hj => ?_)
          simp only [List.mem_singleton] at hj; subst hj; unfold NoRuntimeOpInstr; constructor
          · exact hDec _ (by decide +kernel)
          · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun k hk => ?_)
            simp only [List.mem_singleton] at hk; subst hk; unfold NoRuntimeOpInstr; constructor
            · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun a ha => ?_)
              simp only [List.mem_singleton] at ha; subst ha; unfold NoRuntimeOpInstr; constructor
              · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun b hb => ?_)
                simp only [List.mem_singleton] at hb; subst hb; unfold NoRuntimeOpInstr; constructor
                · exact hDec _ (by decide +kernel)
                · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun d hd => ?_)
                  simp only [List.mem_singleton] at hd; subst hd; unfold NoRuntimeOpInstr; constructor
                  · exact hDec _ (by decide +kernel)
                  · intro e he
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl | rfl | rfl
                    · unfold NoRuntimeOpInstr; trivial
                    · unfold NoRuntimeOpInstr; trivial
                    · unfold NoRuntimeOpInstr; trivial
                    · unfold NoRuntimeOpInstr
                      exact ⟨hDec _ (by decide +kernel), noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) hIn⟩
              · exact hDec _ (by decide +kernel)
            · exact hDec _ (by decide +kernel)
    exact hWrapRt _ hOwnedNo.2

/-- Helper: `rrelOpFn` succeeds on supported release ops and has zero globals/runtime ops. -/
theorem releaseOp_ok_and_meta (c ord : Nat) (op : RuntimeOp) (recycle : Bool)
    (hRel : ResidentRelease.isRelease op = true)
    (hAmt : match op with | .dec a _ _ => a < UInt32.size | _ => True) :
    ∃ fn : Function,
      rrelOpFn ord op recycle = .ok fn ∧
      fn.name = ResidentRelease.releaseName ord ∧
      fn.signature = op.signature ∧
      NoCacheGlobalAccessInInstrs c fn.body ∧
      ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  cases op with
  | dec amt chk flds =>
      unfold rrelOpFn rrelDecWrapper
      have hW : ResidentRelease.checkedWord amt = .ok (ResidentRelease.u32 amt) := by
        unfold ResidentRelease.checkedWord; simp only [hAmt, ↓reduceIte]; rfl
      simp only [hW, Bind.bind, Except.bind, pure, Except.pure]
      have hCalls : NoCacheGlobalAccessInInstrs c ((List.replicate amt (rrelDecOnceCall chk)).flatten) ∧
          ∀ i ∈ (List.replicate amt (rrelDecOnceCall chk)).flatten, NoRuntimeOpInstr i := by
        rw [List.flatten_eq_flatMap]
        exact ⟨noCacheGlobal_flatMap c id _ (fun x hx => by
            rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
            cases chk <;> simp only [id_eq, rrelDecOnceCall, NoCacheGlobalAccessInInstrs, and_self]),
          noRuntimeOp_flatMap id _ (fun x hx i hi => by
            rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
            dsimp only [id_eq, rrelDecOnceCall] at hi
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
      refine ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature], ?_, ?_⟩
      · refine noCacheGlobal_append c _ _ ?_ (by simp only [NoCacheGlobalAccessInInstrs, and_self])
        by_cases hZero : (amt == 0) = true
        · simp only [hZero, ↓reduceIte, NoCacheGlobalAccessInInstrs]
        · have hZeroF : (amt == 0) = false := Bool.eq_false_iff.mpr hZero
          simp only [hZeroF, Bool.false_eq_true, ↓reduceIte]
          cases chk
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hCalls.1
          · simp only [↓reduceIte]; unfold rrelCheckedDecCalls
            have hPreC : NoCacheGlobalAccessInInstrs c
                [.localGet rrelObjectParam, .i32Eqz, .localGet rrelObjectParam,
                 .i32Const .uint32 1, .i32And, .i32Or] := by
              simp only [NoCacheGlobalAccessInInstrs, and_self]
            exact noCacheGlobal_append c _ _ hPreC
              (by unfold NoCacheGlobalAccessInInstrs; exact ⟨⟨by unfold NoCacheGlobalAccessInInstrs; trivial, hCalls.1⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩)
      · refine noRuntimeOp_append _ _ ?_ (fun i hi => by simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr; trivial)
        by_cases hZero : (amt == 0) = true
        · simp only [hZero, ↓reduceIte]; intro _ h; cases h
        · have hZeroF : (amt == 0) = false := Bool.eq_false_iff.mpr hZero
          simp only [hZeroF, Bool.false_eq_true, ↓reduceIte]
          cases chk
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hCalls.2
          · simp only [↓reduceIte]; unfold rrelCheckedDecCalls
            have hPreR : ∀ i ∈ ([.localGet rrelObjectParam, .i32Eqz, .localGet rrelObjectParam,
                .i32Const .uint32 1, .i32And, .i32Or] : List Instruction), NoRuntimeOpInstr i := by
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
            refine noRuntimeOp_append _ _ hPreR (fun i hi => by
              simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr; exact ⟨(fun _ h => by cases h), hCalls.2⟩)
  | delete =>
      unfold rrelOpFn; simp only [pure, Except.pure]
      have hDelBody : (rrelDelWrapper ord recycle).body = (rrelDelWrapper 0 recycle).body := rfl
      refine ⟨rrelDelWrapper ord recycle, rfl, rfl, by simp [rrelDelWrapper, Function.signature, RuntimeOp.signature],
        by rw [hDelBody]; exact noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
        by rw [hDelBody]; exact fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
  | _ => simp [ResidentRelease.isRelease] at hRel

/-- Stage 11 → 12: `.releases`. -/
theorem plan1_step_releases
    (m pm11 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt11 : Plan1State m pm11 11) :
    ∃ pm12,
      rlApplyStep false .releases pm11 = .ok pm12 ∧
      Plan1State m pm12 12 := by
  unfold rlApplyStep rlTransform ResidentRelease.internalizeReleases
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  have hMem11 : pm11.memory = some ResidentRuntime.residentMemory := hSt11.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm11.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem11]; decide
  -- 1. Show `specializeCheckedDecrements pm11 = pm11`
  have hSpecEq : ResidentRelease.specializeCheckedDecrements pm11 = pm11 := by
    have hFnsId : pm11.functions.map ResidentRelease.specializeCheckedDecrementFunction = pm11.functions :=
      Array.ext (by simp) fun i _ _ => by simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
    have hRt11Col : Fir.Wasm.collectRuntimeOps pm11.functions = pm11.runtimeOperations := by
      have hId := collectRuntimeOps_plan1_after_map hSt11 (fun _ => none) id
        (fun i => by cases i with | call t => cases t <;> rfl | block _ _ => simp | loop _ _ => simp | ifElse _ _ => simp | _ => rfl)
        #[] (fun _ h => by simp at h)
      have hFnsId2 : (pm11.functions.map fun fn => { fn with body := fn.body.map id }) ++ #[] = pm11.functions := by
        apply Array.ext (by simp)
        intro i h1 h2; simp only [Array.append_empty, Array.getElem_map, List.map_id]
      rw [hFnsId2] at hId; rw [hId]
      apply Array.toList_inj.mp; rw [Array.toList_filter]; exact list_filter_true pm11.runtimeOperations.toList
    have hExtEmp : pm11.imports.filter (·.operation?.isNone) = #[] := by
      rw [hSt11.importsEq]; exact runtimeImports_filter_none _
    unfold ResidentRelease.specializeCheckedDecrements
    dsimp only
    rw [hFnsId, hRt11Col, hExtEmp, Array.append_empty, ← hSt11.importsEq]
  -- 2. Operations = `pm11.runtimeOperations.filter ResidentRelease.isRelease`
  let ops := pm11.runtimeOperations.filter ResidentRelease.isRelease
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm11.runtimeOperations _ (plan1State_rtOpsNodup hSt11)
  have hOpsEq : ops.foldl (init := pm11.runtimeOperations.filter fun op => ResidentRelease.isRelease op && ops.contains op) Fir.Wasm.addUnique = ops := by
    have hInitEq : (pm11.runtimeOperations.filter fun op => ResidentRelease.isRelease op && ops.contains op) = ops := by
      apply Array.toList_inj.mp; rw [Array.toList_filter, Array.toList_filter]
      have hGo : ∀ (l : List RuntimeOp), (∀ x ∈ l, x ∈ pm11.runtimeOperations.toList) →
          l.filter (fun op => ResidentRelease.isRelease op && ops.contains op) = l.filter ResidentRelease.isRelease := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x tl ih =>
            intro hIn
            have hEq : (ResidentRelease.isRelease x && ops.contains x) = ResidentRelease.isRelease x := by
              cases hR : ResidentRelease.isRelease x with
              | false => rfl
              | true =>
                  have hC : ops.contains x = true := (array_contains_iff_mem ops x).mpr (by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn x List.mem_cons_self, hR⟩)
                  simp only [hC, Bool.and_true]
            simp only [List.filter_cons, hEq]
            rw [ih (fun y hy => hIn y (List.mem_cons_of_mem _ hy))]
      exact hGo pm11.runtimeOperations.toList (fun _ h => h)
    rw [hInitEq, ← Array.foldl_toList]
    have hFoldId : ∀ (l : List RuntimeOp) (acc : Array RuntimeOp),
        (∀ x ∈ l, acc.contains x = true) → l.foldl Fir.Wasm.addUnique acc = acc := by
      intro l; induction l with
      | nil => intro acc _; rfl
      | cons x tl ih =>
          intro acc hA; rw [List.foldl_cons]
          have h1 : Fir.Wasm.addUnique acc x = acc := by
            unfold Fir.Wasm.addUnique; rw [hA x List.mem_cons_self]; simp
          rw [h1]; exact ih acc (fun y hy => hA y (List.mem_cons_of_mem _ hy))
    exact hFoldId ops.toList ops (fun x hx => (array_contains_iff_mem ops x).mpr hx)
  let rewrites := ops.toList.zipIdx.map fun (op, ord) => (op, ResidentRelease.releaseName ord)
  have hResNone : (ResidentRelease.releaseHeaderName :: ResidentRelease.decrementOnceName :: rewrites.map (·.2)).find? (rrelReserved pm11) = none := by
    rw [List.find?_eq_none]
    intro nm hnm
    have hFam12 : coreFamilyOfName nm = 12 := by
      rcases List.mem_cons.mp hnm with rfl | h1
      · exact coreFamilyOfName_relHdr
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact coreFamilyOfName_decOnce
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact coreFamilyOfName_release q.2
    have hFr := plan1State_name_fresh hSt11 hVal hSrcZero nm (by rw [hFam12]; omega)
    unfold rrelReserved; rw [hFr.1, hFr.2.1, hFr.2.2]; decide
  obtain ⟨_, _, _, ⟨recFn, hRecIn, hRecNm, hRecSig⟩, _, _, _⟩ := hSt11.allocatorPresent (by omega)
  have hRecycle : pm11.functions.any (·.name == ResidentAllocator.recycleName) = true := by
    rw [← Array.any_toList, List.any_eq_true]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hRecIn
    have hkLt : m.functions.size + 1 + k < pm11.functions.size := by simp at hk; omega
    exact ⟨pm11.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by have hEq := hRecNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
  obtain ⟨decOnceFn, hDecOnceOk, hDecOnceNm, hDecOnceSig, hDecOnceNoC, hDecOnceNoRt⟩ :=
    decrementOnce_ok_and_meta pm11.closureDescriptors m.cacheGlobalCount true
      (by rw [hSt11.closureDescriptorsSame]; exact hCore.2.2.1)
      (by rw [hSt11.closureDescriptorsSame]; exact hCore.2.2.2)
  obtain ⟨wrapList, hWrapMapM, hWrapLen, hWrapIdx⟩ := list_mapM_ok_of_forall
    (fun p : RuntimeOp × Nat => rrelOpFn p.2 p.1 true)
    (fun p fn => rrelOpFn p.2 p.1 true = .ok fn ∧ fn.name = ResidentRelease.releaseName p.2 ∧
      fn.signature = p.1.signature ∧ NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_noExtra hSt11 (plan1ExtraInc_false_of_ge11 m (by omega)) op hOpIn.1
      have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
      obtain ⟨fn, hFn, hFNm, hFSig, hNoC, hNoRt⟩ := releaseOp_ok_and_meta m.cacheGlobalCount ord op true hOpIn.2
        (by cases op <;> simp [ResidentRelease.isRelease] at hOpIn <;> first | exact hC | trivial)
      exact ⟨fn, hFn, hFn, hFNm, hFSig, hNoC, hNoRt⟩)
  let lookup : RuntimeOp → Option Name := fun op => (rewrites.find? (·.1 == op)).map (·.2)
  have hLookupSpec : (∀ (i : Nat) (h1 : i < ops.size), lookup ops[i] = some (ResidentRelease.releaseName i)) ∧
      (∀ op, op ∉ ops.toList → lookup op = none) := by
    constructor
    · intro i h1
      dsimp only [lookup]
      have hFind : rewrites.find? (·.1 == ops[i]) = some (ops[i], ResidentRelease.releaseName i) := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp, i, by simp [rewrites]; exact h1, by simp [rewrites, List.getElem_zipIdx], fun j hj => ?_⟩
        simp only [rewrites, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
        have hjLt : j < ops.toList.length := by simp; omega
        cases hEq : (ops.toList[j]'hjLt == ops[i]) with
        | false => rfl
        | true =>
            have hE := beq_iff_eq.mp hEq
            have := (list_nodup_iff_getElem_inj ops.toList).mp hOpsNd j i hjLt (by simp; exact h1) hE
            omega
      rw [hFind]; rfl
    · intro op hNot
      dsimp only [lookup]
      have hFind : rewrites.find? (·.1 == op) = none := by
        rw [List.find?_eq_none]
        intro p hp hEq
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hIn := mem_fst_of_mem_zipIdx hq
        exact hNot (beq_iff_eq.mp hEq ▸ hIn)
      rw [hFind]; rfl
  have hMapRW : IsRuntimeCallMap lookup (rrelRewriteInstr rewrites) :=
    instruction_mapCalls_isRuntimeCallMap lookup
  let added : Array Function := #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray
  let baseFns := pm11.functions.map (rrelRewriteFn rewrites)
  have hRelHdrNoRt : NoCacheGlobalAccessInInstrs m.cacheGlobalCount ResidentRelease.releaseHeaderFunction.body ∧
      ∀ i ∈ ResidentRelease.releaseHeaderFunction.body, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess _ _ (by decide +kernel),
     fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)⟩
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; simp only [added, Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at haf
    rcases haf with (rfl | rfl) | hInW
    · exact hRelHdrNoRt
    · exact ⟨hDecOnceNoC, hDecOnceNoRt⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hInW
      have hP := hWrapIdx i (by omega) hi
      exact ⟨hP.2.2.2.1, hP.2.2.2.2⟩
  have hFns12Eq : (baseFns ++ #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray) =
      (pm11.functions.map fun fn => { fn with body := fn.body.map (rrelRewriteInstr rewrites) }) ++ added := by
    apply Array.toList_inj.mp; simp [baseFns, added, rrelRewriteFn]
  have hRt12Eq : Fir.Wasm.collectRuntimeOps (baseFns ++ #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray) =
      pm11.runtimeOperations.filter (fun op => (lookup op).isNone) := by
    rw [hFns12Eq]
    exact collectRuntimeOps_plan1_after_map hSt11 lookup (rrelRewriteInstr rewrites) hMapRW added (fun af haf => (hAddNoRt af haf).2)
  have hExtEmp : pm11.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt11.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (rewrites.map (·.2)) pm11.exports hSt11.exportsOk.1
  have hExpEq : rewrites.foldl (init := pm11.exports) (fun exports (_, name) => Fir.Wasm.addUnique exports name) =
      (rewrites.map (·.2)).foldl Fir.Wasm.addUnique pm11.exports :=
    (List.foldl_map (f := Prod.snd) (g := Fir.Wasm.addUnique) (init := pm11.exports) (l := rewrites)).symm
  let rt12 := pm11.runtimeOperations.filter (fun op => (lookup op).isNone)
  let pm12 : Fir.Wasm.Module := {
    pm11 with
    imports := rt12.mapIdx runtimeImport
    functions := baseFns ++ #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray
    exports := rewrites.foldl (init := pm11.exports) fun exports (_, name) => Fir.Wasm.addUnique exports name
    runtimeOperations := rt12 }
  refine ⟨pm12, ?_, ?_⟩
  · rw [hMemEq]; simp only [↓reduceIte, hSpecEq]
    have hOpsEq' : (pm11.runtimeOperations.filter ResidentRelease.isRelease).foldl
        (init := pm11.runtimeOperations.filter fun op => ResidentRelease.isRelease op && (pm11.runtimeOperations.filter ResidentRelease.isRelease).contains op)
        Fir.Wasm.addUnique = ops := hOpsEq
    rw [hOpsEq']
    rw [hResNone]
    rw [hRecycle]
    rw [hDecOnceOk]; dsimp only
    have hWrapMapM' : (ops.toList.zipIdx.mapM fun (op, ord) => rrelOpFn ord op true) = .ok wrapList := hWrapMapM
    rw [hWrapMapM']
    have hArrEq : (ResidentRelease.releaseHeaderFunction :: decOnceFn :: wrapList).toArray =
        #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray :=
      Array.toList_inj.mp (by simp)
    simp [pm12, rt12, baseFns, rewrites, hArrEq, ← Array.append_assoc, hRt12Eq, hExtEmp,
      Bind.bind, Except.bind, pure, Except.pure]
  · have hNeHdrWrap : ∀ (ord : Nat), ResidentRelease.releaseHeaderName ≠ ResidentRelease.releaseName ord := by
      intro ord hEq; unfold ResidentRelease.releaseHeaderName ResidentRelease.releaseName Name.mkSimple at hEq
      injection hEq with _ hS; have hC := congrArg (fun s => (s.toList)[12]?) hS
      have hDig := nat_toDigitsCore_digits (ord + 1) ord [] (fun _ h => by cases h)
      have hHead : (Nat.repr ord).toList[0]? ≠ some 'h' := by
        cases hL : (Nat.repr ord).toList with
        | nil => simp
        | cons ch tl =>
            have hIn : ch ∈ Nat.toDigits 10 ord := by
              have : (Nat.repr ord).toList = Nat.toDigits 10 ord := by unfold Nat.repr; exact String.toList_ofList
              rw [← this, hL]; exact List.mem_cons_self
            have hR := hDig ch hIn; intro hH; simp only [List.getElem?_cons_zero, Option.some.injEq] at hH; subst hH
            exact absurd hR (by decide)
      simp only [toString, id_eq, String.toList_append] at hC
      change some 'h' = (Nat.repr ord).toList[0]? at hC
      exact hHead hC.symm
    have hNeDecWrap : ∀ (ord : Nat), ResidentRelease.decrementOnceName ≠ ResidentRelease.releaseName ord := by
      intro ord hEq; unfold ResidentRelease.decrementOnceName ResidentRelease.releaseName Name.mkSimple at hEq
      injection hEq with _ hS; have hC := congrArg (fun s => (s.toList)[4]?) hS
      simp [toString, String.toList_append] at hC
    have hWrapNd : (wrapList.map (·.name)).Nodup := by
      rw [list_nodup_iff_getElem_inj]
      intro i j hi hj hEq
      have h1 : i < ops.toList.zipIdx.length := by simp at hi; omega
      have h2 : j < ops.toList.zipIdx.length := by simp at hj; omega
      have hPi := hWrapIdx i h1 (by simpa using hi); have hPj := hWrapIdx j h2 (by simpa using hj)
      simp only [List.getElem_map] at hEq
      rw [hPi.2.1, hPj.2.1] at hEq
      have hAtI : ops.toList.zipIdx[i].2 = i := by simp [List.getElem_zipIdx]
      have hAtJ : ops.toList.zipIdx[j].2 = j := by simp [List.getElem_zipIdx]
      rw [hAtI, hAtJ] at hEq
      exact mkSimple_prefix_ord_inj "fir_release_" i j hEq
    have hAddNd : (added.map (·.name)).toList.Nodup := by
      simp only [added, Array.map_append, Array.toList_append, List.nodup_append, Array.toList_map,
        List.toList_toArray, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self, hDecOnceNm, show ResidentRelease.releaseHeaderFunction.name = ResidentRelease.releaseHeaderName from rfl]
      refine ⟨⟨by decide, trivial⟩, hWrapNd, fun a ha b hb hEq => ?_⟩
      subst hEq; obtain ⟨wf, hwf, rfl⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwf
      have hPi := hWrapIdx i (by omega) hi
      have hAtI : ops.toList.zipIdx[i].2 = i := by simp [List.getElem_zipIdx]
      rw [hPi.2.1, hAtI] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with hH | hD
      · exact hNeHdrWrap i hH.symm
      · exact hNeDecWrap i hD.symm
    exact plan1State_step_runtimeMap hVal hNoExt hSt11 (by omega) (by omega) (fun h => by omega) lookup
      (rrelRewriteInstr rewrites) hMapRW added hFns12Eq hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        simp only [added, Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at haf
        rcases haf with (rfl | rfl) | hInW
        · exact ⟨by rw [show ResidentRelease.releaseHeaderFunction.name = ResidentRelease.releaseHeaderName from rfl, coreFamilyOfName_relHdr],
            hNoC, fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩
        · exact ⟨by rw [hDecOnceNm, coreFamilyOfName_decOnce],
            hNoC, fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hInW
          have hP := hWrapIdx i (by omega) hi
          exact ⟨by rw [hP.2.1, coreFamilyOfName_release _], hNoC,
            fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have hG := hLookupSpec.1 i hi; rw [show ops[i] = op from hEqO] at hG
          have hNmEq : ResidentRelease.releaseName i = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          have hiZ : i < ops.toList.zipIdx.length := by rw [List.length_zipIdx]; exact hi
          have hiW : i < wrapList.length := by rw [hWrapLen]; exact hiZ
          have hP := hWrapIdx i hiZ hiW
          have hAtI : ops.toList.zipIdx[i]'hiZ = (ops[i], i) := by simp [List.getElem_zipIdx]
          rw [hAtI] at hP
          refine ⟨wrapList[i]'hiW, ?_, hP.2.1, by rw [← hEqO]; exact hP.2.2.1⟩
          simp only [added, Array.toList_append, List.mem_append]; exact Or.inr (List.getElem_mem hiW)
        · rw [hLookupSpec.2 op hInO] at hL; cases hL)
      (fun _ h => by omega) (fun _ h => by omega) rfl
      (fun op hOpM => by
        by_cases hK11 : plan1Keep 11 op = true
        · have hIn11 : op ∈ pm11.runtimeOperations.toList := by
            rw [hSt11.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOpM, hK11⟩
          cases hRel : ResidentRelease.isRelease op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn11, hRel⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hLookupSpec.1 i hi; rw [show ops[i] = op from hEqO] at hG
              rw [hK11, hG]; simp [plan1Keep, hRel]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hRel]
              rw [hK11, hLookupSpec.2 op hNot]; simp only [plan1Keep, hRel] at hK11 ⊢; simpa [plan1Keep] using hK11
        · have hK11F : plan1Keep 11 op = false := Bool.eq_false_iff.mpr hK11
          rw [hK11F, Bool.false_and]
          have hStep12 : plan1Keep 12 op = (plan1Keep 11 op && !ResidentRelease.isRelease op) := by
            simp only [plan1Keep, Nat.reduceLeDiff, ↓reduceIte, Bool.and_true]
          rw [hStep12, hK11F, Bool.false_and])
      rfl (by simp only [pm12, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm12, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; simp only [added, Array.map_append, Array.toList_append, List.mem_append]; right
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          obtain ⟨i, hi, hQEq⟩ := List.mem_iff_getElem.mp hq
          have hP := hWrapIdx i hi (by omega); rw [hQEq] at hP
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨wrapList[i]'(by omega), List.getElem_mem _, hP.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm12], fun _ h => by simp at h⟩
      ⟨Or.inr hMem11, fun _ => hMem11⟩
      (fun res hNewS _ _ hMemR _ af haf => by
        have hFns12 : pm12.functions =
            (pm11.functions.map fun fn => { fn with body := fn.body.map (rrelRewriteInstr rewrites) }) ++ added := hFns12Eq
        have hExt12 : ∀ f ∈ added.toList, f ∈ (pm12.functions.extract (m.functions.size + 1) pm12.functions.size).toList := by
          intro f hf; rw [hFns12]
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          have hPre := hSt11.prefixSizeLe
          refine ⟨pm11.functions.size - (m.functions.size + 1) + k,
            by rw [Array.size_extract, Array.size_append, Array.size_map]; simp at hk; omega, ?_⟩
          rw [Array.getElem_extract, Array.getElem_append_right (by simp; omega)]
          have hIdxK : m.functions.size + 1 + (pm11.functions.size - (m.functions.size + 1) + k) -
              (pm11.functions.map fun fn => { fn with body := fn.body.map (rrelRewriteInstr rewrites) }).size = k := by simp; omega
          simp only [hIdxK, Array.getElem_toList]
        have hRecInNew12 : { recFn with body := recFn.body.map (rrelRewriteInstr rewrites) } ∈
            (pm12.functions.extract (m.functions.size + 1) pm12.functions.size).toList := by
          rw [hFns12]
          obtain ⟨k, hk, hREq⟩ := List.mem_iff_getElem.mp hRecIn
          have hkLt : m.functions.size + 1 + k < pm11.functions.size := by simp at hk; omega
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          refine ⟨k, by rw [Array.size_extract, Array.size_append, Array.size_map]; omega, ?_⟩
          rw [Array.getElem_extract, Array.getElem_append_left (by simp; exact hkLt), Array.getElem_map]
          have hGet := hREq.symm; rw [Array.getElem_toList, Array.getElem_extract] at hGet; simp [hGet]
        have hHdrCS : res.checkIndex.callSignature? (.declaration ResidentRelease.releaseHeaderName) =
            some ResidentRelease.releaseHeaderFunction.signature :=
          hNewS ResidentRelease.releaseHeaderFunction (hExt12 _ (by simp [added]))
        have hDecCS : res.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
            some { params := #[.tobject, .uint32], results := #[] } := by
          have hCS := hNewS decOnceFn (hExt12 _ (by simp [added]))
          rw [hDecOnceNm, hDecOnceSig] at hCS; exact hCS
        have hRecCS : res.checkIndex.callSignature? (.declaration ResidentAllocator.recycleName) =
            some (ResidentAllocator.recycleFunction 0).signature := by
          have hCS := hNewS _ hRecInNew12
          have hRecSigEq : (ResidentAllocator.recycleFunction 0).signature = { params := #[.uint32], results := #[] } := by
            simp [Function.signature, ResidentAllocator.recycleFunction]
          rw [hRecSigEq, ← hRecNm]
          exact hCS.trans (congrArg some hRecSig)
        simp only [added, Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at haf
        rcases haf with (rfl | rfl) | hInW
        · exact validateFunction_releaseHeader res (hMemR (by simp [pm12, hMem11]))
        · exact validateFunction_decrementOnce res pm11.closureDescriptors true af
            (hMemR (by simp [pm12, hMem11])) hHdrCS hDecCS (fun _ => hRecCS) hDecOnceOk
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hInW
          have hP := hWrapIdx i (by omega) hi
          exact validateFunction_releaseOp res _ _ true _ (hMemR (by simp [pm12, hMem11]))
            hDecCS hHdrCS (fun _ => hRecCS) hP.1)
      (fun h => by omega) (fun h => by omega)

/-- Stage 12 → 13: `.tagSetters`. -/
theorem plan1_step_tagSetters
    (m pm12 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt12 : Plan1State m pm12 12) :
    ∃ pm13,
      rlApplyStep false .tagSetters pm12 = .ok pm13 ∧
      Plan1State m pm13 13 := by
  unfold rlApplyStep rlTransform ResidentMutation.internalizeTagSetters
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  have hMem12 : pm12.memory = some ResidentRuntime.residentMemory := hSt12.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm12.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem12]; decide
  let ops := pm12.runtimeOperations.filter ResidentMutation.isTagSetter
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm12.runtimeOperations _ (plan1State_rtOpsNodup hSt12)
  let buildFn : RuntimeOp × Nat → Except ResidentMutation.LinkError rmutBinding := fun (operation, ordinal) => do
    let name := ResidentMutation.tagSetterName ordinal
    if pm12.imports.any (·.declaration? == some name) ||
        pm12.functions.any (·.name == name) || pm12.exports.contains name then
      throw (.reservedDeclaration name)
    return rmutBindingMk operation name (← ResidentMutation.tagSetterFunction ordinal operation)
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rmutBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentMutation.tagSetterName p.2 ∧
          (∃ tag, p.1 = .setTag tag ∧ ResidentMutation.tagSetterFunction p.2 (.setTag tag) = .ok fn) ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_noExtra hSt12 (plan1ExtraInc_false_of_ge11 m (by omega)) op hOpIn.1
      have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
      cases op with
      | setTag tag =>
          have hTagLt : tag < UInt32.size := hC
          have hTagNotGe : ¬ tag ≥ UInt32.size := by omega
          have hFnOk : ∃ fn, ResidentMutation.tagSetterFunction ord (.setTag tag) = .ok fn ∧
              fn.name = ResidentMutation.tagSetterName ord ∧ fn.signature = (RuntimeOp.setTag tag).signature := by
            unfold ResidentMutation.tagSetterFunction
            simp only [RuntimeOp.abiWellFormed, hTagNotGe, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
            exact ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature]⟩
          obtain ⟨fn, hFn, hFNm, hFSig⟩ := hFnOk
          have hFr := plan1State_name_fresh hSt12 hVal hSrcZero (ResidentMutation.tagSetterName ord)
            (by rw [coreFamilyOfName_tagSetter ord]; omega)
          refine ⟨rmutBindingMk (.setTag tag) (ResidentMutation.tagSetterName ord) fn, ?_, rfl, rfl, ⟨tag, rfl, hFn⟩, hFNm, hFSig⟩
          dsimp only [buildFn]; rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure]
      | _ => simp [ResidentMutation.isTagSetter] at hOpIn)
  let bindings : Array rmutBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rmutBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentMutation.tagSetterName i ∧
          (∃ tag, ops[i] = .setTag tag ∧ ResidentMutation.tagSetterFunction i (.setTag tag) = .ok fn) ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_set_tag_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rmutBindingMk op _ _ => op) (match b with | rmutBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rmutBindingMk op _ _ => op)
    (fun b => match b with | rmutBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rmutRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  let baseFns := pm12.functions.map fun f => { f with body := f.body.map (rmutRewriteInstr names) }
  let added := bindings.map fun b => match b with | rmutBindingMk _ _ fn => fn
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
    obtain ⟨tag, _, hFn⟩ := hP.2.2.1
    exact noCacheGlobal_and_noRt_rmut_tagSetter m.cacheGlobalCount i tag f hFn
  have hRtEq : Fir.Wasm.collectRuntimeOps (baseFns ++ added) = pm12.runtimeOperations.filter (fun op => (names.get? op).isNone) :=
    collectRuntimeOps_plan1_after_map hSt12 names.get? (rmutRewriteInstr names) hMapRW added (fun af haf => (hAddNoRt af haf).2)
  have hExtEmp : pm12.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt12.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm)
    pm12.exports hSt12.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rmutBindingMk _ nm _ => nm)) pm12.exports =
      (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm12.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt13 := pm12.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm13 : Fir.Wasm.Module := {
    pm12 with
    imports := rt13.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rmutBindingMk _ nm _ => nm)) pm12.exports
    runtimeOperations := rt13 }
  have hIntOk : rmutInternalizeBindings bindings pm12 = .ok pm13 := by
    have hRun : ∃ out, rmutInternalizeBindings bindings pm12 = .ok out ∧ out = pm13 := by
      unfold rmutInternalizeBindings
      have hNamesEq13 : ∀ (g : Std.HashMap RuntimeOp Name → rmutBinding → Std.HashMap RuntimeOp Name),
          (∀ acc o n f, g acc (rmutBindingMk o n f) = acc.insert o n) →
          bindings.foldl g (Std.HashMap.emptyWithCapacity bindings.size) = names := by
        intro g hg; dsimp only [names]; congr 1; funext acc b; rcases b with ⟨o, n, f⟩; exact hg acc o n f
      rw [hNamesEq13 _ (fun _ _ _ _ => rfl)]
      simp only [Bind.bind]
      apply exists_except_forIn_bind (P := fun pre fns => fns = baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray)
      · simp [baseFns]
      · intro pre b suf fns hEq hP
        subst hP
        have hbIn : b ∈ bindings.toList := by rw [hEq]; simp
        obtain ⟨i, hi, hBEq⟩ := List.mem_iff_getElem.mp hbIn
        have hPi := hBIdx i (by rw [← hBsSz]; simpa using hi) hi
        simp only [Array.getElem_toList] at hBEq
        rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hPi hBEq; subst hBEq
        have hNotAny : (baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray).any (·.name == n) = false := by
          rw [← Array.any_toList, Array.toList_append, List.any_append, Bool.or_eq_false_iff]
          constructor
          · cases hA : baseFns.toList.any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                rw [show baseFns.toList = pm12.functions.toList.map (fun g => { g with body := g.body.map (rmutRewriteInstr names) }) from Array.toList_map] at hfn
                obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
                have hFr := plan1State_name_fresh hSt12 hVal hSrcZero n (by rw [hPi.2.1, coreFamilyOfName_tagSetter i]; omega)
                have hT : pm12.functions.any (·.name == n) = true := by rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, hEqN⟩
                rw [hT] at hFr; cases hFr.2.1
          · cases hA : (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hfn
                have hNdEq := hNmNd; rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hNdEq
                have hMemPre : b0 ∈ bindings.toList := by rw [hEq]; exact List.mem_append_left _ hb0
                obtain ⟨j, hj, hJEq⟩ := List.mem_iff_getElem.mp hMemPre
                have hPj := hBIdx j (by rw [← hBsSz]; simpa using hj) hj
                simp only [Array.getElem_toList] at hJEq
                rcases hBj : bindings[j] with ⟨oj, nj, fj⟩; rw [hBj] at hPj hJEq; subst hJEq
                have hNmEq : nj = n := by rw [← hPj.2.2.2.1]; exact beq_iff_eq.mp hEqN
                exact absurd (hNmEq ▸ List.mem_map.mpr ⟨rmutBindingMk oj nj fj, hb0, rfl⟩)
                  (fun hM => hNdEq.2.2 n hM n List.mem_cons_self rfl)
        refine ⟨(baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray).push f,
          by simp only [hNotAny, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure],
          by apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc]⟩
      · intro res hRes
        have hResEq : res = baseFns ++ added := by rw [hRes]; congr 1; apply Array.toList_inj.mp; simp [added]
        rw [hResEq]
        exact ⟨pm13, by simp [pm13, rt13, hRtEq, hExtEmp, pure, Except.pure], rfl⟩
    obtain ⟨out, hOut, rfl⟩ := hRun; exact hOut
  refine ⟨pm13, ?_, ?_⟩
  · rw [hMemEq]; simp only [↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, ⟨tag, hTagEq, hFn⟩, _⟩ := hP
      have hFr := plan1State_name_fresh hSt12 hVal hSrcZero (ResidentMutation.tagSetterName i)
        (by rw [coreFamilyOfName_tagSetter i]; omega)
      rw [hFr.1, hFr.2.1, hFr.2.2, hTagEq]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    rw [hIntOk]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hEq : (added.map (·.name)).toList = bindings.toList.map (fun b => match b with | rmutBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      rw [hEq]; exact hNmNd
    exact plan1State_step_runtimeMap hVal hNoExt hSt12 (by omega) (by omega) (fun h => by omega) names.get?
      (rmutRewriteInstr names) hMapRW added rfl hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
        exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_tagSetter i], hNoC,
          fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩; rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun _ h => by omega) (fun _ h => by omega) rfl
      (fun op hOpM => by
        by_cases hK12 : plan1Keep 12 op = true
        · have hIn12 : op ∈ pm12.runtimeOperations.toList := by
            rw [hSt12.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOpM, hK12⟩
          cases hTS : ResidentMutation.isTagSetter op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn12, hTS⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK12, hG]; simp [plan1Keep, hTS]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hTS]
              rw [hK12, hNamesSpec.2 op hNot]; simp only [plan1Keep, hTS] at hK12 ⊢; simpa [plan1Keep] using hK12
        · have hK12F : plan1Keep 12 op = false := Bool.eq_false_iff.mpr hK12
          rw [hK12F, Bool.false_and]
          have hStep13 : plan1Keep 13 op = (plan1Keep 12 op && !ResidentMutation.isTagSetter op) := by
            simp only [plan1Keep, Nat.reduceLeDiff, ↓reduceIte, Bool.and_true]
          rw [hStep13, hK12F, Bool.false_and])
      rfl (by simp only [pm13, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm13, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm13], fun _ h => by simp at h⟩
      ⟨Or.inr hMem12, fun _ => hMem12⟩
      (fun res _ _ _ hMemR _ af haf => by
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        obtain ⟨tag, _, hFn⟩ := hP.2.2.1
        exact validateFunction_tagSetter res i tag f (hMemR (by simp [pm13, hMem12])) hFn)
      (fun h => by omega) (fun h => by omega)

/-- Every function in `ResidentAllocator.functions frontierIdx` contains zero runtime operations. -/
theorem allocator_functions_noRuntimeOp (frontierIdx : Nat) :
    ∀ f ∈ (ResidentAllocator.functions frontierIdx).toList, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
  have hDec : ((ResidentAllocator.functions 0).toList.all fun f => f.body.all noRuntimeOpBool) = true := by
    decide +kernel
  have hNormEq : ∀ f ∈ (ResidentAllocator.functions frontierIdx).toList,
      ∃ f0 ∈ (ResidentAllocator.functions 0).toList,
        normRemapInstrs id f.body = normRemapInstrs (fun _ => frontierIdx) f0.body := by
    intro f hf
    simp only [ResidentAllocator.functions, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ResidentAllocator.frontierFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.setFrontierFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.rewindFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.allocateFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.recycleFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.oomTrapFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.store8Function, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.store16Function, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.store32Function, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.store64Function, by simp [ResidentAllocator.functions], rfl⟩
  intro f hf i hi
  obtain ⟨f0, hf0, hN⟩ := hNormEq f hf
  have hAll0 := List.all_eq_true.mp hDec f0 hf0
  exact noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq (fun _ => frontierIdx) f.body f0.body hN hAll0) i hi)

theorem except_mapError_eq_ok {ε1 ε2 α : Type} {f : ε1 → ε2} {x : Except ε1 α} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x with
  | error _ => simp [Except.mapError] at h
  | ok a => simp only [Except.mapError, Except.ok.injEq] at h; rw [h]

theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem except_if_throw_left {ε α : Type} {c : Prop} [Decidable c] {e : ε}
    {k : PUnit → Except ε α} {rest : Except ε α} {v : α}
    (h : (if c then (throw e >>= k) else rest) = .ok v) : ¬ c ∧ rest = .ok v := by
  by_cases hc : c
  · simp [hc, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · exact ⟨hc, by simpa [hc] using h⟩

theorem except_if_throw_right {ε α : Type} {c : Prop} [Decidable c] {e : ε}
    {k : PUnit → Except ε α} {rest : Except ε α} {v : α}
    (h : (if c then rest else (throw e >>= k)) = .ok v) : c ∧ rest = .ok v := by
  by_cases hc : c
  · exact ⟨hc, by simpa [hc] using h⟩
  · simp [hc, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem except_if_err_left {ε α : Type} {c : Prop} [Decidable c] {e : ε}
    {rest : Except ε α} {v : α}
    (h : (if c then throw e else rest) = .ok v) : ¬ c ∧ rest = .ok v := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
  · exact ⟨hc, by simpa [hc] using h⟩

theorem except_if_err_right {ε α : Type} {c : Prop} [Decidable c] {e : ε}
    {rest : Except ε α} {v : α}
    (h : (if c then rest else throw e) = .ok v) : c ∧ rest = .ok v := by
  by_cases hc : c
  · exact ⟨hc, by simpa [hc] using h⟩
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

/-- Any function whose body has `NoRuntimeOpInstr` is preserved verbatim across
`rlApplyPersistentPlan` on any closed module (where `externals = #[]` and `steps.count .getTag ≤ 1`). -/
theorem applyPersistentPlan_preserves_noRtFn
    (steps : Array ResidentLinker.Step) (m m2 : Fir.Wasm.Module)
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hImps : m.imports = m.runtimeOperations.mapIdx runtimeImport)
    (hCountGT : steps.toList.count .getTag ≤ 1)
    (hPlan : rlApplyPersistentPlan steps m = .ok m2)
    (i : Nat) (h1 : i < m.functions.size) (h2 : i < m2.functions.size)
    (hNoRt : ∀ j ∈ m.functions[i].body, NoRuntimeOpInstr j) :
    m2.functions[i] = m.functions[i] := by
  have hNoExtDecl : m.imports.filterMap (·.declaration?) = #[] := by
    rw [hImps]; exact runtimeImports_filterMap_decl _
  unfold rlApplyPersistentPlan at hPlan
  by_cases hEmp : steps.isEmpty = true
  · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPlan
    subst hPlan; rfl
  · have hEmpF : steps.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hPlan
    by_cases hPr : m.functions.any (·.name == rlRewriteProbeName) = true
    · simp [hPr, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hPlan
    · have hPrF : m.functions.any (·.name == rlRewriteProbeName) = false := Bool.eq_false_iff.mpr hPr
      simp only [hPrF, Bool.false_eq_true, ↓reduceIte, hNoExtDecl, Array.filter_empty,
        Array.map_empty, Array.append_empty] at hPlan
      obtain ⟨planned, _, hPlan⟩ := except_bind_eq_ok hPlan
      have ⟨_, hPlan⟩ := except_if_throw_right hPlan
      obtain ⟨_, _, hPlan⟩ := except_bind_eq_ok hPlan
      have ⟨_, hPlan⟩ := except_if_throw_right hPlan
      obtain ⟨callRewrites, hCR, hPlan⟩ := except_bind_eq_ok hPlan
      have hDeclNone : ∀ c, callRewrites.get? (.declaration c) = none := by
        have hInv : ∀ (xs : List ((CallTarget × Instruction) × Nat))
            (acc res : Std.HashMap CallTarget (List Instruction))
            (step : ((CallTarget × Instruction) × Nat) → Std.HashMap CallTarget (List Instruction) →
              Except Source.CompileError (ForInStep (Std.HashMap CallTarget (List Instruction)))),
            (∀ t ins idx a a', step ((t, ins), idx) a = .ok (.yield a') → (∃ op, t = .runtime op) →
              (∀ c, a.get? (.declaration c) = none) → ∀ c, a'.get? (.declaration c) = none) →
            (∀ p a v, step p a ≠ .ok (.done v)) →
            (∀ p ∈ xs, ∃ op, p.1.1 = .runtime op) →
            (∀ c, acc.get? (.declaration c) = none) →
            ForIn.forIn (m := Except Source.CompileError) xs acc step = .ok res →
            ∀ c, res.get? (.declaration c) = none := by
          intro xs; induction xs with
          | nil => intro acc res _ _ _ _ hA hF; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact hA
          | cons hd tl ih =>
              intro acc res step hStep hNoDone hAll hA hF
              rcases hd with ⟨⟨t, ins⟩, idx⟩
              rw [List.forIn_cons] at hF; simp only [Bind.bind, Except.bind] at hF
              cases h1 : step ((t, ins), idx) acc with
              | error _ => rw [h1] at hF; cases hF
              | ok st =>
                  cases st with
                  | done v => exact absurd h1 (hNoDone _ _ v)
                  | yield acc' =>
                      rw [h1] at hF; dsimp only at hF
                      exact ih acc' res step hStep hNoDone (fun p hp => hAll p (List.mem_cons_of_mem _ hp))
                        (hStep t ins idx acc acc' h1 (hAll ((t, ins), idx) List.mem_cons_self) hA) hF
        have hIte : ∀ {P : Prop} [Decidable P] {x y z : Std.HashMap CallTarget (List Instruction)},
            (if P then (pure (ForInStep.yield x) : Except Source.CompileError _) else pure (ForInStep.yield y)) = .ok (.yield z) →
            z = x ∨ z = y := fun {P} _ {x y z} h => by
          by_cases hP : P <;> simp [hP, pure, Except.pure] at h <;> simp [h]
        have hIteDone : ∀ {P : Prop} [Decidable P] {x y v : Std.HashMap CallTarget (List Instruction)},
            (if P then (pure (ForInStep.yield x) : Except Source.CompileError _) else pure (ForInStep.yield y)) ≠ .ok (.done v) :=
          fun {P} _ _ _ _ h => by by_cases hP : P <;> simp [hP, pure, Except.pure] at h
        rw [← Array.forIn_toList] at hCR
        exact hInv _ {} callRewrites _
          (fun t ins idx a a' h1 ⟨op, hOp⟩ hA c => by
            subst hOp; dsimp only at h1
            cases ins with
            | block lbl bd =>
                dsimp only at h1
                have ⟨_, h1⟩ := except_if_throw_right h1
                rcases hIte h1 with rfl | rfl
                · exact hA c
                · rw [Std.HashMap.get?_insert]
                  have hNe : (CallTarget.runtime op == CallTarget.declaration c) = false := rfl
                  rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hA c
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h1)
          (fun p a v h1 => by
            rcases p with ⟨⟨t, ins⟩, idx⟩; dsimp only at h1
            cases ins with
            | block lbl bd =>
                dsimp only at h1; have ⟨_, h1⟩ := except_if_throw_right h1
                exact hIteDone h1
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h1)
          (fun p hp => by
            obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hp
            have hSzZ : (((m.runtimeOperations.map CallTarget.runtime).zip
                planned.functions[(m.functions.map fun f => { f with body := [] }).size]!.body.toArray).zipIdx).toList.length =
                min m.runtimeOperations.size
                  planned.functions[(m.functions.map fun f => { f with body := [] }).size]!.body.toArray.size := by
              simp only [Array.length_toList, Array.size_zipIdx, Array.size_zip, Array.size_map]
            rw [hSzZ] at hk
            have hk1 : k < m.runtimeOperations.size := by omega
            have hk2 : k < ((m.runtimeOperations.map CallTarget.runtime).zip
                planned.functions[(m.functions.map fun f => { f with body := [] }).size]!.body.toArray).size := by
              simp only [Array.size_zip, Array.size_map]; simp only [Array.size_map] at hk; exact hk
            rw [← hEq]
            exact ⟨m.runtimeOperations[k], by
              rw [Array.getElem_toList, Array.getElem_zipIdx, Array.getElem_zip, Array.getElem_map]⟩)
          (fun _ => by simp) hCR
      obtain ⟨_, _, hPlan⟩ := except_bind_eq_ok hPlan
      obtain ⟨rewFns, hMapM, hPlan⟩ := except_bind_eq_ok hPlan
      simp only [pure, Except.pure, Except.ok.injEq] at hPlan
      let plan : rlRewritePlan := rlRewritePlanMk callRewrites (rlAvailableCallSiteRewrites steps m)
      have hMapMList : ∀ (xs ys : List Function),
          xs.mapM (rlRewriteFunctionBatch plan) = .ok ys →
          ys.length = xs.length ∧ ∀ (j : Nat) (hj1 : j < xs.length) (hj2 : j < ys.length),
            rlRewriteFunctionBatch plan xs[j] = .ok ys[j] := by
        intro xs; induction xs with
        | nil =>
            intro ys hL; simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hL; subst hL
            exact ⟨rfl, fun _ hj1 _ => by cases hj1⟩
        | cons hd tl ih =>
            intro ys hL; simp only [List.mapM_cons, Bind.bind, Except.bind] at hL
            cases h1 : rlRewriteFunctionBatch plan hd with
            | error _ => rw [h1] at hL; cases hL
            | ok y =>
                rw [h1] at hL
                cases h2 : tl.mapM (rlRewriteFunctionBatch plan) with
                | error _ => rw [h2] at hL; cases hL
                | ok ys' =>
                    rw [h2] at hL; simp only [pure, Except.pure, Except.ok.injEq] at hL; subst hL
                    have ⟨hLen, hAt⟩ := ih ys' h2
                    refine ⟨by simp [hLen], fun j hj1 hj2 => ?_⟩
                    cases j with
                    | zero => exact h1
                    | succ j' => exact hAt j' (by simp at hj1; omega) (by simp at hj2; omega)
      have hRewList : ∃ ys : List Function,
          m.functions.toList.mapM (rlRewriteFunctionBatch plan) = .ok ys ∧ rewFns = ys.toArray := by
        rw [Array.mapM_eq_mapM_toList] at hMapM
        cases hL : m.functions.toList.mapM (rlRewriteFunctionBatch plan) with
        | error e => rw [hL] at hMapM; simp [Functor.map, Except.map] at hMapM
        | ok ys => rw [hL] at hMapM; simp only [Functor.map, Except.map, Except.ok.injEq] at hMapM; exact ⟨ys, rfl, hMapM.symm⟩
      obtain ⟨ys, hL, hRewEq⟩ := hRewList
      obtain ⟨hYsLen, hYsAt⟩ := hMapMList _ _ hL
      have hSzRew : rewFns.size = m.functions.size := by rw [hRewEq]; simpa using hYsLen
      have hAtRew : rlRewriteFunctionBatch plan m.functions[i] = .ok (rewFns[i]'(by omega)) := by
        have hYsLt : i < ys.length := by rw [hYsLen]; simpa using h1
        have hG := hYsAt i (by simpa using h1) hYsLt
        subst hRewEq; simpa using hG
      have hBatchId : rlRewriteFunctionBatch plan m.functions[i] = .ok m.functions[i] := by
        unfold rlRewriteFunctionBatch
        have hCSNoRef : ∀ rw ∈ rlAvailableCallSiteRewrites steps m, rw.conditionalResultRefinement? = none := by
          intro rw hrw
          rw [availableCallSiteRewrites_of_no_externals steps m hNoExtDecl hCountGT] at hrw
          split at hrw
          · have hMemL : rw ∈ [rrGetTagCallSiteRewrite] := Array.mem_toList_iff.mpr hrw
            simp only [List.mem_singleton] at hMemL; subst hMemL; rfl
          · simp at hrw
        have hCallsFalse : ∀ (ins : Instruction), NoRuntimeOpInstr ins →
            rcsInstructionCalls (.runtime .getTag) ins = false := by
          intro ins; induction hSzI : sizeOf ins using Nat.strongRecOn generalizing ins with
          | _ szI ihI =>
              subst hSzI; intro hNI; cases ins with
              | call t => cases t with
                  | declaration _ => unfold rcsInstructionCalls; rfl
                  | runtime _ => unfold NoRuntimeOpInstr at hNI; cases hNI
              | block l b =>
                  unfold rcsInstructionCalls; unfold NoRuntimeOpInstr at hNI
                  cases hA : b.any (rcsInstructionCalls (.runtime .getTag)) with
                  | false => rfl
                  | true =>
                      obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                      have hLT := List.sizeOf_lt_of_mem hx
                      rw [ihI (sizeOf x) (by simp +arith; omega) x rfl (hNI x hx)] at hX; cases hX
              | loop l b =>
                  unfold rcsInstructionCalls; unfold NoRuntimeOpInstr at hNI
                  cases hA : b.any (rcsInstructionCalls (.runtime .getTag)) with
                  | false => rfl
                  | true =>
                      obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                      have hLT := List.sizeOf_lt_of_mem hx
                      rw [ihI (sizeOf x) (by simp +arith; omega) x rfl (hNI x hx)] at hX; cases hX
              | ifElse t e =>
                  unfold rcsInstructionCalls; unfold NoRuntimeOpInstr at hNI
                  have hT : t.any (rcsInstructionCalls (.runtime .getTag)) = false := by
                    cases hA : t.any (rcsInstructionCalls (.runtime .getTag)) with
                    | false => rfl
                    | true =>
                        obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                        have hLT := List.sizeOf_lt_of_mem hx
                        rw [ihI (sizeOf x) (by simp +arith; omega) x rfl (hNI.1 x hx)] at hX; cases hX
                  have hE : e.any (rcsInstructionCalls (.runtime .getTag)) = false := by
                    cases hA : e.any (rcsInstructionCalls (.runtime .getTag)) with
                    | false => rfl
                    | true =>
                        obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                        have hLT := List.sizeOf_lt_of_mem hx
                        rw [ihI (sizeOf x) (by simp +arith; omega) x rfl (hNI.2 x hx)] at hX; cases hX
                  simp [hT, hE]
              | _ => unfold rcsInstructionCalls; rfl
        have hResId : ResidentCallSite.reserveLocals (rlAvailableCallSiteRewrites steps m) m.functions[i] = .ok m.functions[i] := by
          unfold ResidentCallSite.reserveLocals
          rw [availableCallSiteRewrites_of_no_externals steps m hNoExtDecl hCountGT]
          split
          · dsimp only; rw [← Array.forIn_toList]
            have hNoGTCall : m.functions[i].body.any (rcsInstructionCalls (.runtime .getTag)) = false := by
              cases hA : m.functions[i].body.any (rcsInstructionCalls (.runtime .getTag)) with
              | false => rfl
              | true =>
                  obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                  rw [hCallsFalse x (hNoRt x hx)] at hX; cases hX
            simp only [rrGetTagCallSiteRewrite, List.forIn_cons, List.forIn_nil,
              Bind.bind, Except.bind, pure, Except.pure, hNoGTCall, Bool.false_eq_true,
              ↓reduceIte, Array.append_empty]
          · dsimp only; rw [← Array.forIn_toList]
            simp [List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]
        have hBodyId : ∀ (xs : List Instruction), (∀ j ∈ xs, NoRuntimeOpInstr j) →
            rlRewriteInstructionsBatch plan xs = xs := by
          intro xs; induction hSzX : sizeOf xs using Nat.strongRecOn generalizing xs with
          | _ szX ihX =>
              subst hSzX; intro hNR; cases xs with
              | nil => unfold rlRewriteInstructionsBatch; rfl
              | cons hd tl =>
                  have hSp : rlRewriteInstructionsBatch plan (hd :: tl) =
                      rlRewriteInstructionBatch plan hd ++ rlRewriteInstructionsBatch plan tl := by
                    conv => lhs; unfold rlRewriteInstructionsBatch
                    rw [List.flatMap_cons]
                    conv => rhs; arg 2; unfold rlRewriteInstructionsBatch
                  rw [hSp, ihX (sizeOf tl) (by simp +arith) tl rfl (fun j hj => hNR j (List.mem_cons_of_mem _ hj))]
                  have hHd := hNR hd List.mem_cons_self
                  cases hd with
                  | call t =>
                      cases t with
                      | declaration c =>
                          unfold rlRewriteInstructionBatch
                          rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?]
                          change Option.getD (callRewrites.get? (.declaration c)) _ ++ tl = _
                          rw [hDeclNone c]; rfl
                      | runtime op => unfold NoRuntimeOpInstr at hHd; cases hHd
                  | block l b =>
                      unfold rlRewriteInstructionBatch; unfold NoRuntimeOpInstr at hHd
                      have hB := ihX (sizeOf b) (by simp +arith) b rfl hHd
                      rw [hB]; rfl
                  | loop l b =>
                      unfold rlRewriteInstructionBatch; unfold NoRuntimeOpInstr at hHd
                      have hB := ihX (sizeOf b) (by simp +arith) b rfl hHd
                      rw [hB]; rfl
                  | ifElse t e =>
                      unfold rlRewriteInstructionBatch; unfold NoRuntimeOpInstr at hHd
                      have hT := ihX (sizeOf t) (by simp +arith) t rfl hHd.1
                      have hE := ihX (sizeOf e) (by simp +arith) e rfl hHd.2
                      rw [hT, hE]; rfl
                  | _ => unfold rlRewriteInstructionBatch; rfl
        dsimp only [plan]
        rw [refineFunctionLocals_eq_self_of_no_refinement _ _ hCSNoRef, hResId]
        simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
        split
        · rfl
        · rw [hBodyId m.functions[i].body hNoRt]
      rw [hBatchId, Except.ok.injEq] at hAtRew
      subst hPlan; dsimp only
      rw [Array.getElem_append_left (by omega), ← hAtRew]

theorem foldl_addUnique_mem_of_mem {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (acc : Array α) (e : α) (he : e ∈ acc.toList) :
    e ∈ (xs.foldl Fir.Wasm.addUnique acc).toList := by
  induction xs generalizing acc with
  | nil => exact he
  | cons a tl ih =>
      rw [List.foldl_cons]; apply ih
      unfold Fir.Wasm.addUnique
      split
      · exact he
      · rw [Array.toList_push, List.mem_append]; exact Or.inl he

theorem array_foldl_addUnique_mem_of_mem {α β : Type} [BEq α] [LawfulBEq α]
    (xs : Array β) (f : β → α) (acc : Array α) (e : α) (he : e ∈ acc.toList) :
    e ∈ (xs.foldl (fun a b => Fir.Wasm.addUnique a (f b)) acc).toList := by
  rw [← Array.foldl_toList, ← List.foldl_map (f := f) (g := Fir.Wasm.addUnique)]
  exact foldl_addUnique_mem_of_mem (xs.toList.map f) acc e he

theorem list_foldl_addUnique_mem_of_mem {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List β) (f : β → α) (acc : Array α) (e : α) (he : e ∈ acc.toList) :
    e ∈ (xs.foldl (fun a b => Fir.Wasm.addUnique a (f b)) acc).toList := by
  rw [← List.foldl_map (f := f) (g := Fir.Wasm.addUnique)]
  exact foldl_addUnique_mem_of_mem (xs.map f) acc e he

theorem mem_extract_of_map_append {fns : Array Function} {mSz : Nat} {g : Function → Function}
    {extra : Array Function} {f : Function}
    (hf : f ∈ (fns.extract mSz fns.size).toList) (hFix : g f = f) :
    f ∈ (((fns.map g) ++ extra).extract mSz ((fns.map g) ++ extra).size).toList := by
  obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hf
  have hk' : k < fns.size - mSz := by simpa [Array.size_extract] using hk
  have hLt : mSz + k < fns.size := by omega
  have hAt : fns[mSz + k] = f := by simpa [Array.getElem_extract] using hEq
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  refine ⟨k, by simp only [Array.size_extract, Array.size_append, Array.size_map]; omega, ?_⟩
  rw [Array.getElem_extract, Array.getElem_append_left (by simp; exact hLt), Array.getElem_map, hAt, hFix]

theorem rlApplyStep_allocator_inv (a b : Fir.Wasm.Module)
    (h : rlApplyStep false .allocator a = .ok b) :
    b.functions = a.functions ++ ResidentAllocator.functions (a.cacheGlobalCount + a.globals.size) ∧
    b.globals = a.globals.push rprHeapStartGlobal ∧
    b.exports = a.exports ++ ResidentAllocator.helperNames := by
  unfold rlApplyStep rlTransform at h
  have h := except_mapError_eq_ok h
  unfold ResidentAllocator.install at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hMem : a.memory with
  | none =>
      rw [hMem] at h; simp only [Bind.bind, Except.bind, pure, Except.pure] at h
      obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨rfl, rfl, rfl⟩
  | some mem =>
      rw [hMem] at h; dsimp only at h
      have ⟨_, h⟩ := except_if_throw_right h
      simp only [Bind.bind, Except.bind, pure, Except.pure] at h
      obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨rfl, rfl, rfl⟩

theorem rlApplyStep_plan1_exports_mono (s : ResidentLinker.Step) (a b : Fir.Wasm.Module)
    (hs : s ∈ ([.getTag, .isShared, .readProjections, .allocator,
      .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters] : List ResidentLinker.Step))
    (h : rlApplyStep false s a = .ok b) :
    ∀ e ∈ a.exports.toList, e ∈ b.exports.toList := by
  have hAddU : ∀ (acc : Array Name) (x e : Name), e ∈ acc.toList → e ∈ (Fir.Wasm.addUnique acc x).toList := by
    intro acc x e he; unfold Fir.Wasm.addUnique; split
    · exact he
    · rw [Array.toList_push, List.mem_append]; exact Or.inl he
  have hRRBindExp : ∀ (bindings : Array rrRuntimeBinding) (mod out : Fir.Wasm.Module),
      rrInternalizeOpsUnchecked bindings mod = .ok out → ∀ e ∈ mod.exports.toList, e ∈ out.exports.toList := by
    intro bindings mod out hB e he
    unfold rrInternalizeOpsUnchecked at hB
    by_cases hEmp : bindings.isEmpty = true
    · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hB; subst hB; exact he
    · have hEmpF : bindings.isEmpty = false := Bool.eq_false_iff.mpr hEmp
      simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hB
      have hInv3 : ∀ (xs : List rrRuntimeBinding) (acc res : Array Name × Std.HashSet Name)
          (step : rrRuntimeBinding → Array Name × Std.HashSet Name → Except ResidentRuntime.LinkError (ForInStep (Array Name × Std.HashSet Name))),
          (∀ o n f ex sn, step (rrRuntimeBindingMk o n f) (ex, sn) =
            if sn.contains n then pure (ForInStep.yield (ex, sn))
            else pure (ForInStep.yield (ex.push n, sn.insert n))) →
          e ∈ acc.1.toList →
          ForIn.forIn (m := Except ResidentRuntime.LinkError) xs acc step = .ok res →
          e ∈ res.1.toList := by
        intro xs; induction xs with
        | nil => intro acc res _ _ hE hF; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact hE
        | cons hd tl ih =>
            intro acc res step hStep hE hF; rw [List.forIn_cons] at hF
            rcases hd with ⟨o, n, f⟩; rcases acc with ⟨ex, sn⟩
            rw [hStep] at hF
            split at hF
            · exact ih (ex, sn) res step hStep hE (by simpa [Bind.bind, Except.bind, pure, Except.pure] using hF)
            · apply ih (ex.push n, sn.insert n) res step hStep (by rw [Array.toList_push, List.mem_append]; exact Or.inl hE)
              simpa [Bind.bind, Except.bind, pure, Except.pure] using hF
      obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
      cases hMem : mod.memory with
      | none =>
          rw [hMem] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
          obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
          obtain ⟨st3, hL3, hB⟩ := except_bind_eq_ok hB
          simp only [pure, Except.pure, Except.ok.injEq] at hB; subst hB
          rw [← Array.forIn_toList] at hL3
          exact hInv3 bindings.toList _ st3 _ (fun o n f ex sn => by dsimp only; split <;> rfl) he hL3
      | some mem =>
          rw [hMem] at hB; dsimp only at hB
          have ⟨_, hB⟩ := except_if_throw_right hB
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
          obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
          obtain ⟨st3, hL3, hB⟩ := except_bind_eq_ok hB
          simp only [pure, Except.pure, Except.ok.injEq] at hB; subst hB
          rw [← Array.forIn_toList] at hL3
          exact hInv3 bindings.toList _ st3 _ (fun o n f ex sn => by dsimp only; split <;> rfl) he hL3
  have hRROpUnchExp : ∀ (op : RuntimeOp) (nm : Name) (fn : Function) (mod out : Fir.Wasm.Module),
      rrInternalizeOpUnchecked op nm fn mod = .ok out → ∀ e ∈ mod.exports.toList, e ∈ out.exports.toList := by
    intro op nm fn mod out hB e he
    unfold rrInternalizeOpUnchecked at hB
    have ⟨_, hB⟩ := except_if_throw_right hB
    have ⟨_, hB⟩ := except_if_throw_left hB
    cases hMem : mod.memory with
    | none =>
        rw [hMem] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
        cases hF : (mod.functions.map (rrRewriteRuntimeFn op nm)).find? (·.name == nm) with
        | none =>
            rw [hF] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hB; subst hB
            exact hAddU _ _ e he
        | some existing =>
            rw [hF] at hB; dsimp only at hB; have ⟨_, hB⟩ := except_if_err_right hB
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hB; subst hB
            exact hAddU _ _ e he
    | some mem =>
        rw [hMem] at hB; dsimp only at hB
        have ⟨_, hB⟩ := except_if_throw_right hB
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
        cases hF : (mod.functions.map (rrRewriteRuntimeFn op nm)).find? (·.name == nm) with
        | none =>
            rw [hF] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hB; subst hB
            exact hAddU _ _ e he
        | some existing =>
            rw [hF] at hB; dsimp only at hB; have ⟨_, hB⟩ := except_if_err_right hB
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hB; subst hB
            exact hAddU _ _ e he
  unfold rlApplyStep rlTransform at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- .getTag
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeGetTag rrInternalizeOpCS rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨fns, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => hRROpUnchExp _ _ _ _ out hOut e he
  · -- .isShared
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeIsShared rrInternalizeOp rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => hRROpUnchExp _ _ _ _ out hOut e he
  · -- .readProjections
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeReadProjections rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact hRRBindExp bs a out hOut
  · -- .allocator
    have ⟨_, _, hE⟩ := rlApplyStep_allocator_inv a b h
    intro e he; rw [hE, Array.toList_append]; exact List.mem_append_left _ he
  · -- .closureProjections
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeClosureProjections rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have hModExp : (if a.runtimeOperations.any rrIsClosureAppOp = true then rrInstallClosureAppGlobals a else (a, rrClosureAppGlobalsMk 0 1)).1.exports = a.exports := by
      split
      · unfold rrInstallClosureAppGlobals; rfl
      · rfl
    intro e he
    exact hRRBindExp bs _ out hOut e (by rw [hModExp]; exact he)
  · -- .closureMatches
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeClosureMatches rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact fun _ he => he
    · obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      have ⟨_, h⟩ := except_if_throw_left h
      obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
      obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact fun e he => hRRBindExp bs _ out hOut e he
  · -- .constructors
    have h := except_mapError_eq_ok h
    unfold ResidentConstructor.internalizeConstructors at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he
  · -- .immediateNaturals
    have h := except_mapError_eq_ok h
    unfold ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he
  · -- .partialApplications
    have h := except_mapError_eq_ok h
    unfold ResidentClosureAllocation.internalizePartialApplications at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro e he; rw [Array.toList_append]; exact List.mem_append_left _ he
  · -- .setters
    have h := except_mapError_eq_ok h
    unfold ResidentMutation.internalizeSetters at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨res, hRes, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    unfold rmutInternalizeBindings at hRes
    obtain ⟨_, _, hRes⟩ := except_bind_eq_ok hRes
    simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst hRes
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he
  · -- .increments
    have h := except_mapError_eq_ok h
    unfold ResidentReferenceCount.internalizeIncrements at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_left h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he
  · -- .releases
    have h := except_mapError_eq_ok h
    unfold ResidentRelease.internalizeReleases at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    cases hF : List.find? _ _ with
    | some _ => rw [hF] at h; simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
        rw [hF] at h; dsimp only at h
        obtain ⟨_, _, h⟩ := except_bind_eq_ok h
        obtain ⟨_, _, h⟩ := except_bind_eq_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact fun e he => list_foldl_addUnique_mem_of_mem _ Prod.snd a.exports e he
  · -- .tagSetters
    have h := except_mapError_eq_ok h
    unfold ResidentMutation.internalizeTagSetters at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨res, hRes, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    unfold rmutInternalizeBindings at hRes
    obtain ⟨_, _, hRes⟩ := except_bind_eq_ok hRes
    simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst hRes
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he

theorem rlApplyStep_postAlloc_preserves (s : ResidentLinker.Step) (mSz : Nat)
    (a b : Fir.Wasm.Module)
    (hMSz : mSz ≤ a.functions.size)
    (hs : s ∈ ([.closureProjections, .closureMatches, .constructors, .immediateNaturals,
      .partialApplications, .setters, .increments, .releases, .tagSetters] : List ResidentLinker.Step))
    (h : rlApplyStep false s a = .ok b) :
    (∀ (k : Nat) (g : GlobalDecl), a.globals[k]? = some g → b.globals[k]? = some g) ∧
    (∀ f ∈ (a.functions.extract mSz a.functions.size).toList, (∀ i ∈ f.body, NoRuntimeOpInstr i) →
      f ∈ (b.functions.extract mSz b.functions.size).toList) ∧
    (s = .increments → rrcIncOnceFn ∈ (b.functions.extract mSz b.functions.size).toList) ∧
    (s = .releases → ∃ df ∈ (b.functions.extract mSz b.functions.size).toList,
      ResidentRelease.decrementOnceFunction a.closureDescriptors (a.functions.any (·.name == ResidentAllocator.recycleName)) = .ok df) := by
  have hMapRR : ∀ (bs : Array rrRuntimeBinding) (mod out : Fir.Wasm.Module),
      rrInternalizeOpsUnchecked bs mod = .ok out →
      out.globals = mod.globals ∧
      ∀ f ∈ (mod.functions.extract mSz mod.functions.size).toList, (∀ i ∈ f.body, NoRuntimeOpInstr i) →
        f ∈ (out.functions.extract mSz out.functions.size).toList := by
    intro bs mod out hB
    unfold rrInternalizeOpsUnchecked at hB
    by_cases hEmp : bs.isEmpty = true
    · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hB; subst hB; exact ⟨rfl, fun f hf _ => hf⟩
    · have hEmpF : bs.isEmpty = false := Bool.eq_false_iff.mpr hEmp
      simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hB
      obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
      have hInv2 : ∀ (xs : List rrRuntimeBinding) (acc res : Array Function × Std.HashMap Name Function × Array Function)
          (step : rrRuntimeBinding → Array Function × Std.HashMap Name Function × Array Function →
            Except ResidentRuntime.LinkError (ForInStep (Array Function × Std.HashMap Name Function × Array Function))),
          (∀ o n f fns byNm added, step (rrRuntimeBindingMk o n f) (fns, byNm, added) =
            match byNm.get? n with
            | none => pure (ForInStep.yield (fns.push f, byNm.insert n f, added.push f))
            | some existing =>
                if (existing == f) = true then pure (ForInStep.yield (fns, byNm, added))
                else throw (ResidentRuntime.LinkError.reservedDeclaration n)) →
          ForIn.forIn (m := Except ResidentRuntime.LinkError) xs acc step = .ok res →
          ∃ extra : Array Function, res.1 = acc.1 ++ extra := by
        intro xs; induction xs with
        | nil => intro acc res _ _ hF; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact ⟨#[], by simp⟩
        | cons hd tl ih =>
            intro acc res step hStep hF; rw [List.forIn_cons] at hF
            rcases hd with ⟨o, n, f⟩; rcases acc with ⟨fns, byNm, added⟩
            rw [hStep] at hF
            cases hG : byNm.get? n with
            | none =>
                simp only [hG, Bind.bind, Except.bind, pure, Except.pure] at hF
                obtain ⟨ex, hEx⟩ := ih _ res step hStep hF
                exact ⟨#[f] ++ ex, by rw [hEx]; apply Array.toList_inj.mp; simp [Array.toList_push]⟩
            | some existing =>
                by_cases hE : (existing == f) = true
                · simp only [hG, hE, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hF
                  exact ih (fns, byNm, added) res step hStep hF
                · have hEF : (existing == f) = false := Bool.eq_false_iff.mpr hE
                  simp only [hG, hEF, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hF
                  cases hF
      cases hMem : mod.memory with
      | none =>
          rw [hMem] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
          obtain ⟨st2, hL2, hB⟩ := except_bind_eq_ok hB
          obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
          simp only [pure, Except.pure, Except.ok.injEq] at hB; subst hB
          rw [← Array.forIn_toList] at hL2
          obtain ⟨extra, hEx⟩ := hInv2 bs.toList _ st2 _
            (fun o n f fns byNm added => by dsimp only; cases byNm.get? n <;> first | rfl | (split <;> rfl)) hL2
          refine ⟨rfl, fun f hf hNR => ?_⟩
          rw [hEx]
          exact mem_extract_of_map_append hf (by
            cases f; congr 1
            exact noRuntimeOp_map_runtimeCallMap_id _ _ (rrRewriteRuntimeInstrBatch_isRuntimeCallMap _) _ hNR)
      | some mem =>
          rw [hMem] at hB; dsimp only at hB
          have ⟨_, hB⟩ := except_if_throw_right hB
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
          obtain ⟨st2, hL2, hB⟩ := except_bind_eq_ok hB
          obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
          simp only [pure, Except.pure, Except.ok.injEq] at hB; subst hB
          rw [← Array.forIn_toList] at hL2
          obtain ⟨extra, hEx⟩ := hInv2 bs.toList _ st2 _
            (fun o n f fns byNm added => by dsimp only; cases byNm.get? n <;> first | rfl | (split <;> rfl)) hL2
          refine ⟨rfl, fun f hf hNR => ?_⟩
          rw [hEx]
          exact mem_extract_of_map_append hf (by
            cases f; congr 1
            exact noRuntimeOp_map_runtimeCallMap_id _ _ (rrRewriteRuntimeInstrBatch_isRuntimeCallMap _) _ hNR)
  have hFoldPush : ∀ {β : Type} {ε : Type} (step : Array Function → β → Except ε (Array Function))
      (hP : ∀ fns x fns', step fns x = .ok fns' → ∃ ex : Array Function, fns' = fns ++ ex)
      (xs : List β) (acc res : Array Function),
      xs.foldlM step acc = .ok res → ∃ ex : Array Function, res = acc ++ ex := by
    intro β ε step hP xs; induction xs with
    | nil => intro acc res hF; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact ⟨#[], by simp⟩
    | cons hd tl ih =>
        intro acc res hF; rw [List.foldlM_cons] at hF; simp only [Bind.bind, Except.bind] at hF
        cases h1 : step acc hd with
        | error _ => rw [h1] at hF; cases hF
        | ok acc' =>
            rw [h1] at hF; obtain ⟨e1, hE1⟩ := hP acc hd acc' h1
            obtain ⟨e2, hE2⟩ := ih acc' res hF
            exact ⟨e1 ++ e2, by rw [hE2, hE1, Array.append_assoc]⟩
  have hForInPush : ∀ {β : Type} {ε : Type} (step : β → Array Function → Except ε (ForInStep (Array Function)))
      (hP : ∀ x fns fns', step x fns = .ok (.yield fns') → ∃ ex : Array Function, fns' = fns ++ ex)
      (hNoDone : ∀ x fns fns', step x fns ≠ .ok (.done fns'))
      (xs : List β) (acc res : Array Function),
      ForIn.forIn (m := Except ε) xs acc step = .ok res → ∃ ex : Array Function, res = acc ++ ex := by
    intro β ε step hP hNoDone xs; induction xs with
    | nil => intro acc res hF; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact ⟨#[], by simp⟩
    | cons hd tl ih =>
        intro acc res hF; rw [List.forIn_cons] at hF; simp only [Bind.bind, Except.bind] at hF
        cases h1 : step hd acc with
        | error _ => rw [h1] at hF; cases hF
        | ok st =>
            cases st with
            | done v => exact absurd h1 (hNoDone hd acc v)
            | yield acc' =>
                rw [h1] at hF; dsimp only at hF
                obtain ⟨e1, hE1⟩ := hP hd acc acc' h1
                obtain ⟨e2, hE2⟩ := ih acc' res hF
                exact ⟨e1 ++ e2, by rw [hE2, hE1, Array.append_assoc]⟩
  unfold rlApplyStep rlTransform at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- .closureProjections
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeClosureProjections rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have ⟨hG, hF⟩ := hMapRR bs _ out hOut
    have hModFns : (if a.runtimeOperations.any rrIsClosureAppOp = true then rrInstallClosureAppGlobals a else (a, rrClosureAppGlobalsMk 0 1)).1.functions = a.functions := by
      split
      · unfold rrInstallClosureAppGlobals; rfl
      · rfl
    have hModGlobs : ∀ (k : Nat) (g : GlobalDecl), a.globals[k]? = some g →
        (if a.runtimeOperations.any rrIsClosureAppOp = true then rrInstallClosureAppGlobals a else (a, rrClosureAppGlobalsMk 0 1)).1.globals[k]? = some g := by
      intro k g hk; split
      · unfold rrInstallClosureAppGlobals; dsimp only
        have hkLt : k < a.globals.size := (Array.getElem?_eq_some_iff.mp hk).1
        rw [Array.getElem?_append_left hkLt]; exact hk
      · exact hk
    exact ⟨fun k g hk => by rw [hG]; exact hModGlobs k g hk,
      fun f hf hNR => hF f (by rw [hModFns]; exact hf) hNR,
      (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
  · -- .closureMatches
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeClosureMatches rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact ⟨fun _ _ hk => hk, fun f hf _ => hf, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    · obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      have ⟨_, h⟩ := except_if_throw_left h
      obtain ⟨tkFn, _, h⟩ := except_bind_eq_ok h
      obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
      obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have ⟨hG2, hF2⟩ := hMapRR bs _ out hOut
      refine ⟨fun k g hk => by rw [hG2]; exact hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
      apply hF2 f _ hNR
      dsimp only
      obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hf
      have hk' : k < a.functions.size - mSz := by simpa [Array.size_extract] using hk
      rw [Array.mem_toList_iff, Array.mem_iff_getElem]
      refine ⟨k, by simp only [Array.size_extract, Array.size_push]; omega, ?_⟩
      rw [Array.getElem_extract, Array.getElem_push_lt (by omega)]
      simpa [Array.getElem_extract] using hEq
  · -- .constructors
    have h := except_mapError_eq_ok h
    unfold ResidentConstructor.internalizeConstructors at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨fns, hF, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    rw [← Array.foldlM_toList] at hF
    obtain ⟨extra, hEx⟩ := hFoldPush rctorInstallBinding (fun fs x fs' hI => by
      rcases x with ⟨_, _, fn⟩; unfold rctorInstallBinding at hI; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩) bs.toList _ fns hF
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    dsimp only; rw [hEx]
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rctorRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    exact mem_extract_of_map_append hf (by
      dsimp only [rctorRewriteFn]; cases f; congr 1
      exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
  · -- .immediateNaturals
    have h := except_mapError_eq_ok h
    unfold ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨fns, hF, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    rw [← Array.foldlM_toList] at hF
    obtain ⟨extra, hEx⟩ := hFoldPush rlitInstallBinding (fun fs x fs' hI => by
      rcases x with ⟨_, _, fn⟩; unfold rlitInstallBinding at hI; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩) bs.toList _ fns hF
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    dsimp only; rw [hEx]
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rlitRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    exact mem_extract_of_map_append hf (by
      dsimp only [rlitRewriteFn]; cases f; congr 1
      exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
  · -- .partialApplications
    have h := except_mapError_eq_ok h
    unfold ResidentClosureAllocation.internalizePartialApplications at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨rws, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    exact mem_extract_of_map_append hf (by
      cases f; congr 1
      exact rcaRewriteInstrs_id_of_none rws _ fun op ⟨x, hx, hX⟩ =>
        absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNR x hx) op))
  · -- .setters
    have h := except_mapError_eq_ok h
    unfold ResidentMutation.internalizeSetters at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨res, hRes, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    unfold rmutInternalizeBindings at hRes
    obtain ⟨fns, hF, hRes⟩ := except_bind_eq_ok hRes
    simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst hRes
    rw [← Array.forIn_toList] at hF
    obtain ⟨extra, hEx⟩ := hForInPush _ (fun x fs fs' hI => by
      rcases x with ⟨_, _, fn⟩; dsimp only at hI; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩)
      (fun x fs fs' hI => by dsimp only at hI; have ⟨_, hI⟩ := except_if_throw_left hI; simp [pure, Except.pure] at hI)
      bs.toList _ fns hF
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    dsimp only; rw [hEx]
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rmutRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    exact mem_extract_of_map_append hf (by
      cases f; congr 1; exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
  · -- .increments
    have h := except_mapError_eq_ok h
    unfold ResidentReferenceCount.internalizeIncrements at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_left h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨fns, hF, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    rw [← Array.forIn_toList] at hF
    obtain ⟨extra, hEx⟩ := hForInPush _ (fun x fs fs' hI => by
      rcases x with ⟨_, _, fn⟩; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩)
      (fun x fs fs' hI => by have ⟨_, hI⟩ := except_if_throw_left hI; simp [pure, Except.pure] at hI)
      bs.toList _ fns hF
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rrcRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    have hOnceNoRt : ∀ i ∈ rrcIncOnceFn.body, NoRuntimeOpInstr i :=
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, fun _ => ?_, (fun hEq => by cases hEq)⟩
    · rw [hEx, Array.map_push]
      have hPushApp : ∀ (arr : Array Function) (x : Function) (ex : Array Function),
          (arr.push x) ++ ex = arr ++ (#[x] ++ ex) := fun arr x ex => Array.toList_inj.mp (by simp [Array.toList_push])
      rw [hPushApp]
      exact mem_extract_of_map_append hf (by cases f; congr 1; exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
    · rw [hEx, Array.map_push]
      have hFixOnce : ∀ (nmMap : Std.HashMap RuntimeOp Name),
          ({ rrcIncOnceFn with body := rrcIncOnceFn.body.map (rrcRewriteInstr nmMap) } : Function) = rrcIncOnceFn := by
        intro nmMap
        rw [noRuntimeOp_map_runtimeCallMap_id _ _ (hMap nmMap) rrcIncOnceFn.body hOnceNoRt]
      rw [hFixOnce]
      rw [Array.mem_toList_iff, Array.mem_iff_getElem]
      refine ⟨a.functions.size - mSz, by simp only [Array.size_extract, Array.size_append, Array.size_push, Array.size_map]; omega, ?_⟩
      rw [Array.getElem_extract, Array.getElem_append_left (by simp only [Array.size_push, Array.size_map]; omega)]
      have hPushGet : ∀ (arr : Array Function) (x : Function) (j : Nat) (hj : j = arr.size) (hLt : j < (arr.push x).size),
          (arr.push x)[j]'hLt = x := fun arr x j hj hLt => by subst hj; exact Array.getElem_push_eq
      exact hPushGet _ _ _ (by rw [Array.size_map]; omega) _
  · -- .releases
    have h := except_mapError_eq_ok h
    unfold ResidentRelease.internalizeReleases at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    cases hF : List.find? _ _ with
    | some _ => rw [hF] at h; simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
        rw [hF] at h; dsimp only at h
        obtain ⟨df, hD, h⟩ := except_bind_eq_ok h
        obtain ⟨ws, _, h⟩ := except_bind_eq_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        have hMap : ∀ (rws : List (RuntimeOp × Name)),
            IsRuntimeCallMap (fun op => (rws.find? (·.1 == op)).map (·.2)) (rrelRewriteInstr rws) :=
          fun rws => instruction_mapCalls_isRuntimeCallMap _
        have hSpId : (ResidentRelease.specializeCheckedDecrements a).functions = a.functions :=
          Array.ext (by simp [ResidentRelease.specializeCheckedDecrements]) fun i _ _ => by
            simp [ResidentRelease.specializeCheckedDecrements, ResidentRelease.specializeCheckedDecrementFunction_eq]
        rw [hSpId] at hD
        refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), fun _ => ?_⟩
        · rw [hSpId, Array.append_assoc]
          exact mem_extract_of_map_append hf (by
            unfold rrelRewriteFn
            cases f; dsimp only at hNR ⊢
            congr 1; exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
        · refine ⟨df, ?_, hD⟩
          rw [hSpId, Array.append_assoc]
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          refine ⟨a.functions.size - mSz + 1, by simp only [Array.size_extract, Array.size_append, Array.size_map, List.size_toArray, List.length_cons, Nat.min_self]; omega, ?_⟩
          rw [Array.getElem_extract, Array.getElem_append_right (by rw [Array.size_map]; omega)]
          rw [Array.getElem_append_left (by simp only [Array.size_map, List.size_toArray, List.length_cons, List.length_nil]; omega)]
          have hIdx : ∀ (g : Function → Function), mSz + (a.functions.size - mSz + 1) - (a.functions.map g).size = 1 :=
            fun g => by rw [Array.size_map]; omega
          simp only [hIdx]; rfl
  · -- .tagSetters
    have h := except_mapError_eq_ok h
    unfold ResidentMutation.internalizeTagSetters at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨res, hRes, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    unfold rmutInternalizeBindings at hRes
    obtain ⟨fns, hF, hRes⟩ := except_bind_eq_ok hRes
    simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst hRes
    rw [← Array.forIn_toList] at hF
    obtain ⟨extra, hEx⟩ := hForInPush _ (fun x fs fs' hI => by
      rcases x with ⟨_, _, fn⟩; dsimp only at hI; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩)
      (fun x fs fs' hI => by dsimp only at hI; have ⟨_, hI⟩ := except_if_throw_left hI; simp [pure, Except.pure] at hI)
      bs.toList _ fns hF
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    dsimp only; rw [hEx]
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rmutRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    exact mem_extract_of_map_append hf (by
      cases f; congr 1; exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)

/-- Complete Plan 1 (`batch1`, all 14 core steps before `.cacheSets`) succeeds on any closed validated
`CoreLinkableModule`, producing a validated module `m2` with `CacheGlobalsBacked m2`, resident memory,
allocator helpers, `coreFamilyOfName ≤ 13`, and every remaining runtime op restricted to `.cacheSet`,
supported scalar/float `.box`/`.unbox`, or `.literal (.str _) _`. -/
theorem plan1_ok_of_core_linkable
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hCache : CacheGlobalsBacked m)
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hNoProbe : ∀ fn ∈ m.functions.toList, fn.name ≠ rlRewriteProbeName)
    (hExpNoMem : m.exports.any (·.toString == "memory") = false)
    (hMem : m.memory = none ∨ m.memory = some ResidentRuntime.residentMemory)
    (hNoGTLoc : ∀ fn ∈ m.functions.toList,
      (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
      (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false))
    (hCore : CoreLinkableModule m) :
    let batch1 : Array ResidentLinker.Step :=
      (if m.runtimeOperations.contains .getTag then #[.getTag] else #[]) ++
      (if m.runtimeOperations.contains .isShared then #[.isShared] else #[]) ++
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters]
    ∃ m2 : Fir.Wasm.Module,
      rlApplyPersistentPlan batch1 m = .ok m2 ∧
      validateModule m2 = .ok () ∧
      CacheGlobalsBacked m2 ∧
      m2.memory = some ResidentRuntime.residentMemory ∧
      m2.imports = m2.runtimeOperations.mapIdx runtimeImport ∧
      m2.initializers = m.initializers ∧
      m2.closureDispatch = m.closureDispatch ∧
      m2.closureDescriptors = m.closureDescriptors ∧
      m2.dataSegments = m.dataSegments ∧
      m2.functions.size ≥ m.functions.size ∧
      (∀ i (h1 : i < m.functions.size) (h2 : i < m2.functions.size),
        m2.functions[i].name = m.functions[i].name ∧ m2.functions[i].signature = m.functions[i].signature ∧
        ((∀ j ∈ m.functions[i].body, NoRuntimeOpInstr j) → m2.functions[i] = m.functions[i])) ∧
      (∀ i (h1 : m.functions.size ≤ i) (h2 : i < m2.functions.size),
        1 ≤ coreFamilyOfName m2.functions[i].name) ∧
      (∀ e ∈ m.exports.toList, e ∈ m2.exports.toList) ∧
      (∀ e ∈ ResidentLinker.allocatorExports.toList, e ∈ m2.exports.toList) ∧
      (∀ fn ∈ m2.functions.toList, coreFamilyOfName fn.name ≤ 13) ∧
      (∀ e ∈ m2.exports.toList, coreFamilyOfName e ≤ 13) ∧
      (∀ op ∈ m2.runtimeOperations.toList, op ∈ m.runtimeOperations.toList ∧ plan1Keep 13 op = true) ∧
      m2.runtimeOperations.toList.Nodup ∧
      (∃ frontPos,
        frontPos < m2.globals.size ∧
        m2.globals[frontPos]? = some rprHeapStartGlobal ∧
        (∀ f ∈ (ResidentAllocator.functions (m2.cacheGlobalKinds.size + frontPos)).toList, f ∈ m2.functions.toList) ∧
        rrcIncOnceFn ∈ m2.functions.toList ∧
        (∃ df ∈ m2.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
          df.signature = { params := #[.tobject, .uint32], results := #[] })) := by
  intro batch1
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
  let skeletons := m.functions.map fun f => { f with body := [] }
  let targets := m.runtimeOperations.map CallTarget.runtime
  let probe : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := targets.toList.zipIdx.map fun (t, i) => .block (rlRewriteProbeLabel i) [.call t] }
  let pm0 : Fir.Wasm.Module := { m with functions := skeletons.push probe }
  have hSt0 : Plan1State m pm0 0 := plan1State_init m hVal hNoExt hMem
  have hStepsAppend : ∀ (s1 s2 : List ResidentLinker.Step) (a b c : Fir.Wasm.Module),
      rlApplySteps false s1 a = .ok b → rlApplySteps false s2 b = .ok c →
      rlApplySteps false (s1 ++ s2) a = .ok c := by
    intro s1; induction s1 with
    | nil => intro s2 a b c h1 h2; simp [rlApplySteps, pure, Except.pure] at h1; subst h1; exact h2
    | cons hd tl ih =>
        intro s2 a b c h1 h2
        rw [List.cons_append]; unfold rlApplySteps at h1 ⊢
        simp only [Bind.bind, Except.bind] at h1 ⊢
        cases hStep : rlApplyStep false hd a with
        | error e => rw [hStep] at h1; cases h1
        | ok a' =>
            rw [hStep] at h1
            exact ih s2 a' b c h1 h2
  obtain ⟨pm1, hP1, hSt1⟩ := plan1_step_getTag m pm0 hVal hNoExt hSrcZero hSt0 rfl
  obtain ⟨pm2, hP2, hSt2⟩ := plan1_step_isShared m pm1 hVal hNoExt hSrcZero hSt1
  have hP3 : rlApplyStep false .getObjTagNatAvailable pm2 = .ok pm2 := plan1_step_getObjTagNat hSt2
  obtain ⟨pm3, hP4, hSt3⟩ := plan1_step_readProjections m pm2 hVal hNoExt hSrcZero hCore hSt2
  obtain ⟨pm4, hP5, hSt4⟩ := plan1_step_allocator m pm3 hVal hNoExt hSrcZero hSt3
  obtain ⟨pm5, hP6, hSt5⟩ := plan1_step_closureProjections m pm4 hVal hNoExt hSrcZero hCore hSt4
  obtain ⟨pm6, hP7, hSt6⟩ := plan1_step_closureMatches m pm5 hVal hNoExt hSrcZero hCore hSt5
  obtain ⟨pm7, hP8, hSt7⟩ := plan1_step_constructors m pm6 hVal hNoExt hSrcZero hCore hSt6
  obtain ⟨pm8, hP9, hSt8⟩ := plan1_step_immediateNaturals m pm7 hVal hNoExt hSrcZero hCore hSt7
  obtain ⟨pm9, hP10, hSt9⟩ := plan1_step_partialApplications m pm8 hVal hNoExt hSrcZero hCore hSt8
  obtain ⟨pm10, hP11, hSt10⟩ := plan1_step_setters m pm9 hVal hNoExt hSrcZero hCore hSt9
  obtain ⟨pm11, hP12, hSt11⟩ := plan1_step_increments m pm10 hVal hNoExt hSrcZero hSt10
  obtain ⟨pm12, hP13, hSt12⟩ := plan1_step_releases m pm11 hVal hNoExt hSrcZero hCore hSt11
  obtain ⟨pm13, hP14, hSt13⟩ := plan1_step_tagSetters m pm12 hVal hNoExt hSrcZero hCore hSt12
  have hListEq : batch1.toList =
      (if m.runtimeOperations.contains .getTag then [.getTag] else []) ++
      (if m.runtimeOperations.contains .isShared then [.isShared] else []) ++
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters] := by
    dsimp only [batch1]; cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> rfl
  have hAllSteps : rlApplySteps false batch1.toList pm0 = .ok pm13 := by
    rw [hListEq]
    refine hStepsAppend _ _ pm0 pm2 pm13 (hStepsAppend _ _ pm0 pm1 pm2 hP1 hP2) ?_
    simp only [rlApplySteps, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10, hP11, hP12, hP13, hP14,
      Bind.bind, Except.bind, pure, Except.pure]
  have hOut : ProbePlanOutcome batch1 m pm13 :=
    plan1State_to_outcome batch1 m pm13 13 hVal hNoExt hSrcZero hExpNoMem hMem hAllSteps
      (fun hGT => by rw [hListEq, hGT]; simp) (by omega) hSt13
  have hNonEmpty : batch1.isEmpty = false := by
    dsimp only [batch1]; cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> decide
  have hNoProbeB : m.functions.any (·.name == rlRewriteProbeName) = false := by
    rw [← Array.any_toList]
    cases hA : m.functions.toList.any (·.name == rlRewriteProbeName)
    · rfl
    · obtain ⟨fn, hfn, hEq⟩ := List.any_eq_true.mp hA
      exact absurd (beq_iff_eq.mp hEq) (hNoProbe fn hfn)
  have hCountGT : batch1.toList.count .getTag ≤ 1 := by
    rw [hListEq]; cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> decide
  obtain ⟨m2, hPlanOk, hM2Val, hM2Cache, hM2Imps, _, hM2FnsSzEq, hM2Prefix4, hM2NewFns, hM2Exps,
      hM2Inits, hM2Globs, hM2Mem, hM2DS, hM2CD, hM2CDesc, hM2SurvRt⟩ :=
    applyPersistentPlan_ok_of_probe_steps batch1 m pm13 hNonEmpty hVal hNoExt hCache hNoProbeB hCountGT hNoGTLoc hOut
  have hM2MemEq : m2.memory = some ResidentRuntime.residentMemory := by
    rw [hM2Mem]; exact hSt13.memoryShape.2.2.2 (by omega)
  have hM2ExtEq : m2.functions.extract m.functions.size m2.functions.size =
      pm13.functions.extract (m.functions.size + 1) pm13.functions.size := hM2NewFns
  have hM2FnsSz : m2.functions.size ≥ m.functions.size := by omega
  have hM2Prefix : ∀ i (h1 : i < m.functions.size) (h2 : i < m2.functions.size),
      m2.functions[i].name = m.functions[i].name ∧ m2.functions[i].signature = m.functions[i].signature ∧
      ((∀ j ∈ m.functions[i].body, NoRuntimeOpInstr j) → m2.functions[i] = m.functions[i]) := by
    intro i h1 h2
    have hP := hM2Prefix4 i h1 h2
    exact ⟨hP.1, by simp [Function.signature, hP.2.1, hP.2.2.1],
      applyPersistentPlan_preserves_noRtFn batch1 m m2 hNoExt hMImps hCountGT hPlanOk i h1 h2⟩
  have hExpMonoAll : ∀ e ∈ m.exports.toList, e ∈ m2.exports.toList := by
    intro e he
    rw [hM2Exps]
    have hE1 : e ∈ pm1.exports.toList := by
      by_cases hGT : m.runtimeOperations.contains .getTag = true
      · simp only [hGT, ↓reduceIte, rlApplySteps, Bind.bind, Except.bind, pure, Except.pure] at hP1
        cases hS : rlApplyStep false .getTag pm0 with
        | error _ => rw [hS] at hP1; cases hP1
        | ok v => rw [hS] at hP1; simp only [Except.ok.injEq] at hP1; subst hP1; exact rlApplyStep_plan1_exports_mono .getTag pm0 v (by simp) hS e he
      · simp only [hGT, Bool.false_eq_true, ↓reduceIte, rlApplySteps, pure, Except.pure, Except.ok.injEq] at hP1; subst hP1; exact he
    have hE2 : e ∈ pm2.exports.toList := by
      by_cases hIS : m.runtimeOperations.contains .isShared = true
      · simp only [hIS, ↓reduceIte, rlApplySteps, Bind.bind, Except.bind, pure, Except.pure] at hP2
        cases hS : rlApplyStep false .isShared pm1 with
        | error _ => rw [hS] at hP2; cases hP2
        | ok v => rw [hS] at hP2; simp only [Except.ok.injEq] at hP2; subst hP2; exact rlApplyStep_plan1_exports_mono .isShared pm1 v (by simp) hS e hE1
      · simp only [hIS, Bool.false_eq_true, ↓reduceIte, rlApplySteps, pure, Except.pure, Except.ok.injEq] at hP2; subst hP2; exact hE1
    have hE3 := rlApplyStep_plan1_exports_mono .readProjections pm2 pm3 (by simp) hP4 e hE2
    have hE4 := rlApplyStep_plan1_exports_mono .allocator pm3 pm4 (by simp) hP5 e hE3
    have hE5 := rlApplyStep_plan1_exports_mono .closureProjections pm4 pm5 (by simp) hP6 e hE4
    have hE6 := rlApplyStep_plan1_exports_mono .closureMatches pm5 pm6 (by simp) hP7 e hE5
    have hE7 := rlApplyStep_plan1_exports_mono .constructors pm6 pm7 (by simp) hP8 e hE6
    have hE8 := rlApplyStep_plan1_exports_mono .immediateNaturals pm7 pm8 (by simp) hP9 e hE7
    have hE9 := rlApplyStep_plan1_exports_mono .partialApplications pm8 pm9 (by simp) hP10 e hE8
    have hE10 := rlApplyStep_plan1_exports_mono .setters pm9 pm10 (by simp) hP11 e hE9
    have hE11 := rlApplyStep_plan1_exports_mono .increments pm10 pm11 (by simp) hP12 e hE10
    have hE12 := rlApplyStep_plan1_exports_mono .releases pm11 pm12 (by simp) hP13 e hE11
    exact rlApplyStep_plan1_exports_mono .tagSetters pm12 pm13 (by simp) hP14 e hE12
  have hAllocExpInM2 : ∀ e ∈ ResidentLinker.allocatorExports.toList, e ∈ m2.exports.toList := by
    intro e he
    have hInH : e ∈ ResidentAllocator.helperNames.toList := by
      have hAll : (ResidentLinker.allocatorExports.toList.all fun n => ResidentAllocator.helperNames.contains n) = true := by decide +kernel
      exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (List.all_eq_true.mp hAll e he))
    have hP4Exps := (rlApplyStep_allocator_inv pm3 pm4 hP5).2.2
    have hE4 : e ∈ pm4.exports.toList := by rw [hP4Exps, Array.toList_append, List.mem_append]; exact Or.inr hInH
    rw [hM2Exps]
    exact rlApplyStep_plan1_exports_mono .tagSetters pm12 pm13 (by simp) hP14 e
      (rlApplyStep_plan1_exports_mono .releases pm11 pm12 (by simp) hP13 e
        (rlApplyStep_plan1_exports_mono .increments pm10 pm11 (by simp) hP12 e
          (rlApplyStep_plan1_exports_mono .setters pm9 pm10 (by simp) hP11 e
            (rlApplyStep_plan1_exports_mono .partialApplications pm8 pm9 (by simp) hP10 e
              (rlApplyStep_plan1_exports_mono .immediateNaturals pm7 pm8 (by simp) hP9 e
                (rlApplyStep_plan1_exports_mono .constructors pm6 pm7 (by simp) hP8 e
                  (rlApplyStep_plan1_exports_mono .closureMatches pm5 pm6 (by simp) hP7 e
                    (rlApplyStep_plan1_exports_mono .closureProjections pm4 pm5 (by simp) hP6 e hE4))))))))
  refine ⟨m2, hPlanOk, hM2Val, hM2Cache, hM2MemEq, hM2Imps, hM2Inits, hM2CD, hM2CDesc, hM2DS,
    hM2FnsSz, hM2Prefix, ?_, hExpMonoAll, hAllocExpInM2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    have hInExt : m2.functions[i] ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList := by
      rw [← hM2ExtEq, Array.mem_toList_iff, Array.mem_iff_getElem]
      refine ⟨i - m.functions.size, by rw [Array.size_extract]; omega, ?_⟩
      have hIdxEq : m.functions.size + (i - m.functions.size) = i := by omega
      simp only [Array.getElem_extract, hIdxEq]
    exact (hSt13.newFnsMeta _ hInExt).1
  · intro fn hfn
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfn
    by_cases hLt : i < m.functions.size
    · have hNm := (hM2Prefix i hLt hi).1
      rw [Array.getElem_toList, hNm, hSrcZero _ (Array.getElem_mem_toList hLt)]; omega
    · have hInExt : m2.functions[i] ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList := by
        rw [← hM2ExtEq, Array.mem_toList_iff, Array.mem_iff_getElem]
        have hHi : i < m2.functions.size := hi
        refine ⟨i - m.functions.size, by rw [Array.size_extract]; omega, ?_⟩
        have hIdxEq : m.functions.size + (i - m.functions.size) = i := by omega
        simp only [Array.getElem_extract, hIdxEq]
      exact (hSt13.newFnsMeta _ hInExt).2.1
  · intro e he; rw [hM2Exps] at he
    exact plan1State_exp_coreFamily_le hSt13 hVal hSrcZero e he
  · intro op hOp
    rcases hM2SurvRt op hOp with ⟨nf, hnf, hHas⟩ | ⟨idx, h1, hP13, h2, body, hBlk, hHas⟩
    · have hBad := (hSt13.newFnsMeta nf hnf).2.2.2 op hHas
      omega
    · obtain ⟨_, _, _, hPIdx13⟩ := hSt13.probeKept
      obtain ⟨bd13, hBlk13, _, _, hOpIn13, _⟩ := hPIdx13 idx h1 h2
      rw [hBlk] at hBlk13; injection hBlk13 with _ hEqB; subst hEqB
      have hIn13 := (hOpIn13 op hHas).2
      rw [hSt13.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m (by omega)), Array.toList_filter, List.mem_filter] at hIn13
      exact hIn13
  · have hFacts2 : ModuleShapeFacts m2 := (moduleShapeFacts_iff m2).mp (ecValidateModuleParts hM2Val).1
    have hImpNd := firstDuplicateIndexed?_none_nodup _ hFacts2.importKeysNodup
    rw [hM2Imps, Array.toList_map] at hImpNd
    have hMapEq : (m2.runtimeOperations.mapIdx runtimeImport).toList.map (·.key) = m2.runtimeOperations.toList.map ImportKey.runtime := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp [runtimeImport]
    rw [hMapEq] at hImpNd
    exact list_nodup_of_map ImportKey.runtime hImpNd
  · have hExtInM2 : ∀ f ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList, f ∈ m2.functions.toList := by
      intro f hf; rw [← hM2ExtEq] at hf
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      have hkLt : m.functions.size + k < m2.functions.size := by
        simp only [Array.length_toList, Array.size_extract] at hk; omega
      have hM := Array.getElem_mem_toList hkLt; simpa [Array.getElem_extract] using hM
    have hM2CKSz : m2.cacheGlobalKinds.size = pm3.cacheGlobalCount := by
      have hVal3 : m.cacheGlobalKinds.size = m.cacheGlobalCount :=
        Module.cacheGlobalKinds_size_of_validateModule hVal
      have hM2CK : m2.cacheGlobalKinds = m.cacheGlobalKinds := by
        have hCS : ∀ init ∈ m.initializers.toList, m2.callSignature? (.declaration init) = m.callSignature? (.declaration init) := by
          intro init hInit
          have hFnNd : (m.functions.map (·.name)).toList.Nodup := firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
          obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
          have hImpNoneM : m.imports.find? (·.declaration? == some init) = none := by
            rw [hMImps, ← Array.find?_toList, List.find?_eq_none]
            intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
          have hImpNone2 : m2.imports.find? (·.declaration? == some init) = none := by
            rw [hM2Imps, ← Array.find?_toList, List.find?_eq_none]
            intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
          have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
          rw [hDeclM] at hSig
          cases hFindM : m.functions.find? (·.name == init) with
          | none => rw [hFindM] at hSig; cases hSig
          | some fnM =>
              have hFindMOrig : m.functions.find? (·.name == init) = some fnM := hFindM
              rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
              obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
              have hiM : i < m.functions.size := by simpa using hi
              have hi2 : i < m2.functions.size := by omega
              have hPr := hM2Prefix i hiM hi2
              have hFind2 : m2.functions.find? (·.name == init) = some m2.functions[i] := by
                rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
                refine ⟨by rw [hPr.1]; subst hGetM; exact hNmM, i, hi2, rfl, fun j hj => ?_⟩
                have hPrevJ := hPrevM j hj
                rw [Array.getElem_toList, (hM2Prefix j (by omega) (by omega)).1]; exact hPrevJ
              simp only [Module.callSignature?, hImpNoneM, hImpNone2, hFind2, hFindMOrig, Option.map_some]
              rw [hPr.2.1]; subst hGetM; rfl
        rw [cacheGlobalKinds_eq_foldl m2, cacheGlobalKinds_eq_foldl m, hM2Inits]
        have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
            (∀ x ∈ xs, m2.callSignature? (.declaration x) = m.callSignature? (.declaration x)) →
            xs.foldl (fun kinds name => match m2.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc =
            xs.foldl (fun kinds name => match m.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc := by
          intro xs; induction xs with
          | nil => intro _ _; rfl
          | cons hd tl ih => intro acc hEq; simp only [List.foldl_cons, hEq hd List.mem_cons_self]; exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
        exact hGo m.initializers.toList #[] hCS
      rw [hM2CK, hVal3]; unfold Module.cacheGlobalCount; rw [hSt3.initializersSame]
    obtain ⟨hP4Fns, hP4Globs, _⟩ := rlApplyStep_allocator_inv pm3 pm4 hP5
    let frontPos := pm3.globals.size
    let frontierIdx := pm3.cacheGlobalCount + frontPos
    have hG4 : pm4.globals[frontPos]? = some rprHeapStartGlobal := by
      rw [hP4Globs, Array.getElem?_eq_getElem (by simp [frontPos]), Array.getElem_push_eq]
    have hStep6 := rlApplyStep_postAlloc_preserves .closureProjections (m.functions.size + 1) pm4 pm5 hSt4.prefixSizeLe (by simp) hP6
    have hStep7 := rlApplyStep_postAlloc_preserves .closureMatches (m.functions.size + 1) pm5 pm6 hSt5.prefixSizeLe (by simp) hP7
    have hStep8 := rlApplyStep_postAlloc_preserves .constructors (m.functions.size + 1) pm6 pm7 hSt6.prefixSizeLe (by simp) hP8
    have hStep9 := rlApplyStep_postAlloc_preserves .immediateNaturals (m.functions.size + 1) pm7 pm8 hSt7.prefixSizeLe (by simp) hP9
    have hStep10 := rlApplyStep_postAlloc_preserves .partialApplications (m.functions.size + 1) pm8 pm9 hSt8.prefixSizeLe (by simp) hP10
    have hStep11 := rlApplyStep_postAlloc_preserves .setters (m.functions.size + 1) pm9 pm10 hSt9.prefixSizeLe (by simp) hP11
    have hStep12 := rlApplyStep_postAlloc_preserves .increments (m.functions.size + 1) pm10 pm11 hSt10.prefixSizeLe (by simp) hP12
    have hStep13 := rlApplyStep_postAlloc_preserves .releases (m.functions.size + 1) pm11 pm12 hSt11.prefixSizeLe (by simp) hP13
    have hStep14 := rlApplyStep_postAlloc_preserves .tagSetters (m.functions.size + 1) pm12 pm13 hSt12.prefixSizeLe (by simp) hP14
    have hG13 : m2.globals[frontPos]? = some rprHeapStartGlobal := by
      rw [hM2Globs]
      exact hStep14.1 _ _ (hStep13.1 _ _ (hStep12.1 _ _ (hStep11.1 _ _ (hStep10.1 _ _
        (hStep9.1 _ _ (hStep8.1 _ _ (hStep7.1 _ _ (hStep6.1 _ _ hG4))))))))
    have hAllocIn4 : ∀ f ∈ (ResidentAllocator.functions frontierIdx).toList,
        f ∈ (pm4.functions.extract (m.functions.size + 1) pm4.functions.size).toList := by
      intro f hf
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      rw [Array.mem_toList_iff, Array.mem_iff_getElem]
      have hPre3 := hSt3.prefixSizeLe
      have hkLt : k < (ResidentAllocator.functions (pm3.cacheGlobalCount + pm3.globals.size)).size := by
        simpa [frontierIdx, frontPos] using hk
      refine ⟨pm3.functions.size - (m.functions.size + 1) + k,
        by rw [Array.size_extract, Nat.min_self, hP4Fns, Array.size_append]; omega, ?_⟩
      rw [Array.getElem_extract]
      simp only [hP4Fns, Array.getElem_append_right (by omega : pm3.functions.size ≤ m.functions.size + 1 + (pm3.functions.size - (m.functions.size + 1) + k))]
      have hIdx : m.functions.size + 1 + (pm3.functions.size - (m.functions.size + 1) + k) - pm3.functions.size = k := by omega
      simp only [hIdx, Array.getElem_toList, frontierIdx, frontPos]
    have hOnceNoRt : ∀ i ∈ rrcIncOnceFn.body, NoRuntimeOpInstr i :=
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)
    have hOnceIn13 : rrcIncOnceFn ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList :=
      hStep14.2.1 _ (hStep13.2.1 _ (hStep12.2.2.1 rfl) hOnceNoRt) hOnceNoRt
    obtain ⟨df, hDf12, hDfOk⟩ := hStep13.2.2.2 rfl
    obtain ⟨df', hDfOk', hDfNm', hDfSig', _, hDfNoRt'⟩ :=
      decrementOnce_ok_and_meta pm11.closureDescriptors 0 (pm11.functions.any (·.name == ResidentAllocator.recycleName))
        (by rw [hSt11.closureDescriptorsSame]; exact hCore.2.2.1)
        (by rw [hSt11.closureDescriptorsSame]; exact hCore.2.2.2)
    rw [hDfOk'] at hDfOk; injection hDfOk with hDfEq; subst hDfEq
    have hDf13 : df' ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList :=
      hStep14.2.1 df' hDf12 hDfNoRt'
    refine ⟨frontPos, (Array.getElem?_eq_some_iff.mp hG13).1, hG13, ?_, hExtInM2 _ hOnceIn13, ⟨df', hExtInM2 _ hDf13, hDfNm', hDfSig'⟩⟩
    intro f hf
    rw [hM2CKSz] at hf
    have hNR := allocator_functions_noRuntimeOp frontierIdx f hf
    exact hExtInM2 f (hStep14.2.1 _ (hStep13.2.1 _ (hStep12.2.1 _ (hStep11.2.1 _ (hStep10.2.1 _
      (hStep9.2.1 _ (hStep8.2.1 _ (hStep7.2.1 _ (hStep6.2.1 _ (hAllocIn4 f hf) hNR) hNR) hNR) hNR) hNR) hNR) hNR) hNR) hNR)


end Fir.Compiler.LinkCoverageGeneral
