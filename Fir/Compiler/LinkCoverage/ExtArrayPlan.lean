import Fir.Compiler.LinkCoverage.ExtDispatch

/-!
# Caller rewrites and reporting bounds

The planner validates each selected inline replacement on the real caller
stack. Record both the local reservations and the provenance of the bounds
helpers so that the reporting pass can replace them after pruning.
-/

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

namespace ArrayCoverage

open InlineProof (Runs read write load store equal binary konst invoke done branch bodySafe fallbackName)

set_option maxHeartbeats 1000000 in
theorem set_stack (ctx : CheckContext)
    (hMem : ctx.module.memory.isSome = true)
    (hLoc : ∀ l ∈ setRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hDec : ctx.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some ⟨#[.tobject, .uint32], #[]⟩)
    (hCall : ctx.callSignature? (.declaration (ResidentArray.externalName `Array.set)) =
      some ⟨#[.erased, .object, .tobject, .tobject, .erased], #[.object]⟩) :
    StackPolymorphicFor ctx setRewrite.signature setRewrite.body := by
  have run (labs : List LabelTarget) (base : Option OperandStack) (actual : OperandStack)
      (hm : stackMatches actual [.erased, .object, .tobject, .tobject, .erased] = true) :
      Runs {ctx with labels := labs} base actual setRewrite.body [.object] := by
    let ctx' := {ctx with labels := labs}
    have hMem : ctx'.module.memory.isSome = true := hMem
    have hDec : ctx'.callSignature? (.declaration ResidentRelease.decrementOnceName) =
        some ⟨#[.tobject, .uint32], #[]⟩ := hDec
    have hCall : ctx'.callSignature? (.declaration (ResidentArray.externalName `Array.set)) =
        some ⟨#[.erased, .object, .tobject, .tobject, .erased], #[.object]⟩ := hCall
    have h_erased : ctx'.localKind? ⟨`_fir_inline_Array_set_erased⟩ = some .erased :=
      hLoc (⟨`_fir_inline_Array_set_erased⟩, .erased) (by decide +kernel)
    have h_array : ctx'.localKind? ⟨`_fir_inline_Array_set_array⟩ = some .object :=
      hLoc (⟨`_fir_inline_Array_set_array⟩, .object) (by decide +kernel)
    have h_index_param : ctx'.localKind? ⟨`_fir_inline_Array_set_index_param⟩ = some .tobject :=
      hLoc (⟨`_fir_inline_Array_set_index_param⟩, .tobject) (by decide +kernel)
    have h_value : ctx'.localKind? ⟨`_fir_inline_Array_set_value⟩ = some .tobject :=
      hLoc (⟨`_fir_inline_Array_set_value⟩, .tobject) (by decide +kernel)
    have h_index : ctx'.localKind? ⟨`_fir_inline_Array_set_index⟩ = some .uint32 :=
      hLoc (⟨`_fir_inline_Array_set_index⟩, .uint32) (by decide +kernel)
    have h_cursor : ctx'.localKind? ⟨`_fir_inline_Array_set_cursor⟩ = some .uint32 :=
      hLoc (⟨`_fir_inline_Array_set_cursor⟩, .uint32) (by decide +kernel)
    have h_element : ctx'.localKind? ⟨`_fir_inline_Array_set_element⟩ = some .tobject :=
      hLoc (⟨`_fir_inline_Array_set_element⟩, .tobject) (by decide +kernel)
    have h_result : ctx'.localKind? ⟨`_fir_inline_Array_set_result⟩ = some .object :=
      hLoc (⟨`_fir_inline_Array_set_result⟩, .object) (by decide +kernel)
    have len := stackMatches_len_eq hm
    obtain ⟨a0, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    obtain ⟨a1, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    obtain ⟨a2, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    obtain ⟨a3, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    obtain ⟨a4, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    have hn : actual = [] := by simpa using len
    subst actual
    simp [stackMatches] at hm
    obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := hm
    refine write (xs := [a0, a1, a2, a3]) h_erased ha4 (write (xs := [a0, a1, a2]) h_value ha3 (write (xs := [a0, a1]) h_index_param ha2 ?_))
    refine write (xs := [a0]) h_array ha1 (write (xs := []) h_erased ha0 (read h_array ?_))
    refine load [] hMem rfl (k := .uint32) rfl (konst (k := .uint32) rfl (equal rfl (branch ?_ ?_ ?_)))
    · refine read h_index_param (konst (k := .uint32) rfl (binary (.inr (.inl rfl)) rfl rfl ?_))
      refine write (xs := []) h_index rfl (read h_index (write (xs := []) h_cursor rfl ?_))
      refine read h_cursor (read h_cursor (binary (.inr (.inr (.inl rfl))) rfl rfl ?_))
      refine write (xs := []) h_cursor rfl (read h_cursor (read h_cursor ?_))
      refine binary (.inr (.inr (.inl rfl))) rfl rfl (write (xs := []) h_cursor rfl (read h_array ?_))
      refine konst (k := .uint32) rfl (binary (.inr (.inr (.inl rfl))) rfl rfl (read h_cursor ?_))
      refine binary (.inr (.inr (.inl rfl))) rfl rfl (write (xs := []) h_cursor rfl (read h_cursor ?_))
      refine load [] hMem rfl (k := .tobject) rfl (write (xs := []) h_element rfl (read h_element ?_))
      refine konst (k := .uint32) rfl (binary (.inl rfl) rfl rfl (branch ?_ ?_ ?_))
      · exact done
      · refine read h_element (konst (k := .tobject) rfl (equal rfl (branch ?_ ?_ ?_)))
        · exact done
        · exact read h_element (konst (k := .uint32) rfl (invoke hDec done))
        · exact done
      · refine read h_cursor (read h_value (store hMem rfl ?_))
        exact read h_array (write (xs := []) h_result rfl done)
    · refine read h_erased (read h_array (read h_index_param ?_))
      refine read h_value (read h_erased (invoke hCall ?_))
      exact write (xs := []) h_result rfl done
    · exact read h_result done
  have dead := fun labs => run labs none [.erased, .object, .tobject, .tobject, .erased] (by decide +kernel)
  exact ⟨(dead []).2, fun labs remaining actual h => (run labs (some remaining) actual h).1,
    fun labs => (dead labs).1⟩

set_option maxHeartbeats 1000000 in
theorem setBang_stack (ctx : CheckContext)
    (hMem : ctx.module.memory.isSome = true)
    (hLoc : ∀ l ∈ setBangRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hDec : ctx.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some ⟨#[.tobject, .uint32], #[]⟩)
    (hCall : ctx.callSignature? (.declaration (ResidentArray.externalName `Array.set!)) =
      some ⟨#[.erased, .object, .tobject, .tobject], #[.object]⟩) :
    StackPolymorphicFor ctx setBangRewrite.signature setBangRewrite.body := by
  have run (labs : List LabelTarget) (base : Option OperandStack) (actual : OperandStack)
      (hm : stackMatches actual [.erased, .object, .tobject, .tobject] = true) :
      Runs {ctx with labels := labs} base actual setBangRewrite.body [.object] := by
    let ctx' := {ctx with labels := labs}
    have hMem : ctx'.module.memory.isSome = true := hMem
    have hDec : ctx'.callSignature? (.declaration ResidentRelease.decrementOnceName) =
        some ⟨#[.tobject, .uint32], #[]⟩ := hDec
    have hCall : ctx'.callSignature? (.declaration (ResidentArray.externalName `Array.set!)) =
        some ⟨#[.erased, .object, .tobject, .tobject], #[.object]⟩ := hCall
    have h_erased : ctx'.localKind? ⟨`_fir_inline_Array_setBang_erased⟩ = some .erased :=
      hLoc (⟨`_fir_inline_Array_setBang_erased⟩, .erased) (by decide +kernel)
    have h_array : ctx'.localKind? ⟨`_fir_inline_Array_setBang_array⟩ = some .object :=
      hLoc (⟨`_fir_inline_Array_setBang_array⟩, .object) (by decide +kernel)
    have h_index_param : ctx'.localKind? ⟨`_fir_inline_Array_setBang_index_param⟩ = some .tobject :=
      hLoc (⟨`_fir_inline_Array_setBang_index_param⟩, .tobject) (by decide +kernel)
    have h_value : ctx'.localKind? ⟨`_fir_inline_Array_setBang_value⟩ = some .tobject :=
      hLoc (⟨`_fir_inline_Array_setBang_value⟩, .tobject) (by decide +kernel)
    have h_index : ctx'.localKind? ⟨`_fir_inline_Array_setBang_index⟩ = some .uint32 :=
      hLoc (⟨`_fir_inline_Array_setBang_index⟩, .uint32) (by decide +kernel)
    have h_cursor : ctx'.localKind? ⟨`_fir_inline_Array_setBang_cursor⟩ = some .uint32 :=
      hLoc (⟨`_fir_inline_Array_setBang_cursor⟩, .uint32) (by decide +kernel)
    have h_element : ctx'.localKind? ⟨`_fir_inline_Array_setBang_element⟩ = some .tobject :=
      hLoc (⟨`_fir_inline_Array_setBang_element⟩, .tobject) (by decide +kernel)
    have h_result : ctx'.localKind? ⟨`_fir_inline_Array_setBang_result⟩ = some .object :=
      hLoc (⟨`_fir_inline_Array_setBang_result⟩, .object) (by decide +kernel)
    have h_eligible : ctx'.localKind? ⟨`_fir_inline_Array_setBang_eligible⟩ = some .uint32 :=
      hLoc (⟨`_fir_inline_Array_setBang_eligible⟩, .uint32) (by decide +kernel)
    have len := stackMatches_len_eq hm
    obtain ⟨a0, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    obtain ⟨a1, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    obtain ⟨a2, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    obtain ⟨a3, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    have hn : actual = [] := by simpa using len
    subst actual
    simp [stackMatches] at hm
    obtain ⟨ha0, ha1, ha2, ha3⟩ := hm
    refine write (xs := [a0, a1, a2]) h_value ha3 (write (xs := [a0, a1]) h_index_param ha2 (write (xs := [a0]) h_array ha1 ?_))
    refine write (xs := []) h_erased ha0 (konst (k := .uint32) rfl (write (xs := []) h_eligible rfl ?_))
    refine read h_array (load [] hMem rfl (k := .uint32) rfl (konst (k := .uint32) rfl ?_))
    refine equal rfl (branch ?_ ?_ ?_)
    · refine read h_index_param (konst (k := .uint32) rfl (binary (.inl rfl) rfl rfl (branch ?_ ?_ ?_)))
      · refine read h_index_param (konst (k := .uint32) rfl (binary (.inr (.inl rfl)) rfl rfl ?_))
        refine write (xs := []) h_index rfl (read h_index (read h_array ?_))
        refine load [.uint32] hMem rfl (k := .uint32) rfl (binary (.inr (.inr (.inr rfl))) rfl rfl (branch ?_ ?_ ?_))
        · exact konst (k := .uint32) rfl (write (xs := []) h_eligible rfl done)
        · exact done
        · exact done
      · exact done
      · exact done
    · exact done
    · refine read h_eligible (branch ?_ ?_ ?_)
      · refine read h_index (write (xs := []) h_cursor rfl (read h_cursor ?_))
        refine read h_cursor (binary (.inr (.inr (.inl rfl))) rfl rfl (write (xs := []) h_cursor rfl ?_))
        refine read h_cursor (read h_cursor (binary (.inr (.inr (.inl rfl))) rfl rfl ?_))
        refine write (xs := []) h_cursor rfl (read h_array (konst (k := .uint32) rfl ?_))
        refine binary (.inr (.inr (.inl rfl))) rfl rfl (read h_cursor (binary (.inr (.inr (.inl rfl))) rfl rfl ?_))
        refine write (xs := []) h_cursor rfl (read h_cursor (load [] hMem rfl (k := .tobject) rfl ?_))
        refine write (xs := []) h_element rfl (read h_element (konst (k := .uint32) rfl ?_))
        refine binary (.inl rfl) rfl rfl (branch ?_ ?_ ?_)
        · exact done
        · refine read h_element (konst (k := .tobject) rfl (equal rfl (branch ?_ ?_ ?_)))
          · exact done
          · exact read h_element (konst (k := .uint32) rfl (invoke hDec done))
          · exact done
        · refine read h_cursor (read h_value (store hMem rfl ?_))
          exact read h_array (write (xs := []) h_result rfl done)
      · refine read h_erased (read h_array (read h_index_param ?_))
        exact read h_value (invoke hCall (write (xs := []) h_result rfl done))
      · exact read h_result done
  have dead := fun labs => run labs none [.erased, .object, .tobject, .tobject] (by decide +kernel)
  exact ⟨(dead []).2, fun labs remaining actual h => (run labs (some remaining) actual h).1,
    fun labs => (dead labs).1⟩

/-- Inline replacement of a registered Array call preserves the validator's
stack effect and cannot introduce runtime or global dependencies. -/
theorem inline_coverage (rw : ResidentCallSite.Rewrite)
    (hr : rw ∈ ResidentArray.trustedCallSiteRewrites.toList) (ctx : CheckContext)
    (hMem : ctx.module.memory.isSome = true)
    (hLoc : ∀ l ∈ rw.locals.toList, ctx.localKind? l.1 = some l.2)
    (hDec : ctx.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some ⟨#[.tobject, .uint32], #[]⟩)
    (hCall : ∀ n, rw.target = .declaration n →
      ctx.callSignature? (.declaration (ResidentArray.externalName n)) = some rw.signature) :
    StackPolymorphicFor ctx rw.signature rw.body ∧
    (∀ i ∈ rw.body, NoRuntimeOpInstr i) ∧ rw.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList rw.body = true := by
  change rw ∈ [setRewrite, setBangRewrite] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have safe : bodySafe rw = true := hr.elim (fun h => h.symm ▸ bothSafe.1) (fun h => h.symm ▸ bothSafe.2)
  simp only [bodySafe, Bool.and_eq_true] at safe
  refine ⟨?_, fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp safe.1.1 i hi), safe.1.2, safe.2⟩
  rcases hr with rfl | rfl
  · exact set_stack ctx hMem hLoc hDec (hCall `Array.set rfl)
  · exact setBang_stack ctx hMem hLoc hDec (hCall `Array.set! rfl)

/-- Every inline provider is validated against the fallback name chosen by
the linker, with the original call signature and arbitrary lower stack. -/
theorem site_coverage (rw : ResidentCallSite.Rewrite)
    (hr : rw ∈ SiteTable.all.toList) (ctx : CheckContext)
    (hMem : ctx.module.memory.isSome = true)
    (hLoc : ∀ l ∈ rw.locals.toList, ctx.localKind? l.1 = some l.2)
    (hDec : ctx.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some ⟨#[.tobject, .uint32], #[]⟩)
    (hCall : ∀ n, rw.target = .declaration n →
      ctx.callSignature? (.declaration (fallbackName n)) = some rw.signature) :
    StackPolymorphicFor ctx rw.signature rw.body ∧
    (∀ i ∈ rw.body, NoRuntimeOpInstr i) ∧ rw.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList rw.body = true := by
  rcases SiteTable.cases_mem rw hr with h | h
  · exact InlineProof.numeric_coverage rw h ctx hLoc hCall
  refine inline_coverage rw h ctx hMem hLoc hDec ?_
  intro n ht
  change rw ∈ [setRewrite, setBangRewrite] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · change CallTarget.declaration `Array.set = .declaration n at ht
    cases ht
    have hc := hCall `Array.set rfl
    rw [fallbackName, ite_eq_right (by decide +kernel)] at hc
    exact hc
  · change CallTarget.declaration `Array.set! = .declaration n at ht
    cases ht
    have hc := hCall `Array.set! rfl
    rw [fallbackName, ite_eq_right (by decide +kernel)] at hc
    exact hc

/-- Replace any checked inline call at any stack depth, including unreachable
code. The replacement can use the locals and signatures of the linked module. -/
theorem inline_call_checked (rw : ResidentCallSite.Rewrite)
    (hr : rw ∈ SiteTable.all.toList)
    (src dst : CheckContext) (stack : Option OperandStack) (fl : Flow)
    (hSig : src.callSignature? rw.target = some rw.signature)
    (hMem : dst.module.memory.isSome = true)
    (hLoc : ∀ l ∈ rw.locals.toList, dst.localKind? l.1 = some l.2)
    (hDec : dst.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some ⟨#[.tobject, .uint32], #[]⟩)
    (hCall : ∀ n, rw.target = .declaration n →
      dst.callSignature? (.declaration (fallbackName n)) = some rw.signature)
    (ok : checkInstruction src stack (.call rw.target) = .ok fl) :
    checkInstructions dst stack rw.body = .ok fl := by
  have poly := (site_coverage rw hr dst hMem hLoc hDec hCall).1
  unfold checkInstruction at ok
  rw [hSig] at ok
  cases stack with
  | none =>
    simp only [Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
    subst fl
    simpa using poly.onUnreach dst.labels
  | some xs =>
    simp only [Option.mapM, Bind.bind, Except.bind, pure, Except.pure] at ok
    cases hp : popKinds src.function.name xs rw.signature.params.toList with
    | error err => rw [hp] at ok; cases ok
    | ok pre =>
      rw [hp] at ok
      simp only [Functor.map, Except.map, Except.ok.injEq] at ok
      subst fl
      unfold popKinds at hp
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hp
      split at hp
      · cases hp
      · split at hp
        · rename_i _ matchesArgs
          simp only [Except.ok.injEq] at hp
          have eq : pre ++ xs.drop (xs.length - rw.signature.params.toList.length) = xs := by
            rw [← hp, List.take_append_drop]
          rw [← eq]
          simpa using poly.onStack dst.labels pre _ matchesArgs
        · cases hp

theorem arr_all_twoPart :
    ResidentArray.availableExternalDeclarations.toList.all ExtNames.isTwoPartIdent = true := by
  decide +kernel

theorem arr_externalName_eq_plain {d : Name}
    (hd : d ∈ ResidentArray.availableExternalDeclarations.toList) :
    ResidentArray.externalName d = ExtNames.plainExtName d :=
  ExtNames.externalName_eq_plain (List.all_eq_true.mp arr_all_twoPart d hd)

def trustedFns := rarrFunctionsFor rarrTrustedCalls

def auxiliaries := #[ResidentArray.allocateEmptyName, ResidentArray.allocateListConsName,
  ResidentArray.swapElementsName]

def arrPlainHelperNames : Array Name :=
  auxiliaries ++ ResidentArray.availableExternalDeclarations.map ExtNames.plainExtName

theorem arr_helperNames_eq_plain :
    ResidentArray.helperNames = arrPlainHelperNames := by
  apply Array.ext'
  simp only [ResidentArray.helperNames, ResidentArray.externalHelperNames, arrPlainHelperNames,
    auxiliaries, Array.toList_append, Array.toList_map]
  congr 1
  exact List.map_congr_left fun d hd => arr_externalName_eq_plain hd

def arrFnDeclOrder : Array Name := #[
  `Array.size, `Array.usize, `Array.get!InternalBorrowed, `Array.emptyWithCapacity,
  `Array.mkEmpty, `Array.getInternalBorrowed, `Array.getInternal, `Array.ugetBorrowed,
  `Array.uget, `Array.push, `Array.pop, `Array.get!Internal, `Array.uset, `Array.set,
  `Array.set!, `Array.swap, `Array.replicate, `Array.mk, `Array.toList]

def arrPlainFnNames := auxiliaries ++ arrFnDeclOrder.map ExtNames.plainExtName

theorem arr_fn_names_eq_plain :
    (trustedFns.map (·.name)).toList = arrPlainFnNames.toList := by
  have hRaw : trustedFns.toList.map (·.name) =
      auxiliaries.toList ++ arrFnDeclOrder.toList.map ResidentArray.externalName := rfl
  have hOrdSub : arrFnDeclOrder.toList.all ResidentArray.availableExternalDeclarations.contains = true := by
    decide +kernel
  rw [Array.toList_map, hRaw, arrPlainFnNames, Array.toList_append, Array.toList_map]
  congr 1
  exact List.map_congr_left fun d hd =>
    arr_externalName_eq_plain (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (List.all_eq_true.mp hOrdSub d hd)))

/-- Order-preserving subsets of the two update rewrites can be used in a
single caller. It is enough to check all 17 temporary names once. -/
theorem requested_nodup (fn : Function) (select : ResidentCallSite.Rewrite → Bool) :
    (((ResidentArray.trustedCallSiteRewrites.filter select).toList.flatMap
      (requestedLocals fn)).map Prod.fst).Nodup := by
  have full : ((ResidentArray.trustedCallSiteRewrites.toList.flatMap
      fun rw => rw.locals.toList).map Prod.fst).Nodup := by
    apply list_nodup_of_map FVarId.name
    decide +kernel
  refine List.Nodup.sublist ?_ full
  apply List.Sublist.map
  rw [Array.toList_filter]
  generalize ResidentArray.trustedCallSiteRewrites.toList = xs
  induction xs with
  | nil => exact List.Sublist.refl []
  | cons r rs ih =>
    rw [List.filter_cons, List.flatMap_cons]
    split
    · rw [List.flatMap_cons, requestedLocals]
      split
      · exact List.Sublist.append (List.Sublist.refl _) ih
      · exact ih.trans (List.sublist_append_right _ _)
    · exact ih.trans (List.sublist_append_right _ _)

/-- Reserve exactly the temporaries for selected calls that occur, in
the order the linked validator uses for local lookup. -/
theorem reserve_updates (fn : Function) (select : ResidentCallSite.Rewrite → Bool)
    (fresh : ∀ r ∈ (ResidentArray.trustedCallSiteRewrites.filter select).toList,
      fn.body.any (rcsInstructionCalls r.target) = true → ∀ l ∈ r.locals.toList,
      fn.params.any (·.1 == l.1) = false ∧ fn.locals.any (·.1 == l.1) = false) :
    let rws := ResidentArray.trustedCallSiteRewrites.filter select
    ResidentCallSite.reserveLocals rws fn = .ok
      { fn with locals := fn.locals ++ (rws.toList.flatMap (requestedLocals fn)).toArray } := by
  apply reserveLocals_distinct_ok _ _ (requested_nodup fn select)
  intro l hl
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hl
  unfold requestedLocals at h
  split at h
  · rename_i used
    exact fresh r hr used l h
  · cases h

private theorem lookup_of_entry {l : List (FVarId × AbiKind)}
    (nd : (l.map Prod.fst).Nodup) {v : FVarId} {k : AbiKind} (h : (v, k) ∈ l) :
    findLocalKind? l v = some k := by
  induction l with
  | nil => cases h
  | cons p tl ih =>
    obtain ⟨x, kind⟩ := p
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with e | h
    · cases e; simp [findLocalKind?]
    · have hNe : x.name ≠ v.name := by
        intro e
        have eq : x = v := by cases x; cases v; exact congrArg FVarId.mk e
        exact nd.1 (List.mem_map.mpr ⟨(v, k), h, eq.symm⟩)
      simp [findLocalKind?, hNe, ih nd.2 h]

private theorem lookup_append {l : List (FVarId × AbiKind)}
    (tail : List (FVarId × AbiKind)) {v : FVarId} {k : AbiKind}
    (h : findLocalKind? l v = some k) :
    findLocalKind? (l ++ tail) v = some k := by
  induction l with
  | nil => cases h
  | cons p tl ih =>
    obtain ⟨x, kind⟩ := p
    simp only [List.cons_append, findLocalKind?] at h ⊢
    split <;> rename_i eq
    · simpa [eq] using h
    · exact ih (by simpa [eq] using h)

/-- The caller's local index remains valid and contains every temporary the
selected update bodies need. The body may already have been expanded. -/
theorem update_local_index (src dst : Fir.Wasm.Module) (fn : Function) (body : List Instruction)
    (select : ResidentCallSite.Rewrite → Bool)
    (hLD : firstDuplicateIndexed? ((fn.params ++ fn.locals).map Prod.fst) = none)
    (fresh : ∀ r ∈ (SiteTable.all.filter select).toList,
      fn.body.any (rcsInstructionCalls r.target) = true → ∀ l ∈ r.locals.toList,
      fn.params.any (·.1 == l.1) = false ∧ fn.locals.any (·.1 == l.1) = false) :
    let rws := SiteTable.all.filter select
    let out := { fn with body, locals := fn.locals ++ SiteLocals.collect (rws.toList.flatMap (requestedLocals fn)) }
    let ctx := validationContext dst.checkIndex dst out
    firstDuplicateIndexed? ((out.params ++ out.locals).map Prod.fst) = none ∧
    (∀ v k, (validationContext src.checkIndex src fn).localKind? v = some k → ctx.localKind? v = some k) ∧
    (∀ r ∈ rws.toList, fn.body.any (rcsInstructionCalls r.target) = true →
      ∀ l ∈ r.locals.toList, ctx.localKind? l.1 = some l.2) := by
  intro rws out ctx
  have comp := SiteTable.requested_compatible fn rws (by
    rw [Array.toList_filter]; exact List.filter_sublist.subset)
  have nd : ((out.params ++ out.locals).toList.map Prod.fst).Nodup := by
    simp only [out, ← Array.append_assoc, Array.toList_append]
    rw [List.map_append, List.nodup_append]
    refine ⟨by simpa [Array.toList_map] using firstDuplicateIndexed?_none_nodup _ hLD,
      SiteLocals.nodup _, ?_⟩
    intro x hx y hy e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp ((SiteLocals.mem_collect comp).mp hl)
    unfold requestedLocals at h
    split at h
    · rename_i used
      obtain ⟨hp0, hl0⟩ := fresh r hr used l h
      rw [← Array.any_toList] at hp0 hl0
      rcases List.mem_append.mp hp with hp | hp
      · exact Bool.noConfusion (hp0.symm.trans (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr e⟩))
      · exact Bool.noConfusion (hl0.symm.trans (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr e⟩))
    · cases h
  have hd := firstDuplicateIndexed?_none_of_nodup_poly ((out.params ++ out.locals).map Prod.fst)
    (by rwa [Array.toList_map])
  have lookup := validationContext_localKind?_of_nodup dst.checkIndex dst out hd
  refine ⟨hd, ?_, ?_⟩
  · intro v k hv
    rw [validationContext_localKind?_of_nodup src.checkIndex src fn hLD] at hv
    unfold ctx
    rw [lookup]
    simp only [validationContext, out, ← Array.append_assoc, Array.toList_append]
    exact lookup_append _ (by simpa [validationContext] using hv)
  · intro r hr hc l hl
    unfold ctx
    rw [lookup]
    apply lookup_of_entry nd
    simp only [out, Array.toList_append]
    exact List.mem_append_right _ (List.mem_append_right _ ((SiteLocals.mem_collect comp).mpr (List.mem_flatMap.mpr
      ⟨r, hr, by simpa [requestedLocals, hc] using hl⟩)))

def materialized (plan : rlRewritePlan) (fn : Function) :=
  let rws := rlPlanCallSiteRewrites plan
  { fn with
    body := rlRewriteInstructionsBatch plan fn.body
    locals := (ResidentCallSite.refineFunctionLocals rws fn).locals ++
      SiteLocals.collect (rws.toList.flatMap (requestedLocals fn)) }

theorem change_fresh {fn refined : Function} (h : NumericRefinement.Change fn refined)
    {rws : Array ResidentCallSite.Rewrite}
    (fresh : ∀ r ∈ rws.toList, fn.body.any (rcsInstructionCalls r.target) = true →
      ∀ l ∈ r.locals.toList, fn.params.any (·.1 == l.1) = false ∧ fn.locals.any (·.1 == l.1) = false) :
    ∀ r ∈ rws.toList, refined.body.any (rcsInstructionCalls r.target) = true →
      ∀ l ∈ r.locals.toList, refined.params.any (·.1 == l.1) = false ∧ refined.locals.any (·.1 == l.1) = false := by
  intro r hr used l hl
  rw [h.body] at used
  rw [h.params, h.same_names]
  exact fresh r hr used l hl

theorem materialized_eq (plan : rlRewritePlan) (fn : Function) :
    let rws := rlPlanCallSiteRewrites plan
    let g := ResidentCallSite.refineFunctionLocals rws fn
    materialized plan fn =
      { g with body := rlRewriteInstructionsBatch plan g.body
               locals := g.locals ++ SiteLocals.collect (rws.toList.flatMap (requestedLocals g)) } := by
  intro rws g
  have e : NumericRefinement.Change fn g := NumericRefinement.change rws fn
  have req : requestedLocals g = requestedLocals fn := by
    funext r
    simp only [requestedLocals, e.body]
  change ({ fn with body := rlRewriteInstructionsBatch plan fn.body
                    locals := g.locals ++ SiteLocals.collect (rws.toList.flatMap (requestedLocals fn)) } : Function) = _
  rw [e.body, req]
  simp only [e.name, e.params, e.results]

/-- The concrete batch pass allocates exactly the selected caller locals
and expands each call according to the plan, even when the map is empty. -/
theorem materialize_updates (fn : Function) (plan : rlRewritePlan)
    (select : ResidentCallSite.Rewrite → Bool)
    (hPlan : rlPlanCallSiteRewrites plan = SiteTable.all.filter select)
    (fresh : ∀ r ∈ (SiteTable.all.filter select).toList,
      fn.body.any (rcsInstructionCalls r.target) = true → ∀ l ∈ r.locals.toList,
      fn.params.any (·.1 == l.1) = false ∧ fn.locals.any (·.1 == l.1) = false) :
    rlRewriteFunctionBatch plan fn = .ok (materialized plan fn) := by
  rw [materialized_eq]
  let rws := SiteTable.all.filter select
  let g := ResidentCallSite.refineFunctionLocals rws fn
  have comp := SiteTable.requested_compatible g rws (by
    rw [Array.toList_filter]; exact List.filter_sublist.subset)
  have reserved := SiteLocals.reserve rws g comp
    (change_fresh (NumericRefinement.change rws fn) fresh)
  unfold rlRewriteFunctionBatch
  dsimp only
  rw [hPlan, reserved]
  simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  split
  · rename_i hEmp
    have hNone : ∀ t, (rlPlanCallRewrites plan).get? t = none := by
      intro t
      have h := Std.HashMap.isEmpty_iff_forall_contains.mp hEmp t
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_eq_none
        (fun ht => Bool.noConfusion (h.symm.trans (Std.HashMap.contains_iff_mem.mpr ht)))]
    have hid : ∀ xs, rlRewriteInstructionsBatch plan xs = xs := by
      intro xs
      induction hsz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
        subst hsz
        cases xs with
        | nil => rw [rlRewriteInstructionsBatch]; rfl
        | cons i rest =>
          rw [rlRewriteInstructionsBatch, List.flatMap_cons, ← rlRewriteInstructionsBatch,
            ih (sizeOf rest) (by simp +arith) rest rfl]
          cases i with
          | call t =>
            unfold rlRewriteInstructionBatch
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hNone]
            rfl
          | block _ b | loop _ b =>
            unfold rlRewriteInstructionBatch
            rw [ih (sizeOf b) (by simp +arith) b rfl]; rfl
          | ifElse t e =>
            unfold rlRewriteInstructionBatch
            rw [ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]; rfl
          | _ => unfold rlRewriteInstructionBatch; rfl
    rw [hid]
  · rfl

/-- Validation of a registry of unconditional replacements, including
the combined runtime and external registry at entry to the linker. -/
theorem validate_unconditional (m : Fir.Wasm.Module) (rws : Array ResidentCallSite.Rewrite)
    (hNd : (rws.toList.map (·.target)).Nodup)
    (hSig : ∀ r ∈ rws.toList, m.callSignature? r.target = some r.signature)
    (hPlain : ∀ r ∈ rws.toList, r.conditionalResultRefinement? = none) :
    ResidentCallSite.validateRewrites rws m = .ok () := by
  let Map := Std.HashMap CallTarget Nat
  have loop : ∀ (xs : List (ResidentCallSite.Rewrite × Nat)) (seen : Map)
      (step : ResidentCallSite.Rewrite × Nat → Map → Except ResidentCallSite.Error (ForInStep Map)),
      (xs.map (·.1.target)).Nodup →
      (∀ p ∈ xs, seen.get? p.1.target = none) →
      (∀ p ∈ xs, ∀ prev : Map, prev.get? p.1.target = none →
        step p prev = .ok (.yield (prev.insert p.1.target p.2))) →
      ∃ last, ForIn.forIn xs seen step = .ok last := by
    intro xs
    induction xs with
    | nil => intro seen _ _ _ _; exact ⟨seen, rfl⟩
    | cons hd tl ih =>
      intro seen step hn hf hstep
      rw [List.forIn_cons, hstep hd List.mem_cons_self seen (hf hd List.mem_cons_self)]
      rw [List.map_cons, List.nodup_cons] at hn
      apply ih _ step hn.2 _ (fun p hp => hstep p (List.mem_cons_of_mem _ hp))
      intro p hp
      have ne : hd.1.target ≠ p.1.target := fun h =>
        hn.1 (List.mem_map.mpr ⟨p, hp, h.symm⟩)
      rw [Std.HashMap.get?_insert]
      simp only [beq_iff_eq, ne, ↓reduceIte]
      exact hf p (List.mem_cons_of_mem _ hp)
  unfold ResidentCallSite.validateRewrites
  dsimp only
  rw [← Array.forIn_toList]
  have hProj : rws.zipIdx.toList.map Prod.fst = rws.toList := by simp
  generalize hStep : ForIn.forIn (m := Except ResidentCallSite.Error) rws.zipIdx.toList _ _ = ans
  have hOK : ∃ last, ans = .ok last := by
    rw [← hStep]
    apply loop
    · rw [← hProj, List.map_map] at hNd
      exact hNd
    · intro p _; simp
    · rintro ⟨r, i⟩ hr prev hp
      have hR : r ∈ rws.toList := by
        rw [← hProj]
        exact List.mem_map.mpr ⟨_, hr, rfl⟩
      simp only [hp, hSig r hR, hPlain r hR, signature_beq_refl, ↓reduceIte,
        pure, Except.pure]
  obtain ⟨last, rfl⟩ := hOK
  rfl

/-- Both the full policy and the second planning batch select from this
ordered registry. The signature check is the only module-dependent part. -/
theorem validate_updates (m : Fir.Wasm.Module) (rws : Array ResidentCallSite.Rewrite)
    (hSub : rws.toList.Sublist (rrGetTagCallSiteRewrite :: ResidentArray.trustedCallSiteRewrites.toList))
    (hSig : ∀ r ∈ rws.toList, m.callSignature? r.target = some r.signature) :
    ResidentCallSite.validateRewrites rws m = .ok () := by
  apply SiteTable.validate m rws _ hSig
  refine hSub.trans (List.Sublist.cons_cons _ ?_)
  rw [SiteTable.entries]
  change [ResidentArray.trustedCallSiteRewrites[0]!, ResidentArray.trustedCallSiteRewrites[1]!].Sublist _
  iterate 8 apply List.Sublist.cons
  apply List.Sublist.cons_cons
  apply List.Sublist.cons_cons
  exact List.nil_sublist _

private theorem map_checked (orig dest : CheckContext) (rename : Name → Name)
    (hName : orig.function.name = dest.function.name)
    (hRes : orig.function.results = dest.function.results)
    (mono : ∀ v k, orig.localKind? v = some k → dest.localKind? v = some k)
    (hMem : dest.module.memory.isSome = true)
    (glob : ∀ (idx : Nat) (k : AbiKind), orig.globalKinds[idx]? = some k → dest.globalKinds[idx]? = some k)
    (hDecl : ∀ c sig, orig.callSignature? (.declaration c) = some sig →
      dest.callSignature? (.declaration (rename c)) = some sig) :
    ∀ (labs : List LabelTarget) (xs : List Instruction) st fl,
      (∀ i ∈ xs, ∀ op, ¬ HasRuntimeOpInstr op i) →
      checkInstructions { orig with labels := labs } st xs = .ok fl →
      checkInstructions { dest with labels := labs } st
        (xs.map (Instruction.mapCalls rename (fun _ => none))) = .ok fl := by
    intro labs xs st fl noRt ok
    let mid := { orig with labels := labs, locals := dest.locals, localIndex? := dest.localIndex? }
    have hMid : checkInstructions mid st xs = .ok fl :=
      checkInstructions_mono_rt (ctx1 := { orig with labels := labs }) (ctx2 := mid) rfl rfl mono rfl id
        (fun _ _ h => h) (fun _ _ h => h) (fun op _ ⟨i, hi, h⟩ => absurd h (noRt i hi op)) ok
    exact checkInstructions_callMap rename (fun _ => none) mid { dest with labels := labs }
      hName hRes (fun _ => rfl) rfl (fun _ => hMem) glob hDecl xs
      (fun op _ ⟨i, hi, h⟩ => absurd h (noRt i hi op))
      (fun op _ _ ⟨i, hi, h⟩ => absurd h (noRt i hi op)) st fl hMid

set_option maxHeartbeats 600000 in
/-- Validate the actual batch output for an arbitrary caller. The plan can
mix ordinary declaration renaming, runtime helpers, inline arithmetic and
Array updates. It must leave the module's nullary cache initializers alone. -/
theorem validate_update_batch (src dst : Fir.Wasm.Module) (source : Function)
    (plan : rlRewritePlan) (select : ResidentCallSite.Rewrite → Bool) (rename : Name → Name)
    (hPlan : rlPlanCallSiteRewrites plan = SiteTable.all.filter select)
    (initialFresh : ∀ r ∈ (SiteTable.all.filter select).toList,
      source.body.any (rcsInstructionCalls r.target) = true → ∀ l ∈ r.locals.toList,
      source.params.any (·.1 == l.1) = false ∧ source.locals.any (·.1 == l.1) = false)
    (ready : NumericRefinement.Ready (rlPlanCallSiteRewrites plan) source)
    (hMem : dst.memory.isSome = true)
    (hGlob : dst.globalKinds = src.globalKinds)
    (hInit : dst.initializers = src.initializers)
    (hKeep : ∀ c ∈ src.initializers.toList, (rlPlanCallRewrites plan).get? (.declaration c) = none)
    (hDecl : ∀ c sig, src.checkIndex.callSignature? (.declaration c) = some sig →
      dst.checkIndex.callSignature? (.declaration (rename c)) = some sig)
    (hId : ∀ c, (rlPlanCallRewrites plan).get? (.declaration c) = none → rename c = c)
    (hRepl : ∀ c body, (rlPlanCallRewrites plan).get? (.declaration c) = some body →
      body = [.call (.declaration (rename c))] ∨
      ∃ r ∈ (rlPlanCallSiteRewrites plan).toList, r.target = .declaration c ∧
        body = r.body ∧ rename c = fallbackName c ∧
        src.checkIndex.callSignature? r.target = some r.signature)
    (initialRt : ∀ op, (∃ i ∈ source.body, HasRuntimeOpInstr op i) →
      ∃ n, (rlPlanCallRewrites plan).get? (.runtime op) = some [.call (.declaration n)] ∧
        ∀ sig, src.checkIndex.callSignature? (.runtime op) = some sig →
          dst.checkIndex.callSignature? (.declaration n) = some sig)
    (hDec : dst.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some ⟨#[.tobject, .uint32], #[]⟩)
    (initialVal : validateFunctionWithIndex src.checkIndex src source = .ok ())
    (initialCache : CacheGlobalIndicesBackedInInstrs src source.name (functionCalls source []) source.body) :
    ∃ out, rlRewriteFunctionBatch plan source = .ok out ∧
      out.name = source.name ∧ out.signature = source.signature ∧
      validateFunctionWithIndex dst.checkIndex dst out = .ok () ∧
      CacheGlobalIndicesBackedInInstrs dst out.name (functionCalls out []) out.body ∧
      ∀ i ∈ out.body, NoRuntimeOpInstr i := by
  let rws := SiteTable.all.filter select
  obtain ⟨fn, refined⟩ : ∃ fn, ResidentCallSite.refineFunctionLocals rws source = fn := ⟨_, rfl⟩
  have e : NumericRefinement.Change source fn := by
    rw [← refined]; exact NumericRefinement.change rws source
  rw [hPlan] at ready
  have hVal := NumericRefinement.validated rws source src src.checkIndex ready initialVal
  rw [refined] at hVal
  have fresh := change_fresh e initialFresh
  have hRt : ∀ op, (∃ i ∈ fn.body, HasRuntimeOpInstr op i) →
      ∃ n, (rlPlanCallRewrites plan).get? (.runtime op) = some [.call (.declaration n)] ∧
        ∀ sig, src.checkIndex.callSignature? (.runtime op) = some sig →
          dst.checkIndex.callSignature? (.declaration n) = some sig := by
    rw [e.body]; exact initialRt
  have hCache : CacheGlobalIndicesBackedInInstrs src fn.name (functionCalls fn []) fn.body := by
    simp only [functionCalls, e.name, e.body] at initialCache ⊢
    exact initialCache
  let out := { fn with
    body := rlRewriteInstructionsBatch plan fn.body
    locals := fn.locals ++ SiteLocals.collect (rws.toList.flatMap (requestedLocals fn)) }
  let orig := validationContext src.checkIndex src fn
  let dest := validationContext dst.checkIndex dst out
  have hd : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) = none := by
    unfold validateFunctionWithIndex at hVal
    simp only [Bind.bind, Except.bind] at hVal
    cases h : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
    | none => rfl
    | some _ => rw [h] at hVal; simp [throw, throwThe, MonadExceptOf.throw] at hVal
  obtain ⟨hd', mono, temps⟩ := update_local_index src dst fn out.body select hd fresh
  have glob : ∀ (idx : Nat) (k : AbiKind), orig.globalKinds[idx]? = some k → dest.globalKinds[idx]? = some k := by
    intro idx k
    simp [orig, dest, validationContext, CheckContext.globalKinds, Module.checkIndex, hGlob]
  have mapped := map_checked orig dest rename rfl rfl mono hMem glob hDecl
  have props := rewriteInstructionsBatch_props_of_declarations plan
    (origCtx := orig) (newCtx := dest) rfl rfl mono rfl (fun _ => hMem) glob
    (fun c sig hg hs => by
      have h := hDecl c sig hs
      rw [hId c hg] at h
      exact h)
    (by
      intro i labs fixed noRt st fl ok
      have h := mapped labs [i] st fl (by simpa using noRt) (by
        rw [checkInstructions_cons, ok]; simp [checkInstructions, Bind.bind, Except.bind, pure, Except.pure])
      simpa only [List.map_cons, List.map_nil, fixed] using h)
    fn.body
    (by
      intro c body hc hg
      rcases hRepl c body hg with rfl | ⟨r, hr, ht, rfl, hn, hs⟩
      · refine ⟨?_, by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
          by simp [NoCacheGlobalAccessInInstrs], by simp [HasRuntimeOpInstr]⟩
        intro labs st fl ok
        have h := mapped labs [.call (.declaration c)] st fl (by simp [HasRuntimeOpInstr]) (by
          rw [checkInstructions_cons, ok]; simp [checkInstructions, Bind.bind, Except.bind, pure, Except.pure])
        simpa [Instruction.mapCalls] using h
      · rw [hPlan] at hr
        have hr' := Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hr)).1
        have hLoc := temps r hr (by rw [ht]; exact hc)
        have hCall : ∀ n, r.target = .declaration n →
            dest.callSignature? (.declaration (fallbackName n)) = some r.signature := by
          intro n h
          have e : c = n := by rw [ht] at h; cases h; rfl
          subst n
          rw [ht] at hs
          rw [← hn]
          exact hDecl c r.signature hs
        obtain ⟨poly, nr, ng, _⟩ := site_coverage r hr' dest hMem hLoc hDec hCall
        refine ⟨?_, poly.noLabels, noCacheGlobal_of_noGlobalAccess _ _ ng,
          fun op i hi => noRuntimeOp_not_hasRuntimeOp i (nr i hi) op⟩
        intro labs st fl ok
        rw [← ht] at ok
        exact inline_call_checked r hr' { orig with labels := labs } { dest with labels := labs }
          st fl hs hMem hLoc hDec hCall ok)
    (by
      intro op body sig used hg hs
      obtain ⟨n, he, h⟩ := hRt op used
      rw [he] at hg; cases hg
      exact stackPolymorphicFor_call_decl dest sig n (h sig hs))
    (by
      intro op sig used hg
      obtain ⟨_, he, _⟩ := hRt op used
      rw [he] at hg; cases hg)
    (by
      intro op body used hg
      obtain ⟨_, he, _⟩ := hRt op used
      rw [he] at hg; cases hg
      simp [collectLabels_eq_flatMap, collectLabelsInstruction])
    (by
      intro op body used hg
      obtain ⟨_, he, _⟩ := hRt op used
      rw [he] at hg; cases hg
      simp [NoCacheGlobalAccessInInstrs])
  have mat := materialize_updates source plan select hPlan initialFresh
  rw [materialized_eq] at mat
  rw [hPlan, show ResidentCallSite.refineFunctionLocals (SiteTable.all.filter select) source = fn from refined] at mat
  refine ⟨out, mat, e.name, e.signature, ?_, ?_, ?_⟩
  · have hdOut : firstDuplicateIndexed? ((out.params ++ out.locals).map (·.fst)) = none := hd'
    have labs : collectLabels out.body = collectLabels fn.body := props.2.1
    unfold validateFunctionWithIndex at hVal ⊢
    simp only [Bind.bind, Except.bind, hd, hdOut, labs] at hVal ⊢
    cases hl : firstDuplicateIndexed? (collectLabels fn.body).toArray with
    | some _ => simp [hl, throw, throwThe, MonadExceptOf.throw] at hVal
    | none =>
      rw [hl] at hVal
      dsimp only at hVal ⊢
      cases hc : checkInstructions (validationContext src.checkIndex src fn) (some []) fn.body with
      | error _ => rw [hc] at hVal; cases hVal
      | ok fl =>
        rw [hc] at hVal
        have he : checkInstructions (validationContext dst.checkIndex dst out) (some []) out.body =
            .ok fl := props.1 _ _ hc
        rw [he]; exact hVal
  · have backing := cacheGlobalBacked_map_callMap (fun n => n) (fun _ => none) src src fn.name
      (functionCalls fn []) (functionCalls out []) fn.body rfl
      (fun c hi => props.2.2.1 c [] (hKeep c hi)) hCache
    rw [Instruction.mapCalls_list_eq_self (fun _ => rfl) (fun _ => rfl)] at backing
    exact props.2.2.2.1 fn.name (functionCalls out []) (by simp [orig, dest, validationContext, Module.cacheGlobalCount, hInit])
      hInit.symm backing
  · intro i hi
    apply noRuntimeOp_of_forall_not_hasRuntimeOp
    intro op hop
    rcases props.2.2.2.2 op i hi hop with ⟨j, hj, hj', hg⟩ | ⟨op', b, used, hg, k, hk, hk'⟩
    · obtain ⟨_, he, _⟩ := hRt op ⟨j, hj, hj'⟩
      rw [he] at hg; cases hg
    · obtain ⟨_, he, _⟩ := hRt op' used
      rw [he] at hg; cases hg
      simp only [List.mem_singleton] at hk
      subst k
      simp [HasRuntimeOpInstr] at hk'

namespace Bounds

private abbrev silent := ResidentArray.boundsFunctions none
private abbrev reporting := ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)
private abbrev pairs := silent.zip reporting

/-- The selected entry is the one matching the entire function. Checked
and trusted implementations can have the same declaration name. -/
def replace (fn : Function) : Function :=
  match pairs.find? (·.1 == fn) with
  | some (_, g) => g
  | none => fn

theorem replace_spec (fn : Function) :
    (replace fn).name = fn.name ∧ (replace fn).signature = fn.signature ∧
      ((replace fn = fn ∧ fn ∉ silent.toList) ∨
       (fn ∈ silent.toList ∧ replace fn ∈ reporting.toList)) := by
  have hS : pairs.toList.map Prod.fst = silent.toList := by rw [pairs, Array.toList_zip]; rfl
  have hR : pairs.toList.map Prod.snd = reporting.toList := by rw [pairs, Array.toList_zip]; rfl
  have hEq : pairs.toList.map (fun p => (p.1.name, p.1.signature)) =
      pairs.toList.map (fun p => (p.2.name, p.2.signature)) := by rw [pairs, Array.toList_zip]; rfl
  unfold replace
  rw [← Array.find?_toList]
  cases h : pairs.toList.find? (·.1 == fn) with
  | none =>
    refine ⟨rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩
    rw [← hS]
    intro hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    exact List.find?_eq_none.mp h p hp (beq_iff_eq.mpr he)
  | some p =>
    have he := beq_iff_eq.mp (List.find?_some (p := fun p : Function × Function => p.1 == fn) h)
    subst fn
    have hp := List.mem_of_find?_eq_some h
    obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hp
    have head := congrArg (fun l => l[i]?) hEq
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hei, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at head
    refine ⟨head.1.symm, head.2.symm, Or.inr ⟨?_, ?_⟩⟩
    · rw [← hS]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · rw [← hR]; exact List.mem_map.mpr ⟨p, hp, rfl⟩

/-- The reporter keeps every existing function index. It appends its
bounds writer exactly when one of the retained bodies changes. -/
theorem functions (d : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module) :
    ∃ extra : Array Function, (extra = #[] ∨ extra = #[ResidentPanicReport.appendBoundsFunction d]) ∧
      ResidentPanicReport.installBounds d m =
        { m with functions := m.functions.map replace ++ extra } := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split
  · rename_i h
    have he : m.functions.map replace = m.functions := beq_iff_eq.mp h
    exact ⟨#[], Or.inl rfl, by rw [he, Array.append_empty]⟩
  · exact ⟨_, Or.inr rfl, by rw [Array.append_singleton]; rfl⟩

/-- This discharges the silent-bounds check in `reserveRange` from provenance
of the retained array helpers, including modules retaining only a subset. -/
theorem no_silent (d : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module)
    (origin : ∀ f ∈ m.functions.toList, ∀ b ∈ reporting.toList,
      f.name = b.name → f ∈ silent.toList) :
    ∀ f ∈ (ResidentPanicReport.installBounds d m).functions.toList,
      ∀ b ∈ reporting.toList, f.name = b.name → f ∈ reporting.toList := by
  obtain ⟨extra, hx, h⟩ := functions d m
  rw [h]
  intro f hf b hb he
  rw [Array.toList_append, Array.toList_map] at hf
  rcases List.mem_append.mp hf with hm | hm
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    have hs := replace_spec g
    have hg' := origin g hg b hb (hs.1.symm.trans he)
    exact (hs.2.2.resolve_left (fun hn => hn.2 hg')).2
  · rcases hx with rfl | rfl
    · cases hm
    · simp only [List.mem_singleton] at hm
      subst f
      have disj : reporting.toList.all (fun r => r.name != ResidentPanicReport.appendBoundsName) = true := by
        decide +kernel
      exact absurd he.symm (bne_iff_ne.mp (List.all_eq_true.mp disj b hb))

private def trustedBounds : List Function :=
  [(rarrFunctionsFor rarrTrustedCalls)[5]'(by decide +kernel),
    (rarrFunctionsFor rarrTrustedCalls)[14]'(by decide +kernel),
    (rarrFunctionsFor rarrTrustedCalls)[17]'(by decide +kernel)]

/-- Every bounds-sensitive provider from the trusted array table is the
silent version of a reporting function, irrespective of filtering. -/
theorem trusted_origin
    (fn : Function) (hf : fn ∈ (rarrFunctionsFor rarrTrustedCalls).toList)
    (b : Function) (hb : b ∈ reporting.toList) (he : fn.name = b.name) :
    fn ∈ silent.toList := by
  have nd : (trustedFns.map (·.name)).toList.Nodup := by
    rw [arr_fn_names_eq_plain]; decide +kernel
  have hn : reporting.toList.map (·.name) =
      (trustedBounds ++ trustedBounds).map (·.name) := rfl
  have hm : fn.name ∈ reporting.toList.map (·.name) := List.mem_map.mpr ⟨b, hb, he.symm⟩
  rw [hn, List.map_append, List.mem_append, or_self] at hm
  obtain ⟨f, h, hEq⟩ := List.mem_map.mp hm
  have hSub : f ∈ (rarrFunctionsFor rarrTrustedCalls).toList := by
    simp only [trustedBounds, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact Array.getElem_mem_toList (by decide +kernel)
  have hEqF := fn_eq_of_name_eq_of_nodup nd (Array.mem_toList_iff.mp hSub)
    (Array.mem_toList_iff.mp hf) hEq
  have hs : silent.toList.drop 3 = trustedBounds := rfl
  rw [← hEqF]
  exact List.mem_of_mem_drop (hs.symm ▸ h)

theorem unchanged (f : Function) (hf : f ∈ silent.toList) :
    (TailCall.rewriteFunction f).1 = f ∧ f.body.all noGlobalAccessBool = true := by
  have h : silent.toList.all (fun fn =>
      !tcContainsDirectSelf fn fn.body && fn.body.all noGlobalAccessBool) = true := by
    decide +kernel
  obtain ⟨ht, hg⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h f hf)
  exact ⟨by simp only [TailCall.rewriteFunction, ht, ↓reduceIte], hg⟩

/-- Tail-call elimination and pruning preserve the canonical silent bodies.
Consequently bounds installation passes the reporter's check even when
pruning removes some of the reporting sites. -/
theorem no_silent_after_pruning (d : ResidentPanicReport.Descriptor)
    (m : Fir.Wasm.Module) (sources : Nat) (exports : Array Name)
    (valid : validateModule m = .ok ()) (cache : CacheGlobalsBacked m)
    (memory : m.memory = some ResidentRuntime.residentMemory)
    (imports : m.imports = #[]) (runtime : m.runtimeOperations = #[])
    (families : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name ≤ 19)
    (origin : ∀ f ∈ m.functions.toList, ∀ b ∈ reporting.toList,
      f.name = b.name → f ∈ (rarrFunctionsFor rarrTrustedCalls).toList)
    (nd : exports.toList.Nodup) (sub : ∀ e ∈ exports.toList, e ∈ m.exports.toList) :
    ∃ pruned, (∀ v, ResidentDeadCode.pruneToExports (rlHelperTailCalls sources m) exports v = .ok pruned) ∧
      ∀ f ∈ (ResidentPanicReport.installBounds d pruned).functions.toList,
        ∀ b ∈ reporting.toList, f.name = b.name → f ∈ reporting.toList := by
  let opt := rlHelperTailCalls sources m
  obtain ⟨hv, hc, _, hi, _, he, _, _, _, _, _, hsize, hat, _⟩ :=
    helperTailCalls_ok_of_post_plan2 m sources valid cache memory imports runtime families
  obtain ⟨pruned, kept, hp, _, _, _, _, _, _, _, _, _, _, hpsize, hpat, _⟩ :=
    pruneToExports_ok_of_validated_closed opt exports hv hi hc nd
      (fun e h => by rw [he]; exact sub e h)
  refine ⟨pruned, hp, no_silent d pruned ?_⟩
  intro f hf b hb hname
  obtain ⟨i, ii, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
  have ik : i < (opt.functions.filter (fun f => kept.contains f.name)).size := hpsize ▸ ii
  let g := (opt.functions.filter (fun f => kept.contains f.name))[i]
  have hg : g ∈ opt.functions := (Array.mem_filter.mp (Array.getElem_mem ik)).1
  obtain ⟨j, hj, hjg⟩ := Array.mem_iff_getElem.mp hg
  have jm : j < m.functions.size := hsize ▸ hj
  obtain ⟨name, params, results, locals, remap⟩ := hpat i ik ii
  have eq : m.functions[j].name = b.name := (hat j jm hj).1.symm.trans (hjg ▸ name.symm.trans hname)
  have ho := trusted_origin _ (origin _ (Array.getElem_mem_toList jm) b hb eq) b hb eq
  have hg' : g ∈ silent.toList := by
    rw [← hjg, (hat j jm hj).2.2.2.2 (unchanged _ ho).1]
    exact ho
  have body : g.body = pruned.functions[i].body :=
    Except.ok.inj ((remapInstrs_id_of_noGlobalAccess _ _ _ _ _ (unchanged _ hg').2).symm.trans remap)
  have ext : ∀ a c : Function, a.name = c.name → a.params = c.params →
      a.results = c.results → a.locals = c.locals → a.body = c.body → a = c := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩
    simp
    exact fun h₁ h₂ h₃ h₄ h₅ => ⟨h₁, h₂, h₃, h₄, h₅⟩
  rw [ext _ g name params results locals body.symm]
  exact hg'

/-- Remove the nullary bounds writer for the purpose of comparing a
reporting body with its silent counterpart. -/
private def strip : List Instruction → List Instruction
  | [] => []
  | i :: rest =>
    let tail := strip rest
    match i with
    | .call (.declaration n) => if n == ResidentPanicReport.appendBoundsName then tail else i :: tail
    | .block l b => .block l (strip b) :: tail
    | .loop l b => .loop l (strip b) :: tail
    | .ifElse t e => .ifElse (strip t) (strip e) :: tail
    | _ => i :: tail
termination_by xs => sizeOf xs
decreasing_by all_goals simp_wf <;> omega

private theorem writer_call (ctx : CheckContext)
    (sig : ctx.callSignature? (.declaration ResidentPanicReport.appendBoundsName) =
      some ⟨#[], #[]⟩) (st : Option OperandStack) :
    checkInstruction ctx st (.call (.declaration ResidentPanicReport.appendBoundsName)) =
      .ok { fallthrough := st } := by
  cases st with
  | none => simp [checkInstruction, sig, Option.mapM, pure, Except.pure, Bind.bind, Except.bind]
  | some s =>
    have pop : popKinds ctx.function.name s [] = .ok s := by
      simp [popKinds, stackMatches, pure, Except.pure]
    simp [checkInstruction, sig, Option.mapM, pop, pure, Except.pure, Bind.bind, Except.bind, Functor.map, Except.map]

private theorem strip_spec (ctx : CheckContext)
    (sig : ctx.callSignature? (.declaration ResidentPanicReport.appendBoundsName) =
      some ⟨#[], #[]⟩) (xs : List Instruction) :
    collectLabels (strip xs) = collectLabels xs ∧
    ∀ st, checkInstructions ctx st (strip xs) = checkInstructions ctx st xs := by
  induction hsz : sizeOf xs using Nat.strongRecOn generalizing xs ctx with
  | _ sz ih =>
    subst hsz
    cases xs with
    | nil => simp [strip]
    | cons i rest =>
      have tail := ih (sizeOf rest) (by simp +arith) ctx sig rest rfl
      have cons : ∀ j, collectLabelsInstruction j = collectLabelsInstruction i →
          (∀ st, checkInstruction ctx st j = checkInstruction ctx st i) →
          collectLabels (j :: strip rest) = collectLabels (i :: rest) ∧
          ∀ st, checkInstructions ctx st (j :: strip rest) = checkInstructions ctx st (i :: rest) := by
        intro j labs c
        simp only [collectLabels_cons, labs, tail.1, checkInstructions_cons, c, tail.2, and_self,
          forall_const]
      cases i with
      | block l b | loop l b =>
        have hb := ih (sizeOf b) (by simp +arith) ctx sig b rfl
        rw [strip]
        refine cons _ (by simp only [collectLabelsInstruction, hb.1]) ?_
        intro st
        have h := ih (sizeOf b) (by simp +arith)
          { ctx with labels := { fvarId := l, stack? := st } :: ctx.labels } sig b rfl
        simp only [checkInstruction, h.2]
      | ifElse t e =>
        have ht := ih (sizeOf t) (by simp +arith) ctx sig t rfl
        have he := ih (sizeOf e) (by simp +arith) ctx sig e rfl
        rw [strip]
        refine cons _ (by simp only [collectLabelsInstruction, ht.1, he.1]) ?_
        intro st
        simp only [checkInstruction, ht.2, he.2]
      | call target =>
        cases target with
        | runtime _ => simp only [strip]; exact cons _ rfl (fun _ => rfl)
        | declaration n =>
          by_cases hn : n = ResidentPanicReport.appendBoundsName
          · subst n
            simp only [strip, beq_self_eq_true, ↓reduceIte]
            refine ⟨by simp [collectLabels_cons, collectLabelsInstruction, tail.1], ?_⟩
            intro st
            rw [tail.2, checkInstructions_cons, writer_call ctx sig]
            simp only [Bind.bind, Except.bind, pure, Except.pure, List.nil_append]
            cases checkInstructions ctx st rest <;> rfl
          · simp only [strip, beq_iff_eq, hn, ↓reduceIte]
            exact cons _ rfl (fun _ => rfl)
      | _ => simp only [strip]; exact cons _ rfl (fun _ => rfl)

private theorem strip_replace (fn : Function) (hf : fn ∈ silent.toList) :
    { replace fn with body := strip (replace fn).body } = fn := by
  have eq : pairs.toList.map (fun p => { p.2 with body := p.1.body }) =
      pairs.toList.map Prod.fst := by rw [pairs, Array.toList_zip]; rfl
  have bodies : pairs.toList.all (fun p => strip p.2.body == p.1.body) = true := by
    decide +kernel
  unfold replace
  rw [← Array.find?_toList]
  cases h : pairs.toList.find? (·.1 == fn) with
  | none =>
    have hS : pairs.toList.map Prod.fst = silent.toList := by rw [pairs, Array.toList_zip]; rfl
    rw [← hS] at hf
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hf
    exact absurd (beq_iff_eq.mpr he) (List.find?_eq_none.mp h p hp)
  | some p =>
    have he := beq_iff_eq.mp (List.find?_some (p := fun p : Function × Function => p.1 == fn) h)
    subst fn
    obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some h)
    have hAt := congrArg (fun l => l[i]?) eq
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hei, Option.map_some,
      Option.some.injEq] at hAt
    have hBody := beq_iff_eq.mp (List.all_eq_true.mp bodies p (List.mem_of_find?_eq_some h))
    dsimp only
    rw [hBody]; exact hAt

/-- Previously checked functions remain checked after installing reporting.
Only a rewritten function needs the void writer. The other signatures are
transported by the unchanged local and module interfaces. -/
theorem validate_replacement (src dst : Fir.Wasm.Module) (fn : Function)
    (hVal : validateFunctionWithIndex src.checkIndex src fn = .ok ())
    (mem : src.memory.isSome = true → dst.memory.isSome = true)
    (glob : src.globalKinds = dst.globalKinds)
    (calls : ∀ t sig, src.checkIndex.callSignature? t = some sig →
      dst.checkIndex.callSignature? t = some sig)
    (writer : replace fn ≠ fn →
      dst.checkIndex.callSignature? (.declaration ResidentPanicReport.appendBoundsName) =
        some ⟨#[], #[]⟩) :
    validateFunctionWithIndex dst.checkIndex dst (replace fn) = .ok () := by
  let g := replace fn
  let orig := validationContext src.checkIndex src fn
  let dest := validationContext dst.checkIndex dst g
  have shape : { g with body := fn.body } = fn ∧ collectLabels g.body = collectLabels fn.body ∧
      ∀ st, checkInstructions dest st g.body = checkInstructions dest st fn.body := by
    by_cases h : replace fn = fn
    · simp [g, h]
    have hs := ((replace_spec fn).2.2.resolve_left (fun hn => h hn.1)).1
    have eq : { g with body := strip g.body } = fn := strip_replace fn hs
    have body : strip g.body = fn.body := congrArg Function.body eq
    obtain ⟨labels, run⟩ := strip_spec dest (writer h) g.body
    rw [body] at eq labels run
    exact ⟨eq, labels.symm, fun st => (run st).symm⟩
  have hp : g.params = fn.params := by
    have h := congrArg Function.params shape.1
    exact h
  have hl : g.locals = fn.locals := by
    have h := congrArg Function.locals shape.1
    exact h
  have hn : g.name = fn.name := by
    have h := congrArg Function.name shape.1
    exact h
  have hr : g.results = fn.results := by
    have h := congrArg Function.results shape.1
    exact h
  have locals : ∀ v, orig.localKind? v = dest.localKind? v := by
    intro v; simp [orig, dest, validationContext, CheckContext.localKind?, hp, hl]
  change validateFunctionWithIndex dst.checkIndex dst g = _
  unfold validateFunctionWithIndex at hVal ⊢
  simp only [Bind.bind, Except.bind, hp, hl, shape.2.1, hn, hr] at hVal ⊢
  cases hd : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
  | some _ => rw [hd] at hVal; simp [throw, throwThe, MonadExceptOf.throw] at hVal
  | none =>
    rw [hd] at hVal; dsimp only at hVal ⊢
    cases lab : firstDuplicateIndexed? (collectLabels fn.body).toArray with
    | some _ => rw [lab] at hVal; simp [throw, throwThe, MonadExceptOf.throw] at hVal
    | none =>
      rw [lab] at hVal; dsimp only at hVal ⊢
      cases hc : checkInstructions (validationContext src.checkIndex src fn) (some []) fn.body with
      | error _ => rw [hc] at hVal; cases hVal
      | ok fl =>
        rw [hc] at hVal
        have hDest : checkInstructions (validationContext dst.checkIndex dst g) (some []) g.body = .ok fl :=
          (shape.2.2 _).trans (checkInstructions_mono_rt (ctx1 := orig) hn.symm hr.symm
            (fun v _ hv => (locals v).symm.trans hv) rfl mem
            (fun i k h => by
              simpa [orig, dest, validationContext, CheckContext.globalKinds, Module.checkIndex, glob] using h)
            (fun c s => calls (.declaration c) s) (fun op s _ => calls (.runtime op) s) hc)
        rw [hDest]
        exact hVal

end Bounds

/-- Registry selection performed by the trusted array step. -/
def arrayRegistry (ds : Array Name) := ResidentArray.trustedCallSiteRewrites.filter (active ds)

theorem active_sig (ds : Array Name) (r : ResidentCallSite.Rewrite)
    (hr : r ∈ (arrayRegistry ds).toList) :
    ∃ n ∈ ds.toList, r.target = .declaration n ∧ ResidentArray.expectedSignature? n = some r.signature := by
  rw [arrayRegistry, Array.toList_filter, List.mem_filter] at hr
  obtain ⟨hm, ha⟩ := hr
  change r ∈ [setRewrite, setBangRewrite] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨`Array.set, Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ha), rfl, rfl⟩
  · exact ⟨`Array.set!, Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ha), rfl, rfl⟩

def registry (ds : Array Name) := SiteTable.all.filter (active ds)

theorem active_target (ds : Array Name) (r : ResidentCallSite.Rewrite)
    (hr : r ∈ (registry ds).toList) :
    ∃ n ∈ ds.toList, r.target = .declaration n := by
  rw [registry, Array.toList_filter, List.mem_filter] at hr
  obtain ⟨d, ht⟩ := SiteTable.all_decl r hr.1
  have ha := hr.2
  rw [active, ht] at ha
  exact ⟨d, Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ha), ht⟩

theorem site_step {ds : Array Name} {r : ResidentCallSite.Rewrite} (hr : r ∈ (registry ds).toList) :
    ∃ st ∈ plan2Batch.toList, r ∈ (rlCallSiteRewritesForStep st).toList := by
  rw [registry, Array.toList_filter, List.mem_filter, SiteTable.all, Array.toList_flatMap] at hr
  exact List.mem_flatMap.mp hr.1

/-- The declarations an installed family certifies, including the
signature supplied by the actual import. -/
def OwnedImports (suite : ExtFamilySuite) (m : Fir.Wasm.Module) : Prop :=
  ∀ imp ∈ m.imports.toList, ∀ n, imp.declaration? = some n →
    suite.Routed n imp.signature

def declsOf (m : Fir.Wasm.Module) := m.imports.filterMap (·.declaration?)

def selectedBy (m : Fir.Wasm.Module) (r : ResidentCallSite.Rewrite) :=
  match r.target with
  | .declaration d => (declsOf m).contains d
  | .runtime op => m.runtimeOperations.contains op

/-- Every rewrite in the second batch targets a declaration. Selection
is independent of the runtime operations present in the module. -/
theorem plan_registry (m : Fir.Wasm.Module) :
    rlAvailableCallSiteRewrites plan2Batch m = registry (declsOf m) := by
  change SiteTable.all.filter (selectedBy m) = _
  apply Array.ext'
  rw [registry, Array.toList_filter, Array.toList_filter]
  apply List.filter_congr
  intro r hr
  obtain ⟨d, ht⟩ := SiteTable.all_decl r hr
  rw [selectedBy, active, ht]

theorem registry_sig_before_plan (suite : ExtFamilySuite) (m : Fir.Wasm.Module)
    (owned : ∀ i ∈ m.imports.toList, ∀ n, i.declaration? = some n → suite.BeforePlan n i.signature)
    (r : ResidentCallSite.Rewrite) (hr : r ∈ (registry (declsOf m)).toList) :
    m.callSignature? r.target = some r.signature ∧
      ∀ d, r.target = .declaration d → suite.dispatch d = some (fallbackName d) := by
  obtain ⟨d, hd, ht⟩ := active_target _ r hr
  obtain ⟨st, hst, hr'⟩ := site_step hr
  cases hfind : m.imports.find? (·.declaration? == some d) with
  | none =>
    rw [declsOf, Array.toList_filterMap] at hd
    obtain ⟨imp, hi, he⟩ := List.mem_filterMap.mp hd
    rw [← Array.find?_toList, List.find?_eq_none] at hfind
    exact absurd (beq_iff_eq.mpr he) (hfind imp hi)
  | some imp =>
    have hfind' := hfind
    rw [← Array.find?_toList] at hfind'
    have hdecl := beq_iff_eq.mp (List.find?_some
      (p := fun i : Fir.Wasm.Import => i.declaration? == some d) hfind')
    have ne : d ≠ TagCoverage.name := by
      intro eq
      rw [registry,Array.toList_filter] at hr
      have all := (List.mem_filter.mp hr).1
      have off := SiteTable.flat_not ExtFamilySuite.tag_flat (d := d) (List.mem_map.mpr ⟨r,all,ht⟩)
      rw [eq, beq_self_eq_true] at off; cases off
    have route := (owned imp (List.mem_of_find?_eq_some hfind') d hdecl).routed ne
    have hit := route.inline st hst r hr' ht
    constructor
    · rw [ht, Module.callSignature?, hfind]
      exact congrArg some hit.2
    · intro d' he; cases CallTarget.declaration.inj (ht.symm.trans he)
      exact hit.1

theorem registry_sig (suite : ExtFamilySuite) (m : Fir.Wasm.Module)
    (owned : OwnedImports suite m) (r : ResidentCallSite.Rewrite) (hr : r ∈ (registry (declsOf m)).toList) :
    m.callSignature? r.target = some r.signature ∧
      ∀ d, r.target = .declaration d → suite.dispatch d = some (fallbackName d) :=
  registry_sig_before_plan suite m (fun i hi n he => .inl (owned i hi n he)) r hr

theorem validate_registry (suite : ExtFamilySuite) (m : Fir.Wasm.Module)
    (owned : OwnedImports suite m) :
    ResidentCallSite.validateRewrites (registry (declsOf m)) m = .ok () := by
  apply SiteTable.validate
  · rw [registry, Array.toList_filter]
    exact List.Sublist.cons _ List.filter_sublist
  · exact fun r hr => (registry_sig suite m owned r hr).1

/-- A helper with no imported calls is preserved byte for byte, including
its original locals. The same fact applies to reporting functions. -/
theorem rewrite_unchanged (plan : rlRewritePlan) (ds : Array Name)
    (sites : rlPlanCallSiteRewrites plan = registry ds)
    (miss : ∀ c ∉ ds.toList, (rlPlanCallRewrites plan).get? (.declaration c) = none)
    (fn : Function) (nr : ∀ i ∈ fn.body, NoRuntimeOpInstr i)
    (no : ∀ n ∈ functionCalls fn [], n ∉ ds.toList) :
    materialized plan fn = fn := by
  have go : ∀ xs : List Instruction, (∀ i ∈ xs, NoRuntimeOpInstr i) →
      (∀ n ∈ xs.foldl instructionCalls [], n ∉ ds.toList) →
      rlRewriteInstructionsBatch plan xs = xs ∧
        ∀ d ∈ ds.toList, xs.any (rcsInstructionCalls (.declaration d)) = false := by
    intro xs
    induction hsz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ sz ih =>
      subst hsz; intro hnr hno
      cases xs with
      | nil => exact ⟨by rw [rlRewriteInstructionsBatch]; rfl, fun _ _ => rfl⟩
      | cons i rest =>
        rw [List.foldl_cons, foldl_instructionCalls_append] at hno
        have hni := hnr i List.mem_cons_self
        have hdi : ∀ n ∈ instructionCalls [] i, n ∉ ds.toList :=
          fun n hn => hno n (List.mem_append_right _ hn)
        obtain ⟨restEq, restNo⟩ := ih (sizeOf rest) (by simp +arith) rest rfl
          (fun x hx => hnr x (List.mem_cons_of_mem _ hx)) (fun n hn => hno n (List.mem_append_left _ hn))
        have one : rlRewriteInstructionBatch plan i = [i] ∧
            ∀ d ∈ ds.toList, rcsInstructionCalls (.declaration d) i = false := by
          cases i with
          | call t =>
            cases t with
            | runtime op => simp [NoRuntimeOpInstr] at hni
            | declaration n =>
              have neg : n ∉ ds.toList := hdi n (by simp [instructionCalls])
              refine ⟨?_, fun d hd => ?_⟩
              · rw [rlRewriteInstructionBatch, Std.HashMap.getD_eq_getD_getElem?,
                  ← Std.HashMap.get?_eq_getElem?, miss n neg]; rfl
              · rw [rcsInstructionCalls]; exact beq_false_of_ne fun e => neg (CallTarget.declaration.inj e ▸ hd)
          | block _ b | loop _ b =>
            unfold NoRuntimeOpInstr at hni
            rw [instructionCalls] at hdi
            obtain ⟨eq, ne⟩ := ih (sizeOf b) (by simp +arith) b rfl hni hdi
            exact ⟨by rw [rlRewriteInstructionBatch, eq], fun d hd => by rw [rcsInstructionCalls, ne d hd]⟩
          | ifElse t e =>
            unfold NoRuntimeOpInstr at hni
            rw [instructionCalls, foldl_instructionCalls_append] at hdi
            obtain ⟨te, tn⟩ := ih (sizeOf t) (by simp +arith) t rfl hni.1
              (fun n hn => hdi n (List.mem_append_right _ hn))
            obtain ⟨ee, en⟩ := ih (sizeOf e) (by simp +arith) e rfl hni.2
              (fun n hn => hdi n (List.mem_append_left _ hn))
            exact ⟨by rw [rlRewriteInstructionBatch, te, ee], fun d hd => by
              rw [rcsInstructionCalls, tn d hd, en d hd]; rfl⟩
          | _ => exact ⟨by unfold rlRewriteInstructionBatch; rfl, fun _ _ => by unfold rcsInstructionCalls; rfl⟩
        refine ⟨?_, fun d hd => ?_⟩
        · rw [rlRewriteInstructionsBatch, List.flatMap_cons, ← rlRewriteInstructionsBatch, restEq, one.1]; rfl
        · simp only [List.any_cons, one.2 d hd, restNo d hd, Bool.or_self]
  obtain ⟨eq, ne⟩ := go fn.body nr no
  have nil : (rlPlanCallSiteRewrites plan).toList.flatMap (requestedLocals fn) = [] := by
    rw [sites, List.flatMap_eq_nil_iff]
    intro r hr
    obtain ⟨d, hd, ht⟩ := active_target ds r hr
    simp [requestedLocals, ht, ne d hd]
  have idle : NumericRefinement.Inactive (rlPlanCallSiteRewrites plan) fn := by
    right
    rw [sites]
    intro r hr _
    obtain ⟨d, hd, ht⟩ := active_target ds r (Array.mem_toList_iff.mpr hr)
    rw [ht]
    exact ne d hd
  simp [materialized, eq, nil, NumericRefinement.inactive _ _ idle, SiteLocals.collect]

end ArrayCoverage

end Fir.Compiler.LinkCoverageGeneral
