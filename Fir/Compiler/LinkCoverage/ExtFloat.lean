import Fir.Compiler.LinkCoverage.ExtFixedWidthByteArray

/-! # Out-of-line Float operations in the resident linker -/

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

namespace FloatCoverage

private theorem flt_all_twoPart :
    ResidentFloat.externalDeclarations.toList.all ExtNames.isTwoPartIdent = true := by
  decide +kernel

private theorem flt_externalName_eq_plain {d : Name}
    (hd : d ∈ ResidentFloat.externalDeclarations.toList) :
    ResidentFloat.externalName d = ExtNames.plainExtName d :=
  ExtNames.externalName_eq_plain (List.all_eq_true.mp flt_all_twoPart d hd)

def floatPlainHelperNames : Array Name :=
  ResidentFloat.externalDeclarations.map ExtNames.plainExtName

theorem flt_helperNames_eq_plain :
    ResidentFloat.externalHelperNames = floatPlainHelperNames := by
  apply Array.ext'
  simp only [ResidentFloat.externalHelperNames, floatPlainHelperNames, Array.toList_map]
  exact List.map_congr_left fun d hd => flt_externalName_eq_plain hd

-- The emission order swaps multiplication and division.
private def fltFnDeclOrder : Array Name := #[
  `UInt64.toFloat, `Float.ofModel, `Float.ofBits, `Float.add, `Float.sub, `Float.div,
  `Float.mul, `Float.neg, `Float.beq, `Float.decLt, `Float.decLe, `Float.abs,
  `Float.sqrt, `Float.floor, `Float.round, `Float.toUInt64, `UInt64.toNat]

private def fltPlainFnNames := fltFnDeclOrder.map ExtNames.plainExtName

private theorem flt_fn_names_eq_plain :
    (ResidentFloat.externalFunctions.map (·.name)).toList = fltPlainFnNames.toList := by
  have hRaw : ResidentFloat.externalFunctions.toList.map (·.name) =
        fltFnDeclOrder.toList.map ResidentFloat.externalName := rfl
  have hOrdSub : fltFnDeclOrder.toList.all (fun d => ResidentFloat.externalDeclarations.contains d) = true := by
    decide +kernel
  rw [Array.toList_map, hRaw, fltPlainFnNames, Array.toList_map]
  exact List.map_congr_left fun d hd =>
    flt_externalName_eq_plain (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (List.all_eq_true.mp hOrdSub d hd)))

private theorem flt_decls_facts :
    ResidentFloat.externalDeclarations.toList.Nodup ∧
    (ResidentFloat.externalDeclarations.toList.all fun d =>
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d ==
        if ExternalRuntime.mathDeclarations.contains d then none else ResidentFloat.expectedSignature? d) &&
      (match ResidentFloat.expectedSignature? d with
        | some sig => !sig.params.isEmpty &&
            Fir.Wasm.kindsRefine sig.results sig.results &&
            (match ResidentFloat.externalFunctions.find? (·.name == ResidentFloat.externalName d) with
              | some h => h.signature == sig
              | none => false)
        | none => false) &&
      ResidentFloat.externalHelperNames.contains (ResidentFloat.externalName d) &&
      (ResidentFloat.externalName d != d)) = true := by
  have hNd : ResidentFloat.externalDeclarations.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hFnNd : fltPlainFnNames.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hDeclCheck : (ResidentFloat.externalDeclarations.toList.all fun d =>
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d ==
        if ExternalRuntime.mathDeclarations.contains d then none else ResidentFloat.expectedSignature? d) &&
      (match ResidentFloat.expectedSignature? d with
        | some sig => !sig.params.isEmpty &&
            Fir.Wasm.kindsRefine sig.results sig.results &&
            (match fltPlainFnNames.findIdx? (· == ExtNames.plainExtName d) with
              | some k => ResidentFloat.externalFunctions[k]!.signature == sig
              | none => false)
        | none => false) &&
      floatPlainHelperNames.contains (ExtNames.plainExtName d) &&
      (ExtNames.plainExtName d != d)) = true := by
    decide +kernel
  refine ⟨hNd, ?_⟩
  rw [List.all_eq_true]; intro d hd
  have hD := List.all_eq_true.mp hDeclCheck d hd
  simp only [Bool.and_eq_true] at hD
  have hExtEq := flt_externalName_eq_plain hd
  rw [flt_helperNames_eq_plain, hExtEq]
  simp only [Bool.and_eq_true, hD.1.1.1.1.1.1.1, hD.1.1.1.1.1.1.2, hD.1.1.1.1.1.2, hD.1.1.1.1.2,
    hD.1.1.1.2, hD.1.2, hD.2, and_true, true_and]
  have hSig := hD.1.1.2
  cases hES : ResidentFloat.expectedSignature? d with
  | none => rw [hES] at hSig; cases hSig
  | some sig =>
      rw [hES] at hSig; simp only [Bool.and_eq_true] at hSig
      cases hIdx : fltPlainFnNames.findIdx? (· == ExtNames.plainExtName d) with
      | none => rw [hIdx] at hSig; cases hSig.2
      | some k =>
          rw [hIdx] at hSig
          have hkPlain : k < fltPlainFnNames.size := by
            have := Array.findIdx?_eq_some_iff_getElem.mp hIdx; exact this.1
          have hAtPlain : fltPlainFnNames[k] = ExtNames.plainExtName d := by
            have := Array.findIdx?_eq_some_iff_getElem.mp hIdx; exact beq_iff_eq.mp this.2.1
          have hkFn : k < ResidentFloat.externalFunctions.size := by
            have hSz := congrArg List.length flt_fn_names_eq_plain
            simp only [Array.toList_map, List.length_map, Array.length_toList] at hSz; omega
          have hNmAt : ResidentFloat.externalFunctions[k].name = ExtNames.plainExtName d := by
            have hE := congrArg (fun l => l[k]?) flt_fn_names_eq_plain
            simp only [Array.toList_map, List.getElem?_map, Array.getElem?_toList,
              Array.getElem?_eq_getElem hkFn, Option.map_some,
              Array.getElem?_eq_getElem hkPlain, hAtPlain] at hE
            exact Option.some.inj hE
          have hFind : ResidentFloat.externalFunctions.find? (·.name == ExtNames.plainExtName d) =
              some ResidentFloat.externalFunctions[k] := by
            rw [← Array.find?_toList, ← hNmAt]
            have hNdF : (ResidentFloat.externalFunctions.toList.map (·.name)).Nodup := by
              rw [← Array.toList_map, flt_fn_names_eq_plain]; exact hFnNd
            have h1 := list_find?_of_map_nodup (·.name) ResidentFloat.externalFunctions.toList hNdF k (by simpa using hkFn)
            simp only [Array.getElem_toList] at h1
            exact h1
          rw [hFind]
          have hSigEq := hSig.2
          dsimp only at hSigEq
          rw [getElem!_pos ResidentFloat.externalFunctions k hkFn] at hSigEq
          simp only [Bool.and_eq_true, hSig.1.1, hSig.1.2, hSigEq, and_self]

private theorem flt_helpers_facts :
    (ResidentFloat.externalFunctions.map (·.name)).toList.Nodup ∧
    (ResidentFloat.externalHelperNames.toList.all fun nm =>
      decide (coreFamilyOfName nm = 0) &&
      (nm != rlRewriteProbeName) &&
      (nm.toString != "memory") &&
      !ResidentFallback.helperNames.contains nm &&
      (nm != ResidentPanicReport.appendName) &&
      (nm != ResidentPanicReport.appendBoundsName) &&
      (nm != ResidentPanicReport.resetName) &&
      !(ResidentArray.boundsFunctions none).any (·.name == nm) &&
      !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any (·.name == nm) &&
      nm.toString.startsWith "fir_" &&
      isFirSimpleName nm) = true ∧
    (ResidentFloat.externalFunctions.toList.all fun f =>
      ResidentFloat.externalHelperNames.contains f.name &&
      f.body.all noRuntimeOpBool &&
      f.body.all noGlobalAccessBool &&
      callsAllFirInstr.callsAllFirList f.body &&
      decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
      decide ((collectLabels f.body).map (·.name)).Nodup) = true := by
  have hPlainProps : (floatPlainHelperNames.toList.all fun nm =>
      decide (coreFamilyOfName nm = 0) &&
      (nm != rlRewriteProbeName) &&
      (nm != `fir_ext_panicCore) &&
      (nm != ResidentPanicReport.appendName) &&
      (nm != ResidentPanicReport.appendBoundsName) &&
      (nm != ResidentPanicReport.resetName) &&
      (nm != `fir_ext_Array_get!InternalBorrowed) &&
      (nm != `fir_ext_Array_get!Internal) &&
      (nm != `fir_ext_Array_set!) &&
      (match nm with
        | .str .anonymous s => (s != "") && isIdFirst s.front && s.toList.all isIdRest && (s.toList.take 4 == ['f', 'i', 'r', '_'])
        | _ => false)) = true := by
    decide +kernel
  have hFnBody : (ResidentFloat.externalFunctions.toList.all fun f =>
      f.body.all noRuntimeOpBool &&
      f.body.all noGlobalAccessBool &&
      callsAllFirInstr.callsAllFirList f.body &&
      decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
      decide ((collectLabels f.body).map (·.name)).Nodup) = true := by
    decide +kernel
  refine ⟨by rw [flt_fn_names_eq_plain]; exact of_decide_eq_true (by decide +kernel), ?_, ?_⟩
  · rw [flt_helperNames_eq_plain, List.all_eq_true]; intro nm hnm
    have hP := List.all_eq_true.mp hPlainProps nm hnm
    simp only [Bool.and_eq_true] at hP
    obtain ⟨hSW, hNeMem, hFirS⟩ := simpleName_toString_facts hP.2
    have hNotFb : (!ResidentFallback.helperNames.contains nm) = true := by
      rw [fallback_helperNames_eq]
      have hNe := bne_iff_ne.mp hP.1.1.1.1.1.1.1.2
      simp [hNe]
    have hB1 := not_any_boundsFunctions_of_ne none nm
      (bne_iff_ne.mp hP.1.1.1.2) (bne_iff_ne.mp hP.1.1.2) (bne_iff_ne.mp hP.1.2)
    have hB2 := not_any_boundsFunctions_of_ne (some ResidentPanicReport.appendBoundsName) nm
      (bne_iff_ne.mp hP.1.1.1.2) (bne_iff_ne.mp hP.1.1.2) (bne_iff_ne.mp hP.1.2)
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP.1.1.1.1.1.1.1.1.1, bne_iff_ne.mp hP.1.1.1.1.1.1.1.1.2⟩, hNeMem⟩,
      hNotFb⟩, bne_iff_ne.mp hP.1.1.1.1.1.1.2⟩, bne_iff_ne.mp hP.1.1.1.1.1.2⟩,
      bne_iff_ne.mp hP.1.1.1.1.2⟩, hB1⟩, hB2⟩, hSW⟩, hFirS⟩
  · rw [List.all_eq_true]; intro f hf
    have hB := List.all_eq_true.mp hFnBody f hf
    have hInHelp : ResidentFloat.externalHelperNames.contains f.name = true := by
      rw [flt_helperNames_eq_plain]
      have hAll : fltPlainFnNames.toList.all floatPlainHelperNames.contains = true := by decide +kernel
      exact List.all_eq_true.mp hAll f.name (by
        rw [← flt_fn_names_eq_plain, Array.toList_map]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
    simp only [Bool.and_eq_true] at hB ⊢
    exact ⟨⟨⟨⟨⟨hInHelp, hB.1.1.1.1⟩, hB.1.1.1.2⟩, hB.1.1.2⟩, hB.1.2⟩, hB.2⟩

private theorem flt_functions_check_ok :
    (ResidentFloat.externalFunctions.toList.all fun f => checkFnOk coreExtRefMod f) = true := by
  decide +kernel

set_option maxHeartbeats 850000 in
/-- Float's 16 primitive operations and the resident UInt64.toNat helper. -/
def floatFamily : OutOfLineExternalFamily where
  step := .floatAvailable
  ownsDecl := ResidentFloat.externalDeclarations.contains
  expectedSig := ResidentFloat.expectedSignature?
  helperNameOf := ResidentFloat.externalName
  ownsHelper := ResidentFloat.externalHelperNames.contains
  declSafe := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp flt_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hF
    exact ⟨hF.1.1.1.1.1.1.1, hF.1.1.1.1.1.1.2, hF.1.1.1.1.1.2⟩
  sigAgrees := by
    intro d sig hO hImp
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp flt_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    unfold ResidentLinker.implements at hImp
    have eq := (optSig_eq_of_beq _ _ hF.1.1.1.2).symm.trans (optSig_eq_of_beq _ _ hImp)
    split at eq
    · contradiction
    · exact eq
  paramsNonEmpty := by
    intro d sig hO hSig
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp flt_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    have hP := hF.1.1.2; rw [hSig] at hP
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hP
    intro hEmp; rw [hEmp] at hP; simp at hP
  helperOfOwned := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp flt_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne] at hF
    exact ⟨hF.1.2, hF.2⟩
  helperDisjoint := by
    intro nm hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp flt_helpers_facts.2.1 nm hMem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at hF
    refine ⟨hF.1.1.1.1.1.1.1.1.1.1, hF.1.1.1.1.1.1.1.1.1.2, hF.1.1.1.1.1.1.1.1.2, ?_,
      hF.1.1.1.1.1.1.2, hF.1.1.1.1.1.2, hF.1.1.1.1.2, ?_, ?_, ?_, hF.2⟩
    · intro hIn; have hT := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hIn)
      rw [hT] at hF; cases hF.1.1.1.1.1.1.1.2
    · intro b hb hEq; subst hEq
      obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
      have hT : (ResidentArray.boundsFunctions none).any (·.name == b.name) = true :=
        Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact beq_self_eq_true _⟩
      rw [hT] at hF; cases hF.1.1.1.2
    · intro b hb hEq; subst hEq
      obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
      have hT : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any (·.name == b.name) = true :=
        Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact beq_self_eq_true _⟩
      rw [hT] at hF; cases hF.1.1.2
    · intro n hEq
      have hSW := hF.1.2
      rw [hEq, (Symbol.binaryName_separate n).2] at hSW; cases hSW
  step_ok := by
    intro pm skeletons opsAll extDecls rtLookup extLookup preHelpers remExtImps _
      hFns hSkelEmpty hPreNR hPreCF hImps hCol hMem hExtValid hRemSpec hExtDecls
      hNoHelpFn hNoHelpExp hNoHelpImp hNoU32 _ hNoUnbox8 _ hRuntime
      hHasAlloc hHasRec hHasOom hHasInc hHasDec hHasRnum hHasRbn hUnbox hSkelNoUnbox hRtFir hExtFir hExtNoU32
    let decls := ResidentFloat.externalDeclarations.filter fun d =>
      pm.imports.any (·.declaration? == some d)
    have hDeclsSub : ∀ d ∈ decls.toList, ResidentFloat.externalDeclarations.contains d = true := by
      intro d hd; simp only [decls, Array.toList_filter, List.mem_filter] at hd
      exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hd.1)
    have hOwnedInDecls : ∀ d ∈ extDecls.toList, ResidentFloat.externalDeclarations.contains d = true →
        d ∈ decls.toList ∧ extLookup d = none := by
      intro d hd hO
      obtain ⟨hLookN, imp, himp, hD⟩ := hExtDecls d hd hO
      refine ⟨?_, hLookN⟩
      simp only [decls, Array.toList_filter, List.mem_filter]
      refine ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO), ?_⟩
      have hInPm : imp ∈ pm.imports.toList := by
        rw [hImps, Array.toList_append, List.mem_append]; exact Or.inr himp
      obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInPm)
      exact Array.any_eq_true.mpr ⟨j, hj, by rw [hAt, hD]; exact beq_self_eq_true _⟩
    have hDeclsNoFir : ∀ d ∈ decls.toList, isFirSimpleName d = false := by
      intro d hd
      have hF := List.all_eq_true.mp flt_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (hDeclsSub d hd)))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF
      exact hF.1.1.1.1.2
    have doneRt : (pm.runtimeOperations.any fun op => (rfRuntimeName? op).isSome) = false := by
      rw [Array.any_eq_false]; intro i hi
      simp [hRuntime rfl _ (Array.getElem_mem_toList hi)]
    have pass : rfInternalizeRuntime pm = .ok pm := by
      have empty : pm.runtimeOperations.filter (fun op => (rfRuntimeName? op).isSome) = #[] := by
        rw [Array.filter_eq_empty_iff]
        intro op ho; simp [hRuntime rfl op (Array.mem_toList_iff.mpr ho)]
      unfold rfInternalizeRuntime; rw [empty, ← Array.foldlM_toList]; rfl
    by_cases hEmpty : decls.isEmpty = true
    · have hNoOwnedImp : ∀ imp ∈ remExtImps.toList, ∀ d, imp.declaration? = some d →
          ResidentFloat.externalDeclarations.contains d = false := by
        intro imp himp d hD
        cases hO : ResidentFloat.externalDeclarations.contains d with
        | false => rfl
        | true =>
            obtain ⟨hInExt, _, _⟩ := hRemSpec imp himp d hD
            have hInD := (hOwnedInDecls d hInExt hO).1
            rw [Array.isEmpty_iff.mp hEmpty] at hInD; cases hInD
      have hProbeSame : plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentFloat.externalDeclarations.contains d
              then some (ResidentFloat.externalName d) else extLookup d) =
          plan2ExtProbe opsAll extDecls rtLookup extLookup := by
        apply plan2ExtProbe_congr
        intro d hdIn
        cases hO : ResidentFloat.externalDeclarations.contains d with
        | false => simp
        | true =>
            have hInD := (hOwnedInDecls d hdIn hO).1
            rw [Array.isEmpty_iff.mp hEmpty] at hInD; cases hInD
      have hFiltSame : remExtImps.filter (fun imp => match imp.declaration? with
            | some d => !ResidentFloat.externalDeclarations.contains d | none => true) = remExtImps :=
        Array.filter_eq_self.mpr fun imp himp => by
          cases hD : imp.declaration? with
          | none => rfl
          | some d => dsimp only; rw [hNoOwnedImp imp (Array.mem_toList_iff.mpr himp) d hD]; rfl
      have hStepOk : rlApplyStep false .floatAvailable pm = .ok pm := by
        unfold rlApplyStep rlTransform ResidentFloat.internalizeAvailable
        simp only [show ResidentFloat.externalDeclarations.filter
            (fun d => pm.imports.any (·.declaration? == some d)) = decls from rfl,
          hEmpty, doneRt, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
          pure, Except.pure, Except.mapError]
      exact ⟨pm, #[], hStepOk, by rw [hFns, ← hProbeSame, Array.append_empty], rfl,
        by rw [hImps]; congr 1; exact hFiltSame.symm, hMem, rfl, rfl, rfl, rfl, rfl, id, (fun _ h => h),
        (fun _ h => Or.inl h), (by simp), (fun _ h => by simp at h), (fun _ h => by simp at h),
        (fun imp himp d hD hO => by rw [hNoOwnedImp imp himp d hD] at hO; cases hO),
        (by intro h; cases h), (fun _ _ _ _ _ _ h => by simp at h)⟩
    · let selNames := decls.map ResidentFloat.externalName
      let addedFns := ResidentFloat.externalFunctions.filter fun f => selNames.contains f.name
      have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
      have hRewSkel : skeletons.map (fun f => { f with body := f.body.map (rfRewriteExtInstr decls) }) = skeletons := by
        apply Array.ext (by simp); intro i _ _
        simp only [Array.getElem_map]
        have hB := hSkelEmpty skeletons[i] (Array.getElem_mem_toList _)
        generalize skeletons[i] = fi at hB ⊢; cases fi; simp only at hB; subst hB; rfl
      have hRewPre : preHelpers.map (fun f => { f with body := f.body.map (rfRewriteExtInstr decls) }) = preHelpers := by
        apply Array.ext (by simp); intro i _ _
        simp only [Array.getElem_map]
        have hB : preHelpers[i].body.map (rfRewriteExtInstr decls) = preHelpers[i].body := by
          unfold rfRewriteExtInstr
          apply mapCalls_id_of_callsAllFir _ _ (fun n hFir => by
            have hNotC : decls.contains n = false := by
              cases hC : decls.contains n with
              | false => rfl
              | true =>
                  have hF := hDeclsNoFir n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                  rw [hF] at hFir; cases hFir
            simp only [hNotC, Bool.false_eq_true, ↓reduceIte])
          · exact hPreCF preHelpers[i] (Array.getElem_mem_toList _)
          · exact hPreNR preHelpers[i] (Array.getElem_mem_toList _)
        generalize preHelpers[i] = fi at hB ⊢; cases fi; simp only at hB; rw [hB]
      have hProbeRew :
          { plan2ExtProbe opsAll extDecls rtLookup extLookup with
            body := (plan2ExtProbe opsAll extDecls rtLookup extLookup).body.map (rfRewriteExtInstr decls) } =
          plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentFloat.externalDeclarations.contains d
              then some (ResidentFloat.externalName d) else extLookup d) := by
        unfold rfRewriteExtInstr
        exact probe_rewrite_ext opsAll extDecls rtLookup extLookup decls
          ResidentFloat.externalName ResidentFloat.externalDeclarations.contains
          hDeclsSub hOwnedInDecls hDeclsNoFir hRtFir hExtFir (by decide +kernel)
      have hRewFns : pm.functions.map (fun f => { f with body := f.body.map (rfRewriteExtInstr decls) }) =
          skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentFloat.externalDeclarations.contains d
              then some (ResidentFloat.externalName d) else extLookup d)] ++ preHelpers := by
        rw [hFns]; simp only [Array.map_append, hRewSkel, hRewPre, Array.map_singleton, hProbeRew]
      have hAddedSpec : ∀ f ∈ addedFns.toList,
          ResidentFloat.externalHelperNames.contains f.name = true ∧
          (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
          f.body.all noGlobalAccessBool = true ∧
          callsAllFirInstr.callsAllFirList f.body = true ∧
          (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup ∧
          ((collectLabels f.body).map (·.name)).Nodup ∧
          checkFnOk coreExtRefMod f = true := by
        intro f hf
        simp only [addedFns, Array.toList_filter, List.mem_filter] at hf
        have hF := List.all_eq_true.mp flt_helpers_facts.2.2 f hf.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hF
        exact ⟨hF.1.1.1.1.1,
          fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hF.1.1.1.1.2 x hx),
          hF.1.1.1.2, hF.1.1.2, hF.1.2, hF.2,
          List.all_eq_true.mp flt_functions_check_ok f hf.1⟩
      have hColOut : collectRuntimeOps (skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentFloat.externalDeclarations.contains d
              then some (ResidentFloat.externalName d) else extLookup d)] ++ preHelpers ++ addedFns) =
          pm.runtimeOperations := by
        rw [Array.append_assoc (xs := skeletons ++ #[_])]
        dsimp only [plan2ExtProbe]
        rw [collectRuntimeOps_of_anyProbe skeletons (preHelpers ++ addedFns) _ hSkelEmpty (fun f hf => by
          rw [Array.toList_append, List.mem_append] at hf
          exact hf.elim (hPreNR f) (fun h => (hAddedSpec f h).2.1))]
        change collectRuntimeOps #[plan2ExtProbe opsAll extDecls rtLookup _] = _
        rw [collectRuntimeOps_plan2ExtProbe_ext_irrel opsAll extDecls rtLookup _ extLookup]
        rw [← hCol, hFns]; dsimp only [plan2ExtProbe]
        rw [collectRuntimeOps_of_anyProbe skeletons preHelpers _ hSkelEmpty hPreNR]
      have hImpOut : pm.imports.filter (fun imp => match imp.declaration? with | some d => !decls.contains d | none => true) =
          pm.runtimeOperations.mapIdx runtimeImport ++
            remExtImps.filter (fun imp => match imp.declaration? with
              | some d => !ResidentFloat.externalDeclarations.contains d | none => true) :=
        imp_filter_drop_owned pm remExtImps hImps ResidentFloat.externalDeclarations.contains decls hDeclsSub
          (fun imp himp d hD hO => (hOwnedInDecls d (hRemSpec imp himp d hD).1 hO).1)
      let pm' : Fir.Wasm.Module := {
        pm with
        functions := skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
          (fun d => if ResidentFloat.externalDeclarations.contains d
            then some (ResidentFloat.externalName d) else extLookup d)] ++ preHelpers ++ addedFns
        imports := pm.runtimeOperations.mapIdx runtimeImport ++
          remExtImps.filter (fun imp => match imp.declaration? with
            | some d => !ResidentFloat.externalDeclarations.contains d | none => true)
        exports := selNames.foldl Fir.Wasm.addUnique pm.exports
        runtimeOperations := pm.runtimeOperations }
      have hStepOk : rlApplyStep false .floatAvailable pm = .ok pm' := by
        have hMaker := hHasRnum ResidentNumeric.makeNaturalName (by decide +kernel)
        have hNoBox : pm.runtimeOperations.contains (.box .float .object) = false := by
          apply Bool.eq_false_iff.mpr; intro h
          have hNo := hRuntime rfl _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))
          cases hNo
        unfold rlApplyStep rlTransform ResidentFloat.internalizeAvailable
        simp only [show ResidentFloat.externalDeclarations.filter
            (fun d => pm.imports.any (·.declaration? == some d)) = decls from rfl,
          Bool.eq_false_iff.mpr hEmpty, doneRt, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, hMem, hMemBeq, hNoBox, hMaker, ite_self, pass,
          Bind.bind, Except.bind, pure, Except.pure]
        rw [forIn_array_unit_ok decls _ (fun d hd => by
          have hDMem := hd
          simp only [decls, Array.toList_filter, List.mem_filter] at hDMem
          obtain ⟨i, hi, hAtI⟩ := Array.any_eq_true.mp hDMem.2
          have hDi := beq_iff_eq.mp hAtI
          have hInRem : pm.imports[i] ∈ remExtImps.toList := by
            have hMemI := Array.getElem_mem_toList hi
            generalize pm.imports[i] = imp at hDi hMemI
            rw [hImps, Array.toList_append, List.mem_append] at hMemI
            rcases hMemI with hRt | hExt
            · obtain ⟨k, hk, hAtK⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
              rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAtK
              rw [← hAtK] at hDi; simp [runtimeImport, Import.declaration?] at hDi
            · exact hExt
          have hFilt1 := imp_filter_single_of_valid pm remExtImps hImps hExtValid d pm.imports[i] hInRem hDi
          have hO := hDeclsSub d hd
          have hSig := (hRemSpec pm.imports[i] hInRem d hDi).2.2 hO
          rw [hFilt1]
          simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
            beq_self_eq_true, ↓reduceIte, hSig, getElem!_pos #[pm.imports[i]] 0 (by simp),
            List.getElem_toArray, List.getElem_cons_zero, signature_beq_refl]; rfl)]
        dsimp only [Bind.bind, Except.bind, pure, Except.pure]
        rw [forIn_array_unit_ok selNames _ (fun nm hnm => by
          rw [Array.toList_map] at hnm; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hnm
          have hO := hDeclsSub d hd
          have hF := List.all_eq_true.mp flt_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
          simp only [Bool.and_eq_true] at hF
          have hHelpO := hF.1.2
          have hNoI : pm.imports.any (·.declaration? == some (ResidentFloat.externalName d)) = false := by
            rw [Array.any_eq_false]; intro i hi hEq
            have hD := beq_iff_eq.mp hEq
            have hMemI := Array.getElem_mem_toList hi
            generalize pm.imports[i] = imp at hD hMemI
            rw [hImps, Array.toList_append, List.mem_append] at hMemI
            rcases hMemI with hRt | hExt
            · obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
              rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAt
              rw [← hAt] at hD; simp [runtimeImport, Import.declaration?] at hD
            · have hF0 := hNoHelpImp _ hExt _ hD; rw [hHelpO] at hF0; cases hF0
          have hNoF : pm.functions.any (·.name == ResidentFloat.externalName d) = false := by
            rw [Array.any_eq_false]; intro i hi hEq
            have hF0 := hNoHelpFn _ (Array.getElem_mem_toList hi)
            rw [beq_iff_eq.mp hEq, hHelpO] at hF0; cases hF0
          have hNoE : pm.exports.contains (ResidentFloat.externalName d) = false := by
            cases hC : pm.exports.contains (ResidentFloat.externalName d) with
            | false => rfl
            | true =>
                have hF0 := hNoHelpExp _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                rw [hHelpO] at hF0; cases hF0
          simp only [hNoI, hNoF, hNoE, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl)]
        dsimp only [Bind.bind, Except.bind]
        rw [hRewFns, hColOut]
        exact congrArg Except.ok (module_eq_of_imports_mem pm hImpOut hMem.symm)
      refine ⟨pm', addedFns, hStepOk, rfl, rfl, rfl, hMem, rfl, rfl, rfl, rfl, rfl,
        fun hNd => foldl_addUnique_nodup selNames pm.exports hNd,
        foldl_addUnique_sub selNames pm.exports, ?_, ?_, ?_, ?_, ?_, (by intro h; cases h), ?_⟩
      · intro e he
        rcases foldl_addUnique_mem selNames pm.exports e he with hOld | hSel
        · exact Or.inl hOld
        · right
          rw [Array.toList_map] at hSel; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hSel
          have hO := hDeclsSub d hd
          have hF := List.all_eq_true.mp flt_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
          simp only [Bool.and_eq_true] at hF
          have hP := hF.1.1.2
          cases hES : ResidentFloat.expectedSignature? d with
          | none => rw [hES] at hP; cases hP
          | some sig =>
              rw [hES] at hP; simp only [Bool.and_eq_true] at hP
              cases hFind : ResidentFloat.externalFunctions.find? (·.name == ResidentFloat.externalName d) with
              | none => rw [hFind] at hP; cases hP.2
              | some h =>
                  rw [← Array.find?_toList] at hFind
                  have hHMem := List.mem_of_find?_eq_some hFind
                  have hHPr := list_find?_eq_some_prop hFind
                  have hHNm : h.name = ResidentFloat.externalName d := beq_iff_eq.mp hHPr
                  rw [Array.toList_map]; refine List.mem_map.mpr ⟨h, ?_, hHNm⟩
                  simp only [addedFns, Array.toList_filter, List.mem_filter]
                  exact ⟨hHMem, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp
                    (by rw [hHNm, Array.toList_map]; exact List.mem_map.mpr ⟨d, hd, rfl⟩))⟩
      · have hNdAll : (ResidentFloat.externalFunctions.toList.map (·.name)).Nodup := by
          simpa [Array.toList_map] using flt_helpers_facts.1
        rw [Array.toList_map, Array.toList_filter]
        have hSub : (ResidentFloat.externalFunctions.toList.filter (fun f => selNames.contains f.name)).map (·.name) =
            (ResidentFloat.externalFunctions.toList.map (·.name)).filter (fun nm => selNames.contains nm) := by
          rw [List.filter_map]; rfl
        rw [hSub]; exact hNdAll.filter _
      · intro f hf g hg hEq
        have hO := (hAddedSpec f hf).1
        have hF0 := hNoHelpFn g hg; rw [← hEq, hO] at hF0; cases hF0
      · intro f hf
        have hS := hAddedSpec f hf
        exact ⟨Or.inl hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1⟩
      · intro imp himp d hD hO
        have hdIn := (hOwnedInDecls d (hRemSpec imp himp d hD).1 hO).1
        have hSig := (hRemSpec imp himp d hD).2.2 hO
        have hF := List.all_eq_true.mp flt_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
        simp only [Bool.and_eq_true] at hF
        have hP := hF.1.1.2; rw [hSig] at hP; simp only [Bool.and_eq_true] at hP
        cases hFind : ResidentFloat.externalFunctions.find? (·.name == ResidentFloat.externalName d) with
        | none => rw [hFind] at hP; cases hP.2
        | some h =>
            rw [hFind] at hP
            rw [← Array.find?_toList] at hFind
            have hHMem := List.mem_of_find?_eq_some hFind
            have hHPr := list_find?_eq_some_prop hFind
            have hHNm : h.name = ResidentFloat.externalName d := beq_iff_eq.mp hHPr
            refine ⟨h, ?_, hHNm, sig_eq_of_beq _ _ hP.2⟩
            simp only [addedFns, Array.toList_filter, List.mem_filter]
            exact ⟨hHMem, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp
              (by rw [hHNm, Array.toList_map]; exact List.mem_map.mpr ⟨d, hdIn, rfl⟩))⟩
      · intro mFinal hCore _ _ _ f hf
        have hS := hAddedSpec f hf
        exact validateFunction_of_checkFnOk coreExtRefMod mFinal f hS.2.2.2.2.1 hS.2.2.2.2.2.1
          (fun _ => by simp [hCore.mem])
          (fun idx k hG => by simp [coreExtRefMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
          (refMod_calls_of_fns coreExtRefMod mFinal rfl (coreExtRefMod_calls mFinal hCore))
          hS.2.2.2.2.2.2

/-- Even declarations omitted by the binary contract have a matching
resident function, in the actual emission table, at the expected signature. -/
theorem float_primitive_covered (op : FloatPrimitives.Op) :
    floatFamily.ownsDecl op.entry.name = true ∧
    ResidentFloat.helper op ∈ ResidentFloat.externalFunctions ∧
    (ResidentFloat.helper op).name = floatFamily.helperNameOf op.entry.name ∧
    floatFamily.expectedSig op.entry.name = some (ResidentFloat.helper op).signature := by
  refine ⟨?_, ResidentFloat.helper_mem op, ResidentFloat.helper_spec op⟩
  change ResidentFloat.externalDeclarations.contains op.entry.name = true
  cases op <;> decide +kernel

end FloatCoverage

open FloatCoverage

/-- All declarations recognized by the Float pass, including the UInt64 conversion. -/
def floatSuite : ExtFamilySuite where
  familyFor
    | .floatAvailable => some floatFamily
    | _ => none
  stepMatches := by
    intro s f h; cases s <;> simp at h; subst h; rfl
  disjDecls := by
    intro s t f g _ _ hne hf hg; cases s <;> simp at hf; cases t <;> simp at hg
    exact (hne rfl).elim
  disjHelpers := by
    intro s t f g _ _ hne hf hg; cases s <;> simp at hf; cases t <;> simp at hg
    exact (hne rfl).elim
  declsDisjHelpers := by
    intro s t f g _ _ hf hg d hd
    cases s <;> simp at hf; cases t <;> simp at hg; subst hf hg
    change ResidentFloat.externalDeclarations.contains d = true at hd
    change ResidentFloat.externalHelperNames.contains d = false
    rw [flt_helperNames_eq_plain]
    have disj : (ResidentFloat.externalDeclarations.toList.all fun d =>
        !floatPlainHelperNames.contains d) = true := by decide +kernel
    simpa using List.all_eq_true.mp disj d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))
  declClean := by
    intro s f _ hf d hd
    cases s <;> simp at hf; subst hf
    change ResidentFloat.externalDeclarations.contains d = true at hd
    have clean : (ResidentFloat.externalDeclarations.toList.all fun d =>
      (d != `UInt32.decEq) && (d != `panicCore) &&
      (d != ResidentPanicReport.appendName) && (d != ResidentPanicReport.appendBoundsName) &&
      (d != ResidentPanicReport.resetName) && !ResidentNumeric.externalDeclarations.contains d &&
      !ResidentFallback.externalDeclarations.contains d &&
      (plan2AllExtSteps.all fun st => st == .floatAvailable || !(plan2ExtStepDecls st).contains d) &&
      (plan2Batch.toList.all fun st =>
        (rlCallSiteRewritesForStep st).toList.all fun r => r.target != .declaration d)) = true := by
      decide +kernel
    have h := List.all_eq_true.mp clean d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', and_assoc] at h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
    refine ⟨h1,h2,h3,h4,h5,?_,Or.inl rfl,?_,?_,?_⟩
    · simpa using h6
    · simpa using h7
    · intro st hs hn
      have hh := List.all_eq_true.mp h8 st hs
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hh
      rcases hh with rfl | hh
      · simp at hn
      · simpa using hh
    · intro st hs r hr
      exact fun he => False.elim (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp h9 st hs) r hr) he)

theorem link_ok_of_floatSuite_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hExtsInFamily : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      ResidentFloat.externalDeclarations.contains d.name = true)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    ∃ raw lowered linked report,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare lowered) (entries.map binaryName))
        (BinaryNames.prepare lowered) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.runtimeOperations = #[] ∧
      linked.imports.all (·.operation?.isNone) = true ∧
      linked.imports = #[] ∧
      (∀ e ∈ entries, binaryName e ∈ linked.exports) := by
  obtain ⟨raw, lowered, linked, report, hLow, hTail, hLink, hVal, hMem, hRtEmp, hImpNone, hImpEmp, hExp⟩ :=
    link_ok_of_general_ext_accepted floatSuite hAcc hSup hEntriesNd hResExt
      (fun d hd attr hV => by
        rw [floatSuite.ownsDecl_iff]
        exact ⟨.floatAvailable, by decide +kernel, floatFamily, rfl, hExtsInFamily d hd attr hV⟩)
      hCore
  exact ⟨raw, lowered, linked, report, hLow, hTail, hLink, hVal, hMem,
    Array.isEmpty_iff.mp hRtEmp, hImpNone, hImpEmp, hExp⟩

theorem compileBinaryArtifact_ok_of_floatSuite_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hExtsInFamily : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      ResidentFloat.externalDeclarations.contains d.name = true)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    (∃ artifact,
      Fir.Compiler.Contract.compileBinaryArtifact m.program entries = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ Fir.Compiler.Contract.maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    Fir.Compiler.Contract.compileBinaryArtifact m.program entries =
      .error Fir.Compiler.Contract.binaryTooLargeError :=
  compileBinaryArtifact_ok_of_general_ext_accepted floatSuite hAcc hSup hEntriesNd hResExt
    (fun d hd attr hV => by
      rw [floatSuite.ownsDecl_iff]
      exact ⟨.floatAvailable, by decide +kernel, floatFamily, rfl, hExtsInFamily d hd attr hV⟩)
    hCore

/-- The linker knows all Float helpers. The binary contract currently
routes the fourteen core declarations through the separate math inventory. -/
theorem float_math_inventory :
    ExternalRuntime.coreScalarDeclarations.size = 14 ∧
    (ExternalRuntime.coreScalarDeclarations.toList.all fun d =>
      ResidentFloat.externalDeclarations.contains d &&
      ExternalRuntime.mathDeclarations.contains d) = true ∧
    ResidentFloat.externalDeclarations.filter (fun d => !ExternalRuntime.mathDeclarations.contains d) =
      #[`Float.round, `Float.toUInt64, `UInt64.toNat] := by
  decide +kernel

theorem float_math_excluded {Export Abi : Type}
    {lookupExport : ByteArray → Name → Option (Export × Abi)}
    {p : ImpureProgram} {entries : Array Name}
    (hs : (binaryBackend lookupExport).Supported p entries)
    (d : Spec.Decl) (hd : d ∈ p.decls) (attr : ExternAttrData) (hv : d.value = .extern attr) :
    d.name ∉ ExternalRuntime.coreScalarDeclarations.toList := by
  intro h
  have math := ((Bool.and_eq_true ..).mp (List.all_eq_true.mp float_math_inventory.2.1 d.name h)).2
  have hres := hs.2 d hd attr hv
  unfold residentExtern at hres
  cases hImp : Fir.Wasm.externalImport d with
  | error e => rw [hImp] at hres; cases hres
  | ok imp =>
    rw [hImp] at hres
    simp only [ResidentLinker.implements, ResidentLinker.residentSignature?, math, ↓reduceIte] at hres
    cases hres

private def roundDecl : LCNF.Decl .impure := {
  name := `Float.round
  levelParams := []
  type := LCNF.ImpureType.float
  params := #[{ fvarId := ⟨`input⟩, binderName := `input, type := LCNF.ImpureType.float, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def fltWitnessMainCode : LCNF.Code .impure :=
  .let { fvarId := ⟨`res⟩, binderName := `res, type := LCNF.ImpureType.float,
         value := .fap `Float.round #[.fvar ⟨`x⟩] }
    (.return ⟨`res⟩)

private def fltWitnessMainDecl : LCNF.Decl .impure := {
  name := `main
  levelParams := []
  type := LCNF.ImpureType.float
  params := #[{ fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.float, borrow := false }]
  value := .code fltWitnessMainCode
  inlineAttr? := none }

private def floatWitnessProgram : ImpureProgram :=
  { decls := #[roundDecl, fltWitnessMainDecl] }

private def floatWitnessModule : Spec.Module :=
  Spec.Module.ofProgram floatWitnessProgram (metadata := fun _ => {})

private theorem fltWitness_bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

private theorem fltWitness_bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

/-- Call a Float primitive through a supported source entry point. -/
theorem floatWitness_compiles {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted floatWitnessModule `main ∧
    (binaryBackend lookupExport).Supported floatWitnessModule.program #[`main] ∧
    (∃ source linked report,
      Fir.Compiler.Contract.lowerWithTailCalls floatWitnessModule.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (#[`main].map binaryName))
        (BinaryNames.prepare source) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.imports = #[] ∧
      linked.runtimeOperations = #[] ∧
      binaryName `main ∈ linked.exports) ∧
    ((∃ art : BinaryArtifact,
      compileBinaryArtifact floatWitnessModule.program #[`main] = .ok art ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      binaryName `main ∈ art.linked.exports) ∨
     compileBinaryArtifact floatWitnessModule.program #[`main] = .error binaryTooLargeError) := by
  have hHygAll : ∀ d ∈ floatWitnessProgram.decls, ImpureHygiene.declHygienic d = true := by
    intro d hd
    simp only [floatWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp [ImpureHygiene.declHygienic, roundDecl, fltWitnessMainDecl, fltWitnessMainCode, ImpureHygiene.paramIds,
        ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, fltWitness_bindersUnique_go_cons,
        fltWitness_bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
        ImpureHygiene.argsScoped, ImpureHygiene.argScoped,
        LCNF.ImpureType.float]
  have hUnref : Unrefined.unrefined floatWitnessModule `main = true := by
    apply Unrefined.unrefined_of_program
    intro d hd p hp
    simp only [floatWitnessModule, Spec.Module.ofProgram, floatWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [roundDecl, List.mem_toArray, List.mem_singleton] at hp; subst hp; rfl
    · simp only [fltWitnessMainDecl, List.mem_toArray, List.mem_singleton] at hp; subst hp; rfl
  have hMod : Spec.checkModule .bits32 floatWitnessModule = true := by
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC floatWitnessProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']; exact hHygAll
      · rw [Array.all_eq_true']; intro d hd
        simp only [floatWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> decide +kernel
    simp only [Spec.checkModule, floatWitnessModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']; intro d hd
    simp only [floatWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel
  have hAcc : Accepted floatWitnessModule `main := by
    refine ⟨?_, hUnref⟩
    unfold Spec.checkTier1Wide
    cases h1 : Spec.checkTier1Closures .bits32 floatWitnessModule `main with
    | ok _ => rfl
    | error _ =>
        simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hCert : (Spec.RC.certifyClosures true .bits32 floatWitnessModule `main).isOk = true := by
          decide +kernel
        cases hC1 : Spec.RC.certifyClosures true .bits32 floatWitnessModule `main with
        | ok _ => rfl
        | error _ => simp [hC1, Except.isOk, Except.toBool] at hCert
  have hWasmSup : Fir.Wasm.WasmSupported floatWitnessProgram := by
    unfold Fir.Wasm.WasmSupported Fir.Wasm.supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    have hH := hHygAll d hd
    simp only [floatWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
  have hSupEntries : SupportedEntries floatWitnessModule.program #[`main] := by
    refine ⟨hWasmSup, by decide +kernel, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_singleton] at he; subst he
    exact ⟨fltWitnessMainDecl, by simp [floatWitnessModule, Spec.Module.ofProgram, floatWitnessProgram], rfl, _, rfl⟩
  have hResExt : ∀ d ∈ floatWitnessModule.program.decls, ∀ attr,
      d.value = .extern attr → Fir.Compiler.Contract.residentExtern d = true := by
    intro d hd attr hV
    simp only [floatWitnessModule, Spec.Module.ofProgram, floatWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · decide +kernel
    · cases hV
  have hExtsInFamily : ∀ d ∈ floatWitnessModule.program.decls, ∀ attr,
      d.value = .extern attr →
      ResidentFloat.externalDeclarations.contains d.name = true := by
    intro d hd attr hV
    simp only [floatWitnessModule, Spec.Module.ofProgram, floatWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · decide +kernel
    · cases hV
  have hEntriesNd : (#[`main] : Array Name).toList.Nodup := by decide +kernel
  have hCore : ∀ raw, Fir.Wasm.lower floatWitnessProgram = .ok raw → CoreLinkableModule raw := by
    intro raw hLow
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff] at hLow
    obtain ⟨declared, externals, hDeclOk, _, _, _, hRawMod⟩ := hLow
    have hCN : Fir.Wasm.cachedDeclarationNames floatWitnessProgram = #[] := by
      unfold Fir.Wasm.cachedDeclarationNames
      have hCMain : Fir.Wasm.collectCachedCallsCode #[] fltWitnessMainCode = #[] := by
        simp [fltWitnessMainCode, Fir.Wasm.collectCachedCallsCode]
      change #[roundDecl, fltWitnessMainDecl].foldl _ #[] = #[]
      rw [← Array.foldl_toList]
      simp [roundDecl, fltWitnessMainDecl, hCMain]
    rw [hCN] at hDeclOk
    -- Exact lowered `mainFn`
    have hAbiFloat : Fir.Wasm.checkedAbiKind LCNF.ImpureType.float = .ok .float := rfl
    let mainFn : Function := {
      name := `main, params := #[(⟨`x⟩, .float)], results := #[.float]
      locals := #[(⟨`res⟩, .float)]
      body := [.localGet ⟨`x⟩, .call (.declaration `Float.round), .localSet ⟨`res⟩,
        .localGet ⟨`res⟩, .ret] }
    have hMainOk : Fir.Wasm.lowerDeclWithClosureCandidates floatWitnessProgram #[] none fltWitnessMainDecl =
        .ok (some mainFn) := by
      have hP : Fir.Wasm.addDeclarationParams floatWitnessProgram fltWitnessMainDecl = .ok [(⟨`x⟩, .float)] := by
        simp [Fir.Wasm.addDeclarationParams, fltWitnessMainDecl, Fir.Wasm.insertLocal,
          Bind.bind, Except.bind, pure, Except.pure]; rfl
      have hL : Fir.Wasm.collectLocals [] fltWitnessMainCode =
          .ok [(⟨`res⟩, .float)] := by
        simp [Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions, Fir.Wasm.applyLocalKindInsertions,
          Fir.Wasm.letValueKind, fltWitnessMainCode, hAbiFloat,
          Fir.Wasm.insertLocal, Bind.bind, Except.bind, pure, Except.pure]
      have hFind1 : floatWitnessProgram.findDecl? `Float.round = some roundDecl := rfl
      have hEff1 : Fir.Wasm.effectiveDeclarationResultKind? roundDecl = some .float := rfl
      have hRL : Fir.Wasm.refineNamedCallLocalKinds floatWitnessProgram
          [(⟨`res⟩, .float)]
          fltWitnessMainCode =
          .ok [(⟨`res⟩, .float)] := by
        simp [Fir.Wasm.refineNamedCallLocalKinds, Fir.Wasm.collectEffectiveLocalKindUpdates,
          Fir.Wasm.applyEffectiveLocalKindUpdates, Fir.Wasm.effectiveLetValueKind, fltWitnessMainCode,
          Fir.Wasm.letValueKind, hAbiFloat,
          hFind1, hEff1, AbiKind.leanCompatible,
          Bind.bind, Except.bind, pure, Except.pure]; rfl
      let mainCtx : Fir.Wasm.Context := {
        program := floatWitnessProgram
        localKinds := [(⟨`x⟩, .float), (⟨`res⟩, .float)]
        cachedDeclarations := #[]
        closureCandidates? := none }
      have hCode : Fir.Wasm.compileCode mainCtx fltWitnessMainCode = .ok mainFn.body := by
        unfold fltWitnessMainCode
        have hV1 : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`res⟩, binderName := `res, type := LCNF.ImpureType.float,
              value := .fap `Float.round #[.fvar ⟨`x⟩] } =
            .ok [.localGet ⟨`x⟩, .call (.declaration `Float.round)] := by
          unfold Fir.Wasm.compileLetValue Fir.Wasm.compileDeclarationArguments
          dsimp only [mainCtx]; rw [hFind1]
          simp only [roundDecl, ← Array.foldlM_toList, Array.toList_zip,
            List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil]
          rfl
        have hRet : Fir.Wasm.compileCode mainCtx (.return ⟨`res⟩) = .ok [.localGet ⟨`res⟩, .ret] :=
          Fir.Wasm.compileCode_return rfl
        have h1 := Fir.Wasm.compileCode_let hV1 hRet
        simpa [mainFn, List.append_assoc] using h1
      unfold Fir.Wasm.lowerDeclWithClosureCandidates
      rw [show fltWitnessMainDecl.value = .code fltWitnessMainCode from rfl]
      simp only [hP, hL, hRL, Bind.bind, Except.bind, pure, Except.pure,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      dsimp only [mainCtx] at hCode
      rw [hCode]; rfl
    have hDeclEq : declared = #[mainFn] := by
      have hDecls : floatWitnessProgram.decls.toList =
          [roundDecl, fltWitnessMainDecl] := rfl
      have hCalc : floatWitnessProgram.decls.filterMapM
          (Fir.Wasm.lowerDeclWithClosureCandidates floatWitnessProgram #[] none) = .ok #[mainFn] := by
        rw [← Array.toArray_toList (xs := floatWitnessProgram.decls), List.filterMapM_toArray, hDecls]
        simp only [List.filterMapM_cons, List.filterMapM_nil,
          show Fir.Wasm.lowerDeclWithClosureCandidates floatWitnessProgram #[] none roundDecl = .ok none from rfl,
          hMainOk, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      dsimp only [Option.map] at hDeclOk
      exact Except.ok.inj (hDeclOk.symm.trans hCalc)
    subst hDeclEq
    have hAppliedEmpty : Fir.Wasm.applyFunctions floatWitnessProgram floatWitnessProgram.decls #[mainFn] = #[] := by
      unfold Fir.Wasm.applyFunctions
      have hCnt : (#[mainFn]).foldl (init := 0) (fun n f => max n (Instruction.applyCountCode f.body)) = 0 := by
        change max 0 (Instruction.applyCountCode mainFn.body) = 0
        have : Instruction.applyCountCode mainFn.body = 0 := by decide +kernel
        simp [this]
      rw [hCnt]; simp [Array.range]
    have hOpsEq : collectRuntimeOps #[mainFn] = #[] := by
      apply Array.ext'
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro op hop
      obtain ⟨f, hf, x, hx, hH⟩ := (collectRuntimeOps_nodup_and_mem #[mainFn]).2 op |>.mp hop
      simp only [List.mem_singleton] at hf; subst hf
      simp only [mainFn, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [HasRuntimeOpInstr] at hH
    rw [hRawMod]
    dsimp only [Option.map, Option.getD]
    rw [Fir.Wasm.loweredModule, hAppliedEmpty, Array.append_empty, hOpsEq]
    dsimp only
    refine ⟨fun op hop => ?_,
      (by change (Fir.Wasm.collectClosureDispatch #[]).size < UInt32.size; decide +kernel),
      (by change (Fir.Wasm.collectClosureDescriptors #[]).size < UInt32.size; decide +kernel),
      fun d hd => by
        change d ∈ Fir.Wasm.collectClosureDescriptors #[] at hd
        simp [Fir.Wasm.collectClosureDescriptors, RuntimeOp.closureDescriptor?] at hd⟩
    simp at hop
  obtain ⟨_, lowered, linked, report, _, hTail, hLink, hVal, hMem, hRtEmpty, _, hImpEmpty, hExp⟩ :=
    link_ok_of_floatSuite_accepted hAcc hSupEntries hEntriesNd hResExt hExtsInFamily hCore
  have hComp := compileBinaryArtifact_ok_of_floatSuite_accepted hAcc hSupEntries hEntriesNd hResExt hExtsInFamily hCore
  refine ⟨hAcc, ?_, ⟨lowered, linked, report, hTail, hLink, hVal, hMem, hImpEmpty, hRtEmpty, hExp `main (by simp)⟩, ?_⟩
  · exact ⟨hSupEntries, hResExt⟩
  · rcases hComp with ⟨art, hC, _, _, _, _, hSz, hE⟩ | hTL
    · exact Or.inl ⟨art, hC, hSz, hE `main (by simp)⟩
    · exact Or.inr hTL

end Fir.Compiler.LinkCoverageGeneral
