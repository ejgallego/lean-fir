import Fir.Compiler.LinkCoverage.Batch2.PlanTwoHelpers
import Fir.Compiler.LinkCoverage.Batch2.TailCallNames

/-! Renumbering globals, and splitting the closed policy into its steps. -/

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

mutual
  def mapInstrGlobals (h : Nat → Nat) : Instruction → Instruction
    | .globalGet idx k => .globalGet (h idx) k
    | .globalSet idx k => .globalSet (h idx) k
    | .block l b => .block l (mapInstrsGlobals h b)
    | .loop l b => .loop l (mapInstrsGlobals h b)
    | .ifElse t e => .ifElse (mapInstrsGlobals h t) (mapInstrsGlobals h e)
    | other => other
  def mapInstrsGlobals (h : Nat → Nat) : List Instruction → List Instruction
    | [] => []
    | i :: rest => mapInstrGlobals h i :: mapInstrsGlobals h rest
end

/-- `remapInstruction` shifts every global index `≥ oldC` from `f k` to `newC + (f k - oldC)`. -/
theorem remapInstrs_of_mapGlobals_ge
    (oldInits : Array Name) (newMap : Std.HashMap Name Nat) (oldC newC : Nat)
    (f g : Nat → Nat) (hShift : ∀ k, oldC ≤ f k ∧ g k = newC + (f k - oldC))
    (body0 : List Instruction) :
    (mapInstrsGlobals f body0).mapM (remapInstruction oldInits newMap oldC newC) =
      .ok (mapInstrsGlobals g body0) := by
  induction hSz : sizeOf body0 using Nat.strongRecOn generalizing body0 with
  | _ sz ih =>
      subst hSz
      cases body0 with
      | nil => rfl
      | cons i0 tl0 =>
          simp only [mapInstrsGlobals, List.mapM_cons]
          have hOne : remapInstruction oldInits newMap oldC newC (mapInstrGlobals f i0) = .ok (mapInstrGlobals g i0) := by
            cases i0 with
            | globalGet idx k =>
                obtain ⟨hGe, hSh⟩ := hShift idx
                simp only [mapInstrGlobals]
                unfold remapInstruction remapGlobalIndex
                simp only [Nat.not_lt.mpr hGe, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, hSh]
            | globalSet idx k =>
                obtain ⟨hGe, hSh⟩ := hShift idx
                simp only [mapInstrGlobals]
                unfold remapInstruction remapGlobalIndex
                simp only [Nat.not_lt.mpr hGe, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, hSh]
            | block l b =>
                simp only [mapInstrGlobals]; unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b rfl]; rfl
            | loop l b =>
                simp only [mapInstrGlobals]; unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b rfl]; rfl
            | ifElse t e =>
                simp only [mapInstrGlobals]; unfold remapInstruction
                rw [ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]; rfl
            | _ => simp only [mapInstrGlobals]; unfold remapInstruction; rfl
          rw [hOne, ih (sizeOf tl0) (by simp +arith) tl0 rfl]; rfl

theorem remapInstrs_id_of_noGlobalAccess
    (oldInits : Array Name) (newMap : Std.HashMap Name Nat) (oldC newC : Nat)
    (xs : List Instruction) (hNoG : xs.all noGlobalAccessBool = true) :
    xs.mapM (remapInstruction oldInits newMap oldC newC) = .ok xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons hd tl =>
          simp only [List.all_cons, Bool.and_eq_true] at hNoG
          have hOne : remapInstruction oldInits newMap oldC newC hd = .ok hd := by
            cases hd with
            | globalGet _ _ => simp [noGlobalAccessBool] at hNoG
            | globalSet _ _ => simp [noGlobalAccessBool] at hNoG
            | block l b =>
                unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b (by simpa [noGlobalAccessBool] using hNoG.1) rfl]; rfl
            | loop l b =>
                unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b (by simpa [noGlobalAccessBool] using hNoG.1) rfl]; rfl
            | ifElse t e =>
                simp only [noGlobalAccessBool, Bool.and_eq_true] at hNoG
                unfold remapInstruction
                rw [ih (sizeOf t) (by simp +arith) t hNoG.1.1 rfl,
                    ih (sizeOf e) (by simp +arith) e hNoG.1.2 rfl]; rfl
            | _ => unfold remapInstruction; rfl
          rw [List.mapM_cons, hOne, ih (sizeOf tl) (by simp +arith) tl hNoG.2 rfl]; rfl

theorem noGlobalAccess_of_normRemap (xs ys : List Instruction)
    (hNorm : normRemapInstrs id xs = normRemapInstrs id ys) :
    xs.all noGlobalAccessBool = ys.all noGlobalAccessBool := by
  have hInv : ∀ (zs : List Instruction), (normRemapInstrs id zs).all noGlobalAccessBool = zs.all noGlobalAccessBool := by
    intro zs
    induction hSz : sizeOf zs using Nat.strongRecOn generalizing zs with
    | _ sz ih =>
        subst hSz; cases zs with
        | nil => rfl
        | cons hd tl =>
            simp only [normRemapInstrs, List.all_cons, ih (sizeOf tl) (by simp +arith) tl rfl]
            congr 1
            cases hd with
            | block _ b | loop _ b =>
                simp only [normRemapInstr, noGlobalAccessBool]
                exact ih (sizeOf b) (by simp +arith) b rfl
            | ifElse t e =>
                simp only [normRemapInstr, noGlobalAccessBool]
                rw [ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]
            | _ => simp [normRemapInstr, noGlobalAccessBool]
  rw [← hInv xs, hNorm, hInv ys]

theorem panicReport_noGlobalAccess :
    (ResidentPanicReport.appendFunction floorReportDescriptor).body.all noGlobalAccessBool = true ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor).body.all noGlobalAccessBool = true := by
  decide +kernel

theorem rlApplyStepsPlanned_nil (sources : Nat) (acc : Array ResidentLinker.Step) (m : Fir.Wasm.Module) :
    rlApplyStepsPlanned sources [] acc m = rlApplyPersistentPlan acc m := rfl

theorem rlApplyStepsPlanned_cons (sources : Nat) (s : ResidentLinker.Step) (tl : List ResidentLinker.Step)
    (acc : Array ResidentLinker.Step) (m : Fir.Wasm.Module) :
    rlApplyStepsPlanned sources (s :: tl) acc m =
      if rlIsTailCallStep s then do
        let m ← rlApplyPersistentPlan acc m
        rlApplyStepsPlanned sources tl #[] (rlHelperTailCalls sources m)
      else if rlRequiresMaterializedBodies s then do
        let m ← rlApplyPersistentPlan acc m
        let m ← rlApplyStep false s m
        rlApplyStepsPlanned sources tl #[] m
      else
        rlApplyStepsPlanned sources tl (acc.push s) m := rfl

theorem rlApplyStepsPlanned_prefix_nonMat (sources : Nat)
    (xs rest : List ResidentLinker.Step) (acc : Array ResidentLinker.Step) (m : Fir.Wasm.Module)
    (hNonMat : ∀ s ∈ xs, rlIsTailCallStep s = false ∧ rlRequiresMaterializedBodies s = false) :
    rlApplyStepsPlanned sources (xs ++ rest) acc m =
      rlApplyStepsPlanned sources rest (acc ++ xs.toArray) m := by
  induction xs generalizing acc with
  | nil => simp
  | cons s tl ih =>
      have ⟨hT, hM⟩ := hNonMat s List.mem_cons_self
      rw [List.cons_append, rlApplyStepsPlanned_cons]
      simp only [hT, hM, Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc.push s) (fun u hu => hNonMat u (List.mem_cons_of_mem _ hu))]
      congr 1; apply Array.ext'; simp

theorem applyStepsPlanned_closedApp_split
    (sources : Nat) (prep mT : Fir.Wasm.Module) (entries : Array Name) :
    let batch1 : Array ResidentLinker.Step :=
      (if prep.runtimeOperations.contains .getTag then #[.getTag] else #[]) ++
      (if prep.runtimeOperations.contains .isShared then #[.isShared] else #[]) ++
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters]
    rlApplyStepsPlanned sources (closedReportPolicy prep entries).steps.toList #[] mT =
      (do
        let m2 ← rlApplyPersistentPlan batch1 mT
        let m3 ← rlApplyStep false .cacheSets m2
        let m4 ← rlApplyPersistentPlan plan2Batch m3
        return rlHelperTailCalls sources m4) := by
  intro batch1
  have hStepsSplit : (closedReportPolicy prep entries).steps.toList =
      batch1.toList ++ (.cacheSets :: (plan2Batch.toList ++ [.directSelfTailCallsAvailable])) := by
    unfold closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
      ResidentLinker.availableCommonSteps ResidentLinker.commonSteps
      ResidentLinker.closedApplicationFamilySteps
    dsimp only [batch1, plan2Batch]
    generalize prep.runtimeOperations.contains .getTag = b1
    generalize prep.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> rfl
  have hB1NonMat : ∀ s ∈ batch1.toList, rlIsTailCallStep s = false ∧ rlRequiresMaterializedBodies s = false := by
    dsimp only [batch1]
    generalize prep.runtimeOperations.contains .getTag = b1
    generalize prep.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> (intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have hP2NonMat : ∀ s ∈ plan2Batch.toList, rlIsTailCallStep s = false ∧ rlRequiresMaterializedBodies s = false := by
    intro s hs; simp [plan2Batch] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  rw [hStepsSplit, rlApplyStepsPlanned_prefix_nonMat sources batch1.toList _ #[] mT hB1NonMat]
  simp only [Array.empty_append, Array.toArray_toList]
  rw [rlApplyStepsPlanned_cons]
  have hCS_tc : rlIsTailCallStep .cacheSets = false := rfl
  have hCS_mat : rlRequiresMaterializedBodies .cacheSets = true := rfl
  simp only [hCS_tc, hCS_mat, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  cases h1 : rlApplyPersistentPlan batch1 mT with
  | error e => rfl
  | ok m2 =>
      dsimp only
      cases h2 : rlApplyStep false .cacheSets m2 with
      | error e => rfl
      | ok m3 =>
          dsimp only
          rw [rlApplyStepsPlanned_prefix_nonMat sources plan2Batch.toList [.directSelfTailCallsAvailable] #[] m3 hP2NonMat]
          simp only [Array.empty_append, Array.toArray_toList]
          rw [rlApplyStepsPlanned_cons]
          have hTC_tc : rlIsTailCallStep .directSelfTailCallsAvailable = true := rfl
          simp only [hTC_tc, ↓reduceIte, Bind.bind, Except.bind]
          cases h3 : rlApplyPersistentPlan plan2Batch m3 with
          | error e => rfl
          | ok m4 =>
              dsimp only
              rw [rlApplyStepsPlanned_nil]
              rfl

theorem callSiteRewritesForStep_allDecl_of_ne_getTag (s : ResidentLinker.Step)
    (hNe : s ≠ .getTag) :
    ∀ r ∈ (rlCallSiteRewritesForStep s).toList, ∃ d, r.target = .declaration d := by
  have hOfAll : ∀ (xs : Array ResidentCallSite.Rewrite),
      (xs.toList.all fun r => match r.target with | .declaration _ => true | .runtime _ => false) = true →
      ∀ r ∈ xs.toList, ∃ d, r.target = .declaration d := by
    intro xs hA r hr
    have h := List.all_eq_true.mp hA r hr
    cases hT : r.target with
    | declaration d => exact ⟨d, rfl⟩
    | runtime _ => rw [hT] at h; cases h
  cases s with
  | getTag => exact absurd rfl hNe
  | bigNumeric => exact hOfAll _ (by decide +kernel)
  | natArithmeticAvailable => exact hOfAll _ (by decide +kernel)
  | arraysTrustedStrict | arraysTrustedAvailable => exact hOfAll _ (by decide +kernel)
  | natShiftAvailable => exact hOfAll _ (by decide +kernel)
  | usizeAvailable => exact hOfAll _ (by decide +kernel)
  | _ => intro r hr; cases hr

theorem coreFamilyOfName_zero_specials :
    coreFamilyOfName rlRewriteProbeName = 0 ∧
    coreFamilyOfName ResidentPanicReport.appendName = 0 ∧
    coreFamilyOfName ResidentPanicReport.appendBoundsName = 0 ∧
    coreFamilyOfName ResidentPanicReport.resetName = 0 ∧
    (ResidentFallback.helperNames.toList.all fun nm => coreFamilyOfName nm == 0) = true ∧
    ((ResidentArray.boundsFunctions none).toList.all fun f => coreFamilyOfName f.name == 0) = true ∧
    ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all fun f =>
      coreFamilyOfName f.name == 0) = true := by
  have hBNames : ∀ opt : Option Name,
      ((ResidentArray.boundsFunctions opt).toList.map (·.name)) =
        [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
         `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
    intro opt
    have hRaw : (ResidentArray.boundsFunctions opt).toList.map (·.name) =
        [ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!,
         ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!] := rfl
    rw [hRaw, lcRfbAndRarrExtEval.2.1, lcRfbAndRarrExtEval.2.2.1, lcRfbAndRarrExtEval.2.2.2]
  have hAllOfMap : ∀ opt : Option Name,
      ((ResidentArray.boundsFunctions opt).toList.all fun f => coreFamilyOfName f.name == 0) =
      (((ResidentArray.boundsFunctions opt).toList.map (·.name)).all fun nm => coreFamilyOfName nm == 0) := by
    intro opt; rw [List.all_map]; rfl
  refine ⟨coreFamilyOfName_rewriteProbe,
    coreFamilyOfName_panicReport.1,
    coreFamilyOfName_panicReport.2.2,
    coreFamilyOfName_panicReport.2.1,
    ?_, ?_, ?_⟩
  · rw [lcRfbAndRarrExtEval.1]; decide +kernel
  · rw [hAllOfMap none, hBNames none]; decide +kernel
  · rw [hAllOfMap (some ResidentPanicReport.appendBoundsName), hBNames _]; decide +kernel

theorem closedReportPolicy_pubExports_nodup (entries : Array Name)
    (hEntNd : entries.toList.Nodup) :
    ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName).toList.Nodup := by
  have hBinNd : (entries.map binaryName).toList.Nodup := by
    rw [Array.toList_map]
    have hInj : ∀ a b, binaryName a = binaryName b → a = b := fun a b h =>
      binaryName_inj (congrArg Name.toString h)
    have go : ∀ (ls : List Name), ls.Nodup → (ls.map binaryName).Nodup := by
      intro ls; induction ls with
      | nil => intro _; exact List.nodup_nil
      | cons x tl ih =>
          intro hNd
          obtain ⟨hNotIn, hTlNd⟩ := List.nodup_cons.mp hNd
          refine List.nodup_cons.mpr ⟨fun hMem => ?_, ih hTlNd⟩
          obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hMem
          exact hNotIn (hInj y x hEq ▸ hy)
    exact go entries.toList hEntNd
  have hTailNd : (ResidentLinker.allocatorExports.push ResidentPanicReport.resetName).toList.Nodup := by decide +kernel
  have hPubEq : ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName).toList = (entries.map binaryName).toList ++
      (ResidentLinker.allocatorExports.push ResidentPanicReport.resetName).toList := by
    simp [Array.toList_push, Array.toList_append]
  rw [hPubEq, List.nodup_append]
  refine ⟨hBinNd, hTailNd, fun x hx y hy hEq => ?_⟩
  rw [Array.toList_map] at hx; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  have hy' : y ∈ [ResidentAllocator.frontierName, ResidentAllocator.setFrontierName,
      ResidentAllocator.rewindName, ResidentAllocator.allocateName,
      ResidentPanicReport.resetName] := by
    simpa [ResidentLinker.allocatorExports] using hy
  rcases List.mem_cons.mp hy' with rfl | hy'
  · exact lcSimpleFirNeBinary e "heap_frontier" (by simpa [ResidentAllocator.frontierName, Name.mkSimple] using hEq)
  · rcases List.mem_cons.mp hy' with rfl | hy'
    · exact lcSimpleFirNeBinary e "heap_set_frontier" (by simpa [ResidentAllocator.setFrontierName, Name.mkSimple] using hEq)
    · rcases List.mem_cons.mp hy' with rfl | hy'
      · exact lcSimpleFirNeBinary e "heap_rewind" (by simpa [ResidentAllocator.rewindName, Name.mkSimple] using hEq)
      · rcases List.mem_cons.mp hy' with rfl | hy'
        · exact lcSimpleFirNeBinary e "heap_alloc" (by simpa [ResidentAllocator.allocateName, Name.mkSimple] using hEq)
        · rw [List.mem_singleton] at hy'; subst hy'
          exact lcSimpleFirNeBinary e "panic_report_reset" (by simpa [ResidentPanicReport.resetName, Name.mkSimple] using hEq)

theorem availableCallSiteRewrites_of_split
    (b1 : Bool) (rest : Array ResidentLinker.Step) (routed : Fir.Wasm.Module)
    (hNoExtDeclR : routed.imports.filterMap (·.declaration?) = #[])
    (hRestNoGT : ∀ s ∈ rest.toList, s ≠ .getTag)
    (hSame : routed.runtimeOperations.contains .getTag = b1) :
    rlAvailableCallSiteRewrites
      ((if b1 then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++ rest) routed =
      if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[] := by
  have hFiltRestL : ((rest.toList.flatMap fun s => (rlCallSiteRewritesForStep s).toList).filter
      (fun r => match r.target with | .declaration d => (#[] : Array Name).contains d | .runtime op => routed.runtimeOperations.contains op)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    obtain ⟨s, hs, hrS⟩ := List.mem_flatMap.mp hr
    obtain ⟨d, hT⟩ := callSiteRewritesForStep_allDecl_of_ne_getTag s (hRestNoGT s hs) r hrS
    simp [hT]
  unfold rlAvailableCallSiteRewrites
  rw [hNoExtDeclR]
  apply Array.ext'
  change ((((if b1 then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++ rest).flatMap rlCallSiteRewritesForStep).filter
    (fun r => match r.target with | .declaration d => (#[] : Array Name).contains d | .runtime op => routed.runtimeOperations.contains op)).toList = _
  simp only [Array.toList_filter, Array.toList_flatMap, Array.toList_append, List.flatMap_append, List.filter_append, hFiltRestL, List.append_nil]
  cases hGT : routed.runtimeOperations.contains .getTag with
  | true =>
      have hB1 : b1 = true := hSame.symm.trans hGT
      subst hB1
      have hEq1 : (rlCallSiteRewritesForStep .getTag).toList = [rrGetTagCallSiteRewrite] := rfl
      have hEq2 : ResidentRuntime.callSiteRewrites.toList = [rrGetTagCallSiteRewrite] := rfl
      have hTgt : rrGetTagCallSiteRewrite.target = .runtime .getTag := rfl
      simp [hEq1, hEq2, hTgt, Array.contains_iff_mem.mp hGT]
  | false =>
      have hB1 : b1 = false := hSame.symm.trans hGT
      subst hB1
      simp

theorem closedReportPolicy_availableCallSiteRewrites
    (prep routed : Fir.Wasm.Module) (entries : Array Name)
    (hNoExtDeclR : routed.imports.filterMap (·.declaration?) = #[])
    (hRtTagSame : routed.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag) :
    rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps routed =
      if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[] := by
  let midSteps : Array ResidentLinker.Step :=
    #[ResidentLinker.Step.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
      .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters, .cacheSets,
      .scalarBoxesAvailable]
  let restSteps : Array ResidentLinker.Step :=
    (if prep.runtimeOperations.contains .isShared then (#[ResidentLinker.Step.isShared] : Array ResidentLinker.Step) else #[]) ++
    midSteps ++ ResidentLinker.closedApplicationFamilySteps
  have hAvailCommonEq : ResidentLinker.availableCommonSteps prep =
      (if prep.runtimeOperations.contains .getTag then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++
      (if prep.runtimeOperations.contains .isShared then (#[ResidentLinker.Step.isShared] : Array ResidentLinker.Step) else #[]) ++
      midSteps := by
    unfold ResidentLinker.availableCommonSteps ResidentLinker.commonSteps
    dsimp only [midSteps]
    generalize prep.runtimeOperations.contains .getTag = b1
    generalize prep.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> rfl
  have hStepsEq : (closedReportPolicy prep entries).steps =
      (if prep.runtimeOperations.contains .getTag then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++
      restSteps := by
    change ResidentLinker.availableCommonSteps prep ++ ResidentLinker.closedApplicationFamilySteps = _
    rw [hAvailCommonEq]
    simp only [restSteps, Array.append_assoc]
  have hRestNoGT : ∀ s ∈ restSteps.toList, s ≠ .getTag := by
    have hFamNoGT : (ResidentLinker.closedApplicationFamilySteps.toList.all fun s => s != ResidentLinker.Step.getTag) = true := by
      decide +kernel
    have hMidNoGT : (midSteps.toList.all fun s => s != ResidentLinker.Step.getTag) = true := by
      decide +kernel
    intro s hs
    simp only [restSteps, Array.toList_append, List.mem_append] at hs
    rcases hs with (hSh | hMid) | hFam
    · split at hSh
      · simp at hSh; rw [hSh]; intro h; cases h
      · simp at hSh
    · exact bne_iff_ne.mp (List.all_eq_true.mp hMidNoGT s hMid)
    · exact bne_iff_ne.mp (List.all_eq_true.mp hFamNoGT s hFam)
  rw [hStepsEq]
  exact availableCallSiteRewrites_of_split (prep.runtimeOperations.contains .getTag) restSteps routed
    hNoExtDeclR hRestNoGT hRtTagSame

theorem closedReportPolicy_validateCallSiteRewrites
    (prep routed : Fir.Wasm.Module) (entries : Array Name)
    (hAvailCS : rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps routed =
      if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[])
    (hCallGT : routed.runtimeOperations.contains .getTag = true →
      routed.callSignature? (.runtime .getTag) = some RuntimeOp.getTag.signature) :
    ResidentCallSite.validateRewrites
      (rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps routed) routed = .ok () := by
  rw [hAvailCS]
  cases hGT : routed.runtimeOperations.contains .getTag with
  | false =>
      unfold ResidentCallSite.validateRewrites
      simp [← Array.forIn_toList, Bind.bind, Except.bind, pure, Except.pure]
  | true =>
      simp only [↓reduceIte]
      have hCall := hCallGT hGT
      unfold ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites
      have hOne : ∀ (seen : Std.HashMap CallTarget Nat), seen.get? (.runtime .getTag) = none →
          (do
            let _ ← forIn (#[rrGetTagCallSiteRewrite].zipIdx) seen fun (rewrite, index) seen => do
              if let some previousIndex := seen.get? rewrite.target then
                throw (.duplicateTarget index previousIndex)
              let seen := seen.insert rewrite.target index
              let some signature := routed.callSignature? rewrite.target |
                throw (.missingTarget index)
              unless signature == rewrite.signature do
                throw (.incompatibleSignature index)
              if let some refinement := rewrite.conditionalResultRefinement? then
                unless refinement.argumentKinds.size == signature.params.size do
                  throw (.invalidConditionalRefinement index)
                unless refinement.argumentFacts.isEmpty ||
                    refinement.argumentFacts.size == signature.params.size do
                  throw (.invalidConditionalRefinement index)
                let some ordinary := signature.results[0]? |
                  throw (.invalidConditionalRefinement index)
                unless signature.results.size == 1 && refinement.kind.refines ordinary do
                  throw (.invalidConditionalRefinement index)
                for (actual?, expected) in refinement.argumentKinds.zip signature.params do
                  if let some actual := actual? then
                    unless actual.refines expected do
                      throw (.invalidConditionalRefinement index)
              pure (.yield seen)
            pure ()) = (.ok () : Except ResidentCallSite.Error Unit) := by
        intro seen hEmptyGet
        rw [← Array.forIn_toList]
        simp only [Array.toList_zipIdx, List.toList_toArray, List.zipIdx_cons, List.zipIdx_nil,
          List.forIn_cons, List.forIn_nil]
        have hTgt : rrGetTagCallSiteRewrite.target = .runtime .getTag := rfl
        have hSig : (RuntimeOp.getTag.signature == rrGetTagCallSiteRewrite.signature) = true := by decide +kernel
        have hNoRef : rrGetTagCallSiteRewrite.conditionalResultRefinement? = none := rfl
        rw [hTgt, hEmptyGet, hCall, hNoRef]
        simp [hSig, Bind.bind, Except.bind, pure, Except.pure]
      exact hOne (Std.HashMap.emptyWithCapacity 1) (by simp [Std.HashMap.get?_eq_getElem?])

theorem closedReportPolicy_hasReleases (prep : Fir.Wasm.Module) (entries : Array Name) :
    (closedReportPolicy prep entries).steps.contains .releases = true := by
  unfold closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
    ResidentLinker.availableCommonSteps ResidentLinker.commonSteps
  dsimp only
  generalize prep.runtimeOperations.contains .getTag = b1
  generalize prep.runtimeOperations.contains .isShared = b2
  cases b1 <;> cases b2 <;> decide +kernel

theorem linkModule_of_parts
    (policy : ResidentLinker.Policy) (inst routed mT m5 pruned : Fir.Wasm.Module)
    (pubExports : Array Name)
    (hPolVal : rlValidatePolicy policy = .ok ())
    (hValInst : validateModule inst = .ok ())
    (hPolPub : policy.publicExports = some pubExports)
    (hPolValEach : policy.validateEachStep = false)
    (hRouteOk : CachedExport.route inst pubExports = .ok routed)
    (hValCS : ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites policy.steps routed) routed = .ok ())
    (hRefIdR : routed.functions.map (ResidentCallSite.refineFunctionLocals (rlAvailableCallSiteRewrites policy.steps routed)) = routed.functions)
    (hHasRel : policy.steps.contains .releases = true)
    (hSTCOk : rlSourceTailCalls policy.steps (ResidentRelease.specializeCheckedDecrements routed) = .ok mT)
    (hMTVal : validateModule mT = .ok ())
    (hApplyPlannedOk : rlApplyStepsPlanned mT.functions.size policy.steps.toList #[] mT = .ok m5)
    (hPruneOk : ResidentDeadCode.pruneToExports m5 pubExports false = .ok pruned)
    (hCheckPost : rlCheckPostconditions policy pruned = .ok ()) :
    ResidentLinker.linkModule policy inst = .ok pruned := by
  unfold ResidentLinker.linkModule
  simp only [hPolVal, hValInst, hPolPub, Bind.bind, Except.bind, pure, Except.pure]
  rw [hRouteOk]; simp only [Except.mapError]
  rw [hValCS]; simp only [Except.mapError]
  have hRefEq : ({ routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (rlAvailableCallSiteRewrites policy.steps routed)) } : Fir.Wasm.Module) = routed := by
    rw [hRefIdR]
  rw [hRefEq]
  simp only [hHasRel, ↓reduceIte]
  rw [hSTCOk]; dsimp only
  rw [hMTVal]; simp only [hPolValEach, Bool.false_eq_true, ↓reduceIte]
  rw [hApplyPlannedOk]; dsimp only
  unfold rlTransform
  dsimp only
  rw [hPruneOk]; simp only [Except.mapError]
  rw [hCheckPost]

end Fir.Compiler.LinkCoverageGeneral
