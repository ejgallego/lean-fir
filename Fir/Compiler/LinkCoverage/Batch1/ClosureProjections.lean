import Fir.Compiler.LinkCoverage.Batch1.Eligible
import Fir.Compiler.LinkCoverage.Batch1.Internalize
import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! The linking step for closure field reads. -/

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

/-- Stage 4 → 5: `.closureProjections`. -/
theorem plan1_step_closureProjections_checked
    (m pm4 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (checked : CheckedAt m pm4 .closureProjections)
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
    cases op with
    | closureProj fNm arity fixed idx res =>
        have hNmSome := hOp.2
        unfold ResidentRuntime.supportsClosureProjection at hNmSome
        have hOff : Concrete.headerBytes + Concrete.captureSlotBytes * idx < UInt32.size := by
          rcases checked with core | no
          · exact (core.1 _ (Array.mem_toList_iff.mp hInM)).2
          exact FirstFailure.projectionBound no (Array.mem_toList_iff.mp hOp.1) hOp.2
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

theorem plan1_step_closureProjections
    (m pm4 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt4 : Plan1State m pm4 4) :
    ∃ pm5,
      rlApplyStep false .closureProjections pm4 = .ok pm5 ∧
      Plan1State m pm5 5 :=
  plan1_step_closureProjections_checked m pm4 hVal hNoExt hSrcZero (.inl hCore) hSt4

end Fir.Compiler.LinkCoverageGeneral
