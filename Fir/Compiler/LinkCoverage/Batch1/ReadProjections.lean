import Fir.Compiler.LinkCoverage.Batch1.Eligible
import Fir.Compiler.LinkCoverage.Batch1.Internalize
import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! The linking step for constructor field reads. -/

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

/-- Stage 2 → 3: `.readProjections`. -/
theorem plan1_step_readProjections_checked
    (m pm2 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (eligible : Eligible m)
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
    have hC := eligible op (Array.mem_toList_iff.mp hInM)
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

theorem plan1_step_readProjections
    (m pm2 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt2 : Plan1State m pm2 2) :
    ∃ pm3,
      rlApplyStep false .readProjections pm2 = .ok pm3 ∧
      Plan1State m pm3 3 :=
  plan1_step_readProjections_checked m pm2 hVal hNoExt hSrcZero hCore.eligible hSt2

end Fir.Compiler.LinkCoverageGeneral
