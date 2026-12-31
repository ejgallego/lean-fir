import Fir.Compiler.LinkCoverage.Batch2.Operations

/-! The linking step for boxed floats. -/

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

theorem plan2_step_float
    (pm3 : Fir.Wasm.Module) (skeletons3 preHelpers : Array Function)
    (opsAll : Array RuntimeOp)
    (hRtNdAll : opsAll.toList.Nodup)
    (hFns : pm3.functions = skeletons3 ++ #[{
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := opsAll.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm | none => .runtime p.1)] }] ++ preHelpers)
    (hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [])
    (hPreNR : ∀ f ∈ preHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x)
    (hRtEq : pm3.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome))
    (hImps : pm3.imports = pm3.runtimeOperations.mapIdx runtimeImport)
    (hMem : pm3.memory = some ResidentRuntime.residentMemory)
    (hFamFns : ∀ f ∈ pm3.functions.toList, coreFamilyOfName f.name ≤ 17)
    (hFamExps : ∀ e ∈ pm3.exports.toList, coreFamilyOfName e ≤ 17)
    (hHasAlloc : pm3.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hNoSproj : ∀ op ∈ pm3.runtimeOperations.toList, ∀ w o k, op ≠ .scalarProj w o k) :
    let probe4 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := opsAll.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm
          | none => match rfRuntimeName? p.1 with
            | some nm => .declaration nm | none => .runtime p.1)] }
    ∃ (pm4 : Fir.Wasm.Module) (fltFns : Array Function),
      rlApplyStep false .floatAvailable pm3 = .ok pm4 ∧
      pm4.functions = skeletons3 ++ #[probe4] ++ preHelpers ++ fltFns ∧
      pm4.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) ∧
      pm4.imports = pm4.runtimeOperations.mapIdx runtimeImport ∧
      pm4.memory = some ResidentRuntime.residentMemory ∧
      pm4.globals = pm3.globals ∧
      pm4.initializers = pm3.initializers ∧
      pm4.closureDispatch = pm3.closureDispatch ∧
      pm4.closureDescriptors = pm3.closureDescriptors ∧
      pm4.dataSegments = pm3.dataSegments ∧
      pm4.exports = fltFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm3.exports ∧
      (∀ e ∈ pm3.exports.toList, e ∈ pm4.exports.toList) ∧
      (∀ e ∈ pm4.exports.toList, coreFamilyOfName e ≤ 18) ∧
      (fltFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ fltFns.toList, ∃ op ∈ pm3.runtimeOperations.toList,
        rfRuntimeName? op = some f.name ∧ rfRuntimeFn op = .ok f ∧ coreFamilyOfName f.name = 18 ∧
        (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs pm3.cacheGlobalCount f.body) ∧
      (∀ op ∈ pm3.runtimeOperations.toList, ∀ nm, rfRuntimeName? op = some nm →
        ∃ f ∈ fltFns.toList, f.name = nm ∧ f.signature = op.signature) := by
  intro probe4
  let fltOps := pm3.runtimeOperations.filter (fun op => (rfRuntimeName? op).isSome)
  have hRtNd3 : pm3.runtimeOperations.toList.Nodup := by
    rw [hRtEq, Array.toList_filter]; exact hRtNdAll.filter _
  have hFltOpsNd : fltOps.toList.Nodup := by
    rw [Array.toList_filter]; exact hRtNd3.filter _
  -- Fold `rfInternalizeRuntimeOne` over `fltOps.toList`
  let tgtAt (done : List RuntimeOp) (op : RuntimeOp) : CallTarget :=
    match rsbRuntimeName? op with
    | some nm => .declaration nm
    | none =>
      if op ∈ done then
        match rfRuntimeName? op with | some nm => .declaration nm | none => .runtime op
      else .runtime op
  let probeAt (done : List RuntimeOp) : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := opsAll.toList.zipIdx.map fun p => .block (rlRewriteProbeLabel p.2) [.call (tgtAt done p.1)] }
  have hFold : ∀ (rem done : List RuntimeOp) (cur : Fir.Wasm.Module) (accFns : Array Function),
      rem.Nodup →
      (∀ op ∈ rem, op ∉ done) →
      (∀ op ∈ rem, op ∈ pm3.runtimeOperations.toList ∧ (rfRuntimeName? op).isSome = true) →
      (∀ op ∈ done, op ∈ pm3.runtimeOperations.toList ∧ (rfRuntimeName? op).isSome = true) →
      cur.functions = skeletons3 ++ #[probeAt done] ++ preHelpers ++ accFns →
      cur.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(op ∈ done)) →
      cur.imports = cur.runtimeOperations.mapIdx runtimeImport →
      cur.memory = some ResidentRuntime.residentMemory →
      cur.globals = pm3.globals →
      cur.initializers = pm3.initializers →
      cur.closureDispatch = pm3.closureDispatch →
      cur.closureDescriptors = pm3.closureDescriptors →
      cur.dataSegments = pm3.dataSegments →
      cur.exports = accFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm3.exports →
      (∀ e ∈ pm3.exports.toList, e ∈ cur.exports.toList) →
      (∀ e ∈ cur.exports.toList, coreFamilyOfName e ≤ 18) →
      (∀ f ∈ accFns.toList, ∃ op ∈ done, rfRuntimeName? op = some f.name ∧ rfRuntimeFn op = .ok f ∧
        coreFamilyOfName f.name = 18 ∧ (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs pm3.cacheGlobalCount f.body) →
      (∀ e ∈ cur.exports.toList, coreFamilyOfName e = 18 → ∃ op ∈ done, rfRuntimeName? op = some e) →
      (accFns.map (·.name)).toList.Nodup →
      (∀ op ∈ done, ∀ nm, rfRuntimeName? op = some nm → ∃ f ∈ accFns.toList, f.name = nm ∧ f.signature = op.signature) →
      ∃ (out : Fir.Wasm.Module) (outFns : Array Function),
        rem.foldlM rfInternalizeRuntimeOne cur = .ok out ∧
        out.functions = skeletons3 ++ #[probeAt (done ++ rem)] ++ preHelpers ++ outFns ∧
        out.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(op ∈ done ++ rem)) ∧
        out.imports = out.runtimeOperations.mapIdx runtimeImport ∧
        out.memory = some ResidentRuntime.residentMemory ∧
        out.globals = pm3.globals ∧
        out.initializers = pm3.initializers ∧
        out.closureDispatch = pm3.closureDispatch ∧
        out.closureDescriptors = pm3.closureDescriptors ∧
        out.dataSegments = pm3.dataSegments ∧
        out.exports = outFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm3.exports ∧
        (∀ e ∈ pm3.exports.toList, e ∈ out.exports.toList) ∧
        (∀ e ∈ out.exports.toList, coreFamilyOfName e ≤ 18) ∧
        (outFns.map (·.name)).toList.Nodup ∧
        (∀ f ∈ outFns.toList, ∃ op ∈ done ++ rem, rfRuntimeName? op = some f.name ∧ rfRuntimeFn op = .ok f ∧
          coreFamilyOfName f.name = 18 ∧ (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs pm3.cacheGlobalCount f.body) ∧
        (∀ op ∈ done ++ rem, ∀ nm, rfRuntimeName? op = some nm → ∃ f ∈ outFns.toList, f.name = nm ∧ f.signature = op.signature) := by
    intro rem; induction rem with
    | nil =>
        intro done cur accFns _ _ _ _ hCF hCR hCI hCM hCG hCIn hCCD hCCDe hCDS hCExpEq hCE hCE18 hAcc _ hAccNd hDoneHas
        simp only [List.append_nil, List.foldlM_nil, pure, Except.pure]
        exact ⟨cur, accFns, rfl, hCF, hCR, hCI, hCM, hCG, hCIn, hCCD, hCCDe, hCDS, hCExpEq, hCE, hCE18, hAccNd, hAcc, hDoneHas⟩
    | cons op tl ih =>
        intro done cur accFns hRemNd hDisj hRemSpec hDoneSpec hCF hCR hCI hCM hCG hCIn hCCD hCCDe hCDS hCExpEq hCE hCE18 hAcc hExp18 hAccNd hDoneHas
        rw [List.nodup_cons] at hRemNd
        have hOpSpec := hRemSpec op List.mem_cons_self
        have hOpNS := hNoSproj op hOpSpec.1
        cases hNm : rfRuntimeName? op with
        | none => rw [hNm] at hOpSpec; cases hOpSpec.2
        | some nm =>
            obtain ⟨hFam18, fn, hFnOk, hFnNm, hFnSig, hFnNR, hFnNC⟩ :=
              rfRuntimeName?_facts pm3.cacheGlobalCount op nm hOpNS hNm
            have hNotImp : cur.imports.any (·.declaration? == some nm) = false := by
              cases hA : cur.imports.any (·.declaration? == some nm) with
              | false => rfl
              | true =>
                  obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
                  rw [hCI] at hi; simp only [hCI, Array.getElem_mapIdx, runtimeImport, Import.declaration?] at hEq; cases hEq
            have hNotFn : cur.functions.any (·.name == nm) = false := by
              cases hA : cur.functions.any (·.name == nm) with
              | false => rfl
              | true =>
                  obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
                  have hMem : cur.functions[i] ∈ (skeletons3 ++ #[probeAt done] ++ preHelpers ++ accFns).toList := by
                    rw [← hCF]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
                  simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hMem
                  have hNmEq := beq_iff_eq.mp hEq
                  rcases hMem with ((hSk | hPr) | hPre) | hAccIn
                  · have hIn3 : cur.functions[i] ∈ pm3.functions.toList := by
                      rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl hSk)
                    have h17 := hFamFns _ hIn3; rw [hNmEq, hFam18] at h17; omega
                  · have hNmP : cur.functions[i].name = rlRewriteProbeName := by rw [hPr]
                    have : coreFamilyOfName rlRewriteProbeName = 0 := by decide +kernel
                    rw [hNmEq] at hNmP; rw [← hNmP, hFam18] at this; omega
                  · have hIn3 : cur.functions[i] ∈ pm3.functions.toList := by
                      rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inr hPre
                    have h17 := hFamFns _ hIn3; rw [hNmEq, hFam18] at h17; omega
                  · obtain ⟨op', hOp'Done, hOp'Nm, _⟩ := hAcc _ hAccIn
                    rw [hNmEq] at hOp'Nm
                    have hEqOp := rfRuntimeName?_inj op op' nm hOpNS (hNoSproj op' (hDoneSpec op' hOp'Done).1) hNm hOp'Nm
                    exact False.elim (hDisj op List.mem_cons_self (hEqOp ▸ hOp'Done))
            have hNotExp : cur.exports.contains nm = false := by
              cases hC : cur.exports.contains nm with
              | false => rfl
              | true =>
                  obtain ⟨op', hOp'Done, hOp'Nm⟩ := hExp18 nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC)) hFam18
                  have hEqOp := rfRuntimeName?_inj op op' nm hOpNS (hNoSproj op' (hDoneSpec op' hOp'Done).1) hNm hOp'Nm
                  exact False.elim (hDisj op List.mem_cons_self (hEqOp ▸ hOp'Done))
            have hMapNoRt : ∀ (f : Function), (∀ x ∈ f.body, NoRuntimeOpInstr x) → rfRewriteRuntimeFn op nm f = f := by
              intro f hNR; unfold rfRewriteRuntimeFn
              have hB : f.body.map (rfRewriteRuntimeInstr op nm) = f.body :=
                noRuntimeOp_map_runtimeCallMap_id _ _ (instruction_mapCalls_isRuntimeCallMap _) f.body hNR
              cases f; simp [hB]
            have hRewCurFns : (cur.functions.map (rfRewriteRuntimeFn op nm)).push fn =
                skeletons3 ++ #[probeAt (done ++ [op])] ++ preHelpers ++ accFns.push fn := by
              rw [hCF]
              simp only [Array.map_append, Array.push_append]
              have hSkId : skeletons3.map (rfRewriteRuntimeFn op nm) = skeletons3 := by
                apply Array.ext (by simp); intro i _ _
                simp only [Array.getElem_map]
                exact hMapNoRt _ fun x hx => by rw [hSkelEmpty _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))] at hx; cases hx
              have hPreId : preHelpers.map (rfRewriteRuntimeFn op nm) = preHelpers := by
                apply Array.ext (by simp); intro i _ _
                simp only [Array.getElem_map]
                exact hMapNoRt _ (hPreNR _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))
              have hAccId : accFns.map (rfRewriteRuntimeFn op nm) = accFns := by
                apply Array.ext (by simp); intro i _ _
                simp only [Array.getElem_map]
                obtain ⟨_, _, _, _, _, hNR, _⟩ := hAcc _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))
                exact hMapNoRt _ hNR
              have hPrEq : (#[probeAt done]).map (rfRewriteRuntimeFn op nm) = #[probeAt (done ++ [op])] := by
                apply Array.ext (by simp); intro i h1 h2
                have hi : i = 0 := by simp at h1; omega
                subst hi; simp only [Array.getElem_map, List.getElem_toArray, List.getElem_cons_zero]
                unfold rfRewriteRuntimeFn probeAt
                congr 1; rw [List.map_map]
                apply List.map_congr_left
                intro p _
                simp only [Function.comp_def, rfRewriteRuntimeInstr, Instruction.mapCalls, List.map_cons, List.map_nil]
                unfold tgtAt
                cases hRsb : rsbRuntimeName? p.1 with
                | some _ => simp [Instruction.mapCalls]
                | none =>
                    by_cases hInD : p.1 ∈ done
                    · have hInDA : p.1 ∈ done ++ [op] := List.mem_append_left _ hInD
                      simp only [hInD, hInDA, ↓reduceIte]
                      cases hRf : rfRuntimeName? p.1 with
                      | some _ => simp [Instruction.mapCalls]
                      | none =>
                          have hNe : (p.1 == op) = false := beq_false_of_ne fun hEq => hDisj op List.mem_cons_self (hEq ▸ hInD)
                          simp [Instruction.mapCalls, hNe]
                    · by_cases hEqOp : p.1 = op
                      · subst hEqOp
                        simp [Instruction.mapCalls, hInD, List.mem_append, hNm]
                      · have hNotDA : p.1 ∉ done ++ [op] := by simp [List.mem_append, hInD, hEqOp]
                        have hBeqF : (p.1 == op) = false := beq_false_of_ne hEqOp
                        simp [Instruction.mapCalls, hInD, hNotDA, hBeqF]
              rw [hSkId, hPreId, hAccId, hPrEq]
            let newItems : List (CallTarget × Nat) :=
              opsAll.toList.zipIdx.map fun p => (tgtAt (done ++ [op]) p.1, p.2)
            have hFiltNew : (newItems.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
                (opsAll.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op]))).toList := by
              rw [Array.toList_filter]
              have go : ∀ (xs : List RuntimeOp) (off : Nat),
                  ((xs.zipIdx off).map fun p => (tgtAt (done ++ [op]) p.1, p.2)).filterMap
                    (fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
                  xs.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op])) := by
                intro xs; induction xs with
                | nil => intro _; rfl
                | cons a as ihA =>
                    intro off
                    simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, List.filterMap_cons]
                    have hTgt : tgtAt (done ++ [op]) a = match rsbRuntimeName? a with
                      | some nm => .declaration nm
                      | none => if a ∈ done ++ [op] then match rfRuntimeName? a with | some nm => .declaration nm | none => .runtime a else .runtime a := rfl
                    rw [hTgt]
                    cases hR : rsbRuntimeName? a with
                    | some _ =>
                        simp only [Option.isSome_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ihA (off + 1)]
                    | none =>
                        by_cases hIn : a ∈ done ++ [op]
                        · have hRfS : (rfRuntimeName? a).isSome = true := by
                            rw [List.mem_append, List.mem_singleton] at hIn
                            rcases hIn with hD | rfl
                            · exact (hDoneSpec a hD).2
                            · rw [hNm]; rfl
                          cases hRf : rfRuntimeName? a with
                          | none => rw [hRf] at hRfS; cases hRfS
                          | some _ =>
                              simp only [hIn, ↓reduceIte, Option.isSome_none, Bool.not_false, Bool.true_and, decide_true, Bool.not_true, Bool.false_eq_true, ihA (off + 1)]
                        · simp only [hIn, ↓reduceIte, Option.isSome_none, Bool.not_false, Bool.true_and, decide_false, Bool.not_false, ihA (off + 1)]
              exact go opsAll.toList 0
            have hColNew : collectRuntimeOps (skeletons3 ++ #[probeAt (done ++ [op])] ++ preHelpers ++ accFns.push fn) =
                opsAll.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op])) := by
              have hPr : probeAt (done ++ [op]) = {
                  name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
                  body := newItems.map (fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) } := by
                simp only [probeAt, newItems, List.map_map]; rfl
              rw [Array.append_assoc (xs := skeletons3 ++ #[probeAt (done ++ [op])]) (ys := preHelpers) (zs := accFns.push fn)]
              rw [hPr, collectRuntimeOps_of_probe_and_noRt skeletons3 (preHelpers ++ accFns.push fn) _ rlRewriteProbeName hSkelEmpty (fun f hf => by
                simp only [Array.toList_append, Array.toList_push, List.mem_append, List.mem_singleton] at hf
                rcases hf with hP | (hA | rfl)
                · exact hPreNR f hP
                · obtain ⟨_, _, _, _, _, hNR, _⟩ := hAcc f hA; exact hNR
                · exact hFnNR)]
              rw [collectRuntimeOps_probe_blocks rlRewriteProbeName newItems (by
                refine (congrArg List.Nodup hFiltNew).mpr ?_
                rw [Array.toList_filter]; exact hRtNdAll.filter _)]
              refine (congrArg List.toArray hFiltNew).trans ?_
              rw [Array.toArray_toList]
            have hExtEmpty : cur.imports.filter (·.operation?.isNone) = #[] := by
              rw [Array.filter_eq_empty_iff]; intro imp himp
              rw [hCI] at himp; obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
              rw [← hAt]; simp [runtimeImport, Import.operation?]
            let next : Fir.Wasm.Module := {
              cur with
              functions := skeletons3 ++ #[probeAt (done ++ [op])] ++ preHelpers ++ accFns.push fn
              runtimeOperations := opsAll.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op]))
              imports := (opsAll.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op]))).mapIdx runtimeImport
              exports := Fir.Wasm.addUnique cur.exports nm }
            have hOneOk : rfInternalizeRuntimeOne cur op = .ok next := by
              unfold rfInternalizeRuntimeOne
              simp only [hNm, hNotImp, hNotFn, hNotExp, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                hFnOk, hRewCurFns, hColNew, hExtEmpty, Array.append_empty,
                Bind.bind, Except.bind, pure, Except.pure, next]
            rw [List.foldlM_cons, hOneOk]
            simp only [Bind.bind, Except.bind]
            have hNextRes := ih (done ++ [op]) next (accFns.push fn) hRemNd.2
              (fun x hx hIn => by
                rw [List.mem_append, List.mem_singleton] at hIn
                rcases hIn with hD | rfl
                · exact hDisj x (List.mem_cons_of_mem _ hx) hD
                · exact hRemNd.1 hx)
              (fun x hx => hRemSpec x (List.mem_cons_of_mem _ hx))
              (fun x hx => by
                rw [List.mem_append, List.mem_singleton] at hx
                rcases hx with hD | rfl
                · exact hDoneSpec x hD
                · exact hOpSpec)
              rfl rfl rfl hCM hCG hCIn hCCD hCCDe hCDS
              (by dsimp only [next]; rw [Array.foldl_push, hFnNm, ← hCExpEq])
              (fun e he => by
                have hInC := hCE e he
                dsimp only [next]; unfold Fir.Wasm.addUnique; split
                · exact hInC
                · rw [Array.toList_push, List.mem_append]; exact Or.inl hInC)
              (fun e he => by
                dsimp only [next] at he; unfold Fir.Wasm.addUnique at he
                split at he
                · exact hCE18 e he
                · rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
                  rcases he with he | rfl
                  · exact hCE18 e he
                  · omega)
              (fun f hf => by
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
                rcases hf with hf | rfl
                · obtain ⟨o', ho', hRest⟩ := hAcc f hf
                  exact ⟨o', List.mem_append_left _ ho', hRest⟩
                · exact ⟨op, List.mem_append_right _ List.mem_cons_self, hFnNm.symm ▸ hNm, hFnOk, hFnNm.symm ▸ hFam18, hFnNR, hFnNC⟩)
              (fun e he h18 => by
                dsimp only [next] at he; unfold Fir.Wasm.addUnique at he
                split at he
                · obtain ⟨o', ho', hO'⟩ := hExp18 e he h18
                  exact ⟨o', List.mem_append_left _ ho', hO'⟩
                · rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
                  rcases he with he | rfl
                  · obtain ⟨o', ho', hO'⟩ := hExp18 e he h18
                    exact ⟨o', List.mem_append_left _ ho', hO'⟩
                  · exact ⟨op, List.mem_append_right _ List.mem_cons_self, hNm⟩)
              (by
                rw [Array.map_push, Array.toList_push, List.nodup_append]
                refine ⟨hAccNd, by simp, fun x hx y hy hEq => ?_⟩
                simp only [List.mem_singleton] at hy; subst hy
                rw [Array.toList_map] at hx
                obtain ⟨f, hf, hFNm⟩ := List.mem_map.mp hx
                obtain ⟨o', ho', hO'Nm, _⟩ := hAcc f hf
                rw [hFNm, hEq, hFnNm] at hO'Nm
                have hOpEq := rfRuntimeName?_inj op o' nm hOpNS (hNoSproj o' (hDoneSpec o' ho').1) hNm hO'Nm
                exact hDisj op List.mem_cons_self (hOpEq ▸ ho'))
              (fun x hx nm' hNm' => by
                rw [List.mem_append, List.mem_singleton] at hx
                rcases hx with hD | rfl
                · obtain ⟨f, hf, hF1, hF2⟩ := hDoneHas x hD nm' hNm'
                  exact ⟨f, by rw [Array.toList_push, List.mem_append]; exact Or.inl hf, hF1, hF2⟩
                · have hEqNm : nm = nm' := Option.some.inj (hNm.symm.trans hNm')
                  exact ⟨fn, by rw [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr rfl,
                    hFnNm.trans hEqNm, hFnSig⟩)
            have hDoneEq : done ++ [op] ++ tl = done ++ op :: tl := by simp [List.append_assoc]
            rw [hDoneEq] at hNextRes; exact hNextRes
  obtain ⟨pm4, fltFns, hFoldOk, hFns4, hRt4, hImp4, hMem4, hG4, hIn4, hCD4, hCDe4, hDS4, hExpEq4, hExpSub4, hExp18_4, hFltNd, hFltSpec, hFltHas⟩ :=
    hFold fltOps.toList [] pm3 #[] hFltOpsNd (fun _ _ h => by cases h)
      (fun op hop => by simpa [fltOps, Array.toList_filter] using hop)
      (fun _ h => by cases h)
      (by simp [hFns, probeAt, tgtAt])
      (by simpa [hRtEq]) hImps hMem rfl rfl rfl rfl rfl rfl
      (fun _ h => h) (fun e he => Nat.le_succ_of_le (hFamExps e he))
      (fun _ h => by cases h) (fun e he h18 => by have := hFamExps e he; omega)
      (by simp) (fun _ h => by cases h)
  have hProbe4Eq : probeAt ([] ++ fltOps.toList) = probe4 := by
    simp only [probeAt, probe4, List.nil_append]
    congr 1; apply List.map_congr_left
    intro p hp
    have hInAll : p.1 ∈ opsAll.toList := mem_fst_of_mem_zipIdx hp
    simp only [tgtAt]
    cases hRsb : rsbRuntimeName? p.1 with
    | some _ => rfl
    | none =>
        cases hRf : rfRuntimeName? p.1 with
        | none => split <;> simp
        | some nm =>
            have hInFlt : p.1 ∈ fltOps.toList := by
              simp only [fltOps, hRtEq, Array.toList_filter, List.mem_filter]
              exact ⟨⟨hInAll, by simp [hRsb]⟩, by simp [hRf]⟩
            simp [hInFlt, hRf]
  have hRt4Eq : opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(op ∈ [] ++ fltOps.toList)) =
      opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) := by
    apply Array.ext'; rw [Array.toList_filter, Array.toList_filter]
    have hPredEq : (fun op => !(rsbRuntimeName? op).isSome && !decide (op ∈ [] ++ List.filter (fun op => (rfRuntimeName? op).isSome) pm3.runtimeOperations.toList)) =
        (fun op => !(rsbRuntimeName? op).isSome && !decide (op ∈ fltOps.toList)) := by
      funext op; simp [fltOps, Array.toList_filter]
    rw [hPredEq]
    have go : ∀ (xs : List RuntimeOp), (∀ x ∈ xs, x ∈ opsAll.toList) →
        xs.filter (fun op => !(rsbRuntimeName? op).isSome && !(decide (op ∈ fltOps.toList))) =
        xs.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a tl ih =>
          intro hSub
          simp only [List.filter_cons]
          have hPred : (!(rsbRuntimeName? a).isSome && !(decide (a ∈ fltOps.toList))) =
              (!(rsbRuntimeName? a).isSome && !(rfRuntimeName? a).isSome) := by
            cases hRsb : rsbRuntimeName? a with
            | some _ => simp
            | none =>
                have hMemF : (a ∈ fltOps.toList) ↔ (rfRuntimeName? a).isSome = true := by
                  simp only [fltOps, hRtEq, Array.toList_filter, List.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨⟨hSub a List.mem_cons_self, by simp [hRsb]⟩, h⟩⟩
                cases hRf : (rfRuntimeName? a).isSome with
                | true => simp [hMemF.mpr hRf]
                | false =>
                    have hNot : a ∉ fltOps.toList := fun h => by rw [hMemF.mp h] at hRf; cases hRf
                    simp [hNot]
          rw [hPred, ih fun x hx => hSub x (List.mem_cons_of_mem _ hx)]
    have hGo := go opsAll.toList (fun _ h => h)
    simpa [fltOps, Array.toList_filter] using hGo
  -- Now prove `rlApplyStep false .floatAvailable pm3 = .ok pm4`
  have hStep4 : rlApplyStep false .floatAvailable pm3 = .ok pm4 := by
    unfold rlApplyStep rlTransform ResidentFloat.internalizeAvailable
    have hImpNoDecl3 : ∀ imp ∈ pm3.imports.toList, imp.declaration? = none := by
      intro imp himp; rw [hImps] at himp
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
      rw [← hAt]; simp [runtimeImport, Import.declaration?]
    have hPresEmpty : ResidentFloat.externalDeclarations.filter (fun d => pm3.imports.any (·.declaration? == some d)) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro d _
      cases hA : pm3.imports.any (·.declaration? == some d) with
      | false => simp
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          rw [hImpNoDecl3 pm3.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))] at hEq; cases hEq
    have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
    have hIntRt : rfInternalizeRuntime pm3 = .ok pm4 := by
      unfold rfInternalizeRuntime; rw [← Array.foldlM_toList]; exact hFoldOk
    have hMapExtId : (pm4.functions.map fun f => { f with body := f.body.map (rfRewriteExtInstr #[]) }) = pm4.functions := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      have hB : pm4.functions[i].body.map (rfRewriteExtInstr #[]) = pm4.functions[i].body := by
        unfold rfRewriteExtInstr
        have hF : ∀ (xs : List Instruction),
            xs.map (Instruction.mapCalls (fun n => if (#[] : Array Name).contains n then ResidentFloat.externalName n else n) (fun _ => none)) = xs := by
          intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
          | _ sz ih =>
              subst hSz; cases xs with
              | nil => rfl
              | cons hd tl =>
                  rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl]; congr 1
                  cases hd with
                  | call t => cases t <;> simp [Instruction.mapCalls]
                  | block _ b | loop _ b => simp only [Instruction.mapCalls]; congr 1; exact ih (sizeOf b) (by simp +arith) b rfl
                  | ifElse t e =>
                      simp only [Instruction.mapCalls]; congr 1
                      · exact ih (sizeOf t) (by simp +arith) t rfl
                      · exact ih (sizeOf e) (by simp +arith) e rfl
                  | _ => simp [Instruction.mapCalls]
        exact hF _
      rw [hB]
    have hSelEmpty : ∀ (p : Function → Bool), (∀ f, p f = false) → ResidentFloat.externalFunctions.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun f _ => by simp [hp f]
    have hImpKeep4 : ∀ (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → pm4.imports.filter p = pm4.imports :=
      fun p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
    have hCol4 : collectRuntimeOps pm4.functions = pm4.runtimeOperations := by
      rw [hFns4, hRt4, hProbe4Eq, hRt4Eq]
      let p4Items : List (CallTarget × Nat) :=
        opsAll.toList.zipIdx.map fun p => (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm
          | none => match rfRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1, p.2)
      have hFilt4 : (p4Items.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
          (opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome)).toList := by
        rw [Array.toList_filter]
        have go : ∀ (xs : List RuntimeOp) (off : Nat),
            ((xs.zipIdx off).map fun p => (match rsbRuntimeName? p.1 with
              | some nm => CallTarget.declaration nm
              | none => match rfRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1, p.2)).filterMap
              (fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
            xs.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro off; simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, List.filterMap]
              cases rsbRuntimeName? a with
              | some _ => simp [ih (off + 1)]
              | none =>
                  cases rfRuntimeName? a with
                  | some _ => simp [ih (off + 1)]
                  | none => simp [ih (off + 1)]
        exact go opsAll.toList 0
      rw [Array.append_assoc (xs := skeletons3 ++ #[probe4]) (ys := preHelpers) (zs := fltFns)]
      have hP4 : probe4 = {
          name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
          body := p4Items.map (fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) } := by
        simp only [probe4, p4Items, List.map_map]; rfl
      rw [hP4, collectRuntimeOps_of_probe_and_noRt skeletons3 (preHelpers ++ fltFns) _ rlRewriteProbeName hSkelEmpty (fun f hf => by
        simp only [Array.toList_append, List.mem_append] at hf
        rcases hf with hP | hF
        · exact hPreNR f hP
        · obtain ⟨_, _, _, _, _, hNR, _⟩ := hFltSpec f hF; exact hNR)]
      rw [collectRuntimeOps_probe_blocks rlRewriteProbeName p4Items (by
        refine (congrArg List.Nodup hFilt4).mpr ?_
        rw [Array.toList_filter]; exact hRtNdAll.filter _)]
      refine (congrArg List.toArray hFilt4).trans ?_
      rw [Array.toArray_toList]
    have hForInEmpty : ∀ {α : Type} (f : α → PUnit → Except ResidentFloat.LinkError (ForInStep PUnit)),
        ForIn.forIn (m := Except ResidentFloat.LinkError) (#[] : Array α) PUnit.unit f = .ok PUnit.unit := fun f => by
      rw [← Array.forIn_toList]; rfl
    by_cases hHasRt : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = true
    · simp only [Bool.false_eq_true, ↓reduceIte, hPresEmpty, Array.isEmpty, Array.size_empty,
        beq_self_eq_true, hHasRt, Bool.not_true, Bool.and_false, hHasAlloc, hMem, hMemBeq,
        Array.contains_empty, hForInEmpty, hIntRt, Array.map_empty, hMapExtId,
        Array.foldl_empty, hCol4,
        Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
      cases pm3.runtimeOperations.contains (.box .float .object) <;> (
        simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, Bool.not_true,
          Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
        rw [hForInEmpty]
        simp only [Bind.bind, Except.bind, pure, Except.pure, hIntRt, Array.map_empty,
          hForInEmpty, hMapExtId, Array.foldl_empty, hCol4, Except.mapError]
        rw [hSelEmpty _ (fun _ => rfl), Array.append_empty, hImpKeep4 _ (fun imp => by cases imp.declaration? <;> rfl), hCol4]
        simp [Array.foldl_empty])
    · have hHasRtF : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = false := Bool.eq_false_iff.mpr hHasRt
      have hFltEmpty : fltOps = #[] := by
        rw [Array.filter_eq_empty_iff]; intro op hop
        cases hR : (rfRuntimeName? op).isSome with
        | false => simp
        | true =>
            obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hop
            have hA : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = true :=
              Array.any_eq_true.mpr ⟨i, hi, hAt ▸ hR⟩
            rw [hA] at hHasRtF; cases hHasRtF
      have hPm4Eq3 : pm4 = pm3 := by
        rw [hFltEmpty] at hFoldOk; simp [List.foldlM_nil, pure, Except.pure] at hFoldOk; exact hFoldOk.symm
      simp only [Bool.false_eq_true, ↓reduceIte, hPresEmpty, Array.isEmpty, Array.size_empty,
        beq_self_eq_true, hHasRtF, Bool.not_false, Bool.and_true, decide_true,
        Bind.bind, Except.bind, pure, Except.pure, Except.mapError, hPm4Eq3]
  refine ⟨pm4, fltFns, hStep4, hProbe4Eq ▸ hFns4, hRt4Eq ▸ hRt4, hImp4, hMem4, hG4, hIn4, hCD4, hCDe4, hDS4, hExpEq4,
    hExpSub4, hExp18_4, hFltNd, ?_, ?_⟩
  · intro f hf
    obtain ⟨op, hop, hRest⟩ := hFltSpec f hf
    rw [List.nil_append] at hop
    have hIn3 : op ∈ pm3.runtimeOperations.toList := by
      simp only [fltOps, Array.toList_filter, List.mem_filter] at hop; exact hop.1
    exact ⟨op, hIn3, hRest⟩
  · intro op hop nm hNm
    have hInF : op ∈ [] ++ fltOps.toList := by
      simp only [List.nil_append, fltOps, Array.toList_filter, List.mem_filter]
      exact ⟨hop, by rw [hNm]; rfl⟩
    exact hFltHas op hInF nm hNm

end Fir.Compiler.LinkCoverageGeneral
