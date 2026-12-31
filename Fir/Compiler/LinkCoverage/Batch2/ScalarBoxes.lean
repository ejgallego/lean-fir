import Fir.Compiler.LinkCoverage.Batch2.Operations

/-! The linking step for boxed scalars. -/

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

def rsbBOp : rsbBinding → RuntimeOp | rsbBindingMk op _ _ => op
def rsbBNm : rsbBinding → Name | rsbBindingMk _ nm _ => nm
def rsbBFn : rsbBinding → Function | rsbBindingMk _ _ fn => fn

theorem plan2_step_scalarBox
    (m3 : Fir.Wasm.Module)
    (hMem : m3.memory = some ResidentRuntime.residentMemory)
    (hImps : m3.imports = m3.runtimeOperations.mapIdx runtimeImport)
    (hRtNd : m3.runtimeOperations.toList.Nodup)
    (hFamFns : ∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14)
    (hFamExps : ∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14) :
    let skeletons3 := m3.functions.map fun f => { f with body := [] }
    let probe0 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := m3.runtimeOperations.toList.zipIdx.map fun p => .block (rlRewriteProbeLabel p.2) [.call (.runtime p.1)] }
    let pm0 : Fir.Wasm.Module := { m3 with functions := skeletons3.push probe0 }
    let probe1 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := m3.runtimeOperations.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm | none => .runtime p.1)] }
    ∃ (pm1 : Fir.Wasm.Module) (sbFns : Array Function),
      rlApplyStep false .scalarBoxesAvailable pm0 = .ok pm1 ∧
      pm1.functions = skeletons3 ++ #[probe1] ++ sbFns ∧
      pm1.runtimeOperations = m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome) ∧
      pm1.imports = pm1.runtimeOperations.mapIdx runtimeImport ∧
      pm1.memory = some ResidentRuntime.residentMemory ∧
      pm1.globals = m3.globals ∧
      pm1.initializers = m3.initializers ∧
      pm1.closureDispatch = m3.closureDispatch ∧
      pm1.closureDescriptors = m3.closureDescriptors ∧
      pm1.dataSegments = m3.dataSegments ∧
      pm1.exports = sbFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) m3.exports ∧
      (∀ e ∈ m3.exports.toList, e ∈ pm1.exports.toList) ∧
      (∀ e ∈ pm1.exports.toList, coreFamilyOfName e ≤ 15) ∧
      (sbFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ sbFns.toList, ∃ op ∈ m3.runtimeOperations.toList,
        rsbRuntimeName? op = some f.name ∧ rsbRuntimeFn op = .ok f ∧ coreFamilyOfName f.name = 15) ∧
      (∀ op ∈ m3.runtimeOperations.toList, ∀ nm, rsbRuntimeName? op = some nm →
        ∃ f ∈ sbFns.toList, f.name = nm ∧ f.signature = op.signature) := by
  intro skeletons3 probe0 pm0 probe1
  have hNoExt : ∀ imp ∈ m3.imports.toList, imp.declaration? = none := by
    intro imp himp
    rw [hImps] at himp
    obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
    rw [← hAt]; simp [runtimeImport, Import.declaration?]
  have hImpAnyFalse : ∀ nm, m3.imports.any (·.declaration? == some nm) = false := fun nm => by
    cases hA : m3.imports.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        rw [hNoExt m3.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))] at hEq; cases hEq
  let sbOps := m3.runtimeOperations.filter (fun op => (rsbRuntimeName? op).isSome)
  have hSbOpsNd : sbOps.toList.Nodup := by
    rw [Array.toList_filter]; exact hRtNd.filter _
  -- Build bindings via `sbOps.mapM`
  let mkBind : RuntimeOp → Except ResidentScalarBox.LinkError rsbBinding := fun op => do
    let some name := rsbRuntimeName? op | throw ResidentScalarBox.LinkError.unsupportedOperation
    if m3.imports.any (·.declaration? == some name) then throw (ResidentScalarBox.LinkError.reservedDeclaration name)
    return rsbBindingMk op name (← rsbRuntimeFn op)
  have hBindOne : ∀ op ∈ sbOps.toList,
      ∃ (b : rsbBinding),
        mkBind op = .ok b ∧
        rsbBOp b = op ∧ rsbRuntimeName? op = some (rsbBNm b) ∧ rsbRuntimeFn op = .ok (rsbBFn b) ∧
        (rsbBFn b).name = rsbBNm b ∧ coreFamilyOfName (rsbBNm b) = 15 ∧ (rsbBFn b).signature = op.signature := by
    intro op hop
    have hMem : op ∈ m3.runtimeOperations.toList ∧ (rsbRuntimeName? op).isSome = true := by
      simpa [sbOps, Array.toList_filter] using hop
    cases hNm : rsbRuntimeName? op with
    | none => rw [hNm] at hMem; cases hMem.2
    | some nm =>
        obtain ⟨hFam, fn, hFnOk, hFnNm, hFnSig⟩ := rsbRuntimeName?_facts op nm hNm
        refine ⟨rsbBindingMk op nm fn, ?_, rfl, rfl, hFnOk, hFnNm, hFam, hFnSig⟩
        simp only [mkBind, hNm, pm0, hImpAnyFalse, Bool.false_eq_true, ↓reduceIte, hFnOk,
          Bind.bind, Except.bind, pure, Except.pure]
  have hMapM : ∀ (xs : List RuntimeOp), (∀ op ∈ xs, op ∈ sbOps.toList) →
      ∃ (bs : List rsbBinding),
        xs.mapM mkBind = .ok bs ∧
        bs.length = xs.length ∧
        ∀ k (hk1 : k < xs.length) (hk2 : k < bs.length),
          rsbBOp bs[k] = xs[k] ∧ rsbRuntimeName? xs[k] = some (rsbBNm bs[k]) ∧
          rsbRuntimeFn xs[k] = .ok (rsbBFn bs[k]) ∧ (rsbBFn bs[k]).name = rsbBNm bs[k] ∧
          coreFamilyOfName (rsbBNm bs[k]) = 15 ∧ (rsbBFn bs[k]).signature = xs[k].signature := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], rfl, rfl, fun k hk => by cases hk⟩
    | cons hd tl ih =>
        intro hSub
        obtain ⟨b, hBOk, hB1, hB2, hB3, hB4, hB5, hB6⟩ := hBindOne hd (hSub hd List.mem_cons_self)
        obtain ⟨bs, hBsOk, hLen, hAt⟩ := ih fun x hx => hSub x (List.mem_cons_of_mem _ hx)
        refine ⟨b :: bs, ?_, by simp [hLen], fun k hk1 hk2 => ?_⟩
        · rw [List.mapM_cons, hBOk, hBsOk]; rfl
        · cases k with
          | zero => exact ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩
          | succ k' => exact hAt k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
  obtain ⟨bsList, hBsListOk, hBsLen, hBsAt⟩ := hMapM sbOps.toList (fun _ h => h)
  have hLenSb : bsList.length = sbOps.size := by simpa using hBsLen
  let bindings : Array rsbBinding := bsList.toArray
  have hLenBind : bindings.size = sbOps.size := by simpa [bindings] using hLenSb
  have hBsOk : sbOps.mapM mkBind = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList, hBsListOk]; rfl
  let sbFns : Array Function := bindings.map rsbBFn
  have hBsNamesNd : (bindings.map rsbBNm).toList.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro a b ha hb hlt hEq
    have ha' : a < sbOps.size := by simpa [bindings, hLenSb] using ha
    have hb' : b < sbOps.size := by simpa [bindings, hLenSb] using hb
    have haL : a < sbOps.toList.length := by simpa using ha'
    have hbL : b < sbOps.toList.length := by simpa using hb'
    have hA := hBsAt a haL (by omega)
    have hB := hBsAt b hbL (by omega)
    have hNmEq : rsbBNm (bsList[a]'(by omega)) = rsbBNm (bsList[b]'(by omega)) := by simpa [bindings] using hEq
    have hOpEq := rsbRuntimeName?_inj sbOps[a] sbOps[b] (rsbBNm (bsList[a]'(by omega))) hA.2.1 (hNmEq ▸ hB.2.1)
    have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hSbOpsNd)
    exact hPw a b haL hbL hlt hOpEq
  have hSbFnsNd : (sbFns.map (·.name)).toList.Nodup := by
    have hEq : (sbFns.map (·.name)).toList = (bindings.map rsbBNm).toList := by
      apply List.ext_getElem (by simp [sbFns, bindings])
      intro i h1 h2
      have hi : i < bsList.length := by simpa [sbFns, bindings] using h1
      simpa [sbFns, bindings] using (hBsAt i (by simp; omega) hi).2.2.2.1
    rw [hEq]; exact hBsNamesNd
  -- Rewrite of `pm0.functions`
  have hFindBind : ∀ op,
      (bindings.find? (fun b => rsbBOp b == op)).map rsbBNm =
        if op ∈ m3.runtimeOperations.toList then rsbRuntimeName? op else none := by
    intro op
    by_cases hIn : op ∈ m3.runtimeOperations.toList
    · simp only [hIn, ↓reduceIte]
      cases hNm : rsbRuntimeName? op with
      | none =>
          have hNone : bindings.find? (fun b => rsbBOp b == op) = none := by
            rw [← Array.find?_toList, List.find?_eq_none]
            intro b hb hEq
            obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
            have hkL : k < bsList.length := by simpa [bindings] using hk
            have hK := hBsAt k (by simp; omega) hkL
            have hOpEq : sbOps[k]'(by omega) = op := by
              have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
              have hK1 : rsbBOp (bsList[k]'hkL) = sbOps[k]'(by omega) := by simpa [Array.getElem_toList] using hK.1
              rw [← hK1, hBAt]; exact beq_iff_eq.mp hEq
            have hNmK := hK.2.1; simp only [Array.getElem_toList] at hNmK
            rw [hOpEq, hNm] at hNmK; cases hNmK
          rw [hNone]; rfl
      | some nm =>
          have hInSb : op ∈ sbOps.toList := by
            simp only [sbOps, Array.toList_filter, List.mem_filter]; exact ⟨hIn, by rw [hNm]; rfl⟩
          obtain ⟨k, hk, hOpAt⟩ := List.mem_iff_getElem.mp hInSb
          have hk' : k < sbOps.size := by simpa using hk
          have hK := hBsAt k hk (by omega)
          have hSome : bindings.find? (fun b => rsbBOp b == op) = some (bsList[k]'(by omega)) := by
            rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
            refine ⟨by simp [hK.1, hOpAt], k, by simpa [bindings] using (by omega : k < bsList.length), rfl, fun j hj => ?_⟩
            have hJ := hBsAt j (by simp; omega) (by omega)
            have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hSbOpsNd)
            have hNe : sbOps.toList[j]'(by omega) ≠ sbOps.toList[k]'hk := hPw j k (by omega) hk hj
            simp only [bindings, Array.getElem_toList, List.getElem_toArray, hJ.1]
            have hNe' : sbOps[j]'(by omega) ≠ op := fun hEq => hNe (hEq.trans hOpAt.symm)
            simp [beq_false_of_ne hNe']
          rw [hSome]; simp only [Option.map_some]
          have hNmEq := hK.2.1; rw [hOpAt, hNm] at hNmEq; exact hNmEq.symm
    · simp only [hIn, ↓reduceIte]
      have hNone : bindings.find? (fun b => rsbBOp b == op) = none := by
        rw [← Array.find?_toList, List.find?_eq_none]
        intro b hb hEq
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hOpEq : sbOps[k]'(by omega) = op := by
          have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
          have hK1 : rsbBOp (bsList[k]'hkL) = sbOps[k]'(by omega) := by simpa [Array.getElem_toList] using hK.1
          rw [← hK1, hBAt]; exact beq_iff_eq.mp hEq
        have hMem : sbOps[k]'(by omega) ∈ sbOps.toList := Array.getElem_mem_toList (by omega)
        simp only [sbOps, Array.toList_filter, List.mem_filter] at hMem
        exact hIn (hOpEq ▸ hMem.1)
      rw [hNone]; rfl
  have hRewFns : (pm0.functions.map fun f => { f with body := f.body.map (rsbRewriteInstr bindings) }) =
      skeletons3.push probe1 := by
    apply Array.ext (by simp [pm0])
    intro i h1 h2
    simp only [pm0, Array.getElem_map]
    by_cases hLt : i < skeletons3.size
    · simp only [Array.getElem_push_lt hLt, skeletons3, Array.getElem_map, List.map_nil]
    · have hEqI : i = skeletons3.size := by simp [pm0] at h1; omega
      subst hEqI
      simp only [Array.getElem_push_eq, probe0, probe1]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      have hMemOp : p.1 ∈ m3.runtimeOperations.toList := mem_fst_of_mem_zipIdx hp
      simp only [Function.comp_def, rsbRewriteInstr, Instruction.mapCalls, List.map_cons, List.map_nil]
      have hEqM : (bindings.find? (fun b => rsbBOp b == p.1)).map rsbBNm =
          match rsbRuntimeName? p.1 with | some nm => some nm | none => none := by
        rw [hFindBind p.1]; simp only [hMemOp, ↓reduceIte]; cases rsbRuntimeName? p.1 <;> rfl
      change Instruction.block (rlRewriteProbeLabel p.2)
        [match (bindings.find? (fun b => rsbBOp b == p.1)).map rsbBNm with
         | some nm => .call (.declaration nm)
         | none => .call (.runtime p.1)] = _
      rw [hEqM]
      cases rsbRuntimeName? p.1 <;> rfl
  -- Installing `bindings` pushes every `rsbBFn b`
  have hInstall : bindings.foldlM rsbInstallBinding (skeletons3.push probe1) =
      .ok (skeletons3 ++ #[probe1] ++ sbFns) := by
    have hPreFam : ∀ f ∈ (skeletons3.push probe1).toList, coreFamilyOfName f.name ≤ 14 := by
      intro f hf
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
      rcases hf with hSk | rfl
      · rw [Array.toList_map] at hSk
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hSk
        exact hFamFns g hg
      · show coreFamilyOfName rlRewriteProbeName ≤ 14; decide +kernel
    have hGo : ∀ (xs : List rsbBinding) (acc : Array Function),
        (∀ b ∈ xs, (rsbBFn b).name = rsbBNm b ∧ coreFamilyOfName (rsbBNm b) = 15) →
        (xs.map rsbBNm).Nodup →
        (∀ b ∈ xs, ∀ f ∈ acc.toList, f.name ≠ rsbBNm b) →
        xs.foldlM rsbInstallBinding acc = .ok (acc ++ (xs.map rsbBFn).toArray) := by
      intro xs; induction xs with
      | nil => intro acc _ _ _; simp [pure, Except.pure]
      | cons b tl ih =>
          intro acc hMeta hNd hDisj
          rw [List.map_cons, List.nodup_cons] at hNd
          have hNone : acc.find? (·.name == rsbBNm b) = none := by
            rw [← Array.find?_toList, List.find?_eq_none]
            intro f hf hEq; exact hDisj b List.mem_cons_self f hf (beq_iff_eq.mp hEq)
          have hOne : rsbInstallBinding acc b = .ok (acc.push (rsbBFn b)) := by
            rcases b with ⟨o, n, f⟩
            have hNone' : acc.find? (·.name == n) = none := hNone
            unfold rsbInstallBinding; change (match acc.find? (·.name == n) with | _ => _) = _
            rw [hNone']; rfl
          simp only [List.foldlM_cons, hOne, Bind.bind, Except.bind]
          rw [ih (acc.push (rsbBFn b)) (fun x hx => hMeta x (List.mem_cons_of_mem _ hx)) hNd.2 (fun x hx f hf => by
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
            rcases hf with hf | rfl
            · exact hDisj x (List.mem_cons_of_mem _ hx) f hf
            · rw [(hMeta b List.mem_cons_self).1]
              intro hEq; exact hNd.1 (hEq ▸ List.mem_map_of_mem hx))]
          congr 1; apply Array.ext'; simp [Array.toList_push]
    rw [← Array.foldlM_toList]
    have hRes := hGo bindings.toList (skeletons3.push probe1)
      (fun b hb => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        rw [← hBAt]; exact ⟨hK.2.2.2.1, hK.2.2.2.2.1⟩)
      (by simpa [Array.toList_map] using hBsNamesNd)
      (fun b hb f hf hEq => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        have h14 := hPreFam f hf; rw [hEq, ← hBAt, hK.2.2.2.2.1] at h14; omega)
    rw [hRes]; congr 1
    apply Array.ext'; simp [sbFns, Array.toList_push, Array.toList_map]
  -- Collected runtime ops of `skeletons3 ++ #[probe1] ++ sbFns`
  have hSbNR : ∀ f ∈ sbFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
    intro f hf
    rw [Array.toList_map] at hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
    have hkL : k < bsList.length := by simpa [bindings] using hk
    have hK := hBsAt k (by simp; omega) hkL
    have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
    exact (rbn_rewrites_id_scalarBox m3.cacheGlobalCount (sbOps[k]'(by omega)) (rsbBFn b) (hBAt ▸ hK.2.2.1)).2.2.1
  let probe1Items : List (CallTarget × Nat) :=
    m3.runtimeOperations.toList.zipIdx.map fun p =>
      (match rsbRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1, p.2)
  have hFiltItems : (probe1Items.filterMap fun p => match p.1 with | .runtime op => some op | .declaration _ => none) =
      (m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome)).toList := by
    rw [Array.toList_filter]
    have go : ∀ (xs : List RuntimeOp) (off : Nat),
        ((xs.zipIdx off).map fun p => (match rsbRuntimeName? p.1 with | some nm => CallTarget.declaration nm | none => .runtime p.1, p.2)).filterMap
          (fun p => match p.1 with | .runtime op => some op | .declaration _ => none) =
        xs.filter (fun op => !(rsbRuntimeName? op).isSome) := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro off
          simp only [List.zipIdx_cons, List.map_cons, List.filter_cons]
          cases hR : rsbRuntimeName? hd with
          | some nm => simp [ih (off + 1)]
          | none => simp [ih (off + 1)]
    exact go m3.runtimeOperations.toList 0
  have hColRt : collectRuntimeOps (skeletons3 ++ #[probe1] ++ sbFns) =
      m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome) := by
    have hP1 : probe1 = {
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := probe1Items.map (fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) } := by
      simp only [probe1, probe1Items, List.map_map]; rfl
    rw [hP1, collectRuntimeOps_of_probe_and_noRt skeletons3 sbFns _ rlRewriteProbeName
      (fun f hf => by rw [Array.toList_map] at hf; obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf; rfl) hSbNR]
    rw [collectRuntimeOps_probe_blocks rlRewriteProbeName probe1Items (by
      refine (congrArg List.Nodup hFiltItems).mpr ?_
      rw [Array.toList_filter]; exact hRtNd.filter _)]
    refine (congrArg List.toArray hFiltItems).trans ?_
    rw [Array.toArray_toList]
  have hExtFiltEmpty : m3.imports.filter (fun imp => imp.operation?.isNone && !(false && (imp.declaration? == some `UInt32.decEq))) = #[] := by
    rw [Array.filter_eq_empty_iff]; intro imp himp
    have hN := hNoExt imp (Array.mem_toList_iff.mpr himp)
    cases hK : imp.key with
    | runtime _ => simp [Import.operation?, hK]
    | external _ => simp [Import.declaration?, hK] at hN
  let rtOps1 := m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome)
  let exps1 := bindings.foldl (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) m3.exports
  let pm1 : Fir.Wasm.Module := {
    pm0 with
    functions := skeletons3 ++ #[probe1] ++ sbFns
    runtimeOperations := rtOps1
    imports := rtOps1.mapIdx runtimeImport
    exports := exps1 }
  have hStepOk : rlApplyStep false .scalarBoxesAvailable pm0 = .ok pm1 := by
    unfold rlApplyStep rlTransform ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
    have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
    have hNoU32 : m3.imports.any (·.declaration? == some `UInt32.decEq) = false := hImpAnyFalse `UInt32.decEq
    simp only [Bool.false_eq_true, ↓reduceIte, pm0, hMem, hMemBeq, hNoU32]
    change Except.mapError _ (do let bindings ← Array.mapM mkBind sbOps; _) = .ok pm1
    rw [hBsOk]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hRewFns, hInstall]; dsimp only
    simp only [hColRt, hExtFiltEmpty, Array.append_empty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    have hEqNm : (fun es b => Fir.Wasm.addUnique es (rsbBNameProj b)) =
        (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) := by
      funext es b; cases b; rfl
    simp only [pm1, pm0, rtOps1, exps1, ← hMem, hEqNm]
  refine ⟨pm1, sbFns, hStepOk, rfl, rfl, rfl, hMem, rfl, rfl, rfl, rfl, rfl, ?_,
    fun e he => array_foldl_addUnique_mem_of_mem bindings rsbBNm m3.exports e he,
    ?_, hSbFnsNd, ?_, ?_⟩
  · have hEq : bindings.toList.map rsbBNm = sbFns.toList.map Function.name := by
      apply List.ext_getElem (by simp [sbFns, bindings])
      intro i h1 h2
      have hi : i < bsList.length := by simpa [bindings] using h1
      simpa [sbFns, bindings] using (hBsAt i (by simp; omega) hi).2.2.2.1.symm
    have hFoldMap : ∀ {α : Type} (xs : List α) (g : α → Name) (acc : Array Name),
        xs.foldl (fun es x => Fir.Wasm.addUnique es (g x)) acc = (xs.map g).foldl Fir.Wasm.addUnique acc := by
      intro α xs g; induction xs with | nil => intro _; rfl | cons a tl ih => intro acc; exact ih _
    change bindings.foldl (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) m3.exports =
      sbFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) m3.exports
    rw [← Array.foldl_toList, ← Array.foldl_toList, hFoldMap bindings.toList rsbBNm, hFoldMap sbFns.toList Function.name, hEq]
  · intro e he
    have hSub : ∀ (xs : List rsbBinding) (acc : Array Name),
        (∀ x ∈ acc.toList, coreFamilyOfName x ≤ 15) →
        (∀ b ∈ xs, coreFamilyOfName (rsbBNm b) ≤ 15) →
        ∀ x ∈ (xs.foldl (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) acc).toList, coreFamilyOfName x ≤ 15 := by
      intro xs; induction xs with
      | nil => intro acc hA _ x hx; exact hA x hx
      | cons b tl ih =>
          intro acc hA hB x hx
          apply ih _ _ (fun y hy => hB y (List.mem_cons_of_mem _ hy)) x hx
          intro y hy
          by_cases hc : acc.contains (rsbBNm b) = true
          · simp only [Fir.Wasm.addUnique, hc, ↓reduceIte] at hy; exact hA y hy
          · have hF : acc.contains (rsbBNm b) = false := Bool.eq_false_iff.mpr hc
            simp only [Fir.Wasm.addUnique, hF, Bool.false_eq_true, ↓reduceIte,
              Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hA y hy
            · exact hB b List.mem_cons_self
    rw [show pm1.exports = bindings.toList.foldl (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) m3.exports from by
      simp [pm1, exps1, ← Array.foldl_toList]] at he
    exact hSub bindings.toList m3.exports (fun x hx => Nat.le_succ_of_le (hFamExps x hx))
      (fun b hb => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        rw [← hBAt, hK.2.2.2.2.1]; exact Nat.le_refl _) e he
  · intro f hf
    rw [Array.toList_map] at hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
    have hkL : k < bsList.length := by simpa [bindings] using hk
    have hK := hBsAt k (by simp; omega) hkL
    have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
    have hInM3 : sbOps[k]'(by omega) ∈ m3.runtimeOperations.toList := by
      have hM : sbOps[k]'(by omega) ∈ sbOps.toList := Array.getElem_mem_toList (by omega)
      simp only [sbOps, Array.toList_filter, List.mem_filter] at hM; exact hM.1
    refine ⟨sbOps[k]'(by omega), hInM3, ?_, ?_, ?_⟩
    · rw [← hBAt, hK.2.2.2.1]; exact hK.2.1
    · rw [← hBAt]; exact hK.2.2.1
    · rw [← hBAt, hK.2.2.2.1]; exact hK.2.2.2.2.1
  · intro op hop nm hNm
    have hInSb : op ∈ sbOps.toList := by
      simp only [sbOps, Array.toList_filter, List.mem_filter]; exact ⟨hop, by rw [hNm]; rfl⟩
    obtain ⟨k, hk, hOpAt⟩ := List.mem_iff_getElem.mp hInSb
    have hK := hBsAt k hk (by omega)
    have hNmEq : rsbBNm (bsList[k]'(by omega)) = nm := by
      have := hK.2.1; rw [hOpAt, hNm] at this; exact (Option.some.inj this).symm
    refine ⟨rsbBFn (bsList[k]'(by omega)), by
      rw [Array.toList_map]; exact List.mem_map.mpr ⟨bsList[k]'(by omega), Array.mem_toList_iff.mpr (by simpa [bindings] using List.getElem_mem (by omega)), rfl⟩,
      hK.2.2.2.1.trans hNmEq, hOpAt ▸ hK.2.2.2.2.2⟩

end Fir.Compiler.LinkCoverageGeneral
