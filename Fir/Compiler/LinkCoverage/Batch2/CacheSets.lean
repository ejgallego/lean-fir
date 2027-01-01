import Fir.Compiler.LinkCoverage.Batch2.CacheGlobals

/-! The linking step for cached constants. -/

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

/-- Phase B: `rlApplyStep false .cacheSets` succeeds on the post-Plan-1 module `m2`,
eliminating every `.cacheSet` runtime op, installing `fir_mark_persistent` / `fir_cache_set_*`
and (when a retained object cache exists) the persistent-floor global and `cacheAwareRewindFunction`,
while preserving `validateModule`, `CacheGlobalsBacked`, allocator/ownership helpers,
and all non-rewind `NoRuntimeOpInstr` functions verbatim. -/
theorem internalizeCacheSets_ok_of_post_plan1
    (m2 : Fir.Wasm.Module) (frontPos : Nat)
    (hVal : validateModule m2 = .ok ())
    (hCache : CacheGlobalsBacked m2)
    (hMem : m2.memory = some ResidentRuntime.residentMemory)
    (hImps : m2.imports = m2.runtimeOperations.mapIdx runtimeImport)
    (hFamFns : ∀ fn ∈ m2.functions.toList, coreFamilyOfName fn.name ≤ 13)
    (hFamExps : ∀ e ∈ m2.exports.toList, coreFamilyOfName e ≤ 13)
    (hCD : m2.closureDescriptors.size < UInt32.size)
    (hCDS : ∀ d ∈ m2.closureDescriptors, d.size < UInt32.size)
    (hFrontLt : frontPos < m2.globals.size)
    (hFrontGlob : m2.globals[frontPos]? = some rprHeapStartGlobal)
    (hAllocIn : ∀ f ∈ (ResidentAllocator.functions (m2.cacheGlobalKinds.size + frontPos)).toList,
      f ∈ m2.functions.toList)
    (hOnceIn : rrcIncOnceFn ∈ m2.functions.toList)
    (hDecIn : ∃ df ∈ m2.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
      df.signature = { params := #[.tobject, .uint32], results := #[] }) :
    ∃ (m3 : Fir.Wasm.Module) (floorPos? : Option Nat),
      rlApplyStep false .cacheSets m2 = .ok m3 ∧
      validateModule m3 = .ok () ∧
      CacheGlobalsBacked m3 ∧
      m3.memory = some ResidentRuntime.residentMemory ∧
      m3.imports = m3.runtimeOperations.mapIdx runtimeImport ∧
      m3.initializers = m2.initializers ∧
      m3.closureDispatch = m2.closureDispatch ∧
      m3.closureDescriptors = m2.closureDescriptors ∧
      m3.dataSegments = m2.dataSegments ∧
      m3.functions.size ≥ m2.functions.size ∧
      (∀ i (h1 : i < m2.functions.size) (h2 : i < m3.functions.size),
        m3.functions[i].name = m2.functions[i].name ∧ m3.functions[i].signature = m2.functions[i].signature ∧
        (m2.functions[i].name ≠ ResidentAllocator.rewindName →
          (∀ j ∈ m2.functions[i].body, NoRuntimeOpInstr j) → m3.functions[i] = m2.functions[i])) ∧
      (∀ i (h1 : m2.functions.size ≤ i) (h2 : i < m3.functions.size),
        1 ≤ coreFamilyOfName m3.functions[i].name) ∧
      (∀ e ∈ m2.exports.toList, e ∈ m3.exports.toList) ∧
      (∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14) ∧
      (∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14) ∧
      (∀ op ∈ m3.runtimeOperations.toList, op ∈ m2.runtimeOperations.toList ∧ ResidentCache.isCacheSet op = false) ∧
      m3.runtimeOperations.toList.Nodup ∧
      frontPos < m3.globals.size ∧
      m3.globals[frontPos]? = some rprHeapStartGlobal ∧
      ResidentAllocator.frontierFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      ResidentAllocator.setFrontierFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      ResidentAllocator.allocateFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      ResidentAllocator.recycleFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      ResidentAllocator.oomTrapFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      rrcIncOnceFn ∈ m3.functions.toList ∧
      (∃ df ∈ m3.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
        df.signature = { params := #[.tobject, .uint32], results := #[] }) ∧
      (match floorPos? with
       | none => ResidentAllocator.rewindFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList
       | some floorPos =>
           floorPos < m3.globals.size ∧ floorPos ≠ frontPos ∧
           m3.globals[floorPos]? = some rprHeapStartGlobal ∧
           ResidentAllocator.cacheAwareRewindFunction
             (m3.cacheGlobalKinds.size + frontPos) (m3.cacheGlobalKinds.size + floorPos) ∈ m3.functions.toList) := by
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m2 := (moduleShapeFacts_iff m2).mp hParts.1
  have hM2FnNd : (m2.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
  have hM2RtNd : m2.runtimeOperations.toList.Nodup := by
    have hK := firstDuplicateIndexed?_none_nodup _ hFacts.importKeysNodup
    rw [hImps] at hK
    have hMap : ((m2.runtimeOperations.mapIdx runtimeImport).map (·.key)).toList =
        m2.runtimeOperations.toList.map ImportKey.runtime := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp [runtimeImport]
    rw [hMap] at hK
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro a b ha hb hlt hEq
    have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hK)
    have hNe := hPw a b (by simpa using ha) (by simpa using hb) hlt
    simp only [List.getElem_map] at hNe
    exact hNe (congrArg ImportKey.runtime hEq)
  have hM2Cover := (runtimeOperationsValid_iff m2 m2.checkIndex.callSignature? m2.runtimeOperations (collectRuntimeOps m2.functions)).mp hFacts.rtOpsCover
  have hM2RtMem := (collectRuntimeOps_nodup_and_mem m2.functions).2
  have ⟨hM2IdxRt, hM2IdxDecl, hM2Call⟩ := checkIndex_eq_of_runtimeImports m2 hImps hM2FnNd
  have hCKSz2 : m2.cacheGlobalKinds.size = m2.cacheGlobalCount :=
    Module.cacheGlobalKinds_size_of_validateModule hVal
  have hFrontFnIn : ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hSetFrontFnIn : ResidentAllocator.setFrontierFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hRewindFnIn : ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hAllocFnIn : ResidentAllocator.allocateFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hRecFnIn : ResidentAllocator.recycleFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hOomFnIn : ResidentAllocator.oomTrapFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  let ops := m2.runtimeOperations.filter ResidentCache.isCacheSet
  by_cases hEmp : ops.isEmpty = true
  · refine ⟨m2, none, ?_, hVal, hCache, hMem, hImps, rfl, rfl, rfl, rfl, Nat.le_refl _,
      fun _ _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩,
      fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2),
      fun _ h => h,
      fun fn hfn => Nat.le_trans (hFamFns fn hfn) (by omega),
      fun e he => Nat.le_trans (hFamExps e he) (by omega),
      fun op hop => ⟨hop, ?_⟩, hM2RtNd, hFrontLt, hFrontGlob,
      hFrontFnIn, hSetFrontFnIn, hAllocFnIn, hRecFnIn, hOomFnIn, hOnceIn, hDecIn, hRewindFnIn⟩
    · have hInt : ResidentCache.internalizeCacheSets m2 false = .ok m2 := by
        unfold ResidentCache.internalizeCacheSets
        have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
        have hE : (m2.runtimeOperations.filter ResidentCache.isCacheSet).isEmpty = true := hEmp
        simp only [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq, Bool.not_true, hE,
          Bind.bind, Except.bind, pure, Except.pure]
      unfold rlApplyStep rlTransform; dsimp only; rw [hInt]; rfl
    · cases hC : ResidentCache.isCacheSet op with
      | false => rfl
      | true =>
          have hIn : op ∈ ops.toList := by
            simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hop, hC⟩
          have hSz : ops.size = 0 := by simpa [Array.isEmpty] using hEmp
          have hLen : ops.toList.length = 0 := by simpa using hSz
          rw [List.eq_nil_of_length_eq_zero hLen] at hIn; cases hIn
  · have hEmpF : ops.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    let needsPersistence := ops.any fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false
    let needsPersistentFloor := ops.any (rcaRetainedObjCache m2)
    let persistentFloorIndex : Option Nat :=
      if needsPersistentFloor then some (m2.cacheGlobalCount + m2.globals.size) else none
    let rewrites : List (RuntimeOp × Name) := ops.toList.zipIdx.map fun (op, ord) => (op, ResidentCache.cacheSetName ord)
    let reservedNames : List Name := (if needsPersistence then [rcaMarkPersistentName] else []) ++ rewrites.map (·.2)
    have hFrontAny : m2.functions.any (·.name == ResidentAllocator.frontierName) = true := by
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hFrontFnIn)
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; dsimp only [ResidentAllocator.frontierFunction]; exact beq_self_eq_true _⟩
    have hNotRes : ∀ nm, coreFamilyOfName nm = 14 → rcaReserved m2 nm = false := by
      intro nm hFam14
      unfold rcaReserved
      have hImpF : m2.imports.any (·.declaration? == some nm) = false := by
        cases hA : m2.imports.any (·.declaration? == some nm) with
        | false => rfl
        | true =>
            obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
            have hD : m2.imports[i] ∈ m2.runtimeOperations.mapIdx runtimeImport := hImps ▸ Array.getElem_mem hi
            obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp hD
            have hDecl : (m2.runtimeOperations.mapIdx runtimeImport)[k].declaration? = none := by
              simp [runtimeImport, Import.declaration?]
            rw [← hAt, hDecl] at hEq; cases hEq
      have hFnF : m2.functions.any (·.name == nm) = false := by
        cases hA : m2.functions.any (·.name == nm) with
        | false => rfl
        | true =>
            obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
            have hLe := hFamFns _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
            rw [beq_iff_eq.mp hEq, hFam14] at hLe; omega
      have hExpF : m2.exports.contains nm = false := by
        cases hC : m2.exports.contains nm with
        | false => rfl
        | true =>
            have hLe := hFamExps nm ((array_contains_iff_mem _ _).mp hC)
            rw [hFam14] at hLe; omega
      simp only [hImpF, hFnF, hExpF, Bool.or_false]
    have hResNone : reservedNames.find? (rcaReserved m2) = none := by
      rw [List.find?_eq_none]; intro nm hnm
      simp only [reservedNames, List.mem_append, List.mem_map] at hnm
      have hF14 : coreFamilyOfName nm = 14 := by
        rcases hnm with hMP | ⟨⟨op, nm'⟩, hIn, rfl⟩
        · split at hMP
          · simp only [List.mem_singleton] at hMP; subst hMP; exact coreFamilyOfName_markPersistent
          · cases hMP
        · simp only [rewrites, List.mem_map] at hIn
          obtain ⟨⟨op', ord⟩, _, hEq⟩ := hIn
          have hNmEq : nm' = ResidentCache.cacheSetName ord := (Prod.mk.inj hEq).2.symm
          rw [hNmEq]; exact coreFamilyOfName_cacheSet ord
      rw [hNotRes nm hF14]; decide
    have hFloorImpliesPers : needsPersistentFloor = true → needsPersistence = true := by
      intro hFl
      obtain ⟨i, hi, hAt⟩ := Array.any_eq_true.mp hFl
      refine Array.any_eq_true.mpr ⟨i, hi, ?_⟩
      unfold rcaRetainedObjCache at hAt
      cases hOp : ops[i] with
      | cacheSet init k =>
          rw [hOp] at hAt; simp only [Bool.and_eq_true] at hAt; exact hAt.1
      | _ => rw [hOp] at hAt; cases hAt
    have hOpsSpec : ∀ op ∈ ops.toList, ∃ init val, op = .cacheSet init val ∧
        op ∈ m2.runtimeOperations.toList ∧ op.abiWellFormed = true := by
      intro op hop
      simp only [ops, Array.toList_filter, List.mem_filter] at hop
      obtain ⟨hInM2, hIsCS⟩ := hop
      have hWf : op.abiWellFormed = true := ((validateOperations_iff _ 0).mp hFacts.rtOpsValid op hInM2).1
      cases op with
      | cacheSet init val => exact ⟨init, val, rfl, hInM2, hWf⟩
      | _ => unfold ResidentCache.isCacheSet at hIsCS; cases hIsCS
    have hWrappers : ∃ ws : List Function,
        (ops.toList.zipIdx.mapM fun (op, ord) =>
          rcaCacheSetFn ord op (if rcaRetainedObjCache m2 op then persistentFloorIndex else none)) = .ok ws ∧
        ws.length = ops.size ∧
        (∀ (k : Nat) (hk1 : k < ops.size) (hk2 : k < ws.length),
          ws[k].name = ResidentCache.cacheSetName k ∧
          ws[k].signature = ops[k].signature ∧
          (∀ x ∈ ws[k].body, NoRuntimeOpInstr x) ∧
          NoCacheGlobalAccessInInstrs m2.cacheGlobalCount ws[k].body ∧
          rcaCacheSetFn k ops[k] (if rcaRetainedObjCache m2 ops[k] then persistentFloorIndex else none) = .ok ws[k]) := by
      have hEach : ∀ p ∈ ops.toList.zipIdx, ∃ fn,
          rcaCacheSetFn p.2 p.1 (if rcaRetainedObjCache m2 p.1 then persistentFloorIndex else none) = .ok fn ∧
          fn.name = ResidentCache.cacheSetName p.2 ∧
          fn.signature = p.1.signature ∧
          (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧
          NoCacheGlobalAccessInInstrs m2.cacheGlobalCount fn.body := by
        intro ⟨op, ord⟩ hp
        obtain ⟨init, val, rfl, _, hWf⟩ := hOpsSpec op (mem_fst_of_mem_zipIdx hp)
        exact cacheSet_ok_and_meta ord m2.cacheGlobalCount init val _ hWf (fun idx hIdx => by
          split at hIdx
          · simp only [persistentFloorIndex] at hIdx
            split at hIdx
            · injection hIdx with hEq; omega
            · cases hIdx
          · cases hIdx)
      have hGen : ∀ (ps : List (RuntimeOp × Nat)),
          (∀ p ∈ ps, ∃ fn,
            rcaCacheSetFn p.2 p.1 (if rcaRetainedObjCache m2 p.1 then persistentFloorIndex else none) = .ok fn ∧
            fn.name = ResidentCache.cacheSetName p.2 ∧
            fn.signature = p.1.signature ∧
            (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧
            NoCacheGlobalAccessInInstrs m2.cacheGlobalCount fn.body) →
          ∃ ws : List Function,
            (ps.mapM fun (op, ord) =>
              rcaCacheSetFn ord op (if rcaRetainedObjCache m2 op then persistentFloorIndex else none)) = .ok ws ∧
            ws.length = ps.length ∧
            ∀ (k : Nat) (hk1 : k < ps.length) (hk2 : k < ws.length),
              ws[k].name = ResidentCache.cacheSetName ps[k].2 ∧
              ws[k].signature = ps[k].1.signature ∧
              (∀ x ∈ ws[k].body, NoRuntimeOpInstr x) ∧
              NoCacheGlobalAccessInInstrs m2.cacheGlobalCount ws[k].body ∧
              rcaCacheSetFn ps[k].2 ps[k].1 (if rcaRetainedObjCache m2 ps[k].1 then persistentFloorIndex else none) = .ok ws[k] := by
        intro ps; induction ps with
        | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
        | cons p tl ih =>
            intro hAll
            obtain ⟨fn, hOk, hNm, hSig, hNR, hNC⟩ := hAll p List.mem_cons_self
            obtain ⟨ws, hWsOk, hWsLen, hWsAt⟩ := ih fun q hq => hAll q (List.mem_cons_of_mem _ hq)
            refine ⟨fn :: ws, ?_, by simp [hWsLen], fun k hk1 hk2 => ?_⟩
            · simp only [List.mapM_cons, hOk, hWsOk, Bind.bind, Except.bind, pure, Except.pure]
            · cases k with
              | zero => exact ⟨hNm, hSig, hNR, hNC, hOk⟩
              | succ k' => exact hWsAt k' (by simpa using hk1) (by simpa using hk2)
      obtain ⟨ws, hWsOk, hWsLen, hWsAt⟩ := hGen ops.toList.zipIdx hEach
      refine ⟨ws, hWsOk, by simpa using hWsLen, fun k hk1 hk2 => ?_⟩
      have hZ := hWsAt k (by simpa using hk1) hk2
      simp only [List.getElem_zipIdx, Nat.zero_add, Array.getElem_toList] at hZ
      exact hZ
    obtain ⟨ws, hWsOk, hWsLen, hWsAt⟩ := hWrappers
    obtain ⟨mpFn, hMpOk, hMpNm, hMpP, hMpR, hMpNR, hMpNC⟩ := markPersistent_ok_and_meta m2.closureDescriptors m2.cacheGlobalCount hCD hCDS
    let persistence : Array Function := if needsPersistence then #[mpFn] else #[]
    have hPersOk : (if needsPersistence = true then do let x ← rcaMarkPersistentFn m2.closureDescriptors; pure #[x] else pure #[]) =
        Except.ok persistence := by
      cases hNP : needsPersistence <;> simp [persistence, hNP, hMpOk, Bind.bind, Except.bind, pure, Except.pure]
    let fns1 := (m2.functions.map (rcaRewriteFn rewrites)) ++ persistence ++ ws.toArray
    let rtOps1 := collectRuntimeOps fns1
    let extImps1 := m2.imports.filter (·.operation?.isNone)
    let exps1 := rewrites.foldl (init := m2.exports) fun es (_, nm) => addUnique es nm
    let res1 : Fir.Wasm.Module := {
      m2 with
      imports := rtOps1.mapIdx runtimeImport ++ extImps1
      functions := fns1
      exports := exps1
      runtimeOperations := rtOps1
      globals := if needsPersistentFloor then m2.globals.push rprHeapStartGlobal else m2.globals }
    have hExtEmp : extImps1 = #[] := by
      apply Array.filter_eq_empty_iff.mpr; intro imp himp
      rw [hImps] at himp; obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp himp
      rw [← hAt]; simp [runtimeImport, Import.operation?]
    have hMapRca : IsRuntimeCallMap (fun op => (rewrites.find? (·.1 == op)).map Prod.snd) (rcaRewriteInstr rewrites) :=
      instruction_mapCalls_isRuntimeCallMap _
    have hRewFind : ∀ op, (rewrites.find? (·.1 == op)).map Prod.snd =
        if h : op ∈ ops.toList then
          some (ResidentCache.cacheSetName (ops.toList.idxOf op))
        else none := by
      have hOpsNd : ops.toList.Nodup := by
        rw [Array.toList_filter]; exact hM2RtNd.filter _
      intro op
      have hZ : ∀ (xs : List RuntimeOp) (off : Nat), xs.Nodup →
          ((xs.zipIdx off).map (fun (o, i) => (o, ResidentCache.cacheSetName i))).find? (·.1 == op) =
            if h : op ∈ xs then some (op, ResidentCache.cacheSetName (off + xs.idxOf op)) else none := by
        intro xs; induction xs with
        | nil => intro _ _; simp
        | cons hd tl ih =>
            intro off hNd
            have ⟨hNotIn, hTlNd⟩ := List.nodup_cons.mp hNd
            simp only [List.zipIdx_cons, List.map_cons, List.find?_cons]
            by_cases hEq : hd = op
            · subst hEq
              simp [List.idxOf_cons_self]
            · have hBeqF : (hd == op) = false := beq_false_of_ne hEq
              simp only [hBeqF]
              rw [ih (off + 1) hTlNd]
              by_cases hIn : op ∈ tl
              · have hInC : op ∈ hd :: tl := List.mem_cons_of_mem _ hIn
                have hIdxEq : (hd :: tl).idxOf op = tl.idxOf op + 1 := by
                  simp [List.idxOf_cons, hBeqF]
                simp only [hIn, hInC, ↓reduceDIte, hIdxEq]
                congr 1; congr 1; congr 1; omega
              · have hNotC : op ∉ hd :: tl := fun h => by
                  rcases List.mem_cons.mp h with rfl | hT
                  · exact hEq rfl
                  · exact hIn hT
                simp [hIn, hNotC]
      have h0 := hZ ops.toList 0 hOpsNd
      rw [h0]; split <;> simp
    have hAddedNR : ∀ f ∈ (persistence ++ ws.toArray).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
      intro f hf
      simp only [Array.toList_append, List.mem_append] at hf
      rcases hf with hP | hW
      · simp only [persistence] at hP
        split at hP
        · simp only [List.toList_toArray, List.mem_singleton] at hP; subst hP; exact hMpNR
        · simp at hP
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (by simpa using hW)
        exact (hWsAt k (by omega) hk).2.2.1
    have hRt1Spec : ∀ op ∈ rtOps1.toList, op ∈ m2.runtimeOperations.toList ∧ ResidentCache.isCacheSet op = false := by
      intro op hop
      have hHas := ((collectRuntimeOps_nodup_and_mem fns1).2 op).mp hop
      obtain ⟨fn, hFnIn, i, hIIn, hHasI⟩ := hHas
      have hFnIn' : fn ∈ (m2.functions.map (rcaRewriteFn rewrites)).toList ∨ fn ∈ (persistence ++ ws.toArray).toList := by
        simpa [fns1, Array.append_assoc, Array.toList_append, List.mem_append] using hFnIn
      rcases hFnIn' with hM | hA
      · rw [Array.toList_map] at hM
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
        have ⟨hNone, hOrig⟩ := (hasRuntimeOp_map_runtimeCallMap_iff _ _ hMapRca op g.body).mp ⟨i, hIIn, hHasI⟩
        have hInM2 : op ∈ m2.runtimeOperations.toList :=
          Array.mem_toList_iff.mpr (hM2Cover.1 op (Array.mem_toList_iff.mp ((hM2RtMem op).mpr ⟨g, hg, hOrig⟩)))
        refine ⟨hInM2, ?_⟩
        cases hCS : ResidentCache.isCacheSet op with
        | false => rfl
        | true =>
            have hInOps : op ∈ ops.toList := by
              simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hInM2, hCS⟩
            have hRF := hRewFind op
            simp only [hInOps, ↓reduceDIte] at hRF
            rw [hRF] at hNone; cases hNone
      · exact False.elim (noRuntimeOp_not_hasRuntimeOp i (hAddedNR fn hA i hIIn) op hHasI)
    -- Function name Nodup of `fns1`
    have hAddedNames : ∀ f ∈ (persistence ++ ws.toArray).toList, coreFamilyOfName f.name = 14 := by
      intro f hf
      simp only [Array.toList_append, List.mem_append] at hf
      rcases hf with hP | hW
      · simp only [persistence] at hP
        split at hP
        · simp only [List.toList_toArray, List.mem_singleton] at hP; subst hP; rw [hMpNm]; exact coreFamilyOfName_markPersistent
        · simp at hP
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (by simpa using hW)
        rw [(hWsAt k (by omega) hk).1]; exact coreFamilyOfName_cacheSet k
    have hWsNd : (ws.map (·.name)).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro a b ha hb hlt
      simp only [List.length_map] at ha hb
      simp only [List.getElem_map, (hWsAt a (by omega) ha).1, (hWsAt b (by omega) hb).1]
      intro hEq
      have hInj : ∀ m n, ResidentCache.cacheSetName m = ResidentCache.cacheSetName n → m = n := by
        intro m n h
        unfold ResidentCache.cacheSetName Name.mkSimple at h
        have hS : s!"fir_cache_set_{m}" = s!"fir_cache_set_{n}" := by injection h
        have hR : toString m = toString n := by
          have hL := congrArg String.toList hS
          simp only [String.toList_append] at hL
          exact String.ext (List.append_cancel_left hL)
        exact nat_toString_inj hR
      exact Nat.ne_of_lt hlt (hInj a b hEq)
    have hFns1Nd : (fns1.map (·.name)).toList.Nodup := by
      have hMapNm : ((m2.functions.map (rcaRewriteFn rewrites)).map (·.name)).toList =
          (m2.functions.map (·.name)).toList := by
        simp only [Array.toList_map, List.map_map]; apply List.map_congr_left; intro f _; rfl
      have hPersWsNd : ((persistence ++ ws.toArray).map (·.name)).toList.Nodup := by
        simp only [Array.map_append, Array.toList_append, Array.toList_map, List.toList_toArray]
        apply List.nodup_append.mpr
        refine ⟨?_, hWsNd, ?_⟩
        · simp only [persistence]; split <;> simp
        · intro a ha b hb hEq
          simp only [persistence] at ha
          split at ha
          · simp only [List.toList_toArray, List.map_cons, List.map_nil, List.mem_singleton] at ha
            subst ha; rw [hMpNm] at hEq
            obtain ⟨g, hg, hG⟩ := List.mem_map.mp hb
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
            rw [(hWsAt k (by omega) hk).1] at hG
            rw [← hG] at hEq
            unfold rcaMarkPersistentName ResidentCache.cacheSetName Name.mkSimple at hEq
            have hS : "fir_mark_persistent" = s!"fir_cache_set_{k}" := by injection hEq
            have hC := congrArg (fun s => s.toList.take 5) hS
            simp [String.toList_append, toString] at hC
          · simp at ha
      rw [show fns1 = m2.functions.map (rcaRewriteFn rewrites) ++ (persistence ++ ws.toArray) from Array.append_assoc,
          Array.map_append, Array.toList_append, hMapNm]
      apply List.nodup_append.mpr
      refine ⟨hM2FnNd, hPersWsNd, fun a ha b hb hEq => ?_⟩
      subst hEq
      rw [Array.toList_map] at ha hb
      obtain ⟨f1, hf1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨f2, hf2, hF2⟩ := List.mem_map.mp hb
      have hLe := hFamFns f1 hf1
      have h14 := hAddedNames f2 hf2
      rw [hF2] at h14; omega
    -- Compute `m3` (with or without `rcaInstallCacheAwareRewind`)
    have hFrontInRes1 : ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos) ∈ fns1.toList := by
      have hNR := allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
        (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos)) (by unfold ResidentAllocator.functions; simp)
      have hFix : rcaRewriteFn rewrites (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos)) =
          ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos) := by
        unfold rcaRewriteFn
        rw [noRuntimeOp_map_runtimeCallMap_id _ _ hMapRca _ hNR]
      have hInM : ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos) ∈
          (m2.functions.map (rcaRewriteFn rewrites)).toList := by
        rw [Array.toList_map, List.mem_map]; exact ⟨_, hFrontFnIn, hFix⟩
      simpa [fns1, Array.toList_append, List.mem_append] using Or.inl hInM
    have hRewindInRes1 : ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos) ∈ fns1.toList := by
      have hNR := allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
        (ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos)) (by unfold ResidentAllocator.functions; simp)
      have hFix : rcaRewriteFn rewrites (ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos)) =
          ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos) := by
        unfold rcaRewriteFn
        rw [noRuntimeOp_map_runtimeCallMap_id _ _ hMapRca _ hNR]
      have hInM : ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos) ∈
          (m2.functions.map (rcaRewriteFn rewrites)).toList := by
        rw [Array.toList_map, List.mem_map]; exact ⟨_, hRewindFnIn, hFix⟩
      simpa [fns1, Array.toList_append, List.mem_append] using Or.inl hInM
    have hFindFrontRes1 : fns1.find? (·.name == ResidentAllocator.frontierName) =
        some (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos)) := by
      rw [← Array.find?_toList]
      cases hF : fns1.toList.find? (·.name == ResidentAllocator.frontierName) with
      | none =>
          have hAll := List.find?_eq_none.mp hF _ hFrontInRes1
          simp [ResidentAllocator.frontierFunction] at hAll
      | some f =>
          have hMem := List.mem_of_find?_eq_some hF
          have hNm := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == ResidentAllocator.frontierName) hF)
          congr 1
          exact fn_eq_of_name_eq_of_nodup hFns1Nd (Array.mem_toList_iff.mp hMem)
            (Array.mem_toList_iff.mp hFrontInRes1) hNm
    have hRewindAnyRes1 : fns1.any (·.name == ResidentAllocator.rewindName) = true := by
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRewindInRes1)
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; rfl⟩
    let floorPos? : Option Nat := if needsPersistentFloor then some m2.globals.size else none
    let m3 : Fir.Wasm.Module :=
      if needsPersistentFloor then
        { res1 with
          functions := res1.functions.map fun f =>
            if f.name == ResidentAllocator.rewindName then
              ResidentAllocator.cacheAwareRewindFunction
                (m2.cacheGlobalKinds.size + frontPos) (m2.cacheGlobalCount + m2.globals.size)
            else f }
      else res1
    have hStepOk : rlApplyStep false .cacheSets m2 = .ok m3 := by
      have hInt : ResidentCache.internalizeCacheSets m2 false = .ok m3 := by
        unfold ResidentCache.internalizeCacheSets
        have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq, Bool.not_true,
          Bind.bind, Except.bind, pure, Except.pure]
        change (if ops.isEmpty = true then _ else _) = _
        rw [hEmpF]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hNP : (needsPersistence && !m2.functions.any (·.name == ResidentAllocator.frontierName)) = false := by
          rw [hFrontAny]; simp
        change (if (needsPersistence && !m2.functions.any (·.name == ResidentAllocator.frontierName)) = true then _ else _) = _
        rw [hNP]; simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i name hFind
          cases hResNone.symm.trans hFind
        split
        · rename_i err hErr
          have hM : List.mapM (fun x : RuntimeOp × Nat =>
              rcaCacheSetFn x.2 x.1 (if rcaRetainedObjCache m2 x.1 = true then persistentFloorIndex else none))
              ops.toList.zipIdx = .error err := hErr
          rw [hWsOk] at hM; cases hM
        · rename_i v hOk
          have hM : List.mapM (fun x : RuntimeOp × Nat =>
              rcaCacheSetFn x.2 x.1 (if rcaRetainedObjCache m2 x.1 = true then persistentFloorIndex else none))
              ops.toList.zipIdx = .ok v := hOk
          rw [hWsOk] at hM; injection hM with hV; subst hV
          by_cases hNPers : needsPersistence = true
          · have hPersOk' : rcaMarkPersistentFn m2.closureDescriptors = .ok mpFn := hMpOk
            change (if needsPersistence = true then _ else _) = _
            simp only [hNPers, ↓reduceIte, hPersOk']
            by_cases hNPF : needsPersistentFloor = true
            · have hPFI : persistentFloorIndex = some (m2.cacheGlobalCount + m2.globals.size) := by
                simp [persistentFloorIndex, hNPF]
              change (match persistentFloorIndex with | some _ => _ | none => _) = _
              simp only [hPFI, m3, res1, hNPF, hNPers, ↓reduceIte, fns1, persistence, rtOps1, extImps1, exps1,
                rcaInstallCacheAwareRewind, rcaAllocFrontierIdx?,
                Bind.bind, Except.bind, pure, Except.pure]
              have hFF : Array.find? (fun x => x.name == ResidentAllocator.frontierName)
                  (Array.map (rcaRewriteFn (List.map (fun x => (x.1, ResidentCache.cacheSetName x.2))
                    (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).toList.zipIdx)) m2.functions ++
                    #[mpFn] ++ ws.toArray) =
                  some (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos)) := by
                simpa [fns1, persistence, hNPers, rewrites, ops] using hFindFrontRes1
              have hRA : (Array.map (rcaRewriteFn (List.map (fun x => (x.1, ResidentCache.cacheSetName x.2))
                    (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).toList.zipIdx)) m2.functions ++
                    #[mpFn] ++ ws.toArray).any (fun x => x.name == ResidentAllocator.rewindName) = true := by
                simpa [fns1, persistence, hNPers, rewrites, ops] using hRewindAnyRes1
              have hNPF' : (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).any
                  (rcaRetainedObjCache m2) = true := hNPF
              rw [hFF, hRA]
              simp only [ResidentAllocator.frontierFunction, Option.bind_some, ↓reduceIte, hMem, hNPF']
              rfl
            · have hNPFF : needsPersistentFloor = false := Bool.eq_false_iff.mpr hNPF
              have hPFI : persistentFloorIndex = none := by simp [persistentFloorIndex, hNPFF]
              change (match persistentFloorIndex with | some _ => _ | none => _) = _
              have hNPFF' : (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).any
                  (rcaRetainedObjCache m2) = false := hNPFF
              simp only [hPFI, m3, res1, hNPFF, hNPers, Bool.false_eq_true, ↓reduceIte,
                fns1, persistence, rtOps1, extImps1, exps1, pure, Except.pure, hMem, hNPFF']
              rfl
          · have hNPersF : needsPersistence = false := Bool.eq_false_iff.mpr hNPers
            change (if needsPersistence = true then _ else _) = _
            simp only [hNPersF, Bool.false_eq_true, ↓reduceIte]
            by_cases hNPF : needsPersistentFloor = true
            · exact absurd (hFloorImpliesPers hNPF) hNPers
            · have hNPFF : needsPersistentFloor = false := Bool.eq_false_iff.mpr hNPF
              have hPFI : persistentFloorIndex = none := by simp [persistentFloorIndex, hNPFF]
              change (match persistentFloorIndex with | some _ => _ | none => _) = _
              have hNPFF' : (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).any
                  (rcaRetainedObjCache m2) = false := hNPFF
              simp only [hPFI, m3, res1, hNPFF, hNPersF, Bool.false_eq_true, ↓reduceIte,
                fns1, persistence, rtOps1, extImps1, exps1, pure, Except.pure, hMem, hNPFF']
              rfl
      unfold rlApplyStep rlTransform; dsimp only; rw [hInt]; rfl
    -- Now prove all postconditions on `m3`!
    have hM3FnsSz : m3.functions.size = fns1.size := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3FnsMap : ∀ (i : Nat) (h1 : i < fns1.size) (h2 : i < m3.functions.size),
        m3.functions[i] =
          if needsPersistentFloor && fns1[i].name == ResidentAllocator.rewindName then
            ResidentAllocator.cacheAwareRewindFunction (m2.cacheGlobalKinds.size + frontPos) (m2.cacheGlobalCount + m2.globals.size)
          else fns1[i] := by
      intro i h1 h2
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3FnsNames : m3.functions.map (·.name) = fns1.map (·.name) := by
      apply Array.ext (by simp [hM3FnsSz])
      intro i h1 h2
      simp only [Array.getElem_map]
      rw [hM3FnsMap i (by simpa [hM3FnsSz] using h1) (by simpa using h1)]
      split
      · next hCond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          rw [hCond.2]; rfl
      · rfl
    have hM3FnsSigs : ∀ (i : Nat) (h1 : i < fns1.size) (h2 : i < m3.functions.size),
        m3.functions[i].name = fns1[i].name ∧ m3.functions[i].signature = fns1[i].signature := by
      intro i h1 h2
      rw [hM3FnsMap i h1 h2]
      split
      · next hCond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          have hEqR := fn_eq_of_name_eq_of_nodup hFns1Nd (Array.getElem_mem h1)
            (Array.mem_toList_iff.mp hRewindInRes1) hCond.2
          rw [hEqR]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    have hM3Mem : m3.memory = some ResidentRuntime.residentMemory := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF, hMem]
    have hM3Init : m3.initializers = m2.initializers := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3CD : m3.closureDispatch = m2.closureDispatch := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3CDesc : m3.closureDescriptors = m2.closureDescriptors := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3DS : m3.dataSegments = m2.dataSegments := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3Rt : m3.runtimeOperations = rtOps1 := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3Imps : m3.imports = rtOps1.mapIdx runtimeImport := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF, hExtEmp]
    have hM3Exps : m3.exports = exps1 := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3FnsGe : m2.functions.size ≤ m3.functions.size := by
      rw [hM3FnsSz]; simp [fns1]
    have hM3Pref : ∀ (i : Nat) (h1 : i < m2.functions.size) (h2 : i < m3.functions.size),
        m3.functions[i].name = m2.functions[i].name ∧ m3.functions[i].signature = m2.functions[i].signature ∧
        (m2.functions[i].name ≠ ResidentAllocator.rewindName →
          (∀ j ∈ m2.functions[i].body, NoRuntimeOpInstr j) → m3.functions[i] = m2.functions[i]) := by
      intro i h1 h2
      have h1' : i < fns1.size := by rw [← hM3FnsSz]; exact h2
      have hFns1At : fns1[i] = rcaRewriteFn rewrites m2.functions[i] := by
        simp only [fns1, Array.append_assoc]
        rw [Array.getElem_append_left (by simp [h1]), Array.getElem_map]
      obtain ⟨hNm, hSig⟩ := hM3FnsSigs i h1' h2
      rw [hFns1At] at hNm hSig
      refine ⟨hNm, hSig, fun hNeR hNR => ?_⟩
      rw [hM3FnsMap i h1' h2, hFns1At]
      have hNeB : ((rcaRewriteFn rewrites m2.functions[i]).name == ResidentAllocator.rewindName) = false :=
        beq_false_of_ne hNeR
      simp only [hNeB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      unfold rcaRewriteFn
      rw [noRuntimeOp_map_runtimeCallMap_id _ _ hMapRca _ hNR]
    have hM3NoRtPres : ∀ f ∈ m2.functions.toList, f.name ≠ ResidentAllocator.rewindName →
        (∀ j ∈ f.body, NoRuntimeOpInstr j) → f ∈ m3.functions.toList := by
      intro f hf hNeR hNR
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
      have hi3 : i < m3.functions.size := Nat.lt_of_lt_of_le hi hM3FnsGe
      rw [← (hM3Pref i hi hi3).2.2 hNeR hNR]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hi3)
    have hM3RtCover : runtimeOperationsCover m3.runtimeOperations (collectRuntimeOps m3.functions) = true := by
      rw [runtimeOperationsCover_iff]
      intro op
      rw [hM3Rt]
      constructor
      · intro hop
        have hHas := ((collectRuntimeOps_nodup_and_mem m3.functions).2 op).mp (Array.mem_toList_iff.mpr hop)
        obtain ⟨fn, hFnIn, i, hi, hHasI⟩ := hHas
        obtain ⟨idx, hIdx, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hFnIn)
        have hIdx1 : idx < fns1.size := hM3FnsSz ▸ hIdx
        rw [hM3FnsMap idx hIdx1 hIdx] at hi
        split at hi
        · exact False.elim (noRuntimeOp_not_hasRuntimeOp i
            ((cacheAwareRewind_noRt_noCacheGlob _ _ 0 (Nat.zero_le _) (Nat.zero_le _)).1 i hi) op hHasI)
        · exact Array.mem_toList_iff.mp (((collectRuntimeOps_nodup_and_mem fns1).2 op).mpr
            ⟨fns1[idx], Array.mem_toList_iff.mpr (Array.getElem_mem hIdx1), i, hi, hHasI⟩)
      · intro hop
        have hHas := ((collectRuntimeOps_nodup_and_mem fns1).2 op).mp (Array.mem_toList_iff.mpr hop)
        obtain ⟨fn, hFnIn, i, hi, hHasI⟩ := hHas
        obtain ⟨idx, hIdx1, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hFnIn)
        have hIdx3 : idx < m3.functions.size := hM3FnsSz.symm ▸ hIdx1
        have hAt := hM3FnsMap idx hIdx1 hIdx3
        cases hC : (needsPersistentFloor && (fns1[idx].name == ResidentAllocator.rewindName)) with
        | true =>
            have hEqR := fn_eq_of_name_eq_of_nodup hFns1Nd (Array.getElem_mem hIdx1)
              (Array.mem_toList_iff.mp hRewindInRes1) (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hC).2)
            rw [hEqR] at hi
            exact False.elim (noRuntimeOp_not_hasRuntimeOp i
              (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
                (ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos))
                (by unfold ResidentAllocator.functions; simp) i hi) op hHasI)
        | false =>
            rw [hC] at hAt; simp only [Bool.false_eq_true, ↓reduceIte] at hAt
            exact Array.mem_toList_iff.mp (((collectRuntimeOps_nodup_and_mem m3.functions).2 op).mpr
              ⟨m3.functions[idx], Array.mem_toList_iff.mpr (Array.getElem_mem hIdx3), i, hAt.symm ▸ hi, hHasI⟩)
    have hM3ExpSpec : firstDuplicateIndexed? m3.exports = none ∧
        ∀ e, e ∈ m3.exports.toList ↔ e ∈ m2.exports.toList ∨ e ∈ rewrites.map (·.2) := by
      rw [hM3Exps]
      have hEq : exps1 = (rewrites.map (·.2)).foldl addUnique m2.exports := by
        simp only [exps1, List.foldl_map]
      rw [hEq]
      exact foldl_addUnique_nodup_and_mem (rewrites.map (·.2)) m2.exports hFacts.exportsNodup
    have hM3ExpSub : ∀ e ∈ m2.exports.toList, e ∈ m3.exports.toList :=
      fun e he => (hM3ExpSpec.2 e).mpr (Or.inl he)
    have hM3ExpMem := hM3ExpSpec.2
    have hM3FamFns : ∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14 := by
      intro fn hfn
      have hInNm : fn.name ∈ (m3.functions.map (·.name)).toList :=
        by rw [Array.toList_map]; exact List.mem_map.mpr ⟨fn, hfn, rfl⟩
      rw [hM3FnsNames, Array.toList_map] at hInNm
      obtain ⟨g, hg, hNmEq⟩ := List.mem_map.mp hInNm
      rw [← hNmEq]
      have hg' : g ∈ (m2.functions.map (rcaRewriteFn rewrites)).toList ∨ g ∈ (persistence ++ ws.toArray).toList := by
        simpa [fns1, Array.append_assoc, Array.toList_append, List.mem_append] using hg
      rcases hg' with hM | hA
      · rw [Array.toList_map] at hM
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hM
        exact Nat.le_trans (hFamFns f0 hf0) (by omega)
      · exact Nat.le_of_eq (hAddedNames g hA)
    have hM3FamExps : ∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14 := by
      intro e he
      rcases (hM3ExpMem e).mp he with hOld | hNew
      · exact Nat.le_trans (hFamExps e hOld) (by omega)
      · obtain ⟨⟨op, nm⟩, hIn, rfl⟩ := List.mem_map.mp hNew
        obtain ⟨⟨op', ord⟩, _, hEq⟩ := List.mem_map.mp hIn
        have hNmEq : nm = ResidentCache.cacheSetName ord := (Prod.mk.inj hEq).2.symm
        rw [hNmEq]; exact Nat.le_of_eq (coreFamilyOfName_cacheSet ord)
    -- Call signatures & globals of `m3`
    have hM3FnsNd : (m3.functions.map (·.name)).toList.Nodup := by
      rw [hM3FnsNames]; exact hFns1Nd
    have ⟨hM3IdxRt, hM3IdxDecl, hM3Call⟩ := checkIndex_eq_of_runtimeImports m3 (hM3Rt ▸ hM3Imps) hM3FnsNd
    have hM3DeclSig : ∀ fn ∈ m3.functions.toList,
        m3.checkIndex.callSignature? (.declaration fn.name) = some fn.signature := by
      intro fn hfn
      rw [hM3IdxDecl, ← Array.find?_toList]
      cases hF : m3.functions.toList.find? (·.name == fn.name) with
      | none =>
          have hFalse := List.find?_eq_none.mp hF fn hfn; simp at hFalse
      | some g =>
          have hGMem := List.mem_of_find?_eq_some hF
          have hGNm : g.name = fn.name := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == fn.name) hF)
          have hGEq := fn_eq_of_name_eq_of_nodup hM3FnsNd
            (Array.mem_toList_iff.mp hGMem) (Array.mem_toList_iff.mp hfn) hGNm
          rw [hGEq]; rfl
    have hM3DeclMono : ∀ c s, m2.checkIndex.callSignature? (.declaration c) = some s →
        m3.checkIndex.callSignature? (.declaration c) = some s := by
      intro c s hc
      rw [hM2IdxDecl, ← Array.find?_toList] at hc
      cases hF : m2.functions.toList.find? (·.name == c) with
      | none => simp [hF] at hc
      | some g =>
          simp only [hF, Option.map_some, Option.some.injEq] at hc
          have hGNm : g.name = c := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == c) hF)
          obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF))
          have hi3 : i < m3.functions.size := Nat.lt_of_lt_of_le hi hM3FnsGe
          have hP := hM3Pref i hi hi3
          rw [← hGNm, ← hAt, ← hP.1, ← hc, ← hAt, ← hP.2.1]
          exact hM3DeclSig m3.functions[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi3))
    have hM3InitValid : m3.lazyCacheInitializersValid = true := by
      have hV := lazyCacheInitializersValid_of_validateModule hVal
      unfold Module.lazyCacheInitializersValid at hV ⊢
      rw [hM3Init]
      simp only [Bool.and_eq_true] at hV ⊢
      refine ⟨hV.1, ?_⟩
      rw [← Array.all_toList, List.all_eq_true] at hV ⊢
      intro init hInit
      have h2 := hV.2 init hInit
      cases hS2 : m2.callSignature? (.declaration init) with
      | none => rw [hS2] at h2; cases h2
      | some sig =>
          rw [hS2] at h2
          have hS2' : m2.checkIndex.callSignature? (.declaration init) = some sig := by
            rw [← hM2Call]; exact hS2
          have hS3' := hM3DeclMono init sig hS2'
          have hS3 : m3.callSignature? (.declaration init) = some sig := by
            rw [hM3Call]; exact hS3'
          rw [hS3]; exact h2
    have hM3CK : m3.cacheGlobalKinds = m2.cacheGlobalKinds := by
      rw [cacheGlobalKinds_eq_foldl m3, cacheGlobalKinds_eq_foldl m2, hM3Init]
      have hEqFn : ∀ init ∈ m2.initializers.toList,
          m3.callSignature? (.declaration init) = m2.callSignature? (.declaration init) := by
        intro init hInit
        obtain ⟨sig, hS2', _, _⟩ := hFacts.initializersValid init hInit
        have hS2 : m2.callSignature? (.declaration init) = some sig := by
          rw [hM2Call]; exact hS2'
        have hS3 : m3.callSignature? (.declaration init) = some sig := by
          rw [hM3Call]; exact hM3DeclMono init sig hS2'
        rw [hS2, hS3]
      have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
          (∀ init ∈ xs, m3.callSignature? (.declaration init) = m2.callSignature? (.declaration init)) →
          xs.foldl (fun ks init => match m3.callSignature? (.declaration init) with
            | some sig => match sig.results[0]? with | some k => (ks.push .uint32).push k | none => ks
            | none => ks) acc =
          xs.foldl (fun ks init => match m2.callSignature? (.declaration init) with
            | some sig => match sig.results[0]? with | some k => (ks.push .uint32).push k | none => ks
            | none => ks) acc := by
        intro xs; induction xs with
        | nil => intro acc _; rfl
        | cons hd tl ih =>
            intro acc hE
            simp only [List.foldl_cons, hE hd List.mem_cons_self]
            exact ih _ fun z hz => hE z (List.mem_cons_of_mem _ hz)
      exact hGo m2.initializers.toList #[] hEqFn
    have hM3GlobMono : ∀ (idx : Nat) (k : AbiKind),
        m2.globalKinds[idx]? = some k → m3.globalKinds[idx]? = some k := by
      intro idx k hG
      unfold Module.globalKinds at hG ⊢
      rw [hM3CK]
      have hGM : ∀ j, j < m2.globals.size → m3.globals[j]? = m2.globals[j]? := by
        intro j hj
        by_cases hNPF : needsPersistentFloor = true
        · simp only [m3, res1, hNPF, ↓reduceIte, Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]
        · simp only [m3, res1, hNPF, Bool.false_eq_true, ↓reduceIte]
      simp only [Array.getElem?_append] at hG ⊢
      split at hG
      · next hLt => simp only [hLt, ↓reduceIte]; exact hG
      · next hGe =>
          simp only [hGe, ↓reduceIte, Array.getElem?_map] at hG ⊢
          cases hJ : m2.globals[idx - m2.cacheGlobalKinds.size]? with
          | none => rw [hJ] at hG; cases hG
          | some g =>
              rw [hGM _ (Array.getElem?_eq_some_iff.mp hJ).1, hJ]
              simpa [hJ] using hG
    -- Shape validation of `m3`
    have hM3Shape : validateModuleShapeWithIndex m3.checkIndex m3 = .ok () := by
      apply (moduleShapeFacts_iff m3).mpr
      have hFnNamesNoDup : firstDuplicateIndexed? (m3.functions.map (·.name)) = none :=
        firstDuplicateIndexed?_none_of_nodup_poly _ hM3FnsNd
      have hM3GlobsValid : ∀ g ∈ m3.globals.toList, g.kind.valueType = g.init.valueType := by
        intro g hg
        have hg' : g ∈ m2.globals.toList ∨ g = rprHeapStartGlobal := by
          by_cases hNPF : needsPersistentFloor = true
          · simp only [m3, res1, hNPF, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hg
            exact hg
          · simp only [m3, res1, hNPF, ↓reduceIte] at hg; exact Or.inl hg
        rcases hg' with hOld | rfl
        · exact hFacts.globalsValid g hOld
        · rfl
      refine ⟨hFnNamesNoDup,
        (by rw [hM3CD]; exact hFacts.closureDispatchNodup),
        (by rw [hM3CDesc]; exact hFacts.closureDescriptorsNodup),
        (fun op hop => by rw [hM3CD, hM3CDesc]; exact hFacts.rtOpsClosures op (hRt1Spec op (hM3Rt ▸ hop)).1),
        runtimeOperationsValid_of_cover _ _ _ _ hM3RtCover,
        (validateOperations_iff _ 0).mpr (fun op hop => (validateOperations_iff _ 0).mp hFacts.rtOpsValid op (hRt1Spec op (hM3Rt ▸ hop)).1),
        (by rw [hM3Imps, hM3Rt]; exact validateImportPrefix_runtime_refl _),
        (by rw [hM3Imps]; exact runtimeImports_keys_nodup _ (collectRuntimeOps_nodup_and_mem fns1).1),
        (by rw [hM3Imps]; exact runtimeImports_names_nodup _),
        (by rw [hM3Imps, runtimeImports_filterMap_decl, Array.empty_append]; exact hFnNamesNoDup),
        hM3ExpSpec.1, ?_,
        (by rw [hM3Mem]; intro h; cases h),
        ?_,
        (by rw [hM3Init]; exact hFacts.initializersNodup),
        (fun init hInit => by
          rw [hM3Init] at hInit
          obtain ⟨sig, hS, hP, hR⟩ := hFacts.initializersValid init hInit
          exact ⟨sig, hM3DeclMono init sig hS, hP, hR⟩),
        hM3GlobsValid⟩
      · intro e he
        rcases (hM3ExpMem e).mp he with hOld | hNew
        · have hIn2 := hFacts.exportsInFns e hOld
          obtain ⟨f, hf, hNm⟩ := List.mem_map.mp (Array.toList_map ▸ hIn2)
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
          have hi3 : i < m3.functions.size := Nat.lt_of_lt_of_le hi hM3FnsGe
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨m3.functions[i], Array.mem_toList_iff.mpr (Array.getElem_mem hi3), (hM3Pref i hi hi3).1 ▸ hNm⟩
        · obtain ⟨⟨op, nm⟩, hIn, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨⟨op', ord⟩, hZIn, hEq⟩ := List.mem_map.mp hIn
          have hNmEq : nm = ResidentCache.cacheSetName ord := (Prod.mk.inj hEq).2.symm
          obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hZIn
          have hk' : k < ops.size := by simpa using hk
          rw [List.getElem_zipIdx] at hAt
          have hOrdEq : ord = k := by simpa using (Prod.mk.inj hAt).2.symm
          have hIdxLt : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k < fns1.size := by
            simp only [fns1, Array.size_append, List.size_toArray]; omega
          have hIdxLt3 : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k < m3.functions.size :=
            hM3FnsSz ▸ hIdxLt
          rw [Array.toList_map]
          refine List.mem_map.mpr ⟨m3.functions[(m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k],
            Array.mem_toList_iff.mpr (Array.getElem_mem hIdxLt3), ?_⟩
          rw [(hM3FnsSigs _ hIdxLt hIdxLt3).1]
          simp only [fns1, Array.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          rw [List.getElem_toArray, (hWsAt k hk' (by omega)).1, hNmEq, hOrdEq]
      · intro mem hMemEq
        rw [hM3Mem] at hMemEq; injection hMemEq with hEqM; subst hEqM
        have hM2MemV := hFacts.memValid ResidentRuntime.residentMemory hMem
        refine ⟨hM2MemV.1, hM2MemV.2.1, ?_, fun seg hseg => hM2MemV.2.2.2 seg (hM3DS ▸ hseg)⟩
        intro en hEn
        have hEnEq : en = "memory" := by
          unfold ResidentRuntime.residentMemory at hEn; injection hEn with h; exact h.symm
        subst hEnEq
        cases hA : m3.exports.any (·.toString == "memory") with
        | false => rfl
        | true =>
            obtain ⟨idx, hIdx, hEq⟩ := Array.any_eq_true.mp hA
            rcases (hM3ExpMem m3.exports[idx]).mp (Array.mem_toList_iff.mpr (Array.getElem_mem hIdx)) with hOld | hNew
            · have h2F := hM2MemV.2.2.1 "memory" rfl
              obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hOld)
              have hT : m2.exports.any (·.toString == "memory") = true :=
                Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact hEq⟩
              rw [hT] at h2F; cases h2F
            · obtain ⟨⟨op, nm⟩, hIn, hNm⟩ := List.mem_map.mp hNew
              obtain ⟨⟨op', ord⟩, _, hP⟩ := List.mem_map.mp hIn
              have hNmEq : m3.exports[idx] = ResidentCache.cacheSetName ord := by
                rw [← hNm]; exact (Prod.mk.inj hP).2.symm
              exact False.elim (coreFamilyOfName_ne_memory
                (by rw [hNmEq, coreFamilyOfName_cacheSet ord]; omega) (beq_iff_eq.mp hEq))
    -- Function validation of `m3`
    have hM3FnsVal : ∀ fn ∈ m3.functions.toList, validateFunctionWithIndex m3.checkIndex m3 fn = .ok () := by
      intro fn hfn
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
      have hi1 : i < fns1.size := hM3FnsSz ▸ hi
      rw [hM3FnsMap i hi1 hi]
      split
      · next hCond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          have hNPF : needsPersistentFloor = true := hCond.1
          have hFrontG3 : m3.globalKinds[m2.cacheGlobalKinds.size + frontPos]? = some .uint32 := by
            apply hM3GlobMono
            unfold Module.globalKinds
            rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                Array.getElem?_map, hFrontGlob]; rfl
          have hFloorG3 : m3.globalKinds[m2.cacheGlobalCount + m2.globals.size]? = some .uint32 := by
            unfold Module.globalKinds
            rw [hM3CK, Array.getElem?_append_right (by rw [hCKSz2]; exact Nat.le_add_right _ _)]
            simp only [hCKSz2, Nat.add_sub_cancel_left, Array.getElem?_map, m3, res1, hNPF, ↓reduceIte,
              Array.getElem?_push, Nat.lt_irrefl, beq_self_eq_true]; rfl
          exact validateFunction_cacheAwareRewind m3 (m2.cacheGlobalKinds.size + frontPos)
            (m2.cacheGlobalCount + m2.globals.size) (by rw [hM3Mem]; rfl) hFrontG3 hFloorG3
      · next hNotCond =>
        by_cases hLtM2 : i < m2.functions.size
        · have hFns1At : fns1[i] = rcaRewriteFn rewrites m2.functions[i] := by
            simp only [fns1, Array.append_assoc]
            rw [Array.getElem_append_left (by simp [hLtM2]), Array.getElem_map]
          rw [hFns1At]
          apply validateFunction_runtimeCallMap _ _ hMapRca m2 m3 m2.functions[i]
          · intro _; rw [hM3Mem]; rfl
          · exact hM3GlobMono
          · exact hM3DeclMono
          · intro op s hHas hNone hSig2
            have hInM2 : op ∈ m2.runtimeOperations.toList :=
              Array.mem_toList_iff.mpr (hM2Cover.1 op (Array.mem_toList_iff.mp ((hM2RtMem op).mpr
                ⟨m2.functions[i], Array.mem_toList_iff.mpr (Array.getElem_mem hLtM2), hHas⟩)))
            have hInM3 : op ∈ m3.runtimeOperations.toList := by
              rw [hM3Rt]
              exact ((collectRuntimeOps_nodup_and_mem fns1).2 op).mpr
                ⟨fns1[i], Array.mem_toList_iff.mpr (Array.getElem_mem hi1),
                  by rw [hFns1At]; exact (hasRuntimeOp_map_runtimeCallMap_iff _ _ hMapRca op m2.functions[i].body).mpr ⟨hNone, hHas⟩⟩
            rw [hM2IdxRt] at hSig2; simp only [hInM2, ↓reduceIte, Option.some.injEq] at hSig2
            rw [hM3IdxRt]; simp [hInM3, hSig2]
          · intro op nm s hHas hSome hSig2
            have hInM2 : op ∈ m2.runtimeOperations.toList :=
              Array.mem_toList_iff.mpr (hM2Cover.1 op (Array.mem_toList_iff.mp ((hM2RtMem op).mpr
                ⟨m2.functions[i], Array.mem_toList_iff.mpr (Array.getElem_mem hLtM2), hHas⟩)))
            rw [hM2IdxRt] at hSig2; simp only [hInM2, ↓reduceIte, Option.some.injEq] at hSig2
            rw [hRewFind op] at hSome
            split at hSome
            · next hInOps =>
                have hNmEq : nm = ResidentCache.cacheSetName (ops.toList.idxOf op) := (Option.some.inj hSome).symm
                let k := ops.toList.idxOf op
                have hk : k < ops.size := by simpa [k] using List.idxOf_lt_length_iff.mpr hInOps
                have hOpsK : ops[k] = op :=
                  (Array.getElem_toList hk).symm.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hInOps))
                have hIdxLt : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k < fns1.size := by
                  simp only [fns1, Array.size_append, List.size_toArray]; omega
                have hIdxLt3 : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k < m3.functions.size :=
                  hM3FnsSz ▸ hIdxLt
                have hS := hM3DeclSig m3.functions[(m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k]
                  (Array.mem_toList_iff.mpr (Array.getElem_mem hIdxLt3))
                obtain ⟨hNm3, hSig3⟩ := hM3FnsSigs _ hIdxLt hIdxLt3
                rw [hNm3, hSig3] at hS
                simp only [fns1, Array.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                  List.getElem_toArray] at hS
                rw [(hWsAt k hk (by omega)).1, (hWsAt k hk (by omega)).2.1, hOpsK] at hS
                rw [hNmEq, ← hSig2]; exact hS
            · cases hSome
          · exact validateFunction_ok_of_validateModule m2 m2.functions[i] hVal (Array.getElem_mem_toList hLtM2)
        · have hFrontSig3 : m3.checkIndex.callSignature? (.declaration ResidentAllocator.frontierName) =
              some (ResidentAllocator.frontierFunction 0).signature := by
            have hIn3 := hM3NoRtPres _ hFrontFnIn (by dsimp only [ResidentAllocator.frontierFunction]; decide)
              (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
                (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos))
                (by unfold ResidentAllocator.functions; simp))
            exact hM3DeclSig _ hIn3
          have hMpSig3 : needsPersistence = true →
              m3.checkIndex.callSignature? (.declaration rcaMarkPersistentName) =
                some { params := #[.tobject], results := #[] } := by
            intro hNP
            have hIdxLt : m2.functions.size < fns1.size := by
              simp only [fns1, persistence, hNP, ↓reduceIte, Array.size_append, Array.size_map, List.size_toArray,
                List.length_cons, List.length_nil]
              omega
            have hIdxLt3 : m2.functions.size < m3.functions.size := hM3FnsSz ▸ hIdxLt
            have hS := hM3DeclSig m3.functions[m2.functions.size] (Array.mem_toList_iff.mpr (Array.getElem_mem hIdxLt3))
            obtain ⟨hNm3, hSig3⟩ := hM3FnsSigs _ hIdxLt hIdxLt3
            rw [hNm3, hSig3] at hS
            have hAt : fns1[m2.functions.size] = mpFn := by
              simp only [fns1, persistence, hNP, ↓reduceIte]
              rw [Array.getElem_append_left (by simp), Array.getElem_append_right (by simp)]
              simp
            rw [hAt, hMpNm] at hS
            have hSigEq : mpFn.signature = { params := #[.tobject], results := #[] } := by
              simp [Function.signature, hMpP, hMpR]
            rw [hSigEq] at hS; exact hS
          by_cases hLtP : i < (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
          · have hNP : needsPersistence = true := by
              cases hN : needsPersistence with
              | true => rfl
              | false => simp [persistence, hN] at hLtP; omega
            have hFns1At : fns1[i] = mpFn := by
              simp only [fns1, persistence, hNP, ↓reduceIte] at hLtP ⊢
              rw [Array.getElem_append_left hLtP, Array.getElem_append_right (by simp; omega)]
              have hEq0 : i - (m2.functions.map (rcaRewriteFn rewrites)).size = 0 := by simp at hLtP ⊢; omega
              simp [hEq0]
            rw [hFns1At]
            exact validateFunction_markPersistent m3 m2.closureDescriptors mpFn
              (by rw [hM3Mem]; rfl) (hMpSig3 hNP) hFrontSig3 hMpOk
          · let k := i - (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
            have hk : k < ops.size := by
              have hSz1 : fns1.size = (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + ws.length := by
                simp only [fns1, Array.size_append, List.size_toArray]
              omega
            have hFns1At : fns1[i] = ws[k]'(by omega) := by
              simp only [fns1]
              rw [Array.getElem_append_right (Nat.le_of_not_lt hLtP), List.getElem_toArray]
            rw [hFns1At]
            obtain ⟨initName, val, hOpEq, _, _⟩ := hOpsSpec ops[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk))
            have hWsK := (hWsAt k hk (by omega)).2.2.2.2
            have hWsK' : rcaCacheSetFn k (.cacheSet initName val)
                (if rcaRetainedObjCache m2 ops[k] then persistentFloorIndex else none) = .ok (ws[k]'(by omega)) := by
              simpa [hOpEq] using hWsK
            refine validateFunction_cacheSet m3 k initName val _ _ (by rw [hM3Mem]; rfl) ?_ ?_ ?_ hWsK'
            · intro hSome
              split at hSome
              · next hRet =>
                  unfold rcaRetainedObjCache at hRet; rw [hOpEq] at hRet
                  exact (Bool.and_eq_true _ _ |>.mp hRet).1
              · cases hSome
            · intro hObj
              have hNP : needsPersistence = true :=
                Array.any_eq_true.mpr ⟨k, hk, by rw [hOpEq]; exact hObj⟩
              exact hMpSig3 hNP
            · intro idx hIdx
              split at hIdx
              · next hRet =>
                  simp only [persistentFloorIndex] at hIdx
                  split at hIdx
                  · next hNPF =>
                      have hIdxEq : idx = m2.cacheGlobalCount + m2.globals.size := (Option.some.inj hIdx).symm
                      subst hIdxEq
                      refine ⟨hFrontSig3, ?_⟩
                      unfold Module.globalKinds
                      rw [hM3CK, Array.getElem?_append_right (by rw [hCKSz2]; exact Nat.le_add_right _ _)]
                      simp only [hCKSz2, Nat.add_sub_cancel_left, Array.getElem?_map, m3, res1, hNPF, ↓reduceIte,
                        Array.getElem?_push, Nat.lt_irrefl, beq_self_eq_true]; rfl
                  · cases hIdx
              · cases hIdx
    have hM3Val : validateModule m3 = .ok () := by
      unfold validateModule
      simp only [Bind.bind, Except.bind, hM3Shape]
      have hInitOk : validateLazyCacheInitializers m3 = .ok () := by
        unfold validateLazyCacheInitializers; simp [hM3InitValid, pure, Except.pure]
      rw [hInitOk]; dsimp only
      have hGo : ∀ (xs : List Function),
          (∀ fn ∈ xs, validateFunctionWithIndex m3.checkIndex m3 fn = .ok ()) →
          xs.foldlM (fun _ fn => validateFunctionWithIndex m3.checkIndex m3 fn) PUnit.unit = .ok PUnit.unit := by
        intro xs hX; induction xs with
        | nil => rfl
        | cons a tl ih =>
            rw [List.foldlM_cons, hX a List.mem_cons_self]
            exact ih fun b hb => hX b (List.mem_cons_of_mem _ hb)
      simpa [Array.forM, Array.foldlM_toList] using hGo m3.functions.toList hM3FnsVal
    -- `CacheGlobalsBacked m3`
    have hM3Cache : CacheGlobalsBacked m3 := by
      intro fn hfn
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hfn
      have hi1 : i < fns1.size := hM3FnsSz ▸ hi
      rw [hM3FnsMap i hi1 hi]
      split
      · apply cacheGlobalBacked_of_noCacheGlobal
        have hCC3 : m3.cacheGlobalCount = m2.cacheGlobalCount := by simp [Module.cacheGlobalCount, hM3Init]
        rw [hCC3]
        exact (cacheAwareRewind_noRt_noCacheGlob _ _ _ (by omega) (by omega)).2
      · by_cases hLtM2 : i < m2.functions.size
        · have hFns1At : fns1[i] = rcaRewriteFn rewrites m2.functions[i] := by
            simp only [fns1, Array.append_assoc]
            rw [Array.getElem_append_left (by simp [hLtM2]), Array.getElem_map]
          rw [hFns1At]
          exact cacheGlobalBacked_map_runtimeCallMap _ _ hMapRca m2 m3 m2.functions[i].name
            (functionCalls m2.functions[i] []) (functionCalls (rcaRewriteFn rewrites m2.functions[i]) [])
            m2.functions[i].body hM3Init
            (fun c hc => mem_foldl_instructionCalls_of_runtimeCallMap _ _ hMapRca m2.functions[i].body c hc)
            (hCache m2.functions[i] (Array.getElem_mem hLtM2))
        · apply cacheGlobalBacked_of_noCacheGlobal
          have hCC3 : m3.cacheGlobalCount = m2.cacheGlobalCount := by simp [Module.cacheGlobalCount, hM3Init]
          rw [hCC3]
          by_cases hLtP : i < (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
          · have hNP : needsPersistence = true := by
              cases hN : needsPersistence with
              | true => rfl
              | false => simp [persistence, hN] at hLtP; omega
            have hFns1At : fns1[i] = mpFn := by
              simp only [fns1, persistence, hNP, ↓reduceIte] at hLtP ⊢
              rw [Array.getElem_append_left hLtP, Array.getElem_append_right (by simp; omega)]
              have hEq0 : i - (m2.functions.map (rcaRewriteFn rewrites)).size = 0 := by simp at hLtP ⊢; omega
              simp [hEq0]
            rw [hFns1At]; exact hMpNC
          · let k := i - (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
            have hk : k < ops.size := by
              have hSz1 : fns1.size = (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + ws.length := by
                simp only [fns1, Array.size_append, List.size_toArray]
              omega
            have hFns1At : fns1[i] = ws[k]'(by omega) := by
              simp only [fns1]
              rw [Array.getElem_append_right (Nat.le_of_not_lt hLtP), List.getElem_toArray]
            rw [hFns1At]; exact (hWsAt k hk (by omega)).2.2.2.1
    have hM3FrontLt : frontPos < m3.globals.size := by
      by_cases hNPF : needsPersistentFloor = true
      · simp [m3, res1, hNPF]; omega
      · simp [m3, res1, hNPF, hFrontLt]
    have hM3FrontGlob : m3.globals[frontPos]? = some rprHeapStartGlobal := by
      by_cases hNPF : needsPersistentFloor = true
      · simp only [m3, res1, hNPF, ↓reduceIte, Array.getElem?_push_lt hFrontLt]
        rw [← Array.getElem?_eq_getElem hFrontLt]; exact hFrontGlob
      · simp only [m3, res1, hNPF, Bool.false_eq_true, ↓reduceIte, hFrontGlob]
    have hOnceNoRt : ∀ x ∈ rrcIncOnceFn.body, NoRuntimeOpInstr x :=
      fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp (by decide +kernel) x hx)
    obtain ⟨df, hDfIn2, hDfNm, hDfSig⟩ := hDecIn
    obtain ⟨dfI, hDfI, hDfAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hDfIn2)
    have hDfIn3 : ∃ df' ∈ m3.functions.toList, df'.name = ResidentRelease.decrementOnceName ∧
        df'.signature = { params := #[.tobject, .uint32], results := #[] } := by
      have hi3 : dfI < m3.functions.size := Nat.lt_of_lt_of_le hDfI hM3FnsGe
      exact ⟨m3.functions[dfI], Array.mem_toList_iff.mpr (Array.getElem_mem hi3),
        by rw [(hM3Pref dfI hDfI hi3).1, hDfAt, hDfNm],
        by rw [(hM3Pref dfI hDfI hi3).2.1, hDfAt, hDfSig]⟩
    have hM3NewFam : ∀ i (h1 : m2.functions.size ≤ i) (h2 : i < m3.functions.size),
        1 ≤ coreFamilyOfName m3.functions[i].name := by
      intro i h1 h2
      have hi1 : i < fns1.size := hM3FnsSz ▸ h2
      rw [(hM3FnsSigs i hi1 h2).1]
      by_cases hLtP : i < (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
      · have hNP : needsPersistence = true := by
          cases hN : needsPersistence with
          | true => rfl
          | false => simp [persistence, hN] at hLtP; omega
        have hAt : fns1[i] = mpFn := by
          have hMapSz : (m2.functions.map (rcaRewriteFn rewrites)).size = m2.functions.size := Array.size_map ..
          simp only [fns1, persistence, hNP, ↓reduceIte] at hLtP ⊢
          rw [Array.getElem_append_left hLtP, Array.getElem_append_right (by omega)]
          have hEq0 : i - (m2.functions.map (rcaRewriteFn rewrites)).size = 0 := by
            simp only [Array.size_append, List.size_toArray, List.length_singleton] at hLtP
            omega
          simp [hEq0]
        rw [hAt, hMpNm]; show 1 ≤ coreFamilyOfName rcaMarkPersistentName; decide +kernel
      · let k := i - (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
        have hWL := hWsLen
        have hMSz : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size =
            (m2.functions.map (rcaRewriteFn rewrites)).size + persistence.size := Array.size_append ..
        have hk : k < ops.size := by
          simp only [fns1, Array.size_append, List.size_toArray] at hi1; omega
        have hAt : fns1[i] = ws[k]'(by omega) := by
          simp only [fns1]; rw [Array.getElem_append_right (Nat.le_of_not_lt hLtP), List.getElem_toArray]
        rw [hAt, (hWsAt k hk (by omega)).1, coreFamilyOfName_cacheSet k]; omega
    refine ⟨m3, floorPos?, hStepOk, hM3Val, hM3Cache, hM3Mem, hM3Rt ▸ hM3Imps, hM3Init, hM3CD, hM3CDesc, hM3DS,
      hM3FnsGe, hM3Pref, hM3NewFam, hM3ExpSub, hM3FamFns, hM3FamExps, hM3Rt ▸ hRt1Spec,
      hM3Rt ▸ (collectRuntimeOps_nodup_and_mem fns1).1, hM3FrontLt, hM3FrontGlob, ?_, ?_, ?_, ?_, ?_, ?_, hDfIn3, ?_⟩
    · rw [hM3CK]; exact hM3NoRtPres _ hFrontFnIn (by dsimp only [ResidentAllocator.frontierFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · rw [hM3CK]; exact hM3NoRtPres _ hSetFrontFnIn (by dsimp only [ResidentAllocator.setFrontierFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.setFrontierFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · rw [hM3CK]; exact hM3NoRtPres _ hAllocFnIn (by dsimp only [ResidentAllocator.allocateFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.allocateFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · rw [hM3CK]; exact hM3NoRtPres _ hRecFnIn (by dsimp only [ResidentAllocator.recycleFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.recycleFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · rw [hM3CK]; exact hM3NoRtPres _ hOomFnIn (by dsimp only [ResidentAllocator.oomTrapFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.oomTrapFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · exact hM3NoRtPres _ hOnceIn (by decide) hOnceNoRt
    · simp only [floorPos?]
      by_cases hNPF : needsPersistentFloor = true
      · simp only [hNPF, ↓reduceIte]
        refine ⟨by simp [m3, res1, hNPF], Nat.ne_of_gt hFrontLt,
          by simp [m3, res1, hNPF, Array.getElem?_push], ?_⟩
        rw [hM3CK, hCKSz2]
        obtain ⟨ri, hRi, hRiAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRewindInRes1)
        have hRi3 : ri < m3.functions.size := hM3FnsSz ▸ hRi
        have hAt3 := hM3FnsMap ri hRi hRi3
        rw [hRiAt] at hAt3
        simp only [hNPF, ResidentAllocator.rewindFunction, beq_self_eq_true,
          Bool.and_self, ↓reduceIte, hCKSz2] at hAt3
        rw [← hAt3]
        exact Array.mem_toList_iff.mpr (Array.getElem_mem hRi3)
      · simp only [hNPF, ↓reduceIte]
        have hM3Eq : m3 = res1 := by simp [m3, hNPF]
        rw [hM3CK, hM3Eq]
        exact hRewindInRes1

end Fir.Compiler.LinkCoverageGeneral
