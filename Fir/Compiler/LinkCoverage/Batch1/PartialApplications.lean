import Fir.Compiler.LinkCoverage.Batch1.Eligible
import Fir.Compiler.LinkCoverage.Batch1.State
import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! The linking step for partial applications. -/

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

open Lean Elab Command in
run_cmd do
  let priv := mkPrivateNameCore `Fir.Compiler.LinkCoverage.BuilderChecks
    `Fir.Compiler.LinkCoverageGeneral.FirstFailure.targetBounds
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ `targetBounds) priv

open FirstFailure in
/-- Stage 8 → 9 checks each helper and each rewrite in order. -/
theorem plan1_step_partialApplications_checked
    (m pm8 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (checked : CheckedAt m pm8 .partialApplications)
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
  -- Evaluate `keys.mapIdxM`
  let keyStep : Nat → rcaHelperKey → Except ResidentClosureAllocation.LinkError rcaBinding := fun ordinal key => do
    let name := ResidentClosureAllocation.partialApplicationName ordinal
    if impDecls.contains name || fnNames.contains name || expNames.contains name then
      throw (.reservedDeclaration name)
    let function ← ResidentClosureAllocation.partialApplicationFunction descriptorIndices ordinal (rcaHKFields key) (rcaHKResult key)
    return rcaBindingMk key name function
  have noKeys : CoreLinkableModule m ∨ AllocationSafe (keys.mapIdxM keyStep) := by
    rcases checked with core | no
    · exact .inl core
    right
    have avoid : AllocationSafe (ResidentClosureAllocation.internalizePartialApplications pm8 false) := by
      rintro e fail ⟨k,n,hk⟩
      exact no k n ⟨_,fail,hk⟩
    unfold ResidentClosureAllocation.internalizePartialApplications at avoid
    simp only [Bool.false_eq_true,hHasAlloc,hMemEq,↓reduceIte] at avoid
    exact checkedBind avoid
  -- Build bindings via `keys.mapIdxM`
  have hBuildKey : ∀ (ord : Nat) (key : rcaHelperKey), key ∈ keys.toList →
      (CoreLinkableModule m ∨ AllocationSafe (keyStep ord key)) →
      ∃ fn : Function,
        ResidentClosureAllocation.partialApplicationFunction descriptorIndices ord (rcaHKFields key) (rcaHKResult key) = .ok fn ∧
        fn.name = ResidentClosureAllocation.partialApplicationName ord ∧
        fn.signature = { params := rcaHKFields key ++ #[.uint32, .uint32], results := #[rcaHKResult key] } ∧
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧
        (∀ i ∈ fn.body, NoRuntimeOpInstr i) := by
    intro ord key hKIn noKey
    obtain ⟨op, hOpIn, hKeyEq⟩ := hKeysProps.2.1 key hKIn
    simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
    have hInM := plan1State_rtOpsSub_of_ne_inc hSt8 op hOpIn.1
      (by intro hEq; subst hEq; simp [ResidentClosureAllocation.isPartialApplication] at hOpIn)
    have wf := abiWellFormed_of_validateOperations m.runtimeOperations.toList 0 hFacts.rtOpsValid op hInM
    cases op with
    | partialApply tgt arity fixed fields res =>
        simp only [rcaHelperKey?, Option.some.injEq] at hKeyEq; subst hKeyEq
        have hResObj : res.isObjectLike = true := (Bool.and_eq_true _ _ |>.mp wf).2
        have hDIn : fields ∈ pm8.closureDescriptors.toList := by
          rw [hSt8.closureDescriptorsSame]; exact (hFacts.rtOpsClosures _ hInM).2 fields rfl
        obtain ⟨dIdx, hDLt, hDGet⟩ := hDescIdx fields hDIn
        have bounds : dIdx < UInt32.size ∧ fields.size < UInt32.size ∧
            (Concrete.ClosureLayout.ofCaptures fields).allocationBytes < UInt32.size := by
          rcases noKey with core | no
          · have sz := core.2.2.1
            rw [← hSt8.closureDescriptorsSame] at sz
            exact ⟨by omega,(core.1 _ (Array.mem_toList_iff.mp hInM)).2.2⟩
          obtain ⟨hi,hf,he⟩ := hSetsFresh ord
          dsimp only [keyStep] at no
          simp only [hi,hf,he,Bool.or_self,Bool.false_eq_true,↓reduceIte] at no
          exact allocationBounds (ord := ord) (checkedBind no) hResObj hDGet
        obtain ⟨hDLt32,hFixLt,hAllocLt⟩ := bounds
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
        (CoreLinkableModule m ∨ AllocationSafe
          (Array.mapFinIdxM.map keys (fun i a _ => keyStep i a) rem n hn acc)) →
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
          intro n hn acc safe hSz hAcc
          have hNEq : n = keys.size := by omega
          subst hNEq; exact ⟨acc, rfl, hSz, hAcc⟩
      | succ r ih =>
          intro n hn acc safe hSz hAcc
          have hnLt : n < keys.size := by omega
          rw [Array.mapFinIdxM.map.eq_def] at safe
          dsimp only at safe
          obtain ⟨fn, hFn, hFNm, hFSig, hNoC, hNoRt⟩ := hBuildKey n keys[n] (Array.getElem_mem_toList hnLt) (safe.imp_right fun h => checkedBind h)
          have ⟨hF1, hF2, hF3⟩ := hSetsFresh n
          have hStepN : keyStep n keys[n] = .ok (rcaBindingMk keys[n] (ResidentClosureAllocation.partialApplicationName n) fn) := by
            dsimp only [keyStep]; rw [hF1, hF2, hF3]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure]
          rw [Array.mapFinIdxM.map.eq_def]; dsimp only
          rw [hStepN]; simp only [Bind.bind, Except.bind]
          exact ih (n + 1) (by omega) (acc.push (rcaBindingMk keys[n] (ResidentClosureAllocation.partialApplicationName n) fn))
            (by rw [hStepN] at safe; exact safe)
            (by simp [hSz]) (fun i h1 h2 => by
              by_cases hLt : i < n
              · rw [Array.getElem_push_lt (by omega)]; exact hAcc i hLt (by omega)
              · have hEq : i = n := by omega
                subst hEq; subst hSz
                rw [Array.getElem_push_eq]
                exact ⟨rfl, rfl, hFn, hFNm, hFSig, hNoC, hNoRt⟩)
    unfold Array.mapIdxM Array.mapFinIdxM
    exact hRec keys.size 0 (Nat.add_zero _) (Array.emptyWithCapacity keys.size) noKeys (by simp) (fun i h1 _ => by omega)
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
      let targetId ← rcaCheckedWord .targetIndex targetIndex
      let arity ← rcaCheckedWord .closureArity arity
      return rewrites.insert operation (rcaRewriteBindingMk name targetId arity)
  have noRew : CoreLinkableModule m ∨ AllocationSafe
      (ops.toList.foldlM rewStep (Std.HashMap.emptyWithCapacity ops.size)) := by
    rcases checked with core | no
    · exact .inl core
    right
    rw [Array.foldlM_toList]
    have avoid : AllocationSafe (ResidentClosureAllocation.internalizePartialApplications pm8 false) := by
      rintro e fail ⟨k,n,hk⟩
      exact no k n ⟨_,fail,hk⟩
    unfold ResidentClosureAllocation.internalizePartialApplications at avoid
    simp only [Bool.false_eq_true,hHasAlloc,hMemEq,↓reduceIte] at avoid
    exact checkedBind (checkedNext avoid hMapIdxOk)
  have hRewOk : ∃ rewrites : Std.HashMap RuntimeOp rcaRewriteBinding,
      ops.foldlM rewStep (Std.HashMap.emptyWithCapacity ops.size) = .ok rewrites ∧
      (∀ op ∈ ops.toList, ∃ (ord : Nat) (hOrd : ord < keys.size) (tid ar : UInt32),
        rcaHelperKey? op = some keys[ord] ∧
        rewrites.get? op = some (rcaRewriteBindingMk (ResidentClosureAllocation.partialApplicationName ord) tid ar)) ∧
      (∀ op, op ∉ ops.toList → rewrites.get? op = none) := by
    rw [← Array.foldlM_toList]
    have hGo : ∀ (os : List RuntimeOp) (acc : Std.HashMap RuntimeOp rcaRewriteBinding),
        (CoreLinkableModule m ∨ AllocationSafe (os.foldlM rewStep acc)) →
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
      | nil => intro acc _ _ hN hAcc; exact ⟨acc, rfl, hN, (fun _ _ h => ⟨_, h⟩), (fun _ h => by cases h), hAcc⟩
      | cons op tl ih =>
          intro acc safe hIn hN hAcc
          rw [List.foldlM_cons] at safe
          have hOpIn : op ∈ ops.toList := hIn op List.mem_cons_self
          have hOpInF := hOpIn; simp only [ops, Array.toList_filter, List.mem_filter] at hOpInF
          have hInM := plan1State_rtOpsSub_of_ne_inc hSt8 op hOpInF.1
            (by intro hEq; subst hEq; simp [ResidentClosureAllocation.isPartialApplication] at hOpInF)
          have hWf := abiWellFormed_of_validateOperations m.runtimeOperations.toList 0 hFacts.rtOpsValid op hInM
          cases op with
          | partialApply tgt arity fixed fields res =>
              have hTgtIn : tgt ∈ pm8.closureDispatch.toList := by
                rw [hSt8.closureDispatchSame]; exact (hFacts.rtOpsClosures _ hInM).1 tgt rfl
              obtain ⟨tIdx, hTLt, hTGet⟩ := hTargetIdx tgt hTgtIn
              have hKIn := hKeysProps.2.2 _ hOpIn (rcaHelperKeyMk fields res) rfl
              obtain ⟨ord, hOrd, hKEq⟩ := List.mem_iff_getElem.mp hKIn
              have hHGet : helperNames.get? (rcaHelperKeyMk fields res) = some (ResidentClosureAllocation.partialApplicationName ord) := by
                rw [← hKEq]; exact hHelperNames ord hOrd (by rw [hBsSz]; exact hOrd)
              have bounds : tIdx < UInt32.size ∧ arity < UInt32.size := by
                rcases safe with core | no
                · have sz := core.2.1
                  rw [← hSt8.closureDispatchSame] at sz
                  exact ⟨by omega,(core.1 _ (Array.mem_toList_iff.mp hInM)).2.1⟩
                have current := checkedBind no
                dsimp only [rewStep] at current
                rw [hWf,hTGet] at current
                simp only [rcaHelperKey?,hHGet,↓reduceIte] at current
                exact targetBounds current
              obtain ⟨hTLt32,hArLt⟩ := bounds
              have hWT : rcaCheckedWord .targetIndex tIdx = .ok (UInt32.ofNat tIdx) := by unfold rcaCheckedWord; simp only [hTLt32, ↓reduceIte]; rfl
              have hWA : rcaCheckedWord .closureArity arity = .ok (UInt32.ofNat arity) := by unfold rcaCheckedWord; simp only [hArLt, ↓reduceIte]; rfl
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
              obtain ⟨resMap, hRes, hRN, hRAcc, hROs, hRSpec⟩ := ih (acc.insert _ rb) (by rw [hStepOp] at safe; exact safe) (fun x hx => hIn x (List.mem_cons_of_mem _ hx)) hN' hAcc'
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
    obtain ⟨resMap, hRes, hRN, _, hROs, _⟩ := hGo ops.toList (Std.HashMap.emptyWithCapacity ops.size) noRew (fun _ h => h)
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

theorem plan1_step_partialApplications
    (m pm8 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt8 : Plan1State m pm8 8) :
    ∃ pm9,
      rlApplyStep false .partialApplications pm8 = .ok pm9 ∧
      Plan1State m pm9 9 :=
  plan1_step_partialApplications_checked m pm8 hVal hNoExt hSrcZero (.inl hCore) hSt8

end Fir.Compiler.LinkCoverageGeneral
