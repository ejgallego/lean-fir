import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! The linking step for the allocator. -/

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

end Fir.Compiler.LinkCoverageGeneral
