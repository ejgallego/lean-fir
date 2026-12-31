import Fir.Compiler.LinkCoverage.Batch1.State

/-! One runtime rewrite step preserves the plan invariant. -/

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

/-- Core generic lifting lemma for any `batch1` step that rewrites function bodies via an
`IsRuntimeCallMap lookup f` and appends a fresh family `added` at `stage' > stage`.
Supports both standard steps and Stage 5 → 6 (where `35ee1743a` may introduce `.inc 1 true`). -/
theorem plan1State_step_runtimeMap_core
    {m pm pm' : Fir.Wasm.Module} {stage stage' : Nat}
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSt : Plan1State m pm stage)
    (hLt : stage < stage') (hLe13 : stage' ≤ 13)
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (added : Array Function)
    (hFnsEq : pm'.functions =
      (pm.functions.map fun fn => { fn with body := fn.body.map f }) ++ added)
    (hAddNd : (added.map (·.name)).toList.Nodup)
    (hAddMeta : ∀ af ∈ added.toList,
      coreFamilyOfName af.name = stage' ∧
      NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧
      (∀ op, (∃ i ∈ af.body, HasRuntimeOpInstr op i) →
        op = .inc 1 true ∧ stage' < 11 ∧ op ∈ pm'.runtimeOperations.toList))
    (hLookupInAdded : ∀ op nm, lookup op = some nm →
      op ∈ pm.runtimeOperations.toList →
      ∃ af ∈ added.toList, af.name = nm ∧ af.signature = op.signature)
    (hIncElim : 11 ≤ stage' → stage < 11 → .inc 1 true ∈ pm.runtimeOperations.toList →
      (lookup (.inc 1 true)).isSome = true)
    (hRtEq : pm'.runtimeOperations = plan1RtOps m stage')
    (hRtSurv : ∀ op, op ∈ pm.runtimeOperations.toList → lookup op = none → op ∈ pm'.runtimeOperations.toList)
    (hRtSubM : ∀ op, op ∈ m.runtimeOperations.toList → op ∈ pm'.runtimeOperations.toList →
      op ∈ pm.runtimeOperations.toList ∧ lookup op = none)
    (hHasIncNew : plan1ExtraInc m stage' = true →
      ∃ nf ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        ∃ i ∈ nf.body, HasRuntimeOpInstr (.inc 1 true) i)
    (hImpsEq : pm'.imports = pm'.runtimeOperations.mapIdx runtimeImport)
    (hExpNd : firstDuplicateIndexed? pm'.exports = none)
    (hExpSub : ∀ e ∈ pm'.exports.toList, e ∈ pm.exports.toList ∨ e ∈ (added.map (·.name)).toList)
    (hInits : pm'.initializers = pm.initializers)
    (hCD : pm'.closureDispatch = pm.closureDispatch)
    (hCDesc : pm'.closureDescriptors = pm.closureDescriptors)
    (hDS : pm'.dataSegments = pm.dataSegments)
    (hGlobs : ∃ extra : Array GlobalDecl, pm'.globals = pm.globals ++ extra ∧
      ∀ g ∈ extra.toList, g.kind.valueType = g.init.valueType)
    (hMem : (pm'.memory = pm.memory ∨ pm'.memory = some ResidentRuntime.residentMemory) ∧
      (4 ≤ stage' → pm'.memory = some ResidentRuntime.residentMemory))
    (hAddValid : ∀ (res : Fir.Wasm.Module),
      (∀ fn ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
      (∀ fn ∈ m.functions.toList,
        res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
      (∀ op, (∃ nf ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        ∃ i ∈ nf.body, HasRuntimeOpInstr op i) →
        res.checkIndex.callSignature? (.runtime op) = some op.signature) →
      (pm'.memory.isSome = true → res.memory.isSome = true) →
      (∀ (gIdx : Nat) (k : AbiKind), pm'.globalKinds[gIdx]? = some k → res.globalKinds[gIdx]? = some k) →
      ∀ af ∈ added.toList, validateFunctionWithIndex res.checkIndex res af = .ok ())
    (hAllocPres : stage < 4 → 4 ≤ stage' →
      ∃ frontierIdx,
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.frontierName ∧
          f.signature = { params := #[], results := #[.uint32] } ∧
          f.body = [.globalGet frontierIdx .uint32, .ret]) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.allocateName ∧
          f.signature = { params := #[.uint32], results := #[.uint32] }) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.recycleName ∧
          f.signature = { params := #[.uint32], results := #[] }) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.rewindName ∧
          f.signature = { params := #[.uint32], results := #[] }) ∧
        pm'.globalKinds[frontierIdx]? = some .uint32 ∧ m.cacheGlobalCount ≤ frontierIdx)
    (hCloPres : stage' = 5 →
      m.runtimeOperations.any rrIsClosureAppOp = true →
      2 ≤ pm'.globals.size ∧
      pm'.globals.extract (pm'.globals.size - 2) pm'.globals.size = rrClosureAppGlobalDecls) :
    Plan1State m pm' stage' := by
  have hPrefLe : m.functions.size + 1 ≤ pm'.functions.size := by
    rw [hFnsEq]; simp; have := hSt.prefixSizeLe; omega
  have hExtEq : pm'.functions.extract (m.functions.size + 1) pm'.functions.size =
      ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
        fun fn => { fn with body := fn.body.map f }) ++ added := by
    rw [hFnsEq]
    apply Array.ext (by simp only [Array.size_extract, Array.size_append, Array.size_map]; have := hSt.prefixSizeLe; omega)
    intro i h1 h2
    simp only [Array.getElem_extract, Array.size_append, Array.size_map] at h1 h2 ⊢
    by_cases hInOld : i < pm.functions.size - (m.functions.size + 1)
    · have hL1 : m.functions.size + 1 + i < (pm.functions.map fun fn => { fn with body := fn.body.map f }).size := by
        simp; omega
      have hL2 : i < ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
          fun fn => { fn with body := fn.body.map f }).size := by
        simp only [Array.size_map, Array.size_extract]; omega
      rw [Array.getElem_append_left hL1, Array.getElem_append_left hL2,
        Array.getElem_map, Array.getElem_map, Array.getElem_extract]
    · have hGe1 : (pm.functions.map fun fn => { fn with body := fn.body.map f }).size ≤ m.functions.size + 1 + i := by
        simp; omega
      have hGe2 : ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
          fun fn => { fn with body := fn.body.map f }).size ≤ i := by
        simp only [Array.size_map, Array.size_extract]; omega
      rw [Array.getElem_append_right hGe1, Array.getElem_append_right hGe2]
      congr 1; simp only [Array.size_map, Array.size_extract]; have := hSt.prefixSizeLe; omega
  have hMemMono : pm.memory.isSome = true → pm'.memory.isSome = true := by
    intro hM; rcases hMem.1 with hEq | hR
    · rw [hEq]; exact hM
    · rw [hR]; rfl
  obtain ⟨extra, hGlobEq, hExtraValid⟩ := hGlobs
  have hGlobMono : ∀ (gIdx : Nat) (k : AbiKind), pm.globalKinds[gIdx]? = some k → pm'.globalKinds[gIdx]? = some k := by
    intro gIdx k hG
    have hCK : pm'.cacheGlobalKinds = pm.cacheGlobalKinds := by
      have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
      have hFnNd : (m.functions.map (·.name)).toList.Nodup :=
        firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
      have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
        imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
      have hPmCK := plan1State_cacheGlobalKinds hVal hNoExt hSt
      rw [hPmCK]
      have hCS : ∀ init ∈ m.initializers.toList,
          pm'.callSignature? (.declaration init) = m.callSignature? (.declaration init) := by
        intro init hInit
        obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
        have hMImpNone : m.imports.find? (·.declaration? == some init) = none := by
          rw [hMImps, ← Array.find?_toList, List.find?_eq_none]
          intro imp hImp; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hImp
          simp [runtimeImport, Import.declaration?]
        have hPm'ImpNone : pm'.imports.find? (·.declaration? == some init) = none := by
          rw [hImpsEq, ← Array.find?_toList, List.find?_eq_none]
          intro imp hImp; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hImp
          simp [runtimeImport, Import.declaration?]
        have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
        rw [hDeclM] at hSig
        cases hFindM : m.functions.find? (·.name == init) with
        | none => rw [hFindM] at hSig; cases hSig
        | some fnM =>
            rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
            obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
            have hi' : i < m.functions.size := hi
            have hiPm : i < pm.functions.size := by have := hSt.prefixSizeLe; omega
            have hiPm' : i < pm'.functions.size := by omega
            have hSk := hSt.skeletonsKept i hi' hiPm
            have hAt' : pm'.functions[i] = { pm.functions[i] with body := pm.functions[i].body.map f } := by
              simp only [hFnsEq]; rw [Array.getElem_append_left (by simp; exact hiPm), Array.getElem_map]
            have hFindPm' : pm'.functions.find? (·.name == init) = some pm'.functions[i] := by
              rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
              refine ⟨by rw [hAt']; dsimp only; rw [hSk.1]; subst hGetM; exact hNmM, i, hiPm', rfl, fun j hj => ?_⟩
              have hj' : j < m.functions.size := by omega
              have hjPm : j < pm.functions.size := by have := hSt.prefixSizeLe; omega
              have hSkJ := hSt.skeletonsKept j hj' hjPm
              have hAtJ : pm'.functions[j] = { pm.functions[j] with body := pm.functions[j].body.map f } := by
                simp only [hFnsEq]; rw [Array.getElem_append_left (by simp; exact hjPm), Array.getElem_map]
              rw [Array.getElem_toList, hAtJ]; dsimp only; rw [hSkJ.1]
              exact hPrevM j hj
            have hFindM' : m.functions.find? (·.name == init) = some m.functions[i] := by
              rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
              exact ⟨by subst hGetM; exact hNmM, i, hi', rfl, hPrevM⟩
            simp only [Module.callSignature?, hPm'ImpNone, hMImpNone, hFindPm', hFindM', Option.map_some]
            congr 1; rw [hAt']; simp [Function.signature, hSk.2.1, hSk.2.2.1]
      unfold Module.cacheGlobalKinds
      rw [hInits, hSt.initializersSame, ← Array.foldl_toList, ← Array.foldl_toList]
      have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
          (∀ x ∈ xs, pm'.callSignature? (.declaration x) = m.callSignature? (.declaration x)) →
          xs.foldl (fun kinds name =>
            match pm'.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
            | none => kinds) acc =
          xs.foldl (fun kinds name =>
            match m.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
            | none => kinds) acc := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons hd tl ih => intro acc hEq; simp only [List.foldl_cons, hEq hd List.mem_cons_self]; exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
      exact hGo m.initializers.toList #[] hCS
    simp only [Module.globalKinds, hCK, hGlobEq, Array.map_append] at hG ⊢
    by_cases hLt : gIdx < pm.cacheGlobalKinds.size
    · rw [Array.getElem?_append_left hLt] at hG ⊢; exact hG
    · have hGe : pm.cacheGlobalKinds.size ≤ gIdx := Nat.le_of_not_lt hLt
      rw [Array.getElem?_append_right hGe] at hG ⊢
      have hSub : gIdx - pm.cacheGlobalKinds.size < (pm.globals.map (·.kind)).size := by
        cases h0 : (pm.globals.map (·.kind))[gIdx - pm.cacheGlobalKinds.size]? with
        | none => rw [h0] at hG; cases hG
        | some _ => exact (Array.getElem?_eq_some_iff.mp h0).1
      rw [Array.getElem?_append_left hSub]; exact hG
  refine {
    prefixSizeLe := hPrefLe
    skeletonsKept := fun i h1 h2 => by
      have hiPm : i < pm.functions.size := by have := hSt.prefixSizeLe; omega
      have hSk := hSt.skeletonsKept i h1 hiPm
      have hAt : pm'.functions[i] = { pm.functions[i] with body := pm.functions[i].body.map f } := by
        simp only [hFnsEq]
        rw [Array.getElem_append_left (by simp; exact hiPm), Array.getElem_map]
      rw [hAt, hSk.2.2.2.2]
      exact ⟨hSk.1, hSk.2.1, hSk.2.2.1, hSk.2.2.2.1, rfl⟩
    probeKept := by
      obtain ⟨hP, hPNm, hPLen, hPIdx⟩ := hSt.probeKept
      have hP' : m.functions.size < pm'.functions.size := by omega
      have hProbeAt : pm'.functions[m.functions.size] =
          { pm.functions[m.functions.size] with body := pm.functions[m.functions.size].body.map f } := by
        simp only [hFnsEq]
        rw [Array.getElem_append_left (by simp; exact hP), Array.getElem_map]
      refine ⟨hP', by rw [hProbeAt]; exact hPNm, by rw [hProbeAt]; simpa using hPLen, fun idx h1 h2 => ?_⟩
      have h2Old : idx < pm.functions[m.functions.size].body.length := by
        rw [hProbeAt] at h2; simpa using h2
      obtain ⟨bd, hBlk, hLab, hNoC, hOpIn, hDisj⟩ := hPIdx idx h1 h2Old
      have hBlk' : pm'.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) (bd.map f) := by
        have hBodyAt : pm'.functions[m.functions.size].body = pm.functions[m.functions.size].body.map f :=
          congrArg Function.body hProbeAt
        simp only [hBodyAt, List.getElem_map, hBlk]; exact hf (.block (rlRewriteProbeLabel idx) bd)
      refine ⟨bd.map f, hBlk', by rw [collectLabels_map_runtimeCallMap lookup f hf, hLab],
        noCacheGlobal_map_runtimeCallMap lookup f hf _ bd hNoC, ?_, ?_⟩
      · intro op' hHas
        obtain ⟨hN, k, hk, hK⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op' bd).mp hHas
        have ⟨hEqOp, hInPm⟩ := hOpIn op' ⟨k, hk, hK⟩
        exact ⟨hEqOp, hRtSurv op' hInPm hN⟩
      · rcases hDisj with rfl | ⟨hNotInPm, hPolyOld⟩
        · have hInPm : m.runtimeOperations[idx] ∈ pm.runtimeOperations.toList :=
            (hOpIn m.runtimeOperations[idx] ⟨.call (.runtime m.runtimeOperations[idx]), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩).2
          cases hL : lookup m.runtimeOperations[idx] with
          | none =>
              left
              rw [List.map_cons, List.map_nil]
              have hCall := hf (.call (.runtime m.runtimeOperations[idx]))
              simp only [hL] at hCall; rw [hCall]
          | some nm =>
              right
              have hCall := hf (.call (.runtime m.runtimeOperations[idx]))
              simp only [hL] at hCall
              have hMapEq : ([.call (.runtime m.runtimeOperations[idx])]).map f = [.call (.declaration nm)] := by
                rw [List.map_cons, List.map_nil, hCall]
              rw [hMapEq]
              refine ⟨(fun hIn' => by
                have hN := (hRtSubM _ (Array.getElem_mem_toList h1) hIn').2; rw [hL] at hN; cases hN), ?_⟩
              intro fn' res hNewS _ _ _ _
              obtain ⟨af, haf, hAfNm, hAfSig⟩ := hLookupInAdded m.runtimeOperations[idx] nm hL hInPm
              have hAfInNew : af ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                rw [hExtEq, Array.toList_append]; exact List.mem_append_right _ haf
              have hSig := hNewS af hAfInNew
              rw [hAfNm, hAfSig] at hSig
              exact stackPolymorphicFor_call_decl (validationContext res.checkIndex res fn')
                m.runtimeOperations[idx].signature nm (by simpa [validationContext, CheckContext.callSignature?] using hSig)
        · right
          have hNoRt : ∀ x ∈ bd, NoRuntimeOpInstr x := by
            intro x hx
            have hNoOp : ∀ op', ¬ HasRuntimeOpInstr op' x := fun op' hOp =>
              hNotInPm ((hOpIn op' ⟨x, hx, hOp⟩).1 ▸ (hOpIn op' ⟨x, hx, hOp⟩).2)
            clear hx
            induction hSzX : sizeOf x using Nat.strongRecOn generalizing x with
            | _ szX ihX =>
                subst hSzX
                cases x with
                | call t =>
                    cases t with
                    | declaration _ => unfold NoRuntimeOpInstr; trivial
                    | runtime op0 => exact absurd (by simp [HasRuntimeOpInstr]) (hNoOp op0)
                | block l b =>
                    unfold NoRuntimeOpInstr; intro y hy
                    exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.block.sizeOf_spec]; omega)
                      y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact ⟨y, hy, hY⟩)) rfl
                | loop l b =>
                    unfold NoRuntimeOpInstr; intro y hy
                    exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.loop.sizeOf_spec]; omega)
                      y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact ⟨y, hy, hY⟩)) rfl
                | ifElse t e =>
                    unfold NoRuntimeOpInstr; constructor
                    · intro y hy
                      exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
                        y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact Or.inl ⟨y, hy, hY⟩)) rfl
                    · intro y hy
                      exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
                        y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact Or.inr ⟨y, hy, hY⟩)) rfl
                | _ => unfold NoRuntimeOpInstr; trivial
          rw [noRuntimeOp_map_runtimeCallMap_id lookup f hf bd hNoRt]
          refine ⟨fun hIn' => hNotInPm (hRtSubM _ (Array.getElem_mem_toList h1) hIn').1, fun fn' res hNewS hRtS hMemR hGlobR hGTLoc => ?_⟩
          apply hPolyOld fn' res
          · intro c hc
            have hCInNew : { c with body := c.body.map f } ∈
                (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
              rw [hExtEq, Array.toList_append, Array.toList_map]
              exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
            exact hNewS { c with body := c.body.map f } hCInNew
          · exact hRtS
          · exact fun h => hMemR (hMemMono h)
          · exact fun gIdx k hg => hGlobR gIdx k (hGlobMono gIdx k hg)
          · exact hGTLoc
    newFnsNodup := by
      rw [hExtEq, Array.map_append, Array.toList_append, List.nodup_append]
      have hOldMap : (((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
          fun fn => { fn with body := fn.body.map f }).map (·.name)) =
          (pm.functions.extract (m.functions.size + 1) pm.functions.size).map (·.name) := by
        apply Array.ext (by simp); intro i h1 h2; simp
      rw [hOldMap]
      refine ⟨hSt.newFnsNodup, hAddNd, fun a ha b hb hEq => ?_⟩
      subst hEq
      rw [Array.toList_map] at ha hb
      obtain ⟨nf, hnf, rfl⟩ := List.mem_map.mp ha
      obtain ⟨af, haf, hNm⟩ := List.mem_map.mp hb
      have hLe := (hSt.newFnsMeta nf hnf).2.1
      have hEqF := (hAddMeta af haf).1
      rw [hNm] at hEqF; omega
    newFnsMeta := by
      intro nf hnf
      rw [hExtEq, Array.toList_append, List.mem_append] at hnf
      rcases hnf with hOld | hNew
      · rw [Array.toList_map] at hOld
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hOld
        obtain ⟨hGe1, hLeS, hNoC, hRtO⟩ := hSt.newFnsMeta o ho
        dsimp only
        refine ⟨hGe1, by omega, noCacheGlobal_map_runtimeCallMap lookup f hf _ o.body hNoC, fun op hHas => ?_⟩
        obtain ⟨hN, i, hi, hI⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op o.body).mp hHas
        obtain ⟨rfl, hSLt11, hInPm⟩ := hRtO op ⟨i, hi, hI⟩
        refine ⟨rfl, ?_, hRtSurv (.inc 1 true) hInPm hN⟩
        by_cases hLt11 : stage' < 11
        · exact hLt11
        · have hSome := hIncElim (by omega) hSLt11 hInPm
          rw [hN] at hSome; cases hSome
      · obtain ⟨hFam, hNoC, hRtA⟩ := hAddMeta nf hNew
        exact ⟨by omega, by omega, hNoC, hRtA⟩
    newFnsValid := by
      intro res hNewS hMS hRtS hMemR hGlobR nf hnf
      rw [hExtEq, Array.toList_append, List.mem_append] at hnf
      rcases hnf with hOld | hNew
      · rw [Array.toList_map] at hOld
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hOld
        cases hLI : lookup (.inc 1 true) with
        | none =>
            have hNoRew : ∀ op, (∃ i ∈ o.body, HasRuntimeOpInstr op i) → lookup op = none := by
              intro op hIn
              obtain ⟨rfl, _, _⟩ := (hSt.newFnsMeta o ho).2.2.2 op hIn
              exact hLI
            have hEqBody : o.body.map f = o.body := map_runtimeCallMap_id_of_lookup_none lookup f hf o.body hNoRew
            have hSelfEq : ({ o with body := o.body.map f } : Function) = o := by cases o; simp [hEqBody]
            rw [hSelfEq]
            apply hSt.newFnsValid res
            · intro fn hfn
              have hIn : { fn with body := fn.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                rw [hExtEq, Array.toList_append, Array.toList_map]
                exact List.mem_append_left _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
              exact hNewS { fn with body := fn.body.map f } hIn
            · exact hMS
            · intro op ⟨nf0, hnf0, i, hi, hI⟩
              obtain ⟨rfl, _, _⟩ := (hSt.newFnsMeta nf0 hnf0).2.2.2 op ⟨i, hi, hI⟩
              have hInNew0 : { nf0 with body := nf0.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                rw [hExtEq, Array.toList_append, Array.toList_map]
                exact List.mem_append_left _ (List.mem_map.mpr ⟨nf0, hnf0, rfl⟩)
              have hHas' := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf (.inc 1 true) nf0.body).mpr ⟨hLI, i, hi, hI⟩
              exact hRtS (.inc 1 true) ⟨_, hInNew0, hHas'⟩
            · exact fun h => hMemR (hMemMono h)
            · exact fun gIdx k hg => hGlobR gIdx k (hGlobMono gIdx k hg)
            · exact ho
        | some nmInc =>
            let res1 : Fir.Wasm.Module := { res with imports := res.imports.push (runtimeImport 0 (.inc 1 true)) }
            have hIdx1 := checkIndex_push_runtimeImport res (.inc 1 true)
            have hVal1 : validateFunctionWithIndex res1.checkIndex res1 o = .ok () := by
              apply hSt.newFnsValid res1
              · intro fn hfn
                rw [hIdx1.1]
                have hIn : { fn with body := fn.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                  rw [hExtEq, Array.toList_append, Array.toList_map]
                  exact List.mem_append_left _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
                exact hNewS { fn with body := fn.body.map f } hIn
              · intro fn hfn; rw [hIdx1.1]; exact hMS fn hfn
              · intro op ⟨nf0, hnf0, i, hi, hI⟩
                obtain ⟨rfl, _, _⟩ := (hSt.newFnsMeta nf0 hnf0).2.2.2 op ⟨i, hi, hI⟩
                exact hIdx1.2.1
              · exact fun h => hMemR (hMemMono h)
              · intro gIdx k hg; rw [hIdx1.2.2]; exact hGlobR gIdx k (hGlobMono gIdx k hg)
              · exact ho
            apply validateFunction_runtimeCallMap lookup f hf res1 res o
            · exact id
            · intro gIdx k h; rw [← hIdx1.2.2]; exact h
            · intro c s hS; rw [← hIdx1.1]; exact hS
            · intro op s hIn hN _
              obtain ⟨rfl, _, _⟩ := (hSt.newFnsMeta o ho).2.2.2 op hIn
              rw [hLI] at hN; cases hN
            · intro op nm s hIn hS hSig1
              obtain ⟨rfl, _, hInPm⟩ := (hSt.newFnsMeta o ho).2.2.2 op hIn
              have hNmEq : nm = nmInc := Option.some.inj (hS.symm.trans hLI)
              subst hNmEq
              have hSEq : s = (RuntimeOp.inc 1 true).signature := Option.some.inj (hSig1.symm.trans hIdx1.2.1)
              subst hSEq
              obtain ⟨af, haf, hAfNm, hAfSig⟩ := hLookupInAdded (.inc 1 true) nm hLI hInPm
              have hAfInNew : af ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
                rw [hExtEq, Array.toList_append]; exact List.mem_append_right _ haf
              have hResSig := hNewS af hAfInNew
              rw [hAfNm, hAfSig] at hResSig
              exact hResSig
            · exact hVal1
      · exact hAddValid res hNewS hMS hRtS hMemR hGlobR nf hNew
    importsEq := hImpsEq
    mRtNodup := hSt.mRtNodup
    rtOpsEq := hRtEq
    rtOpsInProbe := fun op hOp hInM => by
      obtain ⟨hInPm, hN⟩ := hRtSubM op hInM hOp
      obtain ⟨idx, h1, hP, h2, hOpEq, hBlk⟩ := hSt.rtOpsInProbe op hInPm hInM
      have hP' : m.functions.size < pm'.functions.size := by omega
      have hProbeAt : pm'.functions[m.functions.size] =
          { pm.functions[m.functions.size] with body := pm.functions[m.functions.size].body.map f } := by
        simp only [hFnsEq]
        rw [Array.getElem_append_left (by simp; exact hP), Array.getElem_map]
      have hBodyAt : pm'.functions[m.functions.size].body = pm.functions[m.functions.size].body.map f :=
        congrArg Function.body hProbeAt
      refine ⟨idx, h1, hP', by rw [hBodyAt]; simpa using h2, hOpEq, ?_⟩
      simp only [hBodyAt, List.getElem_map, hBlk]
      have h1B := hf (.block (rlRewriteProbeLabel idx) [.call (.runtime op)])
      have h2B := hf (.call (.runtime op))
      simp only [hN] at h2B
      rw [h1B, List.map_cons, List.map_nil, h2B]
    hasIncInNewFns := hHasIncNew
    exportsOk := ⟨hExpNd, fun e he => by
      rcases hExpSub e he with hOldE | hNewE
      · rcases hSt.exportsOk.2 e hOldE with hM | hOldNew
        · exact Or.inl hM
        · right
          rw [hExtEq, Array.map_append, Array.toList_append, List.mem_append]
          left
          have hMapEq : (((pm.functions.extract (m.functions.size + 1) pm.functions.size).map
              fun fn => { fn with body := fn.body.map f }).map (·.name)) =
              (pm.functions.extract (m.functions.size + 1) pm.functions.size).map (·.name) := by
            apply Array.ext (by simp); intro i _ _; simp
          rw [hMapEq]; exact hOldNew
      · right; rw [hExtEq, Array.map_append, Array.toList_append]; exact List.mem_append_right _ hNewE⟩
    initializersSame := hInits.trans hSt.initializersSame
    closureDispatchSame := hCD.trans hSt.closureDispatchSame
    closureDescriptorsSame := hCDesc.trans hSt.closureDescriptorsSame
    dataSegmentsSame := hDS.trans hSt.dataSegmentsSame
    globalsExtend := ⟨by rw [hGlobEq]; simp; have := hSt.globalsExtend.1; omega,
      fun i hi => by
        rw [hGlobEq, Array.getElem?_append_left (by have := hSt.globalsExtend.1; omega)]
        exact hSt.globalsExtend.2.1 i hi,
      fun g hg => by
        rw [hGlobEq, Array.toList_append, List.mem_append] at hg
        rcases hg with hOld | hEx
        · exact hSt.globalsExtend.2.2 g hOld
        · exact hExtraValid g hEx⟩
    memoryShape := ⟨(by rcases hMem.1 with hEq | hR; rw [hEq]; exact hSt.memoryShape.1; exact Or.inr hR),
      (fun hM => by rcases hMem.1 with hEq | hR; rw [hEq]; exact hSt.memoryShape.2.1 hM; exact hR),
      (fun hN => by
        rw [hDS]
        rcases hMem.1 with hEq | hR
        · exact hSt.memoryShape.2.2.1 (hEq ▸ hN)
        · rw [hR] at hN; cases hN),
      hMem.2⟩
    allocatorPresent := fun h4 => by
      by_cases hS4 : 4 ≤ stage
      · obtain ⟨fIdx, ⟨fFr, hFrIn, hFrNm, hFrSig, hFrBd⟩, ⟨fAl, hAlIn, hAlNm, hAlSig⟩,
          ⟨fRc, hRcIn, hRcNm, hRcSig⟩, ⟨fRw, hRwIn, hRwNm, hRwSig⟩, hFG, hFGe⟩ := hSt.allocatorPresent hS4
        have hMapIn : ∀ g ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
            { g with body := g.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
          intro g hg; rw [hExtEq, Array.toList_append, Array.toList_map]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
        refine ⟨fIdx, ⟨_, hMapIn fFr hFrIn, hFrNm, hFrSig, ?_⟩,
          ⟨_, hMapIn fAl hAlIn, hAlNm, hAlSig⟩,
          ⟨_, hMapIn fRc hRcIn, hRcNm, hRcSig⟩,
          ⟨_, hMapIn fRw hRwIn, hRwNm, hRwSig⟩, hGlobMono fIdx .uint32 hFG, hFGe⟩
        dsimp only; rw [hFrBd, List.map_cons, List.map_cons, List.map_nil, hf (.globalGet fIdx .uint32), hf .ret]
      · exact hAllocPres (by omega) h4
    closureGlobalsPresent := hCloPres
  }

/-- Standard `plan1State_step_runtimeMap` for all steps except Stage 5 → 6 (where `35ee1743a`
may introduce `.inc 1 true`). -/
theorem plan1State_step_runtimeMap
    {m pm pm' : Fir.Wasm.Module} {stage stage' : Nat}
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSt : Plan1State m pm stage)
    (hLt : stage < stage') (hLe13 : stage' ≤ 13)
    (hNot56 : stage < 6 → stage' < 6)
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (added : Array Function)
    (hFnsEq : pm'.functions =
      (pm.functions.map fun fn => { fn with body := fn.body.map f }) ++ added)
    (hAddNd : (added.map (·.name)).toList.Nodup)
    (hAddMeta : ∀ af ∈ added.toList,
      coreFamilyOfName af.name = stage' ∧
      NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧
      (∀ op, (∃ i ∈ af.body, HasRuntimeOpInstr op i) →
        op = .inc 1 true ∧ stage' < 11 ∧ op ∈ pm'.runtimeOperations.toList))
    (hLookupInAdded : ∀ op nm, lookup op = some nm →
      op ∈ pm.runtimeOperations.toList →
      ∃ af ∈ added.toList, af.name = nm ∧ af.signature = op.signature)
    (hIncElim : 11 ≤ stage' → stage < 11 → .inc 1 true ∈ pm.runtimeOperations.toList →
      (lookup (.inc 1 true)).isSome = true)
    (hIncKeep : plan1ExtraInc m stage = true → stage' < 11 → lookup (.inc 1 true) = none)
    (hRtEq : pm'.runtimeOperations = pm.runtimeOperations.filter (fun op => (lookup op).isNone))
    (hKeepEq : ∀ op ∈ m.runtimeOperations.toList,
      (plan1Keep stage op && (lookup op).isNone) = plan1Keep stage' op)
    (hImpsEq : pm'.imports = pm'.runtimeOperations.mapIdx runtimeImport)
    (hExpNd : firstDuplicateIndexed? pm'.exports = none)
    (hExpSub : ∀ e ∈ pm'.exports.toList, e ∈ pm.exports.toList ∨ e ∈ (added.map (·.name)).toList)
    (hInits : pm'.initializers = pm.initializers)
    (hCD : pm'.closureDispatch = pm.closureDispatch)
    (hCDesc : pm'.closureDescriptors = pm.closureDescriptors)
    (hDS : pm'.dataSegments = pm.dataSegments)
    (hGlobs : ∃ extra : Array GlobalDecl, pm'.globals = pm.globals ++ extra ∧
      ∀ g ∈ extra.toList, g.kind.valueType = g.init.valueType)
    (hMem : (pm'.memory = pm.memory ∨ pm'.memory = some ResidentRuntime.residentMemory) ∧
      (4 ≤ stage' → pm'.memory = some ResidentRuntime.residentMemory))
    (hAddValid : ∀ (res : Fir.Wasm.Module),
      (∀ fn ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
      (∀ fn ∈ m.functions.toList,
        res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
      (∀ op, (∃ nf ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
        ∃ i ∈ nf.body, HasRuntimeOpInstr op i) →
        res.checkIndex.callSignature? (.runtime op) = some op.signature) →
      (pm'.memory.isSome = true → res.memory.isSome = true) →
      (∀ (gIdx : Nat) (k : AbiKind), pm'.globalKinds[gIdx]? = some k → res.globalKinds[gIdx]? = some k) →
      ∀ af ∈ added.toList, validateFunctionWithIndex res.checkIndex res af = .ok ())
    (hAllocPres : stage < 4 → 4 ≤ stage' →
      ∃ frontierIdx,
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.frontierName ∧
          f.signature = { params := #[], results := #[.uint32] } ∧
          f.body = [.globalGet frontierIdx .uint32, .ret]) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.allocateName ∧
          f.signature = { params := #[.uint32], results := #[.uint32] }) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.recycleName ∧
          f.signature = { params := #[.uint32], results := #[] }) ∧
        (∃ f ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList,
          f.name = ResidentAllocator.rewindName ∧
          f.signature = { params := #[.uint32], results := #[] }) ∧
        pm'.globalKinds[frontierIdx]? = some .uint32 ∧ m.cacheGlobalCount ≤ frontierIdx)
    (hCloPres : stage' = 5 →
      m.runtimeOperations.any rrIsClosureAppOp = true →
      2 ≤ pm'.globals.size ∧
      pm'.globals.extract (pm'.globals.size - 2) pm'.globals.size = rrClosureAppGlobalDecls) :
    Plan1State m pm' stage' := by
  have hRtPlan : pm'.runtimeOperations = plan1RtOps m stage' := by
    rw [hRtEq, hSt.rtOpsEq]
    refine plan1RtOps_filter_eq m (fun op => (lookup op).isNone) hLt hNot56 hKeepEq
      (fun hE hLt11 => by rw [hIncKeep hE hLt11]; rfl)
      (fun hE hGe11 => by
        have hSLt11 : stage < 11 := by
          by_cases hLt11 : stage < 11
          · exact hLt11
          · have := plan1ExtraInc_false_of_ge11 m (stage := stage) (by omega); rw [this] at hE; cases hE
        have hInPm : RuntimeOp.inc 1 true ∈ pm.runtimeOperations.toList := by
          rw [hSt.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inr ⟨hE, rfl⟩
        have hSome := hIncElim hGe11 hSLt11 hInPm
        cases hL : lookup (.inc 1 true) with
        | none => rw [hL] at hSome; cases hSome
        | some _ => rfl)
  refine plan1State_step_runtimeMap_core hVal hNoExt hSt hLt hLe13 lookup f hf added hFnsEq
    hAddNd hAddMeta hLookupInAdded hIncElim hRtPlan
    (fun op hInPm hN => by rw [hRtEq, Array.toList_filter, List.mem_filter]; exact ⟨hInPm, by rw [hN]; rfl⟩)
    (fun op _ hInPm' => by rw [hRtEq, Array.toList_filter, List.mem_filter, Option.isNone_iff_eq_none] at hInPm'; exact hInPm')
    (fun hE' => by
      have hLt11' : stage' < 11 := by
        by_cases hLt11 : stage' < 11
        · exact hLt11
        · have := plan1ExtraInc_false_of_ge11 m (stage := stage') (by omega); rw [this] at hE'; cases hE'
      have hGe6' : 6 ≤ stage' := by
        by_cases hGe6 : 6 ≤ stage'
        · exact hGe6
        · have := plan1ExtraInc_false_of_lt6 m (stage := stage') (by omega); rw [this] at hE'; cases hE'
      have hGe6 : 6 ≤ stage := by
        by_cases hGe : 6 ≤ stage
        · exact hGe
        · have := hNot56 (by omega); omega
      have hE : plan1ExtraInc m stage = true := by
        rw [plan1ExtraInc_same_of_range m ⟨hGe6, by omega⟩ ⟨hGe6', hLt11'⟩]; exact hE'
      obtain ⟨nf, hnf, i, hi, hHas⟩ := hSt.hasIncInNewFns hE
      have hInExt' : { nf with body := nf.body.map f } ∈ (pm'.functions.extract (m.functions.size + 1) pm'.functions.size).toList := by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hnf
        have hPre := hSt.prefixSizeLe
        have hkLt : k < pm.functions.size - (m.functions.size + 1) := by simpa [Array.size_extract] using hk
        rw [Array.mem_toList_iff, Array.mem_iff_getElem]
        refine ⟨k, by rw [hFnsEq]; simp only [Array.size_extract, Array.size_append, Array.size_map, Nat.min_self]; omega, ?_⟩
        rw [Array.getElem_extract, array_getElem_eq_of_eq hFnsEq _ _ (by simp; omega),
          Array.getElem_append_left (by simp; omega), Array.getElem_map]
        simp [Array.getElem_extract]
      obtain ⟨j, hj, hJ⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf (.inc 1 true) nf.body).mpr
        ⟨hIncKeep hE hLt11', i, hi, hHas⟩
      exact ⟨{ nf with body := nf.body.map f }, hInExt', j, hj, hJ⟩)
    hImpsEq hExpNd hExpSub hInits hCD hCDesc hDS hGlobs hMem hAddValid hAllocPres hCloPres

end Fir.Compiler.LinkCoverageGeneral
