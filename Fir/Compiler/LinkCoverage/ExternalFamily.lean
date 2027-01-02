import Fir.Compiler.LinkCoverage.ExtSteps
import Fir.Compiler.LinkCoverage.ExtArrayPlan

/-!
# Applying the external linker plan

Run the persistent plan against the skeleton and probe, transport its
validated rewrites to the source functions, and account for every helper.
-/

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

private theorem array_extract_append_right {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext
  · simp [Array.size_append]
  · intro i hi1 hi2
    simp only [Array.getElem_extract, Array.size_append]
    rw [Array.getElem_append_right (Nat.le_add_right a.size i)]
    simp

def StringChecks (m : Fir.Wasm.Module) : Prop :=
  ∃ p, (∀ v kind, RuntimeOp.literal v kind ∈ m.runtimeOperations → BinarySource.HasLiteral p v) ∧
    ∀ k n, FirstFailure.FirstInProbe plan2Batch m k n → Exceeds p k n → False

open ArrayCoverage in
/-- Phase C for modules with suite-owned external imports: `rlApplyPersistentPlan plan2Batch m3 = .ok m4`
with `validateModule m4 = .ok ()`, `CacheGlobalsBacked m4`, zero imports, zero runtime ops, and full
preservation of caller signatures, cache backing and helper origins. -/
theorem plan2_ok_of_ext_suite
    (suite : ExtFamilySuite) (m3 : Fir.Wasm.Module) (extImps : Array Fir.Wasm.Import)
    (hVal : validateModule m3 = .ok ())
    (hCache : CacheGlobalsBacked m3)
    (hMem : m3.memory = some ResidentRuntime.residentMemory)
    (hImps : m3.imports = m3.runtimeOperations.mapIdx runtimeImport ++ extImps)
    (hExtValid : ValidExtImps extImps)
    (hExtOwned : ∀ imp ∈ extImps.toList, ∀ d, imp.declaration? = some d →
      suite.Routed d imp.signature)
    (hReady : ∀ fn ∈ m3.functions.toList, NumericRefinement.Ready (registry (declsOf m3)) fn)
    (hFresh : ∀ fn ∈ m3.functions.toList, ∀ r ∈ (registry (declsOf m3)).toList,
      fn.body.any (rcsInstructionCalls r.target) = true → ∀ l ∈ r.locals.toList,
        fn.params.any (·.1 == l.1) = false ∧ fn.locals.any (·.1 == l.1) = false)
    (hRtNd : m3.runtimeOperations.toList.Nodup)
    (hFamFns : ∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14)
    (hNoProbe : ∀ fn ∈ m3.functions.toList, fn.name ≠ rlRewriteProbeName)
    (hNoSuiteHelpFn : ∀ fn ∈ m3.functions.toList, suite.reserved fn.name = false)
    (hFamExps : ∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14)
    (hNoSuiteHelpExp : ∀ e ∈ m3.exports.toList, suite.reserved e = false)
    (hAllOps : ∀ op ∈ m3.runtimeOperations.toList,
      (rsbRuntimeName? op).isSome = true ∨
      ((rfRuntimeName? op).isSome = true ∧ ∀ w o k, op ≠ .scalarProj w o k) ∨
      (ResidentLiteral.isStringLiteral op = true ∧
        ((ResidentLiteral.literalFunction 0 op).isOk = true ∨ StringChecks m3)))
    (hFrontIn : ∃ ff ∈ m3.functions.toList, ff.name = ResidentAllocator.frontierName ∧
      ff.signature = (ResidentAllocator.frontierFunction 0).signature)
    (hSetFrontIn : ∃ sf ∈ m3.functions.toList, sf.name = ResidentAllocator.setFrontierName ∧
      sf.signature = (ResidentAllocator.setFrontierFunction 0).signature)
    (hAllocIn : ∃ af ∈ m3.functions.toList, af.name = ResidentAllocator.allocateName ∧
      af.signature = (ResidentAllocator.allocateFunction 0).signature)
    (hRecIn : ∃ rf ∈ m3.functions.toList, rf.name = ResidentAllocator.recycleName ∧
      rf.signature = (ResidentAllocator.recycleFunction 0).signature)
    (hOomIn : ∃ of_ ∈ m3.functions.toList, of_.name = ResidentAllocator.oomTrapName ∧
      of_.signature = (ResidentAllocator.oomTrapFunction 0).signature)
    (hIncIn : ∃ if_ ∈ m3.functions.toList, if_.name = ResidentReferenceCount.incrementOnceName ∧
      if_.signature = rrcIncOnceFn.signature)
    (hDecIn : ∃ df ∈ m3.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
      df.signature = { params := #[.tobject, .uint32], results := #[] })
    (hInitsInFns : ∀ init ∈ m3.initializers.toList, init ∈ (m3.functions.map (·.name)).toList) :
    ∃ m4 : Fir.Wasm.Module,
      rlApplyPersistentPlan plan2Batch m3 = .ok m4 ∧
      validateModule m4 = .ok () ∧
      CacheGlobalsBacked m4 ∧
      m4.memory = some ResidentRuntime.residentMemory ∧
      m4.imports = #[] ∧
      m4.runtimeOperations = #[] ∧
      m4.globals = m3.globals ∧
      m4.initializers = m3.initializers ∧
      m4.closureDispatch = m3.closureDispatch ∧
      m4.closureDescriptors = m3.closureDescriptors ∧
      m4.dataSegments = m3.dataSegments ∧
      m4.functions.size ≥ m3.functions.size ∧
      (∀ i (h1 : i < m3.functions.size) (h2 : i < m4.functions.size),
        m4.functions[i].name = m3.functions[i].name ∧
        m4.functions[i].signature = m3.functions[i].signature ∧
        ((∀ x ∈ m3.functions[i].body, NoRuntimeOpInstr x) →
          (∀ c ∈ functionCalls m3.functions[i] [], c ∉ (extImps.filterMap (·.declaration?)).toList) →
          m4.functions[i] = m3.functions[i])) ∧
      (∀ i (_h1 : m3.functions.size ≤ i) (h2 : i < m4.functions.size),
        1 ≤ coreFamilyOfName m4.functions[i].name ∨
          (suite.reserved m4.functions[i].name = true ∧ BoundsOrigin m4.functions[i])) ∧
      (∀ e ∈ m3.exports.toList, e ∈ m4.exports.toList) ∧
      (∀ fn ∈ m4.functions.toList, coreFamilyOfName fn.name ≤ 19) := by
  have hParts3 := ecValidateModuleParts hVal
  have hFacts3 : ModuleShapeFacts m3 := (moduleShapeFacts_iff m3).mp hParts3.1
  have hM3FnNd : (m3.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts3.fnNamesNodup
  have hM3ExpsNd : m3.exports.toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts3.exportsNodup
  have hM3DeclNd : (m3.imports.filterMap (·.declaration?) ++ m3.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts3.declNamesNodup
  have hM3Cover := (runtimeOperationsValid_iff m3 m3.checkIndex.callSignature? m3.runtimeOperations (collectRuntimeOps m3.functions)).mp hFacts3.rtOpsCover
  have hM3RtMem := (collectRuntimeOps_nodup_and_mem m3.functions).2
  let extDecls := extImps.filterMap (·.declaration?)
  have hImpDeclsEq : m3.imports.filterMap (·.declaration?) = extDecls := by
    rw [hImps]; apply Array.ext'
    simp only [extDecls, Array.toList_filterMap, Array.toList_append, List.filterMap_append]
    have hRtNone : (m3.runtimeOperations.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro imp himp
      obtain ⟨k, _, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
      rw [← hAt]; simp [runtimeImport, Import.declaration?]
    rw [hRtNone, List.nil_append]
  have hExtDisjFns : ∀ d ∈ extDecls.toList, d ∉ (m3.functions.map (·.name)).toList := by
    rw [hImpDeclsEq, Array.toList_append, List.nodup_append] at hM3DeclNd
    intro d hd hIn; exact hM3DeclNd.2.2 d hd d hIn rfl
  have hExternalsEq : (m3.imports.filterMap (·.declaration?)).filter (fun name => !m3.functions.any (·.name == name)) = extDecls := by
    rw [hImpDeclsEq, Array.filter_eq_self]; intro d hd
    cases hA : m3.functions.any (·.name == d) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        exact absurd (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨m3.functions[i], Array.getElem_mem_toList hi, beq_iff_eq.mp hEq⟩)
          (hExtDisjFns d (Array.mem_toList_iff.mpr hd))
  -- Run all 17 steps on `pm0` via `plan2_steps_ok_of_ext_suite`!
  let skeletons3 := m3.functions.map fun f => { f with body := [] }
  let targets3 : Array CallTarget := m3.runtimeOperations.map CallTarget.runtime ++ extDecls.map CallTarget.declaration
  let probe0 : Function := plan2ExtProbe m3.runtimeOperations extDecls (fun _ => none) (fun _ => none)
  let pm0 : Fir.Wasm.Module := { m3 with functions := skeletons3.push probe0 }
  have hNonEmpty : plan2Batch.isEmpty = false := rfl
  have hNoProbeAny : m3.functions.any (·.name == rlRewriteProbeName) = false := by
    rw [Array.any_eq_false]; intro i hi hEq
    exact hNoProbe m3.functions[i] (Array.getElem_mem_toList hi) (beq_iff_eq.mp hEq)
  have hProbe0Eq : ({
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := (m3.runtimeOperations.map CallTarget.runtime ++ extDecls.map CallTarget.declaration).toList.zipIdx.map
        fun p => .block (rlRewriteProbeLabel p.2) [.call p.1] } : Function) = probe0 := by
    simp only [probe0, plan2ExtProbe_initial, Array.toList_append, Array.toList_map]
    congr 1; apply List.map_congr_left; intro ⟨t, idx⟩ _; cases t <;> rfl
  have checked (h : StringChecks m3) : StringPrefixChecks m3 extImps := by
    obtain ⟨p,src,no⟩ := h
    refine ⟨p,src,?_⟩
    change FirstFailure.NoEarlyFailure p plan2Batch.toList pm0
    intro k n bad exc
    refine no k n ⟨hNonEmpty,hNoProbeAny,?_⟩ exc
    have eq : FirstFailure.probeInput m3 = pm0 := by
      unfold FirstFailure.probeInput
      rw [hExternalsEq]
      dsimp only
      rw [hProbe0Eq]
    rw [eq]
    exact bad
  obtain ⟨pmEnd, newFns, hStepsOk, hPmEndFns, hPmEndRt, hPmEndImp, hPmEndMem,
      hPmEndG, hPmEndIn, hPmEndCD, hPmEndCDe, hPmEndDS,
      hPmEndExpNd, hPmEndExpSub, hPmEndExpOr, hNewFnsNd, hNewDisjM3,
      hNewSpec, hBigInNew, hRtCov, hExtCov, hNewVal⟩ :=
    plan2_steps_ok_of_ext_suite suite m3 extImps hMem hImps hExtValid hExtOwned hRtNd
      hFamFns hNoSuiteHelpFn hFamExps hNoSuiteHelpExp hM3ExpsNd (fun op hop =>
        (hAllOps op hop).imp_right fun rest => rest.imp_right fun str =>
          ⟨str.1,str.2.imp_right checked⟩)
      (let ⟨f, h1, h2, _⟩ := hAllocIn; ⟨f, h1, h2⟩)
      (let ⟨f, h1, h2, _⟩ := hRecIn; ⟨f, h1, h2⟩)
      (let ⟨f, h1, h2, _⟩ := hOomIn; ⟨f, h1, h2⟩)
      (let ⟨f, h1, h2, _⟩ := hIncIn; ⟨f, h1, h2⟩)
      (let ⟨f, h1, h2, _⟩ := hDecIn; ⟨f, h1, h2⟩)
  -- Helper: target-level rewrite map
  let declMap (c : Name) : Name :=
    if extDecls.contains c then (suite.dispatch c).getD c else c
  let probeEnd : Function := plan2ExtProbe m3.runtimeOperations extDecls (plan2Lookup m3.runtimeOperations) suite.dispatch
  let endBody := plan2Block (plan2Lookup m3.runtimeOperations) suite.dispatch
  let unchanged (t : CallTarget) (body : List Instruction) :=
    match body with | [.call callee] => callee == t | _ => false
  have hListNodupMap : ∀ {α β : Type} (f : α → β), (∀ x y, f x = f y → x = y) →
      ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup := by
    intro α β f hInj xs; induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons a tl ih =>
        intro hNd; rw [List.nodup_cons] at hNd
        rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hM => by obtain ⟨x, hx, hEq⟩ := List.mem_map.mp hM; exact hNd.1 (hInj x a hEq ▸ hx), ih hNd.2⟩
  have hTargetsNd : targets3.toList.Nodup := by
    simp only [targets3, Array.toList_append, Array.toList_map, List.nodup_append]
    refine ⟨hListNodupMap CallTarget.runtime (fun _ _ h => CallTarget.runtime.inj h) hRtNd,
      hListNodupMap CallTarget.declaration (fun _ _ h => CallTarget.declaration.inj h) hExtValid.declsNodup,
      fun x hx y hy hEq => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases hEq
  have hTargetChanged : ∀ t ∈ targets3.toList, unchanged t (endBody t) = false := by
    intro t ht
    simp only [targets3, Array.toList_append, Array.toList_map, List.mem_append] at ht
    rcases ht with hRt | hExt
    · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hRt
      obtain ⟨nm, hLook, _⟩ := hRtCov op hop
      simp [endBody, plan2Block, hLook, unchanged]
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hExt
      rw [Array.toList_filterMap] at hd
      obtain ⟨imp, himp, hD⟩ := List.mem_filterMap.mp hd
      obtain ⟨nm, hSuiteH, ne⟩ := (hExtOwned imp himp d hD).changed
      dsimp only [endBody]; rw [plan2Block, hSuiteH]
      change unchanged (.declaration d) (resolvedBody d nm) = false
      unfold resolvedBody
      split
      · rename_i r h
        have ne := SiteTable.not_singleton r (SiteTable.found h).1
        unfold unchanged
        split
        · rename_i eq; dsimp only at eq; rw [eq] at ne; exact False.elim (ne rfl)
        · rfl
      · exact beq_false_of_ne (fun h => ne (CallTarget.declaration.inj h))
  let crStep : Std.HashMap CallTarget (List Instruction) → ((CallTarget × Instruction) × Nat) →
      Std.HashMap CallTarget (List Instruction) :=
    fun acc entry => match entry.1.2 with
      | .block _ body =>
          if unchanged entry.1.1 body then acc else acc.insert entry.1.1 body
      | _ => acc
  have hZipped3 : ((targets3.zip probeEnd.body.toArray).zipIdx).toList =
      targets3.toList.zipIdx.map fun p =>
        ((p.1, Instruction.block (rlRewriteProbeLabel p.2) (endBody p.1)), p.2) := by
    have hPB : probeEnd.body = targets3.toList.zipIdx.map fun p => Instruction.block (rlRewriteProbeLabel p.2) (endBody p.1) := by
      simp only [probeEnd, plan2ExtProbe, targets3, endBody, Array.toList_append, Array.toList_map]
    rw [hPB]; apply List.ext_getElem (by simp)
    intro i h1 _
    have hi : i < targets3.size := by simp at h1; omega
    simp
  let callRewrites : Std.HashMap CallTarget (List Instruction) :=
    ((targets3.zip probeEnd.body.toArray).zipIdx).toList.foldl crStep (∅ : Std.HashMap CallTarget (List Instruction))
  have hCRProps :
      (∀ t ∈ targets3.toList, callRewrites.get? t = some (endBody t)) ∧
      (∀ t, t ∉ targets3.toList → callRewrites.get? t = none) ∧
      (targets3.isEmpty = false → callRewrites.isEmpty = false) := by
    have hLoop : ∀ (xs : List (CallTarget × Nat)) (acc : Std.HashMap CallTarget (List Instruction)),
        (xs.map Prod.fst).Nodup →
        (∀ p ∈ xs, p.1 ∈ targets3.toList) →
        let m := (xs.map fun p => ((p.1, Instruction.block (rlRewriteProbeLabel p.2) (endBody p.1)), p.2)).foldl crStep acc
        (∀ p ∈ xs, m.get? p.1 = some (endBody p.1)) ∧
        (∀ t, t ∉ xs.map Prod.fst → m.get? t = acc.get? t) ∧
        (xs ≠ [] → m.isEmpty = false) := by
      intro xs; induction xs with
      | nil => intro acc _ _; exact ⟨fun _ h => (by cases h), fun _ _ => rfl, fun h => absurd rfl h⟩
      | cons hd tl ih =>
          intro acc hNd hSub; rw [List.map_cons, List.nodup_cons] at hNd
          have hBeqF := hTargetChanged hd.1 (hSub hd List.mem_cons_self)
          let acc' := acc.insert hd.1 (endBody hd.1)
          have hStepEq : crStep acc ((hd.1, Instruction.block (rlRewriteProbeLabel hd.2) (endBody hd.1)), hd.2) = acc' := by
            simp only [crStep, hBeqF, Bool.false_eq_true, ↓reduceIte, acc']
          obtain ⟨hIn, hOut, _⟩ := ih acc' hNd.2 (fun p hp => hSub p (List.mem_cons_of_mem _ hp))
          simp only [List.map_cons, List.foldl_cons, hStepEq]
          refine ⟨?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hTl
            · rw [hOut p.1 hNd.1]; simp [acc', Std.HashMap.get?_eq_getElem?]
            · exact hIn p hTl
          · intro t ht
            have hNeT : t ≠ hd.1 := fun h => ht (h ▸ List.mem_cons_self)
            have hNotTl : t ∉ tl.map Prod.fst := fun h => ht (List.mem_cons_of_mem _ h)
            rw [hOut t hNotTl, Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
            simp [acc', Std.HashMap.getElem?_insert, beq_false_of_ne hNeT.symm]
          · intro _
            have hHas : ((tl.map fun p => ((p.1, Instruction.block (rlRewriteProbeLabel p.2) (endBody p.1)), p.2)).foldl crStep acc').get? hd.1 =
                some (endBody hd.1) := by
              rw [hOut hd.1 hNd.1]; simp [acc', Std.HashMap.get?_eq_getElem?]
            cases hE : ((tl.map fun p => ((p.1, Instruction.block (rlRewriteProbeLabel p.2) (endBody p.1)), p.2)).foldl crStep acc').isEmpty with
            | false => rfl
            | true =>
                have hNone : ((tl.map fun p => ((p.1, Instruction.block (rlRewriteProbeLabel p.2) (endBody p.1)), p.2)).foldl crStep acc')[hd.1]? = none :=
                  Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp hE _)
                rw [← Std.HashMap.get?_eq_getElem?, hHas] at hNone; cases hNone
    have hFstEq : targets3.toList.zipIdx.map Prod.fst = targets3.toList := by
      apply List.ext_getElem (by simp); intro i _ _; simp
    obtain ⟨hIn, hOut, hNE⟩ := hLoop targets3.toList.zipIdx ∅ (by rw [hFstEq]; exact hTargetsNd) (fun p hp => mem_fst_of_mem_zipIdx hp)
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp ht
      have hMemZ : (t, k) ∈ targets3.toList.zipIdx := by rw [List.mem_iff_getElem]; exact ⟨k, by simpa using hk, by simp [hAt]⟩
      simpa only [callRewrites, hZipped3] using hIn (t, k) hMemZ
    · intro t ht
      have hO := hOut t (by rw [hFstEq]; exact ht)
      simp only [callRewrites, hZipped3]; rw [hO]; simp [Std.HashMap.get?_eq_getElem?]
    · intro hNonEmpty
      simp only [callRewrites, hZipped3]
      apply hNE; intro hNil
      have hSz : targets3.size = 0 := by
        have hL := congrArg List.length hNil; rw [List.length_zipIdx, Array.length_toList, List.length_nil] at hL; exact hL
      simp [Array.isEmpty, hSz] at hNonEmpty
  have owned : OwnedImports suite m3 := by
    intro imp hi n hdecl
    rw [hImps, Array.toList_append] at hi
    rcases List.mem_append.mp hi with hrt | he
    · obtain ⟨k, hk, ha⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hrt)
      rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at ha
      rw [← ha] at hdecl; simp [runtimeImport, Import.declaration?] at hdecl
    · exact hExtOwned imp he n hdecl
  have hAvailCS := plan_registry m3
  have hValCS := validate_registry suite m3 owned
  let sites := registry (declsOf m3)
  let plan := rlRewritePlanMk callRewrites sites
  let rew := materialized plan
  let rewFns3 := m3.functions.map rew
  have hRewFn : ∀ f ∈ m3.functions.toList, rlRewriteFunctionBatch plan f = .ok (rew f) :=
    fun f hf => materialize_updates f plan (active (declsOf m3)) rfl (hFresh f hf)
  have hMapMRew : m3.functions.mapM (rlRewriteFunctionBatch plan) = .ok rewFns3 := by
    apply array_mapM_eq_ok_of_forall _ _ _ (by simp [rewFns3])
    intro i hi _
    simp only [rewFns3, Array.getElem_map]
    exact hRewFn _ (Array.getElem_mem_toList hi)
  have hDeclTarget : ∀ c, CallTarget.declaration c ∈ targets3.toList ↔ c ∈ extDecls.toList := by
    intro c
    simp [targets3]
  have hMiss : ∀ c ∉ extDecls.toList, (rlPlanCallRewrites plan).get? (.declaration c) = none :=
    fun c hc => hCRProps.2.1 _ (fun h => hc ((hDeclTarget c).mp h))
  have hKeep : ∀ c ∈ m3.initializers.toList, (rlPlanCallRewrites plan).get? (.declaration c) = none :=
    fun c hc => hMiss c (fun h => hExtDisjFns c h (hInitsInFns c hc))
  have hId : ∀ c, (rlPlanCallRewrites plan).get? (.declaration c) = none → declMap c = c := by
    intro c hnone
    by_cases hc : c ∈ extDecls.toList
    · have h := hCRProps.1 _ ((hDeclTarget c).mpr hc)
      change callRewrites.get? (.declaration c) = none at hnone
      rw [h] at hnone; cases hnone
    · simp [declMap, ← Array.mem_toList_iff, hc]
  let m4 : Fir.Wasm.Module := {
    pmEnd with
    functions := rewFns3 ++ newFns
    imports := #[]
    runtimeOperations := #[] }
  -- Prove `validateModule m4 = .ok ()` and `CacheGlobalsBacked m4`!
  have hM4FnNd : (m4.functions.map (·.name)).toList.Nodup := by
    have hRewNames : (rewFns3.map (·.name)).toList = (m3.functions.map (·.name)).toList := by
      simp [rewFns3, rew, materialized, Array.toList_map, Function.comp_def]
    simp only [m4, Array.map_append, Array.toList_append, List.nodup_append, hRewNames]
    refine ⟨hM3FnNd, hNewFnsNd, fun x hx y hy hEq => ?_⟩
    rw [Array.toList_map] at hx hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
    exact hNewDisjM3 g hg f hf hEq.symm
  have ⟨_, hM4IdxDecl, hM4CallEq⟩ := checkIndex_eq_of_runtimeImports m4 (by simp [m4]) hM4FnNd
  have hM4DeclOfMem : ∀ fn ∈ m4.functions.toList, m4.checkIndex.callSignature? (.declaration fn.name) = some fn.signature :=
    declSig_of_mem_nodup m4 hM4IdxDecl hM4FnNd
  have ⟨hM3IdxRt, hM3IdxDecl, hM3CallEqAll⟩ :=
    checkIndex_eq_of_rt_and_ext m3 extImps hImps hExtValid.allOpNone hExtValid.declsNodup hM3FnNd hExtDisjFns
  have hM4DeclOfM3Fn : ∀ fn ∈ m3.functions.toList,
      m4.checkIndex.callSignature? (.declaration fn.name) = some fn.signature := by
    intro fn hfn
    have hMem4 : rew fn ∈ m4.functions.toList := by
      simp only [m4, Array.toList_append, List.mem_append]
      exact Or.inl (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨fn, hfn, rfl⟩)
    exact hM4DeclOfMem (rew fn) hMem4
  have hM4DeclOfCall : ∀ c s, m3.checkIndex.callSignature? (.declaration c) = some s →
      m4.checkIndex.callSignature? (.declaration (declMap c)) = some s := by
    intro c s hc; rw [hM3IdxDecl] at hc
    cases hImp : extImps.find? (·.declaration? == some c) with
    | some imp =>
        rw [hImp] at hc; injection hc with hS; subst hS
        rw [← Array.find?_toList] at hImp
        have hImpMem := List.mem_of_find?_eq_some hImp
        have hD : imp.declaration? = some c := beq_iff_eq.mp (List.find?_some (p := fun x : Fir.Wasm.Import => x.declaration? == some c) hImp)
        obtain ⟨nm, hSuiteH, fn, hFn, hFnNm, hFnSig⟩ := hExtCov imp hImpMem c hD
        have hInE : extDecls.contains c = true := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (by rw [Array.toList_filterMap]; exact List.mem_filterMap.mpr ⟨imp, hImpMem, hD⟩))
        have hDM : declMap c = nm := by dsimp only [declMap]; rw [hInE, hSuiteH]; rfl
        rw [hDM, ← hFnNm, ← hFnSig]
        exact hM4DeclOfMem fn (by simp only [m4, Array.toList_append, List.mem_append]; exact Or.inr hFn)
    | none =>
        rw [hImp] at hc
        cases hF : m3.functions.find? (·.name == c) with
        | none => rw [hF] at hc; cases hc
        | some fn =>
            rw [hF] at hc; simp only [Option.map_some, Option.some.injEq] at hc
            rw [← Array.find?_toList] at hF
            have hFnMem := List.mem_of_find?_eq_some hF
            have hFnNm : fn.name = c := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == c) hF)
            have hNotE : extDecls.contains c = false := by
              cases hC : extDecls.contains c with
              | false => rfl
              | true =>
                  exact absurd (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨fn, hFnMem, hFnNm⟩)
                    (hExtDisjFns c (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC)))
            have hDM : declMap c = c := by dsimp only [declMap]; rw [hNotE]; rfl
            rw [hDM, ← hc, ← hFnNm]
            exact hM4DeclOfM3Fn fn hFnMem
  have hM4DeclOfInit : ∀ init ∈ m3.initializers.toList, ∀ s,
      m3.checkIndex.callSignature? (.declaration init) = some s →
      m4.checkIndex.callSignature? (.declaration init) = some s ∧ declMap init = init := by
    intro init hInit s hS
    have hInFns := hInitsInFns init hInit
    have hNotE : extDecls.contains init = false := by
      cases hC : extDecls.contains init with
      | false => rfl
      | true => exact absurd hInFns (hExtDisjFns init (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC)))
    have hDM : declMap init = init := by dsimp only [declMap]; rw [hNotE]; rfl
    have hM4S := hM4DeclOfCall init s hS
    rw [hDM] at hM4S
    exact ⟨hM4S, hDM⟩
  have hM4CoreHelpers : CoreHelpersInModule m4 := by
    have hFnSig : ∀ nm sig, (∃ f ∈ m3.functions.toList, f.name = nm ∧ f.signature = sig) →
        m4.checkIndex.callSignature? (.declaration nm) = some sig := by
      intro nm sig ⟨f, hf, hNm, hSig⟩
      have hD := hM4DeclOfM3Fn f hf; rw [hNm, hSig] at hD; exact hD
    refine ⟨hPmEndMem,
      hFnSig _ _ hFrontIn, hFnSig _ _ hSetFrontIn,
      hFnSig _ _ hAllocIn, hFnSig _ _ hRecIn, hFnSig _ _ hOomIn, hFnSig _ _ hIncIn,
      hFnSig _ _ (let ⟨df, h1, h2, h3⟩ := hDecIn; ⟨df, h1, h2, h3.trans (by simp [decOnceStub, Function.signature])⟩),
      fun f hf => hM4DeclOfMem f (by simp only [m4, Array.toList_append, List.mem_append]; exact Or.inr (hBigInNew f hf))⟩
  have hM4ExpsInFns : ∀ e ∈ m4.exports.toList, e ∈ (m4.functions.map (·.name)).toList := by
    intro e he
    rcases hPmEndExpOr e he with hOld | hNew
    · have hIn3 := hFacts3.exportsInFns e hOld
      rw [Array.toList_map] at hIn3; obtain ⟨fn, hFn, hNm⟩ := List.mem_map.mp hIn3
      simp only [m4, rewFns3, Array.map_append, Array.toList_append, List.mem_append]
      exact Or.inl (by rw [Array.toList_map, List.mem_map]; exact ⟨rew fn, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨fn, hFn, rfl⟩, hNm⟩)
    · simp only [m4, Array.map_append, Array.toList_append, List.mem_append]; exact Or.inr hNew
  have hM4GKEq : m4.globalKinds = m3.globalKinds := by
    have hM3CallEq : ∀ init ∈ m3.initializers.toList, m3.callSignature? (.declaration init) = m3.checkIndex.callSignature? (.declaration init) :=
      fun init _ => (hM3CallEqAll (.declaration init)).symm
    unfold Module.globalKinds Module.cacheGlobalKinds
    rw [hPmEndIn, hPmEndG]; congr 1
    have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
        (∀ init ∈ xs, init ∈ m3.initializers.toList) →
        xs.foldl (fun kinds name => match m4.callSignature? (.declaration name) with
          | some sig => match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds
          | none => kinds) acc =
        xs.foldl (fun kinds name => match m3.callSignature? (.declaration name) with
          | some sig => match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds
          | none => kinds) acc := by
      intro xs; induction xs with
      | nil => intro acc _; rfl
      | cons init tl ih =>
          intro acc hSub
          have hIn := hSub init List.mem_cons_self
          obtain ⟨sig, hS, _, _⟩ := hFacts3.initializersValid init hIn
          have hC3 : m3.callSignature? (.declaration init) = some sig := (hM3CallEq init hIn).trans hS
          have hC4 : m4.callSignature? (.declaration init) = some sig := by rw [hM4CallEq, (hM4DeclOfInit init hIn sig hS).1]
          simp only [List.foldl_cons, hC3, hC4]
          exact ih _ fun x hx => hSub x (List.mem_cons_of_mem _ hx)
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact hGo m3.initializers.toList #[] (fun _ h => h)
  have repl : ∀ c body, (rlPlanCallRewrites plan).get? (.declaration c) = some body →
      body = [.call (.declaration (declMap c))] ∨
      ∃ r ∈ sites.toList, r.target = .declaration c ∧
        body = r.body ∧ declMap c = InlineProof.fallbackName c ∧
        m3.checkIndex.callSignature? r.target = some r.signature := by
    intro c body hb
    have hc : c ∈ extDecls.toList := by
      apply Classical.byContradiction; intro neg
      rw [hMiss _ neg] at hb; cases hb
    have hc' := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hc)
    have hcs : (declsOf m3).contains c = true := by rwa [declsOf, hImpDeclsEq]
    have hm : c ∈ extImps.toList.filterMap (·.declaration?) := by rw [← Array.toList_filterMap]; exact hc
    obtain ⟨imp, hi, he⟩ := List.mem_filterMap.mp hm
    obtain ⟨nm, lookup, _⟩ := (hExtOwned imp hi c he).changed
    have eq : body = resolvedBody c nm := by
      have h := hCRProps.1 _ ((hDeclTarget c).mpr hc)
      change callRewrites.get? (.declaration c) = some body at hb
      simpa only [endBody, plan2Block, lookup] using Option.some.inj (hb.symm.trans h)
    unfold resolvedBody at eq
    split at eq
    · rename_i r h
      obtain ⟨hr, ht⟩ := SiteTable.found h
      have hsite : r ∈ sites.toList := by
        simp only [sites, registry, Array.toList_filter, List.mem_filter]
        exact ⟨hr, by rw [active, ht]; exact hcs⟩
      obtain ⟨hsig, hnm⟩ := registry_sig suite m3 owned r hsite
      exact Or.inr ⟨r, hsite, ht, eq, by simp only [declMap, hc', ↓reduceIte, hnm c ht]; rfl,
        (hM3CallEqAll r.target).trans hsig⟩
    · exact Or.inl (by simp only [eq, declMap, hc', ↓reduceIte, lookup]; rfl)
  have outOK : ∀ g ∈ m3.functions.toList,
      validateFunctionWithIndex m4.checkIndex m4 (rew g) = .ok () ∧
      CacheGlobalIndicesBackedInInstrs m4 (rew g).name (functionCalls (rew g) []) (rew g).body ∧
      (∀ i ∈ (rew g).body, NoRuntimeOpInstr i) := by
    intro g hg
    have runtime : ∀ op, (∃ i ∈ g.body, HasRuntimeOpInstr op i) →
        ∃ n, (rlPlanCallRewrites plan).get? (.runtime op) = some [.call (.declaration n)] ∧
          ∀ sig, m3.checkIndex.callSignature? (.runtime op) = some sig →
            m4.checkIndex.callSignature? (.declaration n) = some sig := by
      rintro op ⟨x, hx, hX⟩
      have hIn := Array.mem_toList_iff.mpr (hM3Cover.1 op
        (Array.mem_toList_iff.mp ((hM3RtMem op).mpr ⟨g, hg, x, hx, hX⟩)))
      obtain ⟨nm, hLook, f, hf, hn, hs⟩ := hRtCov op hIn
      refine ⟨nm, ?_, ?_⟩
      · have ht : CallTarget.runtime op ∈ targets3.toList := by simp [targets3, Array.mem_toList_iff.mp hIn]
        simpa only [endBody, plan2Block, hLook] using hCRProps.1 _ ht
      · intro sig hSig
        rw [hM3IdxRt] at hSig
        simp only [hIn, ↓reduceIte, Option.some.injEq] at hSig
        have h := hM4DeclOfMem f (by simp only [m4, Array.toList_append, List.mem_append]; exact Or.inr hf)
        rw [hn, hs, hSig] at h; exact h
    obtain ⟨out, hout, _, _, good⟩ := validate_update_batch m3 m4 g plan (active (declsOf m3)) declMap
      rfl (hFresh g hg) (hReady g hg) (by simp [m4, hPmEndMem]) hM4GKEq hPmEndIn hKeep hM4DeclOfCall hId repl
      runtime (by rw [hM4CoreHelpers.decOnce]; simp [decOnceStub, Function.signature])
      (validateFunction_ok_of_validateModule m3 g hVal hg)
      (hCache g (Array.mem_toList_iff.mp hg))
    rw [hRewFn g hg] at hout
    cases Except.ok.inj hout; exact good
  have hAllNR4 : ∀ f ∈ (rewFns3 ++ newFns).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
    intro f hf; rw [Array.toList_append, List.mem_append] at hf
    rcases hf with hRew | hNew
    · rw [Array.toList_map] at hRew; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hRew
      exact (outOK g hg).2.2
    · exact (hNewSpec f hNew).2.2.1
  have hCol4Empty : collectRuntimeOps (rewFns3 ++ newFns) = #[] :=
    collectRuntimeOps_empty_of_noRuntimeOp (rewFns3 ++ newFns) hAllNR4
  -- Prove `rlApplyPersistentPlan plan2Batch m3 = .ok m4`!
  have hPlan2Ok : rlApplyPersistentPlan plan2Batch m3 = .ok m4 := by
    unfold rlApplyPersistentPlan
    have hPrefixLe : (m3.functions.map fun f => { f with body := [] }).size + 1 ≤ pmEnd.functions.size := by
      rw [hPmEndFns]; simp
    have hForInRange : ∀ {ε : Type} (n : Nat) (step : Nat → PUnit → Except ε (ForInStep PUnit)),
        (∀ i, i < n → step i PUnit.unit = .ok (.yield PUnit.unit)) →
        forIn [:n] PUnit.unit step = .ok PUnit.unit := by
      intro ε n step hStep; rw [Std.Legacy.Range.forIn_eq_forIn_range']
      have go : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) → forIn xs PUnit.unit step = .ok PUnit.unit := by
        intro xs; induction xs with | nil => intro _; rfl | cons a tl ih =>
          intro hxs; simp only [List.forIn_cons, hStep a (hxs a List.mem_cons_self), Bind.bind, Except.bind]
          exact ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      exact go (List.range' 0 ((n - 0 + 1 - 1) / 1) 1) fun i hi => by rw [List.mem_range'] at hi; omega
    have hForInArr : ∀ {α β ε : Type} (xs : Array α) (init : β)
        (step : α → β → Except ε (ForInStep β)) (f : β → α → β),
        (∀ a ∈ xs.toList, ∀ b, step a b = .ok (.yield (f b a))) →
        forIn xs init step = .ok (xs.toList.foldl f init) := by
      intro α β ε xs init step f hStep; rw [← Array.forIn_toList]
      have go : ∀ (ls : List α) (acc : β), (∀ a ∈ ls, ∀ b, step a b = .ok (.yield (f b a))) →
          forIn ls acc step = .ok (ls.foldl f acc) := by
        intro ls; induction ls with | nil => intro acc _; rfl | cons a tl ih =>
          intro acc hS; simp only [List.forIn_cons, hS a List.mem_cons_self acc, Bind.bind, Except.bind, List.foldl_cons]
          exact ih _ fun x hx => hS x (List.mem_cons_of_mem _ hx)
      exact go xs.toList init hStep
    have hProbeAt : pmEnd.functions[(m3.functions.map fun f => { f with body := [] }).size]! = probeEnd := by
      have h2' : skeletons3.size < (skeletons3 ++ #[probeEnd] ++ newFns).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
      have h2 : skeletons3.size < pmEnd.functions.size := by rw [hPmEndFns]; exact h2'
      change pmEnd.functions[skeletons3.size]! = probeEnd
      rw [getElem!_pos pmEnd.functions skeletons3.size h2]
      have hEqEl : pmEnd.functions[skeletons3.size]'h2 = (skeletons3 ++ #[probeEnd] ++ newFns)[skeletons3.size]'h2' :=
        Option.some.inj (by rw [← Array.getElem?_eq_getElem h2, hPmEndFns, Array.getElem?_eq_getElem h2'])
      rw [hEqEl, Array.getElem_append_left (by simp),
          Array.getElem_append_right (Nat.le_refl _)]; simp
    have hExtract : pmEnd.functions.extract ((m3.functions.map fun f => { f with body := [] }).size + 1) pmEnd.functions.size = newFns := by
      have hPmFns' : pmEnd.functions = (skeletons3 ++ #[probeEnd]) ++ newFns := hPmEndFns
      have hSzP : (skeletons3 ++ #[probeEnd]).size = (m3.functions.map fun f => { f with body := [] }).size + 1 := by
        simp [skeletons3]
      rw [hPmFns', ← hSzP]; exact array_extract_append_right (skeletons3 ++ #[probeEnd]) newFns
    simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, hNoProbeAny, hExternalsEq,
      Bind.bind, Except.bind, pure, Except.pure]
    rw [hProbe0Eq]
    have hStepsOk' : rlApplySteps false plan2Batch.toList
        { m3 with functions := (m3.functions.map fun f => { f with body := [] }).push probe0 } = .ok pmEnd := hStepsOk
    rw [hStepsOk']; dsimp only
    simp only [hPrefixLe, ↓reduceIte]
    rw [hForInRange _ _ (fun k hK => by
      have hK' : k < skeletons3.size := hK
      have hK3 : k < (skeletons3 ++ #[probeEnd]).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
        exact Nat.lt_succ_of_lt hK'
      have hK4 : k < (skeletons3 ++ #[probeEnd] ++ newFns).size := by
        rw [Array.size_append]; exact Nat.lt_of_lt_of_le hK3 (Nat.le_add_right _ _)
      have hK2 : k < pmEnd.functions.size := by rw [hPmEndFns]; exact hK4
      have hAt : pmEnd.functions[k]! = (m3.functions.map fun (f : Function) => { f with body := [] })[k]! := by
        change pmEnd.functions[k]! = skeletons3[k]!
        rw [getElem!_pos pmEnd.functions k hK2, getElem!_pos skeletons3 k hK']
        have hEqEl : pmEnd.functions[k]'hK2 = (skeletons3 ++ #[probeEnd] ++ newFns)[k]'hK4 :=
          Option.some.inj (by rw [← Array.getElem?_eq_getElem hK2, hPmEndFns, Array.getElem?_eq_getElem hK4])
        rw [hEqEl, Array.getElem_append_left hK3, Array.getElem_append_left hK']
      have hBodyE : ((m3.functions.map fun (f : Function) => { f with body := [] })[k]!).body.isEmpty = true := by
        change (skeletons3[k]!).body.isEmpty = true
        rw [getElem!_pos skeletons3 k hK']; simp [skeletons3]
      simp only [hAt, hBodyE, beq_self_eq_true, Bool.and_self, ↓reduceIte])]
    rw [hProbeAt]; dsimp only
    have hProbeLen : probeEnd.body.length = targets3.size := by
      simp [probeEnd, plan2ExtProbe, targets3]
    simp only [show probeEnd.name = rlRewriteProbeName from rfl, hProbeLen, targets3, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [hForInArr _ _ _ crStep (fun a ha b => by
      have ha' : a ∈ ((targets3.zip probeEnd.body.toArray).zipIdx).toList := ha
      rw [hZipped3] at ha'; obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha'
      simp only [crStep, beq_self_eq_true, ↓reduceIte]
      generalize endBody p.1 = chunk
      unfold unchanged
      cases chunk with
      | nil => rfl
      | cons instr rest =>
        cases instr <;> try rfl
        rename_i target
        cases rest with
        | nil => by_cases h : (target == p.1) = true <;> simp [h]
        | cons => rfl)]
    dsimp only; rw [hAvailCS, hValCS]
    simp only [Except.mapError, hExtract]
    have hMapMRew' : m3.functions.mapM (rlRewriteFunctionBatch plan) = .ok rewFns3 := hMapMRew
    rw [hMapMRew']
    simp only [hCol4Empty, hPmEndImp, Array.filter_empty, Array.mapIdx_empty, Array.append_empty,
      m4]
  have hM4Shape : validateModuleShapeWithIndex m4.checkIndex m4 = .ok () := by
    apply (moduleShapeFacts_iff m4).mpr
    refine ⟨firstDuplicateIndexed?_none_of_nodup_poly _ hM4FnNd,
      hPmEndCD.symm ▸ hFacts3.closureDispatchNodup,
      hPmEndCDe.symm ▸ hFacts3.closureDescriptorsNodup,
      (by simp [m4]),
      runtimeOperationsValid_of_cover _ _ _ _ (by simp [m4, hCol4Empty, runtimeOperationsCover]),
      (by simp only [m4]; rfl),
      (by simp only [m4]; rfl),
      (by simp [m4, firstDuplicateIndexed?]),
      (by simp [m4, firstDuplicateIndexed?]),
      firstDuplicateIndexed?_none_of_nodup_poly _ (by
        have hEq : (m4.imports.filterMap (·.declaration?) ++ m4.functions.map (·.name)).toList =
            (m4.functions.map (·.name)).toList := by simp [m4]
        rw [hEq]; exact hM4FnNd),
      firstDuplicateIndexed?_none_of_nodup_poly _ hPmEndExpNd,
      hM4ExpsInFns,
      (by intro hN; rw [hPmEndMem] at hN; cases hN),
      ?_,
      hPmEndIn.symm ▸ hFacts3.initializersNodup,
      ?_,
      hPmEndG.symm ▸ hFacts3.globalsValid⟩
    · intro mem hMemM
      rw [hPmEndMem] at hMemM; injection hMemM with hEq; subst hEq
      obtain ⟨hMin, hMax, hM3ExpNoMem, hDS⟩ := hFacts3.memValid ResidentRuntime.residentMemory hMem
      refine ⟨hMin, hMax, ?_, fun seg hseg => hDS seg (hPmEndDS ▸ hseg)⟩
      intro memExp hME
      have hME' : memExp = "memory" := by unfold ResidentRuntime.residentMemory at hME; injection hME with h; exact h.symm
      subst hME'
      rw [Array.any_eq_false]; intro idx hIdx hEqS
      have hStr : m4.exports[idx].toString = "memory" := beq_iff_eq.mp hEqS
      rcases hPmEndExpOr m4.exports[idx] (Array.getElem_mem_toList hIdx) with hOld | hNew
      · have hF3 := hM3ExpNoMem "memory" rfl
        obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hOld)
        have hT : m3.exports.any (·.toString == "memory") = true := Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact hEqS⟩
        rw [hT] at hF3; cases hF3
      · rw [Array.toList_map] at hNew; obtain ⟨f, hf, hNm⟩ := List.mem_map.mp hNew
        rcases (hNewSpec f hf).1 with hPos | hOwn
        · exact coreFamilyOfName_ne_memory (by rw [← hNm]; omega) hStr
        · exact (suite.reservedDisjoint (hNm ▸ hOwn.1)).2.2.1 hStr
    · intro init hInit
      obtain ⟨sig, hS, hP, hR⟩ := hFacts3.initializersValid init (hPmEndIn ▸ hInit)
      exact ⟨sig, (hM4DeclOfInit init (hPmEndIn ▸ hInit) sig hS).1, hP, hR⟩
  have hM4FnsValid : ∀ fn ∈ m4.functions.toList, validateFunctionWithIndex m4.checkIndex m4 fn = .ok () := by
    intro fn hfn
    change fn ∈ (rewFns3 ++ newFns).toList at hfn
    rw [Array.toList_append, List.mem_append] at hfn
    rcases hfn with hRew | hNew
    · rw [Array.toList_map] at hRew; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hRew
      exact (outOK g hg).1
    · exact hNewVal m4 hM4CoreHelpers hM4DeclOfMem
        (fun f hf => by simp only [m4, Array.toList_append, List.mem_append]; exact Or.inr hf) fn hNew
  have hM4InitValid : m4.lazyCacheInitializersValid = true := by
    have hM3InitValid : m3.lazyCacheInitializersValid = true := by
      have h := hParts3.2.1; unfold validateLazyCacheInitializers at h
      cases hV : m3.lazyCacheInitializersValid with | true => rfl | false => simp [hV] at h
    unfold Module.lazyCacheInitializersValid at hM3InitValid ⊢
    rw [hPmEndIn]
    simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at hM3InitValid ⊢
    refine ⟨hM3InitValid.1, fun init hInit => ?_⟩
    obtain ⟨sig, hS, hP, hR⟩ := hFacts3.initializersValid init (Array.mem_toList_iff.mpr hInit)
    have hCall4 : m4.callSignature? (.declaration init) = some sig := by
      rw [hM4CallEq, (hM4DeclOfInit init (Array.mem_toList_iff.mpr hInit) sig hS).1]
    simp [hCall4, hP, hR]
  have hM4Val : validateModule m4 = .ok () := by
    unfold validateModule
    simp only [Bind.bind, Except.bind, hM4Shape]
    have hInitOk : validateLazyCacheInitializers m4 = .ok () := by
      unfold validateLazyCacheInitializers; simp [hM4InitValid, pure, Except.pure]
    rw [hInitOk]; dsimp only
    have hGo : ∀ (xs : List Function),
        (∀ fn ∈ xs, validateFunctionWithIndex m4.checkIndex m4 fn = .ok ()) →
        xs.foldlM (fun _ fn => validateFunctionWithIndex m4.checkIndex m4 fn) PUnit.unit = .ok PUnit.unit := by
      intro xs hX; induction xs with
      | nil => rfl
      | cons a tl ih => rw [List.foldlM_cons, hX a List.mem_cons_self]; exact ih fun b hb => hX b (List.mem_cons_of_mem _ hb)
    simpa [Array.forM, Array.foldlM_toList] using hGo m4.functions.toList hM4FnsValid
  have hM4Cache : CacheGlobalsBacked m4 := by
    intro fn hfn
    have hCG4 : m4.cacheGlobalCount = m3.cacheGlobalCount := by simp [m4, Module.cacheGlobalCount, hPmEndIn]
    have hfnL : fn ∈ (rewFns3 ++ newFns).toList := Array.mem_toList_iff.mpr hfn
    rw [Array.toList_append, List.mem_append] at hfnL
    rcases hfnL with hRew | hNew
    · rw [Array.toList_map] at hRew; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hRew
      exact (outOK g hg).2.1
    · apply cacheGlobalBacked_of_noCacheGlobal m4 fn.name (functionCalls fn []) fn.body
      rw [hCG4]; exact (hNewSpec fn hNew).2.2.2
  refine ⟨m4, hPlan2Ok, hM4Val, hM4Cache, hPmEndMem, rfl, rfl, hPmEndG, hPmEndIn, hPmEndCD, hPmEndCDe, hPmEndDS,
    by simp [m4, rewFns3], ?_, ?_, hPmEndExpSub, ?_⟩
  · intro i h1 h2
    have hIRew : i < rewFns3.size := by simpa [rewFns3] using h1
    have hAt : m4.functions[i] = rew m3.functions[i] := by
      simp only [m4, Array.getElem_append_left hIRew, rewFns3, Array.getElem_map]
    rw [hAt]
    refine ⟨rfl, rfl, fun hNR hNoExt => ?_⟩
    exact rewrite_unchanged plan extDecls (by dsimp only [plan, sites, declsOf]; rw [hImpDeclsEq])
      hMiss _ hNR hNoExt
  · intro i h1 h2
    have hGe : rewFns3.size ≤ i := by simpa [rewFns3] using h1
    have hAt : m4.functions[i] = newFns[i - rewFns3.size]'(by simp [m4] at h2; omega) := by
      simp only [m4, Array.getElem_append_right hGe]
    rw [hAt]; exact (hNewSpec _ (Array.getElem_mem_toList (by simp [m4] at h2; omega))).1
  · intro fn hfn
    have hfnL : fn ∈ (rewFns3 ++ newFns).toList := hfn
    rw [Array.toList_append, List.mem_append] at hfnL
    rcases hfnL with hRew | hNew
    · rw [Array.toList_map] at hRew; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hRew
      have := hFamFns g hg; dsimp only [rew, materialized]; omega
    · exact (hNewSpec fn hNew).2.1

end Fir.Compiler.LinkCoverageGeneral
