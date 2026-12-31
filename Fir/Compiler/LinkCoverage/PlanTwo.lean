import Fir.Compiler.LinkCoverage.FieldOffsets
import Fir.Compiler.LinkCoverage.PlanFacts

/-! Runtime operations that the second plan leaves. -/

namespace Fir.Compiler.LinkCoverage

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

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-- **`.cacheSets` + Plan 2 + `helperTailCalls` on Unhandled Runtime Operations:**
Starting from the post-Plan-1 module `m1` (with `m1.functions = userFns ++ p1Fns` where
`p1Fns = ResidentAllocator.functions 0 ++ p1Mid ++ #[rrcIncOnceFn, releaseHeaderFunction, decOnce0]`,
`m1.globals = #[rprHeapStartGlobal]`, `m1.memory = some ResidentRuntime.residentMemory`,
`m1.imports = ops.mapIdx runtimeImport`, `m1.runtimeOperations = ops` with all `UnhandledOp`),
runs `.cacheSets`, the 17 Plan-2 steps (`.scalarBoxesAvailable`..`.fallbacksAvailable`), and
`helperTailCalls userFns.size`. -/
theorem plan2_and_tail_unhandled_ops
    (userFns p1Mid : Array Function) (m1 : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hFns1 : m1.functions = userFns ++
      (ResidentAllocator.functions 0 ++ p1Mid ++
        #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0]))
    (hImp1 : m1.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps1 : m1.runtimeOperations = ops)
    (hOpsCollect1 : collectRuntimeOps userFns = ops)
    (hInit1 : m1.initializers = #[])
    (hGlob1 : m1.globals = #[rprHeapStartGlobal])
    (hMem1 : m1.memory = some ResidentRuntime.residentMemory)
    (hUnhandled : ∀ op ∈ ops, UnhandledOp op)
    (hNoProbe : ∀ f ∈ userFns, f.name ≠ rlRewriteProbeName)
    (hFnDisj : ∀ f ∈ userFns, f.name ∉ residentInstalledHelperNames.toList)
    (hExpDisj : ∀ e ∈ m1.exports, e ∉ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList)
    (hP1Mid : (p1Mid.map (·.name)).toList.Nodup ∧
      ∀ f ∈ p1Mid, f.name ≠ rlRewriteProbeName ∧
        f.name ∉ residentInstalledHelperNames.toList ∧
        noRtListBool f.body = true ∧
        callsInList residentInstalledHelperNames.toList f.body = true) :
    let tailSteps : List ResidentLinker.Step :=
      [.cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable]
    ∃ m2 extraHelpers,
      rlApplyStepsPlanned userFns.size tailSteps #[] m1 = .ok m2 ∧
      m2.functions = userFns ++ extraHelpers ∧
      ((extraHelpers.map (·.name)).toList.Nodup ∧
       ∀ nm, nm ∈ (extraHelpers.map (·.name)).toList ↔
         nm ∈ residentInstalledHelperNames.toList ∨ nm ∈ (p1Mid.map (·.name)).toList) ∧
      (ResidentAllocator.frontierFunction 0 ∈ extraHelpers ∧
       ResidentAllocator.setFrontierFunction 0 ∈ extraHelpers ∧
       ResidentAllocator.rewindFunction 0 ∈ extraHelpers ∧
       ResidentAllocator.allocateFunction 0 ∈ extraHelpers) ∧
      (∀ f ∈ p1Mid, (TailCall.rewriteFunction f).1 ∈ extraHelpers) ∧
      (∀ f ∈ extraHelpers, noRtListBool f.body = true ∧
        callsInList residentInstalledHelperNames.toList f.body = true) ∧
      m2.imports = ops.mapIdx Fir.Wasm.runtimeImport ∧
      m2.runtimeOperations = ops ∧
      m2.initializers = #[] ∧
      m2.globals = #[rprHeapStartGlobal] ∧
      m2.memory = some ResidentRuntime.residentMemory ∧
      m2.dataSegments = m1.dataSegments ∧
      m2.closureDescriptors = m1.closureDescriptors ∧
      m2.closureDispatch = m1.closureDispatch ∧
      (∀ e ∈ m1.exports, e ∈ m2.exports) := by
  intro tailSteps
  let p1Fns : Array Function :=
    ResidentAllocator.functions 0 ++ p1Mid ++
      #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0]
  have hP1FnsMem : ∀ f ∈ p1Fns, f ∈ plan1Helpers ∨ f ∈ p1Mid := by
    intro f hf
    simp only [p1Fns, Array.mem_append] at hf
    rcases hf with (hA | hM) | hRC
    · left; simp only [plan1Helpers, Array.mem_append]; exact Or.inl hA
    · right; exact hM
    · left; simp only [plan1Helpers, Array.mem_append]; exact Or.inr hRC
  have hP1HelpersSub : ∀ f ∈ plan1Helpers, f ∈ p1Fns := by
    intro f hf
    simp only [plan1Helpers, Array.mem_append] at hf
    simp only [p1Fns, Array.mem_append]
    rcases hf with hA | hRC
    · exact Or.inl (Or.inl hA)
    · exact Or.inr hRC
  -- Step A: `.cacheSets` is a no-op on `m1`
  have hCacheStep : rlApplyStep false .cacheSets m1 = .ok m1 := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentCache.internalizeCacheSets
    have hF : m1.runtimeOperations.filter ResidentCache.isCacheSet = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps1 ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [Bool.false_eq_true, ↓reduceIte, hMem1, hF, pure, Except.pure,
      Except.mapError]
  -- Step B: Plan 2 (17 steps) inside `rlApplyPersistentPlan`
  let plan2Steps : Array ResidentLinker.Step :=
    #[.scalarBoxesAvailable, .numericAvailable, .bigNumeric,
      .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
      .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
      .natShiftAvailable, .platformAvailable, .usizeAvailable,
      .stringOperationsAvailable, .hashAvailable, .nameAvailable,
      .stringLiterals, .fallbacksAvailable]
  let skeletons2 := m1.functions.map fun f => { f with body := [] }
  let targets := ops.map CallTarget.runtime
  let probe2 : Function := {
    name := rlRewriteProbeName
    params := #[]
    results := #[]
    locals := #[]
    body := targets.toList.zipIdx.map fun (t, i) => .block (rlRewriteProbeLabel i) [.call t] }
  let m2_0 : Fir.Wasm.Module := { m1 with functions := skeletons2.push probe2 }
  have hNoExt : m1.imports.filterMap (·.declaration?) = #[] := by
    rw [hImp1, Array.filterMap_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hImpNoDecl : ∀ imp ∈ m1.imports, imp.declaration? = none := by
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (hImp1 ▸ himp)
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hExtFiltEmpty : m1.imports.filter (·.operation?.isNone) = #[] := by
    rw [hImp1, Array.filter_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; simp [Fir.Wasm.runtimeImport, Import.operation?]
  have hSkel2Has : ∀ nm ∈ (ResidentAllocator.installedFunctionNames ++
      #[ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
        ResidentRelease.decrementOnceName]).toList,
      m2_0.functions.any (·.name == nm) = true := by
    intro nm hnm
    have hInP1 : nm ∈ (plan1Helpers.map (·.name)).toList := by
      rw [plan1Helpers_facts.1, List.mem_append]
      simp only [Array.toList_append, List.mem_append] at hnm
      rcases hnm with hA | hB
      · exact Or.inl ((allocFnNames_mem_iff nm).mpr hA)
      · exact Or.inr hB
    obtain ⟨f, hf, hEqNm⟩ := List.mem_map.mp (Array.toList_map ▸ hInP1)
    have hInM1 : f ∈ m1.functions := by
      rw [hFns1, Array.mem_append]; exact Or.inr (hP1HelpersSub f (Array.mem_toList_iff.mp hf))
    have hInSk : { f with body := [] } ∈ m2_0.functions := by
      simp only [m2_0, Array.mem_push]; exact Or.inl (Array.mem_map.mpr ⟨f, hInM1, rfl⟩)
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hInSk
    exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_iff_eq.mpr hEqNm⟩
  have hNotResNumBig : ∀ nm ∈ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList,
      (m2_0.imports.any (·.declaration? == some nm) ||
       m2_0.functions.any (·.name == nm) ||
       m2_0.exports.contains nm) = false := by
    intro nm hnm
    have hI : m2_0.imports.any (·.declaration? == some nm) = false := by
      cases hA : m2_0.imports.any (·.declaration? == some nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hInAll : nm ∈ residentInstalledHelperNames.toList := by
      simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append] at hnm ⊢
      rcases hnm with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    have hNotInP1 : nm ∉ (plan1Helpers.map (·.name)).toList := by
      rw [plan1Helpers_facts.1]
      have hAll : ((ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList.all fun x =>
          !(allocFnNamesLit ++
            [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
              ResidentRelease.decrementOnceName]).contains x) = true := by
        rw [Array.toList_append, rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]
        decide +kernel
      intro hInP1
      have h := List.all_eq_true.mp hAll nm hnm
      rw [List.contains_iff_mem.mpr hInP1] at h; cases h
    have hF : m2_0.functions.any (·.name == nm) = false := by
      cases hA : m2_0.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem := Array.getElem_mem hi
          have hNmEq := beq_iff_eq.mp hEq
          simp only [m2_0, Array.mem_push] at hMem
          rcases hMem with hSk | hProbe
          · obtain ⟨g, hg, hGEq⟩ := Array.mem_map.mp hSk
            have hNmG : g.name = nm := by rw [← hNmEq, ← hGEq]
            rw [hFns1, Array.mem_append] at hg
            rcases hg with hU | hP
            · exact absurd (hNmG ▸ hInAll) (hFnDisj g hU)
            · rcases hP1FnsMem g hP with hP1 | hMid
              · exact absurd (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨g, hP1, hNmG⟩)) hNotInP1
              · exact absurd (hNmG ▸ hInAll) (hP1Mid.2 g hMid).2.1
          · have hNmP : rlRewriteProbeName = nm := by rw [← hNmEq, hProbe]
            exact absurd (hNmP ▸ hInAll) residentInstalledHelperNames_facts.2.2.2.2.2.1
    have hE : m2_0.exports.contains nm = false := by
      cases hC : m2_0.exports.contains nm with
      | false => rfl
      | true =>
          have hCL : m2_0.exports.toList.contains nm = true := by rwa [Array.contains_toList]
          exact absurd hnm (hExpDisj nm (Array.mem_toList_iff.mp (List.contains_iff_mem.mp hCL)))
    rw [hI, hF, hE]; rfl
  -- Step 1 of Plan 2: `.scalarBoxesAvailable` is identity
  have hP2_1 : rlApplyStep false .scalarBoxesAvailable m2_0 = .ok m2_0 := by
    unfold rlApplyStep rlTransform; dsimp only
    unfold ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
    have hF : m2_0.runtimeOperations.filter (fun op => (rsbRuntimeName? op).isSome) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps1 ▸ hop)
      unfold UnhandledOp at hU
      cases hR : rsbRuntimeName? op with
      | none => simp
      | some _ => rw [hR] at hU; simp at hU
    have hNoU32 : m2_0.imports.any (·.declaration? == some `UInt32.decEq) = false := by
      cases hA : m2_0.imports.any (·.declaration? == some `UInt32.decEq) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hMapId : (m2_0.functions.map fun f => { f with body := f.body.map (rsbRewriteInstr #[]) }) =
        m2_0.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      have hf' := Array.mem_toList_iff.mp hf
      simp only [m2_0, Array.mem_push] at hf'
      rcases hf' with hSk | rfl
      · obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hSk; rfl
      · have hB : probe2.body.map (rsbRewriteInstr #[]) = probe2.body := by
          apply list_map_eq_self_of_forall; intro i hi
          obtain ⟨⟨t, idx⟩, ht, rfl⟩ := List.mem_map.mp hi
          obtain ⟨op, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ linker_mem_fst_of_mem_zipIdx ht)
          simp [rsbRewriteInstr, Instruction.mapCalls]
        rw [hB]
    have hOpsM2_0 : collectRuntimeOps m2_0.functions = ops := by
      have hSkelNo : ∀ f ∈ skeletons2, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i := by
        intro f hf i hi; obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf; cases hi
      exact collectRuntimeOps_probe_eq skeletons2 ops hSkelNo (hOpsCollect1 ▸ collectRuntimeOps_nodup userFns)
    simp only [Bool.false_eq_true, ↓reduceIte, hF, hNoU32,
      show m2_0.memory = some ResidentRuntime.residentMemory from hMem1,
      beq_self_eq_true, Array.mapM_empty, Array.foldl_empty, Array.foldlM_empty,
      hMapId, hOpsM2_0, Bool.false_and, Bool.not_false, Bool.and_true,
      show m2_0.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
      Array.append_empty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [← hImp1, ← hOps1, ← hMem1]
  -- Step 2 of Plan 2: `.numericAvailable` appends `ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions`
  let numFns := ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions
  let m2_num : Fir.Wasm.Module := {
    m2_0 with
    functions := m2_0.functions ++ numFns
    exports := ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique m2_0.exports }
  have hP2_2 : rlApplyStep false .numericAvailable m2_0 = .ok m2_num := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentNumeric.internalizeAvailable
    have hAllocIn : m2_0.functions.any (·.name == ResidentAllocator.allocateName) = true :=
      hSkel2Has ResidentAllocator.allocateName (by decide +kernel)
    have hDecIn : m2_0.functions.any (·.name == ResidentRelease.decrementOnceName) = true :=
      hSkel2Has ResidentRelease.decrementOnceName (by decide +kernel)
    have hPres : ResidentNumeric.externalDeclarations.filter
        (fun d => m2_0.imports.any (·.declaration? == some d)) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro d _
      cases hA : m2_0.imports.any (·.declaration? == some d) with
      | false => simp
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hMapId : m2_0.functions.map (rnumRewriteFn #[]) = m2_0.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rnumRewriteFn
      have hB : f.body.map (rnumRewriteInstr #[]) = f.body := by
        apply Instruction.mapCalls_list_eq_self <;> simp
      cases f; simp [hB]
    have hMatchTrue : ∀ (o : Option Name), (match o with | some _ => true | none => true) = true :=
      fun o => by cases o <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hAllocIn, hDecIn, m2_0, hMem1, beq_self_eq_true,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [forIn_array_except_ok (h := fun nm hnm => by
      have hIn : nm ∈ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
        simp only [Array.toList_append, List.mem_append]; exact Or.inl (Array.mem_toList_iff.mpr hnm)
      have hR := hNotResNumBig nm hIn
      simp only [m2_0] at hR
      rw [hR]; rfl)]
    simp only [hPres, array_forIn_empty, hMapId, Array.contains_empty, Bool.not_false,
      m2_num, m2_0, numFns, Array.append_assoc, pure, Except.pure, hMem1]
    rw [array_filter_eq_self_of_true _ _ (fun imp _ => by cases imp.declaration? <;> rfl)]
  -- Step 3 of Plan 2: `.bigNumeric` rewrites `numFns` via `rbnIntRew` + `rbnRewriteFn`, leaves `skeletons2.push probe2` untouched, and appends `ResidentBigNumeric.internalFunctions ++ externalFunctions`
  have hNumRew : ∃ numRew : Array Function,
      numFns.mapM (rcsRewriteFn rbnIntRew) = .ok numRew ∧
      (numRew.map (·.name)).toList = rnumFnNamesLit ∧
      (∀ f ∈ numRew, noRtListBool f.body = true ∧ callsInList residentInstalledHelperNames.toList f.body = true) := by
    have hDisjAll : (numFns.toList.all fun f =>
        rbnIntRew.toList.all fun r =>
          r.locals.toList.all fun req =>
            !(f.params.toList.any (·.1 == req.1) || f.locals.toList.any (·.1 == req.1))) = true := by
      decide +kernel
    have hConsistAll : (rbnIntRew.toList.all fun r1 =>
        r1.locals.toList.all fun q1 =>
          rbnIntRew.toList.all fun r2 =>
            r2.locals.toList.all fun q2 =>
              !(q1.1 == q2.1) || (q1.2 == q2.2)) = true := by
      decide +kernel
    have hEach : ∀ f ∈ numFns, ∃ g, rcsRewriteFn rbnIntRew f = .ok g ∧ g.name = f.name ∧
        noRtListBool g.body = true ∧ callsInList residentInstalledHelperNames.toList g.body = true := by
      intro f hf
      unfold rcsRewriteFn
      let f1 := ResidentCallSite.refineFunctionLocals rbnIntRew f
      have hSh := rcsRefine_preserves_shape rbnIntRew f
      have hDisjF1 : ∀ r ∈ rbnIntRew, ∀ req ∈ r.locals,
          (f1.params.any (·.1 == req.1) || f1.locals.any (·.1 == req.1)) = false := by
        intro r hr req hreq
        have hOrig := List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp hDisjAll f (Array.mem_toList_iff.mpr hf))
            r (Array.mem_toList_iff.mpr hr)) req (Array.mem_toList_iff.mpr hreq)
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hOrig
        have hP : f1.params.any (·.1 == req.1) = false := by
          rw [hSh.2.1, ← Array.any_toList]; exact hOrig.1
        have hL : f1.locals.any (·.1 == req.1) = false := by
          have hEqAny : f1.locals.any (·.1 == req.1) = (f1.locals.map (·.1)).any (· == req.1) := by
            rw [← Array.any_toList, ← Array.any_toList, Array.toList_map, List.any_map]; rfl
          have hEqAnyF : f.locals.any (·.1 == req.1) = (f.locals.map (·.1)).any (· == req.1) := by
            rw [← Array.any_toList, ← Array.any_toList, Array.toList_map, List.any_map]; rfl
          rw [hEqAny, hSh.2.2.2.2, ← hEqAnyF, ← Array.any_toList]; exact hOrig.2
        simp [hP, hL]
      have hConsist : ∀ r1 ∈ rbnIntRew, ∀ q1 ∈ r1.locals, ∀ r2 ∈ rbnIntRew, ∀ q2 ∈ r2.locals,
          q1.1 = q2.1 → q1.2 = q2.2 := by
        intro r1 hr1 q1 hq1 r2 hr2 q2 hq2 hId
        have hC := List.all_eq_true.mp
          (List.all_eq_true.mp
            (List.all_eq_true.mp
              (List.all_eq_true.mp hConsistAll r1 (Array.mem_toList_iff.mpr hr1))
              q1 (Array.mem_toList_iff.mpr hq1))
            r2 (Array.mem_toList_iff.mpr hr2))
          q2 (Array.mem_toList_iff.mpr hq2)
        simp only [hId, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hC
        exact hC
      obtain ⟨locs', hResOk⟩ := rcsReserveLocals_ok_of_disjoint rbnIntRew f1 hDisjF1 hConsist
      refine ⟨{ f1 with locals := locs', body := rcsRewriteInstrs rbnIntRew f1.body }, ?_, ?_, ?_, ?_⟩
      · simp only [Bind.bind, Except.bind, pure, Except.pure, f1]
        rw [hResOk]
      · exact hSh.1
      · have hNoRtF : noRtListBool f.body = true := by
          simp only [numFns, Array.mem_append] at hf
          rcases hf with hI | hE
          · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.1 f (Array.mem_toList_iff.mpr hI)
          · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.1 f (Array.mem_toList_iff.mpr hE)
        have hB : noRtListBool f1.body = true := hSh.2.2.2.1 ▸ hNoRtF
        unfold rcsRewriteInstrs
        have go : ∀ (xs : List Instruction), noRtListBool xs = true →
            noRtListBool (xs.flatMap (rcsRewriteInstr rbnIntRew)) = true := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hL; simp only [noRtListBool, Bool.and_eq_true] at hL
              have hP := (rcsRewriteInstr_preserves_noRt_calls rbnIntRew
                residentInstalledHelperNames.toList
                (fun r hr => List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.1 r (Array.mem_toList_iff.mpr hr))
                (fun r hr => List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.1 r (Array.mem_toList_iff.mpr hr)) x).1 hL.1
              rw [List.flatMap_cons, noRtListBool_append, hP, ih hL.2]; rfl
        exact go f1.body hB
      · have hCallsF : callsInList residentInstalledHelperNames.toList f.body = true := by
          simp only [numFns, Array.mem_append] at hf
          rcases hf with hI | hE
          · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.1 f (Array.mem_toList_iff.mpr hI)
          · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.1 f (Array.mem_toList_iff.mpr hE)
        have hB : callsInList residentInstalledHelperNames.toList f1.body = true := hSh.2.2.2.1 ▸ hCallsF
        unfold rcsRewriteInstrs
        have go : ∀ (xs : List Instruction), callsInList residentInstalledHelperNames.toList xs = true →
            callsInList residentInstalledHelperNames.toList (xs.flatMap (rcsRewriteInstr rbnIntRew)) = true := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hL; simp only [callsInList, Bool.and_eq_true] at hL
              have hP := (rcsRewriteInstr_preserves_noRt_calls rbnIntRew
                residentInstalledHelperNames.toList
                (fun r hr => List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.1 r (Array.mem_toList_iff.mpr hr))
                (fun r hr => List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.1 r (Array.mem_toList_iff.mpr hr)) x).2 hL.1
              rw [List.flatMap_cons, callsInList_append, hP, ih hL.2]; rfl
        exact go f1.body hB
    -- Collect `mapM` over `numFns`
    have hMapM : ∀ (xs : List Function), (∀ f ∈ xs, f ∈ numFns) →
        ∃ ys : List Function,
          xs.mapM (rcsRewriteFn rbnIntRew) = .ok ys ∧
          ys.map (·.name) = xs.map (·.name) ∧
          ∀ g ∈ ys, noRtListBool g.body = true ∧ callsInList residentInstalledHelperNames.toList g.body = true := by
      intro xs
      induction xs with
      | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
      | cons f rest ih =>
          intro hxs
          obtain ⟨g, hOk, hNm, hNoRt, hCalls⟩ := hEach f (hxs f List.mem_cons_self)
          obtain ⟨gs, hRestOk, hRestNm, hRestInv⟩ := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
          refine ⟨g :: gs, ?_, by simp [hNm, hRestNm], fun x hx => ?_⟩
          · simp [List.mapM_cons, hOk, hRestOk, Bind.bind, Except.bind, pure, Except.pure]
          · rcases List.mem_cons.mp hx with rfl | hR
            · exact ⟨hNoRt, hCalls⟩
            · exact hRestInv x hR
    obtain ⟨ys, hOkL, hNmL, hInvL⟩ := hMapM numFns.toList (fun f hf => Array.mem_toList_iff.mp hf)
    refine ⟨ys.toArray, ?_, ?_, fun g hg => hInvL g (List.mem_toArray.mp hg)⟩
    · rw [← Array.toArray_toList (xs := numFns), List.mapM_toArray]
      simp [hOkL, Functor.map, Except.map]
    · rw [Array.toList_map, List.toList_toArray, hNmL, ← Array.toList_map]
      exact numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨numRew, hNumRewOk, hNumRewNames, hNumRewInv⟩ := hNumRew
  let plan2Helpers : Array Function :=
    numRew.map rbnRewriteFn ++ ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions
  let m2_big : Fir.Wasm.Module := {
    m2_num with
    functions := m2_0.functions ++ plan2Helpers
    exports := ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique m2_num.exports }
  have hP2_3 : rlApplyStep false .bigNumeric m2_num = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentBigNumeric.internalize
    have hAllocIn : m2_num.functions.any (·.name == ResidentAllocator.allocateName) = true := by
      simp [m2_num, hSkel2Has ResidentAllocator.allocateName (by decide +kernel)]
    have hOomIn : m2_num.functions.any (·.name == ResidentAllocator.oomTrapName) = true := by
      simp [m2_num, hSkel2Has ResidentAllocator.oomTrapName (by decide +kernel)]
    have hDecIn : m2_num.functions.any (·.name == ResidentRelease.decrementOnceName) = true := by
      simp [m2_num, hSkel2Has ResidentRelease.decrementOnceName (by decide +kernel)]
    have hNumPres : ∀ nm ∈ ResidentNumeric.helperNames, m2_num.functions.any (·.name == nm) = true := by
      intro nm hnm
      have hIn : nm ∈ (numFns.map (·.name)).toList := by
        rw [numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.2.1, rnumFnNames_mem_iff, ← rnum_helperNames_eq_lit]
        exact Array.mem_toList_iff.mpr hnm
      obtain ⟨f, hf, hEqNm⟩ := List.mem_map.mp (Array.toList_map ▸ hIn)
      have hMem : f ∈ m2_num.functions := by
        simp only [m2_num, Array.mem_append]; exact Or.inr (Array.mem_toList_iff.mp hf)
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMem
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_iff_eq.mpr hEqNm⟩
    have hBigNotRes : ∀ nm ∈ ResidentBigNumeric.helperNames,
        (m2_num.imports.any (·.declaration? == some nm) ||
         m2_num.functions.any (·.name == nm) ||
         m2_num.exports.contains nm) = false := by
      intro nm hnm
      have hIn : nm ∈ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
        simp only [Array.toList_append, List.mem_append]; exact Or.inr (Array.mem_toList_iff.mpr hnm)
      have h0 := hNotResNumBig nm hIn
      simp only [Bool.or_eq_false_iff] at h0
      have hNotInNum : numFns.any (·.name == nm) = false := by
        have hAll : (ResidentBigNumeric.helperNames.toList.all fun x =>
            !ResidentNumeric.helperNames.toList.contains x) = true := by
          rw [rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]; decide +kernel
        cases hA : numFns.any (·.name == nm) with
        | false => rfl
        | true =>
            obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
            have hInNum : nm ∈ ResidentNumeric.helperNames.toList := by
              rw [rnum_helperNames_eq_lit, ← rnumFnNames_mem_iff, ← numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.2.1]
              exact Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨_, Array.getElem_mem hi, beq_iff_eq.mp hEq⟩)
            have hC := List.all_eq_true.mp hAll nm (Array.mem_toList_iff.mpr hnm)
            rw [List.contains_iff_mem.mpr hInNum] at hC; cases hC
      have hNotInExp : (ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique m2_0.exports).contains nm = false := by
        have hAll : (ResidentBigNumeric.helperNames.toList.all fun x =>
            !ResidentNumeric.helperNames.toList.contains x) = true := by
          rw [rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]; decide +kernel
        have hNotNum : nm ∉ ResidentNumeric.helperNames.toList := fun hInN => by
          have hC := List.all_eq_true.mp hAll nm (Array.mem_toList_iff.mpr hnm)
          rw [List.contains_iff_mem.mpr hInN] at hC; cases hC
        have go : ∀ (xs : List Name) (acc : Array Name),
            nm ∉ xs → acc.contains nm = false →
            (xs.foldl Fir.Wasm.addUnique acc).contains nm = false := by
          intro xs
          induction xs with
          | nil => intro acc _ hA; exact hA
          | cons x rest ih =>
              intro acc hxs hA
              have hNe : x ≠ nm := fun hEq => hxs (hEq ▸ List.mem_cons_self)
              simp only [List.foldl_cons]
              apply ih _ (fun hR => hxs (List.mem_cons_of_mem _ hR))
              unfold Fir.Wasm.addUnique
              split
              · exact hA
              · rw [← Array.contains_toList, Array.toList_push, List.contains_append,
                  Array.contains_toList, hA]
                simp [hNe.symm]
        rw [← Array.foldl_toList]
        exact go ResidentNumeric.helperNames.toList m2_0.exports hNotNum h0.2
      simp only [m2_num, Array.any_append, h0.1.1, h0.1.2, hNotInNum, hNotInExp, Bool.or_false]
    have hValRew : ResidentCallSite.validateRewrites rbnIntRew m2_num = .ok () := by
      apply linker_validateRewrites_rbnIntRew_ok m2_num hImpNoDecl
      refine ⟨m2_0.functions, rfl, fun f hf hInNum => ?_⟩
      have hInBoth : f.name ∈ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
        simp only [Array.toList_append, List.mem_append]; exact Or.inl hInNum
      have h0 := hNotResNumBig f.name hInBoth
      simp only [Bool.or_eq_false_iff] at h0
      have hAny := h0.1.2
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hf
      have hTrue : m2_0.functions.any (·.name == f.name) = true :=
        Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_self_eq_true f.name⟩
      rw [hTrue] at hAny; cases hAny
    have hRbnDeclOnly : ∀ r ∈ rbnIntRew, ∃ nm, r.target = .declaration nm := by
      have hAll : (rbnIntRew.toList.all fun r => match r.target with | .declaration _ => true | .runtime _ => false) = true := by
        decide +kernel
      intro r hr
      have h := List.all_eq_true.mp hAll r (Array.mem_toList_iff.mpr hr)
      cases hT : r.target with
      | runtime _ => rw [hT] at h; cases h
      | declaration nm => exact ⟨nm, rfl⟩
    have hM2_0Id : m2_0.functions.mapM (rcsRewriteFn rbnIntRew) = .ok m2_0.functions := by
      rw [array_mapM_except_eq_ok m2_0.functions (rcsRewriteFn rbnIntRew) id (fun f hf => by
        unfold rcsRewriteFn
        simp only [m2_0, Array.mem_push] at hf
        rcases hf with hSk | rfl
        · obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hSk
          rw [rcsRefine_empty_body rbnIntRew _ rfl]
          dsimp only
          rw [rcsReserveLocals_ok_of_no_calls rbnIntRew _ (fun _ _ => rfl)]
          simp [Bind.bind, Except.bind, pure, Except.pure, rcsRewriteInstrs]
        · rw [rcsRefine_no_locals rbnIntRew probe2 rfl]
          dsimp only
          have hNoC : ∀ r ∈ rbnIntRew, probe2.body.any (rcsInstrCalls r.target) = false := by
            intro r hr
            obtain ⟨nm, hT⟩ := hRbnDeclOnly r hr
            rw [hT]
            apply List.any_eq_false.mpr
            intro i hi
            obtain ⟨⟨t, idx⟩, ht, rfl⟩ := List.mem_map.mp hi
            have hTIn : t ∈ targets.toList := linker_mem_fst_of_mem_zipIdx ht
            obtain ⟨op, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hTIn)
            simp [rcsInstrCalls]
          rw [rcsReserveLocals_ok_of_no_calls rbnIntRew probe2 hNoC]
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          have hBId : rcsRewriteInstrs rbnIntRew probe2.body = probe2.body := by
            unfold rcsRewriteInstrs
            have go : ∀ (xs : List Instruction),
                (∀ i ∈ xs, ∃ lbl op, i = .block lbl [.call (.runtime op)]) →
                xs.flatMap (rcsRewriteInstr rbnIntRew) = xs := by
              intro xs
              induction xs with
              | nil => intro _; rfl
              | cons i rest ih =>
                  intro hxs
                  obtain ⟨lbl, op, rfl⟩ := hxs i List.mem_cons_self
                  have hFind : rbnIntRew.find? (·.target == .runtime op) = none := by
                    rw [Array.find?_eq_none]
                    intro r hr; obtain ⟨nm, hT⟩ := hRbnDeclOnly r hr; simp [hT]
                  have hOne : rcsRewriteInstr rbnIntRew (.block lbl [.call (.runtime op)]) =
                      [.block lbl [.call (.runtime op)]] := by
                    unfold rcsRewriteInstr rcsRewriteInstrs
                    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                    unfold rcsRewriteInstr
                    rw [hFind]
                  rw [List.flatMap_cons, hOne, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
                  rfl
            exact go probe2.body (fun i hi => by
              obtain ⟨⟨t, idx⟩, ht, rfl⟩ := List.mem_map.mp hi
              obtain ⟨op, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ linker_mem_fst_of_mem_zipIdx ht)
              exact ⟨rlRewriteProbeLabel idx, op, rfl⟩)
          rw [hBId]; rfl)]
      simp
    have hRewMod : ResidentCallSite.rewriteModuleFunctions rbnIntRew m2_num =
        .ok (m2_0.functions ++ numRew) := by
      unfold ResidentCallSite.rewriteModuleFunctions
      rw [hValRew]
      simp only [Bind.bind, Except.bind, m2_num]
      rw [← Array.toArray_toList (xs := m2_0.functions ++ numFns),
        List.mapM_toArray, Array.toList_append, List.mapM_append]
      have hL1 : m2_0.functions.toList.mapM (rcsRewriteFn rbnIntRew) = .ok m2_0.functions.toList := by
        rw [← Array.toArray_toList (xs := m2_0.functions), List.mapM_toArray] at hM2_0Id
        cases h : m2_0.functions.toList.mapM (rcsRewriteFn rbnIntRew) with
        | error e => simp [h, Functor.map, Except.map] at hM2_0Id
        | ok xs =>
            simp only [h, Functor.map, Except.map, Except.ok.injEq] at hM2_0Id
            exact congrArg Except.ok (by simpa using congrArg Array.toList hM2_0Id)
      have hL2 : numFns.toList.mapM (rcsRewriteFn rbnIntRew) = .ok numRew.toList := by
        rw [← Array.toArray_toList (xs := numFns), List.mapM_toArray] at hNumRewOk
        cases h : numFns.toList.mapM (rcsRewriteFn rbnIntRew) with
        | error e => simp [h, Functor.map, Except.map] at hNumRewOk
        | ok xs =>
            simp only [h, Functor.map, Except.map, Except.ok.injEq] at hNumRewOk
            exact congrArg Except.ok (by simpa using congrArg Array.toList hNumRewOk)
      rw [hL1, hL2]
      simp [Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have hRbnM2_0Id : m2_0.functions.map rbnRewriteFn = m2_0.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      unfold rbnRewriteFn
      have hf' := Array.mem_toList_iff.mp hf
      simp only [m2_0, Array.mem_push] at hf'
      rcases hf' with hSk | rfl
      · obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hSk; rfl
      · have hB : probe2.body.map (rbnRewriteInstr rbnReplNames) = probe2.body := by
          apply list_map_eq_self_of_forall; intro i hi
          obtain ⟨⟨t, idx⟩, ht, rfl⟩ := List.mem_map.mp hi
          have hTIn : t ∈ targets.toList := linker_mem_fst_of_mem_zipIdx ht
          obtain ⟨op, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hTIn)
          simp [rbnRewriteInstr, Instruction.mapCalls]
        rw [hB]
    simp only [Bool.false_eq_true, ↓reduceIte, hAllocIn, hOomIn, hDecIn, Bool.and_self,
      show m2_num.memory = some ResidentRuntime.residentMemory from hMem1,
      beq_self_eq_true, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [forIn_array_except_ok (h := fun nm hnm => by rw [hNumPres nm hnm]; rfl)]
    dsimp only
    rw [forIn_array_except_ok (h := fun nm hnm => by rw [hBigNotRes nm hnm]; rfl)]
    dsimp only
    rw [hRewMod]
    have hFnsAppend : m2_0.functions ++ numRew.map rbnRewriteFn ++
        ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions =
        m2_0.functions ++ plan2Helpers := by
      simp only [plan2Helpers, Array.append_assoc]
    simp only [Array.map_append, hRbnM2_0Id, hFnsAppend, m2_big]
    rw [show m2_num.memory = some ResidentRuntime.residentMemory from hMem1]
  -- Properties of `plan2Helpers`
  have hPlan2NoRt : ∀ f ∈ plan2Helpers, noRtListBool f.body = true := by
    intro f hf
    simp only [plan2Helpers, Array.mem_append] at hf
    rcases hf with (hNR | hBI) | hBE
    · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hNR
      exact (rbnRewrite_preserves_calls g.body).1 (hNumRewInv g hg).1
    · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.1 f (Array.mem_toList_iff.mpr hBI)
    · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.1 f (Array.mem_toList_iff.mpr hBE)
  have hPlan2Calls : ∀ f ∈ plan2Helpers, callsInList residentInstalledHelperNames.toList f.body = true := by
    intro f hf
    simp only [plan2Helpers, Array.mem_append] at hf
    rcases hf with (hNR | hBI) | hBE
    · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hNR
      exact (rbnRewrite_preserves_calls g.body).2 (hNumRewInv g hg).2
    · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.1 f (Array.mem_toList_iff.mpr hBI)
    · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.1 f (Array.mem_toList_iff.mpr hBE)
  have hPlan2Names : (plan2Helpers.map (·.name)).toList =
      rnumFnNamesLit ++ rbnFnNamesLit := by
    have hMapRbn : (numRew.map rbnRewriteFn).map (·.name) = numRew.map (·.name) := by
      apply Array.ext'; simp only [Array.toList_map, List.map_map]
      apply List.map_congr_left; intro f _; rfl
    simp only [plan2Helpers, Array.map_append, Array.toList_append, hMapRbn, hNumRewNames,
      List.append_assoc]
    have hBigN := numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.2.2
    simp only [Array.map_append, Array.toList_append] at hBigN
    rw [hBigN]
  -- `collectRuntimeOps m2_big.functions = ops`
  have hOpsM2Big : collectRuntimeOps m2_big.functions = ops := by
    have hEq : m2_big.functions = skeletons2.push probe2 ++ plan2Helpers := rfl
    rw [hEq, collectRuntimeOps_append_no_ops _ plan2Helpers (fun f hf =>
      noRuntimeOpInstr_of_noRtListBool f.body (hPlan2NoRt f hf))]
    have hSkelNo : ∀ f ∈ skeletons2, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i := by
      intro f hf i hi; obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf; cases hi
    exact collectRuntimeOps_probe_eq skeletons2 ops hSkelNo (hOpsCollect1 ▸ collectRuntimeOps_nodup userFns)
  -- Steps 4..17 of Plan 2 are all exact identities on `m2_big`!
  have hImpNoDeclBig : ∀ (ds : Array Name),
      ds.filter (fun d => m2_big.imports.any (·.declaration? == some d)) = #[] := by
    intro ds
    rw [Array.filter_eq_empty_iff]; intro d _
    cases hA : m2_big.imports.any (·.declaration? == some d) with
    | false => simp
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
  have hImpAnyFalseBig : ∀ d, m2_big.imports.any (·.declaration? == some d) = false := by
    intro d
    cases hA : m2_big.imports.any (·.declaration? == some d) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
  have hImpFiltIdBig : m2_big.imports.filter (fun imp =>
      match imp.declaration? with | some d => !(#[] : Array Name).contains d | none => true) = m2_big.imports := by
    apply Array.ext'; rw [Array.toList_filter]
    apply List.filter_eq_self.mpr; intro imp himp
    rw [hImpNoDecl imp (Array.mem_toList_iff.mp himp)]
  have hBigHas : ∀ nm ∈ residentInstalledHelperNames.toList,
      m2_big.functions.any (·.name == nm) = true := by
    intro nm hnm
    simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append] at hnm
    rcases hnm with (hP1 | hNum) | hBig
    · simp only [m2_big, Array.any_append]
      rw [hSkel2Has nm (by simp only [Array.toList_append, List.mem_append]; exact hP1)]; rfl
    · have hIn : nm ∈ (plan2Helpers.map (·.name)).toList := by
        rw [hPlan2Names, List.mem_append]; exact Or.inl ((rnumFnNames_mem_iff nm).mpr (rnum_helperNames_eq_lit ▸ hNum))
      obtain ⟨f, hf, hEqNm⟩ := List.mem_map.mp (Array.toList_map ▸ hIn)
      have hMem : f ∈ m2_big.functions := by
        simp only [m2_big, Array.mem_append]; exact Or.inr (Array.mem_toList_iff.mp hf)
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMem
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_iff_eq.mpr hEqNm⟩
    · have hIn : nm ∈ (plan2Helpers.map (·.name)).toList := by
        rw [hPlan2Names, List.mem_append]; exact Or.inr ((rbnFnNames_mem_iff nm).mpr (rbn_helperNames_eq_lit ▸ hBig))
      obtain ⟨f, hf, hEqNm⟩ := List.mem_map.mp (Array.toList_map ▸ hIn)
      have hMem : f ∈ m2_big.functions := by
        simp only [m2_big, Array.mem_append]; exact Or.inr (Array.mem_toList_iff.mp hf)
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMem
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_iff_eq.mpr hEqNm⟩
  have hP2_4 : rlApplyStep false .natArithmeticAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentNatArithmetic.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, hImpNoDeclBig,
      pure, Except.pure, Except.mapError]
  have hP2_5 : rlApplyStep false .fixedWidthAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentFixedWidth.internalizeAvailable
    simp [hImpNoDeclBig, pure, Except.pure, Except.mapError]
  have hP2_6 : rlApplyStep false .floatAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentFloat.internalizeAvailable
    have hRtF : m2_big.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = false := by
      cases hA : m2_big.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : m2_big.runtimeOperations[i] ∈ ops := by
            rw [← hOps1]; exact Array.getElem_mem hi
          have hU := hUnhandled _ hMem
          unfold UnhandledOp at hU
          cases hR : rfRuntimeName? m2_big.runtimeOperations[i] with
          | none => rw [hR] at hEq; cases hEq
          | some _ => rw [hR] at hU; simp at hU
    simp [Bool.false_eq_true, ↓reduceIte, hImpNoDeclBig, hRtF,
      pure, Except.pure, Except.mapError]
  have hP2_7 : rlApplyStep false .arraysTrustedAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only
    unfold ResidentArray.internalizeAvailableTrusted rarrInternalizeSelected
    have hAlloc1 := hBigHas ResidentAllocator.allocateName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hAlloc2 := hBigHas ResidentAllocator.recycleName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hAlloc3 := hBigHas ResidentAllocator.oomTrapName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hNum1 := hBigHas ResidentNumeric.validateNaturalName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hNum2 := hBigHas ResidentNumeric.naturalLowName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hNum3 := hBigHas ResidentNumeric.naturalHighName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hOwn1 := hBigHas ResidentReferenceCount.incrementOnceName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hOwn2 := hBigHas ResidentRelease.decrementOnceName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hMapId : (m2_big.functions.map fun f => { f with body := f.body.map (rarrRewriteInstr #[]) }) =
        m2_big.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      have hB : f.body.map (rarrRewriteInstr #[]) = f.body := by
        apply Instruction.mapCalls_list_eq_self <;> simp
      cases f; simp [hB]
    have hFiltCS : ResidentArray.trustedCallSiteRewrites.filter (fun rw_ =>
        match rw_.target with | .declaration _ => false | .runtime _ => false) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro r _; cases r.target <;> simp
    have hSelEmpty : (rarrFunctionsFor rarrTrustedCalls).filter
        (fun f => (#[] : Array Name).contains f.name) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro _ _; simp
    simp only [hImpNoDeclBig, Bool.false_eq_true, ↓reduceIte, hAlloc1, hAlloc2, hAlloc3,
      Bool.and_self, m2_big, m2_num, m2_0, hMem1, beq_self_eq_true, Bind.bind, Except.bind,
      pure, Except.pure, Except.mapError]
    rw [forIn_array_except_ok (h := fun nm hnm => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl
      · simp only [m2_big, m2_num, m2_0] at hNum1; rw [hNum1]; rfl
      · simp only [m2_big, m2_num, m2_0] at hNum2; rw [hNum2]; rfl
      · simp only [m2_big, m2_num, m2_0] at hNum3; rw [hNum3]; rfl)]
    dsimp only
    rw [forIn_array_except_ok (h := fun nm hnm => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl
      · simp only [m2_big, m2_num, m2_0] at hOwn1; rw [hOwn1]; rfl
      · simp only [m2_big, m2_num, m2_0] at hOwn2; rw [hOwn2]; rfl)]
    simp only [Array.contains_empty, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Array.map_empty,
      array_forIn_empty, rarrTrustedCalls, pure, Except.pure]
    rw [array_filter_eq_empty_of_false _ _ (fun r _ => by cases r.target <;> rfl),
      rcsRewriteModuleFunctions_empty]
    simp only [hMapId, array_filter_const_false, Array.append_empty,
      Array.foldl_empty, hOpsM2Big, m2_big, m2_0, hOps1]
    rw [array_filter_eq_self_of_true _ _ (fun imp _ => by cases imp.declaration? <;> rfl),
      ← hOps1, ← hMem1]
  have hP2_8 : rlApplyStep false .byteArraysTrustedAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentByteArray.internalizeAvailableTrusted
    simp [hImpNoDeclBig, pure, Except.pure, Except.mapError]
  have hP2_9 : rlApplyStep false .natModAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentNatMod.internalizeAvailable
    simp [hImpAnyFalseBig, pure, Except.pure, Except.mapError]
  have hP2_10 : rlApplyStep false .natShiftAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentNatShift.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, hImpAnyFalseBig,
      pure, Except.pure, Except.mapError]
  have hP2_11 : rlApplyStep false .platformAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentPlatform.internalizeAvailable
    simp [hImpAnyFalseBig, pure, Except.pure, Except.mapError]
  have hP2_12 : rlApplyStep false .usizeAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentUSize.internalizeAvailable
    have hMapId : (m2_big.functions.map fun f => { f with body := f.body.map (rusizeRewriteInstr #[]) }) =
        m2_big.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      have hB : f.body.map (rusizeRewriteInstr #[]) = f.body := by
        apply Instruction.mapCalls_list_eq_self <;> simp
      cases f; simp [hB]
    have hFiltCS : ResidentUSize.callSiteRewrites.filter (fun rw_ =>
        match rw_.target with | .declaration _ => false | .runtime _ => false) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro r _; cases r.target <;> simp
    have hSelEmpty : ResidentUSize.functions.filter (fun _ => false) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro _ _; simp
    simp only [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, beq_self_eq_true,
      hImpNoDeclBig, Array.any_empty, Array.contains_empty, array_forIn_empty, Array.map_empty,
      hSelEmpty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [array_filter_eq_empty_of_false _ _ (fun r _ => by cases r.target <;> rfl),
      rcsRewriteModuleFunctions_empty]
    simp only [hMapId, Array.append_empty, Array.foldl_empty, hOpsM2Big, m2_big, m2_0, hOps1]
    rw [array_filter_eq_self_of_true _ _ (fun imp _ => by cases imp.declaration? <;> rfl),
      ← hOps1, ← hMem1]
  have hP2_13 : rlApplyStep false .stringOperationsAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentString.internalizeAvailable
    simp [hImpNoDeclBig, pure, Except.pure, Except.mapError]
  have hP2_14 : rlApplyStep false .hashAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentHash.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, hImpNoDeclBig,
      pure, Except.pure, Except.mapError]
  have hP2_15 : rlApplyStep false .nameAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentName.internalizeAvailable
    have hF : m2_big.imports.filter (·.declaration? == some ResidentName.declaration) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro imp himp; simp [hImpNoDecl imp himp]
    simp [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, hF,
      pure, Except.pure, Except.mapError]
  have hP2_16 : rlApplyStep false .stringLiterals m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only
    unfold ResidentLiteral.internalizeStrings rlitInternalizeMatching
    have hHas := hBigHas ResidentAllocator.allocateName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hF : m2_big.runtimeOperations.filter ResidentLiteral.isStringLiteral = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps1 ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hMapId : m2_big.functions.map (rlitRewriteFn (Std.HashMap.emptyWithCapacity 0)) = m2_big.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rlitRewriteFn
      have hB : f.body.map (rlitRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body := by
        apply Instruction.mapCalls_list_eq_self <;> simp
      cases f; simp [hB]
    have hUpd : Fir.Wasm.updateRuntimeOps m2_big.runtimeOperations #[] #[] = m2_big.runtimeOperations := by
      simp [Fir.Wasm.updateRuntimeOps, collectRuntimeOpsFrom]
    simp only [Bool.false_eq_true, ↓reduceIte, hHas,
      show m2_big.memory = some ResidentRuntime.residentMemory from hMem1,
      beq_self_eq_true, hF, Array.toList_empty, List.zipIdx_nil,
      Array.mapM_empty, Array.foldlM_empty, Array.size_empty,
      array_foldl_empty_0, Array.map_empty, hMapId, hUpd, Array.append_empty,
      show m2_big.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [show m2_big.runtimeOperations = ops from hOps1, ← hImp1, ← hOps1, ← hMem1]
  have hP2_17 : rlApplyStep false .fallbacksAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentFallback.internalizeAvailable
    simp [hImpNoDeclBig, pure, Except.pure, Except.mapError]
  have hPlan2StepsOk : rlApplySteps false plan2Steps.toList m2_0 = .ok m2_big := by
    simp only [plan2Steps, rlApplySteps, Bind.bind, Except.bind, pure, Except.pure]
    rw [hP2_1]; dsimp only
    rw [hP2_2]; dsimp only
    rw [hP2_3]; dsimp only
    rw [hP2_4]; dsimp only
    rw [hP2_5]; dsimp only
    rw [hP2_6]; dsimp only
    rw [hP2_7]; dsimp only
    rw [hP2_8]; dsimp only
    rw [hP2_9]; dsimp only
    rw [hP2_10]; dsimp only
    rw [hP2_11]; dsimp only
    rw [hP2_12]; dsimp only
    rw [hP2_13]; dsimp only
    rw [hP2_14]; dsimp only
    rw [hP2_15]; dsimp only
    rw [hP2_16]; dsimp only
    rw [hP2_17]
  -- Now finish `rlApplyPersistentPlan plan2Steps m1`
  let m2PreTC : Fir.Wasm.Module := {
    m2_big with
    functions := m1.functions ++ plan2Helpers
    imports := ops.mapIdx Fir.Wasm.runtimeImport
    runtimeOperations := ops }
  have hPlan2Ok : rlApplyPersistentPlan plan2Steps m1 = .ok m2PreTC := by
    unfold rlApplyPersistentPlan
    have hNE : plan2Steps.isEmpty = false := rfl
    have hNotProbeAny : m1.functions.any (·.name == rlRewriteProbeName) = false := by
      cases hA : m1.functions.any (·.name == rlRewriteProbeName) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : m1.functions[i] ∈ userFns ++ p1Fns := by
            rw [← hFns1]; exact Array.getElem_mem hi
          have hNmEq := beq_iff_eq.mp hEq
          rw [Array.mem_append] at hMem
          rcases hMem with hU | hP
          · exact absurd hNmEq (hNoProbe _ hU)
          · rcases hP1FnsMem _ hP with hP1 | hMid
            · have hInAll : rlRewriteProbeName ∈ residentInstalledHelperNames.toList := by
                have hInP1 : rlRewriteProbeName ∈ (plan1Helpers.map (·.name)).toList :=
                  Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨_, hP1, hNmEq⟩)
                rw [plan1Helpers_facts.1, List.mem_append] at hInP1
                simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append]
                rcases hInP1 with hA | hB
                · exact Or.inl (Or.inl (Or.inl ((allocFnNames_mem_iff _).mp hA)))
                · exact Or.inl (Or.inl (Or.inr hB))
              exact absurd hInAll residentInstalledHelperNames_facts.2.2.2.2.2.1
            · exact absurd hNmEq (hP1Mid.2 _ hMid).1
    simp only [hNE, hNotProbeAny, Bool.false_eq_true, ↓reduceIte, hNoExt, Array.filter_empty,
      Array.map_empty, Array.append_empty]
    have hTargetsEq : m1.runtimeOperations.map CallTarget.runtime = targets := by rw [hOps1]
    rw [hTargetsEq]
    change (rlApplySteps false plan2Steps.toList m2_0 >>= fun planned => _) = _
    rw [hPlan2StepsOk]
    simp only [Bind.bind, Except.bind]
    have hPrefixLe : (m1.functions.map fun f => { f with body := [] }).size + 1 ≤ m2_big.functions.size := by
      simp [m2_big, m2_0, skeletons2]
    simp only [hPrefixLe, ↓reduceIte]
    have hAt : ∀ index, index < skeletons2.size →
        m2_big.functions[index]! = skeletons2[index]! ∧ skeletons2[index]!.body = [] := by
      intro index hLt
      have hLt1 : index < (skeletons2.push probe2).size := by simp; omega
      have hLt2 : index < m2_big.functions.size := by simp [m2_big, m2_0]; omega
      constructor
      · simp only [getElem!_pos, hLt, hLt2, m2_big, m2_0]
        rw [Array.getElem_append_left hLt1, Array.getElem_push_lt hLt]
      · simp only [getElem!_pos, hLt, skeletons2, Array.getElem_map]
    rw [forIn_range_except_ok (h := fun index hLt => by
      have ⟨hEqFn, hBEmpty⟩ := hAt index hLt
      simp only [hEqFn, hBEmpty, skeletons2, beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte]; rfl)]
    dsimp only
    have hProbeAt : m2_big.functions[skeletons2.size]! = probe2 := by
      have hLt1 : skeletons2.size < (skeletons2.push probe2).size := by simp
      have hLt2 : skeletons2.size < m2_big.functions.size := by simp [m2_big, m2_0]; omega
      simp only [getElem!_pos, hLt2, m2_big, m2_0]
      rw [Array.getElem_append_left hLt1, Array.getElem_push_eq]
    have hProbeLen : probe2.body.length = targets.size := by simp [probe2]
    rw [hProbeAt]
    simp only [probe2, beq_self_eq_true, hProbeLen, Bool.and_self, ↓reduceIte]
    have hAllUnch : ∀ entry ∈ (targets.zip probe2.body.toArray).zipIdx,
        entry.1.2 = .block (rlRewriteProbeLabel entry.2) [.call entry.1.1] := by
      intro entry hentry
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hentry
      have hLt : i < targets.size := by
        simp only [Array.size_zipIdx, Array.size_zip, List.size_toArray, hProbeLen, Nat.min_self] at hi
        exact hi
      rw [← hAt]
      simp [probe2]
    rw [forIn_array_except_const (h := fun entry hentry => by
      have hE := hAllUnch entry hentry
      simp only [hE, beq_self_eq_true, ↓reduceIte]; rfl)]
    dsimp only
    have hCSR : rlAvailableCallSiteRewrites plan2Steps m1 = #[] := by
      unfold rlAvailableCallSiteRewrites
      rw [hNoExt, Array.filter_eq_empty_iff]
      intro r hr
      obtain ⟨s, hs, hrIn⟩ := Array.mem_flatMap.mp hr
      have hAll := Array.all_eq_true'.mp (callSiteRewritesForStep_runtime_getTag s) r hrIn
      cases hT : r.target with
      | declaration _ => simp
      | runtime ro =>
          rw [hT] at hAll
          have hGT : ro = .getTag := beq_iff_eq.mp hAll
          subst hGT
          cases hC : m1.runtimeOperations.contains .getTag with
          | false => dsimp only; rw [hC]; decide
          | true =>
              have hCL : m1.runtimeOperations.toList.contains .getTag = true := by
                rwa [Array.contains_toList]
              have hMem := Array.mem_toList_iff.mp (List.contains_iff_mem.mp hCL)
              exact absurd rfl (hUnhandled .getTag (hOps1 ▸ hMem)).1
    rw [hCSR]
    have hValRew : ResidentCallSite.validateRewrites #[] m1 = .ok () := rfl
    rw [hValRew]
    simp only [Except.mapError]
    have hBatch : m1.functions.mapM (rlRewriteFunctionBatch (rlRewritePlanMk {} #[])) =
        .ok m1.functions := by
      rw [array_mapM_except_eq_ok m1.functions _ id (fun f _ => by
        unfold rlRewriteFunctionBatch
        dsimp only
        rw [refineFunctionLocals_empty, rcsReserveLocals_ok_of_no_calls #[] f (fun _ h => by simp at h)]
        simp [Except.mapError, Bind.bind, Except.bind, pure, Except.pure])]
      simp
    rw [hBatch]
    dsimp only
    have hNewFns : m2_big.functions.extract (skeletons2.size + 1) m2_big.functions.size = plan2Helpers := by
      have hSz : skeletons2.size + 1 = (skeletons2.push probe2).size := by simp
      rw [hSz]; exact array_extract_append_right (skeletons2.push probe2) plan2Helpers
    rw [hNewFns]
    have hOpsFinal : collectRuntimeOps (m1.functions ++ plan2Helpers) = ops := by
      rw [hFns1, Array.append_assoc]
      rw [collectRuntimeOps_append_no_ops userFns (p1Fns ++ plan2Helpers) (fun f hf => by
        rw [Array.mem_append] at hf
        rcases hf with h1 | h2
        · rcases hP1FnsMem f h1 with hP1 | hMid
          · exact noRuntimeOpInstr_of_noRtListBool f.body
              (List.all_eq_true.mp plan1Helpers_facts.2.1 f (Array.mem_toList_iff.mpr hP1))
          · exact noRuntimeOpInstr_of_noRtListBool f.body (hP1Mid.2 f hMid).2.2.1
        · exact noRuntimeOpInstr_of_noRtListBool f.body (hPlan2NoRt f h2))]
      exact hOpsCollect1
    simp only [hOpsFinal, m2PreTC, m2_big, m2_num, m2_0, hExtFiltEmpty, Array.append_empty,
      pure, Except.pure]
  -- Step C: `helperTailCalls userFns.size m2PreTC`
  let extraHelpers := (p1Fns ++ plan2Helpers).map fun f => (TailCall.rewriteFunction f).1
  let m2 := rlHelperTailCalls userFns.size m2PreTC
  have hM2Fns : m2.functions = userFns ++ extraHelpers := by
    unfold m2 rlHelperTailCalls
    dsimp only
    rw [show m2PreTC.functions = userFns ++ (p1Fns ++ plan2Helpers) by
      simp [m2PreTC, p1Fns, hFns1, Array.append_assoc]]
    apply Array.ext
    · simp [extraHelpers]
    · intro i hi1 hi2
      simp only [Array.getElem_mapIdx]
      by_cases hLt : i < userFns.size
      · simp only [hLt, ↓reduceIte, Array.getElem_append_left]
      · have hGe : userFns.size ≤ i := Nat.le_of_not_lt hLt
        simp only [hLt, ↓reduceIte, Array.getElem_append_right hGe, extraHelpers, Array.getElem_map]
  have hRunSteps : rlApplyStepsPlanned userFns.size tailSteps #[] m1 = .ok m2 := by
    simp only [tailSteps, rlApplyStepsPlanned, rlIsTailCallStep, rlRequiresMaterializedBodies,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    have hEmp1 : rlApplyPersistentPlan #[] m1 = .ok m1 := rfl
    rw [hEmp1]; dsimp only
    rw [hCacheStep]; dsimp only
    change (rlApplyPersistentPlan plan2Steps m1 >>= fun mod =>
      rlApplyPersistentPlan #[] (rlHelperTailCalls userFns.size mod)) = .ok m2
    rw [hPlan2Ok]; rfl
  have hRawHelperInv : ∀ f ∈ p1Fns ++ plan2Helpers,
      noRtListBool f.body = true ∧ callsInList residentInstalledHelperNames.toList f.body = true := by
    intro f hf
    rw [Array.mem_append] at hf
    rcases hf with h1 | h2
    · rcases hP1FnsMem f h1 with hP1 | hMid
      · exact ⟨List.all_eq_true.mp plan1Helpers_facts.2.1 f (Array.mem_toList_iff.mpr hP1),
               List.all_eq_true.mp plan1Helpers_facts.2.2.1 f (Array.mem_toList_iff.mpr hP1)⟩
      · exact ⟨(hP1Mid.2 f hMid).2.2.1, (hP1Mid.2 f hMid).2.2.2⟩
    · exact ⟨hPlan2NoRt f h2, hPlan2Calls f h2⟩
  have hExtraNames :
      (extraHelpers.map (·.name)).toList.Nodup ∧
      ∀ nm, nm ∈ (extraHelpers.map (·.name)).toList ↔
        nm ∈ residentInstalledHelperNames.toList ∨ nm ∈ (p1Mid.map (·.name)).toList := by
    have hSame : extraHelpers.map (·.name) = (p1Fns ++ plan2Helpers).map (·.name) := by
      apply Array.ext'; simp only [extraHelpers, Array.toList_map, List.map_map]
      apply List.map_congr_left; intro f hf
      have hI := hRawHelperInv f (Array.mem_toList_iff.mp hf)
      exact (tailCall_rewriteFunction_preserves_noRt_calls f hI.1 hI.2).1
    have hAllocNames : ((ResidentAllocator.functions 0).map (·.name)).toList = allocFnNamesLit := by
      decide +kernel
    have hRCNames : (#[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0].map (·.name)).toList =
        [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
          ResidentRelease.decrementOnceName] := by decide +kernel
    have hEqList : (extraHelpers.map (·.name)).toList =
        allocFnNamesLit ++ (p1Mid.map (·.name)).toList ++
          [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
            ResidentRelease.decrementOnceName] ++
          rnumFnNamesLit ++ rbnFnNamesLit := by
      rw [hSame, Array.map_append, Array.toList_append, hPlan2Names]
      simp only [p1Fns, Array.map_append, Array.toList_append, hAllocNames, hRCNames, List.append_assoc]
    have hBaseNd : (allocFnNamesLit ++
        [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
          ResidentRelease.decrementOnceName] ++ rnumFnNamesLit ++ rbnFnNamesLit).Nodup := by
      decide +kernel
    have hBaseMem : ∀ nm, nm ∈ (allocFnNamesLit ++
        [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
          ResidentRelease.decrementOnceName] ++ rnumFnNamesLit ++ rbnFnNamesLit) ↔
        nm ∈ residentInstalledHelperNames.toList := by
      intro nm
      rw [residentInstalledHelperNames_eq_lit]
      simp only [residentInstalledHelperNamesLit, List.mem_append, allocFnNames_mem_iff,
        rnumFnNames_mem_iff, rbnFnNames_mem_iff]
    have hNd : (extraHelpers.map (·.name)).toList.Nodup := by
      rw [hEqList]
      have hPerm : List.Perm
          (allocFnNamesLit ++ (p1Mid.map (·.name)).toList ++
            [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
              ResidentRelease.decrementOnceName] ++ rnumFnNamesLit ++ rbnFnNamesLit)
          ((allocFnNamesLit ++
            [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
              ResidentRelease.decrementOnceName] ++ rnumFnNamesLit ++ rbnFnNamesLit) ++
            (p1Mid.map (·.name)).toList) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        exact List.perm_append_comm
      rw [hPerm.nodup_iff, List.nodup_append]
      refine ⟨hBaseNd, hP1Mid.1, fun x hx y hy hEq => ?_⟩
      subst hEq
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hy)
      exact (hP1Mid.2 f (Array.mem_toList_iff.mp hf)).2.1 ((hBaseMem f.name).mp hx)
    refine ⟨hNd, fun nm => ?_⟩
    rw [hEqList]
    simp only [List.mem_append]
    rw [← hBaseMem nm]
    simp only [List.mem_append]
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · rintro ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  have hExtraAlloc :
      ResidentAllocator.frontierFunction 0 ∈ extraHelpers ∧
      ResidentAllocator.setFrontierFunction 0 ∈ extraHelpers ∧
      ResidentAllocator.rewindFunction 0 ∈ extraHelpers ∧
      ResidentAllocator.allocateFunction 0 ∈ extraHelpers := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← plan1Helpers_facts.2.2.2.2.2.1.1]
      exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hP1HelpersSub _ plan1Helpers_facts.2.2.2.2.1.1)), rfl⟩
    · rw [← plan1Helpers_facts.2.2.2.2.2.1.2.1]
      exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hP1HelpersSub _ plan1Helpers_facts.2.2.2.2.1.2.1)), rfl⟩
    · rw [← plan1Helpers_facts.2.2.2.2.2.1.2.2.1]
      exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hP1HelpersSub _ plan1Helpers_facts.2.2.2.2.1.2.2.1)), rfl⟩
    · rw [← plan1Helpers_facts.2.2.2.2.2.1.2.2.2]
      exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hP1HelpersSub _ plan1Helpers_facts.2.2.2.2.1.2.2.2)), rfl⟩
  have hExtraMid : ∀ f ∈ p1Mid, (TailCall.rewriteFunction f).1 ∈ extraHelpers := by
    intro f hf
    exact Array.mem_map.mpr ⟨f, Array.mem_append.mpr (Or.inl (by simp [p1Fns, hf])), rfl⟩
  have hExtraInv : ∀ f ∈ extraHelpers,
      noRtListBool f.body = true ∧ callsInList residentInstalledHelperNames.toList f.body = true := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    have hI := hRawHelperInv g hg
    have hP := tailCall_rewriteFunction_preserves_noRt_calls g hI.1 hI.2
    exact ⟨hP.2.1, hP.2.2⟩
  have hAddUniqueMem : ∀ (xs : List Name) (acc : Array Name) (e : Name),
      e ∈ acc → e ∈ xs.foldl Fir.Wasm.addUnique acc := by
    intro xs
    induction xs with
    | nil => intro acc e he; exact he
    | cons x rest ih =>
        intro acc e he
        simp only [List.foldl_cons]
        apply ih
        unfold Fir.Wasm.addUnique
        split
        · exact he
        · exact Array.mem_push.mpr (Or.inl he)
  have hExpKeep : ∀ e ∈ m1.exports, e ∈ m2.exports := by
    intro e he
    change e ∈ ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique
      (ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique m1.exports)
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact hAddUniqueMem _ _ e (hAddUniqueMem _ _ e he)
  exact ⟨m2, extraHelpers, hRunSteps, hM2Fns, hExtraNames, hExtraAlloc, hExtraMid, hExtraInv,
    rfl, rfl, hInit1, hGlob1, hMem1, rfl, rfl, rfl, hExpKeep⟩

end Fir.Compiler.LinkCoverage
