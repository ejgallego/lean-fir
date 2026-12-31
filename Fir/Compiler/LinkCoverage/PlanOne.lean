import Fir.Compiler.LinkCoverage.PlanFacts

/-! Runtime operations that the first plan leaves. -/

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

/-- **Plan 1 Steps 1–5 (`getObjTagNatAvailable`..`closureMatches`) on Unhandled Ops:**
Installs `ResidentAllocator.functions 0`, `ResidentAllocator.helperNames`, and
`#[rprHeapStartGlobal]` while leaving all other fields unchanged. -/
private theorem plan1_head5_unhandled_ops (m0 : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hImp : m0.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps : m0.runtimeOperations = ops)
    (hInit : m0.initializers = #[])
    (hGlob : m0.globals = #[])
    (hMem : m0.memory = some ResidentRuntime.residentMemory)
    (hNoHeadOps : ∀ op ∈ ops,
      ResidentRuntime.supportsReadProjection op = false ∧
      ResidentRuntime.supportsClosureProjection op = false ∧
      ResidentRuntime.isClosureMatch op = false ∧
      rrIsClosureAppOp op = false)
    (hFnDisj : ∀ f ∈ m0.functions, f.name ∉ residentInstalledHelperNames.toList)
    (hExpDisj : ∀ e ∈ m0.exports, e ∉ residentInstalledHelperNames.toList) :
    rlApplySteps false
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections, .closureMatches]
      m0 = .ok {
        m0 with
        functions := m0.functions ++ ResidentAllocator.functions 0
        exports := m0.exports ++ ResidentAllocator.helperNames
        memory := some ResidentRuntime.residentMemory
        globals := #[rprHeapStartGlobal] } := by
  have hImpNoDecl : ∀ imp ∈ m0.imports, imp.declaration? = none := by
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (hImp ▸ himp)
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hStep1 : rlApplyStep false .getObjTagNatAvailable m0 = .ok m0 := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRuntime.internalizeGetObjTagNat
    have hF : m0.imports.filter (·.declaration? == some ResidentRuntime.getObjTagNatDeclaration) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro imp himp; simp [hImpNoDecl imp himp]
    simp [rrValidateInput, hF, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  have hStep2 : rlApplyStep false .readProjections m0 = .ok m0 := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRuntime.internalizeReadProjections
    have hF : m0.runtimeOperations.filter ResidentRuntime.supportsReadProjection = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      simp [(hNoHeadOps op (hOps ▸ hop)).1]
    simp only [rrValidateInput, rrValidateOutput, rrInternalizeOpsUnchecked, Bool.false_eq_true,
      ↓reduceIte, hF, Array.mapM_empty, Array.isEmpty_empty, Bind.bind, Except.bind, pure,
      Except.pure, Except.mapError]
  let mAlloc : Fir.Wasm.Module := {
    m0 with
    functions := m0.functions ++ ResidentAllocator.functions 0
    exports := m0.exports ++ ResidentAllocator.helperNames
    memory := some ResidentRuntime.residentMemory
    globals := #[rprHeapStartGlobal] }
  have hNotRes : ∀ nm ∈ residentInstalledHelperNames.toList,
      (m0.imports.any (·.declaration? == some nm) ||
       m0.functions.any (·.name == nm) ||
       m0.exports.contains nm) = false := by
    intro nm hnm
    have hI : m0.imports.any (·.declaration? == some nm) = false := by
      cases hA : m0.imports.any (·.declaration? == some nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hF : m0.functions.any (·.name == nm) = false := by
      cases hA : m0.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          exact absurd (beq_iff_eq.mp hEq ▸ hnm) (hFnDisj _ (Array.getElem_mem hi))
    have hE : m0.exports.contains nm = false := by
      cases hC : m0.exports.contains nm with
      | false => rfl
      | true =>
          have hCL : m0.exports.toList.contains nm = true := by rwa [Array.contains_toList]
          exact absurd hnm (hExpDisj nm (Array.mem_toList_iff.mp (List.contains_iff_mem.mp hCL)))
    rw [hI, hF, hE]; rfl
  have hStep3 : rlApplyStep false .allocator m0 = .ok mAlloc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentAllocator.install
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
      Except.mapError, hMem, beq_self_eq_true]
    rw [forIn_array_except_ok (h := fun nm hnm => by
      have hIn : nm ∈ residentInstalledHelperNames.toList := by
        simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Array.mem_toList_iff.mpr hnm)))
      rw [hNotRes nm hIn]; rfl)]
    simp [Module.cacheGlobalCount, hInit, hGlob, mAlloc, rprHeapStartGlobal]
    rfl
  have hStep4 : rlApplyStep false .closureProjections mAlloc = .ok mAlloc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRuntime.internalizeClosureProjections
    have hNoCA : mAlloc.runtimeOperations.any rrIsClosureAppOp = false := by
      cases hA : mAlloc.runtimeOperations.any rrIsClosureAppOp with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : mAlloc.runtimeOperations[i] ∈ ops := by rw [← hOps]; exact Array.getElem_mem hi
          rw [(hNoHeadOps _ hMem).2.2.2] at hEq; cases hEq
    have hF : mAlloc.runtimeOperations.filter ResidentRuntime.supportsClosureProjection = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      simp [(hNoHeadOps op (hOps ▸ hop)).2.1]
    simp only [rrValidateInput, rrValidateOutput, rrInternalizeOpsUnchecked, Bool.false_eq_true,
      ↓reduceIte, hNoCA, hF, Array.mapM_empty, Array.isEmpty_empty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  have hStep5 : rlApplyStep false .closureMatches mAlloc = .ok mAlloc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRuntime.internalizeClosureMatches
    have hNoCA : mAlloc.runtimeOperations.any rrIsClosureAppOp = false := by
      cases hA : mAlloc.runtimeOperations.any rrIsClosureAppOp with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : mAlloc.runtimeOperations[i] ∈ ops := by rw [← hOps]; exact Array.getElem_mem hi
          rw [(hNoHeadOps _ hMem).2.2.2] at hEq; cases hEq
    have hF : mAlloc.runtimeOperations.filter ResidentRuntime.isClosureMatch = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      simp [(hNoHeadOps op (hOps ▸ hop)).2.2.1]
    simp only [rrValidateInput, Bool.false_eq_true,
      ↓reduceIte, hF, Array.isEmpty_empty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  simp only [rlApplySteps, Bind.bind, Except.bind, pure, Except.pure]
  rw [hStep1]; dsimp only
  rw [hStep2]; dsimp only
  rw [hStep3]; dsimp only
  rw [hStep4]; dsimp only
  rw [hStep5]

/-- **Plan 1 Steps 7–12 (`immediateNaturals`..`tagSetters`) on Unhandled Ops:**
Starting from a post-allocator (and optionally post-constructor) module `mA` whose remaining
runtime operations `ops` are all `UnhandledOp`, installs `#[rrcIncOnceFn, releaseHeaderFunction, decOnce0]`. -/
private theorem plan1_tail6_unhandled_ops (mA : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hImp : mA.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps : mA.runtimeOperations = ops)
    (hOpsCollect : collectRuntimeOps mA.functions = ops)
    (hMem : mA.memory = some ResidentRuntime.residentMemory)
    (hCDs : mA.closureDescriptors = #[])
    (hUnhandled : ∀ op ∈ ops, UnhandledOp op)
    (hHasAlloc : mA.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hHasRec : mA.functions.any (·.name == ResidentAllocator.recycleName) = true)
    (hNoCD : ∀ f ∈ mA.functions, ∀ i ∈ f.body, NoCheckedDecInstr i)
    (hNotRC : ∀ nm ∈ #[ResidentReferenceCount.incrementOnceName,
        ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList,
      (mA.imports.any (·.declaration? == some nm) ||
       mA.functions.any (·.name == nm) ||
       mA.exports.contains nm) = false) :
    rlApplySteps false
      [.immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]
      mA = .ok {
        mA with
        functions := mA.functions ++ #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0] } := by
  have hExtFiltEmpty : mA.imports.filter (·.operation?.isNone) = #[] := by
    rw [hImp, Array.filter_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; simp [Fir.Wasm.runtimeImport, Import.operation?]
  have hRCNoRt : ∀ f ∈ #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0],
      ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i := by
    intro f hf
    have hInP1 : f ∈ plan1Helpers.toList := by
      simp only [plan1Helpers, Array.toList_append, List.mem_append]
      exact Or.inr (Array.mem_toList_iff.mpr hf)
    exact noRuntimeOpInstr_of_noRtListBool f.body (List.all_eq_true.mp plan1Helpers_facts.2.1 f hInP1)
  have hStep7 : rlApplyStep false .immediateNaturals mA = .ok mA := by
    unfold rlApplyStep rlTransform; dsimp only
    unfold ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching
    have hF : mA.runtimeOperations.filter ResidentLiteral.isNaturalLiteral = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.1]
    have hMapId : mA.functions.map (rlitRewriteFn (Std.HashMap.emptyWithCapacity 0)) = mA.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rlitRewriteFn
      have hB : f.body.map (rlitRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body := by
        apply Instruction.mapCalls_list_eq_self <;> simp
      cases f; simp [hB]
    have hUpd : Fir.Wasm.updateRuntimeOps mA.runtimeOperations #[] #[] = mA.runtimeOperations := by
      simp [Fir.Wasm.updateRuntimeOps, collectRuntimeOpsFrom]
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hMem, beq_self_eq_true,
      hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, Array.foldlM_empty, Array.size_empty,
      array_foldl_empty_0, Array.map_empty, hMapId, hUpd, Array.append_empty,
      hExtFiltEmpty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hOps, ← hImp, ← hOps, ← hMem]
  have hStep8 : rlApplyStep false .partialApplications mA = .ok mA := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentClosureAllocation.internalizePartialApplications
    have hF : mA.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.1]
    have hKeys : rcaCollectHelperKeys #[] = #[] := rfl
    have hMapId : (mA.functions.map fun f =>
        { f with body := rcaRewriteInstrs (Std.HashMap.emptyWithCapacity 0 : Std.HashMap RuntimeOp rcaRewriteBinding) f.body }) =
        mA.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      have hB : rcaRewriteInstrs (Std.HashMap.emptyWithCapacity 0 : Std.HashMap RuntimeOp rcaRewriteBinding) f.body = f.body := by
        unfold rcaRewriteInstrs
        induction f.body with
        | nil => rfl
        | cons x rest ih => rw [List.flatMap_cons, rcaRewriteInstr_empty 0 x, ih]; rfl
      cases f; simp [hB]
    have hUpd : Fir.Wasm.updateRuntimeOps mA.runtimeOperations #[] #[] = mA.runtimeOperations := by
      simp [Fir.Wasm.updateRuntimeOps, collectRuntimeOpsFrom]
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hMem, beq_self_eq_true,
      hF, hKeys, array_mapIdxM_empty, Array.foldlM_empty,
      Array.size_empty, array_foldl_empty_0, Array.map_empty, hMapId, hUpd, Array.append_empty,
      hExtFiltEmpty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hOps, ← hImp, ← hOps, ← hMem]
  have hStep9 : rlApplyStep false .setters mA = .ok mA := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentMutation.internalizeSetters
    have hF : mA.runtimeOperations.filter ResidentMutation.isSetter = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.2.1]
    have hBind : rmutInternalizeBindings #[] mA = .ok mA := by
      unfold rmutInternalizeBindings
      have hMapId : (mA.functions.map fun f => { f with body := f.body.map (rmutRewriteInstr (Std.HashMap.emptyWithCapacity 0)) }) =
          mA.functions := by
        apply Array.ext'; rw [Array.toList_map]
        apply list_map_eq_self_of_forall; intro f _
        have hB : f.body.map (rmutRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body := by
          apply Instruction.mapCalls_list_eq_self <;> simp
        cases f; simp [hB]
      simp only [Array.size_empty, array_foldl_empty_0,         array_forIn_empty, hMapId, hOpsCollect, Array.append_empty,
        hExtFiltEmpty, Bind.bind, Except.bind, pure, Except.pure]
      rw [← hImp, ← hOps]
    simp only [Bool.false_eq_true, ↓reduceIte, hMem, beq_self_eq_true,
      hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, hBind, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  let mInc : Fir.Wasm.Module := { mA with functions := mA.functions.push rrcIncOnceFn }
  have hOpsInc : collectRuntimeOps (mA.functions.push rrcIncOnceFn) = ops := by
    rw [Array.push_eq_append, collectRuntimeOps_append_no_ops mA.functions #[rrcIncOnceFn]
      (fun f hf => hRCNoRt f (by simp at hf; subst hf; simp))]
    exact hOpsCollect
  have hStep10 : rlApplyStep false .increments mA = .ok mInc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentReferenceCount.internalizeIncrements
    have hNR := hNotRC ResidentReferenceCount.incrementOnceName (by simp)
    have hF : mA.runtimeOperations.filter ResidentReferenceCount.isIncrement = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.1]
    have hMapId : (mA.functions.push rrcIncOnceFn).map
        (fun f => { f with body := f.body.map (rrcRewriteInstr (Std.HashMap.emptyWithCapacity 0)) }) =
        mA.functions.push rrcIncOnceFn := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      have hB : f.body.map (rrcRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body := by
        apply Instruction.mapCalls_list_eq_self <;> simp
      cases f; simp [hB]
    simp only [Bool.false_eq_true, ↓reduceIte, hNR, hMem, beq_self_eq_true,
      hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, Array.size_empty, array_foldl_empty_0,
      hMapId, array_forIn_empty, hOpsInc, Array.append_empty,
      hExtFiltEmpty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [← hImp, ← hOps, ← hMem]
  let mRel : Fir.Wasm.Module := {
    mA with
    functions := mA.functions ++ #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0] }
  have hOpsRel : collectRuntimeOps mRel.functions = ops := by
    rw [show mRel.functions = mA.functions ++ #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0] from rfl]
    rw [collectRuntimeOps_append_no_ops mA.functions _ hRCNoRt]
    exact hOpsCollect
  have hStep11 : rlApplyStep false .releases mInc = .ok mRel := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRelease.internalizeReleases
    have hSpecInc : ResidentRelease.specializeCheckedDecrements mInc = mInc := by
      unfold ResidentRelease.specializeCheckedDecrements
      have hFns : mInc.functions.map ResidentRelease.specializeCheckedDecrementFunction = mInc.functions := by
        apply Array.ext'; rw [Array.toList_map]
        apply list_map_eq_self_of_forall; intro f hf
        unfold ResidentRelease.specializeCheckedDecrementFunction
        have hBody : rrSpecDecInstrs (ResidentRelease.droppableKinds f) f.body = f.body := by
          apply specializeCheckedDecrementInstructions_no_dec
          have hf' := Array.mem_push.mp (Array.mem_toList_iff.mp hf)
          rcases hf' with hOld | rfl
          · exact hNoCD f hOld
          · exact plan1Helpers_facts.2.2.2.1 rrcIncOnceFn (by simp [plan1Helpers])
        rw [hBody]
      simp only [hFns, show collectRuntimeOps mInc.functions = ops from hOpsInc,
        show mInc.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty, Array.append_empty]
      rw [← hImp, ← hOps]
    have hF : mInc.runtimeOperations.filter ResidentRelease.isRelease = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.2.1]
    have hNotResRel : ∀ nm ∈ [ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName],
        rrelReserved mInc nm = false := by
      intro nm hnm
      unfold rrelReserved
      have hIn3 : nm ∈ #[ResidentReferenceCount.incrementOnceName,
          ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl <;> simp
      have h0 := hNotRC nm hIn3
      have hNeInc : (rrcIncOnceFn.name == nm) = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl <;> decide +kernel
      simp only [mInc, Array.any_push, hNeInc, Bool.or_false]
      exact h0
    have hFindNone : [ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].find?
        (rrelReserved mInc) = none := by
      rw [List.find?_eq_none]; intro nm hnm; simp [hNotResRel nm hnm]
    have hRecTrue : mInc.functions.any (·.name == ResidentAllocator.recycleName) = true := by
      simp [mInc, hHasRec]
    have hMapId : mInc.functions.map (rrelRewriteFn []) = mInc.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rrelRewriteFn
      have hB : f.body.map (rrelRewriteInstr []) = f.body := by
        apply Instruction.mapCalls_list_eq_self <;> simp
      cases f; simp [hB]
    have hFnsEq : mInc.functions ++ #[ResidentRelease.releaseHeaderFunction, decOnce0] =
        mRel.functions := by
      simp only [mInc, mRel, Array.push_eq_append, Array.append_assoc]; rfl
    rw [hSpecInc]
    simp only [Bool.false_eq_true, ↓reduceIte,
      show mInc.memory = some ResidentRuntime.residentMemory from hMem,
      beq_self_eq_true, hF, Array.contains_empty, Bool.and_false, array_filter_const_false,
      Array.foldl_empty, Array.toList_empty, List.zipIdx_nil, List.map_nil,
      hFindNone, hRecTrue,
      show mInc.closureDescriptors = #[] from hCDs,
      decrementOnceFunction_empty_ok, List.mapM_nil, Array.append_empty,
      hMapId, hFnsEq, hOpsRel, List.foldl_nil,
      show mInc.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [← hImp, ← hOps, ← hCDs, ← hMem]
  have hStep12 : rlApplyStep false .tagSetters mRel = .ok mRel := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentMutation.internalizeTagSetters
    have hF : mRel.runtimeOperations.filter ResidentMutation.isTagSetter = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.2.2.1]
    have hBind : rmutInternalizeBindings #[] mRel = .ok mRel := by
      unfold rmutInternalizeBindings
      have hMapId : (mRel.functions.map fun f => { f with body := f.body.map (rmutRewriteInstr (Std.HashMap.emptyWithCapacity 0)) }) =
          mRel.functions := by
        apply Array.ext'; rw [Array.toList_map]
        apply list_map_eq_self_of_forall; intro f _
        have hB : f.body.map (rmutRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body := by
          apply Instruction.mapCalls_list_eq_self <;> simp
        cases f; simp [hB]
      simp only [Array.size_empty, array_foldl_empty_0,         array_forIn_empty, hMapId, hOpsRel, Array.append_empty,
        show mRel.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [← hImp, ← hOps]
    simp only [Bool.false_eq_true, ↓reduceIte,
      show mRel.memory = some ResidentRuntime.residentMemory from hMem,
      beq_self_eq_true, hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, hBind, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  simp only [rlApplySteps, Bind.bind, Except.bind, pure, Except.pure]
  rw [hStep7]; dsimp only
  rw [hStep8]; dsimp only
  rw [hStep9]; dsimp only
  rw [hStep10]; dsimp only
  rw [hStep11]; dsimp only
  rw [hStep12]

/-- **Plan 1 Full 12-Step Fold (`getObjTagNatAvailable`..`tagSetters`) on Unhandled Ops:**
Composes `plan1_head5_unhandled_ops`, `.constructors` (no-op), and `plan1_tail6_unhandled_ops`.
Reused both by `plan1_persistent_unhandled_ops` and by `reservedLocalCounterexample_fixed` (after `.getTag`). -/
theorem plan1_fold12_unhandled_ops (m0 : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hImp : m0.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps : m0.runtimeOperations = ops)
    (hOpsCollect : collectRuntimeOps m0.functions = ops)
    (hInit : m0.initializers = #[])
    (hGlob : m0.globals = #[])
    (hMem : m0.memory = some ResidentRuntime.residentMemory)
    (hCDs : m0.closureDescriptors = #[])
    (hUnhandled : ∀ op ∈ ops, UnhandledOp op)
    (hNoCD : ∀ f ∈ m0.functions, ∀ i ∈ f.body, NoCheckedDecInstr i)
    (hFnDisj : ∀ f ∈ m0.functions, f.name ∉ residentInstalledHelperNames.toList)
    (hExpDisj : ∀ e ∈ m0.exports, e ∉ residentInstalledHelperNames.toList) :
    rlApplySteps false
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters]
      m0 = .ok {
        m0 with
        functions := m0.functions ++ plan1Helpers
        exports := m0.exports ++ ResidentAllocator.helperNames
        memory := some ResidentRuntime.residentMemory
        globals := #[rprHeapStartGlobal] } := by
  let mAlloc : Fir.Wasm.Module := {
    m0 with
    functions := m0.functions ++ ResidentAllocator.functions 0
    exports := m0.exports ++ ResidentAllocator.helperNames
    memory := some ResidentRuntime.residentMemory
    globals := #[rprHeapStartGlobal] }
  have hHead5 := plan1_head5_unhandled_ops m0 ops hImp hOps hInit hGlob hMem
    (fun op hop =>
      have hU := hUnhandled op hop
      ⟨hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    hFnDisj hExpDisj
  have hExtFiltEmpty : m0.imports.filter (·.operation?.isNone) = #[] := by
    rw [hImp, Array.filter_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; simp [Fir.Wasm.runtimeImport, Import.operation?]
  have hHasAlloc : mAlloc.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [Array.any_eq_true]
    have hMemA : ResidentAllocator.allocateFunction 0 ∈ mAlloc.functions := by
      simp only [mAlloc, Array.mem_append]; right; simp [ResidentAllocator.functions]
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMemA
    exact ⟨i, hi, by rw [hAt]; rfl⟩
  have hHasRec : mAlloc.functions.any (·.name == ResidentAllocator.recycleName) = true := by
    rw [Array.any_eq_true]
    have hMemR : ResidentAllocator.recycleFunction 0 ∈ mAlloc.functions := by
      simp only [mAlloc, Array.mem_append]; right; simp [ResidentAllocator.functions]
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMemR
    exact ⟨i, hi, by rw [hAt]; rfl⟩
  have hStep6 : rlApplyStep false .constructors mAlloc = .ok mAlloc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentConstructor.internalizeConstructors
    have hF : mAlloc.runtimeOperations.filter ResidentConstructor.isConstructor = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.1]
    have hMapId : mAlloc.functions.map (rctorRewriteFn (Std.HashMap.emptyWithCapacity 0)) = mAlloc.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rctorRewriteFn
      have hB : f.body.map (rctorRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body := by
        apply Instruction.mapCalls_list_eq_self <;> simp
      cases f; simp [hB]
    have hUpd : Fir.Wasm.updateRuntimeOps mAlloc.runtimeOperations #[] #[] = mAlloc.runtimeOperations := by
      simp [Fir.Wasm.updateRuntimeOps, collectRuntimeOpsFrom]
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc,
      show mAlloc.memory = some ResidentRuntime.residentMemory from rfl,
      beq_self_eq_true, hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, Array.foldlM_empty, Array.size_empty,
      array_foldl_empty_0, Array.map_empty, hMapId, hUpd, Array.append_empty,
      show mAlloc.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [show mAlloc.runtimeOperations = ops from hOps, ← hImp, ← hOps]
  have hOpsAlloc : collectRuntimeOps mAlloc.functions = ops := by
    rw [show mAlloc.functions = m0.functions ++ ResidentAllocator.functions 0 from rfl]
    rw [collectRuntimeOps_append_no_ops m0.functions _ (fun f hf =>
      noRuntimeOpInstr_of_noRtListBool f.body
        (List.all_eq_true.mp plan1Helpers_facts.2.1 f
          (by simp only [plan1Helpers, Array.toList_append, List.mem_append]; exact Or.inl (Array.mem_toList_iff.mpr hf))))]
    exact hOpsCollect
  have hNoCDAlloc : ∀ f ∈ mAlloc.functions, ∀ i ∈ f.body, NoCheckedDecInstr i := by
    intro f hf
    simp only [mAlloc, Array.mem_append] at hf
    rcases hf with h0 | hA
    · exact hNoCD f h0
    · exact plan1Helpers_facts.2.2.2.1 f
        (by simp only [plan1Helpers, Array.toList_append, List.mem_append]; exact Or.inl (Array.mem_toList_iff.mpr hA))
  have hImpNoDecl : ∀ imp ∈ m0.imports, imp.declaration? = none := by
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (hImp ▸ himp)
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hNotRC : ∀ nm ∈ #[ResidentReferenceCount.incrementOnceName,
      ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList,
      (mAlloc.imports.any (·.declaration? == some nm) ||
       mAlloc.functions.any (·.name == nm) ||
       mAlloc.exports.contains nm) = false := by
    intro nm hnm
    have hIn : nm ∈ residentInstalledHelperNames.toList := by
      simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append]
      exact Or.inl (Or.inl (Or.inr hnm))
    have hI : m0.imports.any (·.declaration? == some nm) = false := by
      cases hA : m0.imports.any (·.declaration? == some nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hF0 : m0.functions.any (·.name == nm) = false := by
      cases hA : m0.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          exact absurd (beq_iff_eq.mp hEq ▸ hIn) (hFnDisj _ (Array.getElem_mem hi))
    have hE0 : m0.exports.contains nm = false := by
      cases hC : m0.exports.contains nm with
      | false => rfl
      | true =>
          have hCL : m0.exports.toList.contains nm = true := by rwa [Array.contains_toList]
          exact absurd hIn (hExpDisj nm (Array.mem_toList_iff.mp (List.contains_iff_mem.mp hCL)))
    have hNotInAllocFn : (ResidentAllocator.functions 0).any (·.name == nm) = false := by
      have hAll : (#[ResidentReferenceCount.incrementOnceName,
          ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList.all fun x =>
          !(ResidentAllocator.functions 0).toList.any (·.name == x)) = true := by decide +kernel
      have h := List.all_eq_true.mp hAll nm hnm
      rw [← Array.any_toList]; simpa using h
    have hNotInAllocExp : ResidentAllocator.helperNames.contains nm = false := by
      have hAll : (#[ResidentReferenceCount.incrementOnceName,
          ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList.all fun x =>
          !ResidentAllocator.helperNames.toList.contains x) = true := by decide +kernel
      have h := List.all_eq_true.mp hAll nm hnm
      rw [← Array.contains_toList]; simpa using h
    simp only [mAlloc, Array.any_append, Array.contains_append, hI, hF0, hE0,
      hNotInAllocFn, hNotInAllocExp, Bool.or_false]
  have hTail6 := plan1_tail6_unhandled_ops mAlloc ops hImp hOps hOpsAlloc rfl hCDs
    hUnhandled hHasAlloc hHasRec hNoCDAlloc hNotRC
  have hBind5 : ∀ (s1 s2 : List ResidentLinker.Step) (mod : Fir.Wasm.Module),
      rlApplySteps false (s1 ++ s2) mod =
        rlApplySteps false s1 mod >>= rlApplySteps false s2 := by
    intro s1
    induction s1 with
    | nil => intro s2 mod; rfl
    | cons s rest ih =>
        intro s2 mod
        simp only [List.cons_append, rlApplySteps, Bind.bind, Except.bind]
        cases rlApplyStep false s mod with
        | error _ => rfl
        | ok mod' => exact ih s2 mod'
  have hSplit : ([.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
      .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters] : List ResidentLinker.Step) =
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections, .closureMatches] ++
      (.constructors :: [.immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]) := rfl
  rw [hSplit, hBind5, hHead5]
  change (rlApplyStep false .constructors mAlloc >>=
    rlApplySteps false [.immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]) = _
  rw [hStep6]; simp only [Bind.bind, Except.bind]
  rw [hTail6]
  simp only [mAlloc, plan1Helpers, Array.append_assoc]

/-- **Plan 1 Persistent Plan on Unhandled Runtime Operations:**
For any external-free, initializer-free, global-free, closure-descriptor-free module `m`
with `m.memory = some ResidentRuntime.residentMemory` whose runtime operations `ops`
are all unhandled (`UnhandledOp`), whose function names avoid `_fir_resident_link_rewrite_probe`,
and whose functions/exports avoid `residentInstalledHelperNames`:
`rlApplyPersistentPlan` on the 12 Plan-1 steps succeeds and produces `m1` with
`m1.functions = m.functions ++ plan1Helpers` and `m1.globals = #[rprHeapStartGlobal]`. -/
theorem plan1_persistent_unhandled_ops (m : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hImp : m.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps : m.runtimeOperations = ops)
    (hOpsCollect : collectRuntimeOps m.functions = ops)
    (hInit : m.initializers = #[])
    (hGlob : m.globals = #[])
    (hMem : m.memory = some ResidentRuntime.residentMemory)
    (hCDs : m.closureDescriptors = #[])
    (hUnhandled : ∀ op ∈ ops, UnhandledOp op)
    (hNoProbe : ∀ f ∈ m.functions, f.name ≠ rlRewriteProbeName)
    (hFnDisj : ∀ f ∈ m.functions, f.name ∉ residentInstalledHelperNames.toList)
    (hExpDisj : ∀ e ∈ m.exports, e ∉ residentInstalledHelperNames.toList) :
    let plan1Steps : Array ResidentLinker.Step :=
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters]
    rlApplyPersistentPlan plan1Steps m = .ok {
      m with
      functions := m.functions ++ plan1Helpers
      exports := m.exports ++ ResidentAllocator.helperNames
      globals := #[rprHeapStartGlobal]
      memory := some ResidentRuntime.residentMemory } := by
  intro plan1Steps
  let skeletons := m.functions.map fun f => { f with body := [] }
  let targets := ops.map CallTarget.runtime
  let probe : Function := {
    name := rlRewriteProbeName
    params := #[]
    results := #[]
    locals := #[]
    body := targets.toList.zipIdx.map fun (t, i) => .block (rlRewriteProbeLabel i) [.call t] }
  let m0 : Fir.Wasm.Module := { m with functions := skeletons.push probe }
  have hNoExt : m.imports.filterMap (·.declaration?) = #[] := by
    rw [hImp, Array.filterMap_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hExtFiltEmpty : m.imports.filter (·.operation?.isNone) = #[] := by
    rw [hImp, Array.filter_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; simp [Fir.Wasm.runtimeImport, Import.operation?]
  have hOpsM0 : collectRuntimeOps m0.functions = ops := by
    have hSkelNo : ∀ f ∈ skeletons, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i := by
      intro f hf i hi
      obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf; cases hi
    exact collectRuntimeOps_probe_eq skeletons ops hSkelNo (hOpsCollect ▸ collectRuntimeOps_nodup m.functions)
  have hNoCDM0 : ∀ f ∈ m0.functions, ∀ i ∈ f.body, NoCheckedDecInstr i := by
    intro f hf
    simp only [m0, Array.mem_push] at hf
    rcases hf with hSk | rfl
    · obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hSk; intro _ hi; cases hi
    · intro i hi
      obtain ⟨⟨t, idx⟩, hMem, rfl⟩ := List.mem_map.mp hi
      have ht : t ∈ targets.toList := linker_mem_fst_of_mem_zipIdx hMem
      obtain ⟨op, hop, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ ht)
      have hNotRel := (hUnhandled op (Array.mem_toList_iff.mp hop)).2.2.2.2.2.2.2.2.2.2.1
      unfold NoCheckedDecInstr
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      cases op <;> simp [NoCheckedDecInstr, ResidentRelease.isRelease] at hNotRel ⊢
  have hFnDisjM0 : ∀ f ∈ m0.functions, f.name ∉ residentInstalledHelperNames.toList := by
    intro f hf
    simp only [m0, Array.mem_push] at hf
    rcases hf with hSk | rfl
    · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hSk; exact hFnDisj g hg
    · exact residentInstalledHelperNames_facts.2.2.2.2.2.1
  let mRel : Fir.Wasm.Module := {
    m0 with
    functions := m0.functions ++ plan1Helpers
    exports := m0.exports ++ ResidentAllocator.helperNames
    memory := some ResidentRuntime.residentMemory
    globals := #[rprHeapStartGlobal] }
  have hAllSteps : rlApplySteps false plan1Steps.toList m0 = .ok mRel :=
    plan1_fold12_unhandled_ops m0 ops hImp hOps hOpsM0 hInit hGlob hMem hCDs
      hUnhandled hNoCDM0 hFnDisjM0 hExpDisj
  -- Now unfold `rlApplyPersistentPlan` and discharge the prefix/probe checks
  unfold rlApplyPersistentPlan
  have hNE : plan1Steps.isEmpty = false := rfl
  have hNotProbeAny : m.functions.any (·.name == rlRewriteProbeName) = false := by
    cases hA : m.functions.any (·.name == rlRewriteProbeName) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        exact absurd (beq_iff_eq.mp hEq) (hNoProbe _ (Array.getElem_mem hi))
  simp only [hNE, hNotProbeAny, Bool.false_eq_true, ↓reduceIte, hNoExt, Array.filter_empty,
    Array.map_empty, Array.append_empty]
  have hTargetsEq : m.runtimeOperations.map CallTarget.runtime = targets := by rw [hOps]
  rw [hTargetsEq]
  change (rlApplySteps false plan1Steps.toList m0 >>= fun planned => _) = _
  rw [hAllSteps]
  simp only [Bind.bind, Except.bind]
  have hPrefixLe : (m.functions.map fun f => { f with body := [] }).size + 1 ≤ mRel.functions.size := by
    simp [mRel, m0, skeletons]
  simp only [hPrefixLe, ↓reduceIte]
  -- Prefix skeleton preservation loop
  have hAt : ∀ index, index < skeletons.size →
      mRel.functions[index]! = skeletons[index]! ∧ skeletons[index]!.body = [] := by
    intro index hLt
    have hLt1 : index < (skeletons.push probe).size := by simp; omega
    have hLt2 : index < mRel.functions.size := by simp [mRel, m0]; omega
    constructor
    · simp only [getElem!_pos, hLt, hLt2, mRel, m0]
      rw [Array.getElem_append_left hLt1, Array.getElem_push_lt hLt]
    · simp only [getElem!_pos, hLt, skeletons, Array.getElem_map]
  rw [forIn_range_except_ok (h := fun index hLt => by
    have ⟨hEqFn, hBEmpty⟩ := hAt index hLt
    simp only [hEqFn, hBEmpty, skeletons, beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte]; rfl)]
  dsimp only
  -- Rewritten probe equals original `probe`
  have hProbeAt : mRel.functions[skeletons.size]! = probe := by
    have hLt1 : skeletons.size < (skeletons.push probe).size := by simp
    have hLt2 : skeletons.size < mRel.functions.size := by simp [mRel, m0]; omega
    simp only [getElem!_pos, hLt2, mRel, m0]
    rw [Array.getElem_append_left hLt1, Array.getElem_push_eq]
  have hProbeLen : probe.body.length = targets.size := by simp [probe]
  rw [hProbeAt]
  simp only [probe, beq_self_eq_true, hProbeLen, Bool.and_self, ↓reduceIte]
  -- Probe boundary loop leaves `callRewrites = {}`
  have hAllUnch : ∀ entry ∈ (targets.zip probe.body.toArray).zipIdx,
      entry.1.2 = .block (rlRewriteProbeLabel entry.2) [.call entry.1.1] := by
    intro entry hentry
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hentry
    have hLt : i < targets.size := by
      simp only [Array.size_zipIdx, Array.size_zip, List.size_toArray, hProbeLen, Nat.min_self] at hi
      exact hi
    rw [← hAt]
    simp [probe]
  rw [forIn_array_except_const (h := fun entry hentry => by
    have hE := hAllUnch entry hentry
    simp only [hE, beq_self_eq_true, ↓reduceIte]; rfl)]
  dsimp only
  -- `availableCallSiteRewrites plan1Steps m = #[]` (plan1Steps has no `.getTag`, and `m` has no externals!)
  have hCSR : rlAvailableCallSiteRewrites plan1Steps m = #[] := by
    unfold rlAvailableCallSiteRewrites
    rw [hNoExt, Array.filter_eq_empty_iff]
    intro r hr
    obtain ⟨s, hs, hrIn⟩ := Array.mem_flatMap.mp hr
    have hS : rlCallSiteRewritesForStep s = #[] := by
      have hs' := Array.mem_toList_iff.mpr hs
      simp only [plan1Steps, List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hS] at hrIn; simp at hrIn
  rw [hCSR]
  have hValRew : ResidentCallSite.validateRewrites #[] m = .ok () := rfl
  rw [hValRew]
  simp only [Except.mapError]
  -- `rewriteFunctionBatch` with empty plan is identity
  have hBatch : m.functions.mapM (rlRewriteFunctionBatch (rlRewritePlanMk {} #[])) =
      .ok m.functions := by
    rw [array_mapM_except_eq_ok m.functions _ id (fun f _ => by
      unfold rlRewriteFunctionBatch
      dsimp only
      rw [refineFunctionLocals_empty, rcsReserveLocals_ok_of_no_calls #[] f (fun _ h => by simp at h)]
      simp [Except.mapError, Bind.bind, Except.bind, pure, Except.pure])]
    simp
  rw [hBatch]
  dsimp only
  have hNewFns : mRel.functions.extract (skeletons.size + 1) mRel.functions.size = plan1Helpers := by
    have hSz : skeletons.size + 1 = (skeletons.push probe).size := by simp
    rw [hSz]; exact array_extract_append_right (skeletons.push probe) plan1Helpers
  rw [hNewFns]
  have hOpsFinal : collectRuntimeOps (m.functions ++ plan1Helpers) = ops := by
    rw [collectRuntimeOps_append_no_ops m.functions plan1Helpers (fun f hf =>
      noRuntimeOpInstr_of_noRtListBool f.body
        (List.all_eq_true.mp plan1Helpers_facts.2.1 f (Array.mem_toList_iff.mpr hf)))]
    exact hOpsCollect
  simp only [hOpsFinal, mRel, m0, hExtFiltEmpty, Array.append_empty,
    pure, Except.pure]
  rw [← hImp, ← hOps]

end Fir.Compiler.LinkCoverage
