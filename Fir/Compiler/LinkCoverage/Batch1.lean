import Fir.Compiler.LinkCoverage.Helpers
import Fir.Compiler.LinkCoverage.Batch1.GetTag
import Fir.Compiler.LinkCoverage.Batch1.IsShared
import Fir.Compiler.LinkCoverage.Batch1.ReadProjections
import Fir.Compiler.LinkCoverage.Batch1.Allocator
import Fir.Compiler.LinkCoverage.Batch1.ClosureProjections
import Fir.Compiler.LinkCoverage.Batch1.ClosureMatches
import Fir.Compiler.LinkCoverage.Batch1.Constructors
import Fir.Compiler.LinkCoverage.Batch1.Literals
import Fir.Compiler.LinkCoverage.Batch1.PartialApplications
import Fir.Compiler.LinkCoverage.Batch1.Setters
import Fir.Compiler.LinkCoverage.Batch1.Increments
import Fir.Compiler.LinkCoverage.Batch1.Releases
import Fir.Compiler.LinkCoverage.Batch1.ApplyStep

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

def runtimeSkeleton (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let targets := m.runtimeOperations.map CallTarget.runtime
  let probe : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := targets.toList.zipIdx.map fun (t, i) => .block (rlRewriteProbeLabel i) [.call t] }
  { m with functions := (m.functions.map fun f => { f with body := [] }).push probe }

def coreSteps (m : Fir.Wasm.Module) : List ResidentLinker.Step :=
  (if m.runtimeOperations.contains .getTag then [.getTag] else []) ++
  (if m.runtimeOperations.contains .isShared then [.isShared] else []) ++
  [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
   .closureMatches, .constructors, .immediateNaturals, .partialApplications,
   .setters, .increments, .releases, .tagSetters]

/-- Every check is local to the module actually reached, with evidence of
the prefix and a link back to the original operation and closure tables. -/
def FirstPlanChecks (m : Fir.Wasm.Module) : Prop :=
  ∀ before step after mid stage,
    coreSteps m = before ++ step :: after →
    rlApplySteps false before (runtimeSkeleton m) = .ok mid →
    Plan1State m mid stage → CheckedAt m mid step

def DescriptorBounds (m : Fir.Wasm.Module) : Prop :=
  m.closureDescriptors.size < UInt32.size ∧ ∀ d ∈ m.closureDescriptors, d.size < UInt32.size

def FirstPlanResult (m : Fir.Wasm.Module) : Prop :=
    let batch1 : Array ResidentLinker.Step :=
      (if m.runtimeOperations.contains .getTag then #[.getTag] else #[]) ++
      (if m.runtimeOperations.contains .isShared then #[.isShared] else #[]) ++
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters]
    ∃ m2 : Fir.Wasm.Module,
      rlApplyPersistentPlan batch1 m = .ok m2 ∧
      validateModule m2 = .ok () ∧
      CacheGlobalsBacked m2 ∧
      m2.memory = some ResidentRuntime.residentMemory ∧
      m2.imports = m2.runtimeOperations.mapIdx runtimeImport ∧
      m2.initializers = m.initializers ∧
      m2.closureDispatch = m.closureDispatch ∧
      m2.closureDescriptors = m.closureDescriptors ∧
      m2.dataSegments = m.dataSegments ∧
      m2.functions.size ≥ m.functions.size ∧
      (∀ i (h1 : i < m.functions.size) (h2 : i < m2.functions.size),
        m2.functions[i].name = m.functions[i].name ∧ m2.functions[i].signature = m.functions[i].signature ∧
        ((∀ j ∈ m.functions[i].body, NoRuntimeOpInstr j) → m2.functions[i] = m.functions[i])) ∧
      (∀ i (h1 : m.functions.size ≤ i) (h2 : i < m2.functions.size),
        1 ≤ coreFamilyOfName m2.functions[i].name) ∧
      (∀ e ∈ m.exports.toList, e ∈ m2.exports.toList) ∧
      (∀ e ∈ ResidentLinker.allocatorExports.toList, e ∈ m2.exports.toList) ∧
      (∀ fn ∈ m2.functions.toList, coreFamilyOfName fn.name ≤ 13) ∧
      (∀ e ∈ m2.exports.toList, coreFamilyOfName e ≤ 13) ∧
      (∀ op ∈ m2.runtimeOperations.toList, op ∈ m.runtimeOperations.toList ∧ plan1Keep 13 op = true) ∧
      m2.runtimeOperations.toList.Nodup ∧
      (∃ frontPos,
        frontPos < m2.globals.size ∧
        m2.globals[frontPos]? = some rprHeapStartGlobal ∧
        (∀ f ∈ (ResidentAllocator.functions (m2.cacheGlobalKinds.size + frontPos)).toList, f ∈ m2.functions.toList) ∧
        rrcIncOnceFn ∈ m2.functions.toList ∧
        (∃ df ∈ m2.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
          df.signature = { params := #[.tobject, .uint32], results := #[] }))

theorem plan1_ok_of_checks
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hCache : CacheGlobalsBacked m)
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hNoProbe : ∀ fn ∈ m.functions.toList, fn.name ≠ rlRewriteProbeName)
    (hExpNoMem : m.exports.any (·.toString == "memory") = false)
    (hMem : m.memory = none ∨ m.memory = some ResidentRuntime.residentMemory)
    (hNoGTLoc : ∀ fn ∈ m.functions.toList,
      (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
      (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false))
    (eligible : Eligible m)
    (checks : FirstPlanChecks m) : DescriptorBounds m ∧ FirstPlanResult m := by
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
  let skeletons := m.functions.map fun f => { f with body := [] }
  let targets := m.runtimeOperations.map CallTarget.runtime
  let probe : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := targets.toList.zipIdx.map fun (t, i) => .block (rlRewriteProbeLabel i) [.call t] }
  let pm0 : Fir.Wasm.Module := { m with functions := skeletons.push probe }
  have hSt0 : Plan1State m pm0 0 := plan1State_init m hVal hNoExt hMem
  have hStepsAppend : ∀ (s1 s2 : List ResidentLinker.Step) (a b c : Fir.Wasm.Module),
      rlApplySteps false s1 a = .ok b → rlApplySteps false s2 b = .ok c →
      rlApplySteps false (s1 ++ s2) a = .ok c := by
    intro s1; induction s1 with
    | nil => intro s2 a b c h1 h2; simp [rlApplySteps, pure, Except.pure] at h1; subst h1; exact h2
    | cons hd tl ih =>
        intro s2 a b c h1 h2
        rw [List.cons_append]; unfold rlApplySteps at h1 ⊢
        simp only [Bind.bind, Except.bind] at h1 ⊢
        cases hStep : rlApplyStep false hd a with
        | error e => rw [hStep] at h1; cases h1
        | ok a' =>
            rw [hStep] at h1
            exact ih s2 a' b c h1 h2
  obtain ⟨pm1, hP1, hSt1⟩ := plan1_step_getTag m pm0 hVal hNoExt hSrcZero hSt0 rfl
  obtain ⟨pm2, hP2, hSt2⟩ := plan1_step_isShared m pm1 hVal hNoExt hSrcZero hSt1
  have hP3 : rlApplyStep false .getObjTagNatAvailable pm2 = .ok pm2 := plan1_step_getObjTagNat hSt2
  let optional : List ResidentLinker.Step :=
    (if m.runtimeOperations.contains .getTag then [.getTag] else []) ++
    (if m.runtimeOperations.contains .isShared then [.isShared] else [])
  have front : rlApplySteps false optional pm0 = .ok pm2 :=
    hStepsAppend _ _ pm0 pm1 pm2 hP1 hP2
  have reached {pre post : List ResidentLinker.Step} {step : ResidentLinker.Step} {mid stage}
      (eq : coreSteps m = optional ++ (pre ++ step :: post))
      (run : rlApplySteps false pre pm2 = .ok mid)
      (st : Plan1State m mid stage) : CheckedAt m mid step :=
    checks (optional ++ pre) step post mid stage (by rw [List.append_assoc]; exact eq)
      (hStepsAppend _ _ pm0 pm2 mid front run) st
  obtain ⟨pm3, hP4, hSt3⟩ := plan1_step_readProjections_checked m pm2 hVal hNoExt hSrcZero eligible hSt2
  obtain ⟨pm4, hP5, hSt4⟩ := plan1_step_allocator m pm3 hVal hNoExt hSrcZero hSt3
  have check3 : CheckedAt m pm4 .closureProjections := by
    refine reached (pre := [.getObjTagNatAvailable, .readProjections, .allocator])
      (post := [.closureMatches, .constructors, .immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]) rfl ?_ hSt4
    simp only [rlApplySteps, hP3, hP4, hP5, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨pm5, hP6, hSt5⟩ := plan1_step_closureProjections_checked m pm4 hVal hNoExt hSrcZero check3 hSt4
  have check4 : CheckedAt m pm5 .closureMatches := by
    refine reached (pre := [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections])
      (post := [.constructors, .immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]) rfl ?_ hSt5
    simp only [rlApplySteps, hP3, hP4, hP5, hP6, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨pm6, hP7, hSt6⟩ := plan1_step_closureMatches_checked m pm5 hVal hNoExt hSrcZero check4 hSt5
  obtain ⟨pm7, hP8, hSt7⟩ := plan1_step_constructors_checked m pm6 hVal hNoExt hSrcZero eligible hSt6
  have check6 : CheckedAt m pm7 .immediateNaturals := by
    refine reached (pre := [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections, .closureMatches, .constructors])
      (post := [.partialApplications, .setters, .increments, .releases, .tagSetters]) rfl ?_ hSt7
    simp only [rlApplySteps, hP3, hP4, hP5, hP6, hP7, hP8, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨pm8, hP9, hSt8⟩ := plan1_step_immediateNaturals_checked m pm7 hVal hNoExt hSrcZero check6 hSt7
  have check7 : CheckedAt m pm8 .partialApplications := by
    refine reached (pre := [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections, .closureMatches, .constructors, .immediateNaturals])
      (post := [.setters, .increments, .releases, .tagSetters]) rfl ?_ hSt8
    simp only [rlApplySteps, hP3, hP4, hP5, hP6, hP7, hP8, hP9, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨pm9, hP10, hSt9⟩ := plan1_step_partialApplications_checked m pm8 hVal hNoExt hSrcZero check7 hSt8
  obtain ⟨pm10, hP11, hSt10⟩ := plan1_step_setters_checked m pm9 hVal hNoExt hSrcZero eligible hSt9
  obtain ⟨pm11, hP12, hSt11⟩ := plan1_step_increments m pm10 hVal hNoExt hSrcZero hSt10
  have check10 : CheckedAt m pm11 .releases := by
    refine reached (pre := [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications, .setters, .increments])
      (post := [.tagSetters]) rfl ?_ hSt11
    simp only [rlApplySteps, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10, hP11, hP12, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨pm12, hP13, hSt12⟩ := plan1_step_releases_checked m pm11 hVal hNoExt hSrcZero eligible check10 hSt11
  obtain ⟨pm13, hP14, hSt13⟩ := plan1_step_tagSetters_checked m pm12 hVal hNoExt hSrcZero eligible hSt12
  have hStep13 := rlApplyStep_postAlloc_preserves .releases (m.functions.size + 1) pm11 pm12 hSt11.prefixSizeLe (by simp) hP13
  have bounds : DescriptorBounds pm11 := by
    obtain ⟨_,_,ok⟩ := hStep13.2.2.2 rfl
    apply FirstFailure.releaseBounds (r := pm11.functions.any (·.name == ResidentAllocator.recycleName))
    intro e fail
    rw [ok] at fail
    cases fail
  refine ⟨by unfold DescriptorBounds at *; rw [hSt11.closureDescriptorsSame] at bounds; exact bounds,?_⟩
  unfold FirstPlanResult
  intro batch1
  have hListEq : batch1.toList =
      (if m.runtimeOperations.contains .getTag then [.getTag] else []) ++
      (if m.runtimeOperations.contains .isShared then [.isShared] else []) ++
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters] := by
    dsimp only [batch1]; cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> rfl
  have hAllSteps : rlApplySteps false batch1.toList pm0 = .ok pm13 := by
    rw [hListEq]
    refine hStepsAppend _ _ pm0 pm2 pm13 (hStepsAppend _ _ pm0 pm1 pm2 hP1 hP2) ?_
    simp only [rlApplySteps, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10, hP11, hP12, hP13, hP14,
      Bind.bind, Except.bind, pure, Except.pure]
  have hOut : ProbePlanOutcome batch1 m pm13 :=
    plan1State_to_outcome batch1 m pm13 13 hVal hNoExt hSrcZero hExpNoMem hMem hAllSteps
      (fun hGT => by rw [hListEq, hGT]; simp) (by omega) hSt13
  have hNonEmpty : batch1.isEmpty = false := by
    dsimp only [batch1]; cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> decide
  have hNoProbeB : m.functions.any (·.name == rlRewriteProbeName) = false := by
    rw [← Array.any_toList]
    cases hA : m.functions.toList.any (·.name == rlRewriteProbeName)
    · rfl
    · obtain ⟨fn, hfn, hEq⟩ := List.any_eq_true.mp hA
      exact absurd (beq_iff_eq.mp hEq) (hNoProbe fn hfn)
  have hCountGT : batch1.toList.count .getTag ≤ 1 := by
    rw [hListEq]; cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> decide
  obtain ⟨m2, hPlanOk, hM2Val, hM2Cache, hM2Imps, _, hM2FnsSzEq, hM2Prefix4, hM2NewFns, hM2Exps,
      hM2Inits, hM2Globs, hM2Mem, hM2DS, hM2CD, hM2CDesc, hM2SurvRt⟩ :=
    applyPersistentPlan_ok_of_probe_steps batch1 m pm13 hNonEmpty hVal hNoExt hCache hNoProbeB hCountGT hNoGTLoc hOut
  have hM2MemEq : m2.memory = some ResidentRuntime.residentMemory := by
    rw [hM2Mem]; exact hSt13.memoryShape.2.2.2 (by omega)
  have hM2ExtEq : m2.functions.extract m.functions.size m2.functions.size =
      pm13.functions.extract (m.functions.size + 1) pm13.functions.size := hM2NewFns
  have hM2FnsSz : m2.functions.size ≥ m.functions.size := by omega
  have hM2Prefix : ∀ i (h1 : i < m.functions.size) (h2 : i < m2.functions.size),
      m2.functions[i].name = m.functions[i].name ∧ m2.functions[i].signature = m.functions[i].signature ∧
      ((∀ j ∈ m.functions[i].body, NoRuntimeOpInstr j) → m2.functions[i] = m.functions[i]) := by
    intro i h1 h2
    have hP := hM2Prefix4 i h1 h2
    exact ⟨hP.1, by simp [Function.signature, hP.2.1, hP.2.2.1],
      applyPersistentPlan_preserves_noRtFn batch1 m m2 hNoExt hMImps hCountGT hPlanOk i h1 h2⟩
  have hExpMonoAll : ∀ e ∈ m.exports.toList, e ∈ m2.exports.toList := by
    intro e he
    rw [hM2Exps]
    have hE1 : e ∈ pm1.exports.toList := by
      by_cases hGT : m.runtimeOperations.contains .getTag = true
      · simp only [hGT, ↓reduceIte, rlApplySteps, Bind.bind, Except.bind, pure, Except.pure] at hP1
        cases hS : rlApplyStep false .getTag pm0 with
        | error _ => rw [hS] at hP1; cases hP1
        | ok v => rw [hS] at hP1; simp only [Except.ok.injEq] at hP1; subst hP1; exact rlApplyStep_plan1_exports_mono .getTag pm0 v (by simp) hS e he
      · simp only [hGT, Bool.false_eq_true, ↓reduceIte, rlApplySteps, pure, Except.pure, Except.ok.injEq] at hP1; subst hP1; exact he
    have hE2 : e ∈ pm2.exports.toList := by
      by_cases hIS : m.runtimeOperations.contains .isShared = true
      · simp only [hIS, ↓reduceIte, rlApplySteps, Bind.bind, Except.bind, pure, Except.pure] at hP2
        cases hS : rlApplyStep false .isShared pm1 with
        | error _ => rw [hS] at hP2; cases hP2
        | ok v => rw [hS] at hP2; simp only [Except.ok.injEq] at hP2; subst hP2; exact rlApplyStep_plan1_exports_mono .isShared pm1 v (by simp) hS e hE1
      · simp only [hIS, Bool.false_eq_true, ↓reduceIte, rlApplySteps, pure, Except.pure, Except.ok.injEq] at hP2; subst hP2; exact hE1
    have hE3 := rlApplyStep_plan1_exports_mono .readProjections pm2 pm3 (by simp) hP4 e hE2
    have hE4 := rlApplyStep_plan1_exports_mono .allocator pm3 pm4 (by simp) hP5 e hE3
    have hE5 := rlApplyStep_plan1_exports_mono .closureProjections pm4 pm5 (by simp) hP6 e hE4
    have hE6 := rlApplyStep_plan1_exports_mono .closureMatches pm5 pm6 (by simp) hP7 e hE5
    have hE7 := rlApplyStep_plan1_exports_mono .constructors pm6 pm7 (by simp) hP8 e hE6
    have hE8 := rlApplyStep_plan1_exports_mono .immediateNaturals pm7 pm8 (by simp) hP9 e hE7
    have hE9 := rlApplyStep_plan1_exports_mono .partialApplications pm8 pm9 (by simp) hP10 e hE8
    have hE10 := rlApplyStep_plan1_exports_mono .setters pm9 pm10 (by simp) hP11 e hE9
    have hE11 := rlApplyStep_plan1_exports_mono .increments pm10 pm11 (by simp) hP12 e hE10
    have hE12 := rlApplyStep_plan1_exports_mono .releases pm11 pm12 (by simp) hP13 e hE11
    exact rlApplyStep_plan1_exports_mono .tagSetters pm12 pm13 (by simp) hP14 e hE12
  have hAllocExpInM2 : ∀ e ∈ ResidentLinker.allocatorExports.toList, e ∈ m2.exports.toList := by
    intro e he
    have hInH : e ∈ ResidentAllocator.helperNames.toList := by
      have hAll : (ResidentLinker.allocatorExports.toList.all fun n => ResidentAllocator.helperNames.contains n) = true := by decide +kernel
      exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (List.all_eq_true.mp hAll e he))
    have hP4Exps := (rlApplyStep_allocator_inv pm3 pm4 hP5).2.2
    have hE4 : e ∈ pm4.exports.toList := by rw [hP4Exps, Array.toList_append, List.mem_append]; exact Or.inr hInH
    rw [hM2Exps]
    exact rlApplyStep_plan1_exports_mono .tagSetters pm12 pm13 (by simp) hP14 e
      (rlApplyStep_plan1_exports_mono .releases pm11 pm12 (by simp) hP13 e
        (rlApplyStep_plan1_exports_mono .increments pm10 pm11 (by simp) hP12 e
          (rlApplyStep_plan1_exports_mono .setters pm9 pm10 (by simp) hP11 e
            (rlApplyStep_plan1_exports_mono .partialApplications pm8 pm9 (by simp) hP10 e
              (rlApplyStep_plan1_exports_mono .immediateNaturals pm7 pm8 (by simp) hP9 e
                (rlApplyStep_plan1_exports_mono .constructors pm6 pm7 (by simp) hP8 e
                  (rlApplyStep_plan1_exports_mono .closureMatches pm5 pm6 (by simp) hP7 e
                    (rlApplyStep_plan1_exports_mono .closureProjections pm4 pm5 (by simp) hP6 e hE4))))))))
  refine ⟨m2, hPlanOk, hM2Val, hM2Cache, hM2MemEq, hM2Imps, hM2Inits, hM2CD, hM2CDesc, hM2DS,
    hM2FnsSz, hM2Prefix, ?_, hExpMonoAll, hAllocExpInM2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    have hInExt : m2.functions[i] ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList := by
      rw [← hM2ExtEq, Array.mem_toList_iff, Array.mem_iff_getElem]
      refine ⟨i - m.functions.size, by rw [Array.size_extract]; omega, ?_⟩
      have hIdxEq : m.functions.size + (i - m.functions.size) = i := by omega
      simp only [Array.getElem_extract, hIdxEq]
    exact (hSt13.newFnsMeta _ hInExt).1
  · intro fn hfn
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfn
    by_cases hLt : i < m.functions.size
    · have hNm := (hM2Prefix i hLt hi).1
      rw [Array.getElem_toList, hNm, hSrcZero _ (Array.getElem_mem_toList hLt)]; omega
    · have hInExt : m2.functions[i] ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList := by
        rw [← hM2ExtEq, Array.mem_toList_iff, Array.mem_iff_getElem]
        have hHi : i < m2.functions.size := hi
        refine ⟨i - m.functions.size, by rw [Array.size_extract]; omega, ?_⟩
        have hIdxEq : m.functions.size + (i - m.functions.size) = i := by omega
        simp only [Array.getElem_extract, hIdxEq]
      exact (hSt13.newFnsMeta _ hInExt).2.1
  · intro e he; rw [hM2Exps] at he
    exact plan1State_exp_coreFamily_le hSt13 hVal hSrcZero e he
  · intro op hOp
    rcases hM2SurvRt op hOp with ⟨nf, hnf, hHas⟩ | ⟨idx, h1, hP13, h2, body, hBlk, hHas⟩
    · have hBad := (hSt13.newFnsMeta nf hnf).2.2.2 op hHas
      omega
    · obtain ⟨_, _, _, hPIdx13⟩ := hSt13.probeKept
      obtain ⟨bd13, hBlk13, _, _, hOpIn13, _⟩ := hPIdx13 idx h1 h2
      rw [hBlk] at hBlk13; injection hBlk13 with _ hEqB; subst hEqB
      have hIn13 := (hOpIn13 op hHas).2
      rw [hSt13.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m (by omega)), Array.toList_filter, List.mem_filter] at hIn13
      exact hIn13
  · have hFacts2 : ModuleShapeFacts m2 := (moduleShapeFacts_iff m2).mp (ecValidateModuleParts hM2Val).1
    have hImpNd := firstDuplicateIndexed?_none_nodup _ hFacts2.importKeysNodup
    rw [hM2Imps, Array.toList_map] at hImpNd
    have hMapEq : (m2.runtimeOperations.mapIdx runtimeImport).toList.map (·.key) = m2.runtimeOperations.toList.map ImportKey.runtime := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp [runtimeImport]
    rw [hMapEq] at hImpNd
    exact list_nodup_of_map ImportKey.runtime hImpNd
  · have hExtInM2 : ∀ f ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList, f ∈ m2.functions.toList := by
      intro f hf; rw [← hM2ExtEq] at hf
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      have hkLt : m.functions.size + k < m2.functions.size := by
        simp only [Array.length_toList, Array.size_extract] at hk; omega
      have hM := Array.getElem_mem_toList hkLt; simpa [Array.getElem_extract] using hM
    have hM2CKSz : m2.cacheGlobalKinds.size = pm3.cacheGlobalCount := by
      have hVal3 : m.cacheGlobalKinds.size = m.cacheGlobalCount :=
        Module.cacheGlobalKinds_size_of_validateModule hVal
      have hM2CK : m2.cacheGlobalKinds = m.cacheGlobalKinds := by
        have hCS : ∀ init ∈ m.initializers.toList, m2.callSignature? (.declaration init) = m.callSignature? (.declaration init) := by
          intro init hInit
          have hFnNd : (m.functions.map (·.name)).toList.Nodup := firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
          obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
          have hImpNoneM : m.imports.find? (·.declaration? == some init) = none := by
            rw [hMImps, ← Array.find?_toList, List.find?_eq_none]
            intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
          have hImpNone2 : m2.imports.find? (·.declaration? == some init) = none := by
            rw [hM2Imps, ← Array.find?_toList, List.find?_eq_none]
            intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
          have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
          rw [hDeclM] at hSig
          cases hFindM : m.functions.find? (·.name == init) with
          | none => rw [hFindM] at hSig; cases hSig
          | some fnM =>
              have hFindMOrig : m.functions.find? (·.name == init) = some fnM := hFindM
              rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
              obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
              have hiM : i < m.functions.size := by simpa using hi
              have hi2 : i < m2.functions.size := by omega
              have hPr := hM2Prefix i hiM hi2
              have hFind2 : m2.functions.find? (·.name == init) = some m2.functions[i] := by
                rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
                refine ⟨by rw [hPr.1]; subst hGetM; exact hNmM, i, hi2, rfl, fun j hj => ?_⟩
                have hPrevJ := hPrevM j hj
                rw [Array.getElem_toList, (hM2Prefix j (by omega) (by omega)).1]; exact hPrevJ
              simp only [Module.callSignature?, hImpNoneM, hImpNone2, hFind2, hFindMOrig, Option.map_some]
              rw [hPr.2.1]; subst hGetM; rfl
        rw [cacheGlobalKinds_eq_foldl m2, cacheGlobalKinds_eq_foldl m, hM2Inits]
        have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
            (∀ x ∈ xs, m2.callSignature? (.declaration x) = m.callSignature? (.declaration x)) →
            xs.foldl (fun kinds name => match m2.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc =
            xs.foldl (fun kinds name => match m.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc := by
          intro xs; induction xs with
          | nil => intro _ _; rfl
          | cons hd tl ih => intro acc hEq; simp only [List.foldl_cons, hEq hd List.mem_cons_self]; exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
        exact hGo m.initializers.toList #[] hCS
      rw [hM2CK, hVal3]; unfold Module.cacheGlobalCount; rw [hSt3.initializersSame]
    obtain ⟨hP4Fns, hP4Globs, _⟩ := rlApplyStep_allocator_inv pm3 pm4 hP5
    let frontPos := pm3.globals.size
    let frontierIdx := pm3.cacheGlobalCount + frontPos
    have hG4 : pm4.globals[frontPos]? = some rprHeapStartGlobal := by
      rw [hP4Globs, Array.getElem?_eq_getElem (by simp [frontPos]), Array.getElem_push_eq]
    have hStep6 := rlApplyStep_postAlloc_preserves .closureProjections (m.functions.size + 1) pm4 pm5 hSt4.prefixSizeLe (by simp) hP6
    have hStep7 := rlApplyStep_postAlloc_preserves .closureMatches (m.functions.size + 1) pm5 pm6 hSt5.prefixSizeLe (by simp) hP7
    have hStep8 := rlApplyStep_postAlloc_preserves .constructors (m.functions.size + 1) pm6 pm7 hSt6.prefixSizeLe (by simp) hP8
    have hStep9 := rlApplyStep_postAlloc_preserves .immediateNaturals (m.functions.size + 1) pm7 pm8 hSt7.prefixSizeLe (by simp) hP9
    have hStep10 := rlApplyStep_postAlloc_preserves .partialApplications (m.functions.size + 1) pm8 pm9 hSt8.prefixSizeLe (by simp) hP10
    have hStep11 := rlApplyStep_postAlloc_preserves .setters (m.functions.size + 1) pm9 pm10 hSt9.prefixSizeLe (by simp) hP11
    have hStep12 := rlApplyStep_postAlloc_preserves .increments (m.functions.size + 1) pm10 pm11 hSt10.prefixSizeLe (by simp) hP12
    have hStep14 := rlApplyStep_postAlloc_preserves .tagSetters (m.functions.size + 1) pm12 pm13 hSt12.prefixSizeLe (by simp) hP14
    have hG13 : m2.globals[frontPos]? = some rprHeapStartGlobal := by
      rw [hM2Globs]
      exact hStep14.1 _ _ (hStep13.1 _ _ (hStep12.1 _ _ (hStep11.1 _ _ (hStep10.1 _ _
        (hStep9.1 _ _ (hStep8.1 _ _ (hStep7.1 _ _ (hStep6.1 _ _ hG4))))))))
    have hAllocIn4 : ∀ f ∈ (ResidentAllocator.functions frontierIdx).toList,
        f ∈ (pm4.functions.extract (m.functions.size + 1) pm4.functions.size).toList := by
      intro f hf
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      rw [Array.mem_toList_iff, Array.mem_iff_getElem]
      have hPre3 := hSt3.prefixSizeLe
      have hkLt : k < (ResidentAllocator.functions (pm3.cacheGlobalCount + pm3.globals.size)).size := by
        simpa [frontierIdx, frontPos] using hk
      refine ⟨pm3.functions.size - (m.functions.size + 1) + k,
        by rw [Array.size_extract, Nat.min_self, hP4Fns, Array.size_append]; omega, ?_⟩
      rw [Array.getElem_extract]
      simp only [hP4Fns, Array.getElem_append_right (by omega : pm3.functions.size ≤ m.functions.size + 1 + (pm3.functions.size - (m.functions.size + 1) + k))]
      have hIdx : m.functions.size + 1 + (pm3.functions.size - (m.functions.size + 1) + k) - pm3.functions.size = k := by omega
      simp only [hIdx, Array.getElem_toList, frontierIdx, frontPos]
    have hOnceNoRt : ∀ i ∈ rrcIncOnceFn.body, NoRuntimeOpInstr i :=
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)
    have hOnceIn13 : rrcIncOnceFn ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList :=
      hStep14.2.1 _ (hStep13.2.1 _ (hStep12.2.2.1 rfl) hOnceNoRt) hOnceNoRt
    obtain ⟨df, hDf12, hDfOk⟩ := hStep13.2.2.2 rfl
    obtain ⟨df', hDfOk', hDfNm', hDfSig', _, hDfNoRt'⟩ :=
      decrementOnce_ok_and_meta pm11.closureDescriptors 0 (pm11.functions.any (·.name == ResidentAllocator.recycleName))
        bounds.1 bounds.2
    rw [hDfOk'] at hDfOk; injection hDfOk with hDfEq; subst hDfEq
    have hDf13 : df' ∈ (pm13.functions.extract (m.functions.size + 1) pm13.functions.size).toList :=
      hStep14.2.1 df' hDf12 hDfNoRt'
    refine ⟨frontPos, (Array.getElem?_eq_some_iff.mp hG13).1, hG13, ?_, hExtInM2 _ hOnceIn13, ⟨df', hExtInM2 _ hDf13, hDfNm', hDfSig'⟩⟩
    intro f hf
    rw [hM2CKSz] at hf
    have hNR := allocator_functions_noRuntimeOp frontierIdx f hf
    exact hExtInM2 f (hStep14.2.1 _ (hStep13.2.1 _ (hStep12.2.1 _ (hStep11.2.1 _ (hStep10.2.1 _
      (hStep9.2.1 _ (hStep8.2.1 _ (hStep7.2.1 _ (hStep6.2.1 _ (hAllocIn4 f hf) hNR) hNR) hNR) hNR) hNR) hNR) hNR) hNR) hNR)

/-- Complete Plan 1 (`batch1`, all 14 core steps before `.cacheSets`) succeeds on any closed validated
`CoreLinkableModule`, producing a validated module `m2` with `CacheGlobalsBacked m2`, resident memory,
allocator helpers, `coreFamilyOfName ≤ 13`, and every remaining runtime op restricted to `.cacheSet`,
supported scalar/float `.box`/`.unbox`, or `.literal (.str _) _`. -/
theorem plan1_ok_of_core_linkable
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hCache : CacheGlobalsBacked m)
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hNoProbe : ∀ fn ∈ m.functions.toList, fn.name ≠ rlRewriteProbeName)
    (hExpNoMem : m.exports.any (·.toString == "memory") = false)
    (hMem : m.memory = none ∨ m.memory = some ResidentRuntime.residentMemory)
    (hNoGTLoc : ∀ fn ∈ m.functions.toList,
      (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
      (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false))
    (hCore : CoreLinkableModule m) :
    FirstPlanResult m :=
  (plan1_ok_of_checks m hVal hCache hNoExt hSrcZero hNoProbe hExpNoMem hMem hNoGTLoc
    hCore.eligible (fun _ _ _ _ _ _ _ _ => .inl hCore)).2

end Fir.Compiler.LinkCoverageGeneral
