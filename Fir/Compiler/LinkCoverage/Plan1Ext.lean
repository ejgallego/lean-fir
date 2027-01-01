import Fir.Compiler.LinkCoverage.PrefixChecks

/-!
# Stage 4 External-Fir.Wasm.Import Lifting for Plan 1 and Phase B

Lifts pre-Plan-1 (`specializeCheckedDecrements`, `sourceTailCalls`), Plan 1
(`batch1`, all 14 core steps), and Phase B (`.cacheSets`) from extern-free
modules (`Batch1.plan1_ok_of_core_linkable`, `Batch2.internalizeCacheSets_ok_of_post_plan1`)
to arbitrary validated modules carrying safe external imports `extImps`.

## Proof Strategy (Stub-Commutation)
Moving external imports `extImps` into unreachable stub functions `stubFns`
preserves `checkIndex.callSignature?`, `validateModule`, `collectRuntimeOps`,
and `CacheGlobalsBacked` identically. Plan 1 and Phase B commute with moving
`stubFns` back to `extImps` (and appending unchanged `.call (.declaration d)`
probe blocks), allowing full reuse of `Batch1.plan1_ok_of_core_linkable` and
`Batch2.internalizeCacheSets_ok_of_post_plan1` without duplicating Plan 1.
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

/-! ## Section 3: Lifting Pre-Plan-1, Plan 1, and Phase B to Modules with Safe Externals -/

/-- `specializeCheckedDecrements` preserves `validateModule`, `CacheGlobalsBacked`, functions,
and external imports on any validated module with valid external imports. -/
theorem specializeCheckedDecrements_ok_of_validated_with_ext (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hCache : CacheGlobalsBacked m)
    (hModName : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, imp.moduleName ≠ "fir") :
    let mS := ResidentRelease.specializeCheckedDecrements m
    validateModule mS = .ok () ∧
    CacheGlobalsBacked mS ∧
    mS.functions = m.functions ∧
    mS.imports.filter (·.operation?.isNone) = m.imports.filter (·.operation?.isNone) ∧
    (∀ op, (op ∈ mS.runtimeOperations.toList → op ∈ m.runtimeOperations.toList) ∧
      ((∀ n k, op ≠ .cacheSet n k) →
        (op ∈ mS.runtimeOperations.toList ↔ op ∈ m.runtimeOperations.toList))) := by
  intro mS
  obtain ⟨hSplit, hExtValid, hExtDisj⟩ := imports_and_validExtImps_of_validate m hVal hModName
  let extImps := m.imports.filter (·.operation?.isNone)
  let mStub := stubModuleOf m
  have hValStub : validateModule mStub = .ok () :=
    (validateModule_stub_iff m mStub m.functions #[] extImps
      (by simp) (by simp [mStub, stubModuleOf, extImps]) hSplit rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hExtValid (fun d hd => (hExtDisj d hd).2) (fun d hd => (hExtDisj d hd).1)).mp hVal
  have hCacheStub : CacheGlobalsBacked mStub :=
    (cacheGlobalsBacked_stub_iff m mStub m.functions #[] extImps (by simp) (by simp [mStub, stubModuleOf, extImps]) rfl).mp hCache
  have hNoExtStub : mStub.imports.filter (·.operation?.isNone) = #[] := runtimeImports_filter_none _
  have hSpecStub := specializeCheckedDecrements_ok_of_validated_closed mStub hValStub hNoExtStub hCacheStub
  have hSpecId : ∀ (fs : Array Function), fs.map ResidentRelease.specializeCheckedDecrementFunction = fs := by
    intro fs; apply Array.ext (by simp)
    intro i _ _; simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
  have hFnsS : mS.functions = m.functions := by
    simp only [mS, ResidentRelease.specializeCheckedDecrements, hSpecId]
  have hFnsSStub : (ResidentRelease.specializeCheckedDecrements mStub).functions = m.functions ++ stubFnsOf extImps := by
    simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, mStub, stubModuleOf, extImps]
  have hColEq : collectRuntimeOps m.functions = collectRuntimeOps (m.functions ++ stubFnsOf extImps) := by
    simpa using (collectRuntimeOps_stub_swap m.functions #[] extImps).symm
  have hRtEq : mS.runtimeOperations = (ResidentRelease.specializeCheckedDecrements mStub).runtimeOperations := by
    simp only [mS, ResidentRelease.specializeCheckedDecrements, hSpecId, mStub, stubModuleOf, extImps, hColEq]
  have hImpsS : mS.imports = mS.runtimeOperations.mapIdx runtimeImport ++ extImps := by
    simp only [mS, ResidentRelease.specializeCheckedDecrements, hSpecId, extImps]
  have hImpsSStub : (ResidentRelease.specializeCheckedDecrements mStub).imports =
      (ResidentRelease.specializeCheckedDecrements mStub).runtimeOperations.mapIdx runtimeImport := by
    simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, mStub, stubModuleOf,
      runtimeImports_filter_none, Array.append_empty]
  have hValS : validateModule mS = .ok () :=
    (validateModule_stub_iff mS (ResidentRelease.specializeCheckedDecrements mStub) m.functions #[] extImps
      (by simp [hFnsS]) (by simp [hFnsSStub]) hImpsS hImpsSStub hRtEq rfl rfl rfl rfl rfl rfl rfl
      hExtValid (fun d hd => (hExtDisj d hd).2) (fun d hd => by rw [hFnsS]; exact (hExtDisj d hd).1)).mpr hSpecStub.1
  have hCacheS : CacheGlobalsBacked mS :=
    (cacheGlobalsBacked_stub_iff mS (ResidentRelease.specializeCheckedDecrements mStub) m.functions #[] extImps
      (by simp [hFnsS]) (by simp [hFnsSStub]) rfl).mpr hSpecStub.2.1
  have hExtS : mS.imports.filter (·.operation?.isNone) = extImps := by
    rw [hImpsS, Array.filter_append (by rw [Array.size_append]), runtimeImports_filter_none, Array.empty_append]
    rw [Array.filter_eq_self]
    intro imp himp; rw [hExtValid.allOpNone imp (Array.mem_toList_iff.mpr himp)]; rfl
  have hFactsM : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
  have hCovM := (runtimeOperationsValid_iff m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions)).mp hFactsM.rtOpsCover
  refine ⟨hValS, hCacheS, hFnsS, hExtS, fun op => ?_⟩
  simp only [mS, ResidentRelease.specializeCheckedDecrements, hSpecId, Array.mem_toList_iff]
  refine ⟨hCovM.1 op, fun hNotCache => ⟨hCovM.1 op, fun hIn => (hCovM.2 op hIn).resolve_right fun hDC => ?_⟩⟩
  cases op with
  | cacheSet n k => exact hNotCache n k rfl
  | _ => simp [isDeclaredInitializerCacheSet] at hDC

private theorem array_extract_append_left {α : Type} (a b : Array α) :
    (a ++ b).extract 0 a.size = a := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_append_left h2]

private theorem array_extract_append_right {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_extract, Array.getElem_append_right (Nat.le_add_right a.size i)]
  congr 1; omega

private theorem batch1_callSiteRewrites_no_refinement :
    ∀ s ∈ (#[.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
      .closureProjections, .closureMatches, .constructors, .immediateNaturals,
      .partialApplications, .setters, .increments, .releases, .tagSetters] : Array ResidentLinker.Step).toList,
      ∀ x ∈ (rlCallSiteRewritesForStep s).toList,
        x.conditionalResultRefinement? = none := by
  decide +kernel

namespace Plan1Witness

/- The two Plan 1 runs below share every header, runtime operation and
global. The second run has no declarations for imports at all. Its helper
validation witnesses that no helper can refer to an external name. -/
def deadBody (ops : Array RuntimeOp) : List Instruction :=
  .unreachable :: ops.toList.map (fun op => .call (.runtime op))

def closedView (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with
    imports := m.runtimeOperations.mapIdx runtimeImport
    functions := m.functions.map fun f => { f with body := deadBody m.runtimeOperations } }

private theorem dead_valid (m : Fir.Wasm.Module) (fn : Function)
    (locals : firstDuplicateIndexed? ((fn.params ++ fn.locals).map Prod.fst) = none)
    (runtime : ∀ op ∈ m.runtimeOperations.toList, m.checkIndex.callSignature? (.runtime op) = some op.signature) :
    validateFunctionWithIndex m.checkIndex m { fn with body := deadBody m.runtimeOperations } = .ok () := by
  let f := { fn with body := deadBody m.runtimeOperations }
  let ctx := validationContext m.checkIndex m f
  have go : ∀ ops : List RuntimeOp, (∀ op ∈ ops, op ∈ m.runtimeOperations.toList) →
      let body : List Instruction := ops.map fun op => .call (.runtime op)
      collectLabels body = [] ∧
        checkInstructions ctx none body = .ok { fallthrough := none, branches := [] } := by
    intro ops
    induction ops with
    | nil => intro _; exact ⟨collectLabels_nil, by simp [checkInstructions, pure, Except.pure]⟩
    | cons op tl ih =>
      intro sub
      obtain ⟨hl, hc⟩ := ih (fun o ho => sub o (List.mem_cons_of_mem _ ho))
      have sig : ctx.callSignature? (.runtime op) = some op.signature :=
        runtime _ (sub op List.mem_cons_self)
      simp [List.map_cons, collectLabels_cons, collectLabelsInstruction, hl, checkInstructions_cons, checkInstruction,
        sig, hc, Option.mapM, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hl, hc⟩ := go m.runtimeOperations.toList (fun _ h => h)
  have labs : collectLabels f.body = [] := by
    simp [f, deadBody, collectLabels_cons, collectLabelsInstruction, hl]
  have ok : checkInstructions ctx (some []) f.body = .ok { fallthrough := none, branches := [] } := by
    change checkInstructions ctx (some []) (.unreachable :: _) = _
    simp [checkInstructions_cons, checkInstruction, hc, pure, Except.pure, Bind.bind, Except.bind]
  change validateFunctionWithIndex _ _ f = _
  unfold validateFunctionWithIndex
  have ld : firstDuplicateIndexed? ((f.params ++ f.locals).map Prod.fst) = none := locals
  have nl : firstDuplicateIndexed? (collectLabels f.body).toArray = none := by rw [labs]; rfl
  simp only [ld, nl, Bind.bind, Except.bind]
  rw [ok]; simp [pure, Except.pure]

theorem closedView_ok (m : Fir.Wasm.Module) (valid : validateModule m = .ok ())
    (stub : validateModule (stubModuleOf m) = .ok ())
    (inits : ∀ n ∈ m.initializers.toList, n ∈ (m.functions.map (·.name)).toList) :
    validateModule (closedView m) = .ok () ∧ CacheGlobalsBacked (closedView m) := by
  let v := closedView m
  have fm := (moduleShapeFacts_iff m).mp (ecValidateModuleParts valid).1
  have fs := (moduleShapeFacts_iff _).mp (ecValidateModuleParts stub).1
  have names : v.functions.map (·.name) = m.functions.map (·.name) := by
    simp [v, closedView, Array.map_map, Function.comp_def]
  have nd := firstDuplicateIndexed?_none_nodup _ (names.symm ▸ fm.fnNamesNodup :
    firstDuplicateIndexed? (v.functions.map (·.name)) = none)
  obtain ⟨rt, decl, calls⟩ := checkIndex_eq_of_runtimeImports v rfl nd
  have sNd := firstDuplicateIndexed?_none_nodup _ fs.fnNamesNodup
  obtain ⟨_, sDecl, _⟩ := checkIndex_eq_of_runtimeImports (stubModuleOf m) rfl sNd
  have init : ∀ n ∈ v.initializers.toList,
      ∃ sig, v.checkIndex.callSignature? (.declaration n) = some sig ∧
        sig.params.isEmpty = true ∧ sig.results.size = 1 := by
    intro n hn
    obtain ⟨sig, hs, hp, hr⟩ := fs.initializersValid n hn
    have mem := inits n hn
    rw [Array.toList_map] at mem
    obtain ⟨f, hf, he⟩ := List.mem_map.mp mem
    have hs' := declSig_of_mem_nodup _ sDecl sNd f (by
      simp only [stubModuleOf, Array.toList_append, List.mem_append]; exact .inl hf)
    have hv := declSig_of_mem_nodup _ decl nd { f with body := deadBody m.runtimeOperations }
      (by rw [show v.functions = m.functions.map _ from rfl, Array.toList_map]; exact List.mem_map.mpr ⟨f,hf,rfl⟩)
    subst n
    exact ⟨sig, hv.trans (hs'.symm.trans hs), hp, hr⟩
  have cover : runtimeOperationsValid v v.checkIndex.callSignature? v.runtimeOperations
      (collectRuntimeOps v.functions) = true := by
    apply runtimeOperationsValid_of_cover
    apply (runtimeOperationsCover_iff _ _).mpr
    intro op
    rw [← Array.mem_toList_iff, (collectRuntimeOps_nodup_and_mem _).2]
    constructor
    · rintro ⟨f,hf,i,hi,hop⟩
      simp only [v, closedView, Array.toList_map] at hf
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [HasRuntimeOpInstr] at hop
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
      simp [HasRuntimeOpInstr] at hop
      subst o; exact Array.mem_toList_iff.mp ho
    · intro ho
      have hCov := (runtimeOperationsValid_iff _ _ _ _).mp fm.rtOpsCover
      have hNonempty : ∃ f ∈ m.functions.toList, True := by
        rcases hCov.2 op ho with hUse | hDC
        · obtain ⟨f, hf, _⟩ := (collectRuntimeOps_nodup_and_mem _).2 op |>.mp (Array.mem_toList_iff.mpr hUse)
          exact ⟨f, hf, trivial⟩
        · cases op with
          | cacheSet nm k =>
            simp only [isDeclaredInitializerCacheSet, Bool.and_eq_true, Array.contains_iff_mem] at hDC
            have hMem := inits nm (Array.mem_toList_iff.mpr hDC.1)
            rw [Array.toList_map] at hMem
            obtain ⟨f, hf, _⟩ := List.mem_map.mp hMem
            exact ⟨f, hf, trivial⟩
          | _ => simp [isDeclaredInitializerCacheSet] at hDC
      obtain ⟨f, hf, _⟩ := hNonempty
      refine ⟨{ f with body := deadBody m.runtimeOperations }, ?_, .call (.runtime op), ?_,
        by simp [HasRuntimeOpInstr]⟩
      · simp only [v, closedView, Array.toList_map]; exact List.mem_map.mpr ⟨f,hf,rfl⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨op, Array.mem_toList_iff.mpr ho, rfl⟩)
  have shape : ModuleShapeFacts v := {
    fnNamesNodup := by rw [names]; exact fm.fnNamesNodup
    closureDispatchNodup := fm.closureDispatchNodup
    closureDescriptorsNodup := fm.closureDescriptorsNodup
    rtOpsClosures := fm.rtOpsClosures
    rtOpsCover := cover
    rtOpsValid := fm.rtOpsValid
    importPrefixValid := fs.importPrefixValid
    importKeysNodup := fs.importKeysNodup
    importNamesNodup := fs.importNamesNodup
    declNamesNodup := by
      have empty : v.imports.filterMap (·.declaration?) = #[] := by
        apply Array.ext'
        rw [Array.toList_filterMap]
        apply List.filterMap_eq_nil_iff.mpr
        intro imp h
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
        simp [v, closedView, runtimeImport, Import.declaration?]
      rw [empty, Array.empty_append, names]; exact fm.fnNamesNodup
    exportsNodup := fm.exportsNodup
    exportsInFns := fun n hn => by rw [names]; exact fm.exportsInFns n hn
    noDataWithoutMem := fm.noDataWithoutMem
    memValid := fm.memValid
    initializersNodup := fm.initializersNodup
    initializersValid := init
    globalsValid := fm.globalsValid }
  have lazyOK : v.lazyCacheInitializersValid = true := by
    have h := lazyCacheInitializersValid_of_validateModule valid
    simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, Array.all_eq_true'.mpr ?_⟩
    intro n hn
    obtain ⟨sig, hs, hp, hr⟩ := init n (Array.mem_toList_iff.mpr hn)
    rw [calls, hs]
    simp [hp, hr]
  constructor
  · change validateModule v = _
    unfold validateModule; dsimp only
    have hz : validateLazyCacheInitializers v = .ok () := by
      unfold validateLazyCacheInitializers; rw [lazyOK]; rfl
    rw [(moduleShapeFacts_iff v).mpr shape, hz]
    simp only [Bind.bind, Except.bind]
    have ok : ∀ f ∈ v.functions.toList, validateFunctionWithIndex v.checkIndex v f = .ok () := by
      intro f hf
      simp only [v, closedView, Array.toList_map] at hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      apply dead_valid v g _ (fun op ho => by rw [rt, ite_eq_left ho])
      have h := validateFunction_ok_of_validateModule m g valid hg
      unfold validateFunction validateFunctionWithIndex at h
      simp only [Bind.bind, Except.bind] at h
      cases hd : firstDuplicateIndexed? ((g.params ++ g.locals).map Prod.fst) with
      | none => rfl
      | some x => rw [hd] at h; simp at h
    have loop : ∀ xs : List Function, (∀ f ∈ xs, validateFunctionWithIndex v.checkIndex v f = .ok ()) →
        xs.foldlM (fun _ f => validateFunctionWithIndex v.checkIndex v f) () = .ok () := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro h; rw [List.foldlM_cons, h a List.mem_cons_self]; exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simpa [Array.forM, Array.foldlM_toList] using loop v.functions.toList ok
  · intro f hf
    apply cacheGlobalBacked_of_noCacheGlobal
    apply noCacheGlobal_of_noGlobalAccess
    obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf
    simp [deadBody, List.all_map, noGlobalAccessBool, Function.comp_def]


/-- A successful check also rules out a call in unreachable code. -/
theorem no_call_of_checked (d : Name)
    {ctx : CheckContext} {xs : List Instruction} {st : Option OperandStack} {fl : Flow}
    (absent : ctx.callSignature? (.declaration d) = none)
    (ok : checkInstructions ctx st xs = .ok fl) :
    xs.any (rcsInstructionCalls (.declaration d)) = false := by
  induction hsz : sizeOf xs using Nat.strongRecOn generalizing xs st fl ctx with
  | _ sz ih =>
    subst hsz; cases xs with
    | nil => rfl
    | cons i rest =>
      rw [checkInstructions_cons] at ok
      cases h : checkInstruction ctx st i with
      | error err => simp [h, Bind.bind, Except.bind] at ok
      | ok f =>
        simp only [h, Bind.bind, Except.bind] at ok
        cases ht : checkInstructions ctx f.fallthrough rest with
        | error err => simp [ht] at ok
        | ok g =>
          rw [List.any_cons, ih (sizeOf rest) (by simp +arith) absent ht rfl, Bool.or_false]
          cases i with
          | call t =>
            rw [rcsInstructionCalls]; apply beq_false_of_ne; intro eq; subst t
            simp [checkInstruction, absent, throw, throwThe, MonadExceptOf.throw] at h
          | block l b | loop l b =>
            simp only [checkInstruction, Bind.bind, Except.bind] at h
            cases hb : checkInstructions { ctx with labels := ⟨l, st⟩ :: ctx.labels } st b with
            | error err => simp [hb] at h
            | ok bf =>
              rw [rcsInstructionCalls]
              exact ih (sizeOf b) (by simp +arith) (ctx := { ctx with labels := ⟨l, st⟩ :: ctx.labels })
                absent hb rfl
          | ifElse t e =>
            simp only [checkInstruction, Bind.bind, Except.bind] at h
            cases hp : st.mapM (fun s => popKinds ctx.function.name s [.uint32]) with
            | error err => simp [hp] at h
            | ok mid =>
              rw [hp] at h; dsimp only at h
              cases ha : checkInstructions ctx mid t with
              | error err => simp [ha] at h
              | ok ft =>
                rw [ha] at h; dsimp only at h
                cases hb : checkInstructions ctx mid e with
                | error err => simp [hb] at h
                | ok fe =>
                  rw [rcsInstructionCalls, ih (sizeOf t) (by simp +arith) absent ha rfl,
                    ih (sizeOf e) (by simp +arith) absent hb rfl]; rfl
          | _ => unfold rcsInstructionCalls; rfl

/-- Recover the installed suffix from a successful closed planning pass. -/
theorem suffix_of_closed (steps : Array ResidentLinker.Step) (m out : Fir.Wasm.Module)
    (ne : steps.isEmpty = false)
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport)
    (ok : rlApplyPersistentPlan steps m = .ok out) :
    let targets := m.runtimeOperations.map CallTarget.runtime
    let probe : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
      body := targets.toList.zipIdx.map fun p => .block (rlRewriteProbeLabel p.2) [.call p.1] }
    let skeletons := m.functions.map fun f => { f with body := [] }
    ∃ planned, rlApplySteps false steps.toList { m with functions := skeletons.push probe } = .ok planned ∧
      ∀ f ∈ (planned.functions.extract (skeletons.size + 1) planned.functions.size).toList,
        f ∈ out.functions.toList := by
  intro targets probe skeletons
  have empty : m.imports.filterMap (·.declaration?) = #[] := by
    rw [imps]; exact runtimeImports_filterMap_decl _
  unfold rlApplyPersistentPlan at ok
  simp only [ne, Bool.false_eq_true, ↓reduceIte] at ok
  by_cases reserved : m.functions.any (·.name == rlRewriteProbeName) = true
  · simp [reserved, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  simp only [reserved, empty, Array.filter_empty, Array.map_empty, Array.append_empty] at ok
  obtain ⟨planned, run, h⟩ := except_bind_eq_ok ok
  have ⟨_, h⟩ := except_if_throw_right h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  have ⟨_, h⟩ := except_if_throw_right h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  obtain ⟨rew, _, h⟩ := except_bind_eq_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst out
  exact ⟨planned, run, fun f hf => by rw [Array.toList_append]; exact List.mem_append_right _ hf⟩


private theorem suffix_eq {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_extract, Array.getElem_append_right (Nat.le_add_right a.size i)]
  congr 1; omega

def firstBatch (m : Fir.Wasm.Module) : Array ResidentLinker.Step :=
  (if m.runtimeOperations.contains .getTag then #[.getTag] else #[]) ++
  (if m.runtimeOperations.contains .isShared then #[.isShared] else #[]) ++
  #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
    .closureMatches, .constructors, .immediateNaturals, .partialApplications,
    .setters, .increments, .releases, .tagSetters]

def runtimeProbe (m : Fir.Wasm.Module) : Function := {
  name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
  body := (m.runtimeOperations.map CallTarget.runtime).toList.zipIdx.map
    fun p => .block (rlRewriteProbeLabel p.2) [.call p.1] }

def noTagLocals (fn : Function) :=
  (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
   fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
  (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
   fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false)

/-- Replaying the same planning pass without external stubs leaves the
installed helper suffix identical. The closed pass could not have validated
a call to an absent external, even on a dead branch. -/
theorem helper_no_external
    (m : Fir.Wasm.Module) (ext : Array Fir.Wasm.Import)
    (skel stubs : Array Function) (blocks : List Instruction)
    (ctx : ExtPlan1Context ext skel stubs blocks)
    (sk : skel = m.functions.map fun f => { f with body := [] })
    (valid : validateModule m = .ok ()) (stub : validateModule (stubModuleOf m) = .ok ())
    (inits : ∀ n ∈ m.initializers.toList, n ∈ (m.functions.map (·.name)).toList)
    (zero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (reserved : ∀ fn ∈ m.functions.toList, fn.name ≠ rlRewriteProbeName)
    (noMemory : m.exports.any (·.toString == "memory") = false)
    (mem : m.memory = none ∨ m.memory = some ResidentRuntime.residentMemory)
    (tag : ∀ fn ∈ m.functions.toList, noTagLocals fn)
    (eligible : Eligible m)
    (sub : ∀ s ∈ (firstBatch m).toList, s ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
      .readProjections, .allocator, .closureProjections, .closureMatches, .constructors,
      .immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters].toList)
    (ne : (firstBatch m).isEmpty = false)
    (planned : Fir.Wasm.Module)
    (run : rlApplySteps false (firstBatch m).toList { stubModuleOf m with
      functions := (skel ++ stubs).push (runtimeProbe m) } = .ok planned)
    (f : Function) (hf : f ∈ (planned.functions.extract ((skel ++ stubs).size + 1) planned.functions.size).toList)
    (d : Name) (hd : coreFamilyOfName d = 0) (absent : d ∉ (m.functions.map (·.name)).toList) :
    f.body.any (rcsInstructionCalls (.declaration d)) = false := by
  let v := closedView m
  obtain ⟨hv, hc⟩ := closedView_ok m valid stub inits
  have inherited : ∀ g ∈ v.functions.toList,
      coreFamilyOfName g.name = 0 ∧ g.name ≠ rlRewriteProbeName ∧
      noTagLocals g ∧ g.name ≠ d := by
    intro g hg
    simp only [v, closedView, Array.toList_map] at hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact ⟨zero a ha, reserved a ha, tag a ha, fun eq => absent
      (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨a, ha, eq⟩)⟩
  have headers : (v.functions.map fun a => { a with body := [] }) = skel := by
    simp [v, closedView, sk, Array.map_map, Function.comp_def]
  have ctx' : ExtPlan1Context #[] skel stubs [] :=
    ⟨⟨(fun _ h => by cases h),by simp,by simp⟩, (fun _ h => by cases h), ctx.skelSrcEmpty,
     ctx.skelStubsEmpty, ctx.skelStubsZero, fun _ h => by cases h⟩
  have rel : ExtPlan1Rel #[] skel stubs [] .empty
      { v with functions := skel.push (runtimeProbe m) }
      { stubModuleOf m with functions := (skel ++ stubs).push (runtimeProbe m) } :=
    ⟨runtimeProbe m, #[], m.runtimeOperations.mapIdx runtimeImport,
      (fun imp himp => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
        exact ⟨m.runtimeOperations[i]'(by simpa using hi), by simp [runtimeImport]⟩),
      rfl, NumericRefinement.Probe.initial _,
      by simp only [TagCoverage.Frame.empty,Array.push_eq_append, Array.append_empty],
      by simp only [TagCoverage.Frame.empty,TagCoverage.Frame.actual, Array.push_eq_append,
        Array.append_empty, List.append_nil],
      rfl, by simp [v,closedView], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨pa, ra, ⟨endRel⟩, _⟩ := extPlan1Rel_steps_commutes ctx' _ sub
    (fun _ _ h => by cases h) rel run
  have checks : FirstPlanChecks v := by
    apply FirstFailure.checks_of_run (out := pa)
    have steps : coreSteps v = (firstBatch m).toList := by
      unfold coreSteps firstBatch
      rw [show v.runtimeOperations = m.runtimeOperations from rfl]
      cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> rfl
    rw [steps]
    unfold runtimeSkeleton
    rw [headers]
    exact ra
  obtain ⟨out, ok, vo, _, _, io, _, _, _, _, _, pref, pos, _⟩ :=
    (plan1_ok_of_checks v hv hc (runtimeImports_filter_none _)
      (fun a h => (inherited a h).1) (fun a h => (inherited a h).2.1)
      noMemory mem (fun a h => (inherited a h).2.2.1) eligible checks).2
  obtain ⟨pm, r, tail⟩ := suffix_of_closed (firstBatch m) v out ne rfl ok
  rw [headers] at r tail
  have same : pa = pm := Except.ok.inj (ra.symm.trans r)
  subst pa
  have both : (planned.functions.extract ((skel ++ stubs).size + 1) planned.functions.size) =
      pm.functions.extract (skel.size + 1) pm.functions.size := by
    obtain ⟨a,b⟩ := TagCoverage.frame_empty endRel
    rw [a,b]
    have eq (fs : Array Function) (g : Function) : fs.size + 1 = (fs ++ #[g]).size := by simp
    rw [eq (skel ++ stubs) endRel.probeB, suffix_eq,
      eq skel { endRel.probeB with body := endRel.probeB.body ++ [] }, suffix_eq]
  rw [both] at hf
  have outAbsent : out.functions.find? (·.name == d) = none := by
    rw [← Array.find?_toList, List.find?_eq_none]
    intro a ha he
    have eq := beq_iff_eq.mp he
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ha)
    by_cases iv : i < v.functions.size
    · exact (inherited _ (Array.getElem_mem_toList iv)).2.2.2 ((pref i iv hi).1.symm.trans eq)
    · have h := pos i (Nat.le_of_not_lt iv) hi
      rw [eq, hd] at h; omega
  have facts := (moduleShapeFacts_iff _).mp (ecValidateModuleParts vo).1
  have lookup := (checkIndex_eq_of_runtimeImports out io (firstDuplicateIndexed?_none_nodup _ facts.fnNamesNodup)).2.1
  obtain ⟨flow, check⟩ := checkInstructions_ok_of_validateFunction out f
    (validateFunction_ok_of_validateModule out f vo (tail f hf))
  apply no_call_of_checked d _ check
  change out.checkIndex.callSignature? (.declaration d) = none
  rw [lookup, outAbsent]; rfl


/-- Local identifiers that a later batch may allocate. -/
def laterTemps : Array FVarId :=
  ((plan2Batch.flatMap rlCallSiteRewritesForStep).flatMap (·.locals)).map Prod.fst

def Fresh (fn : Function) : Prop :=
  ∀ v ∈ laterTemps.toList, fn.params.any (·.1 == v) = false ∧ fn.locals.any (·.1 == v) = false

/-- A caller of a remaining external is ready both for local reservation and
for the possible refinement of an object result to a tagged result. -/
def Prepared (f : Function) : Prop := Fresh f ∧ NumericRefinement.Safe f

def Needed (ext : Array Fir.Wasm.Import) (m : Fir.Wasm.Module) : Prop :=
  ∀ f ∈ m.functions.toList, ∀ n ∈ (ext.filterMap (·.declaration?)).toList,
    f.body.any (rcsInstructionCalls (.declaration n)) = true → Prepared f

theorem laterTemp (s : ResidentLinker.Step) (hs : s ∈ plan2Batch.toList)
    (r : ResidentCallSite.Rewrite) (hr : r ∈ (rlCallSiteRewritesForStep s).toList)
    (l : FVarId × AbiKind) (hl : l ∈ r.locals.toList) : l.1 ∈ laterTemps.toList := by
  rw [laterTemps, Array.toList_map, Array.toList_flatMap, Array.toList_flatMap]
  exact List.mem_map.mpr ⟨l, List.mem_flatMap.mpr ⟨r, List.mem_flatMap.mpr ⟨s, hs, hr⟩, hl⟩, rfl⟩

private theorem tag_disjoint : laterTemps.toList.all (fun v =>
    rrInlineGetTagObjectLocal != v && rrInlineGetTagResultLocal != v) = true := by
  decide +kernel

theorem list_mapM_mem {α β ε : Type} {fn : α → Except ε β} {xs : List α} {ys : List β}
    (ok : xs.mapM fn = .ok ys) (b : β) (hb : b ∈ ys) : ∃ a ∈ xs, fn a = .ok b := by
  induction xs generalizing ys with
  | nil => simp [pure, Except.pure] at ok; subst ys; cases hb
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, ha, ok⟩ := except_bind_eq_ok ok
    obtain ⟨rest, ht, ok⟩ := except_bind_eq_ok ok
    simp only [pure, Except.pure, Except.ok.injEq] at ok; subst ys
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, ha⟩
    obtain ⟨z, hz, he⟩ := ih ht hb
    exact ⟨z, List.mem_cons_of_mem _ hz, he⟩

theorem sites_mk (d : Std.HashMap CallTarget (List Instruction))
    (rs : Array ResidentCallSite.Rewrite) :
    rlPlanCallSiteRewrites (rlRewritePlanMk d rs) = rs := rfl

theorem source_fresh (m : Fir.Wasm.Module)
    (tag : ∀ f ∈ m.functions.toList, noTagLocals f)
    (fresh : ∀ f ∈ m.functions.toList, Fresh f)
    (guarded : ∀ f ∈ m.functions.toList, NumericRefinement.Guarded f.body)
    (plan : rlRewritePlan)
    (mapSafe : ∀ t body, (rlPlanCallRewrites plan).get? t = some body → NumericRefinement.Guarded body)
    (sites : rlPlanCallSiteRewrites plan = rlAvailableCallSiteRewrites (firstBatch m) (stubModuleOf m))
    (rew : Array Function) (mapped : m.functions.mapM (rlRewriteFunctionBatch plan) = .ok rew) :
    ∀ g ∈ rew.toList, Prepared g := by
  intro g hg
  rw [Array.mapM_eq_mapM_toList] at mapped
  cases h : m.functions.toList.mapM (rlRewriteFunctionBatch plan) with
  | error e => rw [h] at mapped; cases mapped
  | ok ys =>
    rw [h] at mapped; simp only [Functor.map, Except.map, Except.ok.injEq] at mapped; subst rew
    rw [List.toList_toArray] at hg
    obtain ⟨f, hf, he⟩ := list_mapM_mem h g hg
    have count : (firstBatch m).toList.count .getTag ≤ 1 := by
      unfold firstBatch
      cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> decide
    have empty : (stubModuleOf m).imports.filterMap (·.declaration?) = #[] := runtimeImports_filterMap_decl _
    have plain : ∀ r ∈ rlPlanCallSiteRewrites plan, r.conditionalResultRefinement? = none := by
      rw [sites, availableCallSiteRewrites_of_no_externals _ _ empty count]
      split
      · intro r hr; simp at hr; subst r; rfl
      · simp
    obtain ⟨out, reserve, _, params, _, body, locals, _⟩ :=
      reserveLocals_closed_ok (firstBatch m) (stubModuleOf m) f empty count (tag f hf)
    have ready : Fresh out := by
      intro v hv
      have fr := fresh f hf v hv
      rw [params]
      refine ⟨fr.1, ?_⟩
      rcases locals with h | ⟨_, h⟩
      · rw [h]; exact fr.2
      · have d := List.all_eq_true.mp tag_disjoint v hv
        simp only [Bool.and_eq_true, bne_iff_ne] at d
        rw [h, ← Array.any_toList, Array.toList_append, List.any_append, Array.any_toList, fr.2]
        simp [d.1, d.2]
    unfold rlRewriteFunctionBatch at he
    dsimp only at he
    rw [refineFunctionLocals_eq_self_of_no_refinement _ f plain, sites, reserve] at he
    simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure] at he
    have safe : NumericRefinement.Guarded out.body := body ▸ guarded f hf
    split at he <;> cases Except.ok.inj he
    · exact ⟨ready, .inl safe⟩
    · exact ⟨ready, .inl (safe.planned plan mapSafe)⟩


def unused (xs : List FVarId) : Bool :=
  laterTemps.toList.all fun v => !(xs.contains v)

theorem fresh_of_unused (f : Function)
    (h : unused (f.params.toList.map Prod.fst ++ f.locals.toList.map Prod.fst) = true) :
    Fresh f := by
  intro v hv
  have no := List.all_eq_true.mp h v hv
  simp [← Array.any_toList, List.any_eq_false, List.mem_map] at no ⊢
  grind

theorem wrapper_fresh (k : Nat) (op : RuntimeOp) (idx : Option Nat) (f : Function)
    (ok : rcaCacheSetFn k op idx = .ok f) : Prepared f := by
  unfold rcaCacheSetFn at ok
  obtain ⟨_, ok⟩ := except_if_throw_right ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok; subst f
    refine ⟨fresh_of_unused _ ?_, .inr rfl⟩
    simp only [List.map_cons, List.map_nil, List.append_nil]
    decide +kernel
  · cases ok

theorem persistent_fresh (descs : Array (Array AbiKind)) (f : Function)
    (ok : rcaMarkPersistentFn descs = .ok f) : Prepared f := by
  unfold rcaMarkPersistentFn at ok
  obtain ⟨_, ok⟩ := except_if_throw_left ok
  obtain ⟨aligned, _, ok⟩ := except_bind_eq_ok ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok; subst f
  refine ⟨fresh_of_unused _ ?_, .inr rfl⟩
  dsimp only
  decide +kernel

theorem rewind_fresh (i j : Nat) : Prepared (ResidentAllocator.cacheAwareRewindFunction i j) := by
  refine ⟨fresh_of_unused _ ?_, .inr rfl⟩
  unfold ResidentAllocator.cacheAwareRewindFunction
  dsimp only
  decide +kernel

theorem map_calls (n : Name) (rt : RuntimeOp → Option Name)
    (different : ∀ op, rt op ≠ some n) (xs : List Instruction) :
    (xs.map (Instruction.mapCalls id rt)).any (rcsInstructionCalls (.declaration n)) =
      xs.any (rcsInstructionCalls (.declaration n)) := by
  induction hsz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
    subst hsz; cases xs with
    | nil => rfl
    | cons i rest =>
      rw [List.map_cons, List.any_cons, List.any_cons, ih (sizeOf rest) (by simp +arith) rest rfl]
      congr 1
      cases i with
      | call t =>
        cases t with
        | declaration d => rw [Instruction.mapCalls]; rfl
        | runtime op =>
          rw [Instruction.mapCalls]
          cases h : rt op with
          | none => rfl
          | some nm =>
            have ne : nm ≠ n := by intro e; exact different op (e ▸ h)
            rw [rcsInstructionCalls, rcsInstructionCalls]
            rw [beq_false_of_ne (show CallTarget.declaration nm ≠ .declaration n by
              intro e; exact ne (CallTarget.declaration.inj e)),
              beq_false_of_ne (show CallTarget.runtime op ≠ .declaration n by simp)]
      | block l b | loop l b =>
        rw [Instruction.mapCalls, rcsInstructionCalls, rcsInstructionCalls]
        exact ih (sizeOf b) (by simp +arith) b rfl
      | ifElse t e =>
        rw [Instruction.mapCalls, rcsInstructionCalls, rcsInstructionCalls,
          ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]
      | _ => unfold Instruction.mapCalls; rfl


theorem rewind_needed (ext : Array Fir.Wasm.Import) (m out : Fir.Wasm.Module)
    (needed : Needed ext m) (idx : Nat) (ok : rcaInstallCacheAwareRewind m idx = .ok out) :
    Needed ext out := by
  unfold rcaInstallCacheAwareRewind at ok
  split at ok
  · obtain ⟨_, ok⟩ := except_if_throw_right ok
    simp only [pure, Except.pure, Except.ok.injEq] at ok; subst out
    intro f hf d hd used
    rw [Array.toList_map] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    split
    · exact rewind_fresh _ _
    · split at used
      · contradiction
      exact needed g hg d hd used
  · cases ok

theorem cache_fresh (ext : Array Fir.Wasm.Import) (m out : Fir.Wasm.Module)
    (needed : Needed ext m)
    (zero : ∀ n ∈ (ext.filterMap (·.declaration?)).toList, coreFamilyOfName n = 0)
    (ok : ResidentCache.internalizeCacheSets m false = .ok out) : Needed ext out := by
  unfold ResidentCache.internalizeCacheSets at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, ok⟩ := except_if_throw_right ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok; subst out; exact needed
  obtain ⟨_, ok⟩ := except_if_throw_left ok
  split at ok
  · cases ok
  obtain ⟨wraps, wr, ok⟩ := except_bind_eq_ok ok
  have wrappersFresh : ∀ f ∈ wraps, Prepared f := by
    intro f hf
    obtain ⟨⟨op, k⟩, _, he⟩ := list_mapM_mem wr f hf
    exact wrapper_fresh _ _ _ _ he
  have mapFresh : ∀ (ops : List RuntimeOp) (f : Function), f ∈ m.functions.toList →
      ∀ n ∈ (ext.filterMap (·.declaration?)).toList,
      let rews := ops.zipIdx.map fun p => (p.1, ResidentCache.cacheSetName p.2)
      (rcaRewriteFn rews f).body.any (rcsInstructionCalls (.declaration n)) = true → Prepared (rcaRewriteFn rews f) := by
    intro ops f hf n hn rews used
    have ne : ∀ op, ((rews.find? (·.1 == op)).map Prod.snd) ≠ some n := by
      intro op eq
      cases h : rews.find? (·.1 == op) with
      | none => rw [h] at eq; cases eq
      | some p =>
        rw [h] at eq; have e := Option.some.inj eq
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
        have h14 := coreFamilyOfName_cacheSet q.2
        have h0 := zero n hn
        dsimp only at e; rw [e] at h14; omega
    change (f.body.map (Instruction.mapCalls id (fun op => (rews.find? (·.1 == op)).map Prod.snd))).any _ = true at used
    rw [map_calls n _ ne] at used
    obtain ⟨fr, safe⟩ := needed f hf n hn used
    refine ⟨fr, ?_⟩
    rcases safe with h | h
    · exact .inl (h.map (instruction_mapCalls_isRuntimeCallMap _))
    · exact .inr h
  have resultFresh (pers : Array Function) (persFresh : ∀ f ∈ pers.toList, Prepared f) (pre : Fir.Wasm.Module) (ops : List RuntimeOp)
      (eq : pre.functions = m.functions.map (rcaRewriteFn (ops.zipIdx.map fun p =>
        (p.1, ResidentCache.cacheSetName p.2))) ++ pers ++ wraps.toArray) : Needed ext pre := by
    intro f hf d hd used
    rw [eq, Array.toList_append, Array.toList_append, Array.toList_map, List.toList_toArray] at hf
    rcases List.mem_append.mp hf with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
        exact mapFresh ops g hg d hd used
      exact persFresh f h
    exact wrappersFresh f h
  split at ok
  · obtain ⟨g, hg, ok⟩ := except_bind_eq_ok ok
    obtain ⟨pers, mp, ok⟩ := except_bind_eq_ok ok
    have persFresh : ∀ f ∈ pers.toList, Prepared f := by
      simp only [pure, Except.pure, Except.ok.injEq] at mp; subst pers
      simpa using persistent_fresh _ _ hg
    split at ok
    · obtain ⟨result, installed, ok⟩ := except_bind_eq_ok ok
      simp only [pure, Except.pure, Except.ok.injEq] at ok; subst out
      exact rewind_needed ext _ _ (resultFresh pers persFresh _ _ rfl) _ installed
    · simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok; subst out
      exact resultFresh pers persFresh _ _ rfl
  · obtain ⟨pers, mp, ok⟩ := except_bind_eq_ok ok
    have persFresh : ∀ f ∈ pers.toList, Prepared f := by
      simp [pure, Except.pure] at mp; subst pers; simp
    split at ok
    · obtain ⟨result, installed, ok⟩ := except_bind_eq_ok ok
      simp only [pure, Except.pure, Except.ok.injEq] at ok; subst out
      exact rewind_needed ext _ _ (resultFresh pers persFresh _ _ rfl) _ installed
    · simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok; subst out
      exact resultFresh pers persFresh _ _ rfl

end Plan1Witness

namespace TagCoverage

def Admissible (m : Fir.Wasm.Module) (d : Name) (sig : Signature) : Prop :=
  coreFamilyOfName d = 0 ∧ d ≠ rlRewriteProbeName ∧
  (d = name → sig = ResidentRuntime.getObjTagNatSignature ∧
    m.memory = some ResidentRuntime.residentMemory)

theorem batch_eq (m : Fir.Wasm.Module) : (Plan1Witness.firstBatch m).toList = batch m := by
  unfold Plan1Witness.firstBatch batch first last
  cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> rfl

end TagCoverage

def ProviderPlanResult (m : Fir.Wasm.Module) : Prop :=
    let extImps := m.imports.filter (·.operation?.isNone)
    let batch1 : Array ResidentLinker.Step :=
      (if m.runtimeOperations.contains .getTag then #[.getTag] else #[]) ++
      (if m.runtimeOperations.contains .isShared then #[.isShared] else #[]) ++
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters]
    ∃ m2 m2Stub : Fir.Wasm.Module,
      (∃ head tail actual : Array Function, head.size = m.functions.size ∧ m2.functions = head ++ tail ∧
        TagCoverage.Change extImps tail actual ∧
        rlApplyPersistentPlan batch1 m = .ok (TagCoverage.deliver m2 extImps head actual)) ∧
      rlApplyPersistentPlan batch1 (stubModuleOf m) = .ok m2Stub ∧
      ((∀ n ∈ m.initializers.toList, n ∈ (m.functions.map (·.name)).toList) →
        (∀ f ∈ m.functions.toList, Plan1Witness.Fresh f) →
        (∀ f ∈ m.functions.toList, NumericRefinement.Guarded f.body) → Plan1Witness.Needed extImps m2) ∧
      validateModule m2 = .ok () ∧
      CacheGlobalsBacked m2 ∧
      m2.memory = some ResidentRuntime.residentMemory ∧
      m2.imports = m2.runtimeOperations.mapIdx runtimeImport ++ extImps ∧
      ValidExtImps extImps ∧
      m2.initializers = m.initializers ∧
      m2.closureDispatch = m.closureDispatch ∧
      m2.closureDescriptors = m.closureDescriptors ∧
      m2.dataSegments = m.dataSegments ∧
      m2.functions.size ≥ m.functions.size ∧
      (∃ newFns2,
        m2.functions = m2.functions.extract 0 m.functions.size ++ newFns2 ∧
        m2Stub.functions = m2.functions.extract 0 m.functions.size ++ stubFnsOf extImps ++ newFns2) ∧
      m2.runtimeOperations = m2Stub.runtimeOperations ∧
      m2.exports = m2Stub.exports ∧
      m2.globals = m2Stub.globals ∧
      m2.initializers = m2Stub.initializers ∧
      m2.memory = m2Stub.memory ∧
      m2.dataSegments = m2Stub.dataSegments ∧
      m2.closureDispatch = m2Stub.closureDispatch ∧
      m2.closureDescriptors = m2Stub.closureDescriptors ∧
      validateModule m2Stub = .ok () ∧
      CacheGlobalsBacked m2Stub ∧
      m2Stub.imports = m2Stub.runtimeOperations.mapIdx runtimeImport ∧
      (∀ i (h1 : i < m.functions.size) (h2 : i < m2.functions.size),
        m2.functions[i].name = m.functions[i].name ∧ m2.functions[i].signature = m.functions[i].signature ∧
        ((∀ j ∈ m.functions[i].body, NoRuntimeOpInstr j) → m2.functions[i] = m.functions[i])) ∧
      (∀ i (_h1 : m.functions.size ≤ i) (h2 : i < m2.functions.size),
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

/-- The old width bounds suffice, or each first size failure on the actual
probe can be discharged by its source witness. -/
def ProviderChecks (m : Fir.Wasm.Module) : Prop :=
  CoreLinkableModule m ∨ ∃ p, FirstFailure.Sources p m ∧
    ∀ k n, FirstFailure.FirstInProbe (Plan1Witness.firstBatch m) m k n →
      Exceeds p k n → False

set_option maxHeartbeats 3200000 in
/-- Complete Plan 1 (`batch1`, all 14 core steps) lifted to any validated eligible module
carrying safe external imports `extImps`. Reuses `plan1_ok_of_checks` via
unreachable stub commutation. When initializer names come from the source functions
and the source headers leave Plan 2 temporaries free, every caller of an external
declaration still has that space after Plan 1. -/
theorem plan1_with_provider_checks
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hCache : CacheGlobalsBacked m)
    (hModName : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, imp.moduleName ≠ "fir")
    (hExtSafe : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, ∀ d, imp.declaration? = some d → TagCoverage.Admissible m d imp.signature)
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
    (checks : ProviderChecks m) :
    DescriptorBounds m ∧ ProviderPlanResult m := by
  let extImps := m.imports.filter (·.operation?.isNone)
  let batch1 := Plan1Witness.firstBatch m
  obtain ⟨hSplit, hExtValid, hExtDisj⟩ := imports_and_validExtImps_of_validate m hVal hModName
  let mStub := stubModuleOf m
  have hValStub : validateModule mStub = .ok () :=
    (validateModule_stub_iff m mStub m.functions #[] extImps
      (by simp) (by simp [mStub, stubModuleOf, extImps]) hSplit rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hExtValid (fun d hd => (hExtDisj d hd).2) (fun d hd => (hExtDisj d hd).1)).mp hVal
  have hCacheStub : CacheGlobalsBacked mStub :=
    (cacheGlobalsBacked_stub_iff m mStub m.functions #[] extImps (by simp) (by simp [mStub, stubModuleOf, extImps]) rfl).mp hCache
  have hNoExtStub : mStub.imports.filter (·.operation?.isNone) = #[] := runtimeImports_filter_none _
  have hStubZero : ∀ fn ∈ mStub.functions.toList, coreFamilyOfName fn.name = 0 := by
    intro fn hfn; simp only [mStub, stubModuleOf, Array.toList_append, List.mem_append] at hfn
    rcases hfn with hM | hS
    · exact hSrcZero fn hM
    · obtain ⟨imp, himp, d, hD, rfl⟩ := (stubFnsOf_mem_iff extImps fn).mp hS
      exact (hExtSafe imp himp d hD).1
  have hStubNoProbe : ∀ fn ∈ mStub.functions.toList, fn.name ≠ rlRewriteProbeName := by
    intro fn hfn; simp only [mStub, stubModuleOf, Array.toList_append, List.mem_append] at hfn
    rcases hfn with hM | hS
    · exact hNoProbe fn hM
    · obtain ⟨imp, himp, d, hD, rfl⟩ := (stubFnsOf_mem_iff extImps fn).mp hS
      exact (hExtSafe imp himp d hD).2.1
  have hStubNoGTLoc : ∀ fn ∈ mStub.functions.toList,
      (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
      (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false) := by
    intro fn hfn; simp only [mStub, stubModuleOf, Array.toList_append, List.mem_append] at hfn
    rcases hfn with hM | hS
    · exact hNoGTLoc fn hM
    · obtain ⟨imp, _, d, _, rfl⟩ := (stubFnsOf_mem_iff extImps fn).mp hS
      refine ⟨⟨?_, by simp [stubFnOfExt]⟩, ⟨?_, by simp [stubFnOfExt]⟩⟩ <;>
        (rw [Array.any_eq_false]; intro i hi; simp only [stubFnOfExt, Array.getElem_mapIdx]
         rw [beq_false_of_ne (by first | exact (stubParamId_not_getTag_locals i).1 | exact (stubParamId_not_getTag_locals i).2)]; decide)
  let skelSrc := m.functions.map fun f => { f with body := [] }
  let skelStubs := (stubFnsOf extImps).map fun f => { f with body := [] }
  let extNames := extImps.filterMap (·.declaration?)
  have hExtNamesFilter : ((m.imports.filterMap (·.declaration?)).filter fun name => !m.functions.any (·.name == name)) = extNames := by
    have hImpDecl : m.imports.filterMap (·.declaration?) = extNames := by
      apply Array.ext'
      rw [Array.toList_filterMap, Array.toList_filterMap, hSplit, Array.toList_append, List.filterMap_append]
      have hRtNil : (m.runtimeOperations.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro imp himp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp; simp [runtimeImport, Fir.Wasm.Import.declaration?]
      rw [hRtNil, List.nil_append]
    rw [hImpDecl, Array.filter_eq_self]
    intro d hd
    cases hA : m.functions.any (·.name == d) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        have hInFn : d ∈ (m.functions.map (·.name)).toList := by
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨m.functions[i], Array.getElem_mem_toList hi, beq_iff_eq.mp hEq⟩
        exact absurd hInFn (hExtDisj d (Array.mem_toList_iff.mpr hd)).1
  have hStubExtEmpty : ((mStub.imports.filterMap (·.declaration?)).filter fun name => !mStub.functions.any (·.name == name)) = #[] := by
    rw [Array.filter_eq_empty_iff]; intro d hd
    obtain ⟨imp, himp, hD⟩ := List.mem_filterMap.mp (Array.toList_filterMap ▸ Array.mem_toList_iff.mpr hd)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    simp [mStub, stubModuleOf, runtimeImport, Fir.Wasm.Import.declaration?] at hD
  let targetsB := m.runtimeOperations.map CallTarget.runtime
  let targetsA := targetsB ++ extNames.map CallTarget.declaration
  let probeB0 : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := targetsB.toList.zipIdx.map fun (target, index) => .block (rlRewriteProbeLabel index) [.call target] }
  let extBlocks : List Instruction :=
    (extNames.map CallTarget.declaration).toList.zipIdx targetsB.size |>.map fun (target, index) =>
      .block (rlRewriteProbeLabel index) [.call target]
  have hProbeABody : (targetsA.toList.zipIdx.map fun (target, index) => Instruction.block (rlRewriteProbeLabel index) [.call target]) =
      probeB0.body ++ extBlocks := by
    simp only [targetsA, probeB0, extBlocks, Array.toList_append, List.zipIdx_append, List.map_append,
      Array.length_toList, Nat.zero_add]
  have hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks := {
    extValid := hExtValid
    extSafe := fun i hi d he => (hExtSafe i hi d he).1
    skelSrcEmpty := fun f hf => by rw [Array.toList_map] at hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
    skelStubsEmpty := fun f hf => by rw [Array.toList_map] at hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
    skelStubsZero := fun f hf => by
      rw [Array.toList_map] at hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      obtain ⟨imp, himp, d, hD, rfl⟩ := (stubFnsOf_mem_iff extImps g).mp hg
      exact (hExtSafe imp himp d hD).1
    extBlocksNoRt := fun x hx => by
      obtain ⟨⟨target, idx⟩, hp, rfl⟩ := List.mem_map.mp hx
      have hIn : target ∈ (extNames.map CallTarget.declaration).toList := by
        obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hp
        simp only [List.getElem_zipIdx] at hEq
        have hFst : (extNames.map CallTarget.declaration).toList[k]'(by simpa using hk) = target := by
          exact congrArg Prod.fst hEq
        rw [← hFst]; exact List.getElem_mem (by simpa using hk)
      rw [Array.toList_map] at hIn
      obtain ⟨d, _, hEq⟩ := List.mem_map.mp hIn
      rw [← hEq]; simp [NoRuntimeOpInstr] }
  let pm0A : Fir.Wasm.Module := { m with functions := skelSrc.push { probeB0 with body := probeB0.body ++ extBlocks } }
  let pm0B : Fir.Wasm.Module := { mStub with functions := (skelSrc ++ skelStubs).push probeB0 }
  let hRel0 : ExtPlan1Rel extImps skelSrc skelStubs extBlocks .empty pm0A pm0B :=
    ⟨probeB0, #[], m.runtimeOperations.mapIdx runtimeImport,
      (fun imp himp => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp; exact ⟨m.runtimeOperations[i]'(by simpa using hi), by simp [runtimeImport]⟩), rfl,
      NumericRefinement.Probe.initial _, by simp only [pm0B, TagCoverage.Frame.empty, Array.push_eq_append, Array.append_empty],
      by simp only [pm0A, TagCoverage.Frame.empty, TagCoverage.Frame.actual, Array.push_eq_append, Array.append_empty],
      rfl, hSplit, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hBatchNonEmpty : batch1.isEmpty = false := by
    dsimp only [batch1,Plan1Witness.firstBatch]
    cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> decide
  have hNoProbeA : m.functions.any (·.name == rlRewriteProbeName) = false := by
    rw [Array.any_eq_false]; intro i hi; rw [beq_false_of_ne (hNoProbe _ (Array.getElem_mem_toList hi))]; decide
  have hNoProbeB : mStub.functions.any (·.name == rlRewriteProbeName) = false := by
    rw [Array.any_eq_false]; intro i hi; rw [beq_false_of_ne (hStubNoProbe _ (Array.getElem_mem_toList hi))]; decide
  have hBatchSub : ∀ s ∈ batch1.toList, s ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
      .readProjections, .allocator, .closureProjections, .closureMatches, .constructors,
      .immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters].toList := by
    intro s hs
    simp only [batch1, Plan1Witness.firstBatch, Array.toList_append, List.mem_append] at hs
    rcases hs with (h1 | h2) | h3
    · split at h1 <;> simp at h1; subst h1; decide
    · split at h2 <;> simp at h2; subst h2; decide
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)
  have hSkelB : (mStub.functions.map fun f => { f with body := [] }) = skelSrc ++ skelStubs := by
    simp only [mStub, stubModuleOf, skelSrc, skelStubs, extImps, Array.map_append]
  have ready : TagCoverage.Ready extImps skelSrc pm0B := by
    intro i hi decl
    obtain ⟨sig,mem⟩ := (hExtSafe i hi _ decl).2.2 rfl
    refine ⟨sig,mem,?_⟩
    intro f hf eq
    simp only [skelSrc,Array.toList_map] at hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    refine (hExtDisj TagCoverage.name ?_).1 ?_
    · rw [Array.toList_filterMap]; exact List.mem_filterMap.mpr ⟨i,hi,decl⟩
    · rw [Array.toList_map]; exact List.mem_map.mpr ⟨g,hg,eq⟩
  have batchEq : batch1.toList = TagCoverage.batch m := TagCoverage.batch_eq m
  have stubChecks : FirstPlanChecks mStub := by
    rcases checks with core | ⟨p,src,no⟩
    · exact fun _ _ _ _ _ _ _ _ => .inl core
    refine FirstFailure.stubChecks (p := p) (m := mStub) hCtx hRel0 rfl ready ?_ ?_ ?_ ?_
    · change ∀ s ∈ TagCoverage.batch m, s ∈ TagCoverage.allSteps
      rw [← batchEq]
      exact hBatchSub
    · unfold runtimeSkeleton
      rw [hSkelB]
      rfl
    · exact ⟨src.ops,src.dispatch,src.descriptors,src.captures⟩
    · change FirstFailure.NoEarlyFailure p (TagCoverage.batch m) pm0A
      intro k n fail exc
      refine no k n ?_ exc
      refine ⟨hBatchNonEmpty,hNoProbeA,?_⟩
      change FirstFailure.FirstInBatch batch1.toList (FirstFailure.probeInput m) k n
      rw [batchEq]
      have probeEq : FirstFailure.probeInput m = pm0A := by
        unfold FirstFailure.probeInput
        rw [hExtNamesFilter]
        dsimp only
        rw [hProbeABody]
      rw [probeEq]
      exact fail
  obtain ⟨bounds,m2Stub, hPlan1Stub, hM2SVal, hM2SCache, hM2SMem, hM2SImps, hM2SInits, hM2SCD, hM2SCDesc, hM2SDS,
      hM2SSz, hM2SPref, hM2SNewFam, hM2SExpSub, hM2SAllocExp, hM2SFamFns, hM2SFamExps, hM2SRtSpec, hM2SRtNd,
      frontPos, hFrontLtS, hFrontGlobS, hAllocInS, hOnceInS, hDecInS⟩ :=
    plan1_ok_of_checks mStub hValStub hCacheStub hNoExtStub hStubZero hStubNoProbe hExpNoMem hMem hStubNoGTLoc eligible stubChecks
  refine ⟨bounds,?_⟩
  unfold ProviderPlanResult
  dsimp only
  -- Unfold `hPlan1Stub` to extract `pm14B` and `planB`
  have hPlan1StubOrig : rlApplyPersistentPlan batch1 mStub = .ok m2Stub := hPlan1Stub
  have hPlan1Stub' : rlApplyPersistentPlan batch1 mStub = .ok m2Stub := hPlan1Stub
  unfold rlApplyPersistentPlan at hPlan1Stub'
  have hTargetsBStub : mStub.runtimeOperations.map CallTarget.runtime = targetsB := rfl
  simp only [hBatchNonEmpty, Bool.false_eq_true, ↓reduceIte, hNoProbeB, hStubExtEmpty,
    Array.map_empty, Array.append_empty, hSkelB, hTargetsBStub, Bind.bind, Except.bind, pure, Except.pure] at hPlan1Stub'
  cases hStepsB : rlApplySteps false batch1.toList pm0B with
  | error e => rw [hStepsB] at hPlan1Stub'; cases hPlan1Stub'
  | ok pm14B =>
      rw [hStepsB] at hPlan1Stub'; dsimp only at hPlan1Stub'
      have hPlan1Stub := hPlan1Stub'
      obtain ⟨pm14A, hStepsA, ⟨hRel14⟩, hExpOrig14⟩ :=
        TagCoverage.batch_runs (c := pm14B) m hCtx hRel0 rfl ready (by rw [← batchEq]; exact hBatchSub)
          (by rw [← batchEq]; exact hStepsB)
      rw [← batchEq] at hStepsA
      have hPrefixLeB : (skelSrc ++ skelStubs).size + 1 ≤ pm14B.functions.size := by
        rw [hRel14.fnsB]; simp; omega
      have hPrefixLeA : skelSrc.size + 1 ≤ pm14A.functions.size := by
        rw [hRel14.fnsA]; simp
      simp only [hPrefixLeB, ↓reduceIte] at hPlan1Stub
      -- Extract the shape check, probe check, callRewrites, callSiteRewrites, and rewriteFunctionBatch from `hPlan1Stub`
      have hForInRange : ∀ {ε : Type} (n : Nat) (step : Nat → PUnit → Except ε (ForInStep PUnit)),
          (∀ i, i < n → step i PUnit.unit = .ok (.yield PUnit.unit)) →
          forIn [:n] PUnit.unit step = .ok PUnit.unit := by
        intro ε n step hStep
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        have go : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) → forIn xs PUnit.unit step = .ok PUnit.unit := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hxs; simp only [List.forIn_cons, hStep a (hxs a List.mem_cons_self), Bind.bind, Except.bind]
              exact ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        exact go (List.range' 0 ((n - 0 + 1 - 1) / 1) 1) fun i hi => by rw [List.mem_range'] at hi; omega
      have hLoopSkelB : forIn (m := Except Source.CompileError) [:((skelSrc ++ skelStubs).size)] PUnit.unit (fun index _ => do
          let before : Function := (skelSrc ++ skelStubs)[index]!
          let after : Function := pm14B.functions[index]!
          unless before.name == after.name && before.params == after.params &&
              before.results == after.results && before.locals == after.locals && after.body.isEmpty do
            throw (Source.CompileError.manifest s!"resident plan {repr batch1} changed a function declaration shape")
          pure (ForInStep.yield PUnit.unit)) = Except.ok PUnit.unit := by
        apply hForInRange; intro k hk
        have hk' : k < skelSrc.size + skelStubs.size := by simpa only [Array.size_append] using hk
        have hK2 : k < pm14B.functions.size := by rw [hRel14.fnsB]; simp; omega
        have hAt : pm14B.functions[k]! = (skelSrc ++ skelStubs)[k]! := by
          rw [getElem!_pos pm14B.functions k hK2, getElem!_pos (skelSrc ++ skelStubs) k hk]
          have hEqEl : pm14B.functions[k]'hK2 = (skelSrc ++ skelStubs ++ #[hRel14.probeB] ++ hRel14.newFns)[k]'(by simp; omega) :=
            Option.some.inj (by rw [← Array.getElem?_eq_getElem hK2, hRel14.fnsB, Array.getElem?_eq_getElem (by simp; omega)])
          rw [hEqEl, Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega)]
        have hBodyE : ((skelSrc ++ skelStubs)[k]!).body.isEmpty = true := by
          rw [getElem!_pos (skelSrc ++ skelStubs) k hk]
          have hMem : (skelSrc ++ skelStubs)[k] ∈ (skelSrc ++ skelStubs).toList := Array.getElem_mem_toList hk
          rw [Array.toList_append, List.mem_append] at hMem
          rcases hMem with hS | hSt
          · rw [hCtx.skelSrcEmpty _ hS]; rfl
          · rw [hCtx.skelStubsEmpty _ hSt]; rfl
        simp only [hAt, hBodyE, beq_self_eq_true, Bool.and_self, ↓reduceIte, pure, Except.pure]
      have hLoopSkelA : forIn (m := Except Source.CompileError) [:skelSrc.size] PUnit.unit (fun index _ => do
          let before : Function := skelSrc[index]!
          let after : Function := pm14A.functions[index]!
          unless before.name == after.name && before.params == after.params &&
              before.results == after.results && before.locals == after.locals && after.body.isEmpty do
            throw (Source.CompileError.manifest s!"resident plan {repr batch1} changed a function declaration shape")
          pure (ForInStep.yield PUnit.unit)) = Except.ok PUnit.unit := by
        apply hForInRange; intro k hk
        have hK2 : k < pm14A.functions.size := by rw [hRel14.fnsA]; simp; omega
        have hAt : pm14A.functions[k]! = skelSrc[k]! := by
          rw [getElem!_pos pm14A.functions k hK2, getElem!_pos skelSrc k hk]
          have hEqEl : pm14A.functions[k]'hK2 = (skelSrc ++ #[{ hRel14.probeB with body := hRel14.probeB.body ++ extBlocks }] ++ hRel14.actual)[k]'(by simp; omega) :=
            Option.some.inj (by rw [← Array.getElem?_eq_getElem hK2, hRel14.fnsA, Array.getElem?_eq_getElem (by simp; omega)])
          rw [hEqEl, Array.getElem_append_left (by simp; omega), Array.getElem_append_left hk]
        have hBodyE : (skelSrc[k]!).body.isEmpty = true := by
          rw [getElem!_pos skelSrc k hk, hCtx.skelSrcEmpty _ (Array.getElem_mem_toList hk)]; rfl
        simp only [hAt, hBodyE, beq_self_eq_true, Bool.and_self, ↓reduceIte, pure, Except.pure]
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hLoopSkelB hLoopSkelA
      rw [hLoopSkelB] at hPlan1Stub; dsimp only at hPlan1Stub
      have hProbeAtB : pm14B.functions[(skelSrc ++ skelStubs).size]! = hRel14.probeB := by
        have hLt : (skelSrc ++ skelStubs).size < pm14B.functions.size := by rw [hRel14.fnsB]; simp; omega
        rw [getElem!_pos pm14B.functions _ hLt]
        have hEqEl : pm14B.functions[(skelSrc ++ skelStubs).size]'hLt =
            (skelSrc ++ skelStubs ++ #[hRel14.probeB] ++ hRel14.newFns)[(skelSrc ++ skelStubs).size]'(by simp; omega) :=
          Option.some.inj (by rw [← Array.getElem?_eq_getElem hLt, hRel14.fnsB, Array.getElem?_eq_getElem (by simp; omega)])
        rw [hEqEl, Array.getElem_append_left (by simp), Array.getElem_append_right (Nat.le_refl _)]; simp
      have hProbeAtA : pm14A.functions[skelSrc.size]! = { hRel14.probeB with body := hRel14.probeB.body ++ extBlocks } := by
        have hLt : skelSrc.size < pm14A.functions.size := by rw [hRel14.fnsA]; simp; omega
        rw [getElem!_pos pm14A.functions _ hLt]
        have hEqEl : pm14A.functions[skelSrc.size]'hLt =
            (skelSrc ++ #[{ hRel14.probeB with body := hRel14.probeB.body ++ extBlocks }] ++ hRel14.actual)[skelSrc.size]'(by simp; omega) :=
          Option.some.inj (by rw [← Array.getElem?_eq_getElem hLt, hRel14.fnsA, Array.getElem?_eq_getElem (by simp; omega)])
        rw [hEqEl, Array.getElem_append_left (by simp), Array.getElem_append_right (Nat.le_refl _)]; simp
      rw [hProbeAtB] at hPlan1Stub
      by_cases hProbeShapeB : (hRel14.probeB.name == rlRewriteProbeName &&
          hRel14.probeB.body.length == targetsB.size) = true
      · simp only [hProbeShapeB, ↓reduceIte] at hPlan1Stub
        have hLenB : hRel14.probeB.body.length = targetsB.size := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hProbeShapeB).2
        have hProbeShapeA : (({ hRel14.probeB with body := hRel14.probeB.body ++ extBlocks } : Function).name == rlRewriteProbeName &&
            (hRel14.probeB.body ++ extBlocks).length == targetsA.size) = true := by
          simp only [hRel14.probeName, beq_self_eq_true, Bool.true_and, beq_iff_eq, List.length_append, hLenB]
          simp [targetsA, extBlocks]
        -- Compare the `callRewrites` loop on `targetsA` vs `targetsB`: the `extBlocks` tail is unchanged!
        let crLoopStep : ((CallTarget × Instruction) × Nat) → Std.HashMap CallTarget (List Instruction) →
            Except Source.CompileError (ForInStep (Std.HashMap CallTarget (List Instruction))) :=
          fun entry callRewrites => do
            let .block label body := entry.1.2 |
              throw (.manifest s!"resident plan {repr batch1} removed a rewrite probe boundary")
            unless label == rlRewriteProbeLabel entry.2 do
              throw (.manifest s!"resident plan {repr batch1} changed a rewrite probe label")
            let unchanged := match body with | [.call callee] => callee == entry.1.1 | _ => false
            if unchanged then pure (.yield callRewrites)
            else pure (.yield (callRewrites.insert entry.1.1 body))
        split at hPlan1Stub
        · cases hPlan1Stub
        ·
            rename_i callRewrites hCRB0
            have hStepCongr : ∀ (entry : (CallTarget × Instruction) × Nat) (acc : Std.HashMap CallTarget (List Instruction)),
                (match entry.1.2 with
                  | Instruction.block label body =>
                    if (label == rlRewriteProbeLabel entry.2) = true then
                      if (match body with | [.call callee] => callee == entry.1.1 | _ => false) = true then
                        Except.ok (ForInStep.yield acc)
                      else Except.ok (ForInStep.yield (acc.insert entry.1.1 body))
                    else
                      match (throw (Source.CompileError.manifest s!"resident plan {repr batch1} changed a rewrite probe label") : Except Source.CompileError Unit) with
                      | Except.error err => Except.error err
                      | Except.ok _ =>
                          if (match body with | [.call callee] => callee == entry.1.1 | _ => false) = true then
                            Except.ok (ForInStep.yield acc)
                          else Except.ok (ForInStep.yield (acc.insert entry.1.1 body))
                  | _ =>
                    match (throw (Source.CompileError.manifest s!"resident plan {repr batch1} removed a rewrite probe boundary") : Except Source.CompileError Unit) with
                    | Except.error err => Except.error err
                    | Except.ok _ => Except.ok (ForInStep.yield acc)) = crLoopStep entry acc := by
              intro ⟨⟨tgt, instr⟩, idx⟩ acc
              cases instr with
              | block label body =>
                  dsimp only [crLoopStep]
                  by_cases hL : (label == rlRewriteProbeLabel idx) = true
                  · simp only [hL, ↓reduceIte, pure, Except.pure]
                  · simp only [hL, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
              | _ => simp only [crLoopStep, throw, throwThe, MonadExceptOf.throw]
            have hCRB : ForIn.forIn (m := Except Source.CompileError)
                ((targetsB.zip hRel14.probeB.body.toArray).zipIdx) (∅ : Std.HashMap CallTarget (List Instruction)) crLoopStep =
                .ok callRewrites :=
              (array_forIn_congr_except fun e _ s => (hStepCongr e s).symm).trans hCRB0
            have mapSafe := hRel14.probeSafe.record (targets := targetsB) batch1 hCRB
            have hZipSplit : ((targetsA.zip (hRel14.probeB.body ++ extBlocks).toArray).zipIdx).toList =
                ((targetsB.zip hRel14.probeB.body.toArray).zipIdx).toList ++
                (((extNames.map CallTarget.declaration).zip extBlocks.toArray).toList.zipIdx targetsB.size) := by
              have hLen1 : targetsB.size = hRel14.probeB.body.toArray.size := by simp [hLenB]
              have hLen2 : (extNames.map CallTarget.declaration).size = extBlocks.toArray.size := by simp [extBlocks]
              apply List.ext_getElem
              · simp [targetsA, extBlocks, hLenB]
              · intro i h1 h2
                have hi : i < targetsB.size + extNames.size := by simp [targetsA, extBlocks, hLenB] at h1; omega
                by_cases hLt : i < targetsB.size
                · rw [List.getElem_append_left (by simp [hLenB, hLt])]
                  simp [targetsA, hLt, hLenB]
                · rw [List.getElem_append_right (by simp [hLenB]; omega)]
                  have hGe : targetsB.size ≤ i := Nat.le_of_not_lt hLt
                  have hi2 : i - targetsB.size < extNames.size := by omega
                  simp [targetsA, hGe, hLenB, extBlocks]
            have hCRA : ForIn.forIn (m := Except Source.CompileError)
                ((targetsA.zip (hRel14.probeB.body ++ extBlocks).toArray).zipIdx) (∅ : Std.HashMap CallTarget (List Instruction)) crLoopStep =
                .ok callRewrites := by
              have hListAppend : ∀ {ε α β : Type} (xs ys : List α) (init : β) (f : α → β → Except ε (ForInStep β)) (mid : β),
                  (∀ a s b, f a s ≠ .ok (.done b)) →
                  ForIn.forIn (m := Except ε) xs init f = .ok mid →
                  ForIn.forIn (m := Except ε) (xs ++ ys) init f =
                    ForIn.forIn (m := Except ε) ys mid f := by
                intro ε α β xs ys; induction xs with
                | nil => intro init f mid _ h; simp only [List.nil_append, List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h ⊢; subst h; rfl
                | cons a tl ih =>
                    intro init f mid hND h; rw [List.cons_append, List.forIn_cons]; rw [List.forIn_cons] at h
                    cases hF : f a init with
                    | error _ => rw [hF] at h; cases h
                    | ok st =>
                        rw [hF] at h; cases st with
                        | done b => exact absurd hF (hND a init b)
                        | yield b => simp only [Bind.bind, Except.bind] at h ⊢; exact ih b f mid hND h
              rw [← Array.forIn_toList, hZipSplit, hListAppend _ _ _ _ callRewrites (fun ⟨⟨tgt, instr⟩, idx⟩ acc b h => by
                dsimp only [crLoopStep] at h
                cases instr with
                | block label body =>
                    by_cases hL : (label == rlRewriteProbeLabel idx) = true
                    · simp only [hL, ↓reduceIte, pure, Except.pure] at h
                      cases hU : (match body with | [.call callee] => callee == tgt | _ => false) with
                      | true => rw [hU] at h; simp only [↓reduceIte] at h; cases h
                      | false => rw [hU] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
                    · simp only [hL, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
                      cases h
                | _ => simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h) (by rw [Array.forIn_toList]; exact hCRB)]
              have go : ∀ (k : Nat) (acc : Std.HashMap CallTarget (List Instruction)) (xs : List Name),
                  ForIn.forIn (m := Except Source.CompileError)
                    (((xs.map CallTarget.declaration).zip
                      ((xs.map CallTarget.declaration).zipIdx k |>.map fun p => Instruction.block (rlRewriteProbeLabel p.2) [.call p.1])).zipIdx k)
                    acc crLoopStep = .ok acc := by
                intro k acc xs; induction xs generalizing k with
                | nil => rfl
                | cons d tl ih =>
                    simp only [List.map_cons, List.zipIdx_cons, List.zip_cons_cons, List.forIn_cons]
                    simp only [crLoopStep, beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
                    exact ih (k + 1)
              have hTailEq : (((extNames.map CallTarget.declaration).zip extBlocks.toArray).toList.zipIdx targetsB.size) =
                  (((extNames.toList.map CallTarget.declaration).zip
                    ((extNames.toList.map CallTarget.declaration).zipIdx targetsB.size |>.map fun p => Instruction.block (rlRewriteProbeLabel p.2) [.call p.1])).zipIdx targetsB.size) := by
                simp only [extBlocks, Array.toList_zip, Array.toList_map]
              rw [hTailEq]
              exact go targetsB.size callRewrites extNames.toList
            -- Compare `availableCallSiteRewrites` and `validateRewrites`: ONLY `.getTag` (runtime op)!
            have hCSAllRt : ∀ r ∈ (batch1.flatMap rlCallSiteRewritesForStep).toList, ∃ op, r.target = .runtime op := by
              intro r hr
              rw [Array.toList_flatMap, List.mem_flatMap] at hr
              obtain ⟨s, hs, hIn⟩ := hr
              have hS := hBatchSub s hs
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
              rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp only [rlCallSiteRewritesForStep, rlCallSitePolicyForStep, ResidentRuntime.callSiteRewrites,
                  List.toList_toArray, List.mem_singleton] at hIn
                rw [hIn]; exact ⟨.getTag, rfl⟩
              all_goals (simp [rlCallSiteRewritesForStep, rlCallSitePolicyForStep] at hIn)
            have hAvailEq : rlAvailableCallSiteRewrites batch1 m = rlAvailableCallSiteRewrites batch1 mStub := by
              unfold rlAvailableCallSiteRewrites
              apply Array.ext'
              rw [Array.toList_filter, Array.toList_filter]
              apply List.filter_congr
              intro r hr
              obtain ⟨op, hOp⟩ := hCSAllRt r hr
              simp [hOp, mStub, stubModuleOf]
            have hValCSEq : ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites batch1 m) m =
                ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites batch1 mStub) mStub := by
              rw [hAvailEq]
              unfold ResidentCallSite.validateRewrites
              have hSigEq : ∀ t, m.callSignature? t = mStub.callSignature? t := by
                have hFactsM : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
                have hFnNdM := firstDuplicateIndexed?_none_nodup _ hFactsM.fnNamesNodup
                have ⟨hFnNdS, hIdxEq⟩ := checkIndex_eq_of_stub_swap m mStub m.functions #[] extImps
                  (by simp) (by simp [mStub, stubModuleOf, extImps]) hSplit rfl rfl hExtValid hFnNdM (fun d hd => (hExtDisj d hd).1)
                have ⟨_, _, hEqM⟩ := checkIndex_eq_of_rt_and_ext m extImps hSplit hExtValid.allOpNone hExtValid.declsNodup hFnNdM (fun d hd => (hExtDisj d hd).1)
                have ⟨_, _, hEqS⟩ := checkIndex_eq_of_runtimeImports mStub rfl hFnNdS
                intro t; rw [← hEqM, hEqS, hIdxEq]
              have hCSigFun : m.callSignature? = mStub.callSignature? := funext hSigEq
              rw [hCSigFun]
            cases hVCS : ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites batch1 mStub) mStub with
            | error e => rw [hVCS] at hPlan1Stub; simp [Except.mapError] at hPlan1Stub
            | ok u =>
                rw [hVCS] at hPlan1Stub
                simp only [Except.mapError] at hPlan1Stub
                let plan : rlRewritePlan := rlRewritePlanMk callRewrites (rlAvailableCallSiteRewrites batch1 mStub)
                have hMapMApp : mStub.functions.mapM (rlRewriteFunctionBatch plan) =
                    (m.functions.mapM (rlRewriteFunctionBatch plan) >>= fun a =>
                     (stubFnsOf extImps).mapM (rlRewriteFunctionBatch plan) >>= fun b =>
                     pure (a ++ b)) := by
                  simp only [mStub, stubModuleOf, extImps]
                  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList,
                    Array.toList_append, List.mapM_append]
                  cases m.functions.toList.mapM (rlRewriteFunctionBatch plan) with
                  | error _ => rfl
                  | ok xs =>
                      cases (stubFnsOf extImps).toList.mapM (rlRewriteFunctionBatch plan) with
                      | error _ => rfl
                      | ok ys => simp [Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
                rw [hMapMApp] at hPlan1Stub
                cases hRewSrc : m.functions.mapM (rlRewriteFunctionBatch plan) with
                | error e => rw [hRewSrc] at hPlan1Stub; cases hPlan1Stub
                | ok rewSrc =>
                    rw [hRewSrc] at hPlan1Stub
                    -- On `stubFnsOf extImps`, `rlRewriteFunctionBatch plan` is the exact identity!
                    have hStubRewId : (stubFnsOf extImps).mapM (rlRewriteFunctionBatch plan) = .ok (stubFnsOf extImps) := by
                      have hEach : ∀ f ∈ (stubFnsOf extImps).toList, rlRewriteFunctionBatch plan f = .ok f := by
                        intro f hf
                        obtain ⟨imp, _, d, _, rfl⟩ := (stubFnsOf_mem_iff extImps f).mp hf
                        unfold rlRewriteFunctionBatch
                        have hNoRef : ResidentCallSite.refineFunctionLocals (rlAvailableCallSiteRewrites batch1 mStub) (stubFnOfExt imp d) = stubFnOfExt imp d :=
                          refineFunctionLocals_eq_self_of_no_refinement _ _ (fun r hr => by
                            have hIn := (Array.mem_filter.mp hr).1
                            have hInL : r ∈ (batch1.flatMap rlCallSiteRewritesForStep).toList := Array.mem_toList_iff.mpr hIn
                            rw [Array.toList_flatMap, List.mem_flatMap] at hInL
                            obtain ⟨s, hs, hSx⟩ := hInL
                            exact batch1_callSiteRewrites_no_refinement s (hBatchSub s hs) r hSx)
                        have hNoCall : ResidentCallSite.reserveLocals (rlAvailableCallSiteRewrites batch1 mStub) (stubFnOfExt imp d) = .ok (stubFnOfExt imp d) :=
                          rcsReserveLocals_id_of_no_call _ _ (fun r _ => by simp [stubFnOfExt, rcsInstructionCalls])
                        dsimp only [plan, rlRewritePlanMk]
                        rw [hNoRef, hNoCall]
                        simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
                        split
                        · rfl
                        · simp [stubFnOfExt, rlRewriteInstructionsBatch, rlRewriteInstructionBatch]
                      rw [Array.mapM_eq_mapM_toList]
                      have go : ∀ (ls : List Function), (∀ f ∈ ls, rlRewriteFunctionBatch plan f = .ok f) →
                          ls.mapM (rlRewriteFunctionBatch plan) = .ok ls := by
                        intro ls; induction ls with
                        | nil => intro _; rfl
                        | cons a tl ih =>
                            intro h; rw [List.mapM_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl
                      rw [go _ hEach]; simp [Functor.map, Except.map]
                    rw [hStubRewId] at hPlan1Stub
                    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hPlan1Stub
                    -- Extract `newFns` cleanly from both `pm14A` and `pm14B`!
                    have hExtB : pm14B.functions.extract ((skelSrc ++ skelStubs).size + 1) pm14B.functions.size = hRel14.newFns := by
                      rw [hRel14.fnsB]
                      have hSz : (skelSrc ++ skelStubs).size + 1 = (skelSrc ++ skelStubs ++ #[hRel14.probeB]).size := by
                        simp only [Array.size_append, List.size_toArray, List.length_singleton]
                      rw [hSz]
                      exact array_extract_append_right (skelSrc ++ skelStubs ++ #[hRel14.probeB]) hRel14.newFns
                    have hExtA : pm14A.functions.extract (skelSrc.size + 1) pm14A.functions.size = hRel14.actual := by
                      rw [hRel14.fnsA]
                      have hSz : skelSrc.size + 1 = (skelSrc ++ #[{ hRel14.probeB with body := hRel14.probeB.body ++ extBlocks }]).size := by
                        simp only [Array.size_append, List.size_toArray, List.length_singleton]
                      rw [hSz]
                      exact array_extract_append_right (skelSrc ++ #[{ hRel14.probeB with body := hRel14.probeB.body ++ extBlocks }]) hRel14.actual
                    have hImpExtA := hRel14.impsA
                    have hImpExtB := hRel14.impsB
                    unfold Provider.externals at hImpExtA hImpExtB
                    have hCol2Eq : collectRuntimeOps (rewSrc ++ hRel14.newFns) =
                        collectRuntimeOps (rewSrc ++ stubFnsOf extImps ++ hRel14.newFns) :=
                      (collectRuntimeOps_stub_swap rewSrc hRel14.newFns extImps).symm
                    let m2 : Fir.Wasm.Module := {
                      pm14A with
                      functions := rewSrc ++ hRel14.newFns
                      imports := (collectRuntimeOps (rewSrc ++ hRel14.newFns)).mapIdx runtimeImport ++ extImps
                      runtimeOperations := collectRuntimeOps (rewSrc ++ hRel14.newFns) }
                    have hPlan1A : rlApplyPersistentPlan batch1 m =
                        .ok (TagCoverage.deliver m2 extImps rewSrc hRel14.actual) := by
                      unfold rlApplyPersistentPlan
                      simp only [hBatchNonEmpty, Bool.false_eq_true, ↓reduceIte, hNoProbeA, hExtNamesFilter,
                        Bind.bind, Except.bind, pure, Except.pure]
                      have hProbeEqA : ({
                          name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
                          body := targetsA.toList.zipIdx.map fun (p : CallTarget × Nat) => .block (rlRewriteProbeLabel p.2) [.call p.1] } : Function) =
                          { probeB0 with body := probeB0.body ++ extBlocks } := by
                        simp [probeB0, hProbeABody]
                      have hStep0 : rlApplySteps false batch1.toList { m with functions := skelSrc.push {
                          name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
                          body := targetsA.toList.zipIdx.map fun (p : CallTarget × Nat) => .block (rlRewriteProbeLabel p.2) [.call p.1] } } = .ok pm14A := by
                        rw [hProbeEqA]; exact hStepsA
                      rw [hStep0]; dsimp only
                      have hPrefixLeA' : (m.functions.map fun f => { f with body := [] }).size + 1 ≤ pm14A.functions.size := hPrefixLeA
                      simp only [hPrefixLeA', ↓reduceIte]
                      rw [hLoopSkelA]; dsimp only
                      have hProbeAtA' : pm14A.functions[(m.functions.map fun f => { f with body := [] }).size]! =
                          { hRel14.probeB with body := hRel14.probeB.body ++ extBlocks } := hProbeAtA
                      have hProbeShapeA' : (({ hRel14.probeB with body := hRel14.probeB.body ++ extBlocks } : Function).name == rlRewriteProbeName &&
                          (hRel14.probeB.body ++ extBlocks).length == (m.runtimeOperations.map CallTarget.runtime ++ extNames.map CallTarget.declaration).size) = true := hProbeShapeA
                      rw [hProbeAtA']; simp only [hProbeShapeA', ↓reduceIte]
                      rw [array_forIn_congr_except (g := crLoopStep) (fun ⟨⟨tgt, instr⟩, idx⟩ _ acc => by
                        cases instr with
                        | block label body =>
                            unfold crLoopStep
                            by_cases hL : (label == rlRewriteProbeLabel idx) = true
                            · simp only [hL, ↓reduceIte, pure, Except.pure]
                              cases body with
                              | nil => rfl
                              | cons i1 rest =>
                                  cases i1 with
                                  | call callee =>
                                      cases rest with
                                      | nil => by_cases hEqC : (callee == tgt) = true <;> simp [hEqC]
                                      | cons _ _ => rfl
                                  | _ => rfl
                            · simp only [hL, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
                        | _ => simp only [crLoopStep, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind])]
                      have hCRA' : ForIn.forIn ((m.runtimeOperations.map CallTarget.runtime ++ extNames.map CallTarget.declaration).zip
                          (hRel14.probeB.body ++ extBlocks).toArray).zipIdx (∅ : Std.HashMap CallTarget (List Instruction)) crLoopStep = .ok callRewrites := hCRA
                      rw [hCRA']; dsimp only
                      rw [hValCSEq, hVCS]; simp only [Except.mapError]
                      rw [hAvailEq, hExtA, hRewSrc]; dsimp only
                      rw [hImpExtA, hRel14.change.collected rewSrc]
                      rfl
                    -- Now relate `m2` and `m2Stub`!
                    have hM2StubEq : m2Stub = {
                        pm14B with
                        functions := rewSrc ++ stubFnsOf extImps ++ hRel14.newFns
                        imports := (collectRuntimeOps (rewSrc ++ stubFnsOf extImps ++ hRel14.newFns)).mapIdx runtimeImport
                        runtimeOperations := collectRuntimeOps (rewSrc ++ stubFnsOf extImps ++ hRel14.newFns) } := by
                      rw [← hPlan1Stub, hExtB, hImpExtB, Array.append_empty]
                    have hRewSrcSz : rewSrc.size = m.functions.size := by
                      have hMapL : ∀ (ls : List Function) (out : List Function),
                          ls.mapM (rlRewriteFunctionBatch plan) = .ok out → out.length = ls.length := by
                        intro ls; induction ls with
                        | nil => intro out h; simp [pure, Except.pure] at h; subst h; rfl
                        | cons a tl ih =>
                            intro out h; rw [List.mapM_cons] at h
                            cases hA : rlRewriteFunctionBatch plan a with
                            | error _ => rw [hA] at h; cases h
                            | ok b =>
                                rw [hA] at h
                                cases hT : tl.mapM (rlRewriteFunctionBatch plan) with
                                | error _ => rw [hT] at h; cases h
                                | ok bs => rw [hT] at h; simp [Bind.bind, Except.bind, pure, Except.pure] at h; subst h; simp [ih bs hT]
                      rw [Array.mapM_eq_mapM_toList] at hRewSrc
                      cases hL' : m.functions.toList.mapM (rlRewriteFunctionBatch plan) with
                      | error _ => rw [hL'] at hRewSrc; cases hRewSrc
                      | ok bs =>
                          rw [hL'] at hRewSrc; simp [Functor.map, Except.map] at hRewSrc; subst hRewSrc
                          simpa using hMapL m.functions.toList bs hL'
                    have hM2FnsA : m2.functions = rewSrc ++ hRel14.newFns := rfl
                    have hM2FnsB : m2Stub.functions = rewSrc ++ stubFnsOf extImps ++ hRel14.newFns := by rw [hM2StubEq]
                    have hM2RtEq : m2.runtimeOperations = m2Stub.runtimeOperations := by
                      rw [hM2StubEq]; exact hCol2Eq
                    have hM2ExpEq : m2.exports = m2Stub.exports := by rw [hM2StubEq]; exact hRel14.expEq
                    have hM2InitEq : m2.initializers = m2Stub.initializers := by rw [hM2StubEq]; exact hRel14.initEq
                    have hM2GlobEq : m2.globals = m2Stub.globals := by rw [hM2StubEq]; exact hRel14.globEq
                    have hM2MemEq : m2.memory = m2Stub.memory := by rw [hM2StubEq]; exact hRel14.memEq
                    have hM2DataEq : m2.dataSegments = m2Stub.dataSegments := by rw [hM2StubEq]; exact hRel14.dataEq
                    have hM2CDEq : m2.closureDispatch = m2Stub.closureDispatch := by rw [hM2StubEq]; exact hRel14.cdEq
                    have hM2CDescEq : m2.closureDescriptors = m2Stub.closureDescriptors := by rw [hM2StubEq]; exact hRel14.cdescEq
                    have hM2StubFnNd : (m2Stub.functions.map (·.name)).toList.Nodup :=
                      firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff m2Stub).mp (ecValidateModuleParts hM2SVal).1).fnNamesNodup
                    have hDisjM2 : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ (m2.functions.map (·.name)).toList := by
                      intro d hd hIn
                      rw [hM2FnsB, Array.map_append, Array.map_append, Array.toList_append, Array.toList_append,
                        List.nodup_append, List.nodup_append] at hM2StubFnNd
                      rw [hM2FnsA, Array.map_append, Array.toList_append, List.mem_append] at hIn
                      have hInStub : d ∈ ((stubFnsOf extImps).map (·.name)).toList := by rw [stubFnsOf_names]; exact hd
                      rcases hIn with hP | hT
                      · exact hM2StubFnNd.1.2.2 d hP d hInStub rfl
                      · exact hM2StubFnNd.2.2 d (List.mem_append.mpr (Or.inr hInStub)) d hT rfl
                    have hExtDisjExp2 : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ m2.exports.toList := by
                      intro d hd hIn
                      have hExpEqM2 : d ∈ m2Stub.exports.toList := hM2ExpEq ▸ hIn
                      -- Any export in `m2Stub` either came from `m.exports` or has `coreFamilyOfName ≥ 1`?
                      -- Wait: even simpler! In `m2Stub`, `exportsInFns` says `d ∈ m2Stub.functions`,
                      -- and if `d ∈ m.exports` that contradicts `hExtDisj`! What if `Plan1` added an export?
                      -- Every export added by Plan 1 has `1 ≤ coreFamilyOfName e` (actually wait: `hM2SExpSub` doesn't say
                      -- only family ≥ 1 was added, wait — `m2Stub.exports` is built from `mStub.exports` by Plan 1!).
                      -- WAIT: `d` is a stub name in `m2Stub`, so `d` has `coreFamilyOfName d = 0`!
                      -- Could Plan 1 have added a `coreFamilyOfName = 0` export? NO! Only family 1..13 helpers are exported!
                      -- Let's check: does `hExtDisjExp2` follow directly because `m2.exports = m2Stub.exports`,
                      -- and `m2Stub.exports` only contains `m.exports` plus Plan 1 helper names (none of which can be `d` since `d ∉ m.exports` and `d ∉ newFns2`)?!
                      -- Actually `d` is in `m2Stub.functions` (as a stub!), so `m2Stub` alone DOES have `d ∈ m2Stub.functions`!
                      -- So we just check `∀ e ∈ pm14B.exports, e ∈ m.exports ∨ 1 ≤ coreFamilyOfName e`!
                      -- We can prove that in 10 lines on `pm14B`! Let's check:
                      have hM2ExpOrigin : ∀ e ∈ m2.exports.toList, e ∈ m.exports.toList ∨ 1 ≤ coreFamilyOfName e := by
                        intro e he
                        have hIn14 : e ∈ pm14B.exports.toList := by rw [hM2ExpEq, hM2StubEq] at he; exact he
                        exact hExpOrig14 e hIn14
                      rcases hM2ExpOrigin d hIn with hOld | hPos
                      · exact (hExtDisj d hd).2 hOld
                      · obtain ⟨imp, himp, hD⟩ := List.mem_filterMap.mp (Array.toList_filterMap ▸ hd)
                        have hZ := (hExtSafe imp himp d hD).1; omega
                    have hM2Val : validateModule m2 = .ok () :=
                      (validateModule_stub_iff m2 m2Stub rewSrc hRel14.newFns extImps
                        hM2FnsA hM2FnsB rfl hM2SImps hM2RtEq hM2ExpEq hM2InitEq hM2GlobEq
                        hM2MemEq hM2DataEq hM2CDEq hM2CDescEq hExtValid hExtDisjExp2 hDisjM2).mpr hM2SVal
                    have hM2Cache : CacheGlobalsBacked m2 :=
                      (cacheGlobalsBacked_stub_iff m2 m2Stub rewSrc hRel14.newFns extImps
                        hM2FnsA hM2FnsB hM2InitEq).mpr hM2SCache
                    have hRewExtEq : m2.functions.extract 0 m.functions.size = rewSrc := by
                      rw [hM2FnsA, ← hRewSrcSz]; exact array_extract_append_left rewSrc hRel14.newFns
                    have hM2Sz : m2.functions.size ≥ m.functions.size := by simp [hM2FnsA, hRewSrcSz]
                    have hGetEq : ∀ {a b : Array Function} (h : a = b) (i : Nat) (h1 : i < a.size) (h2 : i < b.size),
                        a[i]'h1 = b[i]'h2 := by intro a b h i h1 h2; subst h; rfl
                    have hNeeded
                        (hInits : ∀ n ∈ m.initializers.toList, n ∈ (m.functions.map (·.name)).toList)
                        (hLater : ∀ f ∈ m.functions.toList, Plan1Witness.Fresh f)
                        (guarded : ∀ f ∈ m.functions.toList, NumericRefinement.Guarded f.body) :
                        Plan1Witness.Needed extImps m2 := by
                      intro f hf d hd used
                      rw [hM2FnsA, Array.toList_append] at hf
                      rcases List.mem_append.mp hf with hSrc | hNew
                      · exact Plan1Witness.source_fresh m hNoGTLoc hLater guarded plan mapSafe
                          (Plan1Witness.sites_mk callRewrites (rlAvailableCallSiteRewrites batch1 mStub))
                          rewSrc hRewSrc f hSrc
                      · have zero : coreFamilyOfName d = 0 := by
                          rw [Array.toList_filterMap] at hd
                          obtain ⟨imp, hi, he⟩ := List.mem_filterMap.mp hd
                          exact (hExtSafe imp hi d he).1
                        have no := Plan1Witness.helper_no_external m extImps skelSrc skelStubs
                          extBlocks hCtx rfl hVal hValStub hInits hSrcZero hNoProbe hExpNoMem
                          hMem hNoGTLoc eligible hBatchSub hBatchNonEmpty pm14B hStepsB f
                          (by rw [hExtB]; exact hNew) d zero (hExtDisj d hd).1
                        rw [no] at used; cases used
                    refine ⟨m2, m2Stub, ⟨rewSrc,_,_,hRewSrcSz,hM2FnsA,hRel14.change,hPlan1A⟩,
                      hPlan1StubOrig, hNeeded, hM2Val, hM2Cache, hM2MemEq.trans hM2SMem,
                      rfl, hExtValid, hM2InitEq.trans hM2SInits, hM2CDEq.trans hM2SCD, hM2CDescEq.trans hM2SCDesc,
                      hM2DataEq.trans hM2SDS, hM2Sz, ⟨hRel14.newFns, by rw [hRewExtEq], by rw [hRewExtEq]; exact hM2FnsB⟩,
                      hM2RtEq, hM2ExpEq, hM2GlobEq, hM2InitEq, hM2MemEq, hM2DataEq, hM2CDEq, hM2CDescEq,
                      hM2SVal, hM2SCache, hM2SImps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro i h1 h2
                      have h1' : i < mStub.functions.size := by simp [mStub, stubModuleOf]; omega
                      have h2' : i < m2Stub.functions.size := by simp [hM2FnsB, hRewSrcSz]; omega
                      have hAtEq : m2.functions[i] = m2Stub.functions[i] := by
                        have hI1 : i < rewSrc.size := hRewSrcSz ▸ h1
                        have hA : m2.functions[i] = rewSrc[i] := by
                          rw [hGetEq hM2FnsA i h2 (hM2FnsA ▸ h2), Array.getElem_append_left hI1]
                        have hB : m2Stub.functions[i] = rewSrc[i] := by
                          rw [hGetEq hM2FnsB i h2' (hM2FnsB ▸ h2'),
                            Array.getElem_append_left (by simp only [Array.size_append]; omega),
                            Array.getElem_append_left hI1]
                        rw [hA, hB]
                      have hMSAt : mStub.functions[i]'h1' = m.functions[i]'h1 := by
                        simp [mStub, stubModuleOf, Array.getElem_append_left h1]
                      rw [hAtEq, ← hMSAt]; exact hM2SPref i h1' h2'
                    · intro i h1 h2
                      have hMStubSz : mStub.functions.size = rewSrc.size + (stubFnsOf extImps).size := by
                        simp [mStub, stubModuleOf, extImps, hRewSrcSz]
                      have hM2BSz : m2Stub.functions.size = rewSrc.size + (stubFnsOf extImps).size + hRel14.newFns.size := by
                        rw [hM2FnsB, Array.size_append, Array.size_append]
                      have hJ : i - m.functions.size < hRel14.newFns.size := by
                        have hM2ASz : m2.functions.size = rewSrc.size + hRel14.newFns.size := by rw [hM2FnsA, Array.size_append]
                        omega
                      have hIdxS : mStub.functions.size + (i - m.functions.size) < m2Stub.functions.size := by omega
                      have hArrIdx : ∀ (a : Array Function) {p q : Nat} (hp : p < a.size) (hq : q < a.size), p = q → a[p]'hp = a[q]'hq := by
                        intro a p q hp hq h; subst h; rfl
                      have hAtEq : m2.functions[i] = m2Stub.functions[mStub.functions.size + (i - m.functions.size)]'hIdxS := by
                        have hA : m2.functions[i] = hRel14.newFns[i - m.functions.size]'hJ := by
                          rw [hGetEq hM2FnsA i h2 (hM2FnsA ▸ h2), Array.getElem_append_right (by omega)]
                          exact hArrIdx hRel14.newFns _ _ (by omega)
                        have hB : m2Stub.functions[mStub.functions.size + (i - m.functions.size)]'hIdxS =
                            hRel14.newFns[i - m.functions.size]'hJ := by
                          rw [hGetEq hM2FnsB _ hIdxS (hM2FnsB ▸ hIdxS),
                            Array.getElem_append_right (by rw [Array.size_append]; omega)]
                          exact hArrIdx hRel14.newFns _ _ (by rw [Array.size_append]; omega)
                        rw [hA, hB]
                      rw [hAtEq]; exact hM2SNewFam _ (Nat.le_add_right _ _) hIdxS
                    · intro e he; rw [hM2ExpEq]; exact hM2SExpSub e he
                    · intro e he; rw [hM2ExpEq]; exact hM2SAllocExp e he
                    · intro fn hfn
                      apply hM2SFamFns fn
                      rw [hM2FnsA, Array.toList_append, List.mem_append] at hfn
                      rw [hM2FnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
                      rcases hfn with hP | hT
                      · exact Or.inl (Or.inl hP)
                      · exact Or.inr hT
                    · intro e he; exact hM2SFamExps e (hM2ExpEq ▸ he)
                    · intro op hop; exact hM2SRtSpec op (hM2RtEq ▸ hop)
                    · rw [hM2RtEq]; exact hM2SRtNd
                    · have hCGKEq : m2.cacheGlobalKinds.size = m2Stub.cacheGlobalKinds.size := by
                        rw [Module.cacheGlobalKinds_size_of_validateModule hM2Val,
                            Module.cacheGlobalKinds_size_of_validateModule hM2SVal]
                        simp only [Module.cacheGlobalCount, hM2InitEq]
                      refine ⟨frontPos, hM2GlobEq ▸ hFrontLtS, hM2GlobEq ▸ hFrontGlobS, ?_, ?_, ?_⟩
                      · intro f hf
                        have hInS := hAllocInS f (hCGKEq ▸ hf)
                        rw [hM2FnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append] at hInS
                        rw [hM2FnsA, Array.toList_append, List.mem_append]
                        rcases hInS with (hP | hSt) | hT
                        · exact Or.inl hP
                        · obtain ⟨imp, himp, d, hD, hEq⟩ := (stubFnsOf_mem_iff extImps f).mp hSt
                          have hZ := (hExtSafe imp himp d hD).1
                          have h4 : coreFamilyOfName f.name = 4 := by
                            have hInN : f.name ∈ ResidentAllocator.installedFunctionNames.toList := by
                              -- every function in `ResidentAllocator.functions _` has name in `installedFunctionNames`
                              simp only [ResidentAllocator.functions, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
                              rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
                                try simp only [ResidentAllocator.frontierFunction, ResidentAllocator.setFrontierFunction,
                                  ResidentAllocator.rewindFunction, ResidentAllocator.allocateFunction,
                                  ResidentAllocator.recycleFunction, ResidentAllocator.oomTrapFunction]
                                decide +kernel)
                            have hA := List.all_eq_true.mp (by decide +kernel :
                              (ResidentAllocator.installedFunctionNames.toList.all fun x => coreFamilyOfName x == 4) = true) f.name hInN
                            exact beq_iff_eq.mp hA
                          rw [hEq, stubFnOfExt_name] at h4; omega
                        · exact Or.inr hT
                      · have hInS := hOnceInS
                        rw [hM2FnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append] at hInS
                        rw [hM2FnsA, Array.toList_append, List.mem_append]
                        rcases hInS with (hP | hSt) | hT
                        · exact Or.inl hP
                        · obtain ⟨imp, himp, d, hD, hEq⟩ := (stubFnsOf_mem_iff extImps rrcIncOnceFn).mp hSt
                          have hZ := (hExtSafe imp himp d hD).1
                          have h11 : coreFamilyOfName rrcIncOnceFn.name = 11 := by decide +kernel
                          rw [hEq, stubFnOfExt_name] at h11; omega
                        · exact Or.inr hT
                      · obtain ⟨df, hDfS, hDfNm, hDfSig⟩ := hDecInS
                        rw [hM2FnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append] at hDfS
                        rcases hDfS with (hP | hSt) | hT
                        · exact ⟨df, by rw [hM2FnsA, Array.toList_append, List.mem_append]; exact Or.inl hP, hDfNm, hDfSig⟩
                        · obtain ⟨imp, himp, d, hD, hEq⟩ := (stubFnsOf_mem_iff extImps df).mp hSt
                          have hZ := (hExtSafe imp himp d hD).1
                          have h12 : coreFamilyOfName df.name = 12 := by rw [hDfNm]; decide +kernel
                          rw [hEq, stubFnOfExt_name] at h12; omega
                        · exact ⟨df, by rw [hM2FnsA, Array.toList_append, List.mem_append]; exact Or.inr hT, hDfNm, hDfSig⟩
      · simp [hProbeShapeB] at hPlan1Stub

theorem plan1_with_providers
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hCache : CacheGlobalsBacked m)
    (hModName : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, imp.moduleName ≠ "fir")
    (hExtSafe : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, ∀ d, imp.declaration? = some d → TagCoverage.Admissible m d imp.signature)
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
    ProviderPlanResult m :=
  (plan1_with_provider_checks m hVal hCache hModName hExtSafe hSrcZero hNoProbe hExpNoMem hMem
    hNoGTLoc hCore.eligible (.inl hCore)).2

/-- Specialization when no declaration provider runs in the first batch. -/
theorem plan1_ok_of_core_with_exts
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hCache : CacheGlobalsBacked m)
    (hModName : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, imp.moduleName ≠ "fir")
    (hExtSafe : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, ∀ d, imp.declaration? = some d → SafePlan1ExtName d)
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
    let extImps := m.imports.filter (·.operation?.isNone)
    let batch1 : Array ResidentLinker.Step :=
      (if m.runtimeOperations.contains .getTag then #[.getTag] else #[]) ++
      (if m.runtimeOperations.contains .isShared then #[.isShared] else #[]) ++
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters]
    ∃ m2 m2Stub : Fir.Wasm.Module,
      rlApplyPersistentPlan batch1 m = .ok m2 ∧
      rlApplyPersistentPlan batch1 (stubModuleOf m) = .ok m2Stub ∧
      ((∀ n ∈ m.initializers.toList, n ∈ (m.functions.map (·.name)).toList) →
        (∀ f ∈ m.functions.toList, Plan1Witness.Fresh f) →
        (∀ f ∈ m.functions.toList, NumericRefinement.Guarded f.body) → Plan1Witness.Needed extImps m2) ∧
      validateModule m2 = .ok () ∧
      CacheGlobalsBacked m2 ∧
      m2.memory = some ResidentRuntime.residentMemory ∧
      m2.imports = m2.runtimeOperations.mapIdx runtimeImport ++ extImps ∧
      ValidExtImps extImps ∧
      m2.initializers = m.initializers ∧
      m2.closureDispatch = m.closureDispatch ∧
      m2.closureDescriptors = m.closureDescriptors ∧
      m2.dataSegments = m.dataSegments ∧
      m2.functions.size ≥ m.functions.size ∧
      (∃ newFns2,
        m2.functions = m2.functions.extract 0 m.functions.size ++ newFns2 ∧
        m2Stub.functions = m2.functions.extract 0 m.functions.size ++ stubFnsOf extImps ++ newFns2) ∧
      m2.runtimeOperations = m2Stub.runtimeOperations ∧
      m2.exports = m2Stub.exports ∧
      m2.globals = m2Stub.globals ∧
      m2.initializers = m2Stub.initializers ∧
      m2.memory = m2Stub.memory ∧
      m2.dataSegments = m2Stub.dataSegments ∧
      m2.closureDispatch = m2Stub.closureDispatch ∧
      m2.closureDescriptors = m2Stub.closureDescriptors ∧
      validateModule m2Stub = .ok () ∧
      CacheGlobalsBacked m2Stub ∧
      m2Stub.imports = m2Stub.runtimeOperations.mapIdx runtimeImport ∧
      (∀ i (h1 : i < m.functions.size) (h2 : i < m2.functions.size),
        m2.functions[i].name = m.functions[i].name ∧ m2.functions[i].signature = m.functions[i].signature ∧
        ((∀ j ∈ m.functions[i].body, NoRuntimeOpInstr j) → m2.functions[i] = m.functions[i])) ∧
      (∀ i (_h1 : m.functions.size ≤ i) (h2 : i < m2.functions.size),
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
          df.signature = { params := #[.tobject, .uint32], results := #[] })) := by
  intro extImps batch1
  obtain ⟨m2,stub,⟨pre,tail,real,_,fns,change,ok⟩,sok,needed,v,cache,mem,imps,rest⟩ :=
    plan1_with_providers m hVal hCache hModName
      (fun i hi d decl => by
        obtain ⟨z,probe,ne⟩ := hExtSafe i hi d decl
        exact ⟨z,probe,fun eq => False.elim (ne eq)⟩)
      hSrcZero hNoProbe hExpNoMem hMem hNoGTLoc hCore
  have off : ∀ i ∈ extImps.toList, i.declaration? ≠ some TagCoverage.name :=
    fun i hi e => (hExtSafe i hi _ e).2.2 rfl
  rw [change.identity off fns imps] at ok
  exact ⟨m2,stub,ok,sok,needed,v,cache,mem,imps,rest⟩

/-- Phase B (`.cacheSets`) lifted to any post-Plan-1 module `m2` carrying safe external imports `extImps`,
by stub-commutation against `Batch2.internalizeCacheSets_ok_of_post_plan1`! -/
theorem cacheSets_ok_of_plan1_with_exts
    (m2 m2Stub : Fir.Wasm.Module) (srcCount frontPos : Nat)
    (extImps : Array Fir.Wasm.Import) (newFns2 : Array Function)
    (hExtValid : ValidExtImps extImps)
    (hExtSafe : ∀ imp ∈ extImps.toList, ∀ d, imp.declaration? = some d → SafePlan1ExtName d)
    (hFns2A : m2.functions = m2.functions.extract 0 srcCount ++ newFns2)
    (hFns2B : m2Stub.functions = m2.functions.extract 0 srcCount ++ stubFnsOf extImps ++ newFns2)
    (hImps2A : m2.imports = m2.runtimeOperations.mapIdx runtimeImport ++ extImps)
    (hImps2B : m2Stub.imports = m2Stub.runtimeOperations.mapIdx runtimeImport)
    (hRtEq : m2.runtimeOperations = m2Stub.runtimeOperations)
    (hExpEq : m2.exports = m2Stub.exports)
    (hGlobEq : m2.globals = m2Stub.globals)
    (hInitEq : m2.initializers = m2Stub.initializers)
    (hMemEq : m2.memory = m2Stub.memory)
    (hDataEq : m2.dataSegments = m2Stub.dataSegments)
    (hCDEq : m2.closureDispatch = m2Stub.closureDispatch)
    (hCDescEq : m2.closureDescriptors = m2Stub.closureDescriptors)
    (hExtDisjExp2 : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ m2.exports.toList)
    (hValS : validateModule m2Stub = .ok ())
    (hCacheS : CacheGlobalsBacked m2Stub)
    (hMemS : m2Stub.memory = some ResidentRuntime.residentMemory)
    (hFamFnsS : ∀ fn ∈ m2Stub.functions.toList, coreFamilyOfName fn.name ≤ 13)
    (hFamExpsS : ∀ e ∈ m2Stub.exports.toList, coreFamilyOfName e ≤ 13)
    (hCD : m2Stub.closureDescriptors.size < UInt32.size)
    (hCDS : ∀ d ∈ m2Stub.closureDescriptors, d.size < UInt32.size)
    (hFrontLt : frontPos < m2Stub.globals.size)
    (hFrontGlob : m2Stub.globals[frontPos]? = some rprHeapStartGlobal)
    (hAllocIn : ∀ f ∈ (ResidentAllocator.functions (m2Stub.cacheGlobalKinds.size + frontPos)).toList, f ∈ m2Stub.functions.toList)
    (hOnceIn : rrcIncOnceFn ∈ m2Stub.functions.toList)
    (hDecIn : ∃ df ∈ m2Stub.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
      df.signature = { params := #[.tobject, .uint32], results := #[] }) :
    ∃ (m3 : Fir.Wasm.Module) (floorPos? : Option Nat),
      ResidentCache.internalizeCacheSets m2 false = .ok m3 ∧
      validateModule m3 = .ok () ∧
      CacheGlobalsBacked m3 ∧
      m3.memory = some ResidentRuntime.residentMemory ∧
      m3.imports = m3.runtimeOperations.mapIdx runtimeImport ++ extImps ∧
      m3.initializers = m2.initializers ∧
      m3.closureDispatch = m2.closureDispatch ∧
      m3.closureDescriptors = m2.closureDescriptors ∧
      m3.dataSegments = m2.dataSegments ∧
      m3.functions.size ≥ m2.functions.size ∧
      (∀ i (h1 : i < m2.functions.size) (h2 : i < m3.functions.size),
        m3.functions[i].name = m2.functions[i].name ∧ m3.functions[i].signature = m2.functions[i].signature ∧
        (m2.functions[i].name ≠ ResidentAllocator.rewindName →
          (∀ x ∈ m2.functions[i].body, NoRuntimeOpInstr x) → m3.functions[i] = m2.functions[i])) ∧
      (∀ i (_h1 : m2.functions.size ≤ i) (h2 : i < m3.functions.size),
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
        | some fp => fp < m3.globals.size ∧ fp ≠ frontPos ∧ m3.globals[fp]? = some rprHeapStartGlobal ∧
            ResidentAllocator.cacheAwareRewindFunction (m3.cacheGlobalKinds.size + frontPos) (m3.cacheGlobalKinds.size + fp) ∈ m3.functions.toList) := by
  -- Apply `Batch2.internalizeCacheSets_ok_of_post_plan1` to `m2Stub`!
  obtain ⟨m3Stub, floorPos?, hCacheOkS, hM3SVal, hM3SCache, hM3SMem, hM3SImps, hM3SInits, hM3SCD, hM3SCDesc, hM3SDS,
      hM3SSz, hM3SPref, hM3SNewFam, hM3SExpSub, hM3SFamFns, hM3SFamExps, hM3SRtSpec, hM3SRtNd,
      hFrontLt3, hFrontGlob3, hFrontFn3, hSetFrontFn3, hAllocFn3, hRecFn3, hOomFn3, hOnceFn3, hDecIn3, hRewind3⟩ :=
    internalizeCacheSets_ok_of_post_plan1 m2Stub frontPos hValS hCacheS hMemS hImps2B
      hFamFnsS hFamExpsS hCD hCDS hFrontLt hFrontGlob hAllocIn hOnceIn hDecIn
  -- Commute `ResidentCache.internalizeCacheSets` from `m2Stub` to `m2`!
  let pref := m2.functions.extract 0 srcCount
  have hStubZero : ∀ f ∈ (stubFnsOf extImps).toList, coreFamilyOfName f.name = 0 := by
    intro f hf; obtain ⟨imp, himp, d, hD, rfl⟩ := (stubFnsOf_mem_iff extImps f).mp hf
    exact (hExtSafe imp himp d hD).1
  have hAnyFnEq : ∀ nm, 1 ≤ coreFamilyOfName nm → m2.functions.any (·.name == nm) = m2Stub.functions.any (·.name == nm) := by
    intro nm hPos
    have hStF : (stubFnsOf extImps).any (·.name == nm) = false := by
      rw [Array.any_eq_false]; intro i hi hB
      have hZ := hStubZero _ (Array.getElem_mem_toList hi)
      rw [beq_iff_eq.mp hB] at hZ; omega
    rw [hFns2A, hFns2B]; simp only [Array.any_append, hStF, Bool.or_false]
  have hAnyImpEq : ∀ nm, 1 ≤ coreFamilyOfName nm →
      m2.imports.any (·.declaration? == some nm) = false ∧ m2Stub.imports.any (·.declaration? == some nm) = false := by
    intro nm hPos
    have hRtF : (m2.runtimeOperations.mapIdx runtimeImport).any (·.declaration? == some nm) = false := by
      rw [Array.any_eq_false]; intro i hi; simp [runtimeImport, Fir.Wasm.Import.declaration?]
    have hExtF : extImps.any (·.declaration? == some nm) = false := by
      rw [Array.any_eq_false]; intro i hi hB
      have hS := hExtSafe extImps[i] (Array.getElem_mem_toList hi) nm (beq_iff_eq.mp hB)
      have hZ := hS.1; omega
    rw [hImps2A, hImps2B, ← hRtEq]
    refine ⟨?_, hRtF⟩
    rw [← Array.any_toList, Array.toList_append, List.any_append, Array.any_toList, Array.any_toList, hRtF, hExtF]; rfl
  have hResEq : ∀ nm, 1 ≤ coreFamilyOfName nm → rcaReserved m2 nm = rcaReserved m2Stub nm := by
    intro nm hPos; unfold rcaReserved
    have ⟨hIA, hIB⟩ := hAnyImpEq nm hPos
    rw [hIA, hIB, hAnyFnEq nm hPos, hExpEq]
  have hExtFiltA : m2.imports.filter (·.operation?.isNone) = extImps := by
    rw [hImps2A, Array.filter_append (by rw [Array.size_append]), runtimeImports_filter_none, Array.empty_append, Array.filter_eq_self]
    intro imp himp; rw [hExtValid.allOpNone imp (Array.mem_toList_iff.mpr himp)]; rfl
  have hExtFiltB : m2Stub.imports.filter (·.operation?.isNone) = #[] := by
    rw [hImps2B]; exact runtimeImports_filter_none _
  -- Unfold `ResidentCache.internalizeCacheSets` on both `m2` and `m2Stub`
  unfold rlApplyStep rlTransform at hCacheOkS
  dsimp only at hCacheOkS
  have hCacheOkS : ResidentCache.internalizeCacheSets m2Stub false = .ok m3Stub := by
    cases hC : ResidentCache.internalizeCacheSets m2Stub false with
    | error e => rw [hC] at hCacheOkS; simp [Except.mapError] at hCacheOkS
    | ok y => rw [hC] at hCacheOkS; simp [Except.mapError] at hCacheOkS; exact congrArg Except.ok hCacheOkS
  have hMemRefl : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  have hCacheOkS' : ResidentCache.internalizeCacheSets m2Stub false = .ok m3Stub := hCacheOkS
  unfold ResidentCache.internalizeCacheSets at hCacheOkS'
  simp only [Bool.false_eq_true, ↓reduceIte, hMemS, hMemRefl] at hCacheOkS'
  have hCGK_of_stub : ∀ (x y : Fir.Wasm.Module) (p t : Array Function),
      x.functions = p ++ t → y.functions = p ++ stubFnsOf extImps ++ t →
      x.imports = x.runtimeOperations.mapIdx runtimeImport ++ extImps →
      y.imports = y.runtimeOperations.mapIdx runtimeImport →
      x.runtimeOperations = y.runtimeOperations →
      x.initializers = y.initializers →
      validateModule y = .ok () →
      x.cacheGlobalKinds = y.cacheGlobalKinds := by
    intro x y p t hFX hFY hIX hIY hRX hInitX hVY
    have hFnNdY := firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff y).mp (ecValidateModuleParts hVY).1).fnNamesNodup
    have hDisjX : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ (x.functions.map (·.name)).toList := by
      intro d hd hIn
      rw [hFY, Array.map_append, Array.map_append, Array.toList_append, Array.toList_append,
        List.nodup_append, List.nodup_append] at hFnNdY
      rw [hFX, Array.map_append, Array.toList_append, List.mem_append] at hIn
      have hInSt : d ∈ ((stubFnsOf extImps).map (·.name)).toList := by rw [stubFnsOf_names]; exact hd
      rcases hIn with hP | hT
      · exact hFnNdY.1.2.2 d hP d hInSt rfl
      · exact hFnNdY.2.2 d (List.mem_append.mpr (Or.inr hInSt)) d hT rfl
    have hFnNdX : (x.functions.map (·.name)).toList.Nodup := by
      rw [hFY, Array.map_append, Array.map_append, Array.toList_append, Array.toList_append,
        List.nodup_append, List.nodup_append] at hFnNdY
      rw [hFX, Array.map_append, Array.toList_append, List.nodup_append]
      exact ⟨hFnNdY.1.1, hFnNdY.2.1, fun a ha b hb => hFnNdY.2.2 a (List.mem_append.mpr (Or.inl ha)) b hb⟩
    have ⟨_, hIdxEq⟩ := checkIndex_eq_of_stub_swap x y p t extImps hFX hFY hIX hIY hRX hExtValid hFnNdX hDisjX
    have ⟨_, _, hEqX⟩ := checkIndex_eq_of_rt_and_ext x extImps hIX hExtValid.allOpNone hExtValid.declsNodup hFnNdX hDisjX
    have ⟨_, _, hEqY⟩ := checkIndex_eq_of_runtimeImports y hIY hFnNdY
    unfold Module.cacheGlobalKinds; rw [hInitX]
    congr 1; funext kinds name
    have hC : x.callSignature? (.declaration name) = y.callSignature? (.declaration name) := by
      rw [← hEqX, hEqY, hIdxEq]
    rw [hC]
  by_cases hOpsEmpty : (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).isEmpty = true
  · simp only [hOpsEmpty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCacheOkS'
    subst hCacheOkS'
    have hM2Ok : ResidentCache.internalizeCacheSets m2 false = .ok m2 := by
      unfold ResidentCache.internalizeCacheSets
      simp only [Bool.false_eq_true, ↓reduceIte, hMemEq, hMemS, hMemRefl, hRtEq, hOpsEmpty, pure, Except.pure]
    have hM2Val : validateModule m2 = .ok () := by
      have hM2SFnNd := firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff m2Stub).mp (ecValidateModuleParts hValS).1).fnNamesNodup
      have hDisj : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ (m2.functions.map (·.name)).toList := by
        intro d hd hIn
        rw [hFns2B, Array.map_append, Array.map_append, Array.toList_append, Array.toList_append,
          List.nodup_append, List.nodup_append] at hM2SFnNd
        rw [hFns2A, Array.map_append, Array.toList_append, List.mem_append] at hIn
        have hInSt : d ∈ ((stubFnsOf extImps).map (·.name)).toList := by rw [stubFnsOf_names]; exact hd
        rcases hIn with hP | hT
        · exact hM2SFnNd.1.2.2 d hP d hInSt rfl
        · exact hM2SFnNd.2.2 d (List.mem_append.mpr (Or.inr hInSt)) d hT rfl
      exact (validateModule_stub_iff m2 m2Stub pref newFns2 extImps
        hFns2A hFns2B hImps2A hImps2B hRtEq hExpEq hInitEq hGlobEq hMemEq hDataEq hCDEq hCDescEq
        hExtValid hExtDisjExp2 hDisj).mpr hValS
    have hM2Cache : CacheGlobalsBacked m2 :=
      (cacheGlobalsBacked_stub_iff m2 m2Stub pref newFns2 extImps hFns2A hFns2B hInitEq).mpr hCacheS
    have hCGK2 : m2.cacheGlobalKinds = m2Stub.cacheGlobalKinds :=
      hCGK_of_stub m2 m2Stub pref newFns2 hFns2A hFns2B hImps2A hImps2B hRtEq hInitEq hValS
    have hMemOfS : ∀ f ∈ m2Stub.functions.toList, 1 ≤ coreFamilyOfName f.name → f ∈ m2.functions.toList := by
      intro f hf hPos
      rw [hFns2B, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append] at hf
      rw [hFns2A, Array.toList_append, List.mem_append]
      rcases hf with (hP | hSt) | hT
      · exact Or.inl hP
      · have hZ := hStubZero f hSt; omega
      · exact Or.inr hT
    refine ⟨m2, floorPos?, hM2Ok, hM2Val, hM2Cache, hMemEq.trans hMemS, hImps2A, rfl, rfl, rfl, rfl,
      Nat.le_refl _, fun i h1 _ => ⟨rfl, rfl, fun _ _ => rfl⟩, fun i h1 h2 => by omega,
      fun _ h => h, fun fn hfn => by
        apply hM3SFamFns fn
        rw [hFns2A, Array.toList_append, List.mem_append] at hfn
        rw [hFns2B, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
        exact hfn.elim (fun hP => Or.inl (Or.inl hP)) Or.inr,
      fun e he => hM3SFamExps e (hExpEq ▸ he),
      fun op hop => by
        have h := hM3SRtSpec op (hRtEq ▸ hop)
        exact ⟨hRtEq.symm ▸ h.1, h.2⟩, hRtEq ▸ hM3SRtNd,
      hGlobEq ▸ hFrontLt3, hGlobEq ▸ hFrontGlob3,
      hMemOfS _ (by rw [hCGK2]; exact hFrontFn3) (by simp only [ResidentAllocator.frontierFunction]; decide +kernel),
      hMemOfS _ (by rw [hCGK2]; exact hSetFrontFn3) (by simp only [ResidentAllocator.setFrontierFunction]; decide +kernel),
      hMemOfS _ (by rw [hCGK2]; exact hAllocFn3) (by simp only [ResidentAllocator.allocateFunction]; decide +kernel),
      hMemOfS _ (by rw [hCGK2]; exact hRecFn3) (by simp only [ResidentAllocator.recycleFunction]; decide +kernel),
      hMemOfS _ (by rw [hCGK2]; exact hOomFn3) (by simp only [ResidentAllocator.oomTrapFunction]; decide +kernel),
      hMemOfS _ hOnceFn3 (by decide +kernel),
      let ⟨df, hDfS, hDfNm, hDfSig⟩ := hDecIn3
      ⟨df, hMemOfS df hDfS (by rw [hDfNm]; decide +kernel), hDfNm, hDfSig⟩, ?_⟩
    cases floorPos? with
    | none => exact hMemOfS _ (by rw [hCGK2]; exact hRewind3) (by simp only [ResidentAllocator.rewindFunction]; decide +kernel)
    | some fp =>
        exact ⟨hGlobEq ▸ hRewind3.1, hRewind3.2.1, hGlobEq ▸ hRewind3.2.2.1,
          hMemOfS _ (by rw [hCGK2]; exact hRewind3.2.2.2) (by simp only [ResidentAllocator.cacheAwareRewindFunction]; decide +kernel)⟩
  · simp only [hOpsEmpty, Bool.false_eq_true, ↓reduceIte] at hCacheOkS'
    have hFrontAny := hAnyFnEq ResidentAllocator.frontierName (by decide +kernel)
    split at hCacheOkS'
    · cases hCacheOkS'
    · rename_i hNeedPNot
      have hNeedPFalse : ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false) &&
          !m2Stub.functions.any (·.name == ResidentAllocator.frontierName)) = false := by
        cases hB : ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false) &&
          !m2Stub.functions.any (·.name == ResidentAllocator.frontierName))
        · rfl
        · exact absurd hB hNeedPNot
      have hRetEq : rcaRetainedObjCache m2 = rcaRetainedObjCache m2Stub := by
        funext op; unfold rcaRetainedObjCache; cases op <;> simp [hInitEq]
      have hResListEq :
          ((if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false) = true
            then [rcaMarkPersistentName] else []) ++
           ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map fun p => (p.1, ResidentCache.cacheSetName p.2)).map Prod.snd).find? (rcaReserved m2) =
          ((if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false) = true
            then [rcaMarkPersistentName] else []) ++
           ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map fun p => (p.1, ResidentCache.cacheSetName p.2)).map Prod.snd).find? (rcaReserved m2Stub) := by
        have hCongr : ∀ (ls : List Name), (∀ nm ∈ ls, 1 ≤ coreFamilyOfName nm) →
            ls.find? (rcaReserved m2) = ls.find? (rcaReserved m2Stub) := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hP; rw [List.find?_cons, List.find?_cons, hResEq a (hP a List.mem_cons_self)]
              cases rcaReserved m2Stub a with | true => rfl | false => exact ih fun x hx => hP x (List.mem_cons_of_mem _ hx)
        apply hCongr; intro nm hnm
        rw [List.mem_append] at hnm
        rcases hnm with h1 | h2
        · split at h1
          · simp only [List.mem_singleton] at h1; subst h1
            have h14 : coreFamilyOfName rcaMarkPersistentName = 14 := by decide +kernel
            omega
          · cases h1
        · rw [List.map_map] at h2; obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2
          dsimp only [Function.comp_def]; have h14 := coreFamilyOfName_cacheSet p.2; omega
      split at hCacheOkS'
      · cases hCacheOkS'
      · rename_i hFindR
        obtain ⟨wraps, hWraps, hCacheOkS'⟩ := except_bind_eq_ok hCacheOkS'
        have hPersEx : ∃ persistence : Array Function,
            (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false) = true
              then (do let fn ← rcaMarkPersistentFn m2Stub.closureDescriptors; pure #[fn])
              else pure #[] : Except ResidentCache.LinkError (Array Function)) = .ok persistence ∧
            (let rews := (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map fun p => (p.1, ResidentCache.cacheSetName p.2)
             let fns := m2Stub.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray
             let rtOps := collectRuntimeOps fns
             let resB : Fir.Wasm.Module := {
               m2Stub with
               imports := rtOps.mapIdx runtimeImport ++ m2Stub.imports.filter (·.operation?.isNone)
               functions := fns
               exports := rews.foldl (init := m2Stub.exports) fun es p => Fir.Wasm.addUnique es p.2
               runtimeOperations := rtOps
               memory := some ResidentRuntime.residentMemory
               globals := match (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
                   then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
                 | some _ => m2Stub.globals.push { kind := .uint32, init := .i32 (rcaU32 Concrete.heapBase) }
                 | none => m2Stub.globals }
             match (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
                 then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
               | some idx => rcaInstallCacheAwareRewind resB idx
               | none => pure resB) = .ok m3Stub := by
          split at hCacheOkS'
          · rename_i hNP
            have hNP' : ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any fun op =>
                match op with | .cacheSet _ v => v.isObjectLike | _ => false) = true := by
              have hFnEq : (fun op => match op with | RuntimeOp.cacheSet _ v => v.isObjectLike | _ => false) =
                  (fun operation => match operation with | RuntimeOp.cacheSet _ value => value.isObjectLike | _ => false) := by
                funext op; cases op <;> rfl
              rw [hFnEq]; exact hNP
            obtain ⟨fn, hFn, hCacheOkS'⟩ := except_bind_eq_ok hCacheOkS'
            refine ⟨#[fn], by simp [hNP', hFn, Bind.bind, Except.bind, pure, Except.pure], ?_⟩
            dsimp only at hCacheOkS' ⊢
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hCacheOkS'
            cases hRet : (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
                then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
            | none => rw [hRet] at hCacheOkS'; dsimp only at hCacheOkS'; exact hCacheOkS'
            | some idx =>
                rw [hRet] at hCacheOkS'; dsimp only at hCacheOkS'
                cases hR : rcaInstallCacheAwareRewind _ idx with
                | error e => rw [hR] at hCacheOkS'; cases hCacheOkS'
                | ok r => rw [hR] at hCacheOkS'; dsimp only at hCacheOkS'; exact hR.trans hCacheOkS'
          · rename_i hNP
            have hNP' : ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any fun op =>
                match op with | .cacheSet _ v => v.isObjectLike | _ => false) = false := by
              have hFnEq : (fun op => match op with | RuntimeOp.cacheSet _ v => v.isObjectLike | _ => false) =
                  (fun operation => match operation with | RuntimeOp.cacheSet _ value => value.isObjectLike | _ => false) := by
                funext op; cases op <;> rfl
              rw [hFnEq]
              cases hB : ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any fun operation =>
                match operation with | RuntimeOp.cacheSet _ value => value.isObjectLike | _ => false)
              · rfl
              · exact absurd hB hNP
            refine ⟨#[], by simp [hNP', pure, Except.pure], ?_⟩
            dsimp only at hCacheOkS' ⊢
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hCacheOkS'
            cases hRet : (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
                then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
            | none => rw [hRet] at hCacheOkS'; dsimp only at hCacheOkS'; exact hCacheOkS'
            | some idx =>
                rw [hRet] at hCacheOkS'; dsimp only at hCacheOkS'
                cases hR : rcaInstallCacheAwareRewind _ idx with
                | error e => rw [hR] at hCacheOkS'; cases hCacheOkS'
                | ok r => rw [hR] at hCacheOkS'; dsimp only at hCacheOkS'; exact hR.trans hCacheOkS'
        obtain ⟨persistence, hPers, hCacheOkS'⟩ := hPersEx
        let rews := (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map fun p => (p.1, ResidentCache.cacheSetName p.2)
        have hStubRewId : (stubFnsOf extImps).map (rcaRewriteFn rews) = stubFnsOf extImps := by
          apply Array.ext (by simp); intro i h1 h2; simp only [Array.getElem_map]
          obtain ⟨imp, _, d, _, hEq⟩ := (stubFnsOf_mem_iff extImps _).mp (Array.getElem_mem_toList h2)
          rw [hEq]; simp only [rcaRewriteFn, stubFnOfExt]
          have hBodyId : [Instruction.unreachable].map (Fir.Compiler.LinkCoverageGeneral.Internal.rcaRewriteInstr rews) = [Instruction.unreachable] :=
            noRuntimeOp_map_runtimeCallMap_id _ _ (instruction_mapCalls_isRuntimeCallMap _) [.unreachable] (by simp [NoRuntimeOpInstr])
          rw [hBodyId]
        let rewPref := pref.map (rcaRewriteFn rews)
        let rewNew2 := newFns2.map (rcaRewriteFn rews)
        have hFnsA0 : m2.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray =
            rewPref ++ (rewNew2 ++ persistence ++ wraps.toArray) := by
          rw [hFns2A]; simp [rewPref, rewNew2, pref, Array.map_append, Array.append_assoc]
        have hFnsB0 : m2Stub.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray =
            rewPref ++ stubFnsOf extImps ++ (rewNew2 ++ persistence ++ wraps.toArray) := by
          rw [hFns2B]; simp [rewPref, rewNew2, pref, hStubRewId, Array.map_append, Array.append_assoc]
        have hColEq : collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray) =
            collectRuntimeOps (m2Stub.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray) := by
          rw [hFnsA0, hFnsB0]; exact (collectRuntimeOps_stub_swap rewPref (rewNew2 ++ persistence ++ wraps.toArray) extImps).symm
        let resA : Fir.Wasm.Module := {
          m2 with
          imports := (collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray)).mapIdx runtimeImport ++ extImps
          functions := m2.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray
          exports := rews.foldl (init := m2.exports) fun es p => Fir.Wasm.addUnique es p.2
          runtimeOperations := collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray)
          memory := some ResidentRuntime.residentMemory
          globals := match (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
              then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
            | some _ => m2Stub.globals.push { kind := .uint32, init := .i32 (rcaU32 Concrete.heapBase) }
            | none => m2Stub.globals }
        let resB : Fir.Wasm.Module := {
          m2Stub with
          imports := (collectRuntimeOps (m2Stub.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray)).mapIdx runtimeImport
          functions := m2Stub.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray
          exports := rews.foldl (init := m2Stub.exports) fun es p => Fir.Wasm.addUnique es p.2
          runtimeOperations := collectRuntimeOps (m2Stub.functions.map (rcaRewriteFn rews) ++ persistence ++ wraps.toArray)
          memory := some ResidentRuntime.residentMemory
          globals := match (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
              then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
            | some _ => m2Stub.globals.push { kind := .uint32, init := .i32 (rcaU32 Concrete.heapBase) }
            | none => m2Stub.globals }
        dsimp only at hCacheOkS'
        rw [hExtFiltB, Array.append_empty] at hCacheOkS'
        change (match (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
            then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
          | some idx => rcaInstallCacheAwareRewind resB idx
          | none => pure resB) = .ok m3Stub at hCacheOkS'
        have hFin : ∃ m3 pref3 tail3,
            (match (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
                then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
              | some idx => rcaInstallCacheAwareRewind resA idx
              | none => pure resA) = .ok m3 ∧
            m3.functions = pref3 ++ tail3 ∧
            m3Stub.functions = pref3 ++ stubFnsOf extImps ++ tail3 ∧
            pref3.size = pref.size ∧
            tail3.size ≥ newFns2.size ∧
            m3.imports = m3.runtimeOperations.mapIdx runtimeImport ++ extImps ∧
            m3.runtimeOperations = m3Stub.runtimeOperations ∧
            m3.exports = m3Stub.exports ∧
            m3.globals = m3Stub.globals ∧
            m3.initializers = m3Stub.initializers ∧
            m3.memory = m3Stub.memory ∧
            m3.dataSegments = m3Stub.dataSegments ∧
            m3.closureDispatch = m3Stub.closureDispatch ∧
            m3.closureDescriptors = m3Stub.closureDescriptors := by
          by_cases hNeedFl : (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
          · simp only [hNeedFl, ↓reduceIte] at hCacheOkS' ⊢
            unfold rcaInstallCacheAwareRewind at hCacheOkS' ⊢
            have hFrontIdxEq : rcaAllocFrontierIdx? resA = rcaAllocFrontierIdx? resB := by
              unfold rcaAllocFrontierIdx?
              have hF : resA.functions.find? (·.name == ResidentAllocator.frontierName) =
                  resB.functions.find? (·.name == ResidentAllocator.frontierName) := by
                have hStN : (stubFnsOf extImps).toList.find? (·.name == ResidentAllocator.frontierName) = none := by
                  rw [List.find?_eq_none]; intro f hf hB
                  have hZ := hStubZero f hf; have h4 : coreFamilyOfName ResidentAllocator.frontierName = 4 := by decide +kernel
                  rw [beq_iff_eq.mp hB] at hZ; omega
                rw [← Array.find?_toList, ← Array.find?_toList]
                simp only [resA, resB, hFnsA0, hFnsB0, Array.toList_append, List.find?_append, hStN, Option.or_none]
              rw [hF]
            have hRewAnyEq : resA.functions.any (·.name == ResidentAllocator.rewindName) =
                resB.functions.any (·.name == ResidentAllocator.rewindName) := by
              have hStF : (stubFnsOf extImps).any (·.name == ResidentAllocator.rewindName) = false := by
                rw [Array.any_eq_false]; intro i hi hB
                have hZ := hStubZero _ (Array.getElem_mem_toList hi)
                have h4 : coreFamilyOfName ResidentAllocator.rewindName = 4 := by decide +kernel
                rw [beq_iff_eq.mp hB] at hZ; omega
              simp only [resA, resB, hFnsA0, hFnsB0, Array.any_append, hStF, Bool.or_false]
            rw [hFrontIdxEq, hRewAnyEq]
            cases hFI : rcaAllocFrontierIdx? resB with
            | none => rw [hFI] at hCacheOkS'; cases hCacheOkS'
            | some fi =>
                rw [hFI] at hCacheOkS'; dsimp only at hCacheOkS' ⊢
                cases hRA : resB.functions.any (·.name == ResidentAllocator.rewindName) with
                | false => simp only [hRA, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hCacheOkS'; cases hCacheOkS'
                | true =>
                    simp only [hRA, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCacheOkS' ⊢
                    have hStRewMap : (stubFnsOf extImps).map (fun fn =>
                        if fn.name == ResidentAllocator.rewindName then
                          ResidentAllocator.cacheAwareRewindFunction fi (m2Stub.cacheGlobalCount + m2Stub.globals.size)
                        else fn) = stubFnsOf extImps := by
                      apply Array.ext (by simp); intro i h1 h2; simp only [Array.getElem_map]
                      have hZ := hStubZero _ (Array.getElem_mem_toList h2)
                      have h4 : coreFamilyOfName ResidentAllocator.rewindName = 4 := by decide +kernel
                      have hNe : ((stubFnsOf extImps)[i].name == ResidentAllocator.rewindName) = false :=
                        beq_false_of_ne (fun h => by rw [h] at hZ; omega)
                      simp [hNe]
                    refine ⟨_,
                      rewPref.map (fun fn => if fn.name == ResidentAllocator.rewindName then
                          ResidentAllocator.cacheAwareRewindFunction fi (m2Stub.cacheGlobalCount + m2Stub.globals.size)
                        else fn),
                      (rewNew2 ++ persistence ++ wraps.toArray).map (fun fn =>
                        if fn.name == ResidentAllocator.rewindName then
                          ResidentAllocator.cacheAwareRewindFunction fi (m2Stub.cacheGlobalCount + m2Stub.globals.size)
                        else fn), rfl, ?_, ?_, by simp [rewPref], by simp [rewNew2], rfl,
                      by rw [← hCacheOkS']; exact hColEq,
                      by rw [← hCacheOkS']; simp only [resA, resB, hExpEq],
                      by rw [← hCacheOkS'],
                      by rw [← hCacheOkS']; exact hInitEq,
                      by rw [← hCacheOkS'],
                      by rw [← hCacheOkS']; exact hDataEq,
                      by rw [← hCacheOkS']; exact hCDEq,
                      by rw [← hCacheOkS']; exact hCDescEq⟩
                    · simp only [resA, hFnsA0, Array.map_append]
                    · rw [← hCacheOkS']; simp only [resB, hFnsB0, Array.map_append, hStRewMap]
          · simp only [hNeedFl, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCacheOkS' ⊢
            refine ⟨resA, rewPref, rewNew2 ++ persistence ++ wraps.toArray, rfl, hFnsA0,
              by rw [← hCacheOkS']; exact hFnsB0, by simp [rewPref], by simp [rewNew2], rfl,
              by rw [← hCacheOkS']; exact hColEq,
              by rw [← hCacheOkS']; simp only [resA, resB, hExpEq],
              by rw [← hCacheOkS'],
              by rw [← hCacheOkS']; exact hInitEq,
              by rw [← hCacheOkS'],
              by rw [← hCacheOkS']; exact hDataEq,
              by rw [← hCacheOkS']; exact hCDEq,
              by rw [← hCacheOkS']; exact hCDescEq⟩
        obtain ⟨m3, pref3, tail3, hM3Fin, hM3FnsA, hM3FnsB, hPrefSz, hTail3Sz, hM3Imps, hM3RtEq, hM3ExpEq, hM3GlobEq,
          hM3InitEq, hM3MemEq, hM3DataEq, hM3CDEq, hM3CDescEq⟩ := hFin
        have hM3Ok : ResidentCache.internalizeCacheSets m2 false = .ok m3 := by
          unfold ResidentCache.internalizeCacheSets
          have hCGC2 : m2.cacheGlobalCount = m2Stub.cacheGlobalCount := by unfold Module.cacheGlobalCount; rw [hInitEq]
          simp only [Bool.false_eq_true, ↓reduceIte, hMemEq, hMemS, hMemRefl, hRtEq, hOpsEmpty, hFrontAny,
            hRetEq, hCGC2, hGlobEq, hCDescEq, hWraps, hExtFiltA, Bind.bind, Except.bind, pure, Except.pure]
          have hAnyObjEq : ∀ (p q : RuntimeOp → Bool),
              (∀ op, p op = match op with | .cacheSet _ v => v.isObjectLike | _ => false) →
              (∀ op, q op = match op with | .cacheSet _ v => v.isObjectLike | _ => false) →
              (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any p =
              (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any q := by
            intro p q hp hq; congr 1; funext op; rw [hp, hq]
          split
          · next hT =>
              rw [Bool.and_eq_true] at hT
              rw [Bool.and_eq_false_iff] at hNeedPFalse
              rcases hNeedPFalse with hL | hR
              · rw [hAnyObjEq _ (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false)
                  (fun op => by cases op <;> rfl) (fun _ => rfl), hL] at hT
                exact absurd hT.1 Bool.false_ne_true
              · rw [hR] at hT; exact absurd hT.2 Bool.false_ne_true
          · split
            · next nm hFindM2 =>
                exfalso
                have hIn := List.mem_of_find?_eq_some hFindM2
                have hRes2 := List.find?_some (p := rcaReserved m2) hFindM2
                have hEqBool := hAnyObjEq
                  (fun a => match a with | .cacheSet _ value => value.isObjectLike | _ => false)
                  (fun operation => match operation with | .cacheSet _ value => value.isObjectLike | _ => false)
                  (fun op => by cases op <;> rfl) (fun op => by cases op <;> rfl)
                have hInS : nm ∈ ((if ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any fun operation =>
                      match operation with | .cacheSet _ value => value.isObjectLike | _ => false) = true
                    then [rcaMarkPersistentName] else []) ++
                    List.map (fun x => x.2) (List.map (fun x => (x.1, ResidentCache.cacheSetName x.2))
                      (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx)) := by
                  rw [List.mem_append] at hIn ⊢
                  rcases hIn with hL | hR
                  · left
                    split at hL
                    · next hC =>
                        have hC1 : (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any
                            (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false) = true := by
                          rw [hAnyObjEq _ (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false)
                            (fun op => by cases op <;> rfl) (fun _ => rfl)] at hC
                          exact hC
                        have hC2 : ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any fun operation =>
                            match operation with | .cacheSet _ value => value.isObjectLike | _ => false) = true := by
                          rw [hAnyObjEq _ (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false)
                            (fun op => by cases op <;> rfl) (fun _ => rfl)]
                          exact hC1
                        simp only [hC2, ↓reduceIte]; exact hL
                    · cases hL
                  · exact Or.inr hR
                have hFam : 1 ≤ coreFamilyOfName nm := by
                  rw [List.mem_append] at hInS
                  rcases hInS with hMP | hCS
                  · split at hMP
                    · simp only [List.mem_singleton] at hMP; subst hMP; decide +kernel
                    · cases hMP
                  · rw [List.mem_map] at hCS; obtain ⟨⟨_, y⟩, hy, hEqNm⟩ := hCS
                    rw [List.mem_map] at hy; obtain ⟨⟨_, idx⟩, _, hEq⟩ := hy
                    have hY : y = ResidentCache.cacheSetName idx := (Prod.mk.inj hEq).2.symm
                    rw [← hEqNm, hY, coreFamilyOfName_cacheSet idx]; omega
                have hResS : rcaReserved m2Stub nm = true := by rw [← hResEq nm hFam]; exact hRes2
                cases hFS : List.find? (rcaReserved m2Stub)
                    ((if ((m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any fun operation =>
                          match operation with | .cacheSet _ value => value.isObjectLike | _ => false) = true
                      then [rcaMarkPersistentName] else []) ++
                      List.map (fun x => x.2) (List.map (fun x => (x.1, ResidentCache.cacheSetName x.2))
                        (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx)) with
                | some nm' => exact hFindR nm' hFS
                | none =>
                    have hF := List.find?_eq_none.mp hFS nm hInS
                    rw [hResS] at hF; exact hF rfl
            · by_cases hObj : (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any
                  (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false) = true
              · simp only [hObj, ↓reduceIte] at hPers
                split
                · obtain ⟨mp, hMP, hPeq⟩ := except_bind_eq_ok hPers
                  cases hPeq; rw [hMP]; dsimp only
                  have hRetF : (fun a => rcaRetainedObjCache m2Stub a) = rcaRetainedObjCache m2Stub := rfl
                  rw [hRetF, ← hCDescEq]
                  cases hIdx : (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
                      then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
                  | none =>
                      rw [hIdx] at hM3Fin; dsimp only at hM3Fin ⊢
                      have hModEq : ({ m2 with
                          imports := (collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ #[mp] ++ wraps.toArray)).mapIdx runtimeImport ++ extImps
                          functions := m2.functions.map (rcaRewriteFn rews) ++ #[mp] ++ wraps.toArray
                          exports := rews.foldl (init := m2.exports) fun es p => Fir.Wasm.addUnique es p.2
                          runtimeOperations := collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ #[mp] ++ wraps.toArray)
                          memory := some ResidentRuntime.residentMemory
                          globals := m2Stub.globals } : Fir.Wasm.Module) = resA := by
                        dsimp only [resA]; rw [hIdx]
                      rw [hModEq]; exact hM3Fin
                  | some idx =>
                      rw [hIdx] at hM3Fin; dsimp only at hM3Fin ⊢
                      have hModEq : ({ m2 with
                          imports := (collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ #[mp] ++ wraps.toArray)).mapIdx runtimeImport ++ extImps
                          functions := m2.functions.map (rcaRewriteFn rews) ++ #[mp] ++ wraps.toArray
                          exports := rews.foldl (init := m2.exports) fun es p => Fir.Wasm.addUnique es p.2
                          runtimeOperations := collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ #[mp] ++ wraps.toArray)
                          memory := some ResidentRuntime.residentMemory
                          globals := m2Stub.globals.push { kind := .uint32, init := .i32 (rcaU32 Concrete.heapBase) } } : Fir.Wasm.Module) = resA := by
                        dsimp only [resA]; rw [hIdx]
                      rw [hModEq, hM3Fin]
                · next hF =>
                    exfalso; apply hF
                    rw [hAnyObjEq _ (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false)
                      (fun op => by cases op <;> rfl) (fun _ => rfl)]
                    exact hObj
              · simp only [hObj, Bool.false_eq_true, ↓reduceIte] at hPers
                split
                · next hT =>
                    exfalso; apply hObj
                    rw [hAnyObjEq _ (fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false)
                      (fun op => by cases op <;> rfl) (fun _ => rfl)] at hT
                    exact hT
                · cases hPers
                  have hRetF : (fun a => rcaRetainedObjCache m2Stub a) = rcaRetainedObjCache m2Stub := rfl
                  rw [hRetF, ← hCDescEq]
                  cases hIdx : (if (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
                      then some (m2Stub.cacheGlobalCount + m2Stub.globals.size) else none) with
                  | none =>
                      rw [hIdx] at hM3Fin; dsimp only at hM3Fin ⊢
                      have hModEq : ({ m2 with
                          imports := (collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ #[] ++ wraps.toArray)).mapIdx runtimeImport ++ extImps
                          functions := m2.functions.map (rcaRewriteFn rews) ++ #[] ++ wraps.toArray
                          exports := rews.foldl (init := m2.exports) fun es p => Fir.Wasm.addUnique es p.2
                          runtimeOperations := collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ #[] ++ wraps.toArray)
                          memory := some ResidentRuntime.residentMemory
                          globals := m2Stub.globals } : Fir.Wasm.Module) = resA := by
                        dsimp only [resA]; rw [hIdx]
                      rw [hModEq]; exact hM3Fin
                  | some idx =>
                      rw [hIdx] at hM3Fin; dsimp only at hM3Fin ⊢
                      have hModEq : ({ m2 with
                          imports := (collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ #[] ++ wraps.toArray)).mapIdx runtimeImport ++ extImps
                          functions := m2.functions.map (rcaRewriteFn rews) ++ #[] ++ wraps.toArray
                          exports := rews.foldl (init := m2.exports) fun es p => Fir.Wasm.addUnique es p.2
                          runtimeOperations := collectRuntimeOps (m2.functions.map (rcaRewriteFn rews) ++ #[] ++ wraps.toArray)
                          memory := some ResidentRuntime.residentMemory
                          globals := m2Stub.globals.push { kind := .uint32, init := .i32 (rcaU32 Concrete.heapBase) } } : Fir.Wasm.Module) = resA := by
                        dsimp only [resA]; rw [hIdx]
                      rw [hModEq, hM3Fin]
        have hM3SFnNd := firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff m3Stub).mp (ecValidateModuleParts hM3SVal).1).fnNamesNodup
        have hDisj3 : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ (m3.functions.map (·.name)).toList := by
          intro d hd hIn
          rw [hM3FnsB, Array.map_append, Array.map_append, Array.toList_append, Array.toList_append,
            List.nodup_append, List.nodup_append] at hM3SFnNd
          rw [hM3FnsA, Array.map_append, Array.toList_append, List.mem_append] at hIn
          have hInSt : d ∈ ((stubFnsOf extImps).map (·.name)).toList := by rw [stubFnsOf_names]; exact hd
          rcases hIn with hP | hT
          · exact hM3SFnNd.1.2.2 d hP d hInSt rfl
          · exact hM3SFnNd.2.2 d (List.mem_append.mpr (Or.inr hInSt)) d hT rfl
        have hExtDisjExp3 : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ m3.exports.toList := by
          intro d hd hIn
          have hInRes : d ∈ (rews.foldl (init := m2.exports) fun es p => Fir.Wasm.addUnique es p.2).toList := by
            have hExpE : m3.exports = rews.foldl (init := m2.exports) fun es p => Fir.Wasm.addUnique es p.2 := by
              rw [hM3ExpEq]
              by_cases hNF : (m2Stub.runtimeOperations.filter ResidentCache.isCacheSet).any (rcaRetainedObjCache m2Stub) = true
              · simp only [hNF, ↓reduceIte] at hCacheOkS'
                unfold rcaInstallCacheAwareRewind at hCacheOkS'
                cases h1 : rcaAllocFrontierIdx? resB with
                | none => rw [h1] at hCacheOkS'; cases hCacheOkS'
                | some fi =>
                    rw [h1] at hCacheOkS'; dsimp only at hCacheOkS'
                    cases h2 : resB.functions.any (·.name == ResidentAllocator.rewindName) with
                    | false => simp only [h2, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hCacheOkS'; cases hCacheOkS'
                    | true => simp only [h2, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCacheOkS'; rw [← hCacheOkS']; simp only [resB, hExpEq]
              · simp only [hNF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCacheOkS'
                rw [← hCacheOkS']; simp only [resB, hExpEq]
            rw [hExpE] at hIn; exact hIn
          have hFoldMem : ∀ (ls : List (RuntimeOp × Name)) (acc : Array Name),
              d ∈ (ls.foldl (fun es p => Fir.Wasm.addUnique es p.2) acc).toList →
              d ∈ acc.toList ∨ ∃ p ∈ ls, d = p.2 := by
            intro ls; induction ls with
            | nil => intro acc h; exact Or.inl h
            | cons p tl ih =>
                intro acc h; rw [List.foldl_cons] at h
                rcases ih _ h with hA | ⟨q, hq, rfl⟩
                · unfold Fir.Wasm.addUnique at hA
                  split at hA
                  · exact Or.inl hA
                  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hA
                    rcases hA with hOld | rfl
                    · exact Or.inl hOld
                    · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
                · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
          rcases hFoldMem rews m2.exports hInRes with hOld | ⟨p, hp, rfl⟩
          · exact hExtDisjExp2 d hd hOld
          · obtain ⟨q, _, hEq⟩ := List.mem_map.mp hp
            have h14 : coreFamilyOfName p.2 = 14 := by rw [← hEq]; exact coreFamilyOfName_cacheSet q.2
            obtain ⟨imp, himp, hD⟩ := List.mem_filterMap.mp (Array.toList_filterMap ▸ hd)
            have hZ := (hExtSafe imp himp p.2 hD).1; omega
        have hM3Val : validateModule m3 = .ok () :=
          (validateModule_stub_iff m3 m3Stub _ tail3 extImps
            hM3FnsA hM3FnsB hM3Imps hM3SImps hM3RtEq hM3ExpEq hM3InitEq hM3GlobEq
            hM3MemEq hM3DataEq hM3CDEq hM3CDescEq hExtValid hExtDisjExp3 hDisj3).mpr hM3SVal
        have hM3Cache : CacheGlobalsBacked m3 :=
          (cacheGlobalsBacked_stub_iff m3 m3Stub _ tail3 extImps hM3FnsA hM3FnsB hM3InitEq).mpr hM3SCache
        have hCGK3 : m3.cacheGlobalKinds = m3Stub.cacheGlobalKinds :=
          hCGK_of_stub m3 m3Stub _ tail3 hM3FnsA hM3FnsB hM3Imps hM3SImps hM3RtEq hM3InitEq hM3SVal
        have hMemOfS : ∀ f ∈ m3Stub.functions.toList, 1 ≤ coreFamilyOfName f.name → f ∈ m3.functions.toList := by
          intro f hf hPos
          rw [hM3FnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append] at hf
          rw [hM3FnsA, Array.toList_append, List.mem_append]
          rcases hf with (hP | hSt) | hT
          · exact Or.inl hP
          · have hZ := hStubZero f hSt; omega
          · exact Or.inr hT
        have hGetEq : ∀ {a b : Array Function} (h : a = b) (i : Nat) (h1 : i < a.size) (h2 : i < b.size),
            a[i]'h1 = b[i]'h2 := by intro a b h i h1 h2; subst h; rfl
        have hFns2AP : m2.functions = pref ++ newFns2 := hFns2A
        have hFns2BP : m2Stub.functions = pref ++ stubFnsOf extImps ++ newFns2 := hFns2B
        have hM3Sz : m3.functions.size ≥ m2.functions.size := by
          rw [hM3FnsA, hFns2AP]; simp only [Array.size_append]; omega
        have hM3IdxCorresp : ∀ i (h1 : i < m2.functions.size) (h2 : i < m3.functions.size),
            m3.functions[i].name = m2.functions[i].name ∧ m3.functions[i].signature = m2.functions[i].signature ∧
            (m2.functions[i].name ≠ ResidentAllocator.rewindName →
              (∀ x ∈ m2.functions[i].body, NoRuntimeOpInstr x) → m3.functions[i] = m2.functions[i]) := by
          intro i h1 h2
          by_cases hLt : i < pref.size
          · have h1S : i < m2Stub.functions.size := by rw [hFns2BP]; simp only [Array.size_append]; omega
            have h2S : i < m3Stub.functions.size := by rw [hM3FnsB]; simp only [Array.size_append]; omega
            have hEq2 : m2.functions[i] = m2Stub.functions[i]'h1S := by
              have hA : m2.functions[i] = pref[i]'hLt := by
                rw [hGetEq hFns2AP i h1 (hFns2AP ▸ h1), Array.getElem_append_left hLt]
              have hB : m2Stub.functions[i]'h1S = pref[i]'hLt := by
                rw [hGetEq hFns2BP i h1S (hFns2BP ▸ h1S), Array.getElem_append_left (by simp only [Array.size_append]; omega),
                  Array.getElem_append_left hLt]
              rw [hA, hB]
            have hEq3 : m3.functions[i] = m3Stub.functions[i]'h2S := by
              have hLt3 : i < pref3.size := hPrefSz ▸ hLt
              have hA : m3.functions[i] = pref3[i]'hLt3 := by
                rw [hGetEq hM3FnsA i h2 (hM3FnsA ▸ h2), Array.getElem_append_left hLt3]
              have hB : m3Stub.functions[i]'h2S = pref3[i]'hLt3 := by
                rw [hGetEq hM3FnsB i h2S (hM3FnsB ▸ h2S), Array.getElem_append_left (by simp only [Array.size_append]; omega),
                  Array.getElem_append_left hLt3]
              rw [hA, hB]
            rw [hEq2, hEq3]; exact hM3SPref i h1S h2S
          · have hGe : pref.size ≤ i := Nat.le_of_not_lt hLt
            have hOff : i - pref.size < newFns2.size := by rw [hFns2AP] at h1; simp only [Array.size_append] at h1; omega
            have h1S : pref.size + (stubFnsOf extImps).size + (i - pref.size) < m2Stub.functions.size := by
              rw [hFns2BP]; simp only [Array.size_append]; omega
            have h2S : pref.size + (stubFnsOf extImps).size + (i - pref.size) < m3Stub.functions.size := by
              rw [hM3FnsB]; simp only [Array.size_append]; omega
            have hEq2 : m2.functions[i] = m2Stub.functions[pref.size + (stubFnsOf extImps).size + (i - pref.size)]'h1S := by
              have hA : m2.functions[i] = newFns2[i - pref.size]'hOff := by
                rw [hGetEq hFns2AP i h1 (hFns2AP ▸ h1), Array.getElem_append_right hGe]
              have hB : m2Stub.functions[pref.size + (stubFnsOf extImps).size + (i - pref.size)]'h1S = newFns2[i - pref.size]'hOff := by
                rw [hGetEq hFns2BP _ h1S (hFns2BP ▸ h1S), Array.getElem_append_right (by simp only [Array.size_append]; omega)]
                congr 1; simp only [Array.size_append]; omega
              rw [hA, hB]
            have hEq3 : m3.functions[i] = m3Stub.functions[pref.size + (stubFnsOf extImps).size + (i - pref.size)]'h2S := by
              have hOff3 : i - pref3.size < tail3.size := by omega
              have hA : m3.functions[i] = tail3[i - pref3.size]'hOff3 := by
                rw [hGetEq hM3FnsA i h2 (hM3FnsA ▸ h2), Array.getElem_append_right (by omega)]
              have hB : m3Stub.functions[pref.size + (stubFnsOf extImps).size + (i - pref.size)]'h2S = tail3[i - pref3.size]'hOff3 := by
                rw [hGetEq hM3FnsB _ h2S (hM3FnsB ▸ h2S), Array.getElem_append_right (by simp only [Array.size_append, hPrefSz]; omega)]
                congr 1; simp only [Array.size_append, hPrefSz]; omega
              rw [hA, hB]
            rw [hEq2, hEq3]; exact hM3SPref _ h1S h2S
        have hM3NewFamA : ∀ i (h1 : m2.functions.size ≤ i) (h2 : i < m3.functions.size),
            1 ≤ coreFamilyOfName m3.functions[i].name := by
          intro i h1 h2
          have hSz2A : m2.functions.size = pref.size + newFns2.size := by rw [hFns2AP, Array.size_append]
          have hSz2B : m2Stub.functions.size = pref.size + (stubFnsOf extImps).size + newFns2.size := by
            rw [hFns2BP, Array.size_append, Array.size_append]
          have hSz3A : m3.functions.size = pref3.size + tail3.size := by rw [hM3FnsA, Array.size_append]
          have hSz3B : m3Stub.functions.size = pref3.size + (stubFnsOf extImps).size + tail3.size := by
            rw [hM3FnsB, Array.size_append, Array.size_append]
          have hIdxS : m2Stub.functions.size + (i - m2.functions.size) < m3Stub.functions.size := by omega
          have hAtEq : m3.functions[i] = m3Stub.functions[m2Stub.functions.size + (i - m2.functions.size)]'hIdxS := by
            have hOff : i - pref3.size < tail3.size := by omega
            have hA : m3.functions[i] = tail3[i - pref3.size]'hOff := by
              rw [hGetEq hM3FnsA i h2 (hM3FnsA ▸ h2), Array.getElem_append_right (by omega)]
            have hB : m3Stub.functions[m2Stub.functions.size + (i - m2.functions.size)]'hIdxS = tail3[i - pref3.size]'hOff := by
              rw [hGetEq hM3FnsB _ hIdxS (hM3FnsB ▸ hIdxS), Array.getElem_append_right (by simp only [Array.size_append]; omega)]
              congr 1; simp only [Array.size_append]; omega
            rw [hA, hB]
          rw [hAtEq]; exact hM3SNewFam _ (Nat.le_add_right _ _) hIdxS
        refine ⟨m3, floorPos?, hM3Ok, hM3Val, hM3Cache, hM3MemEq.trans hM3SMem, hM3Imps,
          hM3InitEq.trans (hM3SInits.trans hInitEq.symm),
          hM3CDEq.trans (hM3SCD.trans hCDEq.symm),
          hM3CDescEq.trans (hM3SCDesc.trans hCDescEq.symm),
          hM3DataEq.trans (hM3SDS.trans hDataEq.symm),
          hM3Sz, hM3IdxCorresp, hM3NewFamA,
          fun e he => hM3ExpEq ▸ hM3SExpSub e (hExpEq ▸ he),
          fun fn hfn => by
            apply hM3SFamFns fn
            rw [hM3FnsA, Array.toList_append, List.mem_append] at hfn
            rw [hM3FnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
            rcases hfn with hP | hT
            · exact Or.inl (Or.inl hP)
            · exact Or.inr hT,
          fun e he => hM3SFamExps e (hM3ExpEq ▸ he),
          fun op hop => by rw [hRtEq]; exact hM3SRtSpec op (hM3RtEq ▸ hop),
          hM3RtEq ▸ hM3SRtNd,
          hM3GlobEq ▸ hFrontLt3, hM3GlobEq ▸ hFrontGlob3,
          hMemOfS _ (by rw [hCGK3]; exact hFrontFn3) (by simp only [ResidentAllocator.frontierFunction]; decide +kernel),
          hMemOfS _ (by rw [hCGK3]; exact hSetFrontFn3) (by simp only [ResidentAllocator.setFrontierFunction]; decide +kernel),
          hMemOfS _ (by rw [hCGK3]; exact hAllocFn3) (by simp only [ResidentAllocator.allocateFunction]; decide +kernel),
          hMemOfS _ (by rw [hCGK3]; exact hRecFn3) (by simp only [ResidentAllocator.recycleFunction]; decide +kernel),
          hMemOfS _ (by rw [hCGK3]; exact hOomFn3) (by simp only [ResidentAllocator.oomTrapFunction]; decide +kernel),
          hMemOfS _ hOnceFn3 (by decide +kernel),
          let ⟨df, hDfS, hDfNm, hDfSig⟩ := hDecIn3
          ⟨df, hMemOfS df hDfS (by rw [hDfNm]; decide +kernel), hDfNm, hDfSig⟩, ?_⟩
        cases floorPos? with
        | none => exact hMemOfS _ (by rw [hCGK3]; exact hRewind3) (by simp only [ResidentAllocator.rewindFunction]; decide +kernel)
        | some fp =>
            exact ⟨hM3GlobEq ▸ hRewind3.1, hRewind3.2.1, hM3GlobEq ▸ hRewind3.2.2.1,
              hMemOfS _ (by rw [hCGK3]; exact hRewind3.2.2.2) (by simp only [ResidentAllocator.cacheAwareRewindFunction]; decide +kernel)⟩

end Fir.Compiler.LinkCoverageGeneral
