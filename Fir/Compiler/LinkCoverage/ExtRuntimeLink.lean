import Fir.Compiler.LinkCoverage.Plan1Ext

/-!
# First-batch validation after in-place import replacement

Validate the module produced by the actual open plan. The checked
comparison pass still has all its stubs. The cache step only needs
stubs for the imports that remain after installing the tag helper.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal Provider

namespace TagCoverage
open ResidentRuntime

theorem no_calls (d : Name) : tagFn.body.any (rcsInstructionCalls (.declaration d)) = false := by
  obtain ⟨flow,run⟩ := checkInstructions_ok_of_validateFunction coreMemRefModule tagFn
    (checked coreMemRefModule rfl)
  apply Plan1Witness.no_call_of_checked d _ run
  change coreMemRefModule.checkIndex.callSignature? (.declaration d) = none
  rw [(checkIndex_eq_of_runtimeImports coreMemRefModule rfl (by simp [coreMemRefModule])).2.1]
  rfl

variable {xs : Array Fir.Wasm.Import} {m : Fir.Wasm.Module} {pre before after : Array Function}

theorem Change.retain (h : Change xs before after) (fns : m.functions = pre ++ before) :
    ∀ f ∈ m.functions.toList, f ∈ (deliver m xs pre after).functions.toList := by
  intro f hf
  rw [fns, Array.toList_append, List.mem_append] at hf
  rw [deliver, Array.toList_append, List.mem_append]
  exact hf.imp_right (h.members f)

theorem Change.from_old (h : Change xs before after) (fns : m.functions = pre ++ before) :
    ∀ f ∈ (deliver m xs pre after).functions.toList, f ∈ m.functions.toList ∨ f = tagFn := by
  intro f hf
  simp only [deliver, Array.toList_append, List.mem_append] at hf
  rw [fns, Array.toList_append, List.mem_append]
  rcases hf with old | new
  · exact .inl (.inl old)
  · exact (h.origin _ new).imp_left Or.inr

theorem Change.needed (h : Change xs before after) (fns : m.functions = pre ++ before)
    (needed : Plan1Witness.Needed xs m) :
    Plan1Witness.Needed (remaining xs) (deliver m xs pre after) := by
  intro f hf d hd used
  rcases h.from_old fns f hf with old | rfl
  · apply needed _ old d _ used
    rw [Array.toList_filterMap] at hd ⊢
    obtain ⟨i,hi,decl⟩ := List.mem_filterMap.mp hd
    exact List.mem_filterMap.mpr ⟨i,(remaining_iff.mp hi).1,decl⟩
  · rw [no_calls] at used; cases used

theorem Change.positive (h : Change xs before after) (fns : m.functions = pre ++ before)
    (pos : ∀ i, pre.size ≤ i → ∀ hi : i < m.functions.size, 1 ≤ coreFamilyOfName m.functions[i].name)
    (i : Nat) (le : pre.size ≤ i) (hi : i < (deliver m xs pre after).functions.size) :
    1 ≤ coreFamilyOfName (deliver m xs pre after).functions[i].name ∨
    (deliver m xs pre after).functions[i].name = name := by
  change i < (pre ++ after).size at hi
  simp only [deliver, Array.getElem_append_right le]
  have lt : i - pre.size < after.size := by rw [Array.size_append] at hi; omega
  rcases h.origin _ (Array.getElem_mem_toList lt) with old | tag
  · obtain ⟨j,hj,eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp old)
    have earlier := pos (pre.size + j) (by omega) (by rw [fns, Array.size_append]; omega)
    left
    simpa [fns,Array.getElem_append_right,eq] using earlier
  · right; rw [tag]; rfl

theorem module_form {a : Fir.Wasm.Module} (v : validateModule a = .ok ())
    (imps : a.imports = a.runtimeOperations.mapIdx runtimeImport ++ xs) (valid : ValidExtImps xs) :
    Form a xs := by
  have facts := (moduleShapeFacts_iff _).mp (ecValidateModuleParts v).1
  have nd := firstDuplicateIndexed?_none_nodup _ facts.declNamesNodup
  rw [Array.toList_append, imps, Array.toList_filterMap, Array.toList_append, List.filterMap_append,
    ImportFacts.runtime_no_decls, List.nil_append, ← Array.toList_filterMap] at nd
  exact ⟨imps,valid,firstDuplicateIndexed?_none_nodup _ facts.fnNamesNodup,
    fun d hd h => (List.nodup_append.mp nd).2.2 d hd d h rfl⟩

theorem plan
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hCache : CacheGlobalsBacked m)
    (hModName : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, imp.moduleName ≠ "fir")
    (hExtSafe : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, ∀ d, imp.declaration? = some d → Admissible m d imp.signature)
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hNoProbe : ∀ fn ∈ m.functions.toList, fn.name ≠ rlRewriteProbeName)
    (hExpNoMem : m.exports.any (·.toString == "memory") = false)
    (hMem : m.memory = none ∨ m.memory = some ResidentRuntime.residentMemory)
    (hNoGTLoc : ∀ fn ∈ m.functions.toList,
      (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
      (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false))
    (eligible : Eligible m) (checks : ProviderChecks m) :
    DescriptorBounds m ∧
    let extImps := remaining (externals m)
    let batch1 : Array ResidentLinker.Step :=
      (if m.runtimeOperations.contains .getTag then #[.getTag] else #[]) ++
      (if m.runtimeOperations.contains .isShared then #[.isShared] else #[]) ++
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters]
    ∃ m2 : Fir.Wasm.Module,
      rlApplyPersistentPlan batch1 m = .ok m2 ∧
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
      (∀ i (h1 : i < m.functions.size) (h2 : i < m2.functions.size),
        m2.functions[i].name = m.functions[i].name ∧ m2.functions[i].signature = m.functions[i].signature ∧
        ((∀ j ∈ m.functions[i].body, NoRuntimeOpInstr j) → m2.functions[i] = m.functions[i])) ∧
      (∀ i (_h1 : m.functions.size ≤ i) (h2 : i < m2.functions.size),
        1 ≤ coreFamilyOfName m2.functions[i].name ∨ m2.functions[i].name = name) ∧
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
  obtain ⟨bounds,a,_,⟨pre,tail,actual,sz,fns,change,ok⟩,_,needed,v,cache,mem,imps,valid,
    init,cd,cde,ds,size,_,_,_,_,_,_,_,_,_,_,_,_,pref,pos,exp,alloc,bound,eb,ops,nd,
    front,lt,glob,fam,inc,dec⟩ :=
    plan1_with_provider_checks m hVal hCache hModName hExtSafe hSrcZero hNoProbe hExpNoMem
      hMem hNoGTLoc eligible checks
  refine ⟨bounds, ?_⟩
  intro extImps batch1
  let out := deliver a (externals m) pre actual
  have p := module_form v imps valid
  have vo : validateModule out = .ok () := change.valid fns p v mem
  have retain : ∀ f ∈ a.functions.toList, f ∈ out.functions.toList := change.retain fns
  refine ⟨out,ok,(fun hi hf hg => change.needed fns (needed hi hf hg)),vo,
    change.cache fns cache,mem,rfl,valid.filter_subset _,init,cd,cde,ds,?_,?_,?_,
    exp,alloc,?_,eb,ops,nd,front,lt,glob,?_,retain _ inc,?_⟩
  · simp [out,deliver,sz]
  · intro i hi ho
    have ha := pref i hi (Nat.lt_of_lt_of_le hi size)
    have lt : i < pre.size := sz.symm ▸ hi
    have eq : out.functions[i] = a.functions[i]'(Nat.lt_of_lt_of_le hi size) := by
      simp only [out,deliver,fns,Array.getElem_append_left lt]
    rw [eq]; exact ha
  · intro i le hi
    exact change.positive fns (by rw [sz]; exact pos) i (by rw [sz]; exact le) hi
  · intro f hf
    rcases change.from_old fns f hf with old | rfl
    · exact bound f old
    · exact Nat.le_trans (Nat.le_of_eq zero) (by decide)
  · intro f hf
    apply retain
    apply fam
    have eq : out.cacheGlobalKinds.size = a.cacheGlobalKinds.size := by
      rw [Module.cacheGlobalKinds_size_of_validateModule vo,Module.cacheGlobalKinds_size_of_validateModule v]
      rfl
    rw [← eq]; exact hf
  · obtain ⟨f,hf,rest⟩ := dec
    exact ⟨f,retain f hf,rest⟩

/-- Run the cache step with stubs only for the remaining imports. -/
theorem cache
    (m2 : Fir.Wasm.Module) (frontPos : Nat)
    (extImps : Array Fir.Wasm.Import)
    (hExtValid : ValidExtImps extImps)
    (hExtSafe : ∀ imp ∈ extImps.toList, ∀ d, imp.declaration? = some d → SafePlan1ExtName d)
    (hImps2A : m2.imports = m2.runtimeOperations.mapIdx runtimeImport ++ extImps)
    (hValS : validateModule m2 = .ok ())
    (hCacheS : CacheGlobalsBacked m2)
    (hMemS : m2.memory = some ResidentRuntime.residentMemory)
    (hFamFnsS : ∀ fn ∈ m2.functions.toList, coreFamilyOfName fn.name ≤ 13)
    (hFamExpsS : ∀ e ∈ m2.exports.toList, coreFamilyOfName e ≤ 13)
    (hCD : m2.closureDescriptors.size < UInt32.size)
    (hCDS : ∀ d ∈ m2.closureDescriptors, d.size < UInt32.size)
    (hFrontLt : frontPos < m2.globals.size)
    (hFrontGlob : m2.globals[frontPos]? = some rprHeapStartGlobal)
    (hAllocIn : ∀ f ∈ (ResidentAllocator.functions (m2.cacheGlobalKinds.size + frontPos)).toList, f ∈ m2.functions.toList)
    (hOnceIn : rrcIncOnceFn ∈ m2.functions.toList)
    (hDecIn : ∃ df ∈ m2.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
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
  let stub := stubModuleOf m2
  have p := module_form hValS hImps2A hExtValid
  have fresh : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ m2.exports.toList := by
    intro d hd he
    exact p.disjoint d hd (((moduleShapeFacts_iff _).mp (ecValidateModuleParts hValS).1).exportsInFns d he)
  have fns : stub.functions = m2.functions ++ stubFnsOf extImps := by
    change m2.functions ++ stubFnsOf (externals m2) = _
    rw [p.external_eq]
  have v : validateModule stub = .ok () :=
    (validateModule_stub_iff m2 stub m2.functions #[] extImps
      (by simp) (by simp [fns]) hImps2A rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hExtValid fresh p.disjoint).mp hValS
  have c : CacheGlobalsBacked stub :=
    (cacheGlobalsBacked_stub_iff m2 stub m2.functions #[] extImps
      (by simp) (by simp [fns]) rfl).mp hCacheS
  have all : ∀ f ∈ m2.functions.toList, f ∈ stub.functions.toList := by
    intro f hf; rw [fns, Array.toList_append]; exact List.mem_append_left _ hf
  have size : stub.cacheGlobalKinds.size = m2.cacheGlobalKinds.size := by
    rw [Module.cacheGlobalKinds_size_of_validateModule v,Module.cacheGlobalKinds_size_of_validateModule hValS]
    rfl
  refine cacheSets_ok_of_plan1_with_exts m2 stub m2.functions.size frontPos extImps #[] hExtValid hExtSafe
    (by simp) (by simp [fns]) hImps2A rfl rfl rfl rfl rfl rfl rfl rfl rfl fresh v c hMemS
    ?_ hFamExpsS hCD hCDS hFrontLt hFrontGlob ?_ (all _ hOnceIn) ?_
  · intro f hf
    rw [fns, Array.toList_append, List.mem_append] at hf
    rcases hf with old | added
    · exact hFamFnsS f old
    obtain ⟨i,hi,d,decl,rfl⟩ := (stubFnsOf_mem_iff extImps f).mp added
    exact Nat.le_trans (Nat.le_of_eq (hExtSafe _ hi _ decl).1) (by decide)
  · intro f hf; rw [size] at hf; exact all f (hAllocIn _ hf)
  · obtain ⟨f,hf,rest⟩ := hDecIn; exact ⟨f,all f hf,rest⟩

end TagCoverage
end Fir.Compiler.LinkCoverageGeneral
