import Batteries.Tactic.OpenPrivate
import Fir.Compiler.RuntimeOps
import FirTalos.Binary.HostedStoreStart
import FirTalos.Binary.HostedClosureMatches
import FirTalos.Binary.HelperStays

/-!
# Compiler-derived `ClosureGlobalsIdle` and first-call `.closureMatches` transport

Derives `ClosureGlobalsIdle` on every cache-free compiled binary artifact
(`compileBinaryArtifact program entries = .ok art` with `art.source.initializers = #[]`)
directly from the actual compiler (`lowerWithTailCalls`, `BinaryNames.prepare`,
`ResidentPanicReport.link`, `ResidentLinker.linkModule`,
`ResidentRuntime.installClosureApplicationGlobals`,
`ResidentRuntime.existingClosureApplicationGlobals`,
`ResidentDeadCode.pruneToExports`, `ResidentPanicReport.reserveRange`),
`binaryInitialStore`, and `compiled_hostedStoreRel_start`:

1. **Exact cache-free global layout (`compiled_cacheFree_globals_shape`):**
   - `art.linked.initializers = #[]` and `art.linked.cacheGlobalKinds = #[]`,
   - `HeapStart art.linked 0` and `∀ k, HeapStart art.linked k → k = 0`,
   - `art.linked.globals` is either `#[{ kind := .uint32, init := .i32 66568 }]`
     or `#[{ kind := .uint32, init := .i32 66568 }, { kind := .tobject, init := .i32 0 },
     { kind := .uint32, init := .i32 0 }]`.
2. **Exact closure-application global placement (`compiled_cacheFree_closureApp_globals`):**
   Whenever `art.source.runtimeOperations` contains a `.closureMatches` operation:
   - `art.linked.globals = #[{ kind := .uint32, init := .i32 66568 },
     { kind := .tobject, init := .i32 0 }, { kind := .uint32, init := .i32 0 }]`,
   - For any `tfSym ∈ art.linked.functions` emitted by
     `takeClosureApplicationFunction art.linked.closureDescriptors ⟨objGlobal, remGlobal⟩ recycle`,
     `takeClosureApplicationFunction art.linked.closureDescriptors ⟨1, 2⟩ recycle = .ok tfSym`
     unconditionally, and `objGlobal = 1 ∧ remGlobal = 2` whenever
     `0 < art.linked.closureDescriptors.size`.
3. **Zero-assumption `ClosureGlobalsIdle` (`compiled_cacheFree_closureGlobalsIdle`,
   `compiled_cacheFree_closureGlobalsIdle_of_installed`):**
   Derives ALL fields of `ClosureGlobalsIdle` (`objZero`, `remInBounds`,
   `objNeFront`, `remNeFront`, `objNeRem`, `objSeparate`, `remSeparate`) with
   zero assumed initial global values and zero assumed disjointness.
4. **First-call consumers (`compiled_cacheFree_first_closureMatches_return`,
   `compiled_cacheFree_first_closureMatches_walk`):**
   Combine `compiled_hostedStoreRel_start`, `compiled_cacheFree_closureGlobalsIdle`,
   derived `closureDispatch.toList.Nodup`, and `BinaryModel.translated_emitted`
   directly into `closureMatches_hostedStoreRel_mismatch_or_persistent_return`
   and `closureMatches_hostedStoreRel_mismatch_or_persistent_walk`, keeping only
   the explicit pointwise `ClosureJustified` and persistence premises.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm
open Fir.Wasm.Concrete hiding retainClosureCapture
open Fir.Wasm.Concrete.SpecHeap hiding offset
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives Fir.Compiler.Coverage
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledTransport FirTalos.Binary.CompiledDecode
open FirTalos.Binary.BinaryPureBridge FirTalos.Binary.Endless FirTalos.Linker
open FirTalos.Binary.CompiledAbi
open Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentRuntime (isClosureMatch)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)

open private boundOk from FirTalos.HostedAdapterCoverage
open private list_mapM_getElem? from FirTalos.HostedBackend
open private lowerWithTailCalls_empty_storage from FirTalos.Binary.BinaryScalarContract
open private binaryInitialStore_eq_of_blocks from FirTalos.Binary.HostedStoreStart
open private step_preserves_data_and_init applySteps_preserves_data_and_init
  applyStepsPlanned_append_nonMat boundsFunctions_names_list
  from FirTalos.Binary.BinaryPureBridge
open private applyStep applySteps applyPersistentPlan applyStepsPlanned
  requiresMaterializedBodies isTailCallStep helperTailCalls sourceTailCalls
  availableCallSiteRewrites rewriteProbeName rewriteProbeLabel
  from Fir.Wasm.Emit.ResidentLinker
open private routeOne from Fir.Wasm.Emit.CachedExport
open private installPanic heapStartGlobal allocatorGlobals? AllocatorGlobals
  AllocatorGlobals.frontier boundedRewind
  from Fir.Wasm.Emit.ResidentPanicReport
open private validateModuleShapeWithIndex firstDuplicateIndexed?
  firstDuplicateIndexed?_none_nodup
  from Fir.Wasm.Validate
open private ClosureApplicationGlobals ClosureApplicationGlobals.mk
  ClosureApplicationGlobals.object ClosureApplicationGlobals.remaining
  closureApplicationGlobalDecls isClosureApplicationOperation
  installClosureApplicationGlobals existingClosureApplicationGlobals
  takeClosureApplicationName takeClosureApplicationFunction
  closureMatchFunction closureDescriptorApplicationBody
  beginClosureApplication retainClosureCaptures retainClosureCapture
  projectedCaptureCount checkedClosureWord clearClosureApplication
  liveClosureBody closureHeapBody offset equalsConst loadFlags requireFlag
  internalizeOperationsUnchecked internalizeOperation
  internalizeOperationUnchecked internalizeOperationWithCallSiteRewrites
  RuntimeBinding RuntimeBinding.operation RuntimeBinding.name RuntimeBinding.function
  validateInput validateOutput getTagCallSiteRewrite
  rewriteRuntimeInstruction rewriteRuntimeFunction
  rewriteRuntimeInstructionBatch
  from Fir.Wasm.Emit.ResidentRuntime
open private retainedObjectCache from Fir.Wasm.Emit.ResidentCache
open private remapGlobalIndex from Fir.Wasm.Emit.ResidentDeadCode
open private specializeCheckedDecrementInstructions from Fir.Wasm.Emit.ResidentRelease
open private rewriteInstructions rewriteInstruction rewriteFunction
  RefinementState RefinementState.function refineFunctionLocalsOnce
  from Fir.Wasm.Emit.ResidentCallSite
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall from Fir.Wasm.Emit.TailCall
open private operation rewrite from Fir.Wasm.Emit.BinaryNames

/-! ## 1. Validation helpers (unique function names, `Nodup` dispatch, runtime-op agreement) -/

private theorem validateModule_facts {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    (m.functions.map (·.name)).toList.Nodup ∧
    m.closureDispatch.toList.Nodup ∧
    m.runtimeOperations = Fir.Wasm.collectRuntimeOps m.functions := by
  unfold Fir.Wasm.validateModule at hValid
  obtain ⟨_, hShape, _⟩ := boundOk hValid
  unfold validateModuleShapeWithIndex at hShape
  dsimp only at hShape
  cases hFnDup : firstDuplicateIndexed? (m.functions.map (·.name)) with
  | some _ => rw [hFnDup] at hShape; cases hShape
  | none =>
      rw [hFnDup] at hShape; dsimp only at hShape
      cases hDispDup : firstDuplicateIndexed? m.closureDispatch with
      | some _ => rw [hDispDup] at hShape; cases hShape
      | none =>
          rw [hDispDup] at hShape; dsimp only at hShape
          cases hDescDup : firstDuplicateIndexed? m.closureDescriptors with
          | some _ => rw [hDescDup] at hShape; cases hShape
          | none =>
              rw [hDescDup] at hShape; dsimp only at hShape
              obtain ⟨_, _, hShape⟩ := boundOk hShape
              cases hOrd : (m.runtimeOperations == Fir.Wasm.collectRuntimeOps m.functions) with
              | false => rw [hOrd] at hShape; cases hShape
              | true =>
                  exact ⟨firstDuplicateIndexed?_none_nodup _ hFnDup,
                    firstDuplicateIndexed?_none_nodup _ hDispDup,
                    eq_of_beq hOrd⟩

private theorem unique_function_of_valid {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    {f g : Fir.Wasm.Function} (hf : f ∈ m.functions) (hg : g ∈ m.functions)
    (hName : f.name = g.name) : f = g := by
  have hNodup := (validateModule_facts hValid).1
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hf
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hg
  have hEqIdx : i = j := by
    have hNodupList := List.pairwise_iff_getElem.mp hNodup
    by_contra hNe
    have hLtI : i < (m.functions.map (·.name)).toList.length := by simpa using hi
    have hLtJ : j < (m.functions.map (·.name)).toList.length := by simpa using hj
    rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
    · have h := hNodupList i j hLtI hLtJ hLt
      simp only [Array.getElem_toList, Array.getElem_map] at h
      exact h hName
    · have h := hNodupList j i hLtJ hLtI hGt
      simp only [Array.getElem_toList, Array.getElem_map] at h
      exact h hName.symm
  subst hEqIdx; rfl

private theorem findFunctionIndex_of_mem_valid {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ()) (hClosed : m.imports = #[])
    {f : Fir.Wasm.Function} (hf : f ∈ m.functions) :
    ∃ idx, m.functions[idx]? = some f ∧
      FirTalos.callIndex? m (.declaration f.name) = some idx := by
  obtain ⟨idx, hLt, hEq⟩ := Array.mem_iff_getElem.mp hf
  refine ⟨idx, by rw [Array.getElem?_eq_getElem hLt, hEq], ?_⟩
  have hImp : FirTalos.findImportTarget? m (.declaration f.name) = none := by
    simp [FirTalos.findImportTarget?, hClosed]
  have hFn : FirTalos.findFunctionTarget? m f.name = some idx := by
    unfold FirTalos.findFunctionTarget?
    have hFind : m.functions.findIdx? (·.name == f.name) = some idx := by
      rw [Array.findIdx?_eq_some_iff_getElem]
      refine ⟨hLt, by simp [hEq], fun j hJLt => ?_⟩
      have hJMem : m.functions[j] ∈ m.functions := Array.getElem_mem (Nat.lt_trans hJLt hLt)
      have hNe : m.functions[j].name ≠ f.name := by
        intro hSame
        have hF := unique_function_of_valid hValid hJMem hf hSame
        have hNodup := (validateModule_facts hValid).1
        have hPair := List.pairwise_iff_getElem.mp hNodup j idx
          (by simpa using Nat.lt_trans hJLt hLt) (by simpa using hLt) hJLt
        simp only [Array.getElem_toList, Array.getElem_map] at hPair
        exact hPair (by rw [hF, hEq])
      simp [hNe]
    simp [hFind, hClosed]
  simp [FirTalos.callIndex?, hImp, hFn]

private theorem mapM_getElem?_of_getElem? {ε α β : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (hMap : xs.mapM f = .ok ys)
    {idx : Nat} {x : α} (hAt : xs[idx]? = some x) :
    ∃ y, f x = .ok y ∧ ys[idx]? = some y := by
  induction xs generalizing ys idx with
  | nil => simp at hAt
  | cons hd tl ih =>
      rw [List.mapM_cons] at hMap
      obtain ⟨y, hy, hMap⟩ := boundOk hMap
      obtain ⟨zs, hzs, hMap⟩ := boundOk hMap
      cases hMap
      cases idx with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
          subst hAt; exact ⟨y, hy, rfl⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at hAt ⊢
          exact ih hzs hAt

/-! ## 2. Exact cache-free global array layout through `compileBinaryArtifact` -/

/-- Resident global declaration for the active closure-application object slot. -/
def closureObjDecl : Fir.Wasm.GlobalDecl := { kind := .tobject, init := .i32 0 }

/-- Resident global declaration for the active closure-application remaining-count slot. -/
def closureRemDecl : Fir.Wasm.GlobalDecl := { kind := .uint32, init := .i32 0 }

/-- Possible `module.globals` arrays after `.allocator` on a cache-free module
before `ResidentPanicReport.reserveRange`. -/
private def PreReserveCacheFreeGlobals (gs : Array Fir.Wasm.GlobalDecl) : Prop :=
  gs = #[heapStartGlobal] ∨ gs = #[heapStartGlobal, closureObjDecl, closureRemDecl]

/-- Possible `art.linked.globals` arrays after `ResidentPanicReport.reserveRange`
on a cache-free compiled artifact. -/
def CacheFreeLinkedGlobals (gs : Array Fir.Wasm.GlobalDecl) : Prop :=
  gs = #[{ kind := .uint32, init := .i32 66568 }] ∨
  gs = #[{ kind := .uint32, init := .i32 66568 }, closureObjDecl, closureRemDecl]

private theorem route_of_empty_init {m out : Fir.Wasm.Module} {exports : Array Name}
    (hInit : m.initializers = #[])
    (ok : CachedExport.route m exports = .ok out) : out = m := by
  unfold CachedExport.route at ok
  rw [← Array.foldlM_toList] at ok
  generalize exports.toList = names at ok
  induction names generalizing m with
  | nil => cases ok; rfl
  | cons n ns ih =>
      rw [List.foldlM_cons] at ok
      obtain ⟨mid, h1, h2⟩ := boundOk ok
      have hMid : mid = m := by
        unfold routeOne at h1
        simp only [hInit, Array.findIdx?_empty, pure, Except.pure,
          Except.ok.injEq] at h1
        exact h1.symm
      subst hMid
      exact ih hInit h2

private theorem allocator_step_globals {m out : Fir.Wasm.Module}
    (hGlob : m.globals = #[])
    (ok : applyStep false .allocator m = .ok out) :
    out.globals = #[heapStartGlobal] ∧ out.initializers = m.initializers ∧
    out.runtimeOperations = m.runtimeOperations ∧
    (∀ f ∈ m.functions, f ∈ out.functions) := by
  unfold applyStep at ok
  replace ok := transform_ok ok
  unfold ResidentAllocator.install at ok
  peel ok
  all_goals
    cases ok
    rw [hGlob]
    exact ⟨rfl, rfl, rfl, fun f hf => Array.mem_append.mpr (.inl hf)⟩

private theorem internalizeOperationsUnchecked_preserves_globals_init
    {bindings : Array RuntimeBinding} {m out : Fir.Wasm.Module}
    (ok : internalizeOperationsUnchecked bindings m = .ok out) :
    out.globals = m.globals ∧ out.initializers = m.initializers := by
  unfold internalizeOperationsUnchecked at ok
  split at ok
  · cases ok; exact ⟨rfl, rfl⟩
  · simp only [Bind.bind, Except.bind] at ok
    repeat' first
      | split at ok
      | (cases ok; done)
    all_goals
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      rw [← ok]; exact ⟨rfl, rfl⟩

private theorem closureProjections_step_globals {m out : Fir.Wasm.Module}
    (hGlob : m.globals = #[heapStartGlobal])
    (ok : applyStep false .closureProjections m = .ok out) :
    ((m.runtimeOperations.any isClosureApplicationOperation = true ∧
        out.globals = #[heapStartGlobal, closureObjDecl, closureRemDecl]) ∨
      (m.runtimeOperations.any isClosureApplicationOperation = false ∧
        out.globals = #[heapStartGlobal])) ∧
    out.initializers = m.initializers := by
  unfold applyStep at ok
  replace ok := transform_ok ok
  unfold ResidentRuntime.internalizeClosureProjections at ok
  cases hHas : m.runtimeOperations.any isClosureApplicationOperation with
  | true =>
      dsimp only at ok
      rw [hHas] at ok
      simp only [↓reduceIte] at ok
      peel ok
      unfold validateOutput at ok
      cases ok
      obtain ⟨hG, hI⟩ := internalizeOperationsUnchecked_preserves_globals_init (by assumption)
      exact ⟨.inl ⟨rfl, by rw [hG]; simp [installClosureApplicationGlobals, hGlob, closureApplicationGlobalDecls, closureObjDecl, closureRemDecl]⟩, hI⟩
  | false =>
      dsimp only at ok
      rw [hHas] at ok
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      peel ok
      unfold validateOutput at ok
      cases ok
      obtain ⟨hG, hI⟩ := internalizeOperationsUnchecked_preserves_globals_init (by assumption)
      exact ⟨.inr ⟨rfl, by rw [hG, hGlob]⟩, hI⟩

private theorem closureMatches_step_globals {m out : Fir.Wasm.Module}
    (ok : applyStep false .closureMatches m = .ok out) :
    out.globals = m.globals ∧ out.initializers = m.initializers := by
  unfold applyStep at ok
  replace ok := transform_ok ok
  unfold ResidentRuntime.internalizeClosureMatches at ok
  peel ok
  all_goals
    first
    | (cases ok; exact ⟨rfl, rfl⟩)
    | (unfold validateOutput at ok; cases ok
       have hInt := ‹internalizeOperationsUnchecked _ _ = Except.ok out›
       obtain ⟨hG, hI⟩ := internalizeOperationsUnchecked_preserves_globals_init hInt
       exact ⟨hG, hI⟩)

private theorem cacheSets_step_globals_of_empty_init {m out : Fir.Wasm.Module}
    (hInit : m.initializers = #[])
    (ok : applyStep false .cacheSets m = .ok out) :
    out.globals = m.globals ∧ out.initializers = #[] := by
  have hNoFloor : (m.runtimeOperations.filter ResidentCache.isCacheSet).any
      (retainedObjectCache m) = false := by
    rw [Array.any_eq_false]
    intro i hi
    unfold retainedObjectCache
    cases (m.runtimeOperations.filter ResidentCache.isCacheSet)[i] <;> simp [hInit]
  unfold applyStep at ok
  replace ok := transform_ok ok
  unfold ResidentCache.internalizeCacheSets at ok
  peel ok
  all_goals
    simp only [hNoFloor, Bool.false_eq_true, ↓reduceIte] at *
    cases ok
    exact ⟨rfl, hInit⟩

private theorem reserveRange_preserves_non_heapStart {n : Nat} {d : ResidentPanicReport.Descriptor}
    {gs out : Array Fir.Wasm.GlobalDecl} {pos : Nat} {decl : Fir.Wasm.GlobalDecl}
    (hAt : gs[pos]? = some decl) (hNe : (decl == heapStartGlobal) = false) :
    ∀ {ks : List Nat}, (forIn ks gs fun k (gs : Array Fir.Wasm.GlobalDecl) => (do
      unless gs[k - n]? == some heapStartGlobal do throw ResidentPanicReport.Error.unrecognizedAllocator
      pure (ForInStep.yield (gs.set! (k - n) { heapStartGlobal with init := .i32 (UInt32.ofNat d.finish) })) :
        Except ResidentPanicReport.Error _)) = .ok out →
      out[pos]? = some decl := by
  intro ks
  induction ks generalizing gs with
  | nil => intro ok; cases ok; exact hAt
  | cons k ks ih =>
      intro ok
      rw [List.forIn_cons] at ok
      by_cases is : (gs[k - n]? == some heapStartGlobal) = true
      · simp only [is, ↓reduceIte] at ok
        have hPosNe : pos ≠ k - n := by
          intro hEq
          rw [← hEq, hAt] at is
          change (decl == heapStartGlobal) = true at is
          rw [hNe] at is; cases is
        apply ih (gs := gs.set! (k - n) { heapStartGlobal with init := .i32 (UInt32.ofNat d.finish) }) _ ok
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
          ite_eq_right (Ne.symm hPosNe)]
        exact hAt
      · simp only [is] at ok; cases ok

private theorem reserveRange_cacheFree_globals {d : ResidentPanicReport.Descriptor}
    {m out : Fir.Wasm.Module}
    (hFinish : d.finish = 66568)
    (hPre : PreReserveCacheFreeGlobals m.globals)
    (hInit : m.initializers = #[])
    (ok : ResidentPanicReport.reserveRange d m = .ok out) :
    out.initializers = #[] ∧
    out.cacheGlobalKinds = #[] ∧
    ((m.globals = #[heapStartGlobal] ∧
        out.globals = #[{ kind := .uint32, init := .i32 66568 }]) ∨
     (m.globals = #[heapStartGlobal, closureObjDecl, closureRemDecl] ∧
        out.globals = #[{ kind := .uint32, init := .i32 66568 }, closureObjDecl, closureRemDecl])) := by
  obtain ⟨k, res⟩ := reserveRange_reserved ok
  have hOutInit : out.initializers = #[] := by
    have := congrArg Fir.Wasm.Module.initializers res.rest
    exact this.trans hInit
  have hOutCache : out.cacheGlobalKinds = #[] := by
    simp [Fir.Wasm.Module.cacheGlobalKinds, hOutInit]
  have hMCache : m.cacheGlobalKinds = #[] := by
    simp [Fir.Wasm.Module.cacheGlobalKinds, hInit]
  have hStart : out.globals[k]? = some { kind := .uint32, init := .i32 66568 } := by
    have hs := res.start
    simp only [hMCache, Array.size_empty, Nat.sub_zero, Linker.heapStart, hFinish] at hs
    exact hs
  have hPres : ∀ {pos : Nat} {decl : Fir.Wasm.GlobalDecl}, m.globals[pos]? = some decl →
      (decl == heapStartGlobal) = false → out.globals[pos]? = some decl := by
    intro pos decl hAt hNe
    have hOk := ok
    unfold ResidentPanicReport.reserveRange at hOk
    peel hOk
    rename_i _ checked
    cases hOk
    have loop := ‹forIn (_ ++ _) _ _ = Except.ok _›
    exact reserveRange_preserves_non_heapStart hAt hNe loop
  rcases hPre with hOne | hThree
  · have hSz : out.globals.size = 1 := by rw [res.globals, hOne]; rfl
    have hk0 : k = 0 := by
      have := (Array.getElem?_eq_some_iff.mp hStart).1
      omega
    subst hk0
    have hArr : out.globals = #[{ kind := .uint32, init := .i32 66568 }] := by
      apply Array.ext
      · simpa using hSz
      · intro i hi1 hi2
        have hi0 : i = 0 := by omega
        subst hi0
        have := Array.getElem?_eq_getElem hi1
        rw [hStart, Option.some.injEq] at this
        exact this.symm
    exact ⟨hOutInit, hOutCache, .inl ⟨hOne, hArr⟩⟩
  · have hSz : out.globals.size = 3 := by rw [res.globals, hThree]; rfl
    have h1 : out.globals[1]? = some closureObjDecl :=
      hPres (by rw [hThree]; rfl) (by decide)
    have h2 : out.globals[2]? = some closureRemDecl :=
      hPres (by rw [hThree]; rfl) (by decide)
    have hk0 : k = 0 := by
      have hLt := (Array.getElem?_eq_some_iff.mp hStart).1
      have hNe1 : k ≠ 1 := by
        intro hEq; rw [hEq, h1, Option.some.injEq] at hStart; cases hStart
      have hNe2 : k ≠ 2 := by
        intro hEq; rw [hEq, h2, Option.some.injEq] at hStart; cases hStart
      omega
    subst hk0
    have hArr : out.globals =
        #[{ kind := .uint32, init := .i32 66568 }, closureObjDecl, closureRemDecl] := by
      apply Array.ext
      · simpa using hSz
      · intro i hi1 hi2
        have hCases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hCases with rfl | rfl | rfl
        · have := Array.getElem?_eq_getElem hi1
          rw [hStart, Option.some.injEq] at this; exact this.symm
        · have := Array.getElem?_eq_getElem hi1
          rw [h1, Option.some.injEq] at this; exact this.symm
        · have := Array.getElem?_eq_getElem hi1
          rw [h2, Option.some.injEq] at this; exact this.symm
    exact ⟨hOutInit, hOutCache, .inr ⟨hThree, hArr⟩⟩

/-! ## 3. Preservation of `.closureMatches` up to step `.closureMatches` and `Settled` helper -/

/-- Whether a symbolic Wasm module's `runtimeOperations` contains a `.closureMatches` operation. -/
def HasClosureMatchOp (m : Fir.Wasm.Module) : Prop :=
  ∃ op ∈ m.runtimeOperations, isClosureMatch op = true

private theorem prepare_preserves_hasClosureMatch {m : Fir.Wasm.Module}
    (h : HasClosureMatchOp m) : HasClosureMatchOp (BinaryNames.prepare m) := by
  obtain ⟨op, hMem, hIs⟩ := h
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact ⟨op, hMem, hIs⟩
  · unfold rewrite
    dsimp only
    cases op with
    | closureMatches fn arity fixed =>
        refine ⟨operation _ (.closureMatches fn arity fixed),
          Array.mem_map.mpr ⟨.closureMatches fn arity fixed, hMem, rfl⟩, rfl⟩
    | _ => cases hIs

private theorem fragment_map_preserve_runtime {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (hBlock : ∀ l b, φ (.block l b) = .block l (b.map φ))
    (hLoop : ∀ l b, φ (.loop l b) = .loop l (b.map φ))
    (hIf : ∀ t e, φ (.ifElse t e) = .ifElse (t.map φ) (e.map φ))
    {op : RuntimeOp} (hCall : φ (.call (.runtime op)) = .call (.runtime op))
    {code xs : List Fir.Wasm.Instruction}
    (hFrag : Fragment code xs) (hIn : Fir.Wasm.Instruction.call (.runtime op) ∈ code) :
    Fragment [.call (.runtime op)] (xs.map φ) := by
  induction hFrag with
  | here left right =>
      obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hIn
      have hEq : (left ++ (a ++ Fir.Wasm.Instruction.call (.runtime op) :: b) ++ right).map φ =
          ((left ++ a).map φ) ++ [Fir.Wasm.Instruction.call (.runtime op)] ++ ((b ++ right).map φ) := by
        simp [hCall]
      rw [hEq]
      exact .here _ _
  | block hMem _ ih =>
      exact .block (by rw [← hBlock]; exact List.mem_map_of_mem hMem) ih
  | loop hMem _ ih =>
      exact .loop (by rw [← hLoop]; exact List.mem_map_of_mem hMem) ih
  | yes hMem _ ih =>
      exact .yes (by rw [← hIf]; exact List.mem_map_of_mem hMem) ih
  | no hMem _ ih =>
      exact .no (by rw [← hIf]; exact List.mem_map_of_mem hMem) ih

private theorem fragment_nil_false_aux {op : RuntimeOp} {ys : List Fir.Wasm.Instruction}
    (h : Fragment [.call (.runtime op)] ys) (hEq : ys = []) : False := by
  cases h with
  | here l r =>
      have hLen := congrArg List.length hEq
      simp at hLen
  | block hm _ | loop hm _ | yes hm _ | no hm _ => rw [hEq] at hm; cases hm

private theorem fragment_nil_false {op : RuntimeOp}
    (h : Fragment [.call (.runtime op)] []) : False :=
  fragment_nil_false_aux h rfl

private theorem fragment_singleton_eq {op : RuntimeOp} {i : Fir.Wasm.Instruction}
    (h : Fragment [.call (.runtime op)] [i]) :
    i = .call (.runtime op) ∨
    (∃ l b, i = .block l b ∧ Fragment [.call (.runtime op)] b) ∨
    (∃ l b, i = .loop l b ∧ Fragment [.call (.runtime op)] b) ∨
    (∃ t e, i = .ifElse t e ∧ (Fragment [.call (.runtime op)] t ∨ Fragment [.call (.runtime op)] e)) := by
  generalize hEq : [i] = ys at h
  cases h with
  | here l r =>
      cases l with
      | nil =>
          cases r with
          | nil => left; simpa using hEq
          | cons _ _ =>
              have hLen := congrArg List.length hEq
              simp at hLen
      | cons _ _ =>
          have hLen := congrArg List.length hEq
          simp at hLen
  | block hm hf =>
      rw [← hEq] at hm; right; left; exact ⟨_, _, (List.mem_singleton.mp hm).symm, hf⟩
  | loop hm hf =>
      rw [← hEq] at hm; right; right; left; exact ⟨_, _, (List.mem_singleton.mp hm).symm, hf⟩
  | yes hm hf =>
      rw [← hEq] at hm; right; right; right; exact ⟨_, _, (List.mem_singleton.mp hm).symm, .inl hf⟩
  | no hm hf =>
      rw [← hEq] at hm; right; right; right; exact ⟨_, _, (List.mem_singleton.mp hm).symm, .inr hf⟩

private theorem fragment_cons_split {op : RuntimeOp} {hd : Fir.Wasm.Instruction}
    {tl : List Fir.Wasm.Instruction} (h : Fragment [.call (.runtime op)] (hd :: tl)) :
    Fragment [.call (.runtime op)] [hd] ∨ Fragment [.call (.runtime op)] tl := by
  generalize hEq : hd :: tl = ys at h
  cases h with
  | here l r =>
      cases l with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
          obtain ⟨rfl, _⟩ := hEq
          exact .inl (.here [] [])
      | cons _ l' =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          exact .inr (hEq.2 ▸ .here l' r)
  | block hm hf =>
      rw [← hEq] at hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact .inl (.block (List.mem_singleton_self _) hf)
      · exact .inr (.block hm' hf)
  | loop hm hf =>
      rw [← hEq] at hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact .inl (.loop (List.mem_singleton_self _) hf)
      · exact .inr (.loop hm' hf)
  | yes hm hf =>
      rw [← hEq] at hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact .inl (.yes (List.mem_singleton_self _) hf)
      · exact .inr (.yes hm' hf)
  | no hm hf =>
      rw [← hEq] at hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact .inl (.no (List.mem_singleton_self _) hf)
      · exact .inr (.no hm' hf)

private theorem fragment_cons_of_head {op : RuntimeOp} {hd : Fir.Wasm.Instruction}
    {tl : List Fir.Wasm.Instruction} (h : Fragment [.call (.runtime op)] [hd]) :
    Fragment [.call (.runtime op)] (hd :: tl) := by
  rcases fragment_singleton_eq h with rfl | ⟨l, b, rfl, hf⟩ | ⟨l, b, rfl, hf⟩ | ⟨t, e, rfl, hf | hf⟩
  · exact .here [] tl
  · exact .block (List.mem_cons_self ..) hf
  · exact .loop (List.mem_cons_self ..) hf
  · exact .yes (List.mem_cons_self ..) hf
  · exact .no (List.mem_cons_self ..) hf

private theorem fragment_cons_of_tail {op : RuntimeOp} (hd : Fir.Wasm.Instruction)
    {tl : List Fir.Wasm.Instruction} (h : Fragment [.call (.runtime op)] tl) :
    Fragment [.call (.runtime op)] (hd :: tl) := by
  cases h with
  | here l r => exact .here (hd :: l) r
  | block hm hf => exact .block (List.mem_cons_of_mem hd hm) hf
  | loop hm hf => exact .loop (List.mem_cons_of_mem hd hm) hf
  | yes hm hf => exact .yes (List.mem_cons_of_mem hd hm) hf
  | no hm hf => exact .no (List.mem_cons_of_mem hd hm) hf

private theorem fragment_append_left {op : RuntimeOp} {a b : List Fir.Wasm.Instruction}
    (h : Fragment [.call (.runtime op)] a) : Fragment [.call (.runtime op)] (a ++ b) := by
  cases h with
  | here l r =>
      have : l ++ [.call (.runtime op)] ++ r ++ b = l ++ [.call (.runtime op)] ++ (r ++ b) := by
        simp [List.append_assoc]
      rw [this]; exact .here l (r ++ b)
  | block hm hf => exact .block (List.mem_append_left b hm) hf
  | loop hm hf => exact .loop (List.mem_append_left b hm) hf
  | yes hm hf => exact .yes (List.mem_append_left b hm) hf
  | no hm hf => exact .no (List.mem_append_left b hm) hf

private theorem fragment_append_right {op : RuntimeOp} (a : List Fir.Wasm.Instruction)
    {b : List Fir.Wasm.Instruction} (h : Fragment [.call (.runtime op)] b) :
    Fragment [.call (.runtime op)] (a ++ b) := by
  cases h with
  | here l r =>
      have : a ++ (l ++ [.call (.runtime op)] ++ r) = (a ++ l) ++ [.call (.runtime op)] ++ r := by
        simp [List.append_assoc]
      rw [this]; exact .here (a ++ l) r
  | block hm hf => exact .block (List.mem_append_right a hm) hf
  | loop hm hf => exact .loop (List.mem_append_right a hm) hf
  | yes hm hf => exact .yes (List.mem_append_right a hm) hf
  | no hm hf => exact .no (List.mem_append_right a hm) hf

mutual
private theorem collectInstruction_has_fragment (op : RuntimeOp) (i : Fir.Wasm.Instruction)
    (s : Array RuntimeOp × Std.HashSet RuntimeOp)
    (h : op ∈ (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s i).1) :
    op ∈ s.1 ∨ Fragment [.call (.runtime op)] [i] := by
  cases i with
  | call target =>
      rw [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] at h
      cases target with
      | declaration _ => exact .inl h
      | runtime op' =>
          simp only at h
          split at h
          · exact .inl h
          · rcases Array.mem_push.mp h with hOld | rfl
            · exact .inl hOld
            · exact .inr (.here [] [])
  | block label body =>
      rw [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] at h
      rcases collectInstructions_has_fragment op body s h with hIn | hF
      · exact .inl hIn
      · exact .inr (.block (List.mem_singleton_self _) hF)
  | loop label body =>
      rw [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] at h
      rcases collectInstructions_has_fragment op body s h with hIn | hF
      · exact .inl hIn
      · exact .inr (.loop (List.mem_singleton_self _) hF)
  | ifElse t e =>
      rw [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] at h
      rcases collectInstructions_has_fragment op e _ h with h1 | hFE
      · rcases collectInstructions_has_fragment op t s h1 with hIn | hFT
        · exact .inl hIn
        · exact .inr (.yes (List.mem_singleton_self _) hFT)
      · exact .inr (.no (List.mem_singleton_self _) hFE)
  | _ =>
      rw [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] at h
      exact .inl h
termination_by sizeOf i

private theorem collectInstructions_has_fragment (op : RuntimeOp) (xs : List Fir.Wasm.Instruction)
    (s : Array RuntimeOp × Std.HashSet RuntimeOp)
    (h : op ∈ (xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s).1) :
    op ∈ s.1 ∨ Fragment [.call (.runtime op)] xs := by
  cases xs with
  | nil => exact .inl h
  | cons hd tl =>
      rw [List.foldl_cons] at h
      rcases collectInstructions_has_fragment op tl _ h with h1 | hF
      · rcases collectInstruction_has_fragment op hd s h1 with hIn | hHd
        · exact .inl hIn
        · exact .inr (fragment_cons_of_head hHd)
      · exact .inr (fragment_cons_of_tail hd hF)
termination_by sizeOf xs
end

private theorem has_fragment_of_collectRuntimeOps {fs : Array Fir.Wasm.Function} {op : RuntimeOp}
    (hMem : op ∈ Fir.Wasm.collectRuntimeOps fs) :
    ∃ f ∈ fs, Fragment [.call (.runtime op)] f.body := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom at hMem
  dsimp only at hMem
  rw [← Array.foldl_toList] at hMem
  have hFns : ∀ (fns : List Fir.Wasm.Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ (fns.foldl (fun acc fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction acc) s).1 →
      op ∈ s.1 ∨ ∃ f ∈ fns, Fragment [.call (.runtime op)] f.body := by
    intro fns
    induction fns with
    | nil => intro s h; exact .inl h
    | cons f rest ih =>
        intro s h
        rw [List.foldl_cons] at h
        rcases ih _ h with h1 | ⟨g, hg, hF⟩
        · rcases collectInstructions_has_fragment op f.body s h1 with hIn | hFf
          · exact .inl hIn
          · exact .inr ⟨f, List.mem_cons_self .., hFf⟩
        · exact .inr ⟨g, List.mem_cons_of_mem f hg, hF⟩
  rcases hFns fs.toList _ hMem with hEmpty | ⟨f, hf, hF⟩
  · simp at hEmpty
  · exact ⟨f, by simpa using hf, hF⟩

private theorem installFunctions_init_globals {config : ResidentPanicReport.Config}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (ok : ResidentPanicReport.installFunctions config m = .ok (out, d)) :
    out.initializers = m.initializers ∧ out.globals = m.globals ∧
    (∀ op ∈ m.runtimeOperations, op ∈ out.runtimeOperations) ∧
    Fir.Wasm.validateModule out = .ok () := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  cases ok
  have hValIn : Fir.Wasm.validateModule m = .ok () := mapError_ok (by assumption)
  have hPan := ‹installPanic m = Except.ok _›
  obtain ⟨hOutEq, hOutValid⟩ := output_same (by assumption)
  have hPanEq : ∀ {mp}, installPanic m = .ok mp →
      mp.initializers = m.initializers ∧ mp.globals = m.globals ∧
      (∀ f ∈ m.functions, f ∈ mp.functions) ∧
      (mp.runtimeOperations = m.runtimeOperations ∨
        mp.runtimeOperations = Fir.Wasm.collectRuntimeOps mp.functions) := by
    intro mp hp
    unfold installPanic at hp
    peel hp
    · cases hp; exact ⟨rfl, rfl, fun _ h => Array.mem_push_of_mem _ h, .inr rfl⟩
    · cases hp; exact ⟨rfl, rfl, fun _ h => h, .inl rfl⟩
  obtain ⟨hI, hG, hFns, hOps⟩ := hPanEq hPan
  refine ⟨by rw [hOutEq]; exact hI, by rw [hOutEq]; exact hG, ?_, by rw [hOutEq]; exact hOutValid⟩
  intro op hOp
  rw [hOutEq]
  dsimp only
  rcases hOps with hSame | hColl
  · rw [hSame]; exact hOp
  · rw [hColl]
    rw [(validateModule_facts hValIn).2.2] at hOp
    obtain ⟨f, hf, hFrag⟩ := has_fragment_of_collectRuntimeOps hOp
    exact collectRuntimeOps_indexed (hFns f hf) hFrag (List.mem_singleton_self _)

private theorem specializeCheckedDecrementInstructions_preserves_closureMatch
    (locals : Fir.Wasm.LocalKinds) {op : RuntimeOp} (hIs : isClosureMatch op = true) :
    ∀ (xs : List Fir.Wasm.Instruction),
      Fragment [.call (.runtime op)] xs →
      Fragment [.call (.runtime op)] (specializeCheckedDecrementInstructions locals xs) := by
  intro xs hFrag
  have hSize : ∀ (n : Nat) (xs : List Fir.Wasm.Instruction),
      sizeOf xs ≤ n → Fragment [.call (.runtime op)] xs →
      Fragment [.call (.runtime op)] (specializeCheckedDecrementInstructions locals xs) := by
    intro n
    induction n with
    | zero => intro xs hLe; cases xs <;> simp at hLe
    | succ n ih =>
        intro xs hLe hF
        unfold specializeCheckedDecrementInstructions
        split
        · exact (fragment_nil_false hF).elim
        · rename_i value amount objectFields? rest
          have hNeDec : op ≠ .dec amount true objectFields? := by
            intro hEq; rw [hEq] at hIs; cases hIs
          have hInRest : Fragment [.call (.runtime op)] rest := by
            rcases fragment_cons_split hF with hHd | hTl
            · rcases fragment_singleton_eq hHd with h1 | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> cases h1
            · rcases fragment_cons_split hTl with hHd2 | hR
              · rcases fragment_singleton_eq hHd2 with hEq | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
                · cases hEq; exact absurd rfl hNeDec
                · cases h1
                · cases h1
                · cases h1
              · exact hR
          have hRestSz : sizeOf rest ≤ n := by simp at hLe; omega
          have ihRest := ih rest hRestSz hInRest
          split
          · exact ihRest
          · exact fragment_cons_of_tail _ (fragment_cons_of_tail _ ihRest)
        · rename_i i rest _
          rcases fragment_cons_split hF with hHd | hTl
          · cases i with
            | block label body =>
                rcases fragment_singleton_eq hHd with h1 | ⟨_, _, hEq, hFb⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
                · cases h1
                · cases hEq; exact .block (List.mem_cons_self ..) (ih body (by simp at hLe; omega) hFb)
                · cases h1
                · cases h1
            | loop label body =>
                rcases fragment_singleton_eq hHd with h1 | ⟨_, _, h1, _⟩ | ⟨_, _, hEq, hFb⟩ | ⟨_, _, h1, _⟩
                · cases h1
                · cases h1
                · cases hEq; exact .loop (List.mem_cons_self ..) (ih body (by simp at hLe; omega) hFb)
                · cases h1
            | ifElse t e =>
                rcases fragment_singleton_eq hHd with h1 | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, hEq, hFt | hFe⟩
                · cases h1
                · cases h1
                · cases h1
                · cases hEq; exact .yes (List.mem_cons_self ..) (ih t (by simp at hLe; omega) hFt)
                · cases hEq; exact .no (List.mem_cons_self ..) (ih e (by simp at hLe; omega) hFe)
            | _ => exact fragment_cons_of_head hHd
          · exact fragment_cons_of_tail _ (ih rest (by simp at hLe; omega) hTl)
  exact hSize (sizeOf xs) xs (Nat.le_refl _) hFrag

mutual
private theorem rewriteCallSiteOne_preserves_closureMatch (rewrites : Array ResidentCallSite.Rewrite)
    (op : RuntimeOp) (hNone : rewrites.find? (·.target == .runtime op) = none)
    (i : Fir.Wasm.Instruction) (hF : Fragment [.call (.runtime op)] [i]) :
    Fragment [.call (.runtime op)] (rewriteInstruction rewrites i) := by
  cases i with
  | call t =>
      rcases fragment_singleton_eq hF with hEq | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
      · cases hEq
        rw [rewriteInstruction, hNone]
        exact .here [] []
      · cases h1
      · cases h1
      · cases h1
  | block l b =>
      rcases fragment_singleton_eq hF with h1 | ⟨_, _, hEq, hf⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
      · cases h1
      · cases hEq
        rw [rewriteInstruction]
        exact .block (List.mem_singleton_self _) (rewriteCallSite_preserves_closureMatch rewrites op hNone b hf)
      · cases h1
      · cases h1
  | loop l b =>
      rcases fragment_singleton_eq hF with h1 | ⟨_, _, h1, _⟩ | ⟨_, _, hEq, hf⟩ | ⟨_, _, h1, _⟩
      · cases h1
      · cases h1
      · cases hEq
        rw [rewriteInstruction]
        exact .loop (List.mem_singleton_self _) (rewriteCallSite_preserves_closureMatch rewrites op hNone b hf)
      · cases h1
  | ifElse t e =>
      rcases fragment_singleton_eq hF with h1 | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, hEq, hft | hfe⟩
      · cases h1
      · cases h1
      · cases h1
      · cases hEq
        rw [rewriteInstruction]
        exact .yes (List.mem_singleton_self _) (rewriteCallSite_preserves_closureMatch rewrites op hNone t hft)
      · cases hEq
        rw [rewriteInstruction]
        exact .no (List.mem_singleton_self _) (rewriteCallSite_preserves_closureMatch rewrites op hNone e hfe)
  | _ =>
      rcases fragment_singleton_eq hF with h1 | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> cases h1
termination_by sizeOf i

private theorem rewriteCallSite_preserves_closureMatch (rewrites : Array ResidentCallSite.Rewrite)
    (op : RuntimeOp) (hNone : rewrites.find? (·.target == .runtime op) = none)
    (xs : List Fir.Wasm.Instruction) (hF : Fragment [.call (.runtime op)] xs) :
    Fragment [.call (.runtime op)] (rewriteInstructions rewrites xs) := by
  cases xs with
  | nil => exact (fragment_nil_false hF).elim
  | cons hd tl =>
      rw [rewriteInstructions, List.flatMap_cons]
      rcases fragment_cons_split hF with hHd | hTl
      · exact fragment_append_left (rewriteCallSiteOne_preserves_closureMatch rewrites op hNone hd hHd)
      · exact fragment_append_right _ (by rw [← rewriteInstructions]; exact rewriteCallSite_preserves_closureMatch rewrites op hNone tl hTl)
termination_by sizeOf xs
end

private theorem internalizeOperationUnchecked_preserves_closureMatch
    {targetOp : RuntimeOp} {name : Name} {fn : Fir.Wasm.Function} {m out : Fir.Wasm.Module}
    {op : RuntimeOp} (hNe : op ≠ targetOp)
    (hFrag : ∃ f ∈ m.functions, Fragment [.call (.runtime op)] f.body)
    (ok : internalizeOperationUnchecked targetOp name fn m = .ok out) :
    op ∈ out.runtimeOperations ∧ ∃ f ∈ out.functions, Fragment [.call (.runtime op)] f.body := by
  have hCallEq : rewriteRuntimeInstruction targetOp name (.call (.runtime op)) = .call (.runtime op) := by
    rw [rewriteRuntimeInstruction]
    simp [beq_false_of_ne hNe]
  obtain ⟨f, hf, hF⟩ := hFrag
  have hMapF : Fragment [.call (.runtime op)] (rewriteRuntimeFunction targetOp name f).body :=
    fragment_map_preserve_runtime
      (fun l b => by rw [rewriteRuntimeInstruction])
      (fun l b => by rw [rewriteRuntimeInstruction])
      (fun t e => by rw [rewriteRuntimeInstruction])
      hCallEq hF (List.mem_singleton_self _)
  have hMemMap : rewriteRuntimeFunction targetOp name f ∈
      m.functions.map (rewriteRuntimeFunction targetOp name) :=
    Array.mem_map.mpr ⟨f, hf, rfl⟩
  unfold internalizeOperationUnchecked at ok
  dsimp only at ok
  peel ok
  all_goals
    cases ok
    dsimp only
    first
    | (have hEqW := ‹pure ((m.functions.map (rewriteRuntimeFunction targetOp name)).push fn) = Except.ok _›
       simp only [pure, Except.pure, Except.ok.injEq] at hEqW
       rw [← hEqW]
       have hMemOut : rewriteRuntimeFunction targetOp name f ∈
           (m.functions.map (rewriteRuntimeFunction targetOp name)).push fn :=
         Array.mem_push_of_mem _ hMemMap
       exact ⟨collectRuntimeOps_indexed hMemOut hMapF (List.mem_singleton_self _),
         rewriteRuntimeFunction targetOp name f, hMemOut, hMapF⟩)
    | (have hEqW := ‹pure (m.functions.map (rewriteRuntimeFunction targetOp name)) = Except.ok _›
       simp only [pure, Except.pure, Except.ok.injEq] at hEqW
       rw [← hEqW]
       exact ⟨collectRuntimeOps_indexed hMemMap hMapF (List.mem_singleton_self _),
         rewriteRuntimeFunction targetOp name f, hMemMap, hMapF⟩)

mutual
private theorem collectInstruction_mono (op : RuntimeOp) (i : Fir.Wasm.Instruction)
    (s : Array RuntimeOp × Std.HashSet RuntimeOp) (h : op ∈ s.1) :
    op ∈ (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s i).1 := by
  rw [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
  cases i with
  | call t =>
      cases t with
      | declaration _ => exact h
      | runtime _ =>
          dsimp only; split
          · exact h
          · exact Array.mem_push_of_mem _ h
  | block _ b => exact collectInstructions_mono op b s h
  | loop _ b => exact collectInstructions_mono op b s h
  | ifElse t e => exact collectInstructions_mono op e _ (collectInstructions_mono op t s h)
  | _ => exact h
termination_by sizeOf i

private theorem collectInstructions_mono (op : RuntimeOp) (xs : List Fir.Wasm.Instruction)
    (s : Array RuntimeOp × Std.HashSet RuntimeOp) (h : op ∈ s.1) :
    op ∈ (xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s).1 := by
  cases xs with
  | nil => exact h
  | cons hd tl =>
      rw [List.foldl_cons]
      exact collectInstructions_mono op tl _ (collectInstruction_mono op hd s h)
termination_by sizeOf xs
end

private theorem collectRuntimeOpsFrom_mono {op : RuntimeOp} {init : Array RuntimeOp}
    {fs : Array Fir.Wasm.Function} (h : op ∈ init) :
    op ∈ Fir.Wasm.collectRuntimeOpsFrom init fs := by
  unfold Fir.Wasm.collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  have hFns : ∀ (fns : List Fir.Wasm.Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ s.1 → op ∈ (fns.foldl (fun acc fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction acc) s).1 := by
    intro fns
    induction fns with
    | nil => intro s hs; exact hs
    | cons f rest ih =>
        intro s hs
        rw [List.foldl_cons]
        exact ih _ (collectInstructions_mono op f.body s hs)
  exact hFns fs.toList _ h

private theorem updateRuntimeOps_mem {op : RuntimeOp} {ops removed : Array RuntimeOp}
    {helpers : Array Fir.Wasm.Function}
    (hMem : op ∈ ops) (hNotRem : ∀ r ∈ removed, r ≠ op) :
    op ∈ Fir.Wasm.updateRuntimeOps ops removed helpers := by
  unfold Fir.Wasm.updateRuntimeOps
  dsimp only
  apply collectRuntimeOpsFrom_mono
  rw [Array.mem_filter]
  refine ⟨hMem, ?_⟩
  rw [Bool.not_eq_true']
  rw [← Array.foldl_toList]
  have hFold : ∀ (rs : List RuntimeOp) (s : Std.HashSet RuntimeOp),
      (∀ r ∈ rs, r ≠ op) → s.contains op = false →
      (rs.foldl (fun acc r => acc.insert r) s).contains op = false := by
    intro rs
    induction rs with
    | nil => intro s _ hs; exact hs
    | cons r rest ih =>
        intro s hAll hs
        rw [List.foldl_cons]
        apply ih _ (fun r' hr' => hAll r' (List.mem_cons_of_mem _ hr'))
        have hNe : r ≠ op := hAll r (List.mem_cons_self ..)
        simp [Std.HashSet.contains_insert, beq_false_of_ne hNe, hs]
  exact hFold removed.toList _ (fun r hr => hNotRem r (by simpa using hr)) (by simp)

private theorem internalizeOperationsUnchecked_preserves_closureMatch
    {bindings : Array RuntimeBinding} {m out : Fir.Wasm.Module}
    {op : RuntimeOp} (hNoMatch : ∀ b ∈ bindings, RuntimeBinding.operation b ≠ op)
    (hOpMem : op ∈ m.runtimeOperations)
    (hFrag : ∃ f ∈ m.functions, Fragment [.call (.runtime op)] f.body)
    (ok : internalizeOperationsUnchecked bindings m = .ok out) :
    op ∈ out.runtimeOperations ∧ ∃ f ∈ out.functions, Fragment [.call (.runtime op)] f.body := by
  have hNotInNames : (bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
      (fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding))).get? op = none := by
    rw [← Array.foldl_toList]
    have hFold : ∀ (bs : List RuntimeBinding)
        (acc : Std.HashMap RuntimeOp Name),
        (∀ b ∈ bs, RuntimeBinding.operation b ≠ op) → acc.get? op = none →
        (bs.foldl (fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding)) acc).get? op = none := by
      intro bs
      induction bs with
      | nil => intro acc _ hAcc; exact hAcc
      | cons b rest ih =>
          intro acc hAll hAcc
          rw [List.foldl_cons]
          apply ih _ (fun b' hb' => hAll b' (List.mem_cons_of_mem _ hb'))
          have hNeB : RuntimeBinding.operation b ≠ op := hAll b (List.mem_cons_self ..)
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
            beq_false_of_ne hNeB, Bool.false_eq_true, ↓reduceIte]
          simpa [Std.HashMap.get?_eq_getElem?] using hAcc
    exact hFold bindings.toList _ (fun b hb => hNoMatch b (by simpa using hb))
      (by simp [Std.HashMap.get?_eq_getElem?])
  have hCallEq : rewriteRuntimeInstructionBatch
      (bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
        (fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding)))
      (.call (.runtime op)) = .call (.runtime op) := by
    rw [rewriteRuntimeInstructionBatch, hNotInNames]
  obtain ⟨f, hf, hF⟩ := hFrag
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    (fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding))
  have hMapF : Fragment [.call (.runtime op)] (f.body.map (rewriteRuntimeInstructionBatch names)) :=
    fragment_map_preserve_runtime
      (fun l b => by rw [rewriteRuntimeInstructionBatch])
      (fun l b => by rw [rewriteRuntimeInstructionBatch])
      (fun t e => by rw [rewriteRuntimeInstructionBatch])
      hCallEq hF (List.mem_singleton_self _)
  unfold internalizeOperationsUnchecked at ok
  peel ok
  · cases ok; exact ⟨hOpMem, f, hf, hF⟩
  all_goals
    cases ok
    have hNotRem : ∀ r ∈ bindings.map RuntimeBinding.operation, r ≠ op := by
      intro r hr
      obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp hr
      exact hNoMatch b hb
    have hForMem : ∀ (bs : Array RuntimeBinding)
        (acc out : Array Fir.Wasm.Function × Std.HashMap Name Fir.Wasm.Function × Array Fir.Wasm.Function)
        (g : Fir.Wasm.Function),
        g ∈ acc.1 →
        (forIn bs acc fun binding s => (match s.2.1.get? (RuntimeBinding.name binding) with
          | none => pure (ForInStep.yield
              (s.1.push (RuntimeBinding.function binding),
               s.2.1.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
               s.2.2.push (RuntimeBinding.function binding)))
          | some existing => do
              unless existing == RuntimeBinding.function binding do
                throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding))
              pure (ForInStep.yield s) : Except ResidentRuntime.LinkError _)) = .ok out →
        g ∈ out.1 := by
      intro bs acc out g hg hFor
      rw [← Array.forIn_toList] at hFor
      generalize bs.toList = list at hFor
      induction list generalizing acc with
      | nil => cases hFor; exact hg
      | cons b rest ih =>
          rw [List.forIn_cons] at hFor
          cases hGet : acc.2.1.get? (RuntimeBinding.name b) with
          | none =>
              simp only [hGet] at hFor
              exact ih _ (Array.mem_push_of_mem _ hg) hFor
          | some existing =>
              simp only [hGet] at hFor
              by_cases hEq : (existing == RuntimeBinding.function b) = true
              · simp only [hEq, ↓reduceIte] at hFor
                exact ih _ hg hFor
              · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hFor
                cases hFor
    exact ⟨updateRuntimeOps_mem hOpMem hNotRem,
      { f with body := f.body.map (rewriteRuntimeInstructionBatch names) },
      hForMem bindings _ _ _ (Array.mem_map.mpr ⟨f, hf, rfl⟩) (by assumption), hMapF⟩

private theorem refineFunctionLocals_body (rewrites : Array ResidentCallSite.Rewrite)
    (f : Fir.Wasm.Function) :
    (ResidentCallSite.refineFunctionLocals rewrites f).body = f.body := by
  have hOnce : ∀ st : RefinementState,
      (RefinementState.function (refineFunctionLocalsOnce rewrites st)).body =
      (RefinementState.function st).body := fun _ => rfl
  have hLoop : ∀ (fuel : Nat) (st : RefinementState),
      (RefinementState.function (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).body =
      (RefinementState.function st).body := by
    intro fuel
    induction fuel with
    | zero => intro st; rfl
    | succ n ih =>
        intro st
        rw [ResidentCallSite.refineFunctionLocals.loop]
        dsimp only
        split
        · exact hOnce st
        · exact (ih _).trans (hOnce st)
  exact hLoop _ _

private theorem array_mapM_mem {ε α β : Type} {f : α → Except ε β}
    {xs : Array α} {ys : Array β} (hMap : xs.mapM f = .ok ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  have hList : xs.toList.mapM f = .ok ys.toList := by
    rw [Array.mapM_eq_mapM_toList] at hMap
    cases h : xs.toList.mapM f with
    | error e => rw [h] at hMap; cases hMap
    | ok l => rw [h] at hMap; cases hMap; rfl
  have hL : ∀ {as : List α} {bs : List β}, as.mapM f = .ok bs → ∀ y ∈ bs, ∃ x ∈ as, f x = .ok y := by
    intro as
    induction as with
    | nil => intro bs h y hy; cases h; cases hy
    | cons hd tl ih =>
        intro bs h y hy
        rw [List.mapM_cons] at h
        obtain ⟨b, hb, h⟩ := boundOk h
        obtain ⟨rest, hr, h⟩ := boundOk h
        cases h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hd, List.mem_cons_self .., hb⟩
        · obtain ⟨x, hx, hfx⟩ := ih hr y hy'
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
  intro y hy
  obtain ⟨x, hx, hfx⟩ := hL hList y (Array.mem_toList_iff.mpr hy)
  exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩

private theorem preMatch_step_preserves_closureMatch
    {s : ResidentLinker.Step}
    (hS : s = .getTag ∨ s = .isShared ∨ s = .getObjTagNatAvailable ∨
          s = .readProjections ∨ s = .allocator ∨ s = .closureProjections)
    {m out : Fir.Wasm.Module} {op : RuntimeOp} (hIs : isClosureMatch op = true)
    (hOpMem : op ∈ m.runtimeOperations)
    (hFrag : ∃ f ∈ m.functions, Fragment [.call (.runtime op)] f.body)
    (ok : applyStep false s m = .ok out) :
    op ∈ out.runtimeOperations ∧ ∃ f ∈ out.functions, Fragment [.call (.runtime op)] f.body := by
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `.getTag`
    unfold applyStep at ok
    replace ok := transform_ok ok
    unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites at ok
    peel ok
    unfold validateOutput at ok
    cases ok
    have hRw := ‹(ResidentCallSite.rewriteModuleFunctions ResidentRuntime.callSiteRewrites m).mapError
        ResidentRuntime.LinkError.callSite = Except.ok _›
    have hInt := ‹internalizeOperationUnchecked .getTag ResidentRuntime.getTagName
        ResidentRuntime.getTagFunction _ = Except.ok out›
    have hNeGT : op ≠ .getTag := by intro h; rw [h] at hIs; cases hIs
    have hNone : ResidentRuntime.callSiteRewrites.find? (·.target == .runtime op) = none := by
      cases op <;> simp [isClosureMatch] at hIs
      simp [ResidentRuntime.callSiteRewrites, getTagCallSiteRewrite]
    obtain ⟨f, hf, hF⟩ := hFrag
    have hInFns : ∀ {fns : Array Fir.Wasm.Function},
        ResidentCallSite.rewriteModuleFunctions ResidentRuntime.callSiteRewrites m = .ok fns →
        ∃ f' ∈ fns, Fragment [.call (.runtime op)] f'.body := by
      intro fns hRw'
      unfold ResidentCallSite.rewriteModuleFunctions at hRw'
      peel hRw'
      obtain ⟨idx, hLt, hEq⟩ := Array.mem_iff_getElem.mp hf
      obtain ⟨f', hRwF, hAtFns⟩ := mapM_getElem?_of_getElem? (mapM_at hRw')
        (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem hLt, hEq])
      refine ⟨f', Array.mem_toList_iff.mp (List.mem_of_getElem? hAtFns), ?_⟩
      have hResBody : ∀ {g h : Fir.Wasm.Function},
          ResidentCallSite.reserveLocals ResidentRuntime.callSiteRewrites g = .ok h →
          h.body = g.body := by
        intro g h hRes
        unfold ResidentCallSite.reserveLocals at hRes
        peel hRes; cases hRes; rfl
      unfold rewriteFunction at hRwF
      obtain ⟨w, hRes, hRwF⟩ := boundOk hRwF
      cases hRwF
      dsimp only
      rw [hResBody hRes, refineFunctionLocals_body]
      exact rewriteCallSite_preserves_closureMatch ResidentRuntime.callSiteRewrites op hNone f.body hF
    exact internalizeOperationUnchecked_preserves_closureMatch hNeGT (hInFns (mapError_ok hRw)) hInt
  · -- `.isShared`
    unfold applyStep at ok
    replace ok := transform_ok ok
    unfold ResidentRuntime.internalizeIsShared internalizeOperation at ok
    peel ok
    unfold validateOutput at ok
    cases ok
    have hNeIS : op ≠ .isShared := by intro h; rw [h] at hIs; cases hIs
    exact internalizeOperationUnchecked_preserves_closureMatch hNeIS hFrag (by assumption)
  · -- `.getObjTagNatAvailable`
    unfold applyStep at ok
    replace ok := transform_ok ok
    unfold ResidentRuntime.internalizeGetObjTagNat at ok
    peel ok
    all_goals
      try unfold validateOutput at ok
      cases ok
      obtain ⟨f, hf, hF⟩ := hFrag
      first
      | exact ⟨hOpMem, f, hf, hF⟩
      | exact ⟨hOpMem, f, Array.mem_push_of_mem _ hf, hF⟩
  · -- `.readProjections`
    unfold applyStep at ok
    replace ok := transform_ok ok
    unfold ResidentRuntime.internalizeReadProjections at ok
    peel ok
    unfold validateOutput at ok
    cases ok
    have hB := ‹(m.runtimeOperations.filter ResidentRuntime.supportsReadProjection).mapM _ = Except.ok _›
    have hInt := ‹internalizeOperationsUnchecked _ m = Except.ok out›
    refine internalizeOperationsUnchecked_preserves_closureMatch ?_ hOpMem hFrag hInt
    intro b hb hEq
    obtain ⟨x, hxMem, hy⟩ := array_mapM_mem hB b hb
    have hSupp : ResidentRuntime.supportsReadProjection x = true := (Array.mem_filter.mp hxMem).2
    have hOpEq : RuntimeBinding.operation b = x := by
      peel hy
      cases hy; rfl
    rw [hOpEq] at hEq
    rw [hEq] at hSupp
    unfold ResidentRuntime.supportsReadProjection at hSupp
    cases op <;> simp [isClosureMatch, ResidentRuntime.readProjectionName?] at hIs hSupp
  · -- `.allocator`
    unfold applyStep at ok
    replace ok := transform_ok ok
    unfold ResidentAllocator.install at ok
    peel ok
    all_goals
      cases ok
      obtain ⟨f, hf, hF⟩ := hFrag
      exact ⟨hOpMem, f, Array.mem_append.mpr (.inl hf), hF⟩
  · -- `.closureProjections`
    unfold applyStep at ok
    replace ok := transform_ok ok
    unfold ResidentRuntime.internalizeClosureProjections at ok
    cases hHas : m.runtimeOperations.any isClosureApplicationOperation <;>
    · dsimp only at ok
      rw [hHas] at ok
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      peel ok
      unfold validateOutput at ok
      cases ok
      have hB := ‹(m.runtimeOperations.filter ResidentRuntime.supportsClosureProjection).mapM _ = Except.ok _›
      have hInt := ‹internalizeOperationsUnchecked _ _ = Except.ok out›
      refine internalizeOperationsUnchecked_preserves_closureMatch ?_ ?_ ?_ hInt
      · intro b hb hEq
        obtain ⟨x, hxMem, hy⟩ := array_mapM_mem hB b hb
        have hSupp : ResidentRuntime.supportsClosureProjection x = true := (Array.mem_filter.mp hxMem).2
        have hOpEq : RuntimeBinding.operation b = x := by
          peel hy
          cases hy; rfl
        rw [hOpEq] at hEq
        rw [hEq] at hSupp
        cases op <;> simp [isClosureMatch, ResidentRuntime.supportsClosureProjection,
          ResidentRuntime.closureProjectionName?, ResidentRuntime.closureProjectionCoordinate?] at hIs hSupp
      · exact hOpMem
      · exact hFrag

/-! ## 4. `Settled` property & injectivity of `takeClosureApplicationFunction` -/

private theorem calls_append {P : Name → Prop} {a b : List Fir.Wasm.Instruction}
    (ha : FirTalos.Binary.HelperStays.Calls P a) (hb : FirTalos.Binary.HelperStays.Calls P b) :
    FirTalos.Binary.HelperStays.Calls P (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
      rw [List.cons_append, FirTalos.Binary.HelperStays.Calls]
      rw [FirTalos.Binary.HelperStays.Calls] at ha
      exact ⟨ha.1, ih ha.2⟩

private theorem takeClosure_noObjectLike_of_noOps
    {ds : Array (Array AbiKind)} {globs : ClosureApplicationGlobals} {recycle : Bool}
    {tf : Fir.Wasm.Function}
    (hTf : takeClosureApplicationFunction ds globs recycle = .ok tf)
    (hNoInc : ∀ op, Fragment [.call (.runtime op)] tf.body → False) :
    ∀ d ∈ ds, ∀ k ∈ d, k.isObjectLike = false := by
  have hDesc : ∀ (idx : Nat) (body : List Fir.Wasm.Instruction),
      closureDescriptorApplicationBody ds globs idx recycle = .ok body →
      (∀ op, Fragment [.call (.runtime op)] body → False) →
      ∀ j, idx ≤ j → (hj : j < ds.size) → ∀ k ∈ ds[j], k.isObjectLike = false := by
    intro idx
    have hRec : ∀ (rem : Nat) (idx : Nat) (body : List Fir.Wasm.Instruction),
        ds.size - idx ≤ rem →
        closureDescriptorApplicationBody ds globs idx recycle = .ok body →
        (∀ op, Fragment [.call (.runtime op)] body → False) →
        ∀ j, idx ≤ j → (hj : j < ds.size) → ∀ k ∈ ds[j], k.isObjectLike = false := by
      intro rem
      induction rem with
      | zero =>
          intro idx body hRem _ _ j hLe hj; omega
      | succ rem ih =>
          intro idx body hRem hBody hNoOp j hLe hj k hk
          rw [closureDescriptorApplicationBody] at hBody
          have hIdxLt : idx < ds.size := Nat.lt_of_le_of_lt hLe hj
          simp only [hIdxLt, ↓reduceDIte, Bind.bind, Except.bind] at hBody
          cases hId : checkedClosureWord idx with
          | error _ => rw [hId] at hBody; cases hBody
          | ok id32 =>
              rw [hId] at hBody
              cases hFx : checkedClosureWord ds[idx].size with
              | error _ => rw [hFx] at hBody; cases hBody
              | ok fx32 =>
                  rw [hFx] at hBody
                  cases hBeg : beginClosureApplication globs ds[idx] recycle with
                  | error _ => rw [hBeg] at hBody; cases hBody
                  | ok bBody =>
                      rw [hBeg] at hBody
                      cases hRest : closureDescriptorApplicationBody ds globs (idx + 1) recycle with
                      | error _ => rw [hRest] at hBody; cases hBody
                      | ok rBody =>
                          rw [hRest] at hBody
                          simp only [pure, Except.pure, Except.ok.injEq] at hBody
                          subst body
                          have hNoRest : ∀ op, Fragment [.call (.runtime op)] rBody → False := by
                            intro op hFr
                            exact hNoOp op (fragment_cons_of_tail _ (fragment_cons_of_tail _
                              (fragment_append_right _ (.no (List.mem_singleton_self _) hFr))))
                          by_cases hEqIdx : j = idx
                          · subst hEqIdx
                            have hNoBeg : ∀ op, Fragment [.call (.runtime op)] bBody → False := by
                              intro op hFb
                              exact hNoOp op (fragment_cons_of_tail _ (fragment_cons_of_tail _
                                (fragment_append_right _ (.yes (List.mem_singleton_self _)
                                  (fragment_cons_of_tail _ (fragment_cons_of_tail _
                                    (fragment_append_right _ (.yes (List.mem_singleton_self _) hFb))))))))
                            by_contra hObj
                            have hObjTrue : k.isObjectLike = true := Bool.eq_true_of_not_eq_false hObj
                            obtain ⟨ci, hciLt, hciEq⟩ := Array.mem_iff_getElem.mp hk
                            have hInZip : (k, ci) ∈ ds[j].toList.zipIdx := by
                              rw [List.mem_iff_getElem]
                              refine ⟨ci, by simpa using hciLt, ?_⟩
                              simp [List.getElem_zipIdx, hciEq]
                            have hRetFrag : Fragment [.call (.runtime (.inc 1 true))]
                                (retainClosureCaptures ds[j]) := by
                              unfold retainClosureCaptures
                              obtain ⟨l, r, hEq⟩ := List.mem_iff_append.mp hInZip
                              rw [hEq, List.flatMap_append, List.flatMap_cons]
                              simp only [hObjTrue, ↓reduceIte]
                              refine fragment_append_right _ (fragment_append_left ?_)
                              unfold retainClosureCapture
                              refine fragment_cons_of_tail _ (fragment_cons_of_tail _
                                (fragment_append_right _ (.no (List.mem_singleton_self _)
                                  (fragment_cons_of_tail _ (fragment_cons_of_tail _ (.here [] []))))))
                            unfold beginClosureApplication at hBeg
                            simp only [Bind.bind, Except.bind] at hBeg
                            cases hPc : checkedClosureWord (projectedCaptureCount ds[j]) with
                            | error _ => rw [hPc] at hBeg; cases hBeg
                            | ok pc32 =>
                                rw [hPc] at hBeg
                                simp only [pure, Except.pure, Except.ok.injEq] at hBeg
                                subst bBody
                                exact hNoBeg (.inc 1 true)
                                  (fragment_append_right _
                                    (.no (List.mem_singleton_self _)
                                      (fragment_append_right _
                                        (.no (List.mem_singleton_self _)
                                          (fragment_append_right _
                                            (.no (List.mem_singleton_self _)
                                              (fragment_append_left
                                                (fragment_append_right _ hRetFrag))))))))
                          · exact ih (idx + 1) rBody (by omega) hRest hNoRest j (by omega) hj k hk
    intro body hBody hNoOp j hLe hj
    exact hRec (ds.size - idx) idx body (Nat.le_refl _) hBody hNoOp j hLe hj
  unfold takeClosureApplicationFunction at hTf
  simp only [Bind.bind, Except.bind] at hTf
  cases hDB : closureDescriptorApplicationBody ds globs 0 recycle with
  | error _ => rw [hDB] at hTf; cases hTf
  | ok dBody =>
      rw [hDB] at hTf
      simp only [pure, Except.pure, Except.ok.injEq] at hTf
      subst tf
      have hNoDB : ∀ op, Fragment [.call (.runtime op)] dBody → False := by
        intro op hFd
        apply hNoInc op
        refine fragment_append_left ?_
        unfold closureHeapBody liveClosureBody requireFlag
        exact fragment_append_right _ (.no (List.mem_singleton_self _)
          (fragment_append_right _ (.yes (List.mem_singleton_self _)
            (fragment_append_right _ (.yes (List.mem_singleton_self _)
              (fragment_append_right _ (.yes (List.mem_singleton_self _) hFd)))))))
      intro d hd k hk
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hd
      exact hDesc 0 dBody hDB hNoDB j (Nat.zero_le _) hj k hk

private theorem takeClosure_noObjectLike_of_emptyOps
    {m : Fir.Wasm.Module} {globs : ClosureApplicationGlobals} {recycle : Bool}
    {tf : Fir.Wasm.Function}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hOps : m.runtimeOperations = #[])
    (hMem : tf ∈ m.functions)
    (hTf : takeClosureApplicationFunction m.closureDescriptors globs recycle = .ok tf) :
    ∀ d ∈ m.closureDescriptors, ∀ k ∈ d, k.isObjectLike = false := by
  refine takeClosure_noObjectLike_of_noOps hTf fun op hFrag => ?_
  have hIn := collectRuntimeOps_indexed hMem hFrag (List.mem_singleton_self _)
  rw [← (validateModule_facts hValid).2.2, hOps] at hIn
  simp at hIn

private theorem calls_append_iff {P : Name → Prop} {a b : List Fir.Wasm.Instruction} :
    FirTalos.Binary.HelperStays.Calls P (a ++ b) ↔
    FirTalos.Binary.HelperStays.Calls P a ∧ FirTalos.Binary.HelperStays.Calls P b := by
  induction a with
  | nil => simp [FirTalos.Binary.HelperStays.Calls]
  | cons hd tl ih =>
      simp only [List.cons_append, FirTalos.Binary.HelperStays.Calls, ih, and_assoc]

mutual
private theorem instNoSelfTail_of_callsNe (f : Fir.Wasm.Function) (i : Fir.Wasm.Instruction)
    (hC : FirTalos.Binary.HelperStays.CallsOne (fun n => n ≠ f.name) i) :
    instructionContainsDirectSelfTailCall f i = false := by
  cases i with
  | call t =>
      cases t with
      | declaration _ => rfl
      | runtime _ => rw [FirTalos.Binary.HelperStays.CallsOne] at hC; exact hC.elim
  | block l b =>
      rw [FirTalos.Binary.HelperStays.CallsOne] at hC
      simp [instructionContainsDirectSelfTailCall, noSelfTail_of_callsNe f b hC]
  | loop l b =>
      rw [FirTalos.Binary.HelperStays.CallsOne] at hC
      simp [instructionContainsDirectSelfTailCall, noSelfTail_of_callsNe f b hC]
  | ifElse t e =>
      rw [FirTalos.Binary.HelperStays.CallsOne] at hC
      simp [instructionContainsDirectSelfTailCall,
        noSelfTail_of_callsNe f t hC.1, noSelfTail_of_callsNe f e hC.2]
  | _ => rfl
termination_by sizeOf i

private theorem noSelfTail_of_callsNe (f : Fir.Wasm.Function) (p : List Fir.Wasm.Instruction)
    (hC : FirTalos.Binary.HelperStays.Calls (fun n => n ≠ f.name) p) :
    containsDirectSelfTailCall f p = false := by
  rw [containsDirectSelfTailCall.eq_def]
  split
  · rename_i callee
    simp only [FirTalos.Binary.HelperStays.Calls, FirTalos.Binary.HelperStays.CallsOne] at hC
    exact beq_false_of_ne hC.1
  · rename_i callee _ _
    simp only [FirTalos.Binary.HelperStays.Calls, FirTalos.Binary.HelperStays.CallsOne] at hC
    simp [beq_false_of_ne hC.1]
  · rename_i hd tl _ _
    rw [FirTalos.Binary.HelperStays.Calls] at hC
    rw [instNoSelfTail_of_callsNe f hd hC.1, noSelfTail_of_callsNe f tl hC.2]
    rfl
  · rfl
termination_by sizeOf p
end

private theorem numericExternalName_ne_of_char4 (d : Name) (s : String) (c : Char)
    (h4 : s.toList[4]? = some c) (hNe : c ≠ 'e') :
    ResidentNumeric.externalName d ≠ Name.mkSimple s := by
  intro hEq
  unfold ResidentNumeric.externalName Name.mkSimple at hEq
  injection hEq with _ hStr
  have hL : (toString "fir_ext_" ++ toString (d.toString.replace "." "_")).toList[4]? = some 'e' := by
    change ("fir_ext_" ++ d.toString.replace "." "_").toList[4]? = some 'e'
    rw [String.toList_append]; rfl
  rw [hStr, h4] at hL
  cases hL
  exact hNe rfl

private theorem isHelper_of_fir_char4 (s : String) (c : Char)
    (hPref : "fir_".toList.isPrefixOf s.toList = true)
    (h4 : s.toList[4]? = some c) (hNe : c ≠ 'e') :
    FirTalos.Binary.HelperStays.isHelper (Name.mkSimple s) = true := by
  unfold Name.mkSimple FirTalos.Binary.HelperStays.isHelper
  rw [hPref]
  simp only [Bool.true_and, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  intro hC
  rw [Array.contains_iff_exists_mem_beq] at hC
  obtain ⟨x, hx, hEq⟩ := hC
  obtain ⟨d, _, rfl⟩ := Array.mem_map.mp hx
  exact numericExternalName_ne_of_char4 d s c h4 hNe (eq_of_beq hEq).symm

private theorem isHelper_releasedBlockRecyclerName :
    FirTalos.Binary.HelperStays.isHelper ResidentRuntime.releasedBlockRecyclerName = true :=
  isHelper_of_fir_char4 "fir_heap_recycle" 'h' rfl rfl (by decide)

private theorem isHelper_takeClosureApplicationName :
    FirTalos.Binary.HelperStays.isHelper takeClosureApplicationName = true :=
  isHelper_of_fir_char4 "fir_take_closure_application" 't' rfl rfl (by decide)

private theorem takeClosure_settled
    {ds : Array (Array AbiKind)} {globs : ClosureApplicationGlobals} {recycle : Bool}
    {tf : Fir.Wasm.Function}
    (hTf : takeClosureApplicationFunction ds globs recycle = .ok tf)
    (hNoObj : ∀ d ∈ ds, ∀ k ∈ d, k.isObjectLike = false) :
    FirTalos.Binary.HelperStays.Settled tf ∧
    FirTalos.Binary.HelperStays.Calls (fun n => n = ResidentRuntime.releasedBlockRecyclerName) tf.body := by
  have hRetEmpty : ∀ d ∈ ds, retainClosureCaptures d = [] := by
    intro d hd
    unfold retainClosureCaptures
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    have hK : p.1 ∈ d := by
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx] at hEq
      have hP1 : p.1 = d[i] := by rw [← hEq]; simp
      rw [hP1]; exact Array.getElem_mem (by simpa using hi)
    simp [hNoObj d hd p.1 hK]
  have hCallsGen : ∀ (P : Name → Prop),
      (recycle = true → P ResidentRuntime.releasedBlockRecyclerName) →
      FirTalos.Binary.HelperStays.Calls P tf.body := by
    intro P hRecP
    have hCanP : FirTalos.Binary.HelperStays.Calls P
        (ResidentRuntime.canonicalClosureApplicationRelease recycle) := by
      cases recycle
      · simp [ResidentRuntime.canonicalClosureApplicationRelease, offset,
          FirTalos.Binary.HelperStays.Calls, FirTalos.Binary.HelperStays.CallsOne]
      · simp [ResidentRuntime.canonicalClosureApplicationRelease, offset,
          FirTalos.Binary.HelperStays.Calls, FirTalos.Binary.HelperStays.CallsOne, hRecP rfl]
    have hDescP : ∀ (rem idx : Nat) (body : List Fir.Wasm.Instruction),
        ds.size - idx ≤ rem →
        closureDescriptorApplicationBody ds globs idx recycle = .ok body →
        FirTalos.Binary.HelperStays.Calls P body := by
      intro rem
      induction rem with
      | zero =>
          intro idx body hRem hBody
          rw [closureDescriptorApplicationBody] at hBody
          have hNotLt : ¬ idx < ds.size := by omega
          simp only [hNotLt, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at hBody
          subst body
          simp [FirTalos.Binary.HelperStays.Calls, FirTalos.Binary.HelperStays.CallsOne]
      | succ rem ih =>
          intro idx body hRem hBody
          rw [closureDescriptorApplicationBody] at hBody
          by_cases hLt : idx < ds.size
          · simp only [hLt, ↓reduceDIte, Bind.bind, Except.bind] at hBody
            cases hId : checkedClosureWord idx with
            | error _ => rw [hId] at hBody; cases hBody
            | ok _ =>
                rw [hId] at hBody
                cases hFx : checkedClosureWord ds[idx].size with
                | error _ => rw [hFx] at hBody; cases hBody
                | ok _ =>
                    rw [hFx] at hBody
                    cases hBeg : beginClosureApplication globs ds[idx] recycle with
                    | error _ => rw [hBeg] at hBody; cases hBody
                    | ok bBody =>
                        rw [hBeg] at hBody
                        cases hRest : closureDescriptorApplicationBody ds globs (idx + 1) recycle with
                        | error _ => rw [hRest] at hBody; cases hBody
                        | ok rBody =>
                            rw [hRest] at hBody
                            simp only [pure, Except.pure, Except.ok.injEq] at hBody
                            subst body
                            have hBegP : FirTalos.Binary.HelperStays.Calls P bBody := by
                              unfold beginClosureApplication at hBeg
                              simp only [Bind.bind, Except.bind] at hBeg
                              cases hPc : checkedClosureWord (projectedCaptureCount ds[idx]) with
                              | error _ => rw [hPc] at hBeg; cases hBeg
                              | ok pc32 =>
                                  rw [hPc] at hBeg
                                  simp only [pure, Except.pure, Except.ok.injEq] at hBeg
                                  subst bBody
                                  rw [hRetEmpty ds[idx] (Array.getElem_mem hLt)]
                                  by_cases hZ : (pc32 == 0) = true <;>
                                    simp [hZ, clearClosureApplication, loadFlags, equalsConst,
                                      offset, calls_append_iff,
                                      FirTalos.Binary.HelperStays.Calls,
                                      FirTalos.Binary.HelperStays.CallsOne, hCanP]
                            have hRestP := ih (idx + 1) rBody (by omega) hRest
                            simp [equalsConst, offset, FirTalos.Binary.HelperStays.Calls,
                              FirTalos.Binary.HelperStays.CallsOne, hBegP, hRestP]
          · simp only [hLt, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at hBody
            subst body
            simp [FirTalos.Binary.HelperStays.Calls, FirTalos.Binary.HelperStays.CallsOne]
    unfold takeClosureApplicationFunction at hTf
    simp only [Bind.bind, Except.bind] at hTf
    cases hDB : closureDescriptorApplicationBody ds globs 0 recycle with
    | error _ => rw [hDB] at hTf; cases hTf
    | ok dBody =>
        rw [hDB] at hTf
        simp only [pure, Except.pure, Except.ok.injEq] at hTf
        subst tf
        have hDBP := hDescP ds.size 0 dBody (Nat.le_refl _) hDB
        unfold closureHeapBody liveClosureBody requireFlag loadFlags equalsConst offset
        simp [FirTalos.Binary.HelperStays.Calls,
          FirTalos.Binary.HelperStays.CallsOne, hDBP]
  have hTfName : tf.name = takeClosureApplicationName := by
    unfold takeClosureApplicationFunction at hTf
    simp only [Bind.bind, Except.bind] at hTf
    cases hDB : closureDescriptorApplicationBody ds globs 0 recycle with
    | error _ => rw [hDB] at hTf; cases hTf
    | ok _ =>
        rw [hDB] at hTf
        simp only [pure, Except.pure, Except.ok.injEq] at hTf
        rw [← hTf]
  exact ⟨⟨by rw [hTfName]; decide,
    hCallsGen (fun n => FirTalos.Binary.HelperStays.isHelper n = true)
      (fun _ => isHelper_releasedBlockRecyclerName),
    noSelfTail_of_callsNe tf tf.body (by
      rw [hTfName]
      exact hCallsGen (fun n => n ≠ takeClosureApplicationName) (fun _ => by decide))⟩,
    hCallsGen (fun n => n = ResidentRuntime.releasedBlockRecyclerName) (fun _ => rfl)⟩

private theorem takeClosure_globals_inj
    {ds : Array (Array AbiKind)} {g₁ g₂ : ClosureApplicationGlobals} {r₁ r₂ : Bool}
    {f₁ f₂ : Fir.Wasm.Function}
    (hPos : 0 < ds.size)
    (h1 : takeClosureApplicationFunction ds g₁ r₁ = .ok f₁)
    (h2 : takeClosureApplicationFunction ds g₂ r₂ = .ok f₂)
    (hBodyEq : f₁.body = f₂.body) :
    ClosureApplicationGlobals.object g₁ = ClosureApplicationGlobals.object g₂ ∧
    ClosureApplicationGlobals.remaining g₁ = ClosureApplicationGlobals.remaining g₂ := by
  unfold takeClosureApplicationFunction at h1 h2
  simp only [Bind.bind, Except.bind] at h1 h2
  cases hD1 : closureDescriptorApplicationBody ds g₁ 0 r₁ with
  | error _ => rw [hD1] at h1; cases h1
  | ok d1 =>
      rw [hD1] at h1
      cases hD2 : closureDescriptorApplicationBody ds g₂ 0 r₂ with
      | error _ => rw [hD2] at h2; cases h2
      | ok d2 =>
          rw [hD2] at h2
          simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
          subst f₁; subst f₂
          dsimp only at hBodyEq
          have hHeapEq : closureHeapBody d1 = closureHeapBody d2 := List.append_cancel_right hBodyEq
          unfold closureHeapBody liveClosureBody requireFlag loadFlags equalsConst offset at hHeapEq
          simp only [List.cons_append, List.nil_append, List.cons.injEq,
            Fir.Wasm.Instruction.ifElse.injEq, true_and, and_true] at hHeapEq
          rw [closureDescriptorApplicationBody] at hD1 hD2
          simp only [hPos, ↓reduceDIte, Bind.bind, Except.bind] at hD1 hD2
          cases hId : checkedClosureWord 0 with
          | error _ => rw [hId] at hD1; cases hD1
          | ok id32 =>
              rw [hId] at hD1 hD2
              cases hFx : checkedClosureWord ds[0].size with
              | error _ => rw [hFx] at hD1; cases hD1
              | ok fx32 =>
                  rw [hFx] at hD1 hD2
                  cases hB1 : beginClosureApplication g₁ ds[0] r₁ with
                  | error _ => rw [hB1] at hD1; cases hD1
                  | ok b1 =>
                      rw [hB1] at hD1
                      cases hR1 : closureDescriptorApplicationBody ds g₁ 1 r₁ with
                      | error _ => rw [hR1] at hD1; cases hD1
                      | ok _ =>
                          rw [hR1] at hD1
                          cases hB2 : beginClosureApplication g₂ ds[0] r₂ with
                          | error _ => rw [hB2] at hD2; cases hD2
                          | ok b2 =>
                              rw [hB2] at hD2
                              cases hR2 : closureDescriptorApplicationBody ds g₂ 1 r₂ with
                              | error _ => rw [hR2] at hD2; cases hD2
                              | ok _ =>
                                  rw [hR2] at hD2
                                  simp only [pure, Except.pure, Except.ok.injEq] at hD1 hD2
                                  rw [← hD1, ← hD2] at hHeapEq
                                  simp only [equalsConst, List.cons_append, List.nil_append,
                                    List.cons.injEq, Fir.Wasm.Instruction.ifElse.injEq,
                                    true_and, and_true] at hHeapEq
                                  have hBEq : b1 = b2 := hHeapEq.1
                                  unfold beginClosureApplication at hB1 hB2
                                  simp only [Bind.bind, Except.bind] at hB1 hB2
                                  cases hPc : checkedClosureWord (projectedCaptureCount ds[0]) with
                                  | error _ => rw [hPc] at hB1; cases hB1
                                  | ok pc32 =>
                                      rw [hPc] at hB1 hB2
                                      simp only [pure, Except.pure, Except.ok.injEq] at hB1 hB2
                                      rw [← hB1, ← hB2] at hBEq
                                      simp only [equalsConst, List.cons_append, List.nil_append,
                                        List.cons.injEq, Fir.Wasm.Instruction.globalGet.injEq,
                                        Fir.Wasm.Instruction.globalSet.injEq, true_and, and_true] at hBEq
                                      exact ⟨hBEq.1, hBEq.2.2.1⟩

private theorem takeClosure_empty_indep {g₁ g₂ : ClosureApplicationGlobals} {r : Bool} :
    takeClosureApplicationFunction #[] g₁ r = takeClosureApplicationFunction #[] g₂ r := by
  unfold takeClosureApplicationFunction
  simp [closureDescriptorApplicationBody, Bind.bind, Except.bind, pure, Except.pure]

/-! ## 5. End-to-end cache-free `compileBinaryArtifact` global & helper placement -/

private def midPreCacheSteps : List ResidentLinker.Step :=
  [.constructors, .immediateNaturals, .partialApplications, .setters, .increments,
    .releases, .tagSetters]

private def postCacheSteps : List ResidentLinker.Step :=
  [.scalarBoxesAvailable, .numericAvailable, .bigNumeric, .natArithmeticAvailable,
    .fixedWidthAvailable, .floatAvailable, .arraysTrustedAvailable,
    .byteArraysTrustedAvailable, .natModAvailable, .natShiftAvailable,
    .platformAvailable, .usizeAvailable, .stringOperationsAvailable,
    .hashAvailable, .nameAvailable, .stringLiterals, .fallbacksAvailable]

private theorem availableClosedApp_split (m : Fir.Wasm.Module) :
    ∃ preAlloc : List ResidentLinker.Step,
      (∀ s ∈ preAlloc, s = .getTag ∨ s = .isShared ∨ s = .getObjTagNatAvailable ∨ s = .readProjections) ∧
      (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps).toList =
        (preAlloc ++ [.allocator, .closureProjections, .closureMatches] ++ midPreCacheSteps) ++
        (.cacheSets :: (postCacheSteps ++ [.directSelfTailCallsAvailable])) := by
  unfold ResidentLinker.availableCommonSteps ResidentLinker.commonSteps
    ResidentLinker.closedApplicationFamilySteps
  cases hGT : m.runtimeOperations.contains .getTag <;>
  cases hIS : m.runtimeOperations.contains .isShared
  · refine ⟨[.getObjTagNatAvailable, .readProjections], by simp, ?_⟩
    simp [midPreCacheSteps, postCacheSteps]
  · refine ⟨[.isShared, .getObjTagNatAvailable, .readProjections], by simp, ?_⟩
    simp [midPreCacheSteps, postCacheSteps]
  · refine ⟨[.getTag, .getObjTagNatAvailable, .readProjections], by simp, ?_⟩
    simp [midPreCacheSteps, postCacheSteps]
  · refine ⟨[.getTag, .isShared, .getObjTagNatAvailable, .readProjections], by simp, ?_⟩
    simp [midPreCacheSteps, postCacheSteps]

private theorem applySteps_append_ok {xs ys : List ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (ok : applySteps false (xs ++ ys) m = .ok out) :
    ∃ mid, applySteps false xs m = .ok mid ∧ applySteps false ys mid = .ok out := by
  induction xs generalizing m with
  | nil => exact ⟨m, rfl, ok⟩
  | cons s rest ih =>
      rw [List.cons_append, applySteps] at ok
      obtain ⟨m1, h1, h2⟩ := boundOk ok
      obtain ⟨mid, hRest, hYs⟩ := ih h2
      exact ⟨mid, by rw [applySteps, h1]; exact hRest, hYs⟩

private theorem applySteps_stay {steps : List ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (ok : applySteps false steps m = .ok out) :
    FirTalos.Binary.HelperStays.Stay m.functions out.functions := by
  induction steps generalizing m with
  | nil => cases ok; exact .refl _
  | cons s rest ih =>
      rw [applySteps] at ok
      obtain ⟨mid, h1, h2⟩ := boundOk ok
      exact (FirTalos.Binary.HelperStays.step s m mid h1).trans (ih h2)

private theorem applySteps_preAlloc {preAlloc : List ResidentLinker.Step}
    (hPre : ∀ s ∈ preAlloc, s = .getTag ∨ s = .isShared ∨ s = .getObjTagNatAvailable ∨ s = .readProjections)
    {m out : Fir.Wasm.Module}
    (ok : applySteps false preAlloc m = .ok out) :
    out.globals = m.globals ∧ out.initializers = m.initializers ∧
    (∀ op, isClosureMatch op = true → op ∈ m.runtimeOperations →
      (∃ f ∈ m.functions, Fragment [.call (.runtime op)] f.body) →
      op ∈ out.runtimeOperations ∧ ∃ f ∈ out.functions, Fragment [.call (.runtime op)] f.body) := by
  induction preAlloc generalizing m with
  | nil =>
      cases ok
      exact ⟨rfl, rfl, fun _ _ h1 h2 => ⟨h1, h2⟩⟩
  | cons s rest ih =>
      rw [applySteps] at ok
      obtain ⟨mid, h1, h2⟩ := boundOk ok
      have hS := hPre s (List.mem_cons_self ..)
      have hMeta := step_preserves_data_and_init s m mid h1
      have hMidGlob : mid.globals = m.globals := by
        apply hMeta.2.2 <;> (rcases hS with rfl | rfl | rfl | rfl <;> intro h <;> cases h)
      obtain ⟨hOutGlob, hOutInit, hOutCM⟩ := ih (fun x hx => hPre x (List.mem_cons_of_mem _ hx)) h2
      refine ⟨hOutGlob.trans hMidGlob, hOutInit.trans hMeta.2.1, fun op hIs hOpM hFragM => ?_⟩
      have hS6 : s = .getTag ∨ s = .isShared ∨ s = .getObjTagNatAvailable ∨
          s = .readProjections ∨ s = .allocator ∨ s = .closureProjections := by
        rcases hS with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
      obtain ⟨hMidOp, hMidFrag⟩ := preMatch_step_preserves_closureMatch hS6 hIs hOpM hFragM h1
      exact hOutCM op hIs hMidOp hMidFrag

private theorem pruneToExports_cacheFree_shape {m n : Fir.Wasm.Module} {exports : Array Name}
    (hInit : m.initializers = #[])
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok n) :
    ∃ live : Name → Bool,
      n.functions.toList = m.functions.toList.filter (fun f => live f.name) ∧
      n.initializers = #[] ∧
      n.globals = m.globals := by
  have hPlaceId : ∀ (names : Array Name) (at_ : Std.HashMap Name Nat),
      Linker.place names at_ 0 0 = id := by
    intro names at_
    funext i
    unfold Linker.place remapGlobalIndex
    simp [pure, Except.pure]
  have hMapId : ∀ (xs : List Fir.Wasm.Function),
      xs.map (fun f => { f with body := Linker.regl id f.body }) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        rw [List.map_cons, Linker.regl_id, ih]
  unfold ResidentDeadCode.pruneToExports ResidentDeadCode.prune at ok
  peel ok
  cases ok
  have hRem := Linker.remapFunctions (mapM_at (by assumption))
  rw [Array.toList_filter] at hRem
  dsimp only at hRem
  have hCache0 : ∀ (fs : Array Fir.Wasm.Function) (is : Array Name), is = #[] →
      ({ m with functions := fs, exports := exports, initializers := is } : Fir.Wasm.Module).cacheGlobalKinds.size = 0 := by
    intro fs is his; simp [Fir.Wasm.Module.cacheGlobalKinds, his]
  have hOldCache : ({ m with exports := exports } : Fir.Wasm.Module).cacheGlobalKinds.size = 0 := by
    simp [Fir.Wasm.Module.cacheGlobalKinds, hInit]
  have hNewInit : ∀ (p : Name → Bool), m.initializers.filter p = #[] := by
    intro p; simp [hInit]
  simp only [hOldCache, hCache0 _ _ (hNewInit _), hPlaceId, hMapId] at hRem
  exact ⟨_, hRem, hNewInit _, rfl⟩

private theorem arrayExternalName_ne_takeClosure (d : Name) :
    ResidentArray.externalName d ≠ takeClosureApplicationName := by
  intro hEq
  unfold ResidentArray.externalName takeClosureApplicationName Name.mkSimple at hEq
  injection hEq with _ hStr
  have hL : (toString "fir_ext_" ++ toString (d.toString.replace "." "_")).toList[4]? = some 'e' := by
    change ("fir_ext_" ++ d.toString.replace "." "_").toList[4]? = some 'e'
    rw [String.toList_append]; rfl
  rw [hStr] at hL
  cases hL

private theorem free_takeClosureApplicationName : Linker.Free takeClosureApplicationName := by
  refine ⟨by decide, by decide, fun h hm => ?_⟩
  have hMem : h.name ∈ (ResidentArray.boundsFunctions none).toList.map (·.name) :=
    List.mem_map.mpr ⟨h, Array.mem_toList_iff.mpr hm, rfl⟩
  rw [boundsFunctions_names_list] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with hEq | hEq | hEq | hEq | hEq | hEq <;>
    rw [hEq] <;> exact arrayExternalName_ne_takeClosure _

private theorem prepare_preserves_storage {m : Fir.Wasm.Module} (hInit : m.initializers = #[]) :
    (BinaryNames.prepare m).dataSegments = m.dataSegments ∧
    (BinaryNames.prepare m).globals = m.globals ∧
    (BinaryNames.prepare m).initializers = #[] := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact ⟨rfl, rfl, hInit⟩
  · unfold rewrite; dsimp only; exact ⟨rfl, rfl, by simp [hInit]⟩

private theorem internalizeOperationsUnchecked_stay
    {bs : Array RuntimeBinding} {mIn mOut : Fir.Wasm.Module}
    (hBInt : internalizeOperationsUnchecked bs mIn = .ok mOut) :
    FirTalos.Binary.HelperStays.Stay mIn.functions mOut.functions := by
  intro fn hFnMem hFnSettled
  unfold internalizeOperationsUnchecked at hBInt
  peel hBInt
  · cases hBInt; exact ⟨fn, hFnMem, .refl fn⟩
  all_goals
    cases hBInt
    let names := bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
      (fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding))
    have hSameFn := FirTalos.Binary.HelperStays.runtimeBatch_rewrites names fn hFnSettled
    have hForMem : ∀ (bs' : Array RuntimeBinding)
        (acc out : Array Fir.Wasm.Function × Std.HashMap Name Fir.Wasm.Function × Array Fir.Wasm.Function)
        (g : Fir.Wasm.Function),
        g ∈ acc.1 →
        (forIn bs' acc fun binding s => (match s.2.1.get? (RuntimeBinding.name binding) with
          | none => pure (ForInStep.yield
              (s.1.push (RuntimeBinding.function binding),
               s.2.1.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
               s.2.2.push (RuntimeBinding.function binding)))
          | some existing => do
              unless existing == RuntimeBinding.function binding do
                throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding))
              pure (ForInStep.yield s) : Except ResidentRuntime.LinkError _)) = .ok out →
        g ∈ out.1 := by
      intro bs' acc out g hg hFor
      rw [← Array.forIn_toList] at hFor
      generalize bs'.toList = list at hFor
      induction list generalizing acc with
      | nil => cases hFor; exact hg
      | cons b rest ih =>
          rw [List.forIn_cons] at hFor
          cases hGet : acc.2.1.get? (RuntimeBinding.name b) with
          | none =>
              simp only [hGet] at hFor
              exact ih _ (Array.mem_push_of_mem _ hg) hFor
          | some existing =>
              simp only [hGet] at hFor
              by_cases hEq : (existing == RuntimeBinding.function b) = true
              · simp only [hEq, ↓reduceIte] at hFor
                exact ih _ hg hFor
              · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hFor
                cases hFor
    exact ⟨{ fn with body := fn.body.map (rewriteRuntimeInstructionBatch names) },
      hForMem bs _ _ _ (Array.mem_map.mpr ⟨fn, hFnMem, rfl⟩) (by assumption),
      hSameFn⟩

private theorem internalizeClosureMatches_installs_take
    {m out : Fir.Wasm.Module} {ds : Array (Array AbiKind)}
    (hNonEmpty : (m.runtimeOperations.filter isClosureMatch).isEmpty = false)
    (hExist : existingClosureApplicationGlobals m = .ok (ClosureApplicationGlobals.mk 1 2))
    (hDS : m.closureDescriptors = ds)
    (hNoObj : ∀ d ∈ ds, ∀ k ∈ d, k.isObjectLike = false)
    (hStep : applyStep false .closureMatches m = .ok out) :
    ∃ recycle₀ tf₀ g0,
      takeClosureApplicationFunction ds (ClosureApplicationGlobals.mk 1 2) recycle₀ = .ok tf₀ ∧
      g0 ∈ out.functions ∧
      FirTalos.Binary.HelperStays.Same tf₀ g0 := by
  unfold applyStep at hStep
  replace hStep := transform_ok hStep
  unfold ResidentRuntime.internalizeClosureMatches at hStep
  peel hStep
  all_goals
    first
    | (have hEmpty : (m.runtimeOperations.filter isClosureMatch).isEmpty = true := by assumption
       rw [hNonEmpty] at hEmpty; cases hEmpty)
    | (unfold validateOutput at hStep
       cases hStep
       have hGlobsEq : _ = ClosureApplicationGlobals.mk 1 2 :=
         Except.ok.inj ((‹existingClosureApplicationGlobals m = Except.ok _›).symm.trans hExist)
       have hTf0 := ‹takeClosureApplicationFunction m.closureDescriptors _ _ = Except.ok _›
       rw [hGlobsEq, hDS] at hTf0
       have hSettled0 := (takeClosure_settled hTf0 hNoObj).1
       have hIntCM := ‹internalizeOperationsUnchecked _ { m with functions := m.functions.push _ } = Except.ok out›
       obtain ⟨g0, hG0Mem, hSame0⟩ :=
         internalizeOperationsUnchecked_stay hIntCM _ Array.mem_push_self hSettled0
       exact ⟨_, _, g0, hTf0, hG0Mem, hSame0⟩)

private theorem compileBinaryArtifact_cacheFree_core
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[]) :
    art.linked.initializers = #[] ∧
    art.linked.cacheGlobalKinds = #[] ∧
    art.linked.runtimeOperations = #[] ∧
    Fir.Wasm.validateModule art.linked = .ok () ∧
    HeapStart art.linked 0 ∧
    (∀ k, HeapStart art.linked k → k = 0) ∧
    CacheFreeLinkedGlobals art.linked.globals ∧
    (HasClosureMatchOp art.source →
      art.linked.globals = #[{ kind := .uint32, init := .i32 66568 }, closureObjDecl, closureRemDecl] ∧
      ((∀ d ∈ art.linked.closureDescriptors, ∀ k ∈ d, k.isObjectLike = false) →
        (∃ g ∈ art.linked.functions, g.name = takeClosureApplicationName) →
        ∃ recycle₀ tf₀ tfOut,
          takeClosureApplicationFunction art.linked.closureDescriptors
            (ClosureApplicationGlobals.mk 1 2) recycle₀ = .ok tf₀ ∧
          tfOut ∈ art.linked.functions ∧
          tfOut.name = takeClosureApplicationName ∧
          tfOut.body = tf₀.body)) := by
  have okOrig := ok
  have hSrcEq := compileBinaryArtifact_source ok
  unfold compileBinaryArtifact at ok
  rw [hSrcEq] at ok
  simp only [Bind.bind, Except.bind] at ok
  let mod0 := BinaryNames.prepare art.source
  let exps := entries.map Fir.Wasm.Symbol.binaryName
  let pol := ResidentLinker.closedApplicationAvailablePolicy mod0 exps
  cases hLink : ResidentPanicReport.link { capacity := floorReportBytes } pol mod0 with
  | error _ =>
      dsimp only [mod0, exps, pol] at hLink
      rw [hLink] at ok
      simp [Except.mapError] at ok
  | ok pair =>
      obtain ⟨linked, desc⟩ := pair
      have hLinkRaw : ResidentPanicReport.link { capacity := floorReportBytes }
          (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
            (entries.map Fir.Wasm.Symbol.binaryName))
          (BinaryNames.prepare art.source) = .ok (linked, desc) := hLink
      rw [hLinkRaw] at ok
      simp only [Except.mapError] at ok
      have hArtLinked : art.linked = linked ∧ linked.runtimeOperations = #[] := by
        peel ok
        simp only [pure, Except.pure, Except.ok.injEq] at ok
        exact ⟨congrArg BinaryArtifact.linked ok.symm, Array.isEmpty_iff.mp (by assumption)⟩
      obtain ⟨hLinkedEq, hLinkedOps⟩ := hArtLinked
      subst hLinkedEq
      -- Unpack `ResidentPanicReport.link`
      have hLink' := hLink
      unfold ResidentPanicReport.link at hLink'
      obtain ⟨⟨p, d'⟩, hInst, hLink'⟩ := boundOk hLink'
      dsimp only at hLink'
      obtain ⟨l, hLM, hLink'⟩ := boundOk hLink'
      obtain ⟨r, hResRange, hLink'⟩ := boundOk hLink'
      cases hLink'
      have hEmptyStorage := lowerWithTailCalls_empty_storage hSrcEq
      obtain ⟨hPrepD, hPrepG, hPrepInit⟩ := prepare_preserves_storage hCacheFree
      have hPrepData : mod0.dataSegments = #[] := hPrepD.trans hEmptyStorage.1
      have hPrepGlob : mod0.globals = #[] := hPrepG.trans hEmptyStorage.2.1
      obtain ⟨hPData, hPlaced⟩ := Linker.install_data hInst
      obtain ⟨hPInit, hPGlob, hPOps, hPValid⟩ := installFunctions_init_globals hInst
      rw [hPrepData] at hPData hPlaced
      rw [hPrepInit] at hPInit
      rw [hPrepGlob] at hPGlob
      have hDescEq : desc = { start := 1024, byteLength := 65544 } := (Except.ok.inj hPlaced).symm
      have hDescFinish : desc.finish = 66568 := by rw [hDescEq]; rfl
      -- Unpack `ResidentLinker.linkModule`
      have hLM' := mapError_ok hLM
      unfold ResidentLinker.linkModule at hLM'
      obtain ⟨_, _, hLM'⟩ := boundOk hLM'
      rw [hPValid] at hLM'
      dsimp only [pol, ResidentLinker.closedApplicationAvailablePolicy] at hLM'
      obtain ⟨routed, hRoute', hLM'⟩ := boundOk hLM'
      have hRoute : CachedExport.route p ((exps ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName) = .ok routed :=
        mapError_ok hRoute'
      have hRoutedEq : routed = p := route_of_empty_init hPInit hRoute
      subst routed
      obtain ⟨_, _, hLM'⟩ := boundOk hLM'
      let pRef : Fir.Wasm.Module := { p with functions := p.functions.map (ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (ResidentLinker.availableCommonSteps mod0 ++ ResidentLinker.closedApplicationFamilySteps) p)) }
      obtain ⟨preAlloc, hPreAllocMem, hSplitSteps⟩ := availableClosedApp_split mod0
      have hRelIn : (ResidentLinker.availableCommonSteps mod0 ++ ResidentLinker.closedApplicationFamilySteps).contains .releases = true := by
        rw [Array.contains_iff_exists_mem_beq]
        refine ⟨.releases, Array.mem_toList_iff.mp ?_, rfl⟩
        rw [hSplitSteps]
        simp [midPreCacheSteps]
      let pSpec := ResidentRelease.specializeCheckedDecrements pRef
      simp only [hRelIn, ↓reduceIte] at hLM'
      obtain ⟨s, hTails, hLM'⟩ := boundOk hLM'
      cases hValS : Fir.Wasm.validateModule s with
      | error _ => rw [hValS] at hLM'; cases hLM'
      | ok _ =>
      rw [hValS] at hLM'
      dsimp only at hLM'
      obtain ⟨x, hPlanned, hLM'⟩ := boundOk hLM'
      have hPlannedOrig := hPlanned
      obtain ⟨pruned, hPruneErr', hLM'⟩ := boundOk hLM'
      have hPruneErr : ResidentDeadCode.pruneToExports x
          ((exps ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName) false = .ok pruned :=
        transform_ok hPruneErr'
      obtain ⟨_, _, hLM'⟩ := boundOk hLM'
      cases hLM'
      -- Properties of `s`
      have hSInit : s.initializers = #[] := by
        rcases ResidentLinker.sourceTailCalls_ok hTails with rfl | rfl <;> exact hPInit
      have hSGlob : s.globals = #[] := by
        rcases ResidentLinker.sourceTailCalls_ok hTails with rfl | rfl <;> exact hPGlob
      -- Split `applyStepsPlanned` into pre-cache, `.cacheSets`, post-cache, and tail-calls!
      rw [hSplitSteps] at hPlanned
      have hPreNonMat : ∀ st ∈ preAlloc ++ [.allocator, .closureProjections, .closureMatches] ++ midPreCacheSteps,
          requiresMaterializedBodies st = false ∧ isTailCallStep st = false := by
        intro st hst
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with (h1 | rfl | rfl | rfl) | h2
        · rcases hPreAllocMem st h1 with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · simp only [midPreCacheSteps, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      have hPostNonMat : ∀ st ∈ postCacheSteps,
          requiresMaterializedBodies st = false ∧ isTailCallStep st = false := by
        intro st hst
        simp only [postCacheSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      have hMidNoGlob : ∀ st ∈ midPreCacheSteps,
          st ≠ .allocator ∧ st ≠ .closureProjections ∧ st ≠ .closureMatches ∧ st ≠ .cacheSets := by
        intro st hst
        simp only [midPreCacheSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; cases h))
      have hPostNoGlob : ∀ st ∈ postCacheSteps,
          st ≠ .allocator ∧ st ≠ .closureProjections ∧ st ≠ .closureMatches ∧ st ≠ .cacheSets := by
        intro st hst
        simp only [postCacheSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; cases h))
      rw [applyStepsPlanned_append_nonMat _ _ hPreNonMat] at hPlanned
      simp only [Array.empty_append] at hPlanned
      rw [applyStepsPlanned] at hPlanned
      simp only [requiresMaterializedBodies, isTailCallStep, Bool.false_eq_true, ↓reduceIte] at hPlanned
      obtain ⟨m1, hPlan1, hPlanned⟩ := boundOk hPlanned
      obtain ⟨m2, hCacheStep, hPlanned⟩ := boundOk hPlanned
      rw [applyStepsPlanned_append_nonMat _ _ hPostNonMat] at hPlanned
      simp only [Array.empty_append] at hPlanned
      rw [applyStepsPlanned] at hPlanned
      simp only [isTailCallStep, ↓reduceIte] at hPlanned
      obtain ⟨m3, hPlan3, hPlanned⟩ := boundOk hPlanned
      rw [applyStepsPlanned] at hPlanned
      have hXEq : x = helperTailCalls s.functions.size m3 := by
        unfold applyPersistentPlan at hPlanned
        simp [pure, Except.pure] at hPlanned; exact hPlanned.symm
      -- Analyze Stage 1 (`hPlan1`: `preAlloc ++ [.allocator, .closureProjections, .closureMatches] ++ midPreCacheSteps`)
      rcases persistentPlan _ s m1 hPlan1 with ⟨hEmpty1, _⟩ | ⟨pl1, _, rPlan1⟩
      · simp at hEmpty1
      have hSteps1 : applySteps false (preAlloc ++ [.allocator, .closureProjections, .closureMatches] ++ midPreCacheSteps)
          (probeModule s) = .ok pl1 := by
        simpa using rPlan1.steps
      rw [List.append_assoc] at hSteps1
      obtain ⟨pA, hPreSteps, hSteps1⟩ := applySteps_append_ok hSteps1
      rw [List.cons_append, applySteps] at hSteps1
      obtain ⟨pAlloc, hAllocStep, hSteps1⟩ := boundOk hSteps1
      rw [List.cons_append, applySteps] at hSteps1
      obtain ⟨pCProj, hCProjStep, hSteps1⟩ := boundOk hSteps1
      rw [List.cons_append, applySteps] at hSteps1
      obtain ⟨pCMatch, hCMatchStep, hMidSteps⟩ := boundOk hSteps1
      -- Globals & initializers through Stage 1
      obtain ⟨hPAGlob, hPAInit, hPACM⟩ := applySteps_preAlloc hPreAllocMem hPreSteps
      have hPAGlob0 : pA.globals = #[] := hPAGlob.trans hSGlob
      have hPAInit0 : pA.initializers = #[] := hPAInit.trans hSInit
      obtain ⟨hAllocGlob, hAllocInit, hAllocOps, hAllocFns⟩ := allocator_step_globals hPAGlob0 hAllocStep
      rw [hPAInit0] at hAllocInit
      obtain ⟨hCPGlobCase, hCPInit⟩ := closureProjections_step_globals hAllocGlob hCProjStep
      rw [hAllocInit] at hCPInit
      obtain ⟨hCMGlob, hCMInit⟩ := closureMatches_step_globals hCMatchStep
      rw [hCPInit] at hCMInit
      obtain ⟨_, hMidInit, hMidGlobFn⟩ := applySteps_preserves_data_and_init midPreCacheSteps hMidSteps
      have hPl1Glob : pl1.globals = pCProj.globals := (hMidGlobFn hMidNoGlob).trans hCMGlob
      have hPl1Init : pl1.initializers = #[] := hMidInit.trans hCMInit
      have hM1Glob : m1.globals = pCProj.globals := rPlan1.rest.2.2.2.2.trans hPl1Glob
      have hM1Init : m1.initializers = #[] := rPlan1.rest.2.1.trans hPl1Init
      -- Stage 2 (`.cacheSets`)
      obtain ⟨hM2Glob, hM2Init⟩ := cacheSets_step_globals_of_empty_init hM1Init hCacheStep
      -- Stage 3 (`postCacheSteps` + `helperTailCalls`)
      have hM3GlobInit : m3.globals = m2.globals ∧ m3.initializers = #[] := by
        rcases persistentPlan _ m2 m3 hPlan3 with ⟨_, rfl⟩ | ⟨pl3, _, rPlan3⟩
        · exact ⟨rfl, hM2Init⟩
        · obtain ⟨_, hPl3Init, hPl3GlobFn⟩ := applySteps_preserves_data_and_init _ rPlan3.steps
          exact ⟨rPlan3.rest.2.2.2.2.trans (hPl3GlobFn (by simpa using hPostNoGlob)),
            rPlan3.rest.2.1.trans (hPl3Init.trans hM2Init)⟩
      have hXGlob : x.globals = pCProj.globals := by
        rw [hXEq]; exact hM3GlobInit.1.trans (hM2Glob.trans hM1Glob)
      have hXInit : x.initializers = #[] := by
        rw [hXEq]; exact hM3GlobInit.2
      -- Pruning (`ResidentDeadCode.pruneToExports`)
      obtain ⟨live, hPrunedFns, hPrunedInit, hPrunedGlobEq⟩ :=
        pruneToExports_cacheFree_shape hXInit hPruneErr
      have hPrunedGlob : l.globals = pCProj.globals := hPrunedGlobEq.trans hXGlob
      -- `installBounds` + `reserveRange`
      have hBndGlob : (ResidentPanicReport.installBounds desc l).globals = pCProj.globals := by
        unfold ResidentPanicReport.installBounds; dsimp only; split <;> exact hPrunedGlob
      have hBndInit : (ResidentPanicReport.installBounds desc l).initializers = #[] := by
        unfold ResidentPanicReport.installBounds; dsimp only; split <;> exact hPrunedInit
      have hPreGlobShape : PreReserveCacheFreeGlobals (ResidentPanicReport.installBounds desc l).globals := by
        rw [hBndGlob]
        rcases hCPGlobCase with ⟨_, h3⟩ | ⟨_, h1⟩
        · exact .inr h3
        · exact .inl h1
      obtain ⟨hLInit, hLCache, hLGlobCases⟩ :=
        reserveRange_cacheFree_globals hDescFinish hPreGlobShape hBndInit hResRange
      obtain ⟨kRes, hResStruct⟩ := reserveRange_reserved hResRange
      have hLValid : Fir.Wasm.validateModule art.linked = .ok () := hResStruct.valid.2
      obtain ⟨kHeap, hStartK⟩ := compiled_heapStart okOrig
      have hKUnique : ∀ k, HeapStart art.linked k → k = 0 := by
        intro k hk
        have hAt := hk.start
        simp only [hLCache, Array.size_empty, Nat.sub_zero] at hAt
        rcases hLGlobCases with ⟨_, hG1⟩ | ⟨_, hG3⟩
        · rw [hG1] at hAt
          have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
          simp at hLt; omega
        · rw [hG3] at hAt
          have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
          have hNe1 : k ≠ 1 := by intro h; rw [h] at hAt; cases hAt
          have hNe2 : k ≠ 2 := by intro h; rw [h] at hAt; cases hAt
          simp at hLt; omega
      have hStart0 : HeapStart art.linked 0 := by rw [← hKUnique kHeap hStartK]; exact hStartK
      have hCacheFreeGlobs : CacheFreeLinkedGlobals art.linked.globals := by
        rcases hLGlobCases with ⟨_, hG1⟩ | ⟨_, hG3⟩
        · exact .inl hG1
        · exact .inr hG3
      refine ⟨hLInit, hLCache, hLinkedOps, hLValid, hStart0, hKUnique, hCacheFreeGlobs, ?_⟩
      -- Now handle the `HasClosureMatchOp art.source` branch!
      intro hSrcCM
      have hMod0CM : HasClosureMatchOp mod0 := prepare_preserves_hasClosureMatch hSrcCM
      have hPCM : HasClosureMatchOp p := by
        obtain ⟨op, hMem, hIs⟩ := hMod0CM
        exact ⟨op, hPOps op hMem, hIs⟩
      have hPSpecCM : HasClosureMatchOp pSpec := by
        obtain ⟨op, hMem, hIs⟩ := hPCM
        have hOpsEqP := (validateModule_facts hPValid).2.2
        rw [hOpsEqP] at hMem
        obtain ⟨f, hf, hFrag⟩ := has_fragment_of_collectRuntimeOps hMem
        refine ⟨op, ?_, hIs⟩
        unfold pSpec ResidentRelease.specializeCheckedDecrements
        dsimp only
        have hRefMem : ResidentCallSite.refineFunctionLocals
            (availableCallSiteRewrites (ResidentLinker.availableCommonSteps mod0 ++ ResidentLinker.closedApplicationFamilySteps) p)
            f ∈ pRef.functions :=
          Array.mem_map.mpr ⟨f, hf, rfl⟩
        have hRefBody : (ResidentCallSite.refineFunctionLocals
            (availableCallSiteRewrites (ResidentLinker.availableCommonSteps mod0 ++ ResidentLinker.closedApplicationFamilySteps) p)
            f).body = f.body :=
          refineFunctionLocals_body _ f
        exact collectRuntimeOps_indexed (Array.mem_map.mpr ⟨_, hRefMem, rfl⟩)
          (specializeCheckedDecrementInstructions_preserves_closureMatch _ hIs _ (hRefBody ▸ hFrag))
          (List.mem_singleton_self _)
      have hSCM : HasClosureMatchOp s := by
        obtain ⟨op, hMem, hIs⟩ := hPSpecCM
        rcases ResidentLinker.sourceTailCalls_ok hTails with rfl | rfl
        · exact ⟨op, hMem, hIs⟩
        · exact ⟨op, hMem, hIs⟩
      obtain ⟨opCM, hOpS, hIsCM⟩ := hSCM
      -- Show `opCM ∈ (probeModule s).runtimeOperations` AND `Fragment [.call (.runtime opCM)] probe.body`
      have hProbeOp : opCM ∈ (probeModule s).runtimeOperations := hOpS
      have hProbeFrag : ∃ f ∈ (probeModule s).functions, Fragment [.call (.runtime opCM)] f.body := by
        refine ⟨_, Array.mem_push_self, ?_⟩
        obtain ⟨idx, hLt, hEq⟩ := Array.mem_iff_getElem.mp hOpS
        have hTargetMem : (CallTarget.runtime opCM, idx) ∈
            (s.runtimeOperations.map CallTarget.runtime ++
              ((s.imports.filterMap (·.declaration?)).filter fun name => !s.functions.any (·.name == name)).map CallTarget.declaration).toList.zipIdx := by
          rw [List.mem_iff_getElem]
          refine ⟨idx, by simp; omega, ?_⟩
          simp only [List.getElem_zipIdx, Array.toList_append, Array.toList_map,
            List.getElem_append_left (by simp [hLt] : idx < (s.runtimeOperations.toList.map CallTarget.runtime).length),
            List.getElem_map, Array.getElem_toList, hEq, Nat.zero_add]
        have hBlkMem : Fir.Wasm.Instruction.block (rewriteProbeLabel idx) [.call (.runtime opCM)] ∈
            ((s.runtimeOperations.map CallTarget.runtime ++
              ((s.imports.filterMap (·.declaration?)).filter fun name => !s.functions.any (·.name == name)).map CallTarget.declaration).toList.zipIdx.map
              fun (target, index) => Fir.Wasm.Instruction.block (rewriteProbeLabel index) [.call target]) :=
          List.mem_map.mpr ⟨(.runtime opCM, idx), hTargetMem, rfl⟩
        exact .block hBlkMem (.here [] [])
      -- Propagate `opCM` through `preAlloc`, `.allocator`, and `.closureProjections`!
      obtain ⟨hPAOp, hPAFrag⟩ := hPACM opCM hIsCM hProbeOp hProbeFrag
      have hAllocOp : opCM ∈ pAlloc.runtimeOperations := hAllocOps ▸ hPAOp
      have hAllocFrag : ∃ f ∈ pAlloc.functions, Fragment [.call (.runtime opCM)] f.body := by
        obtain ⟨f, hf, hF⟩ := hPAFrag
        exact ⟨f, hAllocFns f hf, hF⟩
      -- At `.closureProjections`: `isClosureApplicationOperation opCM = true`, forcing 3 globals!
      have hIsAppOp : isClosureApplicationOperation opCM = true := by
        cases opCM <;> simp [isClosureMatch, isClosureApplicationOperation] at hIsCM ⊢
      have hAnyApp : pAlloc.runtimeOperations.any isClosureApplicationOperation = true :=
        Array.any_eq_true.mpr ⟨_, Array.mem_iff_getElem.mp hAllocOp |>.choose_spec.1, by
          rw [Array.mem_iff_getElem.mp hAllocOp |>.choose_spec.2]; exact hIsAppOp⟩
      have hCPGlob3 : pCProj.globals = #[heapStartGlobal, closureObjDecl, closureRemDecl] := by
        rcases hCPGlobCase with ⟨_, h3⟩ | ⟨hF, _⟩
        · exact h3
        · rw [hAnyApp] at hF; cases hF
      have hLGlob3 : art.linked.globals = #[{ kind := .uint32, init := .i32 66568 }, closureObjDecl, closureRemDecl] := by
        rcases hLGlobCases with ⟨h1, _⟩ | ⟨_, h3⟩
        · rw [hBndGlob, hCPGlob3] at h1; cases h1
        · exact h3
      refine ⟨hLGlob3, fun hNoObj hSurvive => ?_⟩
      -- Propagate `opCM` through `.closureProjections` so `.closureMatches` runs its nonempty branch!
      obtain ⟨hCPOp, _⟩ := preMatch_step_preserves_closureMatch (.inr (.inr (.inr (.inr (.inr rfl)))))
        hIsCM hAllocOp hAllocFrag hCProjStep
      -- Unpack `.closureMatches` (`hCMatchStep`) with nonempty `operations`!
      have hCMNonEmpty : (pCProj.runtimeOperations.filter isClosureMatch).isEmpty = false := by
        have hMemF : opCM ∈ pCProj.runtimeOperations.filter isClosureMatch :=
          Array.mem_filter.mpr ⟨hCPOp, hIsCM⟩
        have hPos : 0 < (pCProj.runtimeOperations.filter isClosureMatch).size :=
          Array.size_pos_of_mem hMemF
        simp [Array.isEmpty, Nat.ne_of_gt hPos]
      have hCPCache : pCProj.cacheGlobalKinds = #[] := by
        simp [Fir.Wasm.Module.cacheGlobalKinds, hCPInit]
      have hExistGlobs : existingClosureApplicationGlobals pCProj =
          .ok (ClosureApplicationGlobals.mk 1 2) := by
        unfold existingClosureApplicationGlobals
        rw [hCPGlob3, hCPCache]
        rfl
      have hDSMatch : pCProj.closureDescriptors = art.linked.closureDescriptors := by
        have hPreTab : pCProj.closureDescriptors = s.closureDescriptors := by
          have h1 := FirTalos.Binary.ClosureTables.plainSteps preAlloc (probeModule s) pA hPreSteps
          have h2 := FirTalos.Binary.ClosureTables.step .allocator pA pAlloc hAllocStep
          have h3 := FirTalos.Binary.ClosureTables.step .closureProjections pAlloc pCProj hCProjStep
          exact (congrArg Prod.snd h3).trans ((congrArg Prod.snd h2).trans (congrArg Prod.snd h1))
        have hSLinkedTab : art.linked.closureDescriptors = s.closureDescriptors := by
          have hR := congrArg Fir.Wasm.Module.closureDescriptors hResStruct.rest
          have hB : (ResidentPanicReport.installBounds desc l).closureDescriptors = l.closureDescriptors := by
            unfold ResidentPanicReport.installBounds; dsimp only; split <;> rfl
          have hPr := congrArg Prod.snd (FirTalos.Binary.ClosureTables.prune hPruneErr)
          have hPl := congrArg Prod.snd (FirTalos.Binary.ClosureTables.plannedSteps _ _ #[] s x hPlannedOrig)
          exact hR.trans (hB.trans (hPr.trans hPl))
        exact hPreTab.trans hSLinkedTab.symm
      obtain ⟨recycle₀, tf₀, g0, hTf0Ok, hG0InCM, hSame0⟩ :=
        internalizeClosureMatches_installs_take hCMNonEmpty hExistGlobs hDSMatch hNoObj hCMatchStep
      -- Transport `tf₀` from `pCMatch` through `midPreCacheSteps`, `rPlan1`, `.cacheSets`, `postCacheSteps`, `helperTailCalls`, `pruneToExports`, `installBounds`, `reserveRange`!
      obtain ⟨hSettled0, hCallsRec0⟩ := takeClosure_settled hTf0Ok hNoObj
      have hTf0Name : tf₀.name = takeClosureApplicationName := by
        unfold takeClosureApplicationFunction at hTf0Ok
        simp only [Bind.bind, Except.bind] at hTf0Ok
        cases hDB : closureDescriptorApplicationBody art.linked.closureDescriptors _ 0 recycle₀ with
        | error _ => rw [hDB] at hTf0Ok; cases hTf0Ok
        | ok _ => rw [hDB] at hTf0Ok; simp only [pure, Except.pure, Except.ok.injEq] at hTf0Ok; rw [← hTf0Ok]
      obtain ⟨tfPl1, hTfPl1Mem, hSamePl1'⟩ := applySteps_stay hMidSteps g0 hG0InCM (hSame0.settled hSettled0)
      have hSamePl1 := hSame0.trans hSamePl1'
      -- `tfPl1` is a NEW function (not in `s` skeletons/probe), so it lands in `m1.functions`!
      have hInM1 : ∃ tfM1 ∈ m1.functions, FirTalos.Binary.HelperStays.Same tf₀ tfM1 := by
        have hNew : FirTalos.Binary.HelperStays.Has pl1.functions [tf₀] := fun f hf => by
          rw [List.mem_singleton.mp hf]; exact ⟨tfPl1, hTfPl1Mem, hSamePl1⟩
        have hReal : ∀ f ∈ [tf₀], f.body ≠ [] ∧ FirTalos.Binary.HelperStays.isHelper f.name = true := by
          intro f hf; rw [List.mem_singleton.mp hf]
          refine ⟨?_, by rw [hTf0Name]; exact isHelper_takeClosureApplicationName⟩
          unfold takeClosureApplicationFunction at hTf0Ok
          simp only [Bind.bind, Except.bind] at hTf0Ok
          cases hDB : closureDescriptorApplicationBody art.linked.closureDescriptors _ 0 recycle₀ with
          | error _ => rw [hDB] at hTf0Ok; cases hTf0Ok
          | ok _ => rw [hDB] at hTf0Ok; simp only [pure, Except.pure, Except.ok.injEq] at hTf0Ok; rw [← hTf0Ok]; simp
        have hHasM1 := FirTalos.Binary.HelperStays.plan_new rPlan1 hNew hReal
        exact hHasM1 tf₀ (List.mem_singleton_self _)
      obtain ⟨tfM1, hTfM1Mem, hSameM1⟩ := hInM1
      obtain ⟨gRec, hRecM1, _⟩ := FirTalos.Binary.HelperStays.plan_allocator
        (pre := preAlloc) (mid := .closureProjections :: .closureMatches :: midPreCacheSteps)
        (by simp [List.append_assoc]) hPlan1
      let grp := [tf₀, ResidentAllocator.recycleFunction gRec, ResidentAllocator.setFrontierFunction gRec]
      have hGrp : FirTalos.Binary.HelperStays.Group grp := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hfRest
        · refine ⟨hSettled0, FirTalos.Binary.HelperStays.Calls.imp ?_ _ hCallsRec0⟩
          intro n hn
          exact ⟨ResidentAllocator.recycleFunction gRec, by simp [grp], by rw [hn]; rfl⟩
        · have hRG := FirTalos.Binary.HelperStays.recycle_group gRec f hfRest
          refine ⟨hRG.1, FirTalos.Binary.HelperStays.Calls.imp ?_ _ hRG.2⟩
          intro n ⟨h, hh, hEq⟩
          exact ⟨h, List.mem_cons_of_mem _ hh, hEq⟩
      have hHasM1Grp : FirTalos.Binary.HelperStays.Has m1.functions grp := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hfRest
        · exact ⟨tfM1, hTfM1Mem, hSameM1⟩
        · exact hRecM1 f hfRest
      have hHasM2Grp : FirTalos.Binary.HelperStays.Has m2.functions grp :=
        hHasM1Grp.stay hGrp (FirTalos.Binary.HelperStays.step .cacheSets m1 m2 hCacheStep)
      have hHasM3Grp : FirTalos.Binary.HelperStays.Has m3.functions grp :=
        FirTalos.Binary.HelperStays.plan_keeps hPlan3 hGrp hHasM2Grp
      obtain ⟨tfM3, hTfM3Mem, hSameM3⟩ := hHasM3Grp tf₀ (List.mem_cons_self ..)
      obtain ⟨tfX, hTfXMem, hSameX⟩ :=
        FirTalos.Binary.HelperStays.tails_stay s.functions.size m3 tfM3 hTfM3Mem (hSameM3.settled hSettled0)
      have hSameX' := hSameM3.trans hSameX
      rw [← hXEq] at hTfXMem
      -- Since `takeClosureApplicationName` survived into `art.linked.functions`, `live takeClosureApplicationName = true`!
      obtain ⟨gSurv, hGSurvMem, hGSurvName⟩ := hSurvive
      obtain ⟨gBnd, hGBndMem, hGBndName⟩ := Linker.reserveRange_names hResRange hGSurvMem
      have hLiveTake : live takeClosureApplicationName = true := by
        rcases Linker.installBounds_names hGBndMem with hApp | ⟨gPr, hGPrMem, hGPrName⟩
        · rw [hGBndName, hGSurvName] at hApp
          exact absurd hApp (by decide)
        · rw [← Array.mem_toList_iff, hPrunedFns] at hGPrMem
          have hLiveOrig := (List.mem_filter.mp hGPrMem).2
          rw [hGPrName, hGBndName, hGSurvName] at hLiveOrig
          exact hLiveOrig
      have hTfXName : tfX.name = takeClosureApplicationName := hSameX'.name.trans hTf0Name
      have hTfXPruned : tfX ∈ l.functions := by
        rw [← Array.mem_toList_iff, hPrunedFns]
        exact List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hTfXMem, by rw [hTfXName]; exact hLiveTake⟩
      have hTfXFree : Linker.Free tfX.name := hTfXName ▸ free_takeClosureApplicationName
      have hTfXBnd : tfX ∈ (ResidentPanicReport.installBounds desc l).functions :=
        Linker.installBounds_keeps desc l hTfXPruned hTfXFree
      have hTfXLinked : tfX ∈ art.linked.functions :=
        Linker.reserveRange_keeps hResRange hTfXBnd hTfXFree.1
      exact ⟨recycle₀, tf₀, tfX, hTf0Ok, hTfXLinked, hTfXName, hSameX'.body⟩

/-! ## 6. Public theorems: exact global placement, `ClosureGlobalsIdle`, and first-call consumers -/

/-- Exact cache-free linked global layout derived directly from `compileBinaryArtifact`:
- zero cache initializers and zero cache globals,
- zero remaining runtime operations,
- the allocator frontier global is uniquely `k = 0` (`HeapStart art.linked 0`),
- `art.linked.globals` is either `#[{ kind := .uint32, init := .i32 66568 }]`
  (no closure-application operations) or
  `#[{ kind := .uint32, init := .i32 66568 }, closureObjDecl, closureRemDecl]`
  (with closure-application globals at indices `1` and `2`). -/
theorem compiled_cacheFree_globals_shape
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[]) :
    art.linked.initializers = #[] ∧
    art.linked.cacheGlobalKinds = #[] ∧
    art.linked.runtimeOperations = #[] ∧
    HeapStart art.linked 0 ∧
    (∀ k, HeapStart art.linked k → k = 0) ∧
    CacheFreeLinkedGlobals art.linked.globals := by
  obtain ⟨hInit, hCache, hOps, _, hStart0, hKUnique, hGlobs, _⟩ :=
    compileBinaryArtifact_cacheFree_core ok hCacheFree
  exact ⟨hInit, hCache, hOps, hStart0, hKUnique, hGlobs⟩

/-- Exact closure-application global placement on any cache-free compiled binary
artifact whose lowered source module uses a `.closureMatches` operation:
- `art.linked.globals` is identically
  `#[{ kind := .uint32, init := .i32 66568 }, closureObjDecl, closureRemDecl]`,
- any installed `takeClosureApplicationFunction` helper in `art.linked.functions`
  is emitted identically with `(objGlobal, remGlobal) = (1, 2)`,
- and whenever `0 < art.linked.closureDescriptors.size`, its global indices are
  uniquely `objGlobal = 1 ∧ remGlobal = 2`. -/
theorem compiled_cacheFree_closureApp_globals
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[])
    (hHasCM : HasClosureMatchOp art.source) :
    art.linked.globals = #[{ kind := .uint32, init := .i32 66568 }, closureObjDecl, closureRemDecl] ∧
    ∀ {objGlobal remGlobal : Nat} {recycle : Bool} {tfSym : Fir.Wasm.Function},
      tfSym ∈ art.linked.functions →
      takeClosureApplicationFunction art.linked.closureDescriptors
        (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym →
      takeClosureApplicationFunction art.linked.closureDescriptors
        (ClosureApplicationGlobals.mk 1 2) recycle = .ok tfSym ∧
      (0 < art.linked.closureDescriptors.size → objGlobal = 1 ∧ remGlobal = 2) := by
  obtain ⟨_, _, hOps, hValid, _, _, _, hCM⟩ := compileBinaryArtifact_cacheFree_core ok hCacheFree
  obtain ⟨hGlobs3, hTake⟩ := hCM hHasCM
  refine ⟨hGlobs3, fun {objGlobal remGlobal recycle tfSym} hTfMem hEmit => ?_⟩
  by_cases hPos : 0 < art.linked.closureDescriptors.size
  · have hNoObj := takeClosure_noObjectLike_of_emptyOps hValid hOps hTfMem hEmit
    have hTfName : tfSym.name = takeClosureApplicationName := by
      unfold takeClosureApplicationFunction at hEmit
      simp only [Bind.bind, Except.bind] at hEmit
      cases hDB : closureDescriptorApplicationBody art.linked.closureDescriptors _ 0 recycle with
      | error _ => rw [hDB] at hEmit; cases hEmit
      | ok _ => rw [hDB] at hEmit; simp only [pure, Except.pure, Except.ok.injEq] at hEmit; rw [← hEmit]
    obtain ⟨recycle₀, tf₀, tfOut, hTf0Ok, hTfOutMem, hTfOutName, hTfOutBody⟩ :=
      hTake hNoObj ⟨tfSym, hTfMem, hTfName⟩
    have hEqOut : tfSym = tfOut :=
      unique_function_of_valid hValid hTfMem hTfOutMem (hTfName.trans hTfOutName.symm)
    have hBodyEq : tfSym.body = tf₀.body := (congrArg Fir.Wasm.Function.body hEqOut).trans hTfOutBody
    obtain ⟨hObj1, hRem2⟩ := takeClosure_globals_inj hPos hEmit hTf0Ok hBodyEq
    subst hObj1; subst hRem2
    exact ⟨hEmit, fun _ => ⟨rfl, rfl⟩⟩
  · have hEmpty : art.linked.closureDescriptors = #[] :=
      Array.eq_empty_of_size_eq_zero (by omega)
    rw [hEmpty] at hEmit ⊢
    rw [takeClosure_empty_indep (g₁ := ClosureApplicationGlobals.mk objGlobal remGlobal)
      (g₂ := ClosureApplicationGlobals.mk 1 2)] at hEmit
    exact ⟨hEmit, fun h => by simp at h⟩

private theorem translated_initialStore_globals_cacheFree3
    {source : Fir.Wasm.Module} {rows : List Wasm.Function}
    (hCache : source.cacheGlobalKinds = #[])
    (hGlobs : source.globals = #[{ kind := .uint32, init := .i32 66568 }, closureObjDecl, closureRemDecl]) :
    ((translated source rows).initialStore : Store Unit).globals.globals =
      [.i32 66568, .i32 0, .i32 0] := by
  simp [Wasm.Module.initialStore, translated, FirTalos.globalDecls, hCache, hGlobs,
    closureObjDecl, closureRemDecl, FirTalos.globalValue]

/-- Derive `ClosureGlobalsIdle` directly from `compileBinaryArtifact` and
`binaryInitialStore` on every cache-free compiled start with a `.closureMatches`
operation: zero assumed initial global values and zero assumed disjointness! -/
theorem compiled_cacheFree_closureGlobalsIdle
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table} {a₀ : Store Host}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[])
    (hHasCM : HasClosureMatchOp art.source)
    (d : Decoded art.linked art.bytes rows decoded)
    (hStart : HeapStart art.linked k)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hEmptyGlobals : a₀.globals.globals = []) :
    ClosureGlobalsIdle T k 1 2 a₀ (binaryInitialStore (translated art.linked rows) init) := by
  obtain ⟨_, hCache, _, _, _, hKUnique, _, hCM⟩ := compileBinaryArtifact_cacheFree_core ok hCacheFree
  obtain ⟨hGlobs3, _⟩ := hCM hHasCM
  obtain ⟨k', setter, hStart'⟩ := compiled_frontierSetter ok d
  have hk0 : k = 0 := hKUnique k hStart
  have hk'0 : k' = 0 := hKUnique k' hStart'
  subst hk0; subst hk'0
  have hInitGlobs := translated_initialStore_globals_cacheFree3 (rows := rows) hCache hGlobs3
  have hStore := binaryInitialStore_eq_of_blocks d setter hStart'.data related
  have hAt1 : (binaryInitialStore (translated art.linked rows) init).globals.globals[1]? =
      some (.i32 0) := by
    rw [hStore]
    simp only [setFrontierStore]
    rw [List.getElem?_set_ne (by decide : (0 : Nat) ≠ 1), hInitGlobs]
    rfl
  have hAt2 : (binaryInitialStore (translated art.linked rows) init).globals.globals[2]? =
      some (.i32 0) := by
    rw [hStore]
    simp only [setFrontierStore]
    rw [List.getElem?_set_ne (by decide : (0 : Nat) ≠ 2), hInitGlobs]
    rfl
  exact {
    objZero := hAt1
    remInBounds := ⟨.i32 0, hAt2⟩
    objNeFront := by decide
    remNeFront := by decide
    objNeRem := by decide
    objSeparate := fun _ hi => by simp [hEmptyGlobals] at hi
    remSeparate := fun _ hi => by simp [hEmptyGlobals] at hi
  }

/-- Same `ClosureGlobalsIdle` derivation parameterized by the caller's exact
`(objGlobal, remGlobal)` whenever `takeClosureApplicationFunction` is installed
in `art.linked.functions` and `0 < art.linked.closureDescriptors.size`. -/
theorem compiled_cacheFree_closureGlobalsIdle_of_installed
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k objGlobal remGlobal : Nat}
    {recycle : Bool} {tfSym : Fir.Wasm.Function}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table} {a₀ : Store Host}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[])
    (hHasCM : HasClosureMatchOp art.source)
    (d : Decoded art.linked art.bytes rows decoded)
    (hStart : HeapStart art.linked k)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hEmptyGlobals : a₀.globals.globals = [])
    (hTfMem : tfSym ∈ art.linked.functions)
    (hEmitTake : takeClosureApplicationFunction art.linked.closureDescriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    (hPos : 0 < art.linked.closureDescriptors.size) :
    ClosureGlobalsIdle T k objGlobal remGlobal a₀
      (binaryInitialStore (translated art.linked rows) init) := by
  obtain ⟨_, hInst⟩ := compiled_cacheFree_closureApp_globals ok hCacheFree hHasCM
  obtain ⟨hObj1, hRem2⟩ := (hInst hTfMem hEmitTake).2 hPos
  subst hObj1; subst hRem2
  exact compiled_cacheFree_closureGlobalsIdle ok hCacheFree hHasCM d hStart related hEmptyGlobals

private theorem callIndex_of_mem_valid_closed
    {m : Fir.Wasm.Module} {rows : List Wasm.Function} {f : Fir.Wasm.Function}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hClosed : m.imports = #[])
    (hTranslated : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    (hMem : f ∈ m.functions) :
    ∃ idx wf,
      FirTalos.callIndex? m (.declaration f.name) = some idx ∧
      FirTalos.function m f = .ok wf ∧
      rows[idx]? = some wf := by
  obtain ⟨i, hLt, hAt⟩ := Array.mem_iff_getElem.mp hMem
  have hAny : ∃ j, m.functions.findIdx? (·.name == f.name) = some j := by
    cases hFind : m.functions.findIdx? (·.name == f.name) with
    | some j => exact ⟨j, rfl⟩
    | none =>
        have hAll := Array.findIdx?_eq_none_iff.mp hFind
        have := hAll f hMem
        simp at this
  obtain ⟨idx, hFind⟩ := hAny
  obtain ⟨hIdxLt, hIdxName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFind
  have hAtIdx : m.functions[idx]? = some m.functions[idx] := Array.getElem?_eq_getElem hIdxLt
  have hEq : m.functions[idx] = f :=
    unique_function_of_valid hValid (Array.mem_of_getElem? hAtIdx) hMem (eq_of_beq hIdxName)
  have hCallIdx : FirTalos.callIndex? m (.declaration f.name) = some idx := by
    unfold FirTalos.callIndex?
    have hImpNone : FirTalos.findImportTarget? m (.declaration f.name) = none := by
      unfold FirTalos.findImportTarget?; rw [hClosed]; simp
    have hFnSome : FirTalos.findFunctionTarget? m f.name = some idx := by
      unfold FirTalos.findFunctionTarget?
      rw [hFind, hClosed]
      simp
    simp [hImpNone, hFnSome]
  obtain ⟨wf, hRowAt, hAdapt⟩ := list_mapM_getElem? hTranslated
    (index := idx) (x := f) (by rw [← hEq]; simp [hAtIdx])
  exact ⟨idx, wf, hCallIdx, hAdapt, hRowAt⟩

/-- First-call `.Return` consumer on a cache-free compiled start: combines
`compiled_hostedStoreRel_start`, compiler-derived `ClosureGlobalsIdle`,
derived `closureDispatch.toList.Nodup`, and `d.translated` directly into
`closureMatches_hostedStoreRel_mismatch_or_persistent_return`. Zero assumed
initial globals, zero assumed disjointness, and zero assumed `Nodup`! -/
theorem compiled_cacheFree_first_closureMatches_return
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table}
    {observe : ConcreteExternalEvent → Option Observed}
    {i objGlobal remGlobal arity fixed : Nat} {fn : Lean.Name} {recycle : Bool}
    {f tfSym : Fir.Wasm.Function}
    {a₀ a' : Store Host} {args vs tail : List Value}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[])
    (hHasCM : HasClosureMatchOp art.source)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hHeap : a₀.host.runtime.heap =
      sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem
        (binaryInitialStore (translated art.linked rows) init).mem.pages)
    (hWorld : a₀.host.runtime.world = init.world)
    (hTrace : a₀.host.runtime.trace = #[])
    (hDispatch : a₀.host.closureDispatch = art.linked.closureDispatch)
    (hDescriptors : a₀.host.closureDescriptors = art.linked.closureDescriptors)
    (hNoFailure : a₀.host.failure? = none)
    (hEmptyGlobals : a₀.globals.globals = [])
    (hFAt : art.linked.functions[i]? = some f)
    (hEmitMatch : closureMatchFunction art.linked.closureDispatch true (.closureMatches fn arity fixed) = .ok f)
    (hTfMem : tfSym ∈ art.linked.functions)
    (hEmitTake : takeClosureApplicationFunction art.linked.closureDescriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    (live : ClosureJustified a₀ args)
    (ran : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)).invoke a₀ args = .Return vs a')
    (persistentOnMatch : ∀ bits md,
      args = [.i32 bits] → vs = [.i32 1] →
      readClosureMetadata a₀.host.runtime.heap a₀.host.closureDispatch
        a₀.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    HeapStart art.linked 0 ∧
    TerminatesWith {} (translated art.linked rows) i
      (binaryInitialStore (translated art.linked rows) init) (args.reverse ++ tail)
      (fun b' out => out = vs ++ tail ∧
        HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) 0
          init.world art.linked.closureDispatch art.linked.closureDescriptors
          (ReportImage (translated art.linked rows) observe) a' b') := by
  obtain ⟨_, _, _, hStart0, hKUnique, _⟩ := compiled_cacheFree_globals_shape ok hCacheFree
  obtain ⟨k, hStartK, hRelK⟩ := compiled_hostedStoreRel_start (T := T) (observe := observe)
    ok d related hHeap hWorld hTrace hDispatch hDescriptors hNoFailure
    (fun _ _ h => by simp [hEmptyGlobals] at h)
    (fun _ _ h => by simp [hEmptyGlobals] at h)
    (fun _ _ _ h => by simp [hEmptyGlobals] at h)
  have hk0 : k = 0 := hKUnique k hStartK
  subst hk0
  have hIdle := compiled_cacheFree_closureGlobalsIdle (T := T)
    ok hCacheFree hHasCM d hStartK related hEmptyGlobals
  obtain ⟨_, hTakeInst⟩ := compiled_cacheFree_closureApp_globals ok hCacheFree hHasCM
  have hEmitTake12 := (hTakeInst hTfMem hEmitTake).1
  have hNodup : art.linked.closureDispatch.toList.Nodup := (validateModule_facts d.valid).2.1
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨wf, hRowI, hAdaptF⟩ := list_mapM_getElem? d.translated
    (index := i) (x := f) (by simpa using hFAt)
  have hTfName : tfSym.name = takeClosureApplicationName := by
    unfold takeClosureApplicationFunction at hEmitTake12
    simp only [Bind.bind, Except.bind] at hEmitTake12
    cases hDB : closureDescriptorApplicationBody art.linked.closureDescriptors _ 0 recycle with
    | error _ => rw [hDB] at hEmitTake12; cases hEmitTake12
    | ok _ => rw [hDB] at hEmitTake12; simp only [pure, Except.pure, Except.ok.injEq] at hEmitTake12; rw [← hEmitTake12]
  obtain ⟨takeIdx, tfWasm, hTakeIdx, hAdaptTake, hRowTake⟩ :=
    callIndex_of_mem_valid_closed d.valid d.closed d.translated hTfMem
  rw [hTfName] at hTakeIdx
  exact ⟨hStart0, closureMatches_hostedStoreRel_mismatch_or_persistent_return
    (n := translated art.linked rows) (T := T)
    (start := linkedReportFinish art.linked) (g := 0) (world0 := init.world)
    (objGlobal := 1) (remGlobal := 2) (i := i) (takeIdx := takeIdx) (tail := tail)
    hNodup hClosed hEmitMatch hAdaptF hTakeIdx hEmitTake12 hAdaptTake
    (by simpa [translated] using hRowI) (by simpa [translated] using hRowTake)
    hRelK live hIdle ran persistentOnMatch⟩

/-- First-call `Linking.Walk` consumer on a cache-free compiled start: combines
`compiled_hostedStoreRel_start`, compiler-derived `ClosureGlobalsIdle`,
derived `closureDispatch.toList.Nodup`, and `BinaryModel.translated_emitted d`
directly into `closureMatches_hostedStoreRel_mismatch_or_persistent_walk`.
Zero assumed initial globals, zero assumed disjointness, zero assumed `Nodup`,
and zero assumed `Emitted`! -/
theorem compiled_cacheFree_first_closureMatches_walk
    {V : Type} {m : Wasm.Module} {env : HostEnv Host}
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table}
    {observe : ConcreteExternalEvent → Option Observed}
    {view : Store Unit → V} {z : Shape}
    {callK i objGlobal remGlobal arity fixed fuel : Nat}
    {fn : Lean.Name} {imp : ImportDecl} {recycle : Bool}
    {f tfSym : Fir.Wasm.Function}
    {a₀ a' : Store Host} {s s' t : Locals}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[])
    (hHasCM : HasClosureMatchOp art.source)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hHeap : a₀.host.runtime.heap =
      sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem
        (binaryInitialStore (translated art.linked rows) init).mem.pages)
    (hWorld : a₀.host.runtime.world = init.world)
    (hTrace : a₀.host.runtime.trace = #[])
    (hDispatch : a₀.host.closureDispatch = art.linked.closureDispatch)
    (hDescriptors : a₀.host.closureDescriptors = art.linked.closureDescriptors)
    (hNoFailure : a₀.host.failure? = none)
    (hEmptyGlobals : a₀.globals.globals = [])
    (hFAt : art.linked.functions[i]? = some f)
    (hEmitMatch : closureMatchFunction art.linked.closureDispatch true (.closureMatches fn arity fixed) = .ok f)
    (hTfMem : tfSym ∈ art.linked.functions)
    (hEmitTake : takeClosureApplicationFunction art.linked.closureDescriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    (imported : m.imports[callK]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[callK]? = some (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)))
    (more : More z s t)
    (done : execOne fuel m a₀ s (.call callK) env = .Fallthrough a' s')
    (live : ClosureJustified a₀ (s.values.take imp.params.length).reverse)
    (persistentOnMatch : ∀ bits md,
      (s.values.take imp.params.length).reverse = [.i32 bits] →
      s'.values = .i32 1 :: s.values.drop imp.params.length →
      readClosureMetadata a₀.host.runtime.heap a₀.host.closureDispatch
        a₀.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    HeapStart art.linked 0 ∧
    ∃ b' t',
      HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) 0
        init.world art.linked.closureDispatch art.linked.closureDescriptors
        (ReportImage (translated art.linked rows) observe) a' b' ∧
      More z s' t' ∧
      ∀ rest frames,
        Walk (translated art.linked rows) (Quiet view (callDepth frames) b')
          (Quiet view (callDepth frames) (binaryInitialStore (translated art.linked rows) init))
          ⟨binaryInitialStore (translated art.linked rows) init, .running t ([.call i] ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
  obtain ⟨_, _, _, hStart0, hKUnique, _⟩ := compiled_cacheFree_globals_shape ok hCacheFree
  obtain ⟨k, hStartK, hRelK⟩ := compiled_hostedStoreRel_start (T := T) (observe := observe)
    ok d related hHeap hWorld hTrace hDispatch hDescriptors hNoFailure
    (fun _ _ h => by simp [hEmptyGlobals] at h)
    (fun _ _ h => by simp [hEmptyGlobals] at h)
    (fun _ _ _ h => by simp [hEmptyGlobals] at h)
  have hk0 : k = 0 := hKUnique k hStartK
  subst hk0
  have hIdle := compiled_cacheFree_closureGlobalsIdle (T := T)
    ok hCacheFree hHasCM d hStartK related hEmptyGlobals
  obtain ⟨_, hTakeInst⟩ := compiled_cacheFree_closureApp_globals ok hCacheFree hHasCM
  have hEmitTake12 := (hTakeInst hTfMem hEmitTake).1
  have hNodup : art.linked.closureDispatch.toList.Nodup := (validateModule_facts d.valid).2.1
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  obtain ⟨wf, hRowI, hAdaptF⟩ := list_mapM_getElem? d.translated
    (index := i) (x := f) (by simpa using hFAt)
  have hTfName : tfSym.name = takeClosureApplicationName := by
    unfold takeClosureApplicationFunction at hEmitTake12
    simp only [Bind.bind, Except.bind] at hEmitTake12
    cases hDB : closureDescriptorApplicationBody art.linked.closureDescriptors _ 0 recycle with
    | error _ => rw [hDB] at hEmitTake12; cases hEmitTake12
    | ok _ => rw [hDB] at hEmitTake12; simp only [pure, Except.pure, Except.ok.injEq] at hEmitTake12; rw [← hEmitTake12]
  obtain ⟨takeIdx, tfWasm, hTakeIdx, hAdaptTake, hRowTake⟩ :=
    callIndex_of_mem_valid_closed d.valid d.closed d.translated hTfMem
  rw [hTfName] at hTakeIdx
  exact ⟨hStart0, closureMatches_hostedStoreRel_mismatch_or_persistent_walk
    (n := translated art.linked rows) (T := T)
    (start := linkedReportFinish art.linked) (g := 0) (world0 := init.world)
    (objGlobal := 1) (remGlobal := 2) (k := callK) (i := i) (takeIdx := takeIdx)
    hNodup hClosed hEmitted hEmitMatch hAdaptF hTakeIdx hEmitTake12 hAdaptTake
    (by simpa [translated] using hRowI) (by simpa [translated] using hRowTake)
    imported resultsLen host hRelK more done live hIdle persistentOnMatch⟩

end FirTalos.Linking
