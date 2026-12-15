import FirBlueprint.Targets.WarmPost
import FirBlueprint.Targets.ScheduledRelation
import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.PairInitialWorld
import FirBlueprint.Targets.WarmPreparation
import FirBlueprint.Targets.WarmCache

/-! Initial store characterization and warm tagged-input preparation for the
filtered physical module `filteredPhysical q b` paired with `pairModule q`,
across arbitrary invocations `q`, caller bodies `b`, external providers, and
sharing flags, without assuming `UnifiedCompilation`, `lowerSupported`, or
`ConcreteSupportedFunction`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open ObjectBoundary.Shape

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem readTag_of_physical_tagged
    {heap : MemoryState} {w : RefinementWitness} {runtime : RuntimeState}
    {word : Word32} {tag : UInt64}
    (hHeap : LiveHeapRel heap w runtime)
    (hRel : PhysicalValueRel w .tobject (physicalOfLane (.word32 word)) (.object (.tagged tag))) :
    readTag heap word = .ok tag := by
  obtain ⟨x, eq, decoded⟩ := physicalValueRel_tagged_readTag (flag := false) hHeap hRel
  have same : word = x := by
    simpa only [Word32.ofUInt32_ofNat_value] using
      congrArg Word32.ofUInt32 (Wasm.Value.i32.inj eq)
  rwa [same]

/-- `pairModule q` has no lazy-cache initializers, so its cache validation
facts hold unconditionally without assuming lowering or adaptation. -/
theorem pairModule_lazyCacheValidationFacts (q : Invocation) :
    LazyCacheValidationFacts (pairModule q) := by
  constructor
  · rfl
  · intro _ h
    simp [pairModule] at h

/-- Exact fields of `initialStore (pairModule q) (filteredPhysical q b) provider`
for arbitrary `q`, caller body `b`, and external `provider`. -/
theorem filteredPhysical_initialStore_fields
    (q : Invocation) (b : Wasm.Program) (provider : ConcreteExternalImpl) :
    let st := initialStore (pairModule q) (filteredPhysical q b) provider
    st.host.closureDispatch = #[`project] ∧
    st.host.closureDescriptors = #[#[.tobject]] ∧
    st.host.closureApplication? = none ∧
    st.host.externals = provider ∧
    st.host.failure? = none ∧
    st.host.runtime.heap = {} ∧
    st.host.runtime.heap.heapCursor = heapBase ∧
    st.host.runtime.globals = ConcreteGlobals.declare [] ∧
    st.host.runtime.globals.staticLayout = [] ∧
    st.host.runtime.world = ({} : ConcreteRuntimeState).world ∧
    st.host.runtime.trace = #[] ∧
    st.globals.globals = [] ∧
    (pairModule q).initializers = #[] ∧
    cacheDeclarations (pairModule q) = [] := by
  dsimp only
  refine ⟨pairModule_closureDispatch q, pairModule_closureDescriptors q,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete initial-world invariants for
`initialStore (pairModule q) (filteredPhysical q b) provider` at any reserve
fitting above `heapBase` within Wasm32 address space, with no compilation,
lowering, or `ConcreteSupportedFunction` hypotheses. -/
theorem filteredPhysical_initialWorld
    (q : Invocation) (b : Wasm.Program) (provider : ConcreteExternalImpl)
    (reserve : Nat) (fit : heapBase + reserve ≤ wordModulus) :
    let st := initialStore (pairModule q) (filteredPhysical q b) provider
    let w := initialWitness (pairModule q).closureDispatch (pairModule q).closureDescriptors
    ExecutionState provider {} st w reserve ∧
    ConcreteRuntimeRel st.host.runtime w {} ∧
    ClosureTablesAgree st w ∧
    st.host.runtime.heap.AddressSpaceBudget reserve ∧
    ClosureAllocationsAbiAligned q.source w ∧
    LazyCacheGlobalsRel w (pairModule q) {} st ∧
    st.host.closureDispatch = #[`project] ∧
    st.host.closureDescriptors = #[#[.tobject]] ∧
    w.closureDispatch = #[`project] ∧
    w.closureDescriptors = #[#[.tobject]] ∧
    st.host.runtime.heap.heapCursor = heapBase ∧
    st.host.failure? = none ∧
    st.globals.globals = [] := by
  dsimp only
  obtain ⟨hState, hAligned⟩ :=
    papInitial_state (pairModule q) (filteredPhysical q b) q.source provider reserve fit
  have hCache :
      LazyCacheGlobalsRel
        (initialWitness (pairModule q).closureDispatch (pairModule q).closureDescriptors)
        (pairModule q) {}
        (initialStore (pairModule q) (filteredPhysical q b) provider) := by
    apply LazyCacheGlobalsRel.empty (pairModule_lazyCacheValidationFacts q) rfl
    · simp [initialStore, initialHost]
    · intro _ _ h
      simp [pairModule] at h
    · intro _ _ h
      simp [pairModule] at h
  exact ⟨hState, hState.related, hState.tables, hState.budget, hAligned, hCache,
    pairModule_closureDispatch q, pairModule_closureDescriptors q,
    pairModule_closureDispatch q, pairModule_closureDescriptors q,
    rfl, rfl, rfl⟩

/-- Preparing arbitrary tagged inputs `q.a` and `q.b` (with arbitrary sharing
flag `share`) on `initialStore (pairModule q) (filteredPhysical q b) provider`
succeeds with exact heap-cursor advance and aliasing characterization,
preserving a 40-byte closure allocation reserve, closure ABI alignment,
lazy-cache global relation, exact store/witness closure tables, `.tobject`
argument refinement, tag readback, and source parameter binding — for every
caller body `b`, without assuming `UnifiedCompilation`, `lowerSupported`, or
`ConcreteSupportedFunction`. -/
theorem filteredPhysical_prepareTags
    (q : Invocation) (b : Wasm.Program) (provider : ConcreteExternalImpl) (share : Bool) :
    let start := initialStore (pairModule q) (filteredPhysical q b) provider
    let w0 := initialWitness (pairModule q).closureDispatch (pairModule q).closureDescriptors
    ∃ (heap : MemoryState) (x y : Word32) (w : RefinementWitness),
      let ready := replaceHeap start heap
      let ax : Wasm.Value := physicalOfLane (.word32 x)
      let bx : Wasm.Value := physicalOfLane (.word32 y)
      prepareTags start.host.runtime.heap share q.a q.b = .ok (heap, x, y) ∧
      heap.heapCursor = heapBase + inputBytes share q.a q.b ∧
      (x = y ↔ q.a = q.b ∧ (share = true ∨ q.a.toNat ≤ maxImmediatePayload)) ∧
      w0.Extends w ∧
      ClosureAllocationsPersistent w0 w ∧
      ExecutionState provider {} ready w 40 ∧
      ClosureAllocationsAbiAligned q.source w ∧
      LazyCacheGlobalsRel w (pairModule q) {} ready ∧
      ready.host.closureDispatch = #[`project] ∧
      ready.host.closureDescriptors = #[#[.tobject]] ∧
      ready.host.closureApplication? = none ∧
      ready.host.externals = provider ∧
      ready.host.failure? = none ∧
      ready.globals.globals = [] ∧
      w.closureDispatch = #[`project] ∧
      w.closureDescriptors = #[#[.tobject]] ∧
      PhysicalValueRel w .tobject ax q.left ∧
      PhysicalValueRel w .tobject bx q.right ∧
      ConstructorArgumentsRelated w [.tobject, .tobject] [bx, ax].reverse q.args.toList ∧
      readTag heap x = .ok q.a ∧
      readTag heap y = .ok q.b ∧
      bindParams (entry q.steps).params q.args = .ok q.parameters ∧
      evalArgs q.parameters #[.fvar u] = .ok #[q.left] ∧
      evalArgs q.parameters #[.fvar p] = .ok #[q.right] ∧
      evalArgs q.parameters #[.fvar u, .fvar p] = .ok q.args := by
  dsimp only
  have fit : heapBase + (inputBytes share q.a q.b + 40) ≤ wordModulus :=
    Nat.le_trans (Nat.add_le_add_left (input_cost share q.a q.b).1 heapBase) (by decide)
  obtain ⟨hInit, _, _, _, hAligned, hCache, hDispatch, hDescriptors, _, _, _, _, _⟩ :=
    filteredPhysical_initialWorld q b provider (inputBytes share q.a q.b + 40) fit
  obtain ⟨heap, x, y, w, hPrep, hCursor, hSame, hExt, hPersist, hReady, hLeft, hRight⟩ :=
    prepare_tags share q.a q.b hInit
  obtain ⟨hReadyCache, hReadyAligned⟩ := warm_cache (heap := heap) hCache hAligned hPersist hExt
  obtain ⟨hBind, _, _, hEvalU, hEvalP, hEvalBoth⟩ := q.scheduled_parameters_bindParams_evalArgs
  have hArgsRel :
      ConstructorArgumentsRelated w [.tobject, .tobject]
        [physicalOfLane (.word32 y), physicalOfLane (.word32 x)].reverse q.args.toList :=
    .cons hLeft (.cons hRight .nil)
  have hReadX : readTag heap x = .ok q.a :=
    readTag_of_physical_tagged hReady.related.heap hLeft
  have hReadY : readTag heap y = .ok q.b :=
    readTag_of_physical_tagged hReady.related.heap hRight
  exact ⟨heap, x, y, w, hPrep, hCursor, hSame, hExt, hPersist, hReady,
    hReadyAligned, hReadyCache, hDispatch, hDescriptors, rfl, rfl, rfl, rfl,
    hExt.closureDispatch.trans (pairModule_closureDispatch q),
    hExt.closureDescriptors.trans (pairModule_closureDescriptors q),
    hLeft, hRight, hArgsRel, hReadX, hReadY, hBind, hEvalU, hEvalP, hEvalBoth⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
