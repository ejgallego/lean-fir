module

public import FirTalos.Binary.BinaryPureBridge
public import FirTalos.Binary.LowerStorage
public import FirTalos.ExportRoutingRefinementExports
import all FirTalos.HostedAdapterCoverage
import all FirTalos.Binary.BinaryPureBridge
import all FirTalos.Binary.CompilerExports
import all Fir.Wasm.Emit.ResidentPanicReport

/-!
# The start of the heap in a linked module

The compiler emits no static data, and the linker puts the panic reports before
the heap. So the heap of every artifact starts at the same address, and the
exported function that sets the frontier works on every artifact.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
namespace FirTalos.Linker
open Lean Fir.Compiler.Contract Fir.Wasm.Emit
open Fir.Wasm (Function)
open FirTalos.Binary FirTalos.Binary.CompiledAbi FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryModel Fir.Wasm.Concrete
open FirTalos.HostedSteps (boundOk)
open private applyStepsPlanned_preserves_data_and_init findExport_of_mem_exports_unique helper_export_unique_str
  from FirTalos.Binary.BinaryPureBridge
open private residentReportLink_exports_eq from FirTalos.Binary.CompilerExports
open Fir.Wasm.Emit.CachedExport (routeOne)
open Fir.Wasm.Emit.ResidentLinker (applyStepsPlanned)
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)
open private installPanic_facts from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic)

private theorem routeOne_data {m out : Fir.Wasm.Module} {n : Name} (ok : routeOne m n = .ok out) :
    out.dataSegments = m.dataSegments := by
  unfold routeOne at ok
  peel ok
  all_goals (cases ok; rfl)

theorem route_data {m out : Fir.Wasm.Module} {exports : Array Name} (ok : CachedExport.route m exports = .ok out) :
    out.dataSegments = m.dataSegments := by
  unfold CachedExport.route at ok
  rw [← Array.foldlM_toList] at ok
  generalize exports.toList = names at ok
  induction names generalizing m with
  | nil => cases ok; rfl
  | cons n ns ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, first, ok⟩ := boundOk ok
    exact (ih ok).trans (routeOne_data first)

theorem prune_data {m out : Fir.Wasm.Module} {exports : Array Name}
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) : out.dataSegments = m.dataSegments := by
  unfold ResidentDeadCode.pruneToExports ResidentDeadCode.prune at ok
  peel ok
  all_goals (cases ok; rfl)

private theorem sourceTailCalls_data {steps : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (ok : sourceTailCalls steps m = .ok out) : out.dataSegments = m.dataSegments := by
  rcases ResidentLinker.sourceTailCalls_ok ok with rfl | rfl <;> rfl

/-- The linker keeps the static data. -/
theorem linkModule_data {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    (once : policy.validateEachStep = false) (ok : ResidentLinker.linkModule policy m = .ok out) :
    out.dataSegments = m.dataSegments := by
  unfold ResidentLinker.linkModule at ok
  cases public_ : policy.publicExports with
  | none =>
    simp only [public_, once] at ok
    peel ok
    all_goals try contradiction
    all_goals
      cases ok
      cases ‹pure _ = Except.ok out›
      cases ‹pure m = Except.ok _›
      refine (applyStepsPlanned_preserves_data_and_init _ _ #[] ‹applyStepsPlanned _ _ #[] _ = .ok _›).1.trans ?_
      refine (sourceTailCalls_data ‹sourceTailCalls _ _ = .ok _›).trans ?_
      split <;> rfl
  | some exports =>
    simp only [public_, once] at ok
    peel ok
    all_goals try contradiction
    all_goals
      cases ok
      refine (prune_data (transform_ok (by assumption))).trans
        ((applyStepsPlanned_preserves_data_and_init _ _ #[] ‹applyStepsPlanned _ _ #[] _ = .ok _›).1.trans ?_)
      have routed := route_data (mapError_ok (φ := Source.CompileError.manifest) (x := CachedExport.route m exports) (by assumption))
      refine (sourceTailCalls_data ‹sourceTailCalls _ _ = .ok _›).trans ?_
      split <;> exact routed

theorem install_data {config : ResidentPanicReport.Config} {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (ok : ResidentPanicReport.installFunctions config m = .ok (out, d)) :
    out.dataSegments = m.dataSegments ∧ ResidentPanicReport.place config m.dataSegments = .ok d := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  all_goals
    cases ok
    have placed := ‹ResidentPanicReport.place config m.dataSegments = .ok _›
    have panics := ‹installPanic _ = .ok _›
    obtain ⟨rfl, _⟩ := output_same ‹_›
    refine ⟨(installPanic_facts panics).2.2.2.1, placed⟩

theorem bounds_data (d : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module) :
    (ResidentPanicReport.installBounds d m).dataSegments = m.dataSegments := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split <;> rfl

/-- The last step of the linker reserves the range that the first step chose after the static data. -/
theorem link_reserved {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (once : policy.validateEachStep = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    out.dataSegments = m.dataSegments ∧ ResidentPanicReport.place config m.dataSegments = .ok d ∧ ∃ s k, Reserved d s out k := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := boundOk ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := boundOk ok
  obtain ⟨r, last, ok⟩ := boundOk ok
  cases ok
  obtain ⟨k, reserved⟩ := reserveRange_reserved last
  obtain ⟨same, placed⟩ := install_data first
  have data := (congrArg Fir.Wasm.Module.dataSegments reserved.rest).trans ((bounds_data _ _).trans
    ((linkModule_data (by exact once) (mapError_ok linked)).trans same))
  exact ⟨data, placed, _, k, reserved⟩

/-- The heap of a linked module starts after its report range, in the global `k` of its allocator. -/
structure HeapStart (m : Fir.Wasm.Module) (k : Nat) : Prop where
  allocator : ResidentAllocator.allocateFunction k ∈ m.functions
  frontier : ResidentAllocator.frontierName ∈ m.exports → ResidentAllocator.frontierFunction k ∈ m.functions
  setFrontier : ResidentAllocator.setFrontierName ∈ m.exports → ResidentAllocator.setFrontierFunction k ∈ m.functions
  own : m.cacheGlobalKinds.size ≤ k
  start : m.globals[k - m.cacheGlobalKinds.size]? = some { kind := .uint32, init := .i32 66568 }
  data : m.dataSegments = #[]
  memory : m.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 }

theorem HeapStart.finish {m : Fir.Wasm.Module} {k : Nat} (h : HeapStart m k) : linkedReportFinish m = 66568 := by
  simp [linkedReportFinish, linkedReportStart, h.data, align8, heapBase, ResidentPanicReport.reportHeaderBytes, floorReportBytes]

theorem Reserved.heapStart {d : ResidentPanicReport.Descriptor} {m out : Fir.Wasm.Module} {k : Nat}
    (r : Reserved d m out k) (data : out.dataSegments = #[])
    (placed : ResidentPanicReport.place { capacity := floorReportBytes } #[] = .ok d) : HeapStart out k := by
  have finish : d = { start := 1024, byteLength := 65544 } := (Except.ok.inj placed).symm
  subst finish
  obtain ⟨φ, functions, names, keeps⟩ := r.functions
  have sameImports : out.imports = m.imports := by have := congrArg Fir.Wasm.Module.imports r.rest; exact this
  have sameInits : out.initializers = m.initializers := by have := congrArg Fir.Wasm.Module.initializers r.rest; exact this
  have kinds : out.cacheGlobalKinds = m.cacheGlobalKinds := by
    have calls (n : Name) : out.callSignature? (.declaration n) = m.callSignature? (.declaration n) := by
      have found : (out.functions.find? (·.name == n)).map Function.signature =
          (m.functions.find? (·.name == n)).map Function.signature := by
        rw [functions, Array.find?_map, Option.map_map]
        have : ((fun f : Function => f.name == n) ∘ φ) = fun f => f.name == n := funext fun f => by simp [(names f).1]
        rw [this]
        exact congrArg (Option.map · _) (funext fun f => (names f).2)
      simp only [Fir.Wasm.Module.callSignature?, found, sameImports]
    simp only [Fir.Wasm.Module.cacheGlobalKinds, calls,
      sameInits]
  have exports : out.exports = m.exports := by have := congrArg Fir.Wasm.Module.exports r.rest; exact this
  obtain ⟨i, _, at_⟩ := r.allocator.own
  have there {n : Name} {f : Function} (named : n ∈ m.exports) (other : n ≠ ResidentAllocator.rewindName)
      (only : ∀ g, m.functions.find? (·.name == n) = some g → g = f) (name : f.name = n) : f ∈ out.functions := by
    obtain ⟨j, found⟩ := ExportRoutingRefinement.valid_export r.valid.1 named
    obtain ⟨inside, here, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    obtain ⟨g, eq⟩ := Option.isSome_iff_exists.mp (Array.find?_isSome (p := fun f : Function => f.name == n) |>.mpr ⟨_, Array.getElem_mem inside, here⟩)
    have := only g eq
    subst this
    rw [functions]
    exact Array.mem_map.mpr ⟨g, Array.mem_of_find?_eq_some eq, keeps g (name ▸ other)⟩
  refine ⟨?_, fun named => ?_, fun named => ?_, ?_, ?_, data, ?_⟩
  · rw [functions]
    exact Array.mem_map.mpr ⟨_, Array.mem_of_find?_eq_some r.allocator.allocate,
      keeps _ (show ResidentAllocator.allocateName ≠ ResidentAllocator.rewindName by
      simp [ResidentAllocator.allocateName, ResidentAllocator.rewindName])⟩
  · exact there (exports ▸ named) (by simp [ResidentAllocator.frontierName, ResidentAllocator.rewindName])
      r.allocator.frontier rfl
  · exact there (exports ▸ named) (by simp [ResidentAllocator.setFrontierName, ResidentAllocator.rewindName])
      r.allocator.setFrontier rfl
  · rw [kinds]; omega
  · rw [kinds]; exact r.start
  · exact r.memory

/-- Every artifact of the binary compiler has its heap after the reports. -/
theorem compiled_heapStart {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art) :
    ∃ k, HeapStart art.linked k := by
  unfold compileBinaryArtifact at ok
  obtain ⟨m, lowered, ok⟩ := boundOk ok
  dsimp only at ok
  obtain ⟨⟨linked, d⟩, link, ok⟩ := boundOk ok
  have same : art.linked = linked := by
    dsimp only at ok
    peel ok
    all_goals (cases ok; rfl)
  obtain ⟨data, placed, s, k, reserved⟩ := link_reserved rfl (mapError_ok link)
  have empty := (BinaryPureBridge.prepare_preserves_metadata m).1.trans (lowerWithTailCalls_empty_storage (mapError_ok lowered)).1
  rw [empty] at data placed
  exact ⟨k, same ▸ reserved.heapStart data placed⟩

/-- The exported function that sets the frontier writes the frontier global. -/
theorem HeapStart.frontierSetter {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat} (start : HeapStart art.linked k)
    (ok : compileBinaryArtifact program entries = .ok art) (d : CompiledDecode.Decoded art.linked art.bytes rows decoded) :
    BinaryPureBridge.FrontierSetter art.linked rows k := by
  have exports := CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ ok
  have exported : ResidentAllocator.setFrontierName ∈ art.linked.exports := by
    rw [exports.2.2.1]
    simp [ResidentLinker.allocatorExports]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨index, row, found, adapted, at_⟩ := findExport_of_mem_exports_unique d.closed d.valid exports.2.2.1 d.translated
      exported (fun n member same => helper_export_unique_str (.inr rfl) (exports.2.2.1 ▸ member) same)
      (start.setFrontier exported) rfl
    exact ⟨index, row, found, adapted, at_⟩
  · have own := start.own
    simp only [Wasm.Module.initialStore, translated, FirTalos.globalDecls, List.map_append, List.map_map]
    rw [List.getElem?_append_right (by simpa [Array.length_toList] using own)]
    simp only [List.length_map, Array.length_toList, List.getElem?_map, Array.getElem?_toList, start.start, start.finish]
    rfl
  · simp [translated, Wasm.Module.memIs64, start.memory]
  · simp [Wasm.Module.initialStore, translated, start.memory, start.data, Wasm.Mem.empty]

/-- The exported function that sets the frontier works on every artifact without external functions. -/
theorem compiled_frontierSetter {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (ok : compileBinaryArtifact program entries = .ok art) (d : CompiledDecode.Decoded art.linked art.bytes rows decoded) :
    ∃ k, BinaryPureBridge.FrontierSetter art.linked rows k ∧ HeapStart art.linked k := by
  obtain ⟨k, start⟩ := compiled_heapStart ok
  exact ⟨k, start.frontierSetter ok d, start⟩

/-- A run of any artifact without external functions starts with the free lists and the frontier of its
initial memory. -/
theorem compiled_ready {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (ok : compileBinaryArtifact program entries = .ok art) (d : CompiledDecode.Decoded art.linked art.bytes rows decoded)
    {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap} {init : TargetInit}
    {blocks : ReleasedBlockIndex} (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    ∃ k, HeapStart art.linked k ∧
      Resident.Reuse.FreeLists (binaryInitialStore (translated art.linked rows) [] init).mem init.state.mem.heapCursor blocks ∧
      Resident.Reuse.AtFrontier (binaryInitialStore (translated art.linked rows) [] init) k init.state.mem.heapCursor := by
  obtain ⟨k, setter, start⟩ := compiled_frontierSetter ok d
  exact ⟨k, start, BinaryPureBridge.binaryInitialStore_ready d setter (by rw [start.finish]; decide) related⟩
end FirTalos.Linker
