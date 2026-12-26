import FirTalos.Binary.RuntimeOperations
import FirTalos.Binary.RuntimeHeadroom
import FirTalos.Binary.RuntimeDecrementBridge
import FirTalos.Binary.BinaryNamesValid
import FirTalos.Binary.BinaryNamesCode

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Compiler.Contract Fir.Wasm.Concrete
open Fir.Wasm
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentAllocator (setFrontierName)
open FirTalos.Linking.Headroom

private theorem reference_eq_of_functionNames
    {m m' : Fir.Wasm.Module}
    (names : m.functions.toList.map Fir.Wasm.Function.name =
      m'.functions.toList.map Fir.Wasm.Function.name) (n : Name) :
    reference m n = reference m' n := by
  unfold reference
  rw [names]

private theorem preparedDispatch_eq
    {m m' : Fir.Wasm.Module}
    (names : m.functions.toList.map Fir.Wasm.Function.name =
      m'.functions.toList.map Fir.Wasm.Function.name)
    (dispatch : m.closureDispatch = m'.closureDispatch) :
    (prepare m).closureDispatch = (prepare m').closureDispatch := by
  apply Array.toList_inj.mp
  rw [Fir.Wasm.Emit.BinaryNames.prepare_closureDispatch,
    Fir.Wasm.Emit.BinaryNames.prepare_closureDispatch, dispatch]
  exact List.map_congr_left (fun n _ => reference_eq_of_functionNames names n)

private theorem preparedDescriptors_eq
    {m m' : Fir.Wasm.Module}
    (descriptors : m.closureDescriptors = m'.closureDescriptors) :
    (prepare m).closureDescriptors = (prepare m').closureDescriptors := by
  have left : (prepare m).closureDescriptors = m.closureDescriptors := by
    simp only [Fir.Wasm.Emit.BinaryNames.prepare]
    split <;> rfl
  have right : (prepare m').closureDescriptors = m'.closureDescriptors := by
    simp only [Fir.Wasm.Emit.BinaryNames.prepare]
    split <;> rfl
  exact left.trans (descriptors.trans right.symm)

/-- A CoreOpSpec only mentions `source` through prepared closure tables in
its partial-application constructor. Identical function names, dispatch and
descriptor tables therefore let the same installed linked helper serve the
hosted symbolic source. -/
private theorem coreOpSpec_source
    {art : BinaryArtifact} {source : Fir.Wasm.Module} {z : Shape}
    {op : RuntimeOp} {q : Wasm.Program}
    (names : source.functions.toList.map Fir.Wasm.Function.name =
      art.source.functions.toList.map Fir.Wasm.Function.name)
    (dispatch : source.closureDispatch = art.source.closureDispatch)
    (descriptors : source.closureDescriptors = art.source.closureDescriptors)
    (spec : CoreOpSpec art z op q) :
    CoreOpSpec { art with source := source } z op q := by
  have refEq := reference_eq_of_functionNames names
  have dispatchEq := preparedDispatch_eq names dispatch
  have descriptorEq := preparedDescriptors_eq descriptors
  cases spec with
  | isShared hAt => exact .isShared hAt
  | objectProj hFn hAt => exact .objectProj hFn hAt
  | getTagCall hAt => exact .getTagCall hAt
  | getTagInline hAt hObjGe hObjLt hResGe hResLt =>
      exact .getTagInline hAt hObjGe hObjLt hResGe hResLt
  | unbox hAt => exact .unbox hAt
  | scalarProj hFn hAt => exact .scalarProj hFn hAt
  | floatScalarProj hFn hAt => exact .floatScalarProj hFn hAt
  | objectSet hFn hAt => exact .objectSet hFn hAt
  | scalarSet hFn hAt => exact .scalarSet hFn hAt
  | setTag hFn hAt => exact .setTag hFn hAt
  | inc hFn hAt => exact .inc hFn hAt
  | delete hAt => exact .delete hAt
  | dec hFn hAt => exact .dec hFn hAt
  | allocCtor hFn hAt => exact .allocCtor hFn hAt
  | @partialApply i ordinal arity fixed targetId descriptorId fn fields result
      descriptorIndices f hTarget hTargetLt hDesc hIndices hFn hAt =>
      have target :
          ClosureDispatchTable.resolve? (prepare source).closureDispatch (reference source fn) =
            some targetId := by
        rw [dispatchEq, refEq]
        exact hTarget
      have desc :
          ClosureDescriptorTable.resolve? (prepare source).closureDescriptors fields =
            some descriptorId := by
        rw [descriptorEq]
        exact hDesc
      exact .partialApply target hTargetLt desc hIndices hFn hAt
  | box hSpec hAt => exact .box hSpec hAt
  | literal hFn hAt => exact .literal hFn hAt

private theorem operationAt_of_core
    {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact} {before : Linker.Mod}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {env' : HostEnv FirTalos.Concrete.Host}
    {source : Fir.Wasm.Module}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g : Nat}
    (d : Decoded art.linked art.bytes rows decoded)
    (same : hosted.symbolic = source)
    (runtime : RuntimeOnly hosted.symbolic)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (valid : Fir.Wasm.validateModule hosted.symbolic = .ok ())
    (names : hosted.symbolic.functions.toList.map Fir.Wasm.Function.name =
      art.source.functions.toList.map Fir.Wasm.Function.name)
    (dispatch : hosted.symbolic.closureDispatch = art.source.closureDispatch)
    (descriptors : hosted.symbolic.closureDescriptors = art.source.closureDescriptors)
    (separate : Renaming.Separate hosted.symbolic (reference art.source))
    (hStart : Linker.HeapStart art.linked g)
    (hBase : heapBase ≤ start)
    (exported : setFrontierName ∈ art.linked.exports)
    (shipped : Shipped art.source.closureDescriptors art.linked.functions)
    (reading : Reading R ends start g)
    (writing : Writing R ends start g)
    (dispatchEq : ∀ {a b}, R a b → a.host.closureDispatch = closureDispatch hosted.symbolic)
    (descriptorsEq : ∀ {a b}, R a b →
      a.host.closureDescriptors = closureDescriptors hosted.symbolic)
    (lift : ∀ {z k imp q},
      hosted.adapted.wasmModule.imports[k]? = some imp →
      Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env
        R view full ends z k q →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env'
        R view full ends z k q)
    (allocOps : AllocOpCallbacks { art with source := source } hosted.adapted.wasmModule
      (translated art.linked rows) hosts.env env' R view full ends start g)
    (installed : ∀ j l srcImp op q,
      (Linker.table before art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table before art.linked code ρ).shape j) op q)
    {j l : Nat} {imp : Wasm.ImportDecl} {q : Wasm.Program}
    (codeAt : (Linker.table before art.linked code ρ).code j l q)
    (impAt : hosted.adapted.wasmModule.imports[l]? = some imp) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env'
      R view full ends ((Linker.table before art.linked code ρ).shape j) l q := by
  cases same
  obtain ⟨srcImp, srcAt, _, _, _⟩ := import_of_adapted_at impAt
  obtain ⟨op, opKey⟩ := runtime srcImp (Array.mem_of_getElem? srcAt)
  have spec := installed j l srcImp op q codeAt srcAt opKey
  have spec' : CoreOpSpec { art with source := hosted.symbolic }
      ((Linker.table before art.linked code ρ).shape j) op q :=
    coreOpSpec_source names dispatch descriptors spec
  have tables : Renaming.Tables hosted.symbolic (prepare hosted.symbolic)
      (reference hosted.symbolic) := by
    have refEq : reference hosted.symbolic = reference art.source := by
      funext n
      exact reference_eq_of_functionNames names n
    have separate' : Renaming.Separate hosted.symbolic (reference hosted.symbolic) := by
      rw [refEq]
      exact separate
    simpa only [Renaming.prepare_eq] using Renaming.tables_ren separate' valid
  have shipped' : Shipped hosted.symbolic.closureDescriptors art.linked.functions := by
    rw [descriptors]
    exact shipped
  exact operation_of_coreOpSpec_poly (art := { art with source := hosted.symbolic }) (hosted := hosted)
    (d := d) (hSame := rfl) (hTables := tables) (resolved := resolved)
    (hStart := hStart) (hExported := exported) (hShipped := shipped') (hBase := hBase)
    reading writing dispatchEq descriptorsEq lift allocOps impAt srcAt opKey spec'

/-- Resident operations after a source rewrite, using operation installations
that are indexed by the rewritten module rather than the artifact's source. -/
theorem residentOperationsAt_of_core
    {art : BinaryArtifact} {hosted : HostedArtifact} {before : Linker.Mod}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (runtime : RuntimeOnly hosted.symbolic)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (valid : Fir.Wasm.validateModule hosted.symbolic = .ok ())
    (names : hosted.symbolic.functions.toList.map Fir.Wasm.Function.name =
      art.source.functions.toList.map Fir.Wasm.Function.name)
    (dispatch : hosted.symbolic.closureDispatch = art.source.closureDispatch)
    (descriptors : hosted.symbolic.closureDescriptors = art.source.closureDescriptors)
    (separate : Renaming.Separate hosted.symbolic (reference art.source))
    (exported : setFrontierName ∈ art.linked.exports)
    (shipped : Shipped art.source.closureDescriptors art.linked.functions)
    (installed : ∀ j l srcImp op q,
      (Linker.table before art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table before art.linked code ρ).shape j) op q) :
    FirTalos.Binary.RuntimeDecrementBridge.ResidentOperationsAt
      before art hosted code ρ rows hosts tgt init := by
  intro g hStart reading writing alloc j l imp q codeAt impAt
  exact operationAt_of_core (source := hosted.symbolic) d rfl runtime resolved valid names dispatch descriptors separate
    hStart (by
      show heapBase ≤ linkedReportFinish art.linked
      rw [hStart.finish]
      decide) exported shipped reading writing
    (fun rel => rel.dispatchEq) (fun rel => rel.descriptorsEq)
    (fun _ op => op)
    (allocOpCallbacks_of_allocating (art := { art with source := hosted.symbolic }) alloc)
    installed codeAt impAt

/-- Headroom operations after a source rewrite, using the same rewritten
operation installations and the bounded host environment. -/
theorem roomOperationsAt_of_core
    {art : BinaryArtifact} {hosted : HostedArtifact} {before : Linker.Mod}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (runtime : RuntimeOnly hosted.symbolic)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (valid : Fir.Wasm.validateModule hosted.symbolic = .ok ())
    (names : hosted.symbolic.functions.toList.map Fir.Wasm.Function.name =
      art.source.functions.toList.map Fir.Wasm.Function.name)
    (dispatch : hosted.symbolic.closureDispatch = art.source.closureDispatch)
    (descriptors : hosted.symbolic.closureDescriptors = art.source.closureDescriptors)
    (separate : Renaming.Separate hosted.symbolic (reference art.source))
    (exported : setFrontierName ∈ art.linked.exports)
    (shipped : Shipped art.source.closureDescriptors art.linked.functions)
    (installed : ∀ j l srcImp op q,
      (Linker.table before art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table before art.linked code ρ).shape j) op q) :
    Headroom.RoomOperationsAt before art hosted code ρ rows hosts init := by
  intro g hStart reading writing alloc j l imp q codeAt impAt
  exact operationAt_of_core (source := hosted.symbolic) d rfl runtime resolved valid names dispatch descriptors separate
    hStart (by
      show heapBase ≤ linkedReportFinish art.linked
      rw [hStart.finish]
      decide) exported shipped reading writing
    (fun rel => rel.1.dispatchEq) (fun rel => rel.1.descriptorsEq)
    (fun imported op => Headroom.bounded_operation imported op)
    (room_callbacks (art := { art with source := hosted.symbolic }) alloc (fun rel => rel.2))
    installed codeAt impAt

end FirTalos.Linking
