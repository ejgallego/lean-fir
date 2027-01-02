module

public import FirTalos.Binary.ExternalWarmRoom
public import FirTalos.Binary.SlotsWarm
public import FirTalos.Binary.RoutedRows

/-!
# The warm runtime rows of a routed binary

The caller can have a different function table from the lowered module, and
its initial globals hold two slots per initializer. Each imported runtime
operation keeps its index under routing and renaming. For each such row we
prove the reporting and bounded operations on the very same linking table.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Compiler.Contract FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Linker (HeapStart)
open Headroom

/-- Routing keeps imports and closure metadata. The prepared dispatch table
only needs agreement at the original closure targets. -/
structure WarmImports (art : BinaryArtifact) (hosted : HostedArtifact) (before : Fir.Wasm.Module) : Prop where
  same : hosted.symbolic.imports = art.source.imports
  base : before.imports = (prepare art.source).imports
  dispatch : hosted.symbolic.closureDispatch = art.source.closureDispatch
  descriptors : hosted.symbolic.closureDescriptors = art.source.closureDescriptors
  tables : Renaming.Tables hosted.symbolic (prepare hosted.symbolic) (reference hosted.symbolic)
  agree : ∀ n ∈ art.source.closureDispatch, reference hosted.symbolic n = reference art.source n
  small : (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length ≤
    art.source.cacheGlobalCount

variable {art : BinaryArtifact} {hosted : HostedArtifact} {before : Fir.Wasm.Module}
  {program : ImpureProgram} {entries : Array Name} {rows : List Wasm.Function} {decoded : Wasm.Module}
  {p s : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat} {g g₀ : Nat}
  {dsc : Fir.Wasm.Emit.ResidentPanicReport.Descriptor} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- No non-cache globals occur before the linker installs the allocator. -/
theorem warm_globals_length (same : hosted.symbolic.initializers = art.source.initializers)
    (bare : hosted.symbolic.globals = #[]) :
    (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length =
      art.source.cacheGlobalCount := by
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
  have kinds := cacheGlobalKinds_size (adapt_source_valid hosted.adaptedFromSource)
  rw [layout]
  simp only [Wasm.Module.initialStore, globalDecls, bare, List.length_map, List.length_append,
    Array.length_toList, Fir.Wasm.Module.cacheGlobalCount]
  rw [same] at kinds
  omega

theorem WarmImports.index (h : WarmImports art hosted before)
    (compiled : compileBinaryArtifact program entries = .ok art)
    {l : Nat} {srcImp : Fir.Wasm.Import} {op : RuntimeOp}
    (srcAt : hosted.symbolic.imports[l]? = some srcImp) (key : srcImp.key = .runtime op) :
    FirTalos.callIndex? before (.runtime (Renaming.renOp (reference art.source) op)) = some l := by
  rw [h.same] at srcAt
  simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, h.base]
  exact compiled_prepared_runtime_import_index compiled srcAt key

variable {j l : Nat} {imp : Wasm.ImportDecl} {q : Wasm.Program} {srcImp : Fir.Wasm.Import}
  {op : RuntimeOp} {V : Type} {view : Store Unit → V} {full : Store Unit → Prop}
  {world : Nat} {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}


/-- The reporting operation for a single runtime import, with arbitrary cache slots. -/
theorem WarmImports.reporting
    (imports : WarmImports art hosted before) (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (placed : CoreCachePlaced entries art p s dsc c ρ g₀) (heap : HeapStart art.linked g)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (clean : Linker.GetTagCallersClean before)
    (hit : (Linker.table before art.linked c ρ).code j l q)
    (imported : hosted.adapted.wasmModule.imports[l]? = some imp)
    (srcAt : hosted.symbolic.imports[l]? = some srcImp) (key : srcImp.key = .runtime op)
    (one : (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) :
    let n := translated art.linked rows
    let T := Linker.table before art.linked c ρ
    let start := linkedReportFinish art.linked
    let R := Sized (HostedStoreRel n T start g world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) lowInv)
      (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length
      (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
    Reading R HostedExhausted start g →
    Writing R HostedExhausted start g →
    Allocating n R view full HostedExhausted start g →
    Operation hosted.adapted.wasmModule n hosts.env R view full HostedExhausted
      (T.shape j) l q := by
  intro n T start R reading writing allocating
  refine runtime_operationAt compiled d placed.non placed.alloc placed.caches placed.marker placed.floor heap
    resolved imports.tables imports.agree imports.dispatch imports.descriptors clean imports.small reading writing
    (allocOpCallbacks_of_allocating (art := { art with source := hosted.symbolic }) allocating)
    (fun _ o => o) writing (Recording.sized hostedStoreRel_recording) ?_ (fun _ o => o)
    (fun r => Nat.le_trans r.rel.startBase r.rel.startLe)
    (fun r => r.rel.dispatchEq) (fun r => r.rel.descriptorsEq)
    hit imported srcAt key one (imports.index compiled srcAt key)
  intro x inside front slots
  exact hostedStoreRel_floating (fun _ is => by cases is; exact inside) (fun _ is => by cases is; exact front)
    (fun _ is i _ lt => by cases is; exact slots i lt)

/-- The bounded operation for a single runtime import, with arbitrary cache slots. -/
theorem WarmImports.bounded
    (imports : WarmImports art hosted before) (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (placed : CoreCachePlaced entries art p s dsc c ρ g₀) (heap : HeapStart art.linked g)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (clean : Linker.GetTagCallersClean before)
    (hit : (Linker.table before art.linked c ρ).code j l q)
    (imported : hosted.adapted.wasmModule.imports[l]? = some imp)
    (srcAt : hosted.symbolic.imports[l]? = some srcImp) (key : srcImp.key = .runtime op)
    (one : (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) :
    let n := translated art.linked rows
    let T := Linker.table before art.linked c ρ
    let start := linkedReportFinish art.linked
    let R := Sized (RoomStore n T start g world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic))
      (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length
      (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
    Reading R (fun _ => False) start g →
    Writing R (fun _ => False) start g →
    Allocating n R view (fun _ => True) (fun _ => False) start g →
    Operation hosted.adapted.wasmModule n (boundedEnv hosts.env) R view (fun _ => False) (fun _ => False)
      (T.shape j) l q := by
  intro n T start R reading writing allocating
  refine runtime_operationAt compiled d placed.non placed.alloc placed.caches placed.marker placed.floor heap
    resolved imports.tables imports.agree imports.dispatch imports.descriptors clean imports.small reading writing
    (room_callbacks allocating (fun r => r.rel.2)) (fun i o => bounded_operation i o)
    (Writing.forCache writing) (Recording.sized roomStore_recording) ?_ (fun i o => Operation.forRoom i o)
    (fun r => Nat.le_trans r.rel.1.startBase r.rel.1.startLe)
    (fun r => r.rel.1.dispatchEq) (fun r => r.rel.1.descriptorsEq)
    hit imported srcAt key one (imports.index compiled srcAt key)
  intro x inside front slots
  exact roomStore_floating (fun _ is => by cases is; exact inside) (fun _ is => by cases is; exact front)
    (fun _ is i _ lt => by cases is; exact slots i lt)

/-- An unsupported runtime row cannot be silently treated as a scalar declaration.
The operation classification is made on the original lowered module. -/
theorem WarmImports.operations (imports : WarmImports art hosted before)
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (placed : CoreCachePlaced entries art p s dsc c ρ g₀)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (clean : Linker.GetTagCallersClean before)
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (tgt : TargetOracle) (init : TargetInit) :
    InstanceOperationsAt before art hosted c ρ rows hosts tgt init ∧
      RoomOperationsWarmAt before art hosted c ρ rows hosts init := by
  have classify : ∀ {k : Nat} {i : Fir.Wasm.Import}, hosted.symbolic.imports[k]? = some i →
      ∃ op, i.key = .runtime op ∧ ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) := by
    intro k i at_
    rw [imports.same] at at_
    exact ops i (Array.mem_of_getElem? at_)
  constructor
  · intro g heap reading writing allocating j l imp q hit imported
    obtain ⟨srcImp, srcAt, _, _, _⟩ := import_of_adapted_at imported
    obtain ⟨op, key, one⟩ := classify srcAt
    exact imports.reporting compiled d placed heap resolved clean hit imported srcAt key one
      reading writing allocating
  · intro g heap reading writing allocating j l imp q hit imported
    obtain ⟨srcImp, srcAt, _, _, _⟩ := import_of_adapted_at imported
    obtain ⟨op, key, one⟩ := classify srcAt
    exact imports.bounded compiled d placed heap resolved clean hit imported srcAt key one
      reading writing allocating

end FirTalos.Linking
