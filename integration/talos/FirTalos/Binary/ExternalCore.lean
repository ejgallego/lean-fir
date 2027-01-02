module

public import FirTalos.Binary.RuntimeOperations
public import FirTalos.Binary.RuntimeHeadroom
public import FirTalos.Binary.ExternalPinned

/-!
# Mixed runtime and external operation dispatch

This layer keeps the existing 15-operation runtime dispatcher intact and
routes `.external` imports to an implementation-specific operation callback.
Both runtime paths preserve the fixed external implementation. The resource
proof checks allocator calls in the bounded environment.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Compiler.Contract Fir.Wasm.Concrete
open Fir.Wasm
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentAllocator (setFrontierName)

private theorem operation_of_core_external_pinned
    {Ext : Name → Prop} {E : ConcreteExternalImpl}
    {art : BinaryArtifact} {hosted : HostedArtifact} {code : Linker.Code}
    {ρ : Nat → Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {env' : HostEnv Host}
    {R : Store Host → Store Unit → Prop} {V : Type} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat}
    (d : Decoded art.linked art.bytes rows decoded)
    (same : hosted.symbolic = art.source)
    (tables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hStart : Linker.HeapStart art.linked g)
    (hBase : heapBase ≤ start)
    (exported : setFrontierName ∈ art.linked.exports)
    (shipped : Shipped art.source.closureDescriptors art.linked.functions)
    (reading : Reading R ends start g)
    (writing : Writing R ends start g)
    (dispatchEq : ∀ {a b}, R a b → a.host.closureDispatch = closureDispatch hosted.symbolic)
    (descriptorsEq : ∀ {a b}, R a b →
      a.host.closureDescriptors = closureDescriptors hosted.symbolic)
    (allocOps : AllocOpCallbacks art hosted.adapted.wasmModule (translated art.linked rows)
      hosts.env env' R view full ends start g)
    (lift : ∀ {z k imp q}, hosted.adapted.wasmModule.imports[k]? = some imp →
      Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env
        R view full ends z k q →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env'
        R view full ends z k q)
    (pinRuntime : ∀ {srcImp : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
      {z : Shape} {k : Nat} {q : Wasm.Program},
      hosted.symbolic.imports[k]? = some srcImp →
      hosted.adapted.wasmModule.imports[k]? = some imp →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z k q →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env' (Pinned E R)
        view full ends z k q)
    (supported : ∀ {l : Nat} {srcImp : Fir.Wasm.Import} {name : Name},
      hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .external name → Ext name)
    (installed : ∀ (j l : Nat) (srcImp : Fir.Wasm.Import) (op : Fir.Wasm.RuntimeOp) (q : Wasm.Program),
      (Linker.table (prepare art.source) art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table (prepare art.source) art.linked code ρ).shape j) op q)
    (external : ∀ {j l : Nat} {imp : Wasm.ImportDecl} {q : Wasm.Program} {name : Name}
      (srcImp : Fir.Wasm.Import),
      (Linker.table (prepare art.source) art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp →
      hosted.adapted.wasmModule.imports[l]? = some imp →
      srcImp.key = .external name →
      Ext name →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env'
        (Pinned E R) view full ends
        ((Linker.table (prepare art.source) art.linked code ρ).shape j) l q)
    {j l : Nat} {imp : Wasm.ImportDecl} {q : Wasm.Program}
    (codeAt : (Linker.table (prepare art.source) art.linked code ρ).code j l q)
    (impAt : hosted.adapted.wasmModule.imports[l]? = some imp) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env'
      (Pinned E R) view full ends
      ((Linker.table (prepare art.source) art.linked code ρ).shape j) l q := by
  obtain ⟨srcImp, srcAt, _, _, _⟩ := import_of_adapted_at impAt
  cases hKey : srcImp.key with
  | runtime op =>
      have spec : CoreOpSpec art
          ((Linker.table (prepare art.source) art.linked code ρ).shape j) op q :=
        installed j l srcImp op q codeAt srcAt hKey
      have ordinary : Operation hosted.adapted.wasmModule (translated art.linked rows)
          env' R view full ends
          ((Linker.table (prepare art.source) art.linked code ρ).shape j) l q :=
        operation_of_coreOpSpec_poly d same tables resolved hStart exported shipped hBase
          reading writing dispatchEq descriptorsEq
          lift allocOps
          impAt srcAt hKey spec
      exact pinRuntime srcAt impAt ordinary
  | external name =>
      exact external srcImp codeAt srcAt impAt hKey (supported srcAt hKey)

/-- Resident operation obligations for modules whose imports mix the 15
installed runtime operations with external primitives in `Ext`. -/
theorem pinnedResidentOperations_of_core_external
    {Ext : Name → Prop}
    {art : BinaryArtifact} {hosted : HostedArtifact} {code : Linker.Code}
    {ρ : Nat → Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (same : hosted.symbolic = art.source)
    (tables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (exported : setFrontierName ∈ art.linked.exports)
    (shipped : Shipped art.source.closureDescriptors art.linked.functions)
    (supported : ∀ {l : Nat} {srcImp : Fir.Wasm.Import} {name : Name},
      hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .external name → Ext name)
    (installed : ∀ (j l : Nat) (srcImp : Fir.Wasm.Import) (op : Fir.Wasm.RuntimeOp) (q : Wasm.Program),
      (Linker.table (prepare art.source) art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table (prepare art.source) art.linked code ρ).shape j) op q)
    (external : ∀ g, Linker.HeapStart art.linked g →
      Reading (fun a b => HostedStoreRel (translated art.linked rows)
        (Linker.table (prepare art.source) art.linked code ρ) (linkedReportFinish art.linked)
        g init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic)
        (ReportImage (translated art.linked rows) (hostedServices.observe tgt)) a b)
        HostedExhausted (linkedReportFinish art.linked) g →
      Writing (fun a b => HostedStoreRel (translated art.linked rows)
        (Linker.table (prepare art.source) art.linked code ρ) (linkedReportFinish art.linked)
        g init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic)
        (ReportImage (translated art.linked rows) (hostedServices.observe tgt)) a b)
        HostedExhausted (linkedReportFinish art.linked) g →
      Allocating (translated art.linked rows)
        (fun a b => HostedStoreRel (translated art.linked rows)
          (Linker.table (prepare art.source) art.linked code ρ) (linkedReportFinish art.linked)
          g init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic)
          (ReportImage (translated art.linked rows) (hostedServices.observe tgt)) a b)
        (shows (observer (translated art.linked rows) [] init)) (ReadableMarked (translated art.linked rows) g)
        HostedExhausted (linkedReportFinish art.linked) g →
      ∀ {j l : Nat} {imp : Wasm.ImportDecl} {q : Wasm.Program} {name : Name}
        (srcImp : Fir.Wasm.Import),
        (Linker.table (prepare art.source) art.linked code ρ).code j l q →
        hosted.symbolic.imports[l]? = some srcImp →
        hosted.adapted.wasmModule.imports[l]? = some imp →
        srcImp.key = .external name → Ext name →
        Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env
          (Pinned (hostedServices.externals tgt)
            (fun a b => HostedStoreRel (translated art.linked rows)
              (Linker.table (prepare art.source) art.linked code ρ) (linkedReportFinish art.linked)
              g init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic)
              (ReportImage (translated art.linked rows) (hostedServices.observe tgt)) a b))
          (shows (observer (translated art.linked rows) [] init))
          (ReadableMarked (translated art.linked rows) g) HostedExhausted
          ((Linker.table (prepare art.source) art.linked code ρ).shape j) l q) :
    PinnedResidentOperations art hosted code ρ rows hosts tgt init := by
  intro g hStart reading writing alloc j l imp q codeAt impAt
  exact operation_of_core_external_pinned (E := hostedServices.externals tgt)
    d same tables resolved hStart
    (by show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide)
    exported shipped reading writing (fun rel => rel.dispatchEq) (fun rel => rel.descriptorsEq)
    (allocOpCallbacks_of_allocating alloc)
    (fun _ operation => operation)
    (fun srcAt impAt operation => Operation.pin resolved srcAt impAt operation)
    (supported := supported) installed
    (external g hStart reading writing alloc) codeAt impAt

/-- Headroom operation obligations for the same mixed import family. Runtime
operations are pinned before the bounded wrapper is applied. -/
theorem pinnedRoomOperations_of_core_external
    {Ext : Name → Prop}
    {art : BinaryArtifact} {hosted : HostedArtifact} {code : Linker.Code}
    {ρ : Nat → Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (same : hosted.symbolic = art.source)
    (tables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (exported : setFrontierName ∈ art.linked.exports)
    (shipped : Shipped art.source.closureDescriptors art.linked.functions)
    (supported : ∀ {l : Nat} {srcImp : Fir.Wasm.Import} {name : Name},
      hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .external name → Ext name)
    (installed : ∀ (j l : Nat) (srcImp : Fir.Wasm.Import) (op : Fir.Wasm.RuntimeOp) (q : Wasm.Program),
      (Linker.table (prepare art.source) art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table (prepare art.source) art.linked code ρ).shape j) op q)
    (external : ∀ g, Linker.HeapStart art.linked g →
      Reading (fun a b => Headroom.RoomStore (translated art.linked rows)
        (Linker.table (prepare art.source) art.linked code ρ) (linkedReportFinish art.linked)
        g init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) a b)
        (fun _ => False) (linkedReportFinish art.linked) g →
      Writing (fun a b => Headroom.RoomStore (translated art.linked rows)
        (Linker.table (prepare art.source) art.linked code ρ) (linkedReportFinish art.linked)
        g init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) a b)
        (fun _ => False) (linkedReportFinish art.linked) g →
      Allocating (translated art.linked rows)
        (fun a b => Headroom.RoomStore (translated art.linked rows)
          (Linker.table (prepare art.source) art.linked code ρ) (linkedReportFinish art.linked)
          g init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) a b)
        (shows (observer (translated art.linked rows) [] init)) (fun _ => True) (fun _ => False)
        (linkedReportFinish art.linked) g →
      ∀ {j l : Nat} {imp : Wasm.ImportDecl} {q : Wasm.Program} {name : Name}
        (srcImp : Fir.Wasm.Import),
        (Linker.table (prepare art.source) art.linked code ρ).code j l q →
        hosted.symbolic.imports[l]? = some srcImp →
        hosted.adapted.wasmModule.imports[l]? = some imp →
        srcImp.key = .external name → Ext name →
        Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env
          (Pinned (hostedServices.externals tgt)
            (fun a b => Headroom.RoomStore (translated art.linked rows)
              (Linker.table (prepare art.source) art.linked code ρ) (linkedReportFinish art.linked)
              g init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) a b))
          (shows (observer (translated art.linked rows) [] init)) (fun _ => False) (fun _ => False)
          ((Linker.table (prepare art.source) art.linked code ρ).shape j) l q) :
    Headroom.PinnedRoomOperations art hosted code ρ rows hosts tgt init := by
  intro g hStart reading writing alloc j l imp q codeAt impAt
  exact operation_of_core_external_pinned (E := hostedServices.externals tgt)
      (env' := Headroom.boundedEnv hosts.env) d same tables resolved hStart
      (by show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide)
      exported shipped reading writing (fun rel => rel.1.dispatchEq) (fun rel => rel.1.descriptorsEq)
      (room_callbacks alloc (fun rel => rel.2))
      (fun impAt operation => Headroom.bounded_operation impAt operation)
      (fun srcAt impAt operation => Operation.pin_bounded resolved srcAt impAt operation)
      (supported := supported) installed
      (fun srcImp codeAt srcAt impAt key ext =>
        Headroom.bounded_operation impAt
          (external g hStart reading writing alloc srcImp codeAt srcAt impAt key ext))
      codeAt impAt

end FirTalos.Linking
