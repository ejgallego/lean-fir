import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.LinkerTable
import FirTalos.Binary.CompiledAbi

/-!
# Transferring hosted runs to decoded bytes

The linker's layout and the decoded rows determine the function and global
maps. Operation proofs use one store relation for the whole run. A trap or
report overflow has to be a valid cut of the binary that was decoded.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open private mapM_length from FirTalos.Binary.CompiledAbi
open private list_mapM_getElem? from FirTalos.HostedBackend

private theorem rows_of_decoded {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (d : Decoded source bytes rows decoded) :
    Linker.Rows source (translated source rows) where
  valid := d.valid
  imports := rfl
  row _ _ at_ := list_mapM_getElem? d.translated (by simpa using at_)
  size := by simpa [translated] using mapM_length d.translated

/-- The remaining linker obligations are the layout, each imported operation,
the entry relation, cache projection, the frontier export and the stack
arguments. The store rules, observation laws, emitted code and validity of
each exhaustion cut follow from the stores and the decoded artifact.

The entry relation is for the start with the filled caches in the slots of the binary, and
each cache that the binary returns is a cache of the projection. -/
theorem hostedStore_binaryRuns {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {g exp : Nat} {init : TargetInit} {tgt : TargetOracle}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed} {cache : CacheProjection}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fallback : Nat → Store Host → HostedOutcome}
    {s : StructuredWasmState Host} {c : HostedOutcome} {out : RawTargetBehavior}
    (d : Decoded art.linked art.bytes rows decoded)
    {before : Fir.Wasm.Module}
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (unsafeFallback : UnsafeTrapFallback fallback) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := HostedStoreRel n T start g init.world dispatch descriptors (ReportImage n observe)
    let machine := returnMachine cache fallback m hosts.env
    let slots := binarySlots art
    FrontierExport n g →
    (Reading R HostedExhausted start g →
      Writing R HostedExhausted start g →
      Allocating n R (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j k imp q, T.code j k q → m.imports[k]? = some imp →
        Operation m n hosts.env R (shows (observer n slots init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) k q) →
    (∀ {a b}, R a b → ¬ (observer n slots init).full b → ∀ c ∈ returnedCaches slots init b, c ∈ cache a) →
    Related T m R s (Observer.start exp (binaryInitialStore n slots init) (binaryEntryArgs init)) →
    (∀ i x, atTime machine s i = .inr x → Supplied m x) →
    TraceRuns machine hostedTrace hostedWorld s c → c.isSafe →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult start) (binaryValidCut tgt art exp init)
      out (projectOutcome observe init.world c) := by
  intro n m T start R machine slots front operations caches entry enough run safe binary
  have initial : R s.store (binaryInitialStore n slots init) := entry.store
  have fits : start ≤ UInt32.size := initial.startLe.trans (Nat.le_of_lt initial.store.lists.fits)
  have desc : reportDescriptor decoded = reportDescriptor n := (binary_transport_step d).2.1
  have first : heapBase ≤ (reportDescriptor n).start := by
    rw [← desc, (reportDescriptor_eq_linked d).1]
    exact linkedReportStart_ge_heapBase _
  have last : (reportDescriptor n).finish ≤ start := by
    rw [← desc, (reportDescriptor_eq_linked d).2]
  have link : Linked T m n hosts.env R (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted :=
    Linker.linked_of_layout layout beforeRows (rows_of_decoded d)
      (operations hostedStoreRel_reading
        (hostedStoreRel_writing initial.startBase (reportImage_lowCongr first last fits))
        (hostedStoreRel_allocating_observer initial.startBase first last fits))
      hostedStoreRel_globalGet hostedStoreRel_globalSet
  have cuts : binaryValidCut tgt art exp init = moduleValidCut n slots exp init := by
    funext tr world ev
    apply propext
    unfold binaryValidCut moduleValidCut
    rw [d.parsed]
    exact moduleRuns_eq_translated d _ exp init _
  rw [cuts]
  exact link.hosted_runs resolved (fun rel => hostedStoreRel_observerView rel (caches rel))
    front last unsafeFallback (translated_emitted d) entry enough run safe
    ((binaryRuns_eq_translated d tgt exp init out).mp binary)

/-- `hostedStore_binaryRuns` for an artifact without cache slots. -/
theorem hostedStore_binaryRuns_empty {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {g exp : Nat} {init : TargetInit} {tgt : TargetOracle}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed} {cache : CacheProjection}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fallback : Nat → Store Host → HostedOutcome}
    {s : StructuredWasmState Host} {c : HostedOutcome} {out : RawTargetBehavior}
    (d : Decoded art.linked art.bytes rows decoded)
    {before : Fir.Wasm.Module}
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (unsafeFallback : UnsafeTrapFallback fallback) (noSlots : binarySlots art = []) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := HostedStoreRel n T start g init.world dispatch descriptors (ReportImage n observe)
    let machine := returnMachine cache fallback m hosts.env
    FrontierExport n g →
    (Reading R HostedExhausted start g →
      Writing R HostedExhausted start g →
      Allocating n R (shows (observer n [] init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j k imp q, T.code j k q → m.imports[k]? = some imp →
        Operation m n hosts.env R (shows (observer n [] init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) k q) →
    (∀ {a b}, R a b → ¬ (observer n [] init).full b → init.state.caches = cache a) →
    Related T m R s (Observer.start exp (binaryInitialStore n [] init) (binaryEntryArgs init)) →
    (∀ i x, atTime machine s i = .inr x → Supplied m x) →
    TraceRuns machine hostedTrace hostedWorld s c → c.isSafe →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult start) (binaryValidCut tgt art exp init)
      out (projectOutcome observe init.world c) := by
  intro n m T start R machine front operations caches entry enough run safe binary
  have general := hostedStore_binaryRuns (hosted := hosted) (g := g) (exp := exp) (init := init) (tgt := tgt)
    (dispatch := dispatch) (descriptors := descriptors) (observe := observe) (cache := cache)
    (fallback := fallback) (s := s) (c := c) (out := out) d beforeRows layout resolved unsafeFallback
  rw [noSlots] at general
  exact general front operations
    (fun rel full _ mem => caches rel full ▸ (returnedCaches_nil init _ ▸ mem))
    entry enough run safe binary

end FirTalos.Linking
