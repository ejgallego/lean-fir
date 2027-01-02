module

public import FirTalos.Binary.HostedStoreRel
public import FirTalos.Binary.LinkerTable
public import FirTalos.Binary.CompiledAbi
import all FirTalos.Binary.CompiledAbi
import all FirTalos.HostedBackend

/-!
# Transferring hosted runs to decoded bytes

The linker's layout and the decoded rows determine the function and global
maps. Operation proofs use one store relation for the whole run. A trap or
report overflow has to be a valid cut of the binary that was decoded.
-/

@[expose] public section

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

/-- Decoded binary bytes refine the selected hosted run, for a relation `R` that says more than `HostedStoreRel`.
`R` has the rules of the store relation when that one has them, and a write of a live global keeps it. The other
premises are those of `hostedStore_binaryRuns`, which is the case `R = HostedStoreRel`. -/
theorem hostedStore_binaryRuns_over {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {g exp : Nat} {init : TargetInit} {tgt : TargetOracle}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed} {cache : CacheProjection}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fallback : Nat → Store Host → HostedOutcome}
    {s : StructuredWasmState Host} {c : HostedOutcome} {out : RawTargetBehavior}
    {R : Store Host → Store Unit → Prop}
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
    let R₀ := HostedStoreRel n T start g init.world dispatch descriptors (ReportImage n observe)
    let machine := returnMachine cache fallback m hosts.env
    let slots := binarySlots art
    (∀ {a b}, R a b → R₀ a b) →
    (Reading R₀ HostedExhausted start g → Reading R HostedExhausted start g) →
    (Writing R₀ HostedExhausted start g → Writing R HostedExhausted start g) →
    (Allocating n R₀ (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g →
      Allocating n R (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g) →
    (∀ {a b} (i : Nat) (v : Wasm.Value) {old}, T.live i → R a b → a.globals.globals[i]? = some old →
      R { a with globals := { globals := a.globals.globals.set i v } }
        { b with globals := { globals := b.globals.globals.set (T.global i) v } }) →
    FrontierExport n g →
    (Reading R HostedExhausted start g →
      Writing R HostedExhausted start g →
      Allocating n R (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j k imp q, T.code j k q → m.imports[k]? = some imp →
        Operation m n hosts.env R (shows (observer n slots init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) k q) →
    (∀ {a b}, R a b → ¬ (observer n slots init).full b → ∀ c ∈ returnedCaches slots b, c ∈ cache a) →
    Related T m R s (Observer.start exp (binaryInitialStore n slots init) (binaryEntryArgs init)) →
    (∀ i x, atTime machine s i = .inr x → Supplied m x) →
    TraceRuns machine hostedTrace hostedWorld s c → c.isSafe →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult start) (binaryValidCut tgt art exp init)
      out (projectOutcome observe init.world c) := by
  intro n m T start R₀ machine slots base reading writing allocating set front operations caches entry enough run
    safe binary
  have initial : R₀ s.store (binaryInitialStore n slots init) := base entry.store
  have fits : start ≤ UInt32.size := initial.startLe.trans (Nat.le_of_lt initial.store.lists.fits)
  have reportBounds := FirTalos.Binary.BinaryModel.translatedReportDescriptor_bounds d
  have first : heapBase ≤ (reportDescriptor n).start := reportBounds.1
  have last : (reportDescriptor n).finish ≤ start := by
    rw [reportBounds.2]
  have link : Linked T m n hosts.env R (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted :=
    Linker.linked_of_layout layout beforeRows (rows_of_decoded d)
      (operations (reading hostedStoreRel_reading)
        (writing (hostedStoreRel_writing initial.startBase (reportImage_lowCongr first last fits)))
        (allocating (hostedStoreRel_allocating_observer initial.startBase first last fits)))
      (fun i v alive rel at_ => hostedStoreRel_globalGet i v alive (base rel) at_) set
  have cuts : binaryValidCut tgt art exp init = moduleValidCut n slots exp init := by
    funext tr world ev
    apply propext
    unfold binaryValidCut moduleValidCut
    rw [d.parsed]
    exact moduleRuns_eq_translated d _ exp init _
  rw [cuts]
  exact link.hosted_runs resolved (fun rel => hostedStoreRel_observerView (base rel) (caches rel))
    front last unsafeFallback (translated_emitted d) entry enough run safe
    ((binaryRuns_eq_translated d tgt exp init out).mp binary)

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
    (∀ {a b}, R a b → ¬ (observer n slots init).full b → ∀ c ∈ returnedCaches slots b, c ∈ cache a) →
    Related T m R s (Observer.start exp (binaryInitialStore n slots init) (binaryEntryArgs init)) →
    (∀ i x, atTime machine s i = .inr x → Supplied m x) →
    TraceRuns machine hostedTrace hostedWorld s c → c.isSafe →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult start) (binaryValidCut tgt art exp init)
      out (projectOutcome observe init.world c) := by
  intro n m T start R machine slots front operations caches entry enough run safe binary
  exact hostedStore_binaryRuns_over (hosted := hosted) (g := g) (exp := exp) (init := init) (tgt := tgt)
    (dispatch := dispatch) (descriptors := descriptors) (observe := observe) (cache := cache)
    (fallback := fallback) (s := s) (c := c) (out := out) (R := R) d beforeRows layout resolved unsafeFallback
    id id id id hostedStoreRel_globalSet front operations caches entry enough run safe binary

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
  intro n m T start R machine front operations _ entry enough run safe binary
  have general := hostedStore_binaryRuns (hosted := hosted) (g := g) (exp := exp) (init := init) (tgt := tgt)
    (dispatch := dispatch) (descriptors := descriptors) (observe := observe) (cache := cache)
    (fallback := fallback) (s := s) (c := c) (out := out) d beforeRows layout resolved unsafeFallback
  rw [noSlots] at general
  exact general front operations
    (fun _ _ _ mem => absurd mem List.not_mem_nil)
    entry enough run safe binary

end FirTalos.Linking
