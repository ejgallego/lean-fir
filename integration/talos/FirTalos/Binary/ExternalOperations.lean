module

public import FirTalos.Binary.ExternalImport
public import FirTalos.Binary.ExternalPinned
public import FirTalos.Binary.LinkerSameMemory
public import FirTalos.Binary.AllocOpsPlaced

/-!
# Interface for non-allocating scalar imports

An external helper gets the same local facts in both simulations. The
resident allocator and the report area own parts of linear memory, so
the exact bytes are those of the resident mirror. Only owned bytes can
be compared with the hosted heap. A successful private call can add a
hidden event without allocating a report slot.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Binary.BinaryModel
open FirTalos.HostedTrace FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare)
open Headroom

/-- The store facts available to a scalar primitive implementation. -/
structure ScalarStore (tgt : TargetOracle) (start g : Nat)
    (R : Store Host → Store Unit → Prop) (ends : Store Host → Prop) : Prop where
  pinned : ∀ {a b}, R a b → a.host.externals = hostedServices.externals tgt
  memory : ∀ {a b}, R a b → StoreView start g a b
  clear : ∀ {a b}, R a b → a.host.failure? = none
  exhausted : ∀ a, ends a → HostedExhausted a
  silent : ∀ {a b e}, R a b → hostedServices.observe tgt e = none →
    R (replaceRuntime a {a.host.runtime with trace := a.host.runtime.trace.push e}) b

variable {tgt : TargetOracle} {start g world : Nat} {R : Store Host → Store Unit → Prop}
  {ends : Store Host → Prop} {n : Wasm.Module} {T : Table}
  {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}

/-- Response form of the silent step for use by the hosted external function. -/
theorem ScalarStore.response (store : ScalarStore tgt start g R ends)
    {a b} {q : ConcreteExternalRequest} {r : ConcreteExternalResponse}
    (rel : R a b) (heap : r.heap = a.host.runtime.heap) (clock : r.world = a.host.runtime.world)
    (hidden : hostedServices.observe tgt
      (q.event a.host.runtime.heap a.host.runtime.world r.value r.world) = none) :
    R (replaceRuntime a (a.host.runtime.applyExternalResponse q r)) b := by
  unfold ConcreteRuntimeState.applyExternalResponse
  rw [heap, clock]
  rw [clock] at hidden
  exact store.silent rel hidden

/-- Reading through the resident mirror provides exact memory there and
agreement with the hosted heap on its owned bytes. -/
theorem ScalarStore.mirror (store : ScalarStore tgt start g R ends) {a b} (rel : R a b) :
    ∃ t, ResidentMemoryRel t b.mem ∧ Mirrors start a.host.runtime.heap t :=
  (store.memory rel).memory

private theorem push_event {a : Store Host} {b : Store Unit} {e : ConcreteExternalEvent}
    {low : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    (rel : HostedStoreRel n T start g world dispatch descriptors low a b)
    (after : low b.mem.bytes (a.host.runtime.trace.push e)) :
    HostedStoreRel n T start g world dispatch descriptors low
      (replaceRuntime a {a.host.runtime with trace := a.host.runtime.trace.push e}) b :=
  ⟨⟨rel.store.memory, rel.store.lists, rel.store.frontier⟩, rel.startBase, rel.startLe, rel.releasedAbove, rel.frontier, rel.pageAlign,
    rel.zeroTail, rel.cap, rel.separate, rel.distinct, rel.globals, rel.world, after,
    rel.dispatchEq, rel.descriptorsEq, rfl⟩

theorem scalarStore_resident :
    ScalarStore tgt start g (Pinned (hostedServices.externals tgt)
      (HostedStoreRel n T start g world dispatch descriptors
        (ReportImage n (hostedServices.observe tgt)))) HostedExhausted where
  pinned rel := rel.2
  memory rel := rel.1.store
  clear rel := rel.1.noFailure
  exhausted _ h := h
  silent rel hidden := ⟨push_event rel.1 (rel.1.low.silent hidden), rel.2⟩

theorem scalarStore_room :
    ScalarStore tgt start g (Pinned (hostedServices.externals tgt)
      (RoomStore n T start g world dispatch descriptors)) (fun _ => False) where
  pinned rel := rel.2
  memory rel := rel.1.1.store
  clear rel := rel.1.1.noFailure
  exhausted _ h := False.elim h
  silent rel hidden := ⟨⟨push_event rel.1.1 (rel.1.1.low.silent hidden), rel.1.2⟩, rel.2⟩

/-- The local proof obligation for a single generated scalar helper. The
linker supplies the adapted row, up to the permitted local refinements. -/
def ScalarHelperOperation (art : BinaryArtifact) (hosted : HostedArtifact)
    (tgt : TargetOracle) (name : Name) (l : Nat) (helper : Fir.Wasm.Function) : Prop :=
  ∀ {rows decoded hosts},
    Decoded art.linked art.bytes rows decoded → hosted.symbolic = art.source →
    resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts →
    ∀ {imp} (srcImp : Fir.Wasm.Import),
      hosted.symbolic.imports[l]? = some srcImp →
      hosted.adapted.wasmModule.imports[l]? = some imp →
      srcImp.key = .external name →
      ∀ {i actual adapted}, Same helper actual →
      FirTalos.function art.linked actual = .ok adapted →
      (translated art.linked rows).funcs[i]? = some adapted →
      ∀ {g}, Linker.HeapStart art.linked g →
      ∀ {R ends}, ScalarStore tgt (linkedReportFinish art.linked) g R ends →
      ∀ {V : Type} {view : Store Unit → V} {full : Store Unit → Prop} {z : Shape},
        Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends
          z l [.call i]

/-- Linker evidence for each external import that occurs. A declaration
left untouched must have no linked definition. Such a row cannot occur
at a surviving call site. For a rewritten call, require placement only
when the helper survives pruning. -/
def ExtPlaced (Ext : Name → Prop) (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (tgt : TargetOracle) : Prop :=
  ∀ name, Ext name → ∀ k,
    findImportTarget? (prepare art.source) (.declaration name) = some k →
    (code (.declaration name) = [.call (.declaration name)] ∧
      ∀ f ∈ art.linked.functions, f.name ≠ name) ∨
    ∃ f : Fir.Wasm.Function, code (.declaration name) = [.call (.declaration f.name)] ∧
      Still f.body ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) →
        ∃ g ∈ art.linked.functions, Moved ρ f g) ∧
      ScalarHelperOperation art hosted tgt name k f

variable {Ext : Name → Prop} {art : BinaryArtifact} {hosted : HostedArtifact}
  {code : Linker.Code} {ρ : Nat → Nat}

theorem ExtPlaced.falls (placed : ExtPlaced Ext art hosted code ρ tgt)
    (name : Name) (inside : Ext name)
    (k : Nat) (found : findImportTarget? (prepare art.source) (.declaration name) = some k) :
    Linker.Falls (code (.declaration name)) ∧ code (.declaration name) ≠ [] := by
  rcases placed name inside k found with ⟨call, _⟩ | ⟨_, call, _⟩ <;>
    simp [call, Linker.Falls, Linker.flows, Linker.flowsOne]

/-- Turn placement at the routed prepared slot into the concrete operation
for an actual table hit. The routed source and compiled source need only have
the same imports; their linked artifact and bytes are shared. -/
theorem ExtPlaced.operationAt {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {before : Fir.Wasm.Module}
    (placed : ExtPlaced Ext { art with source := hosted.symbolic } hosted code ρ tgt)
    (compiled : compileBinaryArtifact program entries = .ok art)
    {rows decoded hosts}
    (d : Decoded art.linked art.bytes rows decoded)
    (same : hosted.symbolic.imports = art.source.imports)
    (base : before.imports = (prepare art.source).imports)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    {j l imp q name} (srcImp : Fir.Wasm.Import)
    (hit : (Linker.table before art.linked code ρ).code j l q)
    (orig : hosted.symbolic.imports[l]? = some srcImp)
    (adapted : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : srcImp.key = .external name) (ext : Ext name)
    {g} (heap : Linker.HeapStart art.linked g)
    (store : ScalarStore tgt (linkedReportFinish art.linked) g R ends)
    {V : Type} {view : Store Unit → V} {full : Store Unit → Prop} :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends
      ((Linker.table before art.linked code ρ).shape j) l q := by
  have srcAt : art.source.imports[l]? = some srcImp := by
    rw [← same]
    exact orig
  have found := compiled_prepared_external_import_index_same_imports
    compiled same orig key
  rcases placed name ext l found with ⟨call, absent⟩ | ⟨f, call, still, moved, op⟩
  · obtain ⟨_, _, idx⟩ := compiled_prepared_external_call_hit_at
      compiled base srcAt key hit call
    obtain ⟨_, _, _, mem, eq, _⟩ := decoded_func_of_callIndex d idx
    exact (absent _ mem eq).elim
  · obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at
      compiled base srcAt key hit call
    obtain ⟨k, adaptedFn, atIndex, mem, eq, adapt, func⟩ := decoded_func_of_callIndex d idx
    obtain ⟨_, there, move⟩ := moved ⟨k, mem, eq⟩
    obtain ⟨_, atIndex', sameFn⟩ := HelperAt.of_mem_callIndex d.valid d.closed there
      (moved_same_of_still move still) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    exact op d rfl resolved srcImp orig adapted key sameFn adapt func heap store

/-- Turn placement at the prepared slot into the concrete operation for
an actual table hit. Closed decoding rules out pruned calls. -/
theorem ExtPlaced.operation {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    (placed : ExtPlaced Ext art hosted code ρ tgt)
    (compiled : compileBinaryArtifact program entries = .ok art)
    {rows decoded hosts}
    (d : Decoded art.linked art.bytes rows decoded) (same : hosted.symbolic = art.source)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    {j l imp q name} (srcImp : Fir.Wasm.Import)
    (hit : (Linker.table (prepare art.source) art.linked code ρ).code j l q)
    (orig : hosted.symbolic.imports[l]? = some srcImp)
    (adapted : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : srcImp.key = .external name) (ext : Ext name)
    {g} (heap : Linker.HeapStart art.linked g)
    (store : ScalarStore tgt (linkedReportFinish art.linked) g R ends)
    {V : Type} {view : Store Unit → V} {full : Store Unit → Prop} :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends
      ((Linker.table (prepare art.source) art.linked code ρ).shape j) l q := by
  have routed : ExtPlaced Ext { art with source := hosted.symbolic } hosted code ρ tgt := by
    rw [same]
    exact placed
  exact routed.operationAt compiled d (congrArg (·.imports) same) rfl resolved srcImp hit orig
    adapted key ext heap store

end FirTalos.Linking
