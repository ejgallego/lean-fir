module

public import FirTalos.Binary.InternalRuns
public import FirTalos.Binary.BinaryNamesPass
public import FirTalos.HostedCompileResolves
public import FirTalos.HostedScalarModule
import all FirTalos.HostedBackend
import all FirTalos.HostedScalarModule
import all FirTalos.Binary.CompiledAbi
import all FirTalos.Binary.HostedStoreStart

/-!
# Resident runs at a requested export

Use the actual hosted export lookup, initialized instance and service.
Only the linker needs the prepared names. The host can run the
original compiled artifact with its original closure tables.
With no lazy declarations the host has no global slots, and the
existing caller caches pass through.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Resident.Reuse

variable {m : Wasm.Module} {env : HostEnv Host} {s : StructuredWasmState Host}
  {fallback fallback' : Nat → Store Host → HostedOutcome} {cache : CacheProjection}
  {x : Sum HostedOutcome (StructuredWasmState Host)} {c : HostedOutcome}
  {tgt : TargetOracle} {init : TargetInit}

/-- A safe run which did not use its ordinary trap handler can be replayed
with any other fallback. The two exhaustion branches still classify the
same shortage at the same step. -/
private theorem same_step {i : Nat}
    (step : returnMachine cache fallback m env i s = x)
    (unused : ∀ a, x ≠ .inl (fallback i a)) :
    returnMachine cache fallback' m env i s = x := by
  have agree (a : Store Host) (trap :
      Sum.inl (classifyHeapTrap (viewEvents id) fallback i a) = x) :
      Sum.inl (classifyHeapTrap (viewEvents id) fallback' i a) = x := by
    unfold classifyHeapTrap at trap ⊢
    split at trap
    · dsimp only at trap ⊢
      split at trap <;> simp_all only [↓reduceDIte]
      exact (unused a trap.symm).elim
    · exact trap
    · exact (unused a trap.symm).elim
  unfold returnMachine targetStepWithTerminal at step ⊢
  dsimp only at step ⊢
  repeat' split at step
  all_goals simp_all only [↓reduceIte, Bool.false_eq_true]

private theorem same_atTime {i : Nat}
    (hit : atTime (returnMachine cache fallback m env) s i = x)
    (unused : ∀ k a, x ≠ .inl (fallback k a)) :
    atTime (returnMachine cache fallback' m env) s i = x := by
  induction i generalizing x with
  | zero => exact hit
  | succ i ih =>
    rw [atTime_succ] at hit ⊢
    cases eq : atTime (returnMachine cache fallback m env) s i with
    | inl b =>
      rw [eq] at hit
      cases hit
      rw [ih eq unused]
    | inr t =>
      rw [eq] at hit
      rw [ih eq (fun _ _ => nofun)]
      exact same_step hit (unused _)

theorem run_without_fallback
    (run : TraceRuns (returnMachine cache fallback m env) hostedTrace hostedWorld s c)
    (unused : ∀ i a, c ≠ fallback i a) :
    TraceRuns (returnMachine cache fallback' m env) hostedTrace hostedWorld s c := by
  cases run with
  | finite stopped =>
    exact .finite (same_atTime stopped fun k a eq => unused k a (Sum.inl.inj eq))
  | infinite path outcome =>
    exact .infinite ⟨path.start, fun i => same_step (path.follows i) (fun _ => nofun)⟩ outcome

/-- The canonical service classifies ordinary traps as defined failures
or faults. An exhaustion outcome goes through the resource classifier. -/
private theorem service_unused {observe : ConcreteExternalEvent → Option Observed}
    {w : Nat} (safe : (filterMapEvents observe w c).isSafe)
    (ok : ∀ tr u err, filterMapEvents observe w c ≠ .definedFail tr u err) :
    ∀ i a, c ≠ hostedServices.trap tgt i a := by
  intro i a h
  rw [h] at safe ok
  simp only [hostedServices] at safe ok
  split at safe <;> simp_all [filterMapEvents, Behavior.isSafe]

variable {hosted : HostedArtifact} {art : BinaryArtifact}
  {sym : HostedExport} {abi : HostedAbi} {entry : Lean.Name}
  {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
  {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}

open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)
open private hostedLookupExport_source_fields adapted_export_lookup_source from FirTalos.HostedBackend

open private hostedCompile_lower_and_route from FirTalos.HostedBackend
open private route_empty from FirTalos.HostedScalarModule
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Symbol (binaryName)

/-- Relate the actual selected export to the rows seen by the linker.
The names in the host and the prepared module may differ. -/
structure EntryLink (art : BinaryArtifact) (entry : Lean.Name)
    (hosted : HostedArtifact) (sym : HostedExport) : Prop where
  rows : Linker.Rows (prepare art.source) hosted.adapted.wasmModule
  empty : hosted.symbolic.initializers = #[]
  globals : hosted.symbolic.globals = #[]
  selected : ∃ name abi, hostedLookupExport hosted name = some (sym, abi)
  row : ∃ f, (prepare art.source).functions[sym.sourceIndex]? = some f ∧
    f.name = binaryName entry ∧ f.params.map Prod.snd = sym.symbolicFunction.params.map Prod.snd ∧
    f.results = sym.symbolicFunction.results

theorem EntryLink.prepared (compiled : compileBinaryArtifact program entries = .ok art)
    (prepared : hosted.symbolic = prepare art.source)
    (empty : art.source.initializers = #[])
    (selected : hostedLookupExport hosted (binaryName entry) = some (sym, abi)) :
    EntryLink art entry hosted sym := by
  obtain ⟨_, globals, _, _, _, _, inits, _⟩ :=
    Binary.BinaryPureBridge.prepare_preserves_metadata art.source
  obtain ⟨_, _, atF, _, _, name⟩ := hostedLookupExport_source_fields selected
  rw [prepared] at atF
  refine ⟨?_, ?_, ?_, ⟨_, _, selected⟩, _, atF, name, rfl, rfl⟩
  · rw [← prepared]
    exact Linker.rows hosted.adaptedFromSource
  · rw [prepared]
    exact inits empty
  · rw [prepared, globals]
    exact (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source compiled)).2.1

/-- On a cache-free module, both backends adapt the same lowered code.
Respelling exports yields literally the same Talos module, so execution
does not need a new host environment for the renamed operations. -/
theorem EntryLink.compiled (compiled : compileBinaryArtifact program entries = .ok art)
    (h : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (empty : art.source.initializers = #[]) :
    EntryLink art entry h.artifact h.exportSymbol ∧ h.artifact.symbolic = art.source ∧
    Renaming.Tables art.source (prepare art.source) (Fir.Wasm.Emit.BinaryNames.reference art.source) := by
  have lowered := compileBinaryArtifact_source compiled
  obtain ⟨m, lower, routed⟩ := hostedCompile_lower_and_route h.compiled
  cases Except.ok.inj (lowered.symm.trans lower)
  have same := Except.ok.inj (routed.symm.trans (route_empty empty entries))
  obtain ⟨raw, produced, tables, adaptSame, _⟩ := Renaming.compiled_same compiled
  cases Except.ok.inj (lowered.symm.trans produced)
  have original := h.artifact.adaptedFromSource
  rw [same] at original
  obtain ⟨_, renamed, codeEq⟩ := adaptSame
    (spell' := Renaming.respell art.source Fir.Wasm.Symbol.spelling)
    original (fun _ mem => Renaming.respell_binaryName _ mem)
  have selected : hostedLookupExport h.artifact entry = some (h.exportSymbol, h.abi) := h.exported
  obtain ⟨_, _, atF, _, _, name⟩ := hostedLookupExport_source_fields selected
  rw [same] at atF
  obtain ⟨g, row, named, params, results⟩ := Binary.CompiledAbi.prepare_at atF
  refine ⟨⟨?_, ?_, ?_, ⟨_, _, selected⟩, g, row, ?_, params, results⟩, same, tables⟩
  · rw [← codeEq]
    exact Linker.rows renamed
  · rw [same, empty]
  · rw [same, (lowerWithTailCalls_empty_storage lowered).2.1]
  · rw [named, name]

/-- What the entry needs of the hosted artifact and of the module `before` whose rows the linker sees: the rows of the
functions, the selected export and its row in `before`. Unlike `EntryLink`, the hosted module may have constants, and
`before` may be the routed prepared module, which has other functions than the prepared source. `prepared` says that
the prepared source has the entry with the parameters of the selected export; the arity of the entry comes from it. -/
structure InstanceLinkAt (before : Fir.Wasm.Module) (art : BinaryArtifact) (entry : Lean.Name)
    (hosted : HostedArtifact) (sym : HostedExport) : Prop where
  rows : Linker.Rows before hosted.adapted.wasmModule
  selected : ∃ name abi, hostedLookupExport hosted name = some (sym, abi)
  row : ∃ f, before.functions[sym.sourceIndex]? = some f ∧
    f.name = binaryName entry ∧ f.params.map Prod.snd = sym.symbolicFunction.params.map Prod.snd ∧
    f.results = sym.symbolicFunction.results
  prepared : ∃ f ∈ (prepare art.source).functions,
    f.name = binaryName entry ∧ f.params.map Prod.snd = sym.symbolicFunction.params.map Prod.snd

/-- `InstanceLinkAt` for the prepared source. -/
abbrev InstanceLink (art : BinaryArtifact) (entry : Lean.Name) (hosted : HostedArtifact) (sym : HostedExport) : Prop :=
  InstanceLinkAt (prepare art.source) art entry hosted sym

theorem EntryLink.instance (link : EntryLink art entry hosted sym) : InstanceLink art entry hosted sym :=
  ⟨link.rows, link.selected, link.row,
    link.row.elim fun f at_ => ⟨f, Array.mem_of_getElem? at_.1, at_.2.1, at_.2.2.1⟩⟩

private theorem no_slots (link : EntryLink art entry hosted sym) :
    (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals = [] := by
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
  rw [layout]
  simp [Wasm.Module.initialStore, globalDecls, link.globals, Fir.Wasm.Module.cacheGlobalKinds, link.empty]

/-- Reconcile the physical index, the hosted definition index and the
decoded export directly from the two successful lookups. -/
theorem requested_instance {exp : Nat} {binaryAbi : HostedAbi}
    {before : Fir.Wasm.Module}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (member : entry ∈ entries)
    (link : InstanceLinkAt before art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi)) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    T.kept sym.functionIndex ∧ T.func sym.functionIndex = exp ∧
    m.imports[sym.functionIndex]? = none ∧
    sym.functionIndex - m.imports.length = sym.sourceIndex ∧
    ∃ f, m.funcs[sym.sourceIndex]? = some f ∧
      f.numParams = sym.symbolicFunction.params.size ∧
      f.results.length = sym.symbolicFunction.results.size := by
  intro m T
  have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ compiled
  obtain ⟨i, g, atG, named, lookup⟩ := entry_resolves_in d exports.2.2.1 member
  cases Option.some.inj (binary.symm.trans lookup)
  obtain ⟨_, _, selected⟩ := link.selected
  obtain ⟨_, atPrepared, preparedName, _, _⟩ := link.row
  obtain ⟨idx, found, atF, physical, source, name⟩ := hostedLookupExport_source_fields selected
  obtain ⟨j, _, _, index⟩ := adapted_export_lookup_source hosted.adaptedFromSource found
  have count : m.imports.length = hosted.symbolic.imports.size :=
    adapt_preserves_import_count hosted.adaptedFromSource
  have renamed : m.imports.length = before.imports.size := by
    simp [m, link.rows.imports]
  have off : sym.functionIndex - before.imports.size = sym.sourceIndex := by
    rw [physical, source, ← renamed]
  have mem := Array.mem_of_getElem? atG
  have same := named.trans preparedName.symm
  obtain ⟨f, atRow, adapted⟩ := (Linker.rows hosted.adaptedFromSource).row _ _ atF
  obtain ⟨params, _, results⟩ := function_preserves_signature adapted
  refine ⟨⟨_, off.symm ▸ atPrepared, g, mem, same⟩, ?_, ?_, by rw [renamed]; exact off, f, atRow, ?_, ?_⟩
  · obtain ⟨k, find, atK, _⟩ := Linker.find_name d.valid mem
    have eq : k = exp := by
      have hk := (Array.getElem?_eq_some_iff.mp atK)
      have hi := (Array.getElem?_eq_some_iff.mp atG)
      have nd := validateModule_functionsNodup d.valid
      apply (List.Nodup.getElem_inj_iff nd (i := k) (j := exp)).mp
      all_goals simp [hk.1, hi.1, hk.2, hi.2]
    simp [T, Linker.table, off, atPrepared, ← same, find, eq]
  · rw [List.getElem?_eq_none_iff, count, physical, index]
    omega
  · simp [Function.numParams, params]
  · simp [results]

/-- `requested_instance` for a hosted module without constants. -/
theorem requested_entry {exp : Nat} {binaryAbi : HostedAbi}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (member : entry ∈ entries)
    (link : EntryLink art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi)) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    T.kept sym.functionIndex ∧ T.func sym.functionIndex = exp ∧
    m.imports[sym.functionIndex]? = none ∧
    sym.functionIndex - m.imports.length = sym.sourceIndex ∧
    ∃ f, m.funcs[sym.sourceIndex]? = some f ∧
      f.numParams = sym.symbolicFunction.params.size ∧
      f.results.length = sym.symbolicFunction.results.size :=
  requested_instance (code := code) (ρ := ρ) compiled d member link.instance binary

/-- The runtime operations still to be implemented on the related
stores. They use the same report area, heap frontier and host tables. -/
def ResidentOperations (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) : Prop :=
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := fun g => HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
    ∀ g, Linker.HeapStart art.linked g →
      Reading (R g) HostedExhausted start g →
      Writing (R g) HostedExhausted start g →
      Allocating n (R g) (shows (observer n [] init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n hosts.env (R g) (shows (observer n [] init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) l q


/-- Link an actual closed instance run. The two artifacts use
the same lowered code after name preparation. The physical export index,
function row, global separation, cache projection, and the two trap
policies no longer appear among the linker obligations.

The comparison uses the initial world. The source simulation below
justifies this choice for closed outcomes.

This is the form for a hosted module without constants (`link`) and a binary without slots
(`noSlots`). `hostedInstance_binaryRuns_warm` is the form with constants and filled slots. -/
theorem hostedInstance_binaryRuns {exp : Nat} {binaryAbi : HostedAbi}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {hosts : FirTalos.Concrete.ResolvedHosts} {raw out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : EntryLink art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (layout : Linker.Layout (prepare art.source) art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (args : init.args.size = sym.symbolicFunction.params.size)
    (noSlots : binarySlots art = []) :
    ResidentOperations art hosted code ρ rows hosts tgt init →
    instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym
      (binaryHostedInit art rows blocks init) raw →
    raw.isSafe → (∀ tr w err, raw ≠ .definedFail tr w err) →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out (atWorld init.world raw) := by
  intro ops run safe noFail exec
  have compiledBytes : compileBinary program entries = .ok art.bytes :=
    compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩
  have requested := Binary.CompiledAbi.requested_of_resolved compiledBytes binary
  obtain ⟨kept, target, localFn, offset, f, row, params, _⟩ :=
    requested_entry (code := code) (ρ := ρ) compiled d requested link binary
  have bare := link.empty
  have slots := no_slots link
  let input := binaryHostedInit art rows blocks init
  have ready : (entryStore hosted input (hostedServices.externals tgt)).host.failure? = none := rfl
  unfold instanceRunsIn at run
  dsimp only at run
  rw [initializeInstance_empty bare] at run
  rw [show (entryStore hosted (binaryHostedInit art rows blocks init)
    (hostedServices.externals tgt)).host.failure? = none from ready] at run
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, rawAtIn, resolved, row] at run
  obtain ⟨c, trace, rfl⟩ := run
  have clean : c.isSafe := by
    cases c <;> trivial
  have replay := run_without_fallback (fallback' := fun _ a => .goesWrong a.host.runtime.trace)
    trace (service_unused (tgt := tgt) safe noFail)
  have lifted := hostedEntry_binaryRuns_all (hosted := hosted) (init := init)
    (tgt := tgt) (out := out) (externals := hostedServices.externals tgt)
    (cache := readInstance hosted input) (observe := hostedServices.observe tgt)
    (c := c) compiled d link.rows layout resolved unsafeTrapFallback_goesWrong related localFn
    (offset.symm ▸ row) (args.trans params.symm) (by simp [noSlots])
  rw [noSlots] at lifted
  have compare := lifted kept (by simp [slots]) (by simp [slots]) (by simp [slots])
    ops (fun _ _ _ _ _ _ => fun _ mem => absurd mem List.not_mem_nil)
    replay clean (target.symm ▸ exec)
  rw [target] at compare
  exact compare

/-- The runtime operations of the warm instance. They are those of `ResidentOperations`, for the observer of the
binary with its slots, on stores with the globals of the two modules. -/
def InstanceOperationsAt (before : Fir.Wasm.Module) (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) : Prop :=
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := fun g => Sized (HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt)))
      (m.initialStore : Store Host).globals.globals.length (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
    let slots := binarySlots art
    ∀ g, Linker.HeapStart art.linked g →
      Reading (R g) HostedExhausted start g →
      Writing (R g) HostedExhausted start g →
      Allocating n (R g) (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n hosts.env (R g) (shows (observer n slots init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) l q

/-- `InstanceOperationsAt` for the table of the prepared source. -/
def InstanceOperations (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) : Prop :=
  InstanceOperationsAt (prepare art.source) art hosted code ρ rows hosts tgt init

/-- **The warm instance.** A safe run of the hosted instance, started with the caller's caches in the slots of its
constants, is refined by the binary started with the same caches in its own slots. The hosted module may have
constants, the binary may have dropped some of them, and nothing is asked of the caches of the caller.

`SlotPlaces` says where the slots are; `compiled_hostedPlaces` gives it for every compiled binary. The three premises
on the globals are the linker's placing, as in the cold entry. A hosted start that fails goes wrong, which
`raw.isSafe` excludes. -/
theorem hostedInstance_binaryRuns_warm {exp : Nat} {binaryAbi : HostedAbi}
    {before : Fir.Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {hosts : FirTalos.Concrete.ResolvedHosts} {raw out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : InstanceLinkAt before art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (args : init.args.size = sym.symbolicFunction.params.size) :
    let n := translated art.linked rows
    let T := Linker.table before art.linked code ρ
    let gs := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) (binarySlots art) →
    (∀ i v, T.live i → gs[i]? = some v → (n.initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    InstanceOperationsAt before art hosted code ρ rows hosts tgt init →
    instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym
      (binaryHostedInit art rows blocks init) raw →
    raw.isSafe → (∀ tr w err, raw ≠ .definedFail tr w err) →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out
      (atWorld init.world raw) := by
  intro n T gs places globals distinct sep ops run safe noFail exec
  have compiledBytes : compileBinary program entries = .ok art.bytes :=
    compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩
  have requested := Binary.CompiledAbi.requested_of_resolved compiledBytes binary
  obtain ⟨keptFn, target, localFn, offset, f, row, params, _⟩ :=
    requested_instance (code := code) (ρ := ρ) compiled d requested link binary
  let input := binaryHostedInit art rows blocks init
  unfold instanceRunsIn at run
  dsimp only at run
  have ready : (initializeInstance hosted input (hostedServices.externals tgt)).host.failure? = none := by
    cases failed : (initializeInstance hosted input (hostedServices.externals tgt)).host.failure? with
    | none => rfl
    | some failure =>
      rw [show (initializeInstance hosted (binaryHostedInit art rows blocks init)
        (hostedServices.externals tgt)).host.failure? = some failure from failed] at run
      simp only [Option.isSome_some, ↓reduceIte] at run
      rw [run] at safe
      exact safe.elim
  rw [show (initializeInstance hosted (binaryHostedInit art rows blocks init)
    (hostedServices.externals tgt)).host.failure? = none from ready] at run
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, rawAtIn, resolved, row] at run
  obtain ⟨c, trace, rfl⟩ := run
  have clean : c.isSafe := by
    cases c <;> trivial
  have replay := run_without_fallback (fallback' := fun _ a => .goesWrong a.host.runtime.trace)
    trace (service_unused (tgt := tgt) safe noFail)
  have compare := hostedEntry_binaryRuns_all_warm (hosted := hosted) (init := init)
    (tgt := tgt) (out := out) (externals := hostedServices.externals tgt)
    (observe := hostedServices.observe tgt)
    (c := c) compiled d link.rows layout resolved unsafeTrapFallback_goesWrong related localFn
    (offset.symm ▸ row) (args.trans params.symm) ready keptFn places globals distinct sep
    ops replay clean (target.symm ▸ exec)
  rw [target] at compare
  exact compare

variable {mod : Fir.LeanIR.Spec.Module} {src : Fir.LeanIR.Spec.ExternalOracle .bits32}

/-- Closed, safe source calls cannot refuse or update the caller's world. -/
def ClosedOutcome (initial : Nat) : SourceBehavior → Prop
  | .terminates _ w _ | .silentDiverges _ w => w = initial
  | .reacts _ => True
  | _ => False

/-- A source fault that refines to a run with no events has an empty
observable prefix. All other matched outcomes preserve the world. -/
theorem InternalOutcome.matched {raw : RawTargetBehavior} {source : SourceBehavior}
    {input : TargetInit} {rel : TargetResult → SourceResult → Prop}
    {cut : Array Observed → Nat → ExhaustionWitness → Prop}
    (internal : InternalOutcome input.world raw)
    (sim : Behavior.Refines Eq rel cut (keepHost input raw) source) :
    ClosedOutcome input.world source ∨ source = .goesWrong #[] := by
  cases raw <;> simp only [InternalOutcome] at internal
  all_goals
    cases source <;> simp only [Behavior.Refines, keepHost, Behavior.MatchesWrongPrefix,
      ClosedOutcome] at sim ⊢
  all_goals first
    | exact .inl (sim.2.1.symm.trans internal.2)
    | exact .inl (sim.2.symm.trans internal.2)
    | (right
       have length := sim.1
       first | rw [internal.1] at length | rw [internal] at length
       simp only [Array.size_empty, Nat.le_zero] at length
       rw [Array.eq_empty_of_size_eq_zero length])

private theorem replay_closed {raw : RawTargetBehavior} {source : SourceBehavior}
    {input : TargetInit} {rel : TargetResult → SourceResult → Prop}
    {cut : Array Observed → Nat → ExhaustionWitness → Prop}
    (closed : ClosedOutcome input.world source)
    (sim : Behavior.Refines Eq rel cut (keepHost input raw) source) :
    raw.isSafe ∧ (∀ tr w err, raw ≠ .definedFail tr w err) ∧
    Behavior.Refines Eq rel (fun t _ e => ∃ w, cut t w e)
      (keepHost input (atWorld input.world raw)) source := by
  cases source <;> cases raw <;> simp only [ClosedOutcome, keepHost, atWorld,
    Behavior.isSafe, Behavior.Refines] at closed sim ⊢
  all_goals refine ⟨trivial, fun _ _ _ => nofun, ?_⟩
  all_goals first
    | exact sim
    | exact ⟨sim.1, closed.symm, sim.2.2⟩
    | exact ⟨sim.1, closed.symm⟩
    | exact ⟨⟨_, sim.1⟩, sim.2.1, fun _ => closed.symm⟩
    | exact ⟨⟨_, sim.1⟩, sim.2⟩

private def returns (start : Nat) (a b : TargetResult) : Prop :=
  LinkedResult start a.toRawTargetResult b.toRawTargetResult ∧ a.hostAddrs = b.hostAddrs

/-- Restore the retained addresses on both sides and transport the
source result, including the free lists needed by a subsequent call. -/
theorem linked_refines_source {raw out : RawTargetBehavior} {source : SourceBehavior}
    {input : TargetInit} {exp : Nat}
    {cut : Array Observed → Nat → ExhaustionWitness → Prop}
    (same : input.hostAddrs = init.hostAddrs)
    (link : Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked))
      (binaryValidCut tgt art exp init) out raw)
    (sim : Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule art.source)))
      cut (keepHost input raw) source) :
    Behavior.Refines Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art exp init) (keepHost init out) source := by
  have preserved : Behavior.Refines Eq (returns (linkedReportFinish art.linked))
      (binaryValidCut tgt art exp init) (keepHost init out) (keepHost input raw) := by
    cases out <;> cases raw <;> first | exact link | exact ⟨link.1, link.2.1, link.2.2, same.symm⟩
  have composite := preserved.trans sim
  have eq : RelComp (@Eq Observed) Eq = Eq := by funext a b; simp [RelComp]
  rw [eq] at composite
  cases source <;> cases out <;> try exact composite
  obtain ⟨trace, world, ⟨other, host⟩, ⟨linked, addresses⟩, result⟩ := composite
  change init.hostAddrs = host at addresses
  subst host
  exact ⟨trace, world, LinkedResult.resultRel linked result⟩

open Fir.LeanIR

open private checkedParamRows from FirTalos.HostedBackend
open private mapM_length from FirTalos.Binary.CompiledAbi

/-- Source arity follows from the legal argument binding and the
signatures selected before and after name preparation. -/
theorem binary_instance_arity {slots : List Lean.Name} {heap : HeapRelation}
    {before : Fir.Wasm.Module}
    {input : SourceInput} {exp : Nat} {binaryAbi : HostedAbi}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (link : InstanceLinkAt before art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (legal : LegalInput mod entry slots src heap HostedAbiMatches binaryAbi input) :
    input.args.size = sym.symbolicFunction.params.size := by
  have compiledBytes : compileBinary mod.program entries = .ok art.bytes :=
    compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩
  have requested := Binary.CompiledAbi.requested_of_resolved compiledBytes binary
  obtain ⟨_, inPrepared, name, parameterEq⟩ := link.prepared
  obtain ⟨_, _, atF⟩ := Array.mem_iff_getElem.mp inPrepared
  replace atF := (Array.getElem?_eq_getElem _).trans (congrArg some atF)
  have sizes := congrArg List.length (Fir.Wasm.Emit.BinaryNames.prepare_definitions art.source)
  simp only [List.length_map, Array.length_toList] at sizes
  have bound := (Array.getElem?_eq_some_iff.mp atF).1
  rw [sizes] at bound
  have old := Array.getElem?_eq_getElem bound
  obtain ⟨g, row, renamed, params, _⟩ := Binary.CompiledAbi.prepare_at old
  cases Option.some.inj (row.symm.trans atF)
  have original := Fir.Wasm.Symbol.binaryName_inj (congrArg Lean.Name.toString (renamed.symm.trans name))
  obtain ⟨_, lookup⟩ := Binary.CompiledAbi.entry_type (compileBinaryArtifact_source compiled)
    compiledBytes (Array.getElem_mem bound) (original.symm ▸ requested)
  rw [original, binary] at lookup
  have signature := congrArg Prod.snd (Option.some.inj lookup)
  obtain ⟨decl, found, inputs⟩ := legal.args.params
  have source := legal.abi
  unfold HostedAbiMatches sourceEntryAbi? at source
  rw [found] at source
  cases rows : checkedParamRows mod.program decl decl.params.toList with
  | error => simp [rows, Except.toOption] at source
  | ok ps =>
    have length := mapM_length rows
    simp only [rows, Option.bind_eq_bind, Option.bind_some, Except.toOption] at source
    obtain ⟨rs, same⟩ : ∃ rs, some ({ params := ps.map (abiKind ∘ Prod.snd), results := rs } : HostedAbi) = some binaryAbi := by
      repeat' split at source
      all_goals first | exact ⟨_, source⟩ | cases source
    have eq := congrArg (fun sig : HostedAbi => sig.params.length)
      ((Option.some.inj same).trans signature)
    simp only [symbolicFunctionAbi, List.length_map, Array.length_toList] at eq
    have pSz := congrArg Array.size (parameterEq.symm.trans params)
    simp only [Array.size_map] at pSz
    rw [pSz, ← eq, length, inputs.length, Array.length_toList]

/-- `binary_instance_arity` for a hosted module without constants. -/
theorem binary_entry_arity {slots : List Lean.Name} {heap : HeapRelation}
    {input : SourceInput} {exp : Nat} {binaryAbi : HostedAbi}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (link : EntryLink art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (legal : LegalInput mod entry slots src heap HostedAbiMatches binaryAbi input) :
    input.args.size = sym.symbolicFunction.params.size :=
  binary_instance_arity compiled link.instance binary legal

/-- Transfer closed calls without lazy slots to the binary
model. The simulation premise concerns the initialized hosted machine
before linking. It retains the result relation for the original closure
tables. The compiled case below supplies the correspondence of names.
The target quantifier covers every related start and every binary outcome.

`link` says that the hosted module has no constants, and `noSlots` that the binary has no
slots. `binaryArtifactRefines_of_hosted_warm` is the form with constants and filled slots. -/
theorem binaryArtifactRefines_of_hosted
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (link : EntryLink artifact.artifact entry hosted sym)
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (noSlots : binarySlots artifact.artifact = []) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      ResidentOperations art hosted code ρ rows hosts tgt init) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      let initial := binaryHostedInit art rows blocks init
      ∀ b, instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial b →
        ∃ u, source input u ∧ (ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) ∧
          Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule art.source)))
            (instanceCutIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial)
            (keepHost initial b) u) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source ops simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨rs, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  refine ⟨fun input ok => binaryModel.startExists artifact input ok, ?_, ?_⟩
  · intro input init _ _
    obtain ⟨out, run⟩ := binaryRuns_total tgt art artifact.exportSymbol init
    exact ⟨_, out, run, rfl⟩
  intro input init ok start b behaves
  obtain ⟨out, binary, rfl⟩ := behaves
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rs blocks init
  obtain ⟨raw, run⟩ := (hostedModelIn (.lists CallGuard.strict) hostedServices).total
    tgt hosted sym initial
  obtain ⟨u, behavior, closed, sim⟩ := simulation rs decoded d input init ok
    ⟨world, am, state, args⟩ blocks ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩ raw run
  rcases closed with closed | eq
  case inr =>
    subst u
    exact ⟨_, behavior, binary_refines_initial_fault binary⟩
  rw [← world] at closed
  obtain ⟨safe, noFail, replay⟩ := replay_closed closed sim
  have linked := hostedInstance_binaryRuns (tgt := tgt) (init := init) compiled d
    link artifact.exported layout resolved related
    (args.1.trans (binary_entry_arity compiled link artifact.exported ok)) noSlots
    (ops rs decoded d input init ok ⟨world, am, state, args⟩) run safe noFail binary
  exact ⟨u, behavior, linked_refines_source rfl linked replay⟩

/-- **Closed calls on a warm instance.** `binaryArtifactRefines_of_hosted` for a hosted module with constants and a
binary with slots: the legal inputs may have filled caches, and nothing more is asked of them. The simulation premise
is the same, for the hosted instance started with the caches of the caller.

`SlotPlaces` says where the slots are and the three premises on the globals are the linker's placing;
`compiled_binaryArtifactRefines_of_hosted_warm` has them for every compiled binary. -/
theorem binaryArtifactRefines_of_hosted_warm
    {before : Fir.Wasm.Module}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (link : InstanceLinkAt before artifact.artifact entry hosted sym)
    (layout : Linker.Layout before artifact.artifact.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    let T := Linker.table before art.linked code ρ
    let gs := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) (binarySlots art) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ i v, T.live i → gs[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      InstanceOperationsAt before art hosted code ρ rows hosts tgt init) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      let initial := binaryHostedInit art rows blocks init
      ∀ b, instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial b →
        ∃ u, source input u ∧ (ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) ∧
          Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule art.source)))
            (instanceCutIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial)
            (keepHost initial b) u) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source T gs places globals distinct sep ops simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨rs, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  refine ⟨fun input ok => binaryModel.startExists artifact input ok, ?_, ?_⟩
  · intro input init _ _
    obtain ⟨out, run⟩ := binaryRuns_total tgt art artifact.exportSymbol init
    exact ⟨_, out, run, rfl⟩
  intro input init ok start b behaves
  obtain ⟨out, binary, rfl⟩ := behaves
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rs blocks init
  obtain ⟨raw, run⟩ := (hostedModelIn (.lists CallGuard.strict) hostedServices).total
    tgt hosted sym initial
  obtain ⟨u, behavior, closed, sim⟩ := simulation rs decoded d input init ok
    ⟨world, am, state, args⟩ blocks ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩ raw run
  rcases closed with closed | eq
  case inr =>
    subst u
    exact ⟨_, behavior, binary_refines_initial_fault binary⟩
  rw [← world] at closed
  obtain ⟨safe, noFail, replay⟩ := replay_closed closed sim
  have linked := hostedInstance_binaryRuns_warm (tgt := tgt) (init := init) compiled d
    link artifact.exported layout resolved related
    (args.1.trans (binary_instance_arity compiled link artifact.exported ok))
    places (globals rs decoded d) distinct sep
    (ops rs decoded d input init ok ⟨world, am, state, args⟩) run safe noFail binary
  exact ⟨u, behavior, linked_refines_source rfl linked replay⟩

/-- Transfer the simulation for the *original*, actually compiled hosted
artifact. Host resolution follows from acceptance. The operations may
use the table correspondence between the two spellings. -/
theorem binaryArtifactRefines_of_compiled
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (h.artifact.symbolic = art.source →
      Renaming.Tables art.source (prepare art.source) (Fir.Wasm.Emit.BinaryNames.reference art.source) →
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      ResidentOperations art h.artifact code ρ rows hosts tgt init) →
    (h.artifact.symbolic = art.source →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      let initial := binaryHostedInit art rows blocks init
      ∀ b, instanceRunsIn (.lists CallGuard.strict) hostedServices tgt h.artifact h.exportSymbol initial b →
        ∃ u, source input u ∧ (ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) ∧
          Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule art.source)))
            (instanceCutIn (.lists CallGuard.strict) hostedServices tgt h.artifact h.exportSymbol initial)
            (keepHost initial b) u) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source ops simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨link, same, tables⟩ := EntryLink.compiled compiled h empty
  obtain ⟨_, resolved⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, strict⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolved
  exact binaryArtifactRefines_of_hosted artifact link layout strict (binarySlots_empty empty)
    (ops same tables hosts strict) (simulation same)

open private linkedReportFinish_fits_of_empty_data from FirTalos.Binary.HostedStoreStart

/-- The binary caller's address map, arguments, caches and host roots are
also valid for the compiled hosted entry on the sanitized pages. -/
theorem binaryHostedInit_related
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (same : h.artifact.symbolic = artifact.artifact.source)
    {blocks : ReleasedBlockIndex} {input : SourceInput}
    (d : Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded)
    (start : RelatedStart (BinaryBlocks artifact.artifact blocks) artifact input init) :
    RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input
      (binaryHostedInit artifact.artifact rows blocks init) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨k, setter, heap⟩ := Linker.compiled_frontierSetter compiled d
  obtain ⟨world, am, state, args⟩ := start
  have size := (binaryInitialStore_pages_bounds (init := init) d setter heap.data heap.memory state.heap).2.1
  rw [same]
  exact ⟨world, am, sanitizeStartHeap_stateRel_reuse state
    (linkedReportFinish_fits_of_empty_data heap.data) size, args⟩

/-- Consume the standard hosted refinement at its own legal inputs and
related starts. Only modules with imports require an independent proof
that the source preserves the caller's world or faults with an empty
prefix. No assumption on the binary caller's headers is needed beyond
membership in the binary model. -/
theorem binaryArtifactRefines_of_hostedRefinement
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (h.artifact.symbolic = art.source →
      Renaming.Tables art.source (prepare art.source) (Fir.Wasm.Emit.BinaryNames.reference art.source) →
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      ResidentOperations art h.artifact code ρ rows hosts tgt init) →
    (art.source.imports ≠ #[] → ∀ input, legal artifact.abi input →
      ∀ u, source input u → ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) →
    let T := hostedModelIn (.lists CallGuard.strict) hostedServices
    ArtifactRefines h Eq (ResultRel mod src (T.HeapRel h.artifact))
      (T.ValidCut tgt h.artifact h.exportSymbol)
      (LegalInput mod entry (T.slots h.artifact) src (T.HeapRel h.artifact) T.AbiMatches)
      (RelatedStart (T.HeapRel h.artifact)) source (T.Behaves tgt) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source ops closed T simulation
  apply binaryArtifactRefines_of_compiled artifact h accepted empty layout ops
  intro same rs dec d input init ok _ blocks start initial b run
  have hostedStart := binaryHostedInit_related artifact h same d start
  have checked : Spec.checkModule .bits32 mod = true := accepted.start.1
  have valid : LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input := by
    obtain ⟨_, am, state, _⟩ := hostedStart
    refine ⟨hostedBackend_abi h checked, ok.trace, ok.args, ok.owned, ok.caches, ?_, _, am, state.heap⟩
    unfold FirTalos.HostedSteps.instanceSlots
    rw [same]
    exact ok.entrySlot.imp id binarySlots_declared
  obtain ⟨u, behavior, result⟩ := simulation.allRelatedRefine input initial valid hostedStart
    (keepHost initial b) ⟨b, run, rfl⟩
  refine ⟨u, behavior, ?_, ?_⟩
  · by_cases bare : art.source.imports = #[]
    · have internal := internal_instance (by rw [same, empty]) (by rw [same]; exact bare) run
      rw [← hostedStart.1]
      exact internal.matched (input := initial) result
    · exact closed bare input ok u behavior
  rw [← same]
  exact result

end FirTalos.Linking
