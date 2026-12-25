import FirTalos.Binary.HostedEntryRuns
import FirTalos.HostedExternalServiceBridge

/-!
# Resident runs at a requested export

Use the actual hosted export lookup, initialized instance and service.
The module before linking has binary names. With no lazy declarations
the host has no global slots, and the existing caller caches pass through.
-/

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

open private lowerWithTailCalls_empty_storage from FirTalos.Binary.BinaryScalarContract
open private hostedLookupExport_source_fields adapted_export_lookup_source from FirTalos.HostedBackend

private theorem no_slots (compiled : compileBinaryArtifact program entries = .ok art)
    (prepared : hosted.symbolic = Fir.Wasm.Emit.BinaryNames.prepare art.source)
    (empty : art.source.initializers = #[]) :
    hosted.symbolic.initializers = #[] ∧
    (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals = [] := by
  obtain ⟨_, globals, _, _, _, _, inits, _⟩ :=
    Binary.BinaryPureBridge.prepare_preserves_metadata art.source
  rw [← prepared] at globals inits
  have bare := globals.trans (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source compiled)).2.1
  refine ⟨inits empty, ?_⟩
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
  rw [layout]
  simp [Wasm.Module.initialStore, globalDecls, bare, Fir.Wasm.Module.cacheGlobalKinds, inits empty]

/-- Reconcile the physical index, the hosted definition index and the
decoded export directly from the two successful lookups. -/
theorem requested_entry {exp : Nat} {binaryAbi : HostedAbi}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (member : entry ∈ entries)
    (selected : hostedLookupExport hosted (Fir.Wasm.Symbol.binaryName entry) = some (sym, abi))
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi)) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table hosted.symbolic art.linked code ρ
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
  obtain ⟨idx, found, atF, physical, source, name⟩ := hostedLookupExport_source_fields selected
  obtain ⟨j, _, _, index⟩ := adapted_export_lookup_source hosted.adaptedFromSource found
  have count : m.imports.length = hosted.symbolic.imports.size :=
    adapt_preserves_import_count hosted.adaptedFromSource
  have off : sym.functionIndex - hosted.symbolic.imports.size = sym.sourceIndex := by
    rw [physical, source, ← count]
  have mem := Array.mem_of_getElem? atG
  have same := named.trans name.symm
  obtain ⟨f, atRow, adapted⟩ := (Linker.rows hosted.adaptedFromSource).row _ _ atF
  obtain ⟨params, _, results⟩ := function_preserves_signature adapted
  refine ⟨⟨_, off.symm ▸ atF, g, mem, same⟩, ?_, ?_, by rw [count]; exact off, f, atRow, ?_, ?_⟩
  · obtain ⟨k, find, atK, _⟩ := Linker.find_name d.valid mem
    have eq : k = exp := by
      have hk := (Array.getElem?_eq_some_iff.mp atK)
      have hi := (Array.getElem?_eq_some_iff.mp atG)
      have nd := validateModule_functionsNodup d.valid
      apply (List.Nodup.getElem_inj_iff nd (i := k) (j := exp)).mp
      all_goals simp [hk.1, hi.1, hk.2, hi.2]
    simp [T, Linker.table, off, atF, ← same, find, eq]
  · rw [List.getElem?_eq_none_iff, count, physical, index]
    omega
  · simp [Function.numParams, params]
  · simp [results]

/-- The runtime operations still to be implemented on the related
stores. They use the same report area, heap frontier and host tables. -/
def ResidentOperations (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) : Prop :=
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table hosted.symbolic art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := fun g => HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
    ∀ g, Linker.HeapStart art.linked g →
      Reading (R g) HostedExhausted start g →
      Writing (R g) HostedExhausted start g →
      Allocating n (R g) (shows (observer n init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n hosts.env (R g) (shows (observer n init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) l q


/-- Link an actual closed, non-void instance run. The two artifacts use
the same lowered code after name preparation. The physical export index,
function row, global separation, cache projection, and the two trap
policies no longer appear among the linker obligations.

The comparison uses the initial world. The source simulation below
justifies this choice for closed outcomes. -/
theorem hostedInstance_binaryRuns {exp : Nat} {binaryAbi : HostedAbi}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {hosts : FirTalos.Concrete.ResolvedHosts} {raw out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (prepared : hosted.symbolic = Fir.Wasm.Emit.BinaryNames.prepare art.source)
    (empty : art.source.initializers = #[])
    (selected : hostedLookupExport hosted (Fir.Wasm.Symbol.binaryName entry) = some (sym, abi))
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (layout : Linker.Layout hosted.symbolic art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (args : init.args.size = sym.symbolicFunction.params.size)
    (nonvoid : 0 < sym.symbolicFunction.results.size) :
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
  obtain ⟨kept, target, localFn, offset, f, row, params, results⟩ :=
    requested_entry (code := code) (ρ := ρ) compiled d requested selected binary
  obtain ⟨bare, slots⟩ := no_slots compiled prepared empty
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
  have lifted := hostedEntry_binaryRuns (hosted := hosted) (init := init)
    (tgt := tgt) (out := out) (externals := hostedServices.externals tgt)
    (cache := readInstance hosted input) (observe := hostedServices.observe tgt)
    (c := c) compiled d layout resolved unsafeTrapFallback_goesWrong related localFn
    (offset.symm ▸ row) (args.trans params.symm) (results.symm ▸ nonvoid)
  have compare := lifted kept (by simp [slots]) (by simp [slots]) (by simp [slots])
    ops (fun _ _ _ _ _ _ => by rw [readInstance_empty bare]; rfl)
    replay clean (target.symm ▸ exec)
  rw [target] at compare
  exact compare

variable {mod : Fir.LeanIR.Spec.Module} {src : Fir.LeanIR.Spec.ExternalOracle .bits32}

/-- Closed, safe source calls cannot refuse or update the caller's world. -/
def ClosedOutcome (initial : Nat) : SourceBehavior → Prop
  | .terminates _ w _ | .silentDiverges _ w => w = initial
  | .reacts _ => True
  | _ => False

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
theorem binary_entry_arity {slots : List Lean.Name} {heap : HeapRelation}
    {input : SourceInput} {exp : Nat} {binaryAbi : HostedAbi}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (prepared : hosted.symbolic = Fir.Wasm.Emit.BinaryNames.prepare art.source)
    (selected : hostedLookupExport hosted (Fir.Wasm.Symbol.binaryName entry) = some (sym, abi))
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (legal : LegalInput mod entry slots src heap HostedAbiMatches binaryAbi input) :
    input.args.size = sym.symbolicFunction.params.size := by
  have compiledBytes : compileBinary mod.program entries = .ok art.bytes :=
    compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩
  have requested := Binary.CompiledAbi.requested_of_resolved compiledBytes binary
  obtain ⟨_, _, atF, _, _, name⟩ := hostedLookupExport_source_fields selected
  rw [prepared] at atF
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
    rw [params, ← eq, length, inputs.length, Array.length_toList]

/-- Transfer closed, non-void calls without lazy slots to the binary
model. The simulation premise concerns the initialized hosted machine
before linking. It retains the result relation for the original closure
tables, so renaming and the hosted simulation must be justified there.
The target quantifier covers every related start and every binary outcome. -/
theorem binaryArtifactRefines_of_hosted
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (prepared : hosted.symbolic = Fir.Wasm.Emit.BinaryNames.prepare artifact.artifact.source)
    (empty : artifact.artifact.source.initializers = #[])
    (selected : hostedLookupExport hosted (Fir.Wasm.Symbol.binaryName entry) = some (sym, abi))
    (layout : Linker.Layout hosted.symbolic artifact.artifact.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (nonvoid : 0 < sym.symbolicFunction.results.size) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      ResidentOperations art hosted code ρ rows hosts tgt init) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks am,
      BinaryBlocks art blocks input.rt.heap init.state.mem am →
      let initial := binaryHostedInit art rows blocks init
      ∀ b, instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial b →
        ∃ u, source input u ∧ ClosedOutcome input.rt.world u ∧
          Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule art.source)))
            (instanceCutIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial)
            (keepHost initial b) u) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source ops simulation
  have compiled : compileBinaryArtifact mod.program entries = .ok art := by
    have ok := artifact.compiled
    unfold typedBinaryBackend binaryBackend at ok
    dsimp only at ok
    cases made : compileBinaryArtifact mod.program entries with
    | error e => simp [made, Bind.bind, Except.bind] at ok
    | ok a =>
      simp only [made, Bind.bind, Except.bind] at ok
      split at ok
      · cases ok; rfl
      · simp [throw, throwThe, MonadExceptOf.throw] at ok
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
    ⟨world, am, state, args⟩ blocks am related raw run
  rw [← world] at closed
  obtain ⟨safe, noFail, replay⟩ := replay_closed closed sim
  have linked := hostedInstance_binaryRuns (tgt := tgt) (init := init) compiled d
    prepared empty selected artifact.exported layout resolved related
    (args.1.trans (binary_entry_arity compiled prepared selected artifact.exported ok)) nonvoid
    (ops rs decoded d input init ok ⟨world, am, state, args⟩) run safe noFail binary
  exact ⟨u, behavior, linked_refines_source rfl linked replay⟩

end FirTalos.Linking
