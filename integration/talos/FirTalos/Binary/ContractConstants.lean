import FirTalos.Binary.KindsKept
import FirTalos.Binary.RoutedRows
import FirTalos.Binary.BoundConstants
import FirTalos.HostedUnslottedLazy

/-!
# The contract of a compiled binary with constants

The binary and the hosted artifact of one program are linked at the routed prepared module `R`: the hosted module has
its rows (`RoutedLink`), and the linker sees them. With the warm instance (`compiled_binaryArtifactRefines_warm`) and
the warm headroom (`Headroom.compiled_binary_excludes_warm_kept`), the hosted contract with constants gives the
contract of the binary, without the premise that the source has no constants.

All imports of the source are runtime operations here. What stays assumed is named in each theorem: the layout of the
linker over `R` and the floor of the cache helpers for one code and one placing, and the runtime operations on the
related stores (`InstanceOperationsAt`, `RoomOperationsWarmAt`).
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays (FloorLinked valid_declarations compiled_valid)
open FirTalos.Routed (RoutedLink routed_rows)
open Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Symbol (binaryName)
open Headroom

open private hostedCompile_lower_and_route hostedLookupExport_source_fields adapted_export_lookup_source
  from FirTalos.HostedBackend
open private linkedReportFinish_fits_of_empty_data from FirTalos.Binary.HostedStoreStart

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
  {dsc : ResidentPanicReport.Descriptor} {code : Linker.Code} {ρ : Nat → Nat}

/-! ## The link of the two artifacts -/

/-- What compilation gives for the two artifacts of one program, when all imports are runtime operations: the routed
prepared module `R` is the one whose rows the hosted module has, the entry is linked at `R`, and the constants that
the linker keeps have their kinds on both sides. The hosted module is the source with other functions, so it has the
imports, the constants and the closure tables of the source. -/
structure RoutedParts (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry) (R : Fir.Wasm.Module) : Prop where
  link : InstanceLinkAt R artifact.artifact entry h.artifact h.exportSymbol
  same : h.artifact.symbolic.initializers = artifact.artifact.source.initializers
  bare : h.artifact.symbolic.globals = #[]
  constants : ConstantsKept artifact.artifact h.artifact
  runtime : RuntimeOnly h.artifact.symbolic
  tables : ClosureTables.ofModule h.artifact.symbolic = ClosureTables.ofModule artifact.artifact.source

/-- **The link of every compiled binary whose imports are runtime operations.** `routed` names the routed prepared
module; it exists (`RoutedLink.compiled`). -/
theorem RoutedParts.compiled (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (runtime : RuntimeOnly artifact.artifact.source) {R : Fir.Wasm.Module}
    (routed : CachedExport.route (prepare artifact.artifact.source) (entries.map binaryName) = .ok R) :
    RoutedParts artifact h R := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨R', link⟩ := RoutedLink.compiled (entry := entry) compiled h
  cases Except.ok.inj (link.routed.symm.trans routed)
  obtain ⟨_, _, _, _, _, data, _⟩ := routed_rows compiled h.compiled
  obtain ⟨low, lower, route⟩ := hostedCompile_lower_and_route h.compiled
  cases Except.ok.inj ((compileBinaryArtifact_source compiled).symm.trans lower)
  have valid := (compiled_valid compiled).1
  -- The entry is an export of the source, so one of its functions.
  have selected : hostedLookupExport h.artifact entry = some (h.exportSymbol, h.abi) := h.exported
  obtain ⟨idx, found, _⟩ := hostedLookupExport_source_fields selected
  have exported := (adapted_export_lookup_source h.artifact.adaptedFromSource found).choose_spec.1
  have exportsEq : h.artifact.symbolic.exports = artifact.artifact.source.exports := congrArg (·.exports) data
  have defined : entry ∈ artifact.artifact.source.functions.toList.map Function.name :=
    (FirTalos.Renaming.valid_names valid).2.2.2 entry (by rw [exportsEq] at exported; simpa using exported)
  have imports : h.artifact.symbolic.imports = artifact.artifact.source.imports := congrArg (·.imports) data
  refine ⟨.of_route link.routed link.rows link.selected link.row defined, link.same, link.bare,
    .of_runtime_route compiled runtime route, ?_, ?_⟩
  · unfold RuntimeOnly
    rw [imports]
    exact runtime
  · unfold ClosureTables.ofModule
    rw [congrArg (·.closureDispatch) data, congrArg (·.closureDescriptors) data]

/-- A legal input of the binary is a legal input of the hosted artifact. The hosted instance has a slot for every
constant of the source, and the binary only for those that the linker keeps, so the condition on the entry gets
weaker. -/
theorem RoutedParts.legal {artifact : CompiledArtifact typedBinaryBackend mod.program entries entry}
    {h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry} {R : Fir.Wasm.Module}
    (parts : RoutedParts artifact h R) (accepted : Accepted mod entry)
    {input : SourceInput}
    (ok : LegalInput mod entry (binarySlots artifact.artifact) src (binaryHeapRel artifact.artifact)
      HostedAbiMatches artifact.abi input)
    {init : TargetInit}
    (start : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input init) :
    LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨_, am, state, _⟩ := start
  refine ⟨hostedBackend_abi h (accepted_start accepted).1, ok.trace, ok.args, ok.owned, ok.caches, ?_, _, am,
    state.heap⟩
  refine ok.entrySlot.imp id fun slot => ?_
  have declared := binarySlots_declared slot
  unfold FirTalos.HostedSteps.instanceSlots
  rw [valid_declarations (compiled_valid compiled).1] at declared
  rw [valid_declarations (FirTalos.Correctness.adapt_source_valid h.artifact.adaptedFromSource), parts.same]
  exact declared

/-- The start of the binary caller is a start of the hosted entry on the sanitized pages. This is
`binaryHostedInit_related` for a hosted module that is not the source but has its closure tables. -/
theorem RoutedParts.start {artifact : CompiledArtifact typedBinaryBackend mod.program entries entry}
    {h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry} {R : Fir.Wasm.Module}
    (parts : RoutedParts artifact h R)
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {input : SourceInput} {init : TargetInit}
    (d : Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded)
    (start : RelatedStart (BinaryBlocks artifact.artifact blocks) artifact input init) :
    RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input
      (binaryHostedInit artifact.artifact rows blocks init) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨k, setter, heap⟩ := Linker.compiled_frontierSetter compiled d
  obtain ⟨world, am, state, args⟩ := start
  have size := (binaryInitialStore_pages_bounds (init := init) d setter heap.data heap.memory state.heap).2.1
  rw [parts.tables]
  exact ⟨world, am, sanitizeStartHeap_stateRel_reuse state
    (linkedReportFinish_fits_of_empty_data heap.data) size, args⟩

/-! ## Refinement -/

/-- The hosted contract with constants, for every oracle: no declaration of the program is external, so the oracle is
never asked. The entry is not a ground constant, and no cached constant is (`noGround`). -/
theorem hosted_contract_runtime
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (runtime : RuntimeOnly h.artifact.symbolic)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (notGround : (mod.metaOf entry).initClass ≠ .simpleGround) :
    MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices) h src tgt := by
  have decls := RuntimeOnly.internal h runtime
  apply decls.arbitrary_oracle
  intro oracle admissible
  exact compiled_meetsContract_of_all_nonGround h oracle tgt accepted request noGround notGround admissible
    (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim)

/-- **Closed calls of every compiled binary with constants refine the source**, when all imports are runtime
operations. The simulation is that of the hosted artifact with constants, on the instance started with the caches of
the caller; the start of the globals is `compiled_hosted_globals`. Left as premises: the layout over the routed
module `R`, the floor of the cache helpers, and the operations of the warm instance. -/
theorem binaryArtifactRefines_constants
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (runtime : RuntimeOnly artifact.artifact.source)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (notGround : (mod.metaOf entry).initClass ≠ .simpleGround)
    {R : Fir.Wasm.Module}
    (routed : CachedExport.route (prepare artifact.artifact.source) (entries.map binaryName) = .ok R)
    (layout : Linker.Layout R artifact.artifact.linked code ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc code ρ) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      InstanceOperationsAt R art h.artifact code ρ rows hosts tgt init) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source ops
  have parts := RoutedParts.compiled artifact h runtime routed
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  have contract := (hosted_contract_runtime (src := src) (tgt := tgt) h accepted request parts.runtime noGround
    notGround).1
  refine compiled_binaryArtifactRefines_warm artifact parts.link layout linked parts.same parts.bare parts.constants
    resolved (ops hosts resolved) ?_
  intro rs dec d input init ok _ blocks start initial b run
  have hostedStart := parts.start d start
  have valid := parts.legal accepted ok hostedStart
  obtain ⟨u, behavior, result⟩ := contract.allRelatedRefine input initial valid hostedStart
    (keepHost initial b) ⟨b, run, rfl⟩
  refine ⟨u, behavior, closed_of_runtime h accepted parts.runtime behavior, ?_⟩
  rw [← parts.tables]
  exact result

/-! ## Exhaustion -/

/-- **A compiled binary with constants does not exhaust within its headroom**, when all imports are runtime
operations. This is `runtime_headroom_uncached` without the premise that the source has no constants: the bound on
the run of the hosted instance is `entry_bounded_runtime`, and the instance starts without a failure
(`instance_start_clear`). Left as premises: the layout over the routed module `R`, the floor of the cache helpers,
and the operations with room. -/
theorem runtime_headroom_constants
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (runtime : RuntimeOnly artifact.artifact.source)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    {R : Fir.Wasm.Module}
    (routed : CachedExport.route (prepare artifact.artifact.source) (entries.map binaryName) = .ok R)
    (layout : Linker.Layout R artifact.artifact.linked code ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc code ρ) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      RoomOperationsWarmAt R art h.artifact code ρ rows hosts init) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art tgt mod entry) (binaryModel.Behaves tgt) := by
  intro art legal starts ops input init valid start room tr w ev behavior
  obtain ⟨out, run, matchOut⟩ := behavior
  cases out <;> cases matchOut
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  have parts := RoutedParts.compiled artifact h runtime routed
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  have operations := ops hosts resolved rows decoded d input init valid start
  have requested := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨live, target, localFn, offset, f, row, params, _⟩ :=
    requested_instance (code := code) (ρ := ρ) compiled d requested parts.link artifact.exported
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rows blocks init
  have startH := parts.start (blocks := blocks) (input := input) (init := init) d
    ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
  have validH := parts.legal accepted valid startH
  have count : init.args.size = f.numParams :=
    args.1.trans ((binary_instance_arity compiled parts.link artifact.exported valid).trans params.symm)
  obtain ⟨bound, _, oracle, host, _, small⟩ := room
  have body := entry_bounded_runtime (init := initial) (tgt := tgt) h accepted noGround request validH startH
    resolved row count bound host.admissible small parts.runtime
  have ready := instance_start_clear h accepted validH startH (hostedServices.externals tgt)
  have realRow := offset.symm ▸ row
  have outer := hostedCall_bounded (hosted := h.artifact) resolved localFn realRow count
    (growing_of_runtime h.artifact.adaptedFromSource resolved parts.runtime) body
  exact compiled_binary_excludes_warm_kept (init := init) (tgt := tgt) compiled d parts.link layout linked parts.same
    parts.bare parts.constants resolved related localFn realRow count ready operations live outer
    (target.symm ▸ run) tr w ev rfl

/-! ## The contract -/

/-- **The contract of every compiled binary with constants, over the operations.** All imports of the source are
runtime operations, the entry is not a ground constant, and no cached constant is (`noGround`). Left as premises:
the layout over the routed module `R`, the floor of the cache helpers, and the two families of operations. -/
theorem binaryMeetsContract_constants_of_operations
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (runtime : RuntimeOnly artifact.artifact.source)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (notGround : (mod.metaOf entry).initClass ≠ .simpleGround)
    {R : Fir.Wasm.Module}
    (routed : CachedExport.route (prepare artifact.artifact.source) (entries.map binaryName) = .ok R)
    (layout : Linker.Layout R artifact.artifact.linked code ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc code ρ)
    (instance_ : ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded → ∀ init,
      InstanceOperationsAt R artifact.artifact h.artifact code ρ rows hosts tgt init)
    (room : ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded → ∀ init,
      RoomOperationsWarmAt R artifact.artifact h.artifact code ρ rows hosts init) :
    MeetsContract binaryModel artifact src tgt :=
  ⟨binaryArtifactRefines_constants artifact h accepted request runtime noGround notGround routed layout linked
      (fun hosts resolved rows decoded d _ init _ _ => instance_ hosts resolved rows decoded d init),
    runtime_headroom_constants artifact h accepted request runtime noGround routed layout linked
      (fun hosts resolved rows decoded d _ init _ _ => room hosts resolved rows decoded d init),
    binaryModel_validCutIsReal artifact src tgt⟩

end FirTalos.Linking
