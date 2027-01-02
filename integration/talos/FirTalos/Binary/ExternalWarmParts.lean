module

public import FirTalos.Binary.KindsKept
public import FirTalos.Binary.RoutedRows
public import FirTalos.Binary.BoundConstants
public import FirTalos.HostedUnslottedLazy
import all FirTalos.Binary.HostedStoreStart
import all FirTalos.HostedBackend

/-!
# Shared facts for a routed binary and hosted instance

The two artifacts may differ in their function rows. They have the same
imports and closure tables, and the hosted module has a slot for every
source constant. The proof is independent of the runtime import family.
-/

@[expose] public section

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

open private hostedLookupExport_source_fields adapted_export_lookup_source
  from FirTalos.HostedBackend
open private linkedReportFinish_fits_of_empty_data from FirTalos.Binary.HostedStoreStart

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
  {dsc : ResidentPanicReport.Descriptor} {code : Linker.Code} {ρ : Nat → Nat}

/-- Evidence for forwarding a caller's input to the warm hosted instance. -/
structure MixedParts (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry) (R : Fir.Wasm.Module) : Prop where
  link : InstanceLinkAt R artifact.artifact entry h.artifact h.exportSymbol
  same : h.artifact.symbolic.initializers = artifact.artifact.source.initializers
  bare : h.artifact.symbolic.globals = #[]
  constants : ConstantsKept artifact.artifact h.artifact
  imports : h.artifact.symbolic.imports = artifact.artifact.source.imports
  tables : ClosureTables.ofModule h.artifact.symbolic = ClosureTables.ofModule artifact.artifact.source

/-- The route determines the selected row and data tables. The caller
provides the result-kind agreement for the constants kept by the linker. -/
theorem MixedParts.of_link (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    {R : Fir.Wasm.Module} (link : RoutedLink artifact.artifact entries entry h.artifact h.exportSymbol R)
    (constants : ConstantsKept artifact.artifact h.artifact) :
    MixedParts artifact h R := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨_, _, _, _, _, data, _⟩ := routed_rows compiled h.compiled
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
    constants, imports, ?_⟩
  · unfold ClosureTables.ofModule
    rw [congrArg (·.closureDispatch) data, congrArg (·.closureDescriptors) data,
      congrArg (·.runtimeOperations) data]

/-- A legal input of the binary is a legal input of the hosted artifact. The hosted instance has a slot for every
constant of the source, and the binary only for those that the linker keeps, so the condition on the entry gets
weaker. -/
theorem MixedParts.legal {artifact : CompiledArtifact typedBinaryBackend mod.program entries entry}
    {h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry} {R : Fir.Wasm.Module}
    (parts : MixedParts artifact h R) (accepted : Accepted mod entry)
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
theorem MixedParts.start {artifact : CompiledArtifact typedBinaryBackend mod.program entries entry}
    {h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry} {R : Fir.Wasm.Module}
    (parts : MixedParts artifact h R)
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

end FirTalos.Linking
