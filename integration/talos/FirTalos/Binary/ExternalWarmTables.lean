module

public import FirTalos.Binary.RoutedRows
public import FirTalos.Binary.SlotsKept
public import FirTalos.Binary.BinaryNamesTyping
public import FirTalos.Binary.BinaryNamesHosts
import all FirTalos.HostedBackend

/-!
# Prepared linker tables for the routed hosted module

Routing may append private evaluator rows, so the two function-name arrays need
not agree. The names already declared by the lowered source do agree under the
two binary-reference functions, which is enough for imports, initializer slots,
and closure targets.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact compileBinaryArtifact_source)
open FirTalos.Renaming
open Fir.Wasm.Emit.BinaryNames (prepare reference)

open private hostedCompile_lower_and_route from FirTalos.HostedBackend

private theorem routed_image {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (h : FirTalos.hostedBackend.compile program entries = .ok hosted) :
    FirTalos.ExportRoutingRefinement.Image art.source hosted.symbolic
      (FirTalos.ExportRoutingRefinement.plan art.source entries) := by
  obtain ⟨source, lower, routed⟩ := hostedCompile_lower_and_route h
  cases Except.ok.inj ((compileBinaryArtifact_source compiled).symm.trans lower)
  exact (FirTalos.ExportRoutingRefinement.route_image
    (Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success lower) routed).1

private theorem routed_reference_agrees {program : Fir.LeanIR.ImpureProgram}
    {entries : Array Name} {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (h : FirTalos.hostedBackend.compile program entries = .ok hosted) :
    ∀ n ∈ externals art.source ++ defined art.source,
      reference hosted.symbolic n = reference art.source n := by
  have image := routed_image compiled h
  obtain ⟨_, _, sourceLowered⟩ := FirTalos.Routed.compiled_inv compiled
  have valid := sourceLowered.valid
  have hostedValid := FirTalos.Correctness.adapt_source_valid hosted.adaptedFromSource
  have importsSame : hosted.symbolic.imports = art.source.imports :=
    congrArg (·.imports) image.data
  intro n member
  rcases List.mem_append.mp member with external | definition
  · have hostedExternal : n ∈ externals hosted.symbolic := by
      simpa [Renaming.externals, importsSame] using external
    rw [reference_external hostedValid n hostedExternal,
      reference_external valid n external]
  · obtain ⟨f, fMem, fName⟩ := List.mem_map.mp definition
    obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp fMem)
    have hostedLt : i < hosted.symbolic.functions.size :=
      Nat.lt_of_lt_of_le lt image.stable.size
    have sourceName : art.source.functions[i]!.name = n := by
      rw [FirTalos.ExportRoutingRefinement.atBang lt]
      exact fName
    have hostedName : hosted.symbolic.functions[i]!.name = n :=
      (image.stable.names i lt).trans sourceName
    have hostedNameAt : hosted.symbolic.functions[i].name = n := by
      rw [← FirTalos.ExportRoutingRefinement.atBang hostedLt]
      exact hostedName
    have hostedDefinition : n ∈ defined hosted.symbolic := by
      unfold defined
      exact List.mem_map.mpr ⟨hosted.symbolic.functions[i],
        Array.mem_toList_iff.mpr (Array.getElem_mem hostedLt), hostedNameAt⟩
    rw [reference_defined hostedDefinition, reference_defined definition]

private theorem source_initializer_member {m : Fir.Wasm.Module}
    (valid : Fir.Wasm.validateModule m = .ok ()) {n : Name} (member : n ∈ m.initializers) :
    n ∈ externals m ++ defined m := by
  obtain ⟨_, signature⟩ := FirTalos.Renaming.initializers_known valid n
    (Array.mem_toList_iff.mpr member)
  exact declared_of_signature signature

/-- Routing an accepted hosted artifact preserves the exact prepared tables
needed by partial-application dispatch, even when it adds evaluator functions. -/
theorem routed_tables {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (h : FirTalos.hostedBackend.compile program entries = .ok hosted) :
    Renaming.Tables hosted.symbolic (prepare hosted.symbolic) (reference hosted.symbolic) ∧
      (∀ n ∈ art.source.closureDispatch,
        reference hosted.symbolic n = reference art.source n) := by
  have image := routed_image compiled h
  obtain ⟨_, sourceSeparate, sourceLowered⟩ := FirTalos.Routed.compiled_inv compiled
  have validSource : Fir.Wasm.validateModule art.source = .ok () := sourceLowered.valid
  have validHosted := FirTalos.Correctness.adapt_source_valid hosted.adaptedFromSource
  have importsSame : hosted.symbolic.imports = art.source.imports := by
    exact congrArg (·.imports) image.data
  have initializersSame : hosted.symbolic.initializers = art.source.initializers := by
    exact congrArg (·.initializers) image.data
  have dispatchSame : hosted.symbolic.closureDispatch = art.source.closureDispatch := by
    exact congrArg (·.closureDispatch) image.data
  have descriptorsSame : hosted.symbolic.closureDescriptors = art.source.closureDescriptors := by
    exact congrArg (·.closureDescriptors) image.data
  have refs := routed_reference_agrees compiled h
  have sourceKnown := sourceLowered.known
  have dispatchRefs : ∀ n ∈ hosted.symbolic.closureDispatch,
      reference hosted.symbolic n = reference art.source n := by
    intro n member
    rw [dispatchSame] at member
    exact refs n (sourceKnown.dispatch n (Array.mem_toList_iff.mpr member))
  have sourceDispatchRefs : ∀ n ∈ art.source.closureDispatch,
      reference hosted.symbolic n = reference art.source n := by
    intro n member
    exact refs n (sourceKnown.dispatch n (Array.mem_toList_iff.mpr member))
  have mappedDispatchNodup :
      (hosted.symbolic.closureDispatch.toList.map (reference hosted.symbolic)).Nodup := by
    rw [dispatchSame]
    have mapEq :
        art.source.closureDispatch.toList.map (reference hosted.symbolic) =
          art.source.closureDispatch.toList.map (reference art.source) :=
      List.map_congr_left fun n member =>
        refs n (sourceKnown.dispatch n member)
    rw [mapEq]
    exact sourceSeparate.dispatch
  have sourceInitializersNodup : art.source.initializers.toList.Nodup :=
    FirTalos.Binary.HelperStays.valid_initializers validSource
  have initializersKnown : ∀ n ∈ art.source.initializers.toList,
      n ∈ externals art.source ++ defined art.source := by
    intro n member
    exact source_initializer_member validSource (Array.mem_toList_iff.mp member)
  have mappedInitializersNodup :
      (hosted.symbolic.initializers.toList.map (reference hosted.symbolic)).Nodup := by
    rw [initializersSame]
    have mapEq :
        art.source.initializers.toList.map (reference hosted.symbolic) =
          art.source.initializers.toList.map (reference art.source) :=
      List.map_congr_left fun n member => refs n (initializersKnown n member)
    rw [mapEq]
    exact Renaming.nodup_map sourceInitializersNodup (fun a ha b hb eq =>
      sourceSeparate.toApart.inj (initializersKnown a ha) (initializersKnown b hb) eq)
  refine ⟨?_, sourceDispatchRefs⟩
  constructor
  · intro k
    rw [Renaming.prepare_eq, Renaming.renMod_eq]
    simp only [Array.getElem?_map, Option.map_map]
    cases at_ : hosted.symbolic.imports[k]? with
    | none => rfl
    | some imp => exact congrArg some (Renaming.renImport_key imp)
  · intro k
    rw [Renaming.prepare_eq, Renaming.renMod_eq]
    simp only [Array.getElem?_map, Option.map_map]
    cases at_ : hosted.symbolic.imports[k]? with
    | none => rfl
    | some imp => exact congrArg some (Renaming.renImport_wire _ imp).2.1
  · intro n member
    have preparedDispatch : (prepare hosted.symbolic).closureDispatch =
        hosted.symbolic.closureDispatch.map (reference hosted.symbolic) := by
      apply Array.toList_inj.mp
      simpa only [Array.toList_map] using BinaryNames.prepare_closureDispatch hosted.symbolic
    rw [preparedDispatch]
    exact Renaming.targetId_ren mappedDispatchNodup member
  · simp only [Renaming.prepare_eq, Renaming.renMod_eq]
  · intro n member
    have preparedInitializers :
        (prepare hosted.symbolic).initializers =
          hosted.symbolic.initializers.map (reference hosted.symbolic) := by
      apply Array.toList_inj.mp
      simpa only [Array.toList_map] using
        FirTalos.Binary.HelperStays.prepare_initializers hosted.symbolic
    rw [preparedInitializers]
    exact Renaming.resolve_ren mappedInitializersNodup member

end FirTalos.Linking
