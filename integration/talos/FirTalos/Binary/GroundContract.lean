import FirTalos.Binary.RuntimeHeadroom
import FirTalos.Binary.ClosedOracle
import FirTalos.HostedSimpleGround
import FirTalos.HostedVoidEntry

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.ExecSteps
open FirTalos.Resident.Reuse FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentAllocator (setFrontierName)
open Headroom
open private compiled_code_entry from FirTalos.HostedVoidEntry

/-- End-to-end binary contract for accepted simple ground entries. Runtime
operations use the same installed core evidence in the reporting and room
simulations. The hosted simple-ground proof supplies the source refinement. -/
theorem binaryMeetsContract_simpleGround_core
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {code : Linker.Code} {ρ : Nat → Nat}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (installed : ∀ j l srcImp op q,
      (Linker.table (prepare artifact.artifact.source) artifact.artifact.linked code ρ).code j l q →
      artifact.artifact.source.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec artifact.artifact
        ((Linker.table (prepare artifact.artifact.source) artifact.artifact.linked code ρ).shape j)
        op q) :
    MeetsContract binaryModel artifact src tgt := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨link, same, _⟩ := EntryLink.compiled compiled h empty
  have decls := RuntimeOnly.internal h (by rw [same]; exact runtime)
  have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports
    _ _ _ compiled
  have setter : setFrontierName ∈ artifact.artifact.linked.exports := by
    rw [exports.2.2.1]
    simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
  have noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program,
      (mod.metaOf n).initClass ≠ .simpleGround := by
    have slots : Fir.Wasm.cachedDeclarationNames mod.program = #[] := by
      rw [← hostedArtifact_initializers_eq h.compiled, link.empty]
    simp [slots]
  have refinement :
      ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel artifact.artifact))
        (binaryValidCut tgt artifact.artifact artifact.exportSymbol)
        (LegalInput mod entry (binarySlots artifact.artifact) src
          (binaryHeapRel artifact.artifact) HostedAbiMatches)
        (RelatedStart (binaryHeapRel artifact.artifact))
        (SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry)
        (binaryModel.Behaves tgt) := by
    refine binaryArtifactRefines_of_hostedRefinement artifact h accepted empty layout ?_ ?_ ?_
    · intro same tables hosts resolved rows decoded d input init valid start
      exact residentOperations_of_core d same tables resolved runtime setter
        (compiled_ships compiled) installed
    · intro imports input valid u run
      have out := ClosedSource.outcome decls (accepted_start accepted).2 run
      cases out with
      | returns _ => exact Or.inl rfl
      | diverges => exact Or.inl rfl
      | fault => exact Or.inr rfl
    · exact (decls.arbitrary_oracle (T := hostedModelIn (.lists CallGuard.strict) hostedServices)
        (art := h) (tgt := tgt) (fun oracle admissible =>
          let ⟨d, body, ty, found, code, repr⟩ := compiled_code_entry h accepted
          let nullary : d.params = #[] := by
            cases emptyParams : d.params.isEmpty with
            | true => simpa using emptyParams
            | false =>
              have regular := regular_of_nonempty_params accepted found emptyParams
              rw [ground] at regular
              cases regular
          compiled_meetsContract_of_simpleGround h oracle tgt accepted noGround admissible
            (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim)
            found nullary ground code repr)).1
  refine ⟨refinement,
    runtime_headroom_uncached artifact h accepted empty runtime layout (.inr ground) ?_,
    binaryModel_validCutIsReal artifact src tgt⟩
  intro same tables hosts resolved rows decoded d input init valid start
  exact roomOperations_of_core d same tables resolved runtime setter
    (compiled_ships compiled) installed

end FirTalos.Linking
