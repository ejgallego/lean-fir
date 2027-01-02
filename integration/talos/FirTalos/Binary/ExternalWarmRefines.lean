module

public import FirTalos.Binary.ExternalWarmParts
public import FirTalos.Binary.ExternalWarmRuns
public import FirTalos.Binary.KindsKept
public import FirTalos.Binary.SlotsWarm

/-!
# Warm refinement with pinned external operations

Transfer refinement from a compiled hosted artifact to a compiled binary
over the routed prepared module. The operation contract is tied to the
warm binary instance and its actual hosted imports.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays (FloorLinked)
open Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Symbol (binaryName)
open Headroom

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
  {dsc : ResidentPanicReport.Descriptor} {code : Linker.Code} {ρ : Nat → Nat}

/-- **The refinement clause from one transfer.** `parts` supplies the mixed link and the legal start of the hosted
instance. `transfer` compares each replayable hosted run with the binary from that start. -/
theorem binaryArtifactRefines_mixed_of_transfer {calls : CallGuard}
    (fault : TargetInit → Prop)
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    {R : Fir.Wasm.Module}
    (parts : MixedParts artifact h R) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      init.args.size = h.exportSymbol.symbolicFunction.params.size → ∀ raw out,
      instanceRunsIn (.lists calls) hostedServices tgt h.artifact h.exportSymbol
        (binaryHostedInit art rows blocks init) raw →
      Replayable raw (fault (binaryHostedInit art rows blocks init)) →
      binaryRuns tgt art artifact.exportSymbol init out →
      Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked))
        (binaryValidCut tgt art artifact.exportSymbol init) out (atWorld init.world raw)) →
    (∀ input initial, legal artifact.abi input → LegalInput mod entry (instanceSlots h.artifact) src
        (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input →
      RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial →
      ∀ b, instanceRunsIn (.lists calls) hostedServices tgt h.artifact h.exportSymbol initial b →
      ∀ u, source input u → TransferableWithFault input.rt.world b u (fault initial)) →
    let T := hostedModelIn (.lists calls) hostedServices
    ArtifactRefines h Eq (ResultRel mod src (T.HeapRel h.artifact))
      (T.ValidCut tgt h.artifact h.exportSymbol)
      (LegalInput mod entry (T.slots h.artifact) src (T.HeapRel h.artifact) T.AbiMatches)
      (RelatedStart (T.HeapRel h.artifact)) source (T.Behaves tgt) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source transfer closed T simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  exact binaryArtifactRefines_of_transfer fault artifact
    (fun ok => binary_instance_arity compiled parts.link artifact.exported ok) transfer
    (by
      intro rows' decoded' d' input init ok start blocks blockStart initial b run
      have hostedStart : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial :=
        parts.start d' blockStart
      have hostedLegal : LegalInput mod entry (instanceSlots h.artifact) src
          (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input :=
        parts.legal accepted ok hostedStart
      obtain ⟨u, behavior, result⟩ := simulation.allRelatedRefine input initial hostedLegal hostedStart
        (keepHost initial b) ⟨b, run, rfl⟩
      have refined : Behavior.Refines Eq (ResultRel mod src
          (MemRel true (ClosureTables.ofModule art.source)))
          (instanceCutIn (.lists calls) hostedServices tgt h.artifact h.exportSymbol initial)
          (keepHost initial b) u := by
        rw [← parts.tables]
        exact result
      exact ⟨u, behavior, closed input initial ok hostedLegal hostedStart b run u behavior, refined⟩)

/-- **Constants in a warm binary transfer to the hosted artifact through
pinned operations at the routed module.** `parts` supplies the mixed link,
the initializer layout, the constant layout, and matching closure tables.
The caller supplies the pinned operation family and the hosted refinement.
The source may fail where the hosted instance is exhausted (`Transferable`).
-/
theorem binaryArtifactRefines_constants_transferable
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    {R : Fir.Wasm.Module}
    (parts : MixedParts artifact h R)
    (layout : Linker.Layout R artifact.artifact.linked code ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc code ρ) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      PinnedInstanceOperationsAt R art h.artifact code ρ rows hosts tgt init (binarySlots art)) →
    (∀ input initial, legal artifact.abi input → LegalInput mod entry (instanceSlots h.artifact) src
        (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input →
      RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial →
      ∀ b, instanceRunsIn (.lists CallGuard.strict) hostedServices tgt h.artifact h.exportSymbol initial b →
      ∀ u, source input u → Transferable input.rt.world b u) →
    let T := hostedModelIn (.lists CallGuard.strict) hostedServices
    ArtifactRefines h Eq (ResultRel mod src (T.HeapRel h.artifact))
      (T.ValidCut tgt h.artifact h.exportSymbol)
      (LegalInput mod entry (T.slots h.artifact) src (T.HeapRel h.artifact) T.AbiMatches)
      (RelatedStart (T.HeapRel h.artifact)) source (T.Behaves tgt) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source ops closed T simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  let places := compiled_hostedPlaces compiled linked R parts.same
  obtain ⟨distinct, sep⟩ := compiled_hosted_apart compiled d linked parts.same parts.bare R
  refine binaryArtifactRefines_mixed_of_transfer (fun _ => False) artifact h accepted parts ?_
    (fun input initial ok legal start b run u behavior => .inl (closed input initial ok legal start b run u behavior))
    simulation
  intro rows decoded d input init ok start blocks ⟨_, _, state, _⟩ args raw out run can binary
  obtain ⟨safe, noFail⟩ := can.resolve_right id
  exact pinned_hostedInstance_binaryRuns_warm (tgt := tgt) (init := init) compiled d
    parts.link artifact.exported layout resolved state.heap args places
    (compiled_hosted_globals compiled d linked parts.same parts.bare parts.constants R) distinct sep
    (ops hosts resolved rows decoded d input init ok start) run safe noFail binary

/-- `binaryArtifactRefines_constants_transferable` for a source whose calls always succeed. -/
theorem binaryArtifactRefines_constants_pinned
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    {R : Fir.Wasm.Module}
    (parts : MixedParts artifact h R)
    (layout : Linker.Layout R artifact.artifact.linked code ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc code ρ) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      PinnedInstanceOperationsAt R art h.artifact code ρ rows hosts tgt init (binarySlots art)) →
    (∀ input, legal artifact.abi input →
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
  exact binaryArtifactRefines_constants_transferable artifact h accepted parts layout linked ops
    (fun input _ ok _ _ _ _ u run => (closed input ok u run).imp_right .inl) simulation

end FirTalos.Linking
