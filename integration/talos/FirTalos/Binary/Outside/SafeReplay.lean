import FirTalos.Binary.Outside.QuietRun

/-!
# Binary refinement needs comparison only on safe source runs

A fault in the strict auxiliary run gives an empty public prefix in
the original run. Otherwise the linker can use the watched simulation.
The result relation and the hosted instance cut remain unchanged.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport

open FirTalos.Binary.HelperStays (valid_declarations compiled_valid)
open Headroom
open private replay_closed from FirTalos.Binary.HostedInstanceRuns
open private replay_exhausted replay_wrong from FirTalos.Binary.ExternalWarmRuns

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
open Joint SourceFailure FirTalos.Binary.ExternalOracleBridge

/-- It suffices to simulate the hosted starts coming from a decoded
binary. The binary run itself witnesses every resource cut. -/
theorem binaryArtifactRefines_screened {calls : CallGuard}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    {scope : Name → Prop} (listed : Listed scope mod entry)
    (privateCalls : ∀ oracle input, Selected scope mod (Spec.stickyRcPolicy .bits32) oracle entry input →
      PrivateRun mod (Spec.stickyRcPolicy .bits32) oracle entry input)
    {R : Fir.Wasm.Module}
    (parts : MixedParts artifact h R) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input →
      (∀ i t, Spec.atTime mod (Spec.stickyRcPolicy .bits32) (strict "unselected" src)
        (Spec.start mod entry input.args input.rt) i ≠ .inl (.goesWrong t)) → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      init.args.size = h.exportSymbol.symbolicFunction.params.size → ∀ raw out,
      instanceRunsIn (.lists calls) hostedServices tgt h.artifact h.exportSymbol
        (binaryHostedInit art rows blocks init) raw →
      (raw.isSafe ∧ ∀ tr w err, raw ≠ .definedFail tr w err) →
      binaryRuns tgt art artifact.exportSymbol init out →
      Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked))
        (binaryValidCut tgt art artifact.exportSymbol init) out (atWorld init.world raw)) →
    (∀ input initial, legal artifact.abi input → LegalInput mod entry (instanceSlots h.artifact) src
        (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input →
      RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial →
      ∀ b, instanceRunsIn (.lists calls) hostedServices tgt h.artifact h.exportSymbol initial b →
        ∃ u, source input u ∧ Transferable input.rt.world b u ∧
          Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule h.artifact.symbolic)))
            (instanceCutIn (.lists calls) hostedServices tgt h.artifact h.exportSymbol initial)
            (keepHost initial b) u) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal source transfer simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨rs, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  refine ⟨fun input ok => binaryModel.startExists artifact input ok, ?_, ?_⟩
  · intro input init _ _
    obtain ⟨out, run⟩ := binaryRuns_total tgt art artifact.exportSymbol init
    exact ⟨_, out, run, rfl⟩
  intro input init ok start _ behaves
  obtain ⟨out, binary, rfl⟩ := behaves
  by_cases fault : ∃ i t, Spec.atTime mod (Spec.stickyRcPolicy .bits32) (strict "unselected" src)
      (Spec.start mod entry input.args input.rt) i = .inl (.goesWrong t)
  · obtain ⟨i, t, hit⟩ := fault
    obtain ⟨bad, empty⟩ := (strict_quiet (src := src) listed (accepted_start accepted).2
      (fun oracle => privateCalls oracle input) ok.trace).2 i t hit
    have wrong : source input (.goesWrong #[]) :=
      ⟨ok.trace, _, .finite bad, by simp only [empty, Array.map_empty]⟩
    exact ⟨_, wrong, binary_refines_initial_fault binary⟩
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rs blocks init
  have blockStart : RelatedStart (BinaryBlocks art blocks) artifact input init :=
    ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
  have hostedStart := parts.start d blockStart
  have hostedLegal := parts.legal accepted ok hostedStart
  have arity := args.1.trans (binary_instance_arity compiled parts.link artifact.exported ok)
  obtain ⟨raw, run⟩ := (hostedModelIn (.lists calls) hostedServices).total
    tgt h.artifact h.exportSymbol initial
  obtain ⟨u, behavior, closed, sim⟩ := simulation input initial ok hostedLegal hostedStart raw run
  rw [parts.tables] at sim
  have linked := transfer rs decoded d input init ok
    (fun i t eq => fault ⟨i, t, eq⟩) blocks blockStart arity raw out run
  rcases closed with closed | rfl | ⟨full, kept⟩ | ⟨tr, wrong, safe, noFail⟩
  case inr.inl => exact ⟨_, behavior, binary_refines_initial_fault binary⟩
  all_goals
    first
      | rw [← world] at closed; obtain ⟨safe, noFail, replay⟩ := replay_closed closed sim
      | rw [← world] at kept; obtain ⟨safe, noFail, replay⟩ := replay_exhausted full kept sim
      | rw [wrong] at sim; have replay := replay_wrong sim; rw [← wrong] at replay
    exact ⟨u, behavior, linked_refines_source rfl (linked ⟨safe, noFail⟩ binary) replay⟩

end FirTalos.Linking
