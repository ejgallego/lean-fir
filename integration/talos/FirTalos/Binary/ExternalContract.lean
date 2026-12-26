import FirTalos.Binary.ExternalOutcome
import FirTalos.Binary.ExternalReplies
import FirTalos.Binary.ExternalOracleTransfer
import FirTalos.Binary.ExternalOracleBridge
import FirTalos.Binary.ExternalHeadroom
import FirTalos.Binary.ExternalPlacement
import FirTalos.Binary.ExternalRuns

/-!
# Regular and simple ground binary contracts with non-allocating private external primitives

The external implementation belongs to the run's initial store. A single
placement accounts for every resident helper, with the same operations used
in the semantic and bounded simulations.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.ExternalOracleBridge
open Headroom

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {Ext : Name → Prop}

private theorem supportedKeys {source : Fir.Wasm.Module} (imports : ExternalImports Ext source) :
    SupportedExternalKeys Ext source := by
  intro i mem
  rcases imports i mem with ⟨op, eq, _⟩ | supported
  · exact .inl ⟨op, eq⟩
  · exact .inr supported

open private decrementReferenceOnce_cursor from FirTalos.Binary.RuntimeHeadroomRelease

/-- The canonical service intercepts panic requests before the ordinary
oracle. Its retain/release path preserves the cursor as well. -/
theorem hostedScalar_cursorGrow
    (nonallocating : Fir.Compiler.Primitives.ScalarExternalNoLeaf Ext) :
    ExternalCallCursorGrow Ext (hostedServices.externals (scalarExternalTarget mod)) := by
  intro request runtime response member called
  cases panic : request.isPanicCore with
  | false =>
    simp only [hostedServices, panic, Bool.false_eq_true, ↓reduceIte] at called
    exact scalarExternalImpl_cursorGrow (m := mod) nonallocating
      (request := request) (before := runtime) (response := response) member called
  | true =>
    simp only [hostedServices, panic, ↓reduceIte] at called
    split at called
    · obtain ⟨mid, inc, next⟩ := Linker.bind_ok called
      obtain ⟨⟨last, blocks⟩, release, done⟩ := Linker.bind_ok next
      cases done
      rename_i _ _ ptr _
      have mapped := releaseOnce_state (mid, mid.released) ptr true #[]
      rw [release] at mapped
      have dec := decrementReferenceOnce_cursor
        (state := mid) (state' := last) mapped.symm
      exact (dec.trans (incrementReference_cursor_eq inc)).symm.le
    · cases called

/-- The binary budget existentially quantifies over a primitive table and
a source oracle. Only dispatched private requests in a small witness run
need to agree with the oracle used by the refinement proof. -/
def ScalarWitnessAgreement
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) : Prop :=
  let art := artifact.artifact
  ∀ input init,
    LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches artifact.abi input →
    RelatedStart (binaryHeapRel art) artifact input init →
    (∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) →
    ∀ prims other, Hosts mod prims (binaryHeapRel art) other (scalarExternalTarget mod) →
    Frugal mod (binaryHeapRel art) other (scalarExternalTarget mod) →
    SmallRun mod other entry input →
    ∀ n st, Spec.atTime mod (Spec.stickyRcPolicy .bits32) other
      (Spec.start mod entry input.args input.rt) n = .inr st →
      ∀ f xs q, st.control = .call f xs → Spec.Dispatched mod f xs q →
        q.publicIO = false → src q st.rt.heap st.rt.world = other q st.rt.heap st.rt.world

/-- Transfer of the budget's existential witness to the specified oracle.
Only boundedness of the run has to transfer. The witness may allocate
unreachable cells and use a different numbering for later objects. -/
def ScalarWitnessTransfer
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) : Prop :=
  let art := artifact.artifact
  ∀ input init,
    LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches artifact.abi input →
    RelatedStart (binaryHeapRel art) artifact input init →
    (∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) →
    ∀ prims other, Hosts mod prims (binaryHeapRel art) other (scalarExternalTarget mod) →
    Frugal mod (binaryHeapRel art) other (scalarExternalTarget mod) →
    SmallRun mod other entry input →
    SmallRun mod src entry input

set_option maxHeartbeats 1200000 in
/-- All three binary contract clauses for regular and ground entries,
including exports with no result lanes.
The placement can mix core operations and the selected family of private
scalar helpers. Successful handling is needed only for dispatched calls.
The budget has a separate oracle, accounted for by `ScalarWitnessTransfer`. -/
theorem binaryMeetsContract_regular_or_ground_of_transfer
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Ext f)
    (nonallocating : Fir.Compiler.Primitives.ScalarExternalNoLeaf Ext)
    (imports : ExternalImports Ext artifact.artifact.source)
    (noPanic : ¬ Ext ResidentPanicReport.panicFunction.name)
    (fresh : ∀ name, Ext name → ∀ f ∈ artifact.artifact.source.functions,
      name ≠ BinaryNames.reference artifact.artifact.source f.name)
    (placed : MixedPlacement Ext entries artifact.artifact h.artifact (scalarExternalTarget mod))
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ScalarHandled mod src entry input)
    (transfer : ScalarWitnessTransfer artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  have calls : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ClosedSource.PrivatePureScalarCallsFrom mod (Spec.stickyRcPolicy .bits32) src entry input := by
    intro input legal n st atState f xs call d attr found value _
    exact (handled input legal).invoke privateImports agrees atState call found value accepted
  have noLeaf : ModuleScalarNoLeaf mod := by
    intro req wf
    obtain ⟨_, d, found, external, _⟩ := wf
    exact nonallocating req.name (covered _ d found _ external)
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨c, ρ, layout, external, runtime⟩ :=
    placed.resolve compiled empty imports noPanic fresh
  obtain ⟨link, _, _⟩ := EntryLink.compiled compiled h empty
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices)
      h src (scalarExternalTarget mod) := by
    rcases kind with regular | ground
    · exact hostedMeetsContract_regular_with_externals h src accepted link.empty
        privateImports noLeaf admissible agrees regular
    · exact hostedMeetsContract_ground_with_externals h src accepted link.empty
        privateImports noLeaf admissible agrees ground
  refine ⟨binaryArtifactRefines_of_pinned artifact h accepted empty layout ?_ ?_ hosted.1,
    external_headroom artifact h accepted empty (supportedKeys imports) admissible
      (privateScalarLeaf_oracleRel privateImports noLeaf agrees)
      (privateScalarLeaf_frugal privateImports agrees)
      (hostedScalar_cursorGrow (mod := mod) nonallocating) layout kind ?_ ?_ ?_,
    binaryModel_validCutIsReal artifact src (scalarExternalTarget mod)⟩
  · intro same tables hosts resolved rows decoded d input init _ _
    exact (external.operations compiled imports runtime same tables resolved d init).1
  · intro input legal u run
    exact ClosedSource.outcome_privateScalar (accepted_start accepted).2 privateImports
      (calls input legal) run
  · intro input legal
    exact ClosedSource.noDefinedFailAtTime (accepted_start accepted).2 legal.trace privateImports
      (calls input legal)
  · exact transfer
  · intro same tables hosts resolved rows decoded d input init _ _
    exact (external.operations compiled imports runtime same tables resolved d init).2

/-- Equal replies on reachable private requests suffice for clients that
already establish exact agreement between the two oracles. -/
theorem binaryMeetsContract_regular_or_ground_with_externals
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Ext f)
    (nonallocating : Fir.Compiler.Primitives.ScalarExternalNoLeaf Ext)
    (imports : ExternalImports Ext artifact.artifact.source)
    (noPanic : ¬ Ext ResidentPanicReport.panicFunction.name)
    (fresh : ∀ name, Ext name → ∀ f ∈ artifact.artifact.source.functions,
      name ≠ BinaryNames.reference artifact.artifact.source f.name)
    (placed : MixedPlacement Ext entries artifact.artifact h.artifact (scalarExternalTarget mod))
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ScalarHandled mod src entry input)
    (agreement : ScalarWitnessAgreement artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  apply binaryMeetsContract_regular_or_ground_of_transfer artifact h accepted empty kind
    privateImports admissible agrees covered nonallocating imports noPanic fresh placed handled
  intro input init legal start budget prims other hosts frugal small
  exact Binary.ExternalOracleTransfer.smallRun_of_reachableDispatchedReplies privateImports
    (agreement input init legal start budget prims other hosts frugal small) small

/-- Preserve the regular-entry interface for callers with that metadata. -/
theorem binaryMeetsContract_regular_with_externals
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (regular : (mod.metaOf entry).initClass = .regular)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Ext f)
    (nonallocating : Fir.Compiler.Primitives.ScalarExternalNoLeaf Ext)
    (imports : ExternalImports Ext artifact.artifact.source)
    (noPanic : ¬ Ext ResidentPanicReport.panicFunction.name)
    (fresh : ∀ name, Ext name → ∀ f ∈ artifact.artifact.source.functions,
      name ≠ BinaryNames.reference artifact.artifact.source f.name)
    (placed : MixedPlacement Ext entries artifact.artifact h.artifact (scalarExternalTarget mod))
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ScalarHandled mod src entry input)
    (agreement : ScalarWitnessAgreement artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) :=
  binaryMeetsContract_regular_or_ground_with_externals artifact h accepted empty (.inl regular)
    privateImports admissible agrees covered nonallocating imports noPanic fresh placed handled agreement

end FirTalos.Linking
