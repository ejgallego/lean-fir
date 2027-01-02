module

public import FirTalos.Binary.RuntimeDecrementAdapt.Front
public import FirTalos.Binary.RuntimeDecrementAdapt.Tagged
public import FirTalos.Binary.AllocOpsPlaced

@[expose] public section

namespace FirTalos.Linking
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm (RuntimeOp)
open Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementFunction)
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Linker (Falls Layout)
open Fir.Wasm.Emit.ResidentAllocator (setFrontierName)
open FirTalos.Binary.RuntimeDecrementBridge FirTalos.DecrementPass
open FirTalos.HostedSteps FirTalos.HostedTrace
open Headroom

open FirTalos.Binary.RuntimeDecrementAdapt FirTalos.HostedValidate

/-- Checked decrements can be removed when writes to tagged locals and
arguments to internal functions respect the declared representation. This
obligation applies only when the release pass is active, and to the actual
hosted executions. All adaptation and initial-frame obligations follow
from the binary, acceptance, and the input relation. -/
theorem binary_regular_placed_of_smallRun_allResults
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op))
    (regular : (mod.metaOf entry).initClass = .regular) :
    let art := artifact.artifact
    let policy := Linker.artifactFrontPolicy art entries
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∀ h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      policy.steps.contains .releases = true →
      ∀ (hostsSrc : FirTalos.Concrete.ResolvedHosts),
        resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hostsSrc →
        ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
        ∀ input init, legal artifact.abi input → starts input init →
        ∀ blocks, RelatedStart (BinaryBlocks art blocks) artifact input init →
        let initial := binaryHostedInit art rows blocks init
        ∀ f w, h.artifact.symbolic.functions[h.exportSymbol.sourceIndex]? = some f →
          h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some w →
          DecrementPass.SmallRun h.artifact.symbolic h.artifact.adapted.wasmModule
            (returnMachine (readInstance h.artifact initial)
              (fun _ a => .goesWrong a.host.runtime.trace)
              h.artifact.adapted.wasmModule hostsSrc.env)
            (entryFrame (entryStore h.artifact initial (hostedServices.externals tgt)) w initial) f) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art src tgt mod entry) (binaryModel.Behaves tgt) ∧
    MeetsContract binaryModel artifact src tgt := by
  intro art policy legal starts smallRun
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have checked := (accepted_start accepted).1
  have request := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := artifacts_of_checked_binary compiled checked entry request
  have runtime : RuntimeOnly art.source := by
    intro i hi
    obtain ⟨op, key, _⟩ := ops i hi
    exact ⟨op, key⟩
  obtain ⟨base, post⟩ := front_adaptations_of_checked_binary policy compiled checked runtime
  refine binary_regular_placed_front (src := src) (tgt := tgt) artifact h accepted empty ops
    regular base post ?_
  intro released hosts resolved rows decoded dec input init ok start blocks blockStart initial f w found func
  exact taggedKinds_id_of_smallRun h.artifact.adaptedFromSource found func
    (entry_taggedLocalsSmall_of_legal_related accepted empty dec ok blockStart found func)
    (smallRun h released hosts resolved rows decoded dec input init ok start blocks blockStart f w found func)

end FirTalos.Linking
