module

public import FirTalos.Binary.JointClauses
public import FirTalos.Binary.HostedFailure
import all FirTalos.Binary.HostedStoreStart

/-!
# A small run ends in no defined failure

`jointNoFailure` proves `JointNoFailure`. By `failure_has_request` a defined failure needs a refusal or a
panic of the host in a related state. The primitives of the table answer there (`Served.total`), and the
host answers as they do (`Served.related`).

`JointRefinement` treats the clause on refinement.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays (valid_declarations compiled_valid)
open FirTalos.HostedValidate
open Headroom SourceFailure

open private linkedReportFinish_fits_of_empty_data from FirTalos.Binary.HostedStoreStart

variable {prims : Primitives} {host : TableHost}

/-- **A small source run ends in no defined failure.** -/
theorem jointNoFailure (E : HelperEntry prims host) : JointNoFailure prims host E := by
  intro mod entries entry src artifact accepted priv from_ shut calls input init legal start base
    small n trace world why failed
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := artifacts_of_checked_binary compiled (accepted_start accepted).1 entry request
  obtain ⟨_, _, _, _, _, data, _⟩ := FirTalos.Routed.routed_rows compiled h.compiled
  have tables : ClosureTables.ofModule h.artifact.symbolic = ClosureTables.ofModule artifact.artifact.source := by
    unfold ClosureTables.ofModule
    rw [congrArg (·.closureDispatch) data, congrArg (·.closureDescriptors) data,
      congrArg (·.runtimeOperations) data]
  obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  obtain ⟨k, setter, heap⟩ := Linker.compiled_frontierSetter compiled d
  obtain ⟨worldEq, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  have blocked : StateRel (BinaryBlocks artifact.artifact blocks) am input.rt init.state input.base init.hostAddrs :=
    ⟨related, state.caches, state.host⟩
  have size := (binaryInitialStore_pages_bounds (init := init) d setter heap.data heap.memory related).2.1
  have startH : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input
      (binaryHostedInit artifact.artifact rows blocks init) := by
    rw [tables]
    exact ⟨worldEq, am, sanitizeStartHeap_stateRel_reuse blocked
      (linkedReportFinish_fits_of_empty_data heap.data) size, args⟩
  have validH : LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input := by
    obtain ⟨_, am, state, _⟩ := startH
    refine ⟨hostedBackend_abi h (accepted_start accepted).1, legal.trace, legal.args, legal.owned,
      legal.caches, legal.entrySlot.imp id fun slot => ?_, _, am, state.heap⟩
    have declared := binarySlots_declared slot
    unfold FirTalos.HostedSteps.instanceSlots
    rw [valid_declarations (compiled_valid compiled).1] at declared
    rw [valid_declarations (adapt_source_valid h.artifact.adaptedFromSource),
      show h.artifact.symbolic.initializers = artifact.artifact.source.initializers from
        congrArg (·.initializers) data]
    exact declared
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  obtain ⟨related, frugal⟩ := E.served.laws (tables := ClosureTables.ofModule h.artifact.symbolic) E.quiet (shut _) prog from_
  have empty := (accepted_start accepted).2
  let other := restrict (E.scope mod) (renamed src)
  have times := restrict_atTime (π := Spec.stickyRcPolicy .bits32)
    (calls.listed.selected (π := Spec.stickyRcPolicy .bits32) empty (renamed src) input)
  have run : Followed mod (ClosureTables.ofModule h.artifact.symbolic) src
      (host (ClosureTables.ofModule h.artifact.symbolic).descriptors mod) True :=
    ⟨from_.admissible, related, fun _ => frugal⟩
  have run' : Followed mod (ClosureTables.ofModule h.artifact.symbolic) other
      (host (ClosureTables.ofModule h.artifact.symbolic).descriptors mod) True := by
    refine ⟨restrict_admissible (renamed_admissible from_.admissible), ?_, fun _ => ?_⟩
    · intro q heap s am args w wf typed live paid mem vals
      rw [show other q heap w = src q heap w from
        E.served.wrapped E.quiet prog from_ renamed_ok.mpr w wf typed live paid mem]
      exact related q heap s am args w wf typed live paid mem vals
    · intro q heap s am args w wf typed live paid mem vals
      rw [show other q heap w = src q heap w from
        E.served.wrapped E.quiet prog from_ renamed_ok.mpr w wf typed live paid mem]
      exact frugal q heap s am args w wf typed live paid mem vals
  obtain ⟨_, ne, failed'⟩ := renamed_atTime empty failed
  have quiet := renamed_small empty small
  exact ne (small_fails_once h accepted request validH startH base run run' small
    ⟨fun n t wrong => quiet.1 n t ((times n).symm.trans wrong), fun n s at_ => quiet.2 n s ((times n).symm.trans at_)⟩
    failed ((times n).trans failed'))

/-- The clause on headroom needs only the run of the linker, for programs without closures. -/
theorem jointHeadroom_of_placed {E : HelperEntry prims host}
    (placed : JointPlaced prims host E (.none host)) : JointHeadroom prims host E (.none host) :=
  jointHeadroom_of placed (jointNoFailure E)

end FirTalos.Linking.Joint
