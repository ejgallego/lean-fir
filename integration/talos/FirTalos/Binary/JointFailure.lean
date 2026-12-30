import FirTalos.Binary.JointClauses
import FirTalos.Binary.HostedFailure

/-!
# A small run ends in no defined failure

`jointNoFailure` proves `JointNoFailure`. By `failure_has_request` a defined failure needs a refusal or a
panic of the host in a related state. The primitives of the table answer there (`Served.total`), and the
host answers as they do (`Served.related`).

`JointRefinement` treats the clause on refinement.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays (valid_declarations compiled_valid)
open FirTalos.HostedValidate
open Headroom

open private linkedReportFinish_fits_of_empty_data from FirTalos.Binary.HostedStoreStart

variable {prims : Primitives} {host : Spec.Module → TargetOracle}

/-- The host neither refuses nor panics on a related request. -/
theorem Served.answers {covers : Spec.Module → Name → Prop} (served : Served prims host covers)
    {m : Spec.Module} {entry : Name} (all : CoversExternals covers m) (prog : ProgramFacts m entry)
    {tables : ClosureTables} {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {s : MemoryState}
    {am : AddrMap} {args : Array ConcreteValue} (w : Nat) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) (r : String) :
    host m q.name args s w ≠ .refuse r ∧ host m q.name args s w ≠ .panic r := by
  have covered := all _ (external_of_wellFormed wf)
  obtain ⟨v, h', ok⟩ := served.total w prog covered wf typed live mem
  rcases served.related prog covered wf typed live mem vals ok with ⟨_, out, _⟩ | ⟨_, _, _, out, _⟩ <;>
    rw [out] <;> exact ⟨nofun, nofun⟩

/-- **A small source run ends in no defined failure.** -/
theorem jointNoFailure (E : HelperEntry prims host) : JointNoFailure prims host E := by
  intro mod entries entry src artifact accepted priv admissible agrees covers input init legal start base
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
  obtain ⟨hosts, frugal⟩ := E.served.certificate (tables := ClosureTables.ofModule h.artifact.symbolic) E.quiet
    covers ⟨accepted, priv⟩ admissible agrees
  obtain ⟨q, heap, s, am, args, w, wf, typed, live, mem, vals, answer⟩ :=
    failure_has_request h accepted request validH startH base ⟨admissible, hosts.related, fun _ => frugal⟩ small failed
  have quiet := E.served.answers covers ⟨accepted, priv⟩ w wf typed live mem vals
  rcases answer with ⟨r, _, bad⟩ | ⟨r, _, bad⟩
  · exact (quiet r).1 bad
  · exact (quiet r).2 bad

/-- The clause on headroom needs only the run of the linker, for programs without closures. -/
theorem jointHeadroom_of_placed {E : HelperEntry prims host}
    (placed : JointPlaced prims host E (.none host)) : JointHeadroom prims host E (.none host) :=
  jointHeadroom_of placed (jointNoFailure E)

end FirTalos.Linking.Joint
