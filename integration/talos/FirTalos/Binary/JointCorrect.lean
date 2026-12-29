import FirTalos.Binary.JointTheorem

/-!
# From the joint contract to `Correct`

`Correct binaryModel callPrimitives` speaks of every accepted program and of every pair of related hosts.
`tableContract` speaks of the host `callHost` and has premises on the program. `Gaps` lists what is between the two:
each field is one open obligation, and `correct_of_gaps` proves that nothing else is missing.

The bytes run without the host, so the target host occurs only in the certificate of the clause on headroom. That
certificate names a source host of its own, and `Gaps.certificate` is about this. If it named the source host of the
contract, the field would follow from the table: `headroom_of_source`.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.HostedSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

/-- What `tableContract` asks of one compiled program and `Correct` does not give. -/
structure Gaps {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) : Prop where
  /-- The table has an entry for each external declaration. Too strong: an accepted program can declare a function
  that it never calls, for example a public `panicCore`. -/
  externals : CoversExternals (fun m n => All.entry.covers m (.declaration n)) m
  /-- Each import of the lowered module has a helper. -/
  imports : ImportsCovered (fun m t => All.entry.covers m t ∨ (ClosureEntry.pair callHost).covers t) m art.artifact.source
  /-- The pass that drops decrements changes nothing. -/
  unchanged : WarmUnchanged art.artifact entries
  /-- A certificate of enough memory for a related host is one for the host of the table. -/
  certificate : ∀ {src tgt}, Hosts m callPrimitives (binaryHostRel art.artifact) src tgt → ∀ {input init},
    LegalInput m entry (binarySlots art.artifact) src (binaryHeapRel art.artifact) HostedAbiMatches art.abi input →
    RelatedStart (binaryHeapRel art.artifact) art input init →
    binaryHeadroom art.artifact tgt m entry input init → binaryHeadroom art.artifact (callHost m) m entry input init

/-- A covered declaration is not `panicCore`, and the binary imports nothing. So `PublicImported` makes every
external declaration private. -/
theorem private_of_publicImported {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    (externals : CoversExternals (fun m n => All.entry.covers m (.declaration n)) m)
    (visible : PublicImported m (binaryImports art.artifact)) : PrivateScalarImports m := by
  intro f d found attr ext
  have name := Array.find?_some found
  change (d.name == f) = true at name
  rw [beq_iff_eq] at name
  subst name
  have imported := visible d (Array.mem_of_find?_eq_some found) attr ext
    (All.entry.ordinary (externals _ ⟨d, found, attr, ext⟩) found ext)
  rw [(binaryArtifact_selfContained_invariants art).2.2.2.2.1] at imported
  exact Bool.eq_false_iff.mpr fun pub => by simpa using imported pub

/-- **One program, any related hosts.** -/
theorem meetsContract_of_gaps {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) (accepted : Accepted m entry)
    (visible : PublicImported m (binaryImports art.artifact)) (gaps : Gaps art)
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (hosts : Hosts m callPrimitives (binaryHostRel art.artifact) src tgt) : MeetsContract binaryModel art src tgt := by
  obtain ⟨refines, room, cut⟩ := tableContract art accepted
    (private_of_publicImported art gaps.externals visible) hosts.admissible hosts.interprets gaps.externals gaps.imports
    gaps.unchanged
  exact ⟨refines, fun input init legal start fits => room input init legal start (gaps.certificate hosts legal start fits), cut⟩

/-- **The bridge**: if no accepted program has a gap, the compiler is correct for the binary model. -/
theorem correct_of_gaps
    (closed : ∀ {m : Spec.Module} {entry : Name} {entries : Array Name}
      (art : CompiledArtifact typedBinaryBackend m.program entries entry), Accepted m entry → entry ∈ entries →
      PublicImported m (binaryImports art.artifact) → Gaps art) : Correct binaryModel callPrimitives :=
  fun _ _ _ accepted request art io _ _ hosts => meetsContract_of_gaps art accepted io (closed art accepted request io) hosts

/-- A small run of the source host of the contract is a certificate for the host of the table. -/
theorem headroom_of_source {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) (accepted : Accepted m entry)
    (priv : PrivateScalarImports m) (externals : CoversExternals (fun m n => All.entry.covers m (.declaration n)) m)
    {src : Spec.ExternalOracle .bits32} (admissible : Spec.ExternalOracle.Admissible m src)
    (agrees : Interprets m callPrimitives src) {input : SourceInput} {init : TargetInit}
    (base : ∃ base : Nat, base + floorBytes < Fir.Wasm.Concrete.wordModulus ∧ init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (small : SmallRun m src entry input) : binaryHeadroom art.artifact (callHost m) m entry input init :=
  let ⟨hosts, frugal⟩ := All.entry.served.certificate externals ⟨accepted, priv⟩ admissible agrees
  ⟨base, callPrimitives, src, hosts, frugal, small⟩

end FirTalos.Linking.Joint
