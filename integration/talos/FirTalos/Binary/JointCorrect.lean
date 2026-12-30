import FirTalos.Binary.JointTheorem
import FirTalos.Binary.ExternalWordSource

/-!
# From the joint contract to `Correct`

`Correct binaryModel callPrimitives` speaks of every accepted program and of every pair of related hosts.
`tableContract` speaks of the host `callHost` and has premises on the program. `Gaps` lists what is between the two:
each field is one open obligation, and `correct_of_gaps` proves that nothing else is missing.

The bytes run without the host and the certificate of the clause on headroom is about the source run only, so the
contract for `callHost` is the contract for every target host.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.HostedSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

/-- What `tableContract` asks of one compiled program and `Correct` does not give. -/
structure Gaps {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) : Prop where
  /-- Each import that a function of the program calls has a helper. -/
  imports : ImportsCovered (fun m t => All.entry.covers m t ∨ (ClosureEntry.pair callHost).covers t) m entries
    art.artifact.source
  /-- The table covers each external declaration. Too strong: the program can have one that no function calls, for
  example `panicCore`. The clauses need it only for the calls that a run reaches, and for the names of the helpers. -/
  externals : CoversExternals (fun m n => All.entry.covers m (.declaration n)) m
  /-- The pass that drops decrements changes nothing. -/
  unchanged : WarmUnchanged art.artifact entries

/-- The binary imports nothing, so `PublicImported` makes every external declaration except `panicCore` private. -/
theorem private_of_publicImported {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    (visible : PublicImported m (binaryImports art.artifact)) : PrivatePrimitives m := by
  intro f d found attr ext quiet
  have name := Array.find?_some found
  change (d.name == f) = true at name
  rw [beq_iff_eq] at name
  subst name
  have imported := visible d (Array.mem_of_find?_eq_some found) attr ext quiet
  rw [(binaryArtifact_selfContained_invariants art).2.2.2.2.1] at imported
  exact Bool.eq_false_iff.mpr fun pub => by simpa using imported pub

/-- **One program, any related hosts.** -/
theorem meetsContract_of_gaps {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) (accepted : Accepted m entry)
    (visible : PublicImported m (binaryImports art.artifact)) (gaps : Gaps art)
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (hosts : Hosts m callPrimitives (binaryHostRel art.artifact) src tgt) : MeetsContract binaryModel art src tgt := by
  exact tableContract art accepted (private_of_publicImported art visible) hosts.admissible hosts.interprets
    gaps.externals gaps.imports gaps.unchanged

/-- **The bridge**: if no accepted program has a gap, the compiler is correct for the binary model. -/
theorem correct_of_gaps
    (closed : ∀ {m : Spec.Module} {entry : Name} {entries : Array Name}
      (art : CompiledArtifact typedBinaryBackend m.program entries entry), Accepted m entry → entry ∈ entries →
      PublicImported m (binaryImports art.artifact) → Gaps art) : Correct binaryModel callPrimitives :=
  fun _ _ _ accepted request art io _ _ hosts => meetsContract_of_gaps art accepted io (closed art accepted request io) hosts

end FirTalos.Linking.Joint
