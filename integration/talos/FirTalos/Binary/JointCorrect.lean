import FirTalos.Binary.JointTheorem
import FirTalos.Binary.ExternalWordSource

/-!
# From the joint contract to `Correct`

`Correct binaryModel callPrimitives` speaks of every accepted program and of every pair of related hosts.
`tableContract` has premises on the program. `Gaps` lists them: each field is one open obligation, and `correct_of_gaps`
proves that nothing else is missing. A program may declare externals that the table lacks, for example `panicCore`, if no
run can enter them.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.HostedSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

/-- **The program uses only helpers that are proved.** A new entry of `All.entry` makes this true for more programs. -/
structure InTable {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) : Prop where
  /-- Each import that a function of the program calls has a helper. -/
  imports : ImportsCovered (fun m t => All.entry.covers m t ∨ ClosureCall t) m entries art.artifact.source
  /-- The table covers each external declaration that a run can enter, and no import has a name of one part. -/
  externals : InScope (All.entry.scope m) m entry art.artifact.source

/-- What `tableContract` asks of one compiled program and `Correct` does not give. -/
structure Gaps {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) : Prop extends InTable art where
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

/-- **The first goal**: `Correct` for the programs that use only proved helpers. It has no other limit. With a helper for
every primitive it is `Correct`: `correct_of_tableCorrect`. -/
def TableCorrect : Prop :=
  ∀ (m : Spec.Module) (entry : Name) (entries : Array Name), Accepted m entry → entry ∈ entries →
    ∀ art : CompiledArtifact typedBinaryBackend m.program entries entry, PublicImported m (binaryImports art.artifact) →
    InTable art →
    ∀ src tgt, Hosts m callPrimitives (binaryHostRel art.artifact) src tgt → MeetsContract binaryModel art src tgt

/-- The first goal, for a compiler whose pass that drops decrements changes nothing. The pass does change some programs, so
this is not yet the first goal: a proof about the pass has to replace the premise. -/
theorem tableCorrect_of_unchanged
    (unchanged : ∀ {m : Spec.Module} {entry : Name} {entries : Array Name}
      (art : CompiledArtifact typedBinaryBackend m.program entries entry), Accepted m entry → entry ∈ entries →
      InTable art → WarmUnchanged art.artifact entries) : TableCorrect :=
  fun _ _ _ accepted request art io table _ _ hosts =>
    meetsContract_of_gaps art accepted io ⟨table, unchanged art accepted request table⟩ hosts

theorem correct_of_tableCorrect (first : TableCorrect)
    (all : ∀ {m : Spec.Module} {entry : Name} {entries : Array Name}
      (art : CompiledArtifact typedBinaryBackend m.program entries entry), Accepted m entry → entry ∈ entries →
      PublicImported m (binaryImports art.artifact) → InTable art) : Correct binaryModel callPrimitives :=
  fun m entry entries accepted request art io => first m entry entries accepted request art io (all art accepted request io)

/-- **The final goal of FIR, from what is open.** If no accepted program has a gap, and the compiler accepts every
supported program, then the compiler to WebAssembly bytes is verified. The other two parts of the goal are proved. -/
theorem goal_of_gaps
    (closed : ∀ {m : Spec.Module} {entry : Name} {entries : Array Name}
      (art : CompiledArtifact typedBinaryBackend m.program entries entry), Accepted m entry → entry ∈ entries →
      PublicImported m (binaryImports art.artifact) → Gaps art)
    (covers : Covers typedBinaryBackend) : CompilerV2Goal binaryModel callPrimitives :=
  ⟨correct_of_gaps closed, covers, binary_selfContained, bytesOnly_binaryRuns⟩

end FirTalos.Linking.Joint
