import FirTalos.Binary.JointTheorem
import FirTalos.Binary.Outside.Scoped

/-!
# From the joint contract to `Correct`

The helper table only needs to cover external declarations reachable from
the source entry or a constant. The linker may retain other calls. The
name condition still applies to every external import.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.HostedSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

/-- The outstanding program premise for the joint table. -/
structure Gaps {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) : Prop where
  /-- The table covers each external declaration that a run can enter, and no import has a name of one part. -/
  externals : InScope (All.entry.scope m) m entry art.artifact.source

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
  have calls := gaps.externals
  rw [← SourceFailure.contract_agree calls.calls (accepted_start accepted).2
    (SourceFailure.restrict_agrees src) art tgt]
  refine scoped_of_reaches (D := #[]) (All.entry.closed All.entry_declared) art accepted
    (private_of_publicImported art visible)
    ⟨SourceFailure.restrict_admissible hosts.admissible, ?_, ?_⟩ ?_ calls
  · intro q h w wf io sel
    have sel : All.entry.scope m q.name := sel
    rw [SourceFailure.restrict_agrees src q sel]
    exact hosts.interprets q h w wf io
  · intro q h w no
    have no : ¬ All.entry.scope m q.name := no
    simp only [SourceFailure.restrict, no, ↓reduceIte]
  · intro D n args s w no
    have no : ¬ All.entry.scope m n := no
    simp only [HelperEntry.closedHost, SourceFailure.restrictTarget, no, ↓reduceIte]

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
    Gaps art →
    ∀ src tgt, Hosts m callPrimitives (binaryHostRel art.artifact) src tgt → MeetsContract binaryModel art src tgt

/-- **The compiled bytes behave like the source**, for every accepted program that uses only proved helpers. -/
theorem tableCorrect : TableCorrect :=
  fun _ _ _ accepted _ art io table _ _ hosts => meetsContract_of_gaps art accepted io table hosts

theorem correct_of_tableCorrect (first : TableCorrect)
    (all : ∀ {m : Spec.Module} {entry : Name} {entries : Array Name}
      (art : CompiledArtifact typedBinaryBackend m.program entries entry), Accepted m entry → entry ∈ entries →
      PublicImported m (binaryImports art.artifact) → Gaps art) : Correct binaryModel callPrimitives :=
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
