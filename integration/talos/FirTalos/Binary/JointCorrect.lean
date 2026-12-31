import FirTalos.Binary.JointTheorem
import FirTalos.Binary.ImportsCoveredProducer

/-!
# From the joint contract to `Correct`

`Correct binaryModel callPrimitives` speaks of every accepted program and of every pair of related hosts.
`tableContract` has premises on the program. `Gaps` lists those that are open: `tableCorrect` is the theorem for each
program that satisfies them, and `correct_of_gaps` proves that nothing else is missing for `Correct`. Runtime imports follow
from acceptance and compilation. An external declaration needs no helper if the entry and constants cannot
reach it and no routed function calls it. The name condition still applies.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.HostedSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

/-- **The program uses only helpers that are proved.** This is all that `tableContract` asks of one compiled program and
`Correct` does not give. A new entry of `All.entry` makes it true for more programs. -/
structure Gaps {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) : Prop where
  /-- Routing retains calls even in functions outside the reach of the entry and constants. -/
  outside : OutsideCallsCovered (All.entry.scope m) m entry entries art.artifact.source
  /-- The table covers each external declaration that a run can enter, and no import has a name of one part. -/
  externals : InScope (All.entry.scope m) m entry art.artifact.source

/-- All runtime imports are covered by construction. The two external
premises account for every called external row. -/
theorem Gaps.imports {m : Spec.Module} {entries : Array Name} {entry : Name}
    {art : CompiledArtifact typedBinaryBackend m.program entries entry}
    (gaps : Gaps art) (accepted : Accepted m entry) :
    ImportsCovered (fun m t => All.entry.covers m t ∨ ClosureCall t) m entries art.artifact.source := by
  have compiled := (CompilerImports.binaryBackend_compile_ok_decomp CompiledDecode.typedExportLookup art.compiled).1
  exact (importsCovered_iff (covers := All.entry.covers) accepted compiled gaps.externals.calls).mpr gaps.outside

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
    gaps.externals (gaps.imports accepted) (warmUnchanged _ _)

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
