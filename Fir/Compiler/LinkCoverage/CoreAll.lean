import Fir.Compiler.LinkCoverage.CoreTable
import Fir.Compiler.LinkCoverage.ExtAll

/-!
# Core metadata and the binary backend

The lowerer supplies all the non-numerical premises of the resident proof.
`CoreCoverage.core_iff_widths` identifies the remaining numeric checks in both
directions. The last theorem separates the compiler's treatment of a failed
check from the decoder lemma already available to the Talos consumer.

The refusal premise is open on the current compiler. See `StringLimitLink`
for an accepted program that reaches a linker error before the size check.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal

variable {Export Abi : Type} {lookupExport : ByteArray → Name → Option (Export × Abi)}
    {m : Spec.Module} {entry : Name} {entries : Array Name}

/-- All operations and all resident providers, for any successfully lowered
module whose literal and closure metadata can be encoded. -/
theorem compileBinaryArtifact_ok_of_widths (acc : Accepted m entry)
    (sup : (binaryBackend lookupExport).Supported m.program entries)
    {raw : Fir.Wasm.Module} (low : Fir.Wasm.lower m.program = .ok raw) (fit : CoreCoverage.Widths raw) :
    (∃ artifact,
      compileBinaryArtifact m.program entries = .ok artifact ∧
      validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, compileBinaryArtifact m.program entries = .error (binaryTooLargeError n) :=
  compileBinaryArtifact_ok_of_all_resident_accepted acc sup fun other h => by
    have e := Except.ok.inj (low.symm.trans h)
    subst other
    exact CoreCoverage.core_validated acc sup.1.1 low fit

/-- An unexpected compiler refusal on admitted input witnesses failure of a
specific numerical metadata bound. -/
theorem metadata_failure_of_compile_error (acc : Accepted m entry)
    (sup : (binaryBackend lookupExport).Supported m.program entries) {e : BinaryCompileError}
    (failure : compileBinaryArtifact m.program entries = .error e)
    (unexpected : ∀ n, e ≠ binaryTooLargeError n) :
    ∃ raw, Fir.Wasm.lower m.program = .ok raw ∧ ¬CoreCoverage.Widths raw := by
  obtain ⟨raw,low⟩ := GeneralCoverage.lower_ok_of_validated sup.1.1
  refine ⟨raw,low,fun fit => ?_⟩
  rcases compileBinaryArtifact_ok_of_widths acc sup low fit with ⟨_,ok,_⟩ | size
  · rw [failure] at ok; contradiction
  · obtain ⟨n, size⟩ := size
    exact unexpected n (Except.error.inj (failure.symm.trans size))

/-- The caller supplies the compiler's behavior on metadata overflow, plus
`binary_covers_of_linked_encode` from the backend-specific proof. -/
theorem covers_binaryBackend_of_metadata_refusal
    (lookup : ByteArray → Name → Option (Export × Abi))
    (refusal : ∀ (m : Spec.Module) (entry : Name) (entries : Array Name),
      Accepted m entry → (binaryBackend lookup).Supported m.program entries → entry ∈ entries →
      ∀ raw, Fir.Wasm.lower m.program = .ok raw → ¬CoreCoverage.Widths raw →
        ∃ k n, compileBinaryArtifact m.program entries = .error (.tooLarge k n))
    (decode : ∀ {program : ImpureProgram} {entries : Array Name} {entry : Name}
      {lowered linked : Fir.Wasm.Module} {desc : ResidentPanicReport.Descriptor} {bytes : ByteArray},
      lowerWithTailCalls program = .ok lowered →
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
          (entries.map binaryName)) (BinaryNames.prepare lowered) = .ok (linked, desc) →
      linked.imports = #[] → linked.memory.isSome = true → linked.runtimeOperations.isEmpty = true →
      Fir.Wasm.Emit.encode linked = .ok bytes → entry ∈ entries →
      (∃ art : CompiledArtifact (binaryBackend lookup) program entries entry,
        art.artifact.bytes.size ≤ maxBinaryBytes) ∨
      ∃ e, (binaryBackend lookup).compile program entries = .error e ∧ (binaryBackend lookup).tooLarge e) :
    Covers (binaryBackend lookup) := by
  intro m entry entries acc sup req
  obtain ⟨raw,low⟩ := GeneralCoverage.lower_ok_of_validated sup.1.1
  by_cases fit : CoreCoverage.Widths raw
  · have core : ∀ r, Fir.Wasm.lower m.program = .ok r → CoreLinkableModule r := by
      intro r hr
      have e := Except.ok.inj (low.symm.trans hr)
      subst r
      exact CoreCoverage.core_validated acc sup.1.1 low fit
    obtain ⟨_,_,_,_,lowered,link,closed,mem,ops,enc,_⟩ :=
      linked_encode_of_all_resident_accepted acc sup core
    rcases decode lowered link closed mem ops enc req with ⟨art,_⟩ | size
    · exact .inl ⟨art,trivial⟩
    · exact .inr size
  · obtain ⟨k,n,failed⟩ := refusal m entry entries acc sup req raw low fit
    refine .inr ⟨.tooLarge k n,?_,k,n,rfl⟩
    simp only [binaryBackend, failed, Bind.bind, Except.bind]

end Fir.Compiler.LinkCoverageGeneral
