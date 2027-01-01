import Fir.Compiler.LinkCoverage.ExtAll
import Fir.Compiler.LinkCoverage.RoutingSources

/-! # Binary coverage and honest refusals for every supported program

We split on the existence of an actual, source-justified linker refusal.
If there is none, the plan proofs discharge each builder's bounds in order
and produce a closed linked module. Determinism makes any reported refusal
the one witnessed by this alternative. The byte limit is checked separately
on the result of encoding.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal

variable {Export Abi : Type} {m : Spec.Module} {entry : Name} {entries : Array Name}

/-- No restriction on closure flow, metadata widths, or the choice of resident imports. -/
theorem linked_or_exceeds (acc : Accepted m entry) (sup : ValidatedBinary m.program entries) :
    (∃ lowered linked desc bytes,
      lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
          (entries.map binaryName)) (BinaryNames.prepare lowered) = .ok (linked, desc) ∧
      linked.imports = #[] ∧ linked.memory.isSome = true ∧ linked.runtimeOperations.isEmpty = true ∧
      Fir.Wasm.Emit.encode linked = .ok bytes ∧ validateModule linked = .ok () ∧
      ∀ e ∈ entries, binaryName e ∈ linked.exports) ∨
    ∃ k n, Fir.Compiler.BinaryHonesty.LinkRefusal m.program entries k n ∧ Exceeds m.program k n := by
  by_cases hit : ∃ k n, Fir.Compiler.BinaryHonesty.LinkRefusal m.program entries k n ∧
      Exceeds m.program k n
  · exact .inr hit
  obtain ⟨_,lowered,linked,desc,_,low,link,valid,mem,ops,_,closed,exp⟩ :=
    link_ok_of_providers_checked NatCoverage.withArithmetic.suite acc sup.1 sup.1.2.1 sup.2
      (fun d hd attr he => NatCoverage.planned_cases (sup.2 d hd attr he))
      (.inr fun k n fail exc => hit ⟨k,n,fail,exc⟩)
  obtain ⟨bytes,enc,_⟩ := encode_ok_of_validated_closed valid closed mem
  exact .inl ⟨lowered,linked,desc,bytes,low,link,closed,mem,ops,enc,valid,exp⟩

/-- Neither the decoder nor a later size check can replace an earlier failure. -/
theorem binaryHonesty (lookup : ByteArray → Name → Option (Export × Abi)) :
    Fir.Compiler.Contract.BinaryHonesty lookup := by
  intro m entry entries acc sup _
  refine ⟨?_,fun _ => Fir.Compiler.BinaryHonesty.binaryBytes_iff lookup⟩
  intro k early n fail
  rcases linked_or_exceeds acc (entries := entries) sup with
    ⟨lowered,_,_,_,low,link,_⟩ | ⟨k',n',bad,exc⟩
  · obtain ⟨_,eq,_,err⟩ := (Fir.Compiler.BinaryHonesty.link_iff lookup early).mp fail
    rw [low] at eq
    cases eq
    rw [link] at err
    contradiction
  · have ne : k' ≠ .binaryBytes := by rintro rfl; exact exc.2
    have same := fail.symm.trans ((Fir.Compiler.BinaryHonesty.link_iff lookup ne).mpr bad)
    cases same
    exact exc

/-- The remaining parameter is the decoder theorem, supplied by Talos. -/
theorem covers_binaryBackend
    (lookup : ByteArray → Name → Option (Export × Abi))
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
  rcases linked_or_exceeds acc (entries := entries) sup with
    ⟨_,_,_,_,low,link,closed,mem,ops,enc,_⟩ | ⟨k,n,bad,exc⟩
  · rcases decode low link closed mem ops enc req with ⟨art,_⟩ | refusal
    · exact .inl ⟨art,trivial⟩
    · exact .inr refusal
  · have early : k ≠ .binaryBytes := by rintro rfl; exact exc.2
    exact .inr ⟨_,(Fir.Compiler.BinaryHonesty.link_iff lookup early).mpr bad,k,n,rfl⟩

end Fir.Compiler.LinkCoverageGeneral
