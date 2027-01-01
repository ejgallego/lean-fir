module

public import Fir.Compiler.Contract

/-! # Exact binary refusal boundaries

The compiler may produce a size error at the resident linker or at the final
byte check. Neither the decoder nor a diagnostic string can forge a refusal.
These equivalences hold even outside the supported and accepted domain.
-/

@[expose] public section

namespace Fir.Compiler.BinaryHonesty
open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Compiler.Contract

variable {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
  {p : ImpureProgram} {es : Array Name} {k : TargetSizeLimit} {n : Nat}

theorem before_lookup :
    (binaryBackend lookup).compile p es = .error (.tooLarge k n) ↔
      compileBinaryArtifact p es = .error (.tooLarge k n) := by
  cases h : compileBinaryArtifact p es with
  | error e => simp only [binaryBackend, h, Bind.bind, Except.bind]
  | ok art =>
    simp only [binaryBackend, h, Bind.bind, Except.bind]
    split <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- First failure at the boundary of the resident linker. -/
def LinkRefusal (p : ImpureProgram) (es : Array Name) (k : TargetSizeLimit) (n : Nat) : Prop :=
  ∃ lowered, lowerWithTailCalls p = .ok lowered ∧
    ∃ early : k ≠ .binaryBytes,
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
          (es.map Symbol.binaryName)) (BinaryNames.prepare lowered) =
        .error (.linker (.tooLarge k n early))

private theorem report {e : ResidentPanicReport.Error} :
    binaryReportError e = .tooLarge k n ↔
    ∃ early : k ≠ .binaryBytes, e = .linker (.tooLarge k n early) := by
  cases e with
  | linker e =>
    cases e with
    | tooLarge k' n' hk =>
      simp only [binaryReportError, BinaryCompileError.tooLarge.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨hk,rfl⟩
      · rintro ⟨_,eq⟩; cases eq; exact ⟨rfl,rfl⟩
    | _ => simp [binaryReportError]
  | _ => simp [binaryReportError]

theorem artifact_iff :
    compileBinaryArtifact p es = .error (.tooLarge k n) ↔
      LinkRefusal p es k n ∨ (k = .binaryBytes ∧
        ∃ bytes, Encoded p es bytes ∧ n = bytes.size ∧ maxBinaryBytes < n) := by
  constructor
  · intro h
    unfold compileBinaryArtifact at h
    cases low : lowerWithTailCalls p with
    | error => simp [low, Except.mapError, Bind.bind, Except.bind] at h
    | ok src =>
      cases link : ResidentPanicReport.link { capacity := floorReportBytes }
          (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare src)
            (es.map Symbol.binaryName)) (BinaryNames.prepare src) with
      | error e =>
        simp only [low, link, Except.mapError, Bind.bind, Except.bind, Except.error.injEq] at h
        obtain ⟨early,rfl⟩ := report.mp h
        exact .inl ⟨src,low,early,link⟩
      | ok pair =>
        obtain ⟨linked, desc⟩ := pair
        simp only [low, link, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at h
        split at h <;> try (cases h; done)
        rename_i mem
        split at h <;> try (cases h; done)
        rename_i ops
        split at h <;> try (cases h; done)
        rename_i imps
        split at h <;> try (cases h; done)
        rename_i bytes enc
        split at h <;> try (cases h; done)
        rename_i large
        cases h
        exact .inr ⟨rfl, bytes, ⟨src, linked, desc, low, link, mem, ops, imps, enc⟩,
          rfl, Nat.lt_of_not_ge large⟩
  · rintro (⟨src,low,early,link⟩ | ⟨rfl,bytes,⟨src,linked,desc,low,link,mem,ops,imps,enc⟩,rfl,large⟩)
    · unfold compileBinaryArtifact
      simp only [low, link, Except.mapError, Bind.bind, Except.bind, binaryReportError]
    · unfold compileBinaryArtifact
      simp only [low, link, mem, ops, imps, Except.mapError, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, ↓reduceIte]
      split
      · rename_i _ bad; rw [enc] at bad; contradiction
      · rename_i bs ok
        cases Except.ok.inj (enc.symm.trans ok)
        simp only [Nat.not_le.mpr large, ↓reduceIte, binaryTooLargeError]

theorem binaryBytes_iff :
    (binaryBackend lookup).compile p es = .error (.tooLarge .binaryBytes n) ↔
      ∃ bytes, Encoded p es bytes ∧ n = bytes.size ∧ maxBinaryBytes < n := by
  rw [before_lookup, artifact_iff]
  simp [LinkRefusal]

theorem link_iff (early : k ≠ .binaryBytes) :
    (binaryBackend lookup).compile p es = .error (.tooLarge k n) ↔ LinkRefusal p es k n := by
  rw [before_lookup, artifact_iff]
  simp [early]

end Fir.Compiler.BinaryHonesty
