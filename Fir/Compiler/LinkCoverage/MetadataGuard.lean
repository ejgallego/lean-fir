import Fir.Compiler.LinkCoverage.MetadataBounds

/-!
# Historical Option C experiment on the widened domain

This guarded comparison backend keeps its own diagnostic. The real binary
backend never invokes the preflight or recognizes a diagnostic string.
-/

namespace Fir.Compiler.LinkCoverageGeneral.MetadataGuard
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal

/-- A distinct diagnostic for a failure before any binary was encoded. -/
def metadataTooLargeError : BinaryCompileError :=
  .other "binary metadata exceeds supported 32-bit limits"

theorem messages_ne (n : Nat) : binaryTooLargeError n ≠ metadataTooLargeError := by simp [binaryTooLargeError, metadataTooLargeError]

def preflight (program : ImpureProgram) : Except BinaryCompileError Unit := do
  let source ← (lowerWithTailCalls program).mapError .other
  unless Metadata.fits (BinaryNames.prepare source) do throw metadataTooLargeError

/-- The factorization is an equality for *all* programs, including lowering
failures. The right-hand side runs the lowerer once. -/
theorem insertion (program : ImpureProgram) (entries : Array Name) :
    (do preflight program; compileBinaryArtifact program entries) =
    (do
      let source ← (lowerWithTailCalls program).mapError .other
      let module := Fir.Wasm.Emit.BinaryNames.prepare source
      unless Metadata.fits module do throw metadataTooLargeError
      let exports := entries.map Fir.Wasm.Symbol.binaryName
      let (linked,_) ← Fir.Wasm.Emit.ResidentPanicReport.link { capacity := floorReportBytes }
        (Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy module exports) module
        |>.mapError binaryReportError
      unless linked.memory.isSome do throw (.other "module without resident linear memory")
      unless linked.runtimeOperations.isEmpty do throw (.other "unlinked runtime operations")
      unless linked.imports.all (·.operation?.isNone) do throw (.other "private runtime imports")
      match hEnc : Fir.Wasm.Emit.encode linked with
      | .error e => throw (.other (reprStr e))
      | .ok bytes =>
        if bytes.size ≤ maxBinaryBytes then
          return ⟨bytes, linked, source, hEnc⟩
        else
          throw (binaryTooLargeError bytes.size)) := by
  unfold preflight compileBinaryArtifact
  cases h : lowerWithTailCalls program with
  | error => rfl
  | ok source =>
    simp only [Except.mapError, Bind.bind, Except.bind]
    cases Metadata.fits (BinaryNames.prepare source) <;> rfl

variable {Export Abi : Type} {lookup : ByteArray → Name → Option (Export × Abi)}
    {m : Spec.Module} {entry : Name} {entries : Array Name} {raw src : Fir.Wasm.Module}

/-- The proposed backend keeps the lookup and supported domain. It accepts
exactly the existing encoded-size message and the new metadata message. -/
def backend (lookup : ByteArray → Name → Option (Export × Abi)) : TargetBackend .bits32 :=
  { binaryBackend lookup with
    compile := fun program entries => do
      preflight program
      (binaryBackend lookup).compile program entries
    tooLarge := fun e => (binaryBackend lookup).tooLarge e ∨ e = metadataTooLargeError }

/-- The same guarded compiler, with the executable validation domain in place
of the local closure-flow restriction. No change to compilation or lookup. -/
def validatedBackend (lookup : ByteArray → Name → Option (Export × Abi)) : TargetBackend .bits32 :=
  { backend lookup with Supported := ValidatedBinary }

theorem supported_inclusion {p : ImpureProgram}
    (h : (backend lookup).Supported p entries) :
    (validatedBackend lookup).Supported p entries :=
  validatedBinary_of_supported (lookup := lookup) h

/-- Factoring out the guard commutes with the backend export checks. -/
theorem compile (lookup : ByteArray → Name → Option (Export × Abi))
    (program : ImpureProgram) (entries : Array Name) :
    (backend lookup).compile program entries =
    (do
      let art ← (do preflight program; compileBinaryArtifact program entries)
      if entries.all (fun e => (lookup art.bytes (binaryName e)).isSome) then return art
      else throw (.other "missing requested export in decoded .wasm binary")) := by
  cases h : preflight program <;> simp only [backend, binaryBackend, h, Bind.bind, Except.bind]
  rfl

/-- No hypothesis about the source or linker is required for this refusal. -/
theorem rejected {p : ImpureProgram}
    (tail : lowerWithTailCalls p = .ok src)
    (bad : Metadata.fits (BinaryNames.prepare src) = false) :
    preflight p = .error metadataTooLargeError := by
  simp only [preflight, tail, Except.mapError, Bind.bind, Except.bind, bad]
  rfl

theorem passes {p : ImpureProgram}
    (tail : lowerWithTailCalls p = .ok src)
    (good : Metadata.fits (BinaryNames.prepare src) = true) :
    preflight p = .ok () := by
  simp only [preflight, tail, Except.mapError, Bind.bind, Except.bind, good]
  rfl

/-- For admitted inputs the guard rejects exactly the residual cases of the
core proof. -/
theorem classified_validated (acc : Accepted m entry)
    (sup : (validatedBackend lookup).Supported m.program entries)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    (CoreCoverage.Widths raw ∧ preflight m.program = .ok ()) ∨
    (¬CoreCoverage.Widths raw ∧ preflight m.program = .error metadataTooLargeError) := by
  obtain ⟨_, src, _, _, tail, _⟩ := GeneralCoverage.lowerWithTailCalls_ok_of_validatedEntries acc sup.1
  have iff : Metadata.fits (BinaryNames.prepare src) = true ↔ CoreCoverage.Widths raw := by
    rw [Metadata.linker_input_validated acc sup.1.1 low tail, CoreCoverage.core_iff_widths_validated acc sup.1.1 low]
  cases h : Metadata.fits (BinaryNames.prepare src) with
  | false => exact .inr ⟨fun fit => Bool.false_ne_true (h.symm.trans (iff.mpr fit)),rejected tail h⟩
  | true => exact .inl ⟨iff.mp h,passes tail h⟩

/-- Every failure of the width premise is reported as a metadata refusal.
No entry membership is needed. -/
theorem refusal_validated (acc : Accepted m entry)
    (sup : (validatedBackend lookup).Supported m.program entries)
    (low : Fir.Wasm.lower m.program = .ok raw) (bad : ¬CoreCoverage.Widths raw) :
    (do preflight m.program; compileBinaryArtifact m.program entries) =
      .error metadataTooLargeError := by
  rcases classified_validated acc sup low with ⟨fit,_⟩ | ⟨_,fail⟩
  · exact (bad fit).elim
  · rw [fail]; rfl

/-- Export lookup does not run on the rejection path. -/
theorem backend_refusal_validated (acc : Accepted m entry)
    (sup : (validatedBackend lookup).Supported m.program entries)
    (low : Fir.Wasm.lower m.program = .ok raw) (bad : ¬CoreCoverage.Widths raw) :
    (backend lookup).compile m.program entries = .error metadataTooLargeError := by
  rw [compile]
  erw [refusal_validated acc sup low bad]
  rfl

/-- Even on unsupported inputs the guard cannot create a new successful
compilation or alter any successful artifact. -/
theorem success_iff {p : ImpureProgram} {art : BinaryArtifact} :
    (backend lookup).compile p entries = .ok art ↔
      preflight p = .ok () ∧ (binaryBackend lookup).compile p entries = .ok art := by
  change (do preflight p; (binaryBackend lookup).compile p entries) = .ok art ↔ _
  cases preflight p <;> simp [Bind.bind, Except.bind]
  rfl

/-- The actual run reached the encoder with a closed resident module and
produced these exact bytes. This includes every check before the size test. -/
def Encoded (p : ImpureProgram) (es : Array Name) (bytes : ByteArray) : Prop :=
  ∃ lowered linked desc,
    lowerWithTailCalls p = .ok lowered ∧
    Metadata.fits (BinaryNames.prepare lowered) = true ∧
    ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
        (es.map binaryName)) (BinaryNames.prepare lowered) = .ok (linked, desc) ∧
    linked.imports = #[] ∧ linked.memory.isSome = true ∧ linked.runtimeOperations.isEmpty = true ∧
    Fir.Wasm.Emit.encode linked = .ok bytes

/-- All admitted inputs take one of these paths, independently of export lookup. -/
theorem paths_validated (acc : Accepted m entry)
    (sup : (validatedBackend lookup).Supported m.program entries) :
    (∃ bytes, Encoded m.program entries bytes) ∨
    ((∃ lowered, lowerWithTailCalls m.program = .ok lowered ∧
      Metadata.fits (BinaryNames.prepare lowered) = false) ∧
      (backend lookup).compile m.program entries = .error metadataTooLargeError) := by
  obtain ⟨raw,low⟩ := GeneralCoverage.lower_ok_of_validated sup.1.1
  rcases classified_validated acc sup low with ⟨fit,_⟩ | ⟨bad,fail⟩
  · have core : ∀ r, Fir.Wasm.lower m.program = .ok r → CoreLinkableModule r := by
      intro r h
      cases Except.ok.inj (low.symm.trans h)
      exact CoreCoverage.core_validated acc sup.1.1 low fit
    obtain ⟨lowered,linked,desc,bytes,tail,link,closed,mem,ops,enc,_⟩ :=
      linked_encode_of_all_resident_validated acc sup core
    have good := (Metadata.linker_input_validated acc sup.1.1 low tail).mpr (core raw low)
    exact .inl ⟨bytes,lowered,linked,desc,tail,good,link,closed,mem,ops,enc⟩
  · obtain ⟨_,lowered,_,_,tail,_⟩ := GeneralCoverage.lowerWithTailCalls_ok_of_validatedEntries acc sup.1
    refine .inr ⟨⟨lowered,tail,?_⟩,backend_refusal_validated acc sup low bad⟩
    cases chk : Metadata.fits (BinaryNames.prepare lowered) with
    | false => rfl
    | true =>
      have pass := passes tail chk
      rw [fail] at pass
      contradiction

/-- Once the encoder has succeeded, the only possible artifact refusal
is the original size check on the bytes it actually produced. -/
private theorem encoded_error_iff {p : ImpureProgram} {bytes : ByteArray} {err : BinaryCompileError}
    (run : Encoded p entries bytes) :
    (do preflight p; compileBinaryArtifact p entries) = .error err ↔
      err = binaryTooLargeError bytes.size ∧ maxBinaryBytes < bytes.size := by
  obtain ⟨lowered,linked,_,tail,good,link,closed,mem,ops,enc⟩ := run
  rw [passes tail good]
  change compileBinaryArtifact p entries = .error err ↔ _
  have imps : linked.imports.all (·.operation?.isNone) = true := by simp [closed]
  unfold compileBinaryArtifact
  simp only [tail, link, mem, ops, imps, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, ↓reduceIte]
  split
  · rename_i e h
    rw [enc] at h
    contradiction
  · rename_i bs h
    have eq := Except.ok.inj (enc.symm.trans h)
    subst bytes
    by_cases small : bs.size ≤ maxBinaryBytes
    · simp [small, Nat.not_lt_of_ge small]
    · simp [small, Nat.lt_of_not_ge small, eq_comm]

/-- Every artifact error on the admitted domain has an exact cause, and
each cause suffices. No comparison involving the linker printer is needed. -/
theorem artifact_error_iff_validated {err : BinaryCompileError} (acc : Accepted m entry)
    (sup : (validatedBackend lookup).Supported m.program entries) :
    (do preflight m.program; compileBinaryArtifact m.program entries) = .error err ↔
    (∃ bytes, err = binaryTooLargeError bytes.size ∧
      Encoded m.program entries bytes ∧ maxBinaryBytes < bytes.size) ∨
    (err = metadataTooLargeError ∧ ∃ lowered, lowerWithTailCalls m.program = .ok lowered ∧
      Metadata.fits (BinaryNames.prepare lowered) = false) := by
  constructor
  · intro fail
    rcases paths_validated acc sup with ⟨bytes,run⟩ | ⟨⟨src,tail,bad⟩,_⟩
    · obtain ⟨msg,large⟩ := (encoded_error_iff run).mp fail
      exact .inl ⟨bytes,msg,run,large⟩
    · rw [rejected tail bad] at fail
      exact .inr ⟨(Except.error.inj fail).symm,src,tail,bad⟩
  · rintro (⟨bytes,msg,run,large⟩ | ⟨rfl,src,tail,bad⟩)
    · exact (encoded_error_iff run).mpr ⟨msg,large⟩
    · rw [rejected tail bad]
      rfl

/-- Export lookup can introduce only its own distinct error. -/
private theorem before_lookup {p : ImpureProgram} {err : BinaryCompileError}
    (different : err ≠ .other "missing requested export in decoded .wasm binary") :
    (backend lookup).compile p entries = .error err ↔
      (do preflight p; compileBinaryArtifact p entries) = .error err := by
  rw [compile]
  cases result : (do preflight p; compileBinaryArtifact p entries) with
  | error =>
    erw [result]
    rfl
  | ok art =>
    erw [result]
    simp only [Bind.bind, Except.bind]
    by_cases found : entries.all (fun e => (lookup art.bytes (binaryName e)).isSome) = true
    · erw [ite_eq_left found]
      rfl
    · erw [ite_eq_right found]
      exact iff_of_false (fun h => different (Except.error.inj h).symm) (by intro h; cases h)

/-- On the domain of `Covers`, an encoded-size refusal occurs exactly when
the actual linked module was encoded and exceeded 256 MiB. No decoder premise
or assumption that the entry was requested is necessary. -/
theorem binaryTooLarge_iff_validated (n : Nat) (acc : Accepted m entry)
    (sup : (validatedBackend lookup).Supported m.program entries) :
    (validatedBackend lookup).compile m.program entries = .error (binaryTooLargeError n) ↔
      ∃ bytes, Encoded m.program entries bytes ∧ n = bytes.size ∧ maxBinaryBytes < bytes.size := by
  change (backend lookup).compile m.program entries = .error (binaryTooLargeError n) ↔ _
  rw [before_lookup (by intro h; cases h), artifact_error_iff_validated acc sup]
  simp [binaryTooLargeError,metadataTooLargeError,and_left_comm]

/-- A metadata refusal occurs exactly when the test on the prepared linker
input fails. In particular it cannot report an encoded-size failure. -/
theorem metadataTooLarge_iff_validated (acc : Accepted m entry)
    (sup : (validatedBackend lookup).Supported m.program entries) :
    (validatedBackend lookup).compile m.program entries = .error metadataTooLargeError ↔
      ∃ lowered, lowerWithTailCalls m.program = .ok lowered ∧
        Metadata.fits (BinaryNames.prepare lowered) = false := by
  change (backend lookup).compile m.program entries = .error metadataTooLargeError ↔ _
  rw [before_lookup (by decide +kernel), artifact_error_iff_validated acc sup]
  simp [binaryTooLargeError,metadataTooLargeError]

/-- The guarded backend satisfies the original `Covers` statement using the
existing binary decoder lemma. All linker premises are discharged here. -/
theorem covers_validated (lookup : ByteArray → Name → Option (Export × Abi))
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
    Covers (validatedBackend lookup) := by
  intro m entry entries acc sup req
  rcases paths_validated acc sup with ⟨bytes,lowered,linked,desc,tail,good,link,closed,mem,ops,enc⟩ | ⟨_,fail⟩
  · have pass := passes tail good
    rcases decode tail link closed mem ops enc req with ⟨art,_⟩ | ⟨e,failed,large⟩
    · exact .inl ⟨⟨art.artifact,art.exportSymbol,art.abi,
        success_iff.mpr ⟨pass,art.compiled⟩,art.exported⟩,trivial⟩
    · refine .inr ⟨e,?_,Or.inl large⟩
      change (do preflight m.program; (binaryBackend lookup).compile m.program entries) = .error e
      rw [pass]
      exact failed
  · exact .inr ⟨metadataTooLargeError,fail,Or.inr rfl⟩

/-! The original guarded backend remains covered by inclusion. -/

theorem classified (acc : Accepted m entry)
    (sup : (binaryBackend lookup).Supported m.program entries)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    (CoreCoverage.Widths raw ∧ preflight m.program = .ok ()) ∨
    (¬CoreCoverage.Widths raw ∧ preflight m.program = .error metadataTooLargeError) :=
  classified_validated (lookup := lookup) acc (validatedBinary_of_supported sup) low

theorem refusal (acc : Accepted m entry)
    (sup : (binaryBackend lookup).Supported m.program entries)
    (low : Fir.Wasm.lower m.program = .ok raw) (bad : ¬CoreCoverage.Widths raw) :
    (do preflight m.program; compileBinaryArtifact m.program entries) =
      .error metadataTooLargeError :=
  refusal_validated (lookup := lookup) acc (validatedBinary_of_supported sup) low bad

theorem backend_refusal (acc : Accepted m entry)
    (sup : (binaryBackend lookup).Supported m.program entries)
    (low : Fir.Wasm.lower m.program = .ok raw) (bad : ¬CoreCoverage.Widths raw) :
    (backend lookup).compile m.program entries = .error metadataTooLargeError :=
  backend_refusal_validated (lookup := lookup) acc (validatedBinary_of_supported sup) low bad

theorem paths (acc : Accepted m entry)
    (sup : (binaryBackend lookup).Supported m.program entries) :
    (∃ bytes, Encoded m.program entries bytes) ∨
    ((∃ lowered, lowerWithTailCalls m.program = .ok lowered ∧
      Metadata.fits (BinaryNames.prepare lowered) = false) ∧
      (backend lookup).compile m.program entries = .error metadataTooLargeError) :=
  paths_validated (lookup := lookup) acc (validatedBinary_of_supported sup)

theorem artifact_error_iff {err : BinaryCompileError} (acc : Accepted m entry)
    (sup : (binaryBackend lookup).Supported m.program entries) :
    (do preflight m.program; compileBinaryArtifact m.program entries) = .error err ↔
    (∃ bytes, err = binaryTooLargeError bytes.size ∧
      Encoded m.program entries bytes ∧ maxBinaryBytes < bytes.size) ∨
    (err = metadataTooLargeError ∧ ∃ lowered, lowerWithTailCalls m.program = .ok lowered ∧
      Metadata.fits (BinaryNames.prepare lowered) = false) :=
  artifact_error_iff_validated (lookup := lookup) acc (validatedBinary_of_supported sup)

theorem binaryTooLarge_iff (n : Nat) (acc : Accepted m entry)
    (sup : (binaryBackend lookup).Supported m.program entries) :
    (backend lookup).compile m.program entries = .error (binaryTooLargeError n) ↔
      ∃ bytes, Encoded m.program entries bytes ∧ n = bytes.size ∧ maxBinaryBytes < bytes.size :=
  binaryTooLarge_iff_validated (lookup := lookup) n acc (validatedBinary_of_supported sup)

theorem metadataTooLarge_iff (acc : Accepted m entry)
    (sup : (binaryBackend lookup).Supported m.program entries) :
    (backend lookup).compile m.program entries = .error metadataTooLargeError ↔
      ∃ lowered, lowerWithTailCalls m.program = .ok lowered ∧
        Metadata.fits (BinaryNames.prepare lowered) = false :=
  metadataTooLarge_iff_validated (lookup := lookup) acc (validatedBinary_of_supported sup)

theorem covers (lookup : ByteArray → Name → Option (Export × Abi))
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
    Covers (backend lookup) := by
  intro m entry entries acc sup req
  rcases covers_validated lookup decode m entry entries acc (supported_inclusion sup) req with
    ⟨art,_⟩ | size
  · exact .inl ⟨⟨art.artifact, art.exportSymbol, art.abi, art.compiled, art.exported⟩, trivial⟩
  · exact .inr size

end Fir.Compiler.LinkCoverageGeneral.MetadataGuard
