import Fir.Compiler.LinkCoverage.ExtNat

/-!
# Linking with all supported resident declarations

`NatCoverage.planned_cases` classifies the exact signatures admitted
by the binary backend. There is no additional external-family premise.
The separate core hypothesis constrains the runtime operations produced
by lowering. The final theorem accepts the decoder lemma already proved
in `FirTalos.Binary.BinaryScalarContract.binary_covers_of_linked_encode`,
without introducing a dependency from the compiler on Talos.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal

variable {Export Abi : Type} {lookupExport : ByteArray → Name → Option (Export × Abi)}
    {m : Spec.Module} {entry : Name} {entries : Array Name}

/-- Produce the actual lowering, linked module and encoding required by
the binary decoder theorem. The requested exports survive pruning. -/
theorem linked_encode_of_all_resident_validated (acc : Accepted m entry)
    (sup : ValidatedBinary m.program entries)
    (core : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    ∃ lowered linked desc bytes,
      lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
          (entries.map binaryName)) (BinaryNames.prepare lowered) = .ok (linked, desc) ∧
      linked.imports = #[] ∧ linked.memory.isSome = true ∧ linked.runtimeOperations.isEmpty = true ∧
      Fir.Wasm.Emit.encode linked = .ok bytes ∧ validateModule linked = .ok () ∧
      ∀ e ∈ entries, binaryName e ∈ linked.exports := by
  obtain ⟨_,lowered,linked,desc,_,low,link,valid,mem,ops,_,closed,exp⟩ :=
    link_ok_of_providers_validated NatCoverage.withArithmetic.suite acc sup.1 sup.1.2.1 sup.2
      (fun d hd attr he => NatCoverage.planned_cases (sup.2 d hd attr he)) core
  obtain ⟨bytes,enc,_⟩ := encode_ok_of_validated_closed valid closed mem
  exact ⟨lowered,linked,desc,bytes,low,link,closed,mem,ops,enc,valid,exp⟩

theorem linked_encode_of_all_resident_accepted (acc : Accepted m entry)
    (sup : (binaryBackend lookupExport).Supported m.program entries)
    (core : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    ∃ lowered linked desc bytes,
      lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
          (entries.map binaryName)) (BinaryNames.prepare lowered) = .ok (linked, desc) ∧
      linked.imports = #[] ∧ linked.memory.isSome = true ∧ linked.runtimeOperations.isEmpty = true ∧
      Fir.Wasm.Emit.encode linked = .ok bytes ∧ validateModule linked = .ok () ∧
      ∀ e ∈ entries, binaryName e ∈ linked.exports :=
  linked_encode_of_all_resident_validated acc (validatedBinary_of_supported sup) core

/-- Artifact coverage, including the format-size refusal, for arbitrary
mixtures of supported resident imports and core-linkable operations. -/
theorem compileBinaryArtifact_ok_of_all_resident_accepted (acc : Accepted m entry)
    (sup : (binaryBackend lookupExport).Supported m.program entries)
    (core : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    (∃ artifact,
      compileBinaryArtifact m.program entries = .ok artifact ∧
      validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, compileBinaryArtifact m.program entries = .error (binaryTooLargeError n) :=
  compileBinaryArtifact_ok_of_providers_accepted NatCoverage.withArithmetic.suite
    acc sup.1 sup.1.2.1 sup.2 (fun d hd attr he => NatCoverage.planned_cases (sup.2 d hd attr he)) core

/-- Straight-line named calls need no hypothesis about lowering, and
may use any of the declarations admitted by the binary backend. -/
theorem compileBinaryArtifact_ok_of_all_direct_calls (acc : Accepted m entry)
    (sup : (binaryBackend lookupExport).Supported m.program entries)
    (code : ∀ d ∈ m.program.decls, ∀ body, d.value = .code body → DirectCalls.Code body) :
    (∃ artifact,
      compileBinaryArtifact m.program entries = .ok artifact ∧
      validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, compileBinaryArtifact m.program entries = .error (binaryTooLargeError n) :=
  compileBinaryArtifact_ok_of_all_resident_accepted acc sup (DirectCalls.core code)

/-- Interface to the Tier 3 decoder proof. The first premise is the
remaining lowering obligation, quantified over the domain of `Covers`. -/
theorem covers_binaryBackend_of_core_and_linked_encode
    (lookup : ByteArray → Name → Option (Export × Abi))
    (core : ∀ (m : Spec.Module) (entry : Name) (entries : Array Name),
      Accepted m entry → (binaryBackend lookup).Supported m.program entries → entry ∈ entries →
      ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw)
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
  obtain ⟨_,_,_,_,low,link,closed,mem,ops,enc,_⟩ :=
    linked_encode_of_all_resident_accepted acc sup (core m entry entries acc sup req)
  rcases decode low link closed mem ops enc req with ⟨art,_⟩ | refusal
  · exact .inl ⟨art,trivial⟩
  · exact .inr refusal

namespace EarlyWitness

private def tagDecl : LCNF.Decl .impure := {
  name := `getObjTagNat
  levelParams := []
  type := LCNF.ImpureType.tagged
  params := #[{ fvarId := ⟨`type⟩, binderName := `type, type := LCNF.ImpureType.erased, borrow := false },
              { fvarId := ⟨`input⟩, binderName := `input, type := LCNF.ImpureType.tobject, borrow := true }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def panicDecl : LCNF.Decl .impure := {
  name := `panicCore
  levelParams := []
  type := LCNF.ImpureType.tobject
  params := #[{ fvarId := ⟨`type⟩, binderName := `type, type := LCNF.ImpureType.erased, borrow := false },
              { fvarId := ⟨`fallback⟩, binderName := `fallback, type := LCNF.ImpureType.tobject, borrow := true },
              { fvarId := ⟨`message⟩, binderName := `message, type := LCNF.ImpureType.object, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def mainCode : LCNF.Code .impure :=
  .let { fvarId := ⟨`tag⟩, binderName := `tag, type := LCNF.ImpureType.tagged,
         value := .fap `getObjTagNat #[.erased, .fvar ⟨`x⟩] }
    (.let { fvarId := ⟨`result⟩, binderName := `result, type := LCNF.ImpureType.tobject,
            value := .fap `panicCore #[.erased, .fvar ⟨`tag⟩, .fvar ⟨`msg⟩] }
      (.return ⟨`result⟩))

private def mainDecl : LCNF.Decl .impure := {
  name := `main
  levelParams := []
  type := LCNF.ImpureType.tobject
  params := #[{ fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true },
              { fvarId := ⟨`msg⟩, binderName := `msg, type := LCNF.ImpureType.object, borrow := false }]
  value := .code mainCode
  inlineAttr? := none }

private def program : ImpureProgram := { decls := #[tagDecl, panicDecl, mainDecl] }

private def exampleModule : Spec.Module := Spec.Module.ofProgram program (metadata := fun _ => {})

private theorem bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

private theorem bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

/-- The borrowed object is inspected and its tag serves as the fallback
result of the reporting call. Both providers occur in the same caller. -/
theorem tagReport_compiles
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted exampleModule `main ∧
    (binaryBackend lookupExport).Supported exampleModule.program #[`main] ∧
    ((∃ artifact,
      compileBinaryArtifact exampleModule.program #[`main] = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ maxBinaryBytes ∧
      binaryName `main ∈ artifact.linked.exports) ∨
    ∃ n, compileBinaryArtifact exampleModule.program #[`main] = .error (binaryTooLargeError n)) := by
  have hHygAll : ∀ d ∈ program.decls, ImpureHygiene.declHygienic d = true := by
    intro d hd
    simp only [program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;>
      simp [ImpureHygiene.declHygienic, tagDecl, panicDecl, mainDecl, mainCode, ImpureHygiene.paramIds,
        ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
        bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
        ImpureHygiene.argsScoped, ImpureHygiene.argScoped,
        LCNF.ImpureType.object, LCNF.ImpureType.tobject, LCNF.ImpureType.erased] <;> decide +kernel
  have hU : erasedOnlyParameter program mainDecl
      { fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } = false := by
    have used : fvarUsesOnlyAtErasedParameters program ⟨`x⟩ mainCode = false := by
      unfold mainCode
      apply directExternalUseBlocksUniversalErasure (name := `getObjTagNat)
        (args := #[.erased, .fvar ⟨`x⟩]) (target := tagDecl)
        (param := { fvarId := ⟨`input⟩, binderName := `input, type := LCNF.ImpureType.tobject, borrow := true })
        rfl rfl ⟨_, rfl⟩ _ rfl
      simp [tagDecl]
    simp only [erasedOnlyParameter, mainDecl, used, Bool.false_and, Bool.and_false]
  have hParams : addSupportedDeclarationParams? program mainDecl =
      some [(⟨`msg⟩, .object), (⟨`x⟩, .tobject)] := by
    have hu : declarationParamKind? program mainDecl
        { fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } = some .tobject := by
      simp only [declarationParamKind?, hU, Bool.false_eq_true, ↓reduceIte]
      rfl
    unfold addSupportedDeclarationParams?
    rw [← Array.foldlM_toList]
    simp only [mainDecl] at hu ⊢
    simp only [List.foldlM_cons, List.foldlM_nil, hu]
    rfl
  have hUnref : Unrefined.unrefined exampleModule `main = true := by
    apply Unrefined.unrefined_of_program
    intro d hd p hp
    simp only [exampleModule, Spec.Module.ofProgram, program,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp only [tagDecl, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
    · simp only [panicDecl, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
    · simp only [mainDecl, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hU
      · rfl
  have hMod : Spec.checkModule .bits32 exampleModule = true := by
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC program = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']; exact hHygAll
      · rw [Array.all_eq_true']; intro d hd
        simp only [program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> decide +kernel
    simp only [Spec.checkModule, exampleModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']; intro d hd
    simp only [program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel
  have hAcc : Accepted exampleModule `main := by
    refine ⟨?_, hUnref⟩
    unfold Spec.checkTier1Wide
    cases h1 : Spec.checkTier1Closures .bits32 exampleModule `main with
    | ok _ => rfl
    | error _ =>
        simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hCert : (Spec.RC.certifyClosures true .bits32 exampleModule `main).isOk = true := by
          decide +kernel
        cases hC1 : Spec.RC.certifyClosures true .bits32 exampleModule `main with
        | ok _ => rfl
        | error _ => simp [hC1, Except.isOk, Except.toBool] at hCert
  have hWasmSup : Fir.Wasm.WasmSupported program := by
    unfold Fir.Wasm.WasmSupported Fir.Wasm.supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    have hH := hHygAll d hd
    simp only [program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
      <;> simp only [Fir.Wasm.supportedDecl, hH, hParams] <;> decide +kernel
  have hSupEntries : SupportedEntries exampleModule.program #[`main] := by
    refine ⟨hWasmSup, by decide +kernel, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_singleton] at he; subst he
    exact ⟨mainDecl, by simp [exampleModule, Spec.Module.ofProgram, program], rfl, _, rfl⟩
  have hResExt : ∀ d ∈ exampleModule.program.decls, ∀ attr,
      d.value = .extern attr → Fir.Compiler.Contract.residentExtern d = true := by
    intro d hd attr hV
    simp only [exampleModule, Spec.Module.ofProgram, program,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · cases hV
  have hCode : ∀ d ∈ exampleModule.program.decls, ∀ code, d.value = .code code →
      DirectCalls.Code code := by
    intro d hd code hV
    simp only [exampleModule, Spec.Module.ofProgram, program,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · cases hV
    · cases hV
    · change LCNF.DeclValue.code mainCode = LCNF.DeclValue.code code at hV
      cases hV
      exact .call rfl rfl rfl (.call rfl rfl rfl (.ret _))
  have hSup : (binaryBackend lookupExport).Supported exampleModule.program #[`main] :=
    ⟨validatedEntries_of_supported hSupEntries, hResExt⟩
  refine ⟨hAcc, hSup, ?_⟩
  rcases compileBinaryArtifact_ok_of_all_direct_calls hAcc hSup hCode with
    ⟨art, ok, valid, imp, rt, mem, size, exports⟩ | tooLarge
  · exact .inl ⟨art, ok, valid, imp, rt, mem, size, exports _ (by simp)⟩
  · exact .inr tooLarge

end EarlyWitness
end Fir.Compiler.LinkCoverageGeneral
