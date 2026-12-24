import Batteries.Tactic.OpenPrivate
import Fir.Compiler.Contract
import FirTalos.Binary.ClosedBinary
import FirTalos.Binary.RoundTrip
import FirTalos.ConcreteDeclarationValidation

set_option autoImplicit false

namespace FirTalos.Binary.CompilerImports

open Fir.Wasm Fir.Wasm.Emit FirTalos.Binary.BinaryRoundTrip
open WasmBinaryDecoder
open FirTalos.Binary.BinaryRoundTrip.ClosedBinary
open private functionEncodeContext IndexAgreement from FirTalos.Binary.RoundTrip
open private Context from Fir.Wasm.Emit.Binary
open private checkPostconditions from Fir.Wasm.Emit.ResidentLinker
open private encodeCore from Fir.Wasm.Emit.Binary
open private EncodeIndex EncodeIndex.functionTargets buildEncodeIndex encodeExport
  from Fir.Wasm.Emit.Binary
open private validateOutput from Fir.Wasm.Emit.ResidentPanicReport
open private throw_eq_error from Fir.Wasm.Emit.ResidentPanicReport

def decodedImportNames (parseName : String → Lean.Name) (bytes : ByteArray) : List Lean.Name :=
  match decodeWasmModule bytes with
  | .error _ => []
  | .ok module => module.imports.map fun import_ => parseName import_.name

theorem checkPostconditions_noImports
    (policy : ResidentLinker.Policy) (module : Fir.Wasm.Module)
    (zero : policy.requireZeroImports = true)
    (success : checkPostconditions policy module = .ok ()) :
    module.imports = #[] := by
  by_cases importsEmpty : module.imports = #[]
  · exact importsEmpty
  · cases valid : Fir.Wasm.validateModule module with
    | error error => simp [checkPostconditions, valid, Bind.bind, Except.bind] at success
    | ok _ =>
      by_cases resident : policy.requireResidentMemory &&
          module.memory != some Fir.Wasm.Emit.ResidentRuntime.residentMemory
      · simp [checkPostconditions, valid, resident, Bind.bind, Except.bind] at success
      · simp [checkPostconditions, valid, resident, zero, importsEmpty,
          Bind.bind, Except.bind] at success

theorem decodedImports_eq_sourceImports_of_roundTrip
    (source : Fir.Wasm.Module) (adapted : FirTalos.AdaptedModule)
    (valid : Fir.Wasm.validateModule source = .ok ())
    (adapt : FirTalos.adapt source = .ok adapted)
    (indices : ModuleIndexAgreement source) (fits : ModuleInstructionsFit source)
    (bounds : ModuleByteBounds source)
    (data : source.dataSegments = #[] ∨ source.memory.isSome) :
    ∃ bytes decoded, Fir.Wasm.Emit.encodeValidated source = .ok bytes ∧
      decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = source.imports.toList.map FirTalos.importDecl := by
  obtain ⟨bytes, decoded, encoded, _, decodedOk, importEq, _, _, _⟩ :=
    FirTalos.Binary.BinaryRoundTrip.decodeModule_encodeValidated
      source adapted valid adapt indices fits bounds data
  obtain ⟨_, _, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapt
  have adaptedImports : adapted.wasmModule.imports = source.imports.toList.map FirTalos.importDecl := by
    simp only [layout]
  refine ⟨bytes, decoded, encoded, decodedOk, ?_⟩
  rw [importEq, adaptedImports]

theorem decodedImports_empty_of_roundTrip
    (source : Fir.Wasm.Module) (adapted : FirTalos.AdaptedModule)
    (valid : Fir.Wasm.validateModule source = .ok ())
    (adapt : FirTalos.adapt source = .ok adapted)
    (indices : ModuleIndexAgreement source) (fits : ModuleInstructionsFit source)
    (bounds : ModuleByteBounds source)
    (data : source.dataSegments = #[] ∨ source.memory.isSome)
    (sourceImports : source.imports = #[]) :
    ∃ bytes decoded, Fir.Wasm.Emit.encodeValidated source = .ok bytes ∧
      decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] := by
  obtain ⟨bytes, decoded, encoded, decodedOk, importEq⟩ :=
    decodedImports_eq_sourceImports_of_roundTrip source adapted valid adapt indices fits bounds data
  refine ⟨bytes, decoded, encoded, decodedOk, ?_⟩
  rw [importEq, sourceImports]
  simp

theorem encode_eq_encodeValidated_of_valid (source : Fir.Wasm.Module)
    (valid : Fir.Wasm.validateModule source = .ok ()) :
    Fir.Wasm.Emit.encode source = Fir.Wasm.Emit.encodeValidated source := by
  unfold Fir.Wasm.Emit.encode Fir.Wasm.Emit.encodeValidated
  simp [encodeCore, valid, Bind.bind, Except.bind]

theorem encode_success_valid (source : Fir.Wasm.Module) (bytes : ByteArray)
    (encoded : Fir.Wasm.Emit.encode source = .ok bytes) :
    Fir.Wasm.validateModule source = .ok () := by
  unfold Fir.Wasm.Emit.encode at encoded
  cases valid : Fir.Wasm.validateModule source with
  | error error =>
      simp [encodeCore, valid, Bind.bind, Except.bind] at encoded
  | ok _ => simp

private theorem list_mapM_ok_of_mem {α β ε : Type} (f : α → Except ε β)
    {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    ∀ x ∈ xs, ∃ y, f x = .ok y := by
  induction xs generalizing ys with
  | nil => intro x member; cases member
  | cons head tail ih =>
      simp only [List.mapM_cons, Bind.bind, Except.bind] at ok
      cases headResult : f head with
      | error error => simp [headResult] at ok
      | ok headValue =>
          cases tailResult : tail.mapM f with
          | error error => simp [headResult, tailResult] at ok
          | ok tailValues =>
              intro x member
              rcases List.mem_cons.mp member with same | member
              · subst x
                exact ⟨headValue, headResult⟩
              · exact ih tailResult x member

private theorem encode_success_exports_haveIndex (source : Fir.Wasm.Module)
    (bytes : ByteArray) (encoded : Fir.Wasm.Emit.encode source = .ok bytes) :
    ∀ name ∈ source.exports.toList,
      (EncodeIndex.functionTargets (buildEncodeIndex source)).get? name ≠ none := by
  unfold Fir.Wasm.Emit.encode at encoded
  cases validation : Fir.Wasm.validateModule source with
  | error error =>
      simp [encodeCore, validation, Bind.bind, Except.bind] at encoded
  | ok _ =>
      cases exports : source.exports.toList.mapM
          (encodeExport (buildEncodeIndex source)) with
      | error error =>
          simp [encodeCore, validation, exports, Bind.bind, Except.bind] at encoded
      | ok rows =>
          intro name member
          obtain ⟨row, rowOk⟩ := list_mapM_ok_of_mem
            (encodeExport (buildEncodeIndex source)) exports name member
          unfold encodeExport at rowOk
          cases target : (EncodeIndex.functionTargets (buildEncodeIndex source)).get? name with
          | none =>
              rw [target] at rowOk
              simp at rowOk
          | some _ => simp

/-- Validation gives unique declaration names; successful encoding confirms
each export is indexed. Together with the closed lookup proof this yields
agreement between encoder and adapter order. -/
theorem moduleIndexAgreement_of_valid_closed (source : Fir.Wasm.Module)
    (valid : Fir.Wasm.validateModule source = .ok ()) (closed : source.imports = #[])
    (bytes : ByteArray) (encoded : Fir.Wasm.Emit.encode source = .ok bytes) :
    ModuleIndexAgreement source := by
  have allNames := FirTalos.Concrete.declarationNames_nodup_of_validateModule valid
  have distinct : (source.functions.toList.map Fir.Wasm.Function.name).Nodup := by
    have suffix := (List.nodup_append.mp allNames).2.1
    simpa using suffix
  obtain ⟨callAgreement, functionAgreement⟩ := closedLookups source closed distinct
  constructor
  · intro fn fnMember
    constructor
    · intro id
      simpa [functionEncodeContext] using localLookup fn id
    · intro target
      simpa [functionEncodeContext] using callAgreement target
  · intro name nameMember
    have tableFound := encode_success_exports_haveIndex source bytes encoded name nameMember
    have findFound : source.functions.findIdx? (·.name == name) ≠ none := by
      intro findNone
      apply tableFound
      rw [functionAgreement name, findNone]
    cases found : source.functions.findIdx? (·.name == name) with
    | none =>
        exact False.elim (findFound found)
    | some index =>
        refine ⟨index, rfl, ?_⟩
        simpa [closed, found] using functionAgreement name

theorem encodedClosedModule_decodes_withoutImports
    (source : Fir.Wasm.Module) (adapted : FirTalos.AdaptedModule)
    (valid : Fir.Wasm.validateModule source = .ok ())
    (adapt : FirTalos.adapt source = .ok adapted)
    (indices : ModuleIndexAgreement source) (fits : ModuleInstructionsFit source)
    (bounds : ModuleByteBounds source)
    (data : source.dataSegments = #[] ∨ source.memory.isSome)
    (sourceImports : source.imports = #[])
    (bytes : ByteArray) (encoded : Fir.Wasm.Emit.encode source = .ok bytes) :
    ∃ decoded, decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] := by
  rw [encode_eq_encodeValidated_of_valid source valid] at encoded
  obtain ⟨expected, decoded, roundEncoded, decodedOk, noImports⟩ :=
    decodedImports_empty_of_roundTrip source adapted valid adapt indices fits bounds data sourceImports
  have bytesEq : expected = bytes := Except.ok.inj (roundEncoded.symm.trans encoded)
  subst expected
  exact ⟨decoded, decodedOk, noImports⟩

theorem binaryBackend_compile_ok_decomp {Export Abi : Type}
    (lookupExport : ByteArray → Lean.Name → Option (Export × Abi))
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name} {artifact : ByteArray}
    (compiled : (Fir.Compiler.Contract.binaryBackend lookupExport).compile program entries = .ok artifact) :
    ∃ bytes, Fir.Compiler.Contract.compileBinary program entries = .ok bytes ∧ bytes = artifact := by
  change (do
    let bytes ← Fir.Compiler.Contract.compileBinary program entries
    if entries.all (fun name =>
        (lookupExport bytes (Fir.Wasm.Symbol.binaryName name)).isSome) then return bytes
    else throw "missing requested export in decoded .wasm binary") = .ok artifact at compiled
  cases source : Fir.Compiler.Contract.compileBinary program entries with
  | error error => simp [source, Bind.bind, Except.bind] at compiled
  | ok bytes =>
    simp only [source, Bind.bind, Except.bind] at compiled
    split at compiled
    · exact ⟨bytes, rfl, Except.ok.inj compiled⟩
    · simp at compiled

theorem residentReportLink_imports_empty_of_zero
    (config : Fir.Wasm.Emit.ResidentPanicReport.Config)
    (policy : Fir.Wasm.Emit.ResidentLinker.Policy) (source linked : Fir.Wasm.Module)
    (descriptor : Fir.Wasm.Emit.ResidentPanicReport.Descriptor)
    (zero : policy.requireZeroImports = true)
    (success : Fir.Wasm.Emit.ResidentPanicReport.link config policy source =
      .ok (linked, descriptor)) : linked.imports = #[] := by
  cases installed : Fir.Wasm.Emit.ResidentPanicReport.installFunctions config source with
  | error error =>
    simp [Fir.Wasm.Emit.ResidentPanicReport.link, installed, Bind.bind, Except.bind] at success
  | ok preparedDescriptor =>
    cases preparedDescriptor with
    | mk prepared descriptor' =>
      cases linkedStage : Fir.Wasm.Emit.ResidentLinker.linkModule
          { policy with publicExports := policy.publicExports.map (fun names =>
              names.push Fir.Wasm.Emit.ResidentPanicReport.resetName) } prepared with
      | error error =>
        simp [Fir.Wasm.Emit.ResidentPanicReport.link, installed, linkedStage,
          Bind.bind, Except.bind, Except.mapError] at success
      | ok intermediate =>
        have intermediateClosed : intermediate.imports = #[] :=
          Fir.Wasm.Emit.ResidentLinker.linkModule_imports_empty_of_zero
            { policy with publicExports := policy.publicExports.map (fun names =>
                names.push Fir.Wasm.Emit.ResidentPanicReport.resetName) }
            prepared intermediate (by simpa using zero) linkedStage
        have reduced :
            (Fir.Wasm.Emit.ResidentPanicReport.reserveRange descriptor'
              (Fir.Wasm.Emit.ResidentPanicReport.installBounds descriptor' intermediate)).map
              (fun result => (result, descriptor')) = .ok (linked, descriptor) := by
          simpa [Fir.Wasm.Emit.ResidentPanicReport.link, installed, linkedStage,
            Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError, Except.map] using success
        cases reserved : Fir.Wasm.Emit.ResidentPanicReport.reserveRange descriptor'
            (Fir.Wasm.Emit.ResidentPanicReport.installBounds descriptor' intermediate) with
        | error error => simp [reserved, Except.map] at reduced
        | ok result =>
          have mappedEq : Except.ok (ε := Fir.Wasm.Emit.ResidentPanicReport.Error)
              (result, descriptor') = Except.ok (ε := Fir.Wasm.Emit.ResidentPanicReport.Error)
              (linked, descriptor) := by
            simpa [reserved, Except.map] using reduced
          have pairEq : (result, descriptor') = (linked, descriptor) := Except.ok.inj mappedEq
          have resultEq : result = linked := congrArg Prod.fst pairEq
          subst linked
          rw [Fir.Wasm.Emit.ResidentPanicReport.finalize_preservesImports
            descriptor' intermediate result reserved]
          exact intermediateClosed

private theorem validateOutput_hasMemory
    (module final : Fir.Wasm.Module) (memory : module.memory.isSome)
    (success : validateOutput module = .ok final) : final.memory.isSome := by
  cases valid : Fir.Wasm.validateModule module with
  | error error =>
      simp [validateOutput, valid, Except.map, Except.mapError] at success
  | ok _ =>
      simp [validateOutput, valid, Except.map, Except.mapError] at success
      cases success
      exact memory

theorem reserveRange_hasMemory
    (descriptor : Fir.Wasm.Emit.ResidentPanicReport.Descriptor)
    (module final : Fir.Wasm.Module)
    (success : Fir.Wasm.Emit.ResidentPanicReport.reserveRange descriptor module = .ok final) :
    final.memory.isSome := by
  unfold Fir.Wasm.Emit.ResidentPanicReport.reserveRange at success
  simp only [Bind.bind, Except.bind] at success
  repeat' first
    | split at success
    | simp_all [Bind.bind, Except.bind, throw_eq_error]
  simpa using validateOutput_hasMemory _ final (by simp) success

theorem residentReportLink_hasMemory
    (config : Fir.Wasm.Emit.ResidentPanicReport.Config)
    (policy : Fir.Wasm.Emit.ResidentLinker.Policy) (source linked : Fir.Wasm.Module)
    (descriptor : Fir.Wasm.Emit.ResidentPanicReport.Descriptor)
    (success : Fir.Wasm.Emit.ResidentPanicReport.link config policy source =
      .ok (linked, descriptor)) : linked.memory.isSome := by
  cases installed : Fir.Wasm.Emit.ResidentPanicReport.installFunctions config source with
  | error error =>
      simp [Fir.Wasm.Emit.ResidentPanicReport.link, installed, Bind.bind, Except.bind] at success
  | ok preparedDescriptor =>
      cases preparedDescriptor with
      | mk prepared descriptor' =>
          cases linkedStage : Fir.Wasm.Emit.ResidentLinker.linkModule
              { policy with publicExports := policy.publicExports.map (fun names =>
                  names.push Fir.Wasm.Emit.ResidentPanicReport.resetName) } prepared with
          | error error =>
              simp [Fir.Wasm.Emit.ResidentPanicReport.link, installed, linkedStage,
                Bind.bind, Except.bind, Except.mapError] at success
          | ok intermediate =>
              have reduced :
                  (Fir.Wasm.Emit.ResidentPanicReport.reserveRange descriptor'
                    (Fir.Wasm.Emit.ResidentPanicReport.installBounds descriptor' intermediate)).map
                    (fun result => (result, descriptor')) = .ok (linked, descriptor) := by
                simpa [Fir.Wasm.Emit.ResidentPanicReport.link, installed, linkedStage,
                  Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError,
                  Except.map] using success
              cases reserved : Fir.Wasm.Emit.ResidentPanicReport.reserveRange descriptor'
                  (Fir.Wasm.Emit.ResidentPanicReport.installBounds descriptor' intermediate) with
              | error error => simp [reserved, Except.map] at reduced
              | ok result =>
                  have mappedEq : Except.ok (ε := Fir.Wasm.Emit.ResidentPanicReport.Error)
                      (result, descriptor') = Except.ok (ε := Fir.Wasm.Emit.ResidentPanicReport.Error)
                      (linked, descriptor) := by
                    simpa [reserved, Except.map] using reduced
                  have pairEq : (result, descriptor') = (linked, descriptor) :=
                    Except.ok.inj mappedEq
                  have resultEq : result = linked := congrArg Prod.fst pairEq
                  subst linked
                  exact reserveRange_hasMemory descriptor' _ _ reserved

theorem compileBinary_success_has_closed_encoded_module
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name) (bytes : ByteArray)
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes) :
    ∃ linked, linked.imports = #[] ∧ linked.memory.isSome ∧
      Fir.Wasm.Emit.encode linked = .ok bytes := by
  unfold Fir.Compiler.Contract.compileBinary at success
  cases lowered : Fir.Compiler.Contract.lowerWithTailCalls program with
  | error error => simp [lowered, Bind.bind, Except.bind] at success
  | ok source =>
    let config : Fir.Wasm.Emit.ResidentPanicReport.Config :=
      { capacity := Fir.Compiler.Contract.floorReportBytes }
    let prepared := Fir.Wasm.Emit.BinaryNames.prepare source
    let exports := entries.map Fir.Wasm.Symbol.binaryName
    let policy := Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy prepared exports
    cases report : Fir.Wasm.Emit.ResidentPanicReport.link config policy prepared with
    | error error =>
      simp [lowered, report, config, prepared, exports, policy, Bind.bind, Except.bind,
        Except.mapError] at success
    | ok result =>
      cases result with
      | mk linked descriptor =>
        have zero : policy.requireZeroImports = true := by
          simp [policy, Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy]
        have closed := residentReportLink_imports_empty_of_zero config policy prepared linked
          descriptor zero report
        simp [lowered, report, config, prepared, exports, policy, Bind.bind, Except.bind,
          Except.mapError] at success
        repeat' first
          | split at success
          | simp_all
        refine ⟨linked, closed,
          residentReportLink_hasMemory config policy prepared linked descriptor report, ?_⟩
        assumption

/-- The successful production encoder is decoded by the concrete Talos
adapter on modules satisfying these explicit round-trip side conditions. -/
def closedModuleAdapterRoundTrip (source : Fir.Wasm.Module) : Prop :=
  ∃ adapted, FirTalos.adapt source = .ok adapted ∧
    ModuleInstructionsFit source ∧ ModuleByteBounds source

theorem compileBinary_success_decodes_closed_of_roundTrip
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name) (bytes : ByteArray)
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes)
    (roundTrip : ∀ source, source.imports = #[] →
      Fir.Wasm.Emit.encode source = .ok bytes → closedModuleAdapterRoundTrip source) :
    ∃ decoded, decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] := by
  obtain ⟨source, sourceImports, sourceMemory, encoded⟩ :=
    compileBinary_success_has_closed_encoded_module program entries bytes success
  have valid := encode_success_valid source bytes encoded
  obtain ⟨adapted, adapt, fits, bounds⟩ :=
    roundTrip source sourceImports encoded
  have indices := moduleIndexAgreement_of_valid_closed source valid sourceImports bytes encoded
  exact encodedClosedModule_decodes_withoutImports source adapted valid adapt indices fits bounds
    (Or.inr sourceMemory) sourceImports bytes encoded

theorem selfContained_of_binaryDecoderClosed
    {Export Abi : Type} {lookupExport : ByteArray → Lean.Name → Option (Export × Abi)}
    (T : Fir.Compiler.Contract.TargetModel (Fir.Compiler.Contract.binaryBackend lookupExport))
    (parseName : String → Lean.Name)
    (modelImports : ∀ bytes, T.imports bytes = decodedImportNames parseName bytes)
    (compiledClosed : ∀ program entries bytes,
      Fir.Compiler.Contract.compileBinary program entries = .ok bytes →
        ∃ decoded, decodeWasmModule bytes = .ok decoded ∧ decoded.imports = []) :
    Fir.Compiler.Contract.SelfContained T := by
  intro m entries entry art f imported
  obtain ⟨bytes, compiled, artifactEq⟩ :=
    binaryBackend_compile_ok_decomp lookupExport art.compiled
  obtain ⟨decoded, decodedOk, closed⟩ := compiledClosed m.program entries bytes compiled
  have noModelImports : T.imports art.artifact = [] := by
    rw [← artifactEq]
    rw [modelImports bytes]
    simp [decodedImportNames, decodedOk, closed]
  rw [noModelImports] at imported
  cases imported

theorem binaryBackend_selfContained_of_roundTrip
    {Export Abi : Type} {lookupExport : ByteArray → Lean.Name → Option (Export × Abi)}
    (T : Fir.Compiler.Contract.TargetModel (Fir.Compiler.Contract.binaryBackend lookupExport))
    (parseName : String → Lean.Name)
    (modelImports : ∀ bytes, T.imports bytes = decodedImportNames parseName bytes)
    (roundTrip : ∀ source, source.imports = #[] →
      ∀ bytes, Fir.Wasm.Emit.encode source = .ok bytes → closedModuleAdapterRoundTrip source) :
    Fir.Compiler.Contract.SelfContained T := by
  apply selfContained_of_binaryDecoderClosed T parseName modelImports
  intro program entries bytes success
  exact compileBinary_success_decodes_closed_of_roundTrip program entries bytes success
    (fun source closed encoded => roundTrip source closed bytes encoded)

end FirTalos.Binary.CompilerImports
