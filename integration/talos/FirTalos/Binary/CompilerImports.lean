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
open private encodeCore encodeU32 encodeSection from Fir.Wasm.Emit.Binary
open private EncodeIndex EncodeIndex.functionTargets buildEncodeIndex encodeExport encodeFunctionBody
  from Fir.Wasm.Emit.Binary
open private validateOutput from Fir.Wasm.Emit.ResidentPanicReport
open private throw_eq_error from Fir.Wasm.Emit.ResidentPanicReport
open private encodeValidated_sections emittedSections emittedChoices selectSections frameSections
  decodeSection_production
  from FirTalos.Binary.RoundTrip
open private Sections Sections.imports parseSection readSections assemble
  from FirTalos.Binary.Decoder
open private Sections.mk from FirTalos.Binary.Decoder
open private imports from FirTalos.Binary.Decoder

private def emptySections : Sections := Sections.mk [] [] [] [] [] [] [] none [] [] []

private theorem byteNatLocal (value : Nat) (bounded : value < 256) :
    (UInt8.ofNat value).toNat = value :=
  UInt8.toNat_ofNat_of_lt bounded

private theorem decodeLEBContinueLocal (signed : Bool) (width value : Nat)
    (wide : 7 < width) (low : 128 ≤ value) (high : value < 256) (input : List UInt8) :
    decodeLEB signed width (UInt8.ofNat value :: input) =
      (decodeLEB signed (width - 7) input).map
        (fun (upper, rest) => (value - 128 + 128 * upper, rest)) := by
  rw [decodeLEB.eq_def]
  simp only [byteNatLocal _ high, low, wide, ite_eq_left]
  cases decodeLEB signed (width - 7) input <;> rfl

private theorem encodeU32ListLocal (value : Nat) :
    (encodeU32 value).toList = encodeUnsigned value := by
  induction value using Nat.strongRecOn with
  | ind value ih =>
      rw [encodeU32.eq_def, encodeUnsigned.eq_def]
      split
      · next small => simp [Nat.mod_eq_of_lt small]
      · next large =>
          have decreases : value / 128 < value := Nat.div_lt_self (by omega) (by decide)
          simp [ih _ decreases]

private theorem decodeLEB_noOk_of_large (width value : Nat)
    (large : 2 ^ width ≤ value) (rest : List UInt8) :
    ∀ result, decodeLEB false width (encodeUnsigned value ++ rest) ≠ .ok result := by
  induction width using Nat.strongRecOn generalizing value rest with
  | ind width ih =>
      by_cases wide : 7 < width
      · have valueLarge : 128 ≤ value := by
          have pow : 128 ≤ 2 ^ width := by
            have widthGe : 8 ≤ width := by omega
            calc
              128 = 2 ^ 7 := by norm_num
              _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have quotientLarge : 2 ^ (width - 7) ≤ value / 128 := by
          have powEq : 2 ^ width = 128 * 2 ^ (width - 7) := by
            have widthEq : width = 7 + (width - 7) := by omega
            rw [widthEq, Nat.pow_add]
            norm_num
          omega
        rw [encodeUnsigned.eq_def]
        simp only [ite_eq_right (show ¬value < 128 by omega), List.cons_append]
        have byteBound : value % 128 + 128 < 256 := by omega
        rw [decodeLEBContinueLocal false width (value % 128 + 128)
          wide (by omega) byteBound (encodeUnsigned (value / 128) ++ rest)]
        intro result
        cases inner : decodeLEB false (width - 7)
            (encodeUnsigned (value / 128) ++ rest) with
        | error error =>
            change (Except.error error : Except String (Nat × List UInt8)) ≠ .ok result
            simp
        | ok decoded =>
            have impossible := ih (width - 7) (by omega) (value / 128)
              quotientLarge rest decoded
            exact False.elim (impossible inner)
      · have narrow : width ≤ 7 := by omega
        by_cases continuation : 128 ≤ value
        · rw [encodeUnsigned.eq_def]
          simp only [ite_eq_right (show ¬value < 128 by omega), List.cons_append]
          intro result decoded
          rw [decodeLEB.eq_def] at decoded
          have byteBound : value % 128 + 128 < 256 := by omega
          simp only [byteNatLocal _ byteBound, show 128 ≤ value % 128 + 128 by omega,
            show ¬(7 < width) by omega, ite_eq_left, ite_false] at decoded
          simp at decoded
        · have terminal : value < 128 := by omega
          rw [encodeUnsigned.eq_def]
          simp only [ite_eq_left terminal, List.cons_append]
          intro result decoded
          rw [decodeLEB.eq_def] at decoded
          have byteBound : value < 256 := by omega
          simp only [byteNatLocal _ byteBound, show ¬(128 ≤ value) by omega,
            Bool.false_eq_true, ite_false] at decoded
          have terminalTooLarge : ¬value < 2 ^ width := by omega
          simp [terminalTooLarge] at decoded

private theorem decodeSection_noOk_of_large (id : UInt8) (payload : Fir.Wasm.Emit.Bytes)
    (rest : List UInt8) (large : 2 ^ 32 ≤ payload.size) :
    ∀ result, decodeSection ((encodeSection id payload).toList ++ rest) ≠ .ok result := by
  intro result success
  have input : (encodeSection id payload).toList ++ rest =
      id :: ((encodeU32 payload.size).toList ++ payload.toList ++ rest) := by
    simp [encodeSection, Array.toList_append, List.append_assoc]
  rw [input, decodeSection] at success
  simp only [Bind.bind, StateT.bind, readByte, Except.bind, Pure.pure,
    StateT.pure, Except.pure] at success
  rw [encodeU32ListLocal] at success
  have lengthBad := decodeLEB_noOk_of_large 32 payload.size large
    (payload.toList ++ rest)
  -- The decoder's size read is the first operation after consuming the id.
  cases length : decodeU32 (encodeUnsigned payload.size ++ (payload.toList ++ rest)) with
  | error error =>
      rw [List.append_assoc, length] at success
      cases success
  | ok pair =>
      rcases pair with ⟨count, tail⟩
      have leb : decodeLEB false 32
          (encodeUnsigned payload.size ++ (payload.toList ++ rest)) = .ok (count, tail) := by
        simpa only [decodeU32] using length
      exact False.elim (lengthBad (count, tail) leb)

private theorem parseSection_preserves_imports (sections next : Sections) (id : UInt8)
    (payload : List UInt8) (parsed : parseSection sections id payload = .ok next)
    (notImport : id ≠ 2) : imports next = imports sections := by
  unfold parseSection at parsed
  split at parsed <;> try contradiction
  all_goals
    simp only [Bind.bind, Except.bind] at parsed
    split at parsed
  all_goals cases parsed
  all_goals rfl

private theorem emittedSections_has_no_import (source : Fir.Wasm.Module)
    (closed : source.imports = #[]) (fields : List (UInt8 × Fir.Wasm.Emit.Bytes))
    (emitted : emittedSections source = .ok fields) :
    ∀ payload, (2, payload) ∉ fields := by
  unfold emittedSections at emitted
  cases choiceResult : emittedChoices source with
  | error error =>
      rw [choiceResult] at emitted
      change (Except.error error : Except EncodeError (List (UInt8 × Fir.Wasm.Emit.Bytes))) = .ok fields at emitted
      cases emitted
  | ok rows =>
      have fieldsEq : selectSections rows = fields := by
        rw [choiceResult] at emitted
        change (Except.ok (selectSections rows) : Except EncodeError (List (UInt8 × Fir.Wasm.Emit.Bytes))) =
          .ok fields at emitted
        exact Except.ok.inj emitted
      subst fields
      unfold emittedChoices at choiceResult
      cases exports : source.exports.toList.mapM (encodeExport (buildEncodeIndex source)) with
      | error error =>
          simp only [Bind.bind, Except.bind, exports] at choiceResult
          cases choiceResult
      | ok exportRows =>
          cases code : source.functions.toList.mapM
              (encodeFunctionBody source source.checkIndex (buildEncodeIndex source)) with
          | error error =>
              simp only [Bind.bind, Except.bind, exports, code] at choiceResult
              cases choiceResult
          | ok codeRows =>
              cases memory : source.memory with
              | none =>
                  simp only [Bind.bind, Except.bind, exports, code, memory] at choiceResult
                  have rowsEq := Except.ok.inj choiceResult
                  subst rows
                  intro payload member
                  simp [selectSections, closed] at member
              | some decl =>
                  simp only [Bind.bind, Except.bind, exports, code, memory] at choiceResult
                  have rowsEq := Except.ok.inj choiceResult
                  subst rows
                  intro payload member
                  simp [selectSections, closed] at member

private theorem encodeSection_toList (id : UInt8) (payload : Fir.Wasm.Emit.Bytes) :
    (encodeSection id payload).toList =
      id :: ((encodeU32 payload.size).toList ++ payload.toList) := by
  simp [encodeSection, Array.toList_append]

private theorem readSections_cons_eq (fuel : Nat) (previous : UInt8)
    (sections : Sections) (byte : UInt8) (bytes : List UInt8) :
    readSections (Nat.succ fuel) previous sections (byte :: bytes) = (do
      let ((id, payload), rest) ← decodeSection (byte :: bytes)
      if id != 0 && id ≤ previous then
        throw "duplicate or out-of-order section"
      let next ← parseSection sections id payload
      readSections fuel (max previous id) next rest) := by
  rfl

private theorem readSections_preserves_imports_of_framed
    (fields : List (UInt8 × Fir.Wasm.Emit.Bytes)) (fuel : Nat)
    (previous : UInt8) (sections final : Sections)
    (noImport : ∀ payload, (2, payload) ∉ fields)
    (parsed : readSections fuel previous sections (frameSections fields).toList = .ok final) :
    imports final = imports sections := by
  induction fields generalizing fuel previous sections final with
  | nil =>
      simp only [frameSections, Array.toList_empty] at parsed
      unfold readSections at parsed
      cases parsed
      rfl
  | cons field rest ih =>
      rcases field with ⟨id, payload⟩
      cases fuel with
      | zero =>
          simp [readSections, frameSections, encodeSection] at parsed
      | succ fuel =>
          have framed :
              (frameSections ((id, payload) :: rest)).toList =
                (encodeSection id payload).toList ++ (frameSections rest).toList := by
            simp [frameSections, Array.toList_append]
          have frameInput :
              (encodeSection id payload).toList ++ (frameSections rest).toList =
                id :: ((encodeU32 payload.size).toList ++ payload.toList ++
                  (frameSections rest).toList) := by
            rw [encodeSection_toList]
            simp only [List.cons_append]
          have fuelPlus : fuel + 1 = Nat.succ fuel := by omega
          have idNoImport : id ≠ 2 := by
            intro equal
            subst id
            exact noImport payload (by simp)
          have bounded : payload.size < 2 ^ 32 := by
            by_contra notBounded
            have large : 2 ^ 32 ≤ payload.size := by omega
            have noOk := decodeSection_noOk_of_large id payload
              (frameSections rest).toList large
            rw [frameInput] at noOk
            have noOk' : ∀ result, decodeSection
                (id :: ((encodeU32 payload.size).toList ++
                  (payload.toList ++ (frameSections rest).toList))) ≠ .ok result := by
              intro result
              simpa only [List.append_assoc] using noOk result
            have parsed' := parsed
            rw [framed, fuelPlus, frameInput] at parsed'
            rw [readSections_cons_eq] at parsed'
            cases first : decodeSection
                (id :: ((encodeU32 payload.size).toList ++
                  (payload.toList ++ (frameSections rest).toList))) with
            | error error => simp [first, Bind.bind, Except.bind] at parsed'
            | ok result => exact (noOk' result first).elim
          have frame := decodeSection_production id payload (frameSections rest).toList bounded
          rw [frameInput] at frame
          rw [framed, fuelPlus, frameInput] at parsed
          rw [readSections_cons_eq] at parsed
          simp only [frame, Bind.bind, Except.bind] at parsed
          split at parsed
          · simp at parsed
          · cases sectionResult : parseSection sections id payload.toList with
            | error error => simp [sectionResult] at parsed
            | ok next =>
                have tailParsed :
                    readSections fuel (max previous id) next (frameSections rest).toList = .ok final := by
                  simpa [sectionResult, Bind.bind, Except.bind] using parsed
                have tailNoImport : ∀ nextPayload, (2, nextPayload) ∉ rest :=
                  fun nextPayload member => noImport nextPayload
                    (List.mem_cons_of_mem _ member)
                have tailImports := ih fuel (max previous id) next final tailNoImport tailParsed
                have stepImports := parseSection_preserves_imports sections next id
                  payload.toList sectionResult idNoImport
                exact tailImports.trans stepImports

private theorem assemble_imports_empty (sections : Sections) (decoded : Wasm.Module)
    (empty : imports sections = []) (assembled : assemble sections = .ok decoded) :
    decoded.imports = [] := by
  unfold assemble at assembled
  simp only [Bind.bind, Except.bind] at assembled
  split at assembled
  · simp at assembled
  · split at assembled
    · simp at assembled
    · split at assembled
      · simp at assembled
      · have recordEq := Except.ok.inj assembled
        simpa [empty] using congrArg Wasm.Module.imports recordEq

theorem decodeWasmModule_imports_empty_of_encoded_closed
    (source : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module)
    (sourceClosed : source.imports = #[])
    (encoded : Fir.Wasm.Emit.encodeValidated source = .ok bytes)
    (decodedOk : decodeWasmModule bytes = .ok decoded) :
    decoded.imports = [] := by
  rw [encodeValidated_sections] at encoded
  cases fieldsResult : emittedSections source with
  | error error => simp [fieldsResult, Except.map] at encoded
  | ok fields =>
      have fieldsNoImport := emittedSections_has_no_import source sourceClosed fields fieldsResult
      have encodedFields := encoded
      rw [fieldsResult] at encodedFields
      change (Except.ok (ByteArray.mk (Fir.Wasm.Emit.header ++ frameSections fields)) :
        Except Fir.Wasm.Emit.EncodeError ByteArray) = Except.ok bytes at encodedFields
      have bytesEq : ByteArray.mk (Fir.Wasm.Emit.header ++ frameSections fields) = bytes :=
        Except.ok.inj encodedFields
      have decoded' := decodedOk
      rw [← bytesEq] at decoded'
      unfold decodeWasmModule at decoded'
      simp only [Array.toList_append, Fir.Wasm.Emit.header, List.cons_append,
        List.nil_append, Bind.bind, Except.bind] at decoded'
      cases parsed : readSections (frameSections fields).size 0 emptySections
          (frameSections fields).toList with
      | error error =>
          change (do
            let final ← readSections (frameSections fields).size 0 emptySections
              (frameSections fields).toList
            assemble final) = .ok decoded at decoded'
          simp [parsed, Bind.bind, Except.bind] at decoded'
      | ok final =>
          change (do
            let result ← readSections (frameSections fields).size 0 emptySections
              (frameSections fields).toList
            assemble result) = .ok decoded at decoded'
          simp only [parsed, Bind.bind, Except.bind] at decoded'
          have assembled : assemble final = .ok decoded := by
            simpa using decoded'
          have finalEmpty : imports final = [] := by
            have importsEq := readSections_preserves_imports_of_framed fields
              (frameSections fields).size 0 emptySections final fieldsNoImport parsed
            simpa [emptySections] using importsEq
          exact assemble_imports_empty final decoded finalEmpty assembled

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
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {artifact : Fir.Compiler.Contract.BinaryArtifact}
    (compiled : (Fir.Compiler.Contract.binaryBackend lookupExport).compile program entries = .ok artifact) :
    Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok artifact ∧
      Fir.Compiler.Contract.compileBinary program entries = .ok artifact.bytes := by
  change (do
    let art ← Fir.Compiler.Contract.compileBinaryArtifact program entries
    if entries.all (fun name =>
        (lookupExport art.bytes (Fir.Wasm.Symbol.binaryName name)).isSome) then return art
    else throw "missing requested export in decoded .wasm binary") = .ok artifact at compiled
  cases source : Fir.Compiler.Contract.compileBinaryArtifact program entries with
  | error error => simp [source, Bind.bind, Except.bind] at compiled
  | ok art =>
    simp only [source, Bind.bind, Except.bind] at compiled
    split at compiled
    · cases Except.ok.inj compiled
      exact ⟨rfl, Fir.Compiler.Contract.compileBinary_eq_ok_iff.mpr ⟨artifact, source, rfl⟩⟩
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

theorem compileBinaryArtifact_success_has_closed_encoded_module
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name)
    (art : Fir.Compiler.Contract.BinaryArtifact)
    (success : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    art.linked.imports = #[] ∧ art.linked.memory.isSome ∧
      Fir.Wasm.Emit.encode art.linked = .ok art.bytes := by
  unfold Fir.Compiler.Contract.compileBinaryArtifact at success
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
        have hasMem := residentReportLink_hasMemory config policy prepared linked descriptor report
        simp only [lowered, report, config, prepared, exports, policy, Bind.bind, Except.bind,
          Except.mapError, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at success
        repeat' first
          | split at success
          | cases success
        all_goals exact ⟨closed, hasMem, by assumption⟩

theorem compileBinary_success_has_closed_encoded_module
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name) (bytes : ByteArray)
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes) :
    ∃ linked, linked.imports = #[] ∧ linked.memory.isSome ∧
      Fir.Wasm.Emit.encode linked = .ok bytes := by
  obtain ⟨art, hArt, rfl⟩ := Fir.Compiler.Contract.compileBinary_eq_ok_iff.mp success
  exact ⟨art.linked, compileBinaryArtifact_success_has_closed_encoded_module program entries art hArt⟩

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

/-- Decoding need not be assumed to prove the absence of imported
names. On success the result follows from the actual section framing.
The import-name projection itself returns an empty list on error. -/
theorem compileBinary_success_decodedImportNames_empty
    (parseName : String → Lean.Name)
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name) (bytes : ByteArray)
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes) :
    decodedImportNames parseName bytes = [] := by
  obtain ⟨source, sourceImports, _sourceMemory, encoded⟩ :=
    compileBinary_success_has_closed_encoded_module program entries bytes success
  have valid := encode_success_valid source bytes encoded
  rw [encode_eq_encodeValidated_of_valid source valid] at encoded
  cases decoded : decodeWasmModule bytes with
  | error error => simp [decodedImportNames, decoded]
  | ok module =>
      have noImports := decodeWasmModule_imports_empty_of_encoded_closed
        source bytes module sourceImports encoded decoded
      simp [decodedImportNames, decoded, noImports]

theorem selfContained_of_empty_decodedImportNames
    {Export Abi : Type} {lookupExport : ByteArray → Lean.Name → Option (Export × Abi)}
    (T : Fir.Compiler.Contract.TargetModel (Fir.Compiler.Contract.binaryBackend lookupExport))
    (parseName : String → Lean.Name)
    (modelImports : ∀ art : Fir.Compiler.Contract.BinaryArtifact,
      T.imports art = decodedImportNames parseName art.bytes)
    (compiledClosed : ∀ program entries bytes,
      Fir.Compiler.Contract.compileBinary program entries = .ok bytes →
        decodedImportNames parseName bytes = []) :
    Fir.Compiler.Contract.SelfContained T := by
  intro m entries entry art f imported
  obtain ⟨_, compiled⟩ :=
    binaryBackend_compile_ok_decomp lookupExport art.compiled
  have noModelImports : T.imports art.artifact = [] := by
    rw [modelImports art.artifact]
    exact compiledClosed m.program entries art.artifact.bytes compiled
  rw [noModelImports] at imported
  cases imported

theorem binaryBackend_selfContained
    {Export Abi : Type} {lookupExport : ByteArray → Lean.Name → Option (Export × Abi)}
    (T : Fir.Compiler.Contract.TargetModel (Fir.Compiler.Contract.binaryBackend lookupExport))
    (parseName : String → Lean.Name)
    (modelImports : ∀ art : Fir.Compiler.Contract.BinaryArtifact,
      T.imports art = decodedImportNames parseName art.bytes) :
    Fir.Compiler.Contract.SelfContained T := by
  apply selfContained_of_empty_decodedImportNames T parseName modelImports
  intro program entries bytes success
  exact compileBinary_success_decodedImportNames_empty parseName program entries bytes success

theorem selfContained_of_binaryDecoderClosed
    {Export Abi : Type} {lookupExport : ByteArray → Lean.Name → Option (Export × Abi)}
    (T : Fir.Compiler.Contract.TargetModel (Fir.Compiler.Contract.binaryBackend lookupExport))
    (parseName : String → Lean.Name)
    (modelImports : ∀ art : Fir.Compiler.Contract.BinaryArtifact,
      T.imports art = decodedImportNames parseName art.bytes)
    (compiledClosed : ∀ program entries bytes,
      Fir.Compiler.Contract.compileBinary program entries = .ok bytes →
        ∃ decoded, decodeWasmModule bytes = .ok decoded ∧ decoded.imports = []) :
    Fir.Compiler.Contract.SelfContained T := by
  apply selfContained_of_empty_decodedImportNames T parseName modelImports
  intro program entries bytes success
  obtain ⟨decoded, ok, closed⟩ := compiledClosed program entries bytes success
  simp [decodedImportNames, ok, closed]

theorem binaryBackend_selfContained_of_roundTrip
    {Export Abi : Type} {lookupExport : ByteArray → Lean.Name → Option (Export × Abi)}
    (T : Fir.Compiler.Contract.TargetModel (Fir.Compiler.Contract.binaryBackend lookupExport))
    (parseName : String → Lean.Name)
    (modelImports : ∀ art : Fir.Compiler.Contract.BinaryArtifact,
      T.imports art = decodedImportNames parseName art.bytes)
    (roundTrip : ∀ source, source.imports = #[] →
      ∀ bytes, Fir.Wasm.Emit.encode source = .ok bytes → closedModuleAdapterRoundTrip source) :
    Fir.Compiler.Contract.SelfContained T := by
  apply selfContained_of_binaryDecoderClosed T parseName modelImports
  intro program entries bytes success
  exact compileBinary_success_decodes_closed_of_roundTrip program entries bytes success
    (fun source closed encoded => roundTrip source closed bytes encoded)

end FirTalos.Binary.CompilerImports
