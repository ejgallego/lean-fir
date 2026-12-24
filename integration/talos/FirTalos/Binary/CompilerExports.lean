import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.CompilerImports

set_option autoImplicit false

namespace FirTalos.Binary.CompilerExports

open FirTalos.Binary.BinaryRoundTrip
open Fir.Wasm Fir.Wasm.Emit
open WasmBinaryDecoder
open private encodeValidated_sections emittedSections emittedChoices selectSections frameSections
  decodeSection_production exportPayload exportList exportRows exportItemBytes functionExportItem
  memoryExportItem functionExports emitted_moduleChoices moduleChoices vectorChoice memoryChoice
  BodyRow BodyRow.mk BodyRow.fn BodyRow.bytes readExact_production from FirTalos.Binary.RoundTrip
open private Sections Sections.mk Sections.exports parseSection readSections assemble readExact readExport
  from FirTalos.Binary.Decoder
open private emptySections decodeSection_noOk_of_large readSections_cons_eq encodeSection_toList
  from FirTalos.Binary.CompilerImports
open private encodeSection encodeU32 encodeVector encodeExport encodeMemoryExport encodeFunctionBody buildEncodeIndex
  from Fir.Wasm.Emit.Binary
open private checkPostconditions from Fir.Wasm.Emit.ResidentLinker
open private validateOutput throw_eq_error from Fir.Wasm.Emit.ResidentPanicReport

private theorem parseSection_preserves_exports (sections next : Sections) (id : UInt8)
    (payload : List UInt8) (parsed : parseSection sections id payload = .ok next)
    (notExport : id ≠ 7) : Sections.exports next = Sections.exports sections := by
  unfold parseSection at parsed
  split at parsed <;> try contradiction
  all_goals
    simp only [Bind.bind, Except.bind] at parsed
    split at parsed
    all_goals cases parsed
    rfl

private theorem framedPayloadBound (id : UInt8) (payload : Bytes) (rest : List UInt8)
    (success : ∃ result, decodeSection ((encodeSection id payload).toList ++ rest) = .ok result) :
    payload.size < 2 ^ 32 := by
  by_contra notBounded
  have large : 2 ^ 32 ≤ payload.size := by omega
  obtain ⟨result, parsed⟩ := success
  exact decodeSection_noOk_of_large id payload rest large result parsed

private theorem readSections_preserves_exports_no_section (fields : List (UInt8 × Bytes))
    (fuel : Nat) (previous : UInt8) (sections final : Sections)
    (noExport : ∀ payload, (7, payload) ∉ fields)
    (parsed : readSections fuel previous sections (frameSections fields).toList = .ok final) :
    Sections.exports final = Sections.exports sections := by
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
          have notExport : id ≠ 7 := by
            intro equal
            subst id
            exact noExport payload (by simp)
          have payloadBound : payload.size < 2 ^ 32 := by
            apply framedPayloadBound id payload (frameSections rest).toList
            have parsed' := parsed
            rw [framed, fuelPlus, frameInput] at parsed'
            rw [readSections_cons_eq] at parsed'
            cases first : decodeSection
                (id :: ((encodeU32 payload.size).toList ++
                  (payload.toList ++ (frameSections rest).toList))) with
            | error error => simp [first, Bind.bind, Except.bind] at parsed'
            | ok result =>
                refine ⟨result, ?_⟩
                simpa [encodeSection_toList, List.cons_append, List.append_assoc] using first
          have frame := decodeSection_production id payload (frameSections rest).toList payloadBound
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
                have tailNoExport : ∀ nextPayload, (7, nextPayload) ∉ rest :=
                  fun nextPayload member => noExport nextPayload
                    (List.mem_cons_of_mem _ member)
                have tailExports := ih fuel (max previous id) next final tailNoExport tailParsed
                have stepExports := parseSection_preserves_exports sections next id
                  payload.toList sectionResult notExport
                exact tailExports.trans stepExports

private theorem readSections_exports_of_framed (fields : List (UInt8 × Bytes))
    (fuel : Nat) (previous : UInt8) (sections final : Sections)
    (expected : List (UInt8 × String × Nat))
    (everyExport : ∀ payload, (7, payload) ∈ fields →
      readExact (readVector readExport) payload.toList = .ok expected)
    (parsed : readSections fuel previous sections (frameSections fields).toList = .ok final) :
    (∃ payload, (7, payload) ∈ fields) ∧ Sections.exports final = expected ∨
      (∀ payload, (7, payload) ∉ fields) ∧ Sections.exports final = Sections.exports sections := by
  classical
  induction fields generalizing fuel previous sections final with
  | nil =>
      simp only [frameSections, Array.toList_empty] at parsed
      unfold readSections at parsed
      cases parsed
      exact Or.inr ⟨by simp, rfl⟩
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
          have payloadBound : payload.size < 2 ^ 32 := by
            apply framedPayloadBound id payload (frameSections rest).toList
            have parsed' := parsed
            rw [framed, fuelPlus, frameInput] at parsed'
            rw [readSections_cons_eq] at parsed'
            cases first : decodeSection
                (id :: ((encodeU32 payload.size).toList ++
                  (payload.toList ++ (frameSections rest).toList))) with
            | error error => simp [first, Bind.bind, Except.bind] at parsed'
            | ok result =>
                refine ⟨result, ?_⟩
                simpa [encodeSection_toList, List.cons_append, List.append_assoc] using first
          have frame := decodeSection_production id payload (frameSections rest).toList payloadBound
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
                have tailEveryExport : ∀ nextPayload, (7, nextPayload) ∈ rest →
                    readExact (readVector readExport) nextPayload.toList = .ok expected :=
                  fun nextPayload member => everyExport nextPayload (List.mem_cons_of_mem _ member)
                have tailExports := ih fuel (max previous id) next final tailEveryExport tailParsed
                by_cases isExport : id = 7
                · subst id
                  have rowRead := everyExport payload (by simp)
                  have setExports : Sections.exports next = expected := by
                    have mapped := congrArg (Except.map Sections.exports) sectionResult
                    have equal : (Except.ok expected : Except String (List (UInt8 × String × Nat))) =
                        .ok (Sections.exports next) := by
                      simpa [parseSection, rowRead, Except.map, Bind.bind, Except.bind,
                        Pure.pure, Except.pure] using mapped
                    exact (Except.ok.inj equal).symm
                  cases tailExports with
                  | inl tailHasExport =>
                      obtain ⟨⟨nextPayload, member⟩, result⟩ := tailHasExport
                      exact Or.inl ⟨⟨nextPayload, List.mem_cons_of_mem _ member⟩, result⟩
                  | inr noTailExport =>
                      exact Or.inl ⟨⟨payload, by simp⟩, noTailExport.2.trans setExports⟩
                · have preserved := parseSection_preserves_exports sections next id
                    payload.toList sectionResult isExport
                  cases tailExports with
                  | inl tailHasExport =>
                      obtain ⟨⟨nextPayload, member⟩, result⟩ := tailHasExport
                      exact Or.inl ⟨⟨nextPayload, List.mem_cons_of_mem _ member⟩, result⟩
                  | inr noTailExport =>
                      exact Or.inr ⟨by
                        intro nextPayload member
                        rcases List.mem_cons.mp member with equal | member
                        · have idEq : id = 7 := congrArg Prod.fst equal.symm
                          exact isExport idEq
                        · exact noTailExport.1 nextPayload member,
                        noTailExport.2.trans preserved⟩

private theorem bodyRows_of_success_aux (source : Fir.Wasm.Module)
    (functions : List Fir.Wasm.Function) (codeRows : List Bytes)
    (encoded : functions.mapM
      (encodeFunctionBody source source.checkIndex (buildEncodeIndex source)) = .ok codeRows) :
    ∃ rows : List BodyRow, rows.map BodyRow.fn = functions ∧
      rows.map BodyRow.bytes = codeRows := by
  induction functions generalizing codeRows with
  | nil =>
      cases codeRows with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons bytes rest => simp [List.mapM_nil, Pure.pure, Except.pure] at encoded
  | cons fn functions ih =>
      cases codeRows with
      | nil =>
          simp only [List.mapM_cons, Bind.bind, Except.bind] at encoded
          cases body : encodeFunctionBody source source.checkIndex (buildEncodeIndex source) fn with
          | error error => simp [body] at encoded
          | ok bodyBytes =>
              cases tail : functions.mapM
                  (encodeFunctionBody source source.checkIndex (buildEncodeIndex source)) with
              | error error => simp [body, tail] at encoded
              | ok tailBytes => simp [body, tail, Pure.pure, Except.pure] at encoded
      | cons bytes codeRows =>
          simp only [List.mapM_cons, Bind.bind, Except.bind] at encoded
          cases body : encodeFunctionBody source source.checkIndex (buildEncodeIndex source) fn with
          | error error => simp [body] at encoded
          | ok bodyBytes =>
              cases tail : functions.mapM
                  (encodeFunctionBody source source.checkIndex (buildEncodeIndex source)) with
              | error error => simp [body, tail] at encoded
              | ok tailBytes =>
                  have pairEq : bodyBytes :: tailBytes = bytes :: codeRows := by
                    simpa [body, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] using encoded
                  have headEq : bodyBytes = bytes := (List.cons.inj pairEq).1
                  have tailEq : tailBytes = codeRows := (List.cons.inj pairEq).2
                  obtain ⟨rows, fnEq, bytesEq⟩ := ih tailBytes tail
                  subst tailBytes
                  subst bodyBytes
                  refine ⟨BodyRow.mk fn [] { fallthrough := none } bytes :: rows,
                    ?_, ?_⟩
                  · simp [fnEq]
                  · simp [bytesEq]

private theorem bodyRows_of_success (source : Fir.Wasm.Module) (codeRows : List Bytes)
    (encoded : source.functions.toList.mapM
      (encodeFunctionBody source source.checkIndex (buildEncodeIndex source)) = .ok codeRows) :
    ∃ rows : List BodyRow, rows.map BodyRow.fn = source.functions.toList ∧
      rows.map BodyRow.bytes = codeRows :=
  bodyRows_of_success_aux source source.functions.toList codeRows encoded

private theorem emittedSections_export_fields (source : Fir.Wasm.Module)
    (indices : ModuleIndexAgreement source) (sourceExportsNonempty : source.exports.toList ≠ [])
    (fields : List (UInt8 × Bytes))
    (emitted : emittedSections source = .ok fields) :
    (∀ payload, (7, payload) ∈ fields →
      payload = encodeVector ((exportList source).map exportItemBytes)) ∧
    ∃ payload, (7, payload) ∈ fields := by
  have emittedOriginal := emitted
  unfold emittedSections at emitted
  cases choices : emittedChoices source with
  | error error => simp [choices, Except.map] at emitted
  | ok choiceRows =>
      unfold emittedChoices at choices
      cases exportResult : source.exports.toList.mapM (encodeExport (buildEncodeIndex source)) with
      | error error =>
          have fexp := (functionExports source indices).1
          rw [exportResult] at fexp
          simp at fexp
      | ok _ =>
          cases codeResult : source.functions.toList.mapM
              (encodeFunctionBody source source.checkIndex (buildEncodeIndex source)) with
          | error error => simp [exportResult, codeResult, Bind.bind, Except.bind] at choices
          | ok codeRows =>
              obtain ⟨rows, rowFunctions, rowBytes⟩ :=
                bodyRows_of_success source codeRows codeResult
              have codeRowsEq : source.functions.toList.mapM
                  (encodeFunctionBody source source.checkIndex (buildEncodeIndex source)) =
                    .ok (rows.map BodyRow.bytes) := by
                rw [rowBytes]
                exact codeResult
              have expectedFields := emitted_moduleChoices source rows indices rowFunctions codeRowsEq
              have fieldsEq : fields = selectSections (moduleChoices source rows) := by
                apply Except.ok.inj
                exact emittedOriginal.symm.trans expectedFields
              have functionRowsNonempty : exportRows source ≠ [] := by
                intro empty
                have names := (functionExports source indices).2.1
                rw [empty] at names
                exact sourceExportsNonempty (List.map_eq_nil_iff.mp names.symm)
              have exportBytesNonempty :
                  (exportList source).map exportItemBytes ≠ [] := by
                intro empty
                have empty' := empty
                simp only [exportList, List.map_append] at empty'
                have functionMapEmpty := (List.append_eq_nil_iff.mp empty').1
                exact functionRowsNonempty
                  (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp functionMapEmpty))
              constructor
              · intro payload member
                rw [fieldsEq] at member
                cases memory : source.memory <;>
                  simp [moduleChoices, selectSections, vectorChoice, memoryChoice, memory] at member <;>
                    exact member.2.symm
              · refine ⟨encodeVector ((exportList source).map exportItemBytes), ?_⟩
                rw [fieldsEq]
                have exportListNonempty : exportList source ≠ [] := by
                  intro empty
                  apply exportBytesNonempty
                  simp [empty]
                cases memory : source.memory <;>
                  simp [moduleChoices, selectSections, vectorChoice, memoryChoice, memory,
                    exportListNonempty]

private theorem assemble_exports_eq (sections : Sections) (decoded : Wasm.Module)
    (assembled : assemble sections = .ok decoded) :
    decoded.exports = (Sections.exports sections).filterMap fun (kind, name, index) =>
      if kind == 0 then some { name, funcIdx := index : Wasm.Export } else none := by
  unfold assemble at assembled
  simp only [Bind.bind, Except.bind] at assembled
  split at assembled
  · simp at assembled
  · split at assembled
    · simp at assembled
    · split at assembled
      · simp at assembled
      · have recordEq := Except.ok.inj assembled
        exact (congrArg Wasm.Module.exports recordEq).symm

private theorem checkPostconditions_exports_eq
    (policy : Fir.Wasm.Emit.ResidentLinker.Policy) (module : Fir.Wasm.Module)
    (expected : Array Lean.Name) (publicEq : policy.publicExports = some expected)
    (success : checkPostconditions policy module = .ok ()) : module.exports = expected := by
  by_contra exportsNe
  unfold checkPostconditions at success
  simp only [Bind.bind, Except.bind] at success
  repeat' first
    | split at success
    | simp_all

private theorem linkModule_exports_eq
    (policy : Fir.Wasm.Emit.ResidentLinker.Policy) (module linked : Fir.Wasm.Module)
    (expected : Array Lean.Name) (publicEq : policy.publicExports = some expected)
    (success : Fir.Wasm.Emit.ResidentLinker.linkModule policy module = .ok linked) :
    linked.exports = expected := by
  unfold Fir.Wasm.Emit.ResidentLinker.linkModule at success
  rw [publicEq] at success
  simp only [Bind.bind, Except.bind, Except.mapError] at success
  repeat' first
    | split at success
    | simp_all
  all_goals
    simp only [pure, Except.pure, Except.ok.injEq] at success
    subst linked
    exact checkPostconditions_exports_eq policy _ expected publicEq (by assumption)

private theorem validateOutput_preservesExports
    (module final : Fir.Wasm.Module)
    (success : validateOutput module = .ok final) : final.exports = module.exports := by
  cases valid : Fir.Wasm.validateModule module with
  | error error => simp [validateOutput, valid, Except.map, Except.mapError] at success
  | ok _ =>
      simp [validateOutput, valid, Except.map, Except.mapError] at success
      cases success
      rfl

private theorem installBounds_preservesExports
    (descriptor : Fir.Wasm.Emit.ResidentPanicReport.Descriptor) (module : Fir.Wasm.Module) :
    (Fir.Wasm.Emit.ResidentPanicReport.installBounds descriptor module).exports = module.exports := by
  unfold Fir.Wasm.Emit.ResidentPanicReport.installBounds
  dsimp only [Fir.Wasm.Emit.ResidentPanicReport.installBounds]
  split <;> rfl

private theorem reserveRange_preservesExports
    (descriptor : Fir.Wasm.Emit.ResidentPanicReport.Descriptor)
    (module final : Fir.Wasm.Module)
    (success : Fir.Wasm.Emit.ResidentPanicReport.reserveRange descriptor module = .ok final) :
    final.exports = module.exports := by
  unfold Fir.Wasm.Emit.ResidentPanicReport.reserveRange at success
  simp only [Bind.bind, Except.bind] at success
  repeat' first
    | split at success
    | simp_all [Bind.bind, Except.bind, throw_eq_error]
  simpa using validateOutput_preservesExports _ final success

private theorem residentReportLink_exports_eq
    (config : Fir.Wasm.Emit.ResidentPanicReport.Config)
    (policy : Fir.Wasm.Emit.ResidentLinker.Policy)
    (source linked : Fir.Wasm.Module) (descriptor : Fir.Wasm.Emit.ResidentPanicReport.Descriptor)
    (sourceExports : Array Lean.Name) (publicEq : policy.publicExports = some sourceExports)
    (success : Fir.Wasm.Emit.ResidentPanicReport.link config policy source =
      .ok (linked, descriptor)) : linked.exports = sourceExports.push
        Fir.Wasm.Emit.ResidentPanicReport.resetName := by
  cases installed : Fir.Wasm.Emit.ResidentPanicReport.installFunctions config source with
  | error error =>
      simp [Fir.Wasm.Emit.ResidentPanicReport.link, installed, Bind.bind, Except.bind] at success
  | ok preparedDescriptor =>
      cases preparedDescriptor with
      | mk prepared descriptor' =>
          let finalPolicy := { policy with
            publicExports := policy.publicExports.map
              (fun names : Array Lean.Name => names.push Fir.Wasm.Emit.ResidentPanicReport.resetName) }
          cases linkedStage : Fir.Wasm.Emit.ResidentLinker.linkModule finalPolicy prepared with
          | error error =>
              simp [Fir.Wasm.Emit.ResidentPanicReport.link, installed, finalPolicy, linkedStage,
                Bind.bind, Except.bind, Except.mapError] at success
          | ok intermediate =>
              have expectedEq : finalPolicy.publicExports =
                  some (sourceExports.push Fir.Wasm.Emit.ResidentPanicReport.resetName) := by
                simp [finalPolicy, publicEq]
              have intermediateExports := linkModule_exports_eq finalPolicy prepared intermediate
                (sourceExports.push Fir.Wasm.Emit.ResidentPanicReport.resetName) expectedEq linkedStage
              have reduced :
                  (Fir.Wasm.Emit.ResidentPanicReport.reserveRange descriptor'
                    (Fir.Wasm.Emit.ResidentPanicReport.installBounds descriptor' intermediate)).map
                    (fun result => (result, descriptor')) = .ok (linked, descriptor) := by
                simpa [Fir.Wasm.Emit.ResidentPanicReport.link, installed, finalPolicy, linkedStage,
                  Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError, Except.map] using success
              cases reserved : Fir.Wasm.Emit.ResidentPanicReport.reserveRange descriptor'
                  (Fir.Wasm.Emit.ResidentPanicReport.installBounds descriptor' intermediate) with
              | error error => simp [reserved, Except.map] at reduced
              | ok result =>
                  have mappedEq : Except.ok
                      (ε := Fir.Wasm.Emit.ResidentPanicReport.Error) (result, descriptor') =
                      Except.ok (ε := Fir.Wasm.Emit.ResidentPanicReport.Error) (linked, descriptor) := by
                    simpa [reserved, Except.map] using reduced
                  have pairEq : (result, descriptor') = (linked, descriptor) := Except.ok.inj mappedEq
                  have resultEq : result = linked := congrArg Prod.fst pairEq
                  subst linked
                  rw [reserveRange_preservesExports descriptor' _ _ reserved]
                  rw [installBounds_preservesExports descriptor' intermediate]
                  exact intermediateExports

theorem compileBinary_success_has_linked_exports
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name)
    (bytes : ByteArray)
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes) :
    ∃ linked,
      linked.imports = #[] ∧ linked.memory.isSome ∧
      linked.exports =
        ((entries.map Fir.Wasm.Symbol.binaryName) ++ Fir.Wasm.Emit.ResidentLinker.allocatorExports).push
          Fir.Wasm.Emit.ResidentPanicReport.resetName ∧
      Fir.Wasm.Emit.encode linked = .ok bytes := by
  unfold Fir.Compiler.Contract.compileBinary at success
  cases lowered : Fir.Compiler.Contract.lowerWithTailCalls program with
  | error error => simp [lowered, Bind.bind, Except.bind] at success
  | ok source =>
      let config : Fir.Wasm.Emit.ResidentPanicReport.Config :=
        { capacity := Fir.Compiler.Contract.floorReportBytes }
      let prepared := Fir.Wasm.Emit.BinaryNames.prepare source
      let requestedExports := entries.map Fir.Wasm.Symbol.binaryName
      let policy := Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy
        prepared requestedExports
      cases report : Fir.Wasm.Emit.ResidentPanicReport.link config policy prepared with
      | error error =>
          simp [lowered, report, config, prepared, requestedExports, policy,
            Bind.bind, Except.bind, Except.mapError] at success
      | ok result =>
          cases result with
          | mk linked descriptor =>
              have zeroImports : policy.requireZeroImports = true := by
                simp [policy, Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy]
              have noImports :=
                FirTalos.Binary.CompilerImports.residentReportLink_imports_empty_of_zero
                  config policy prepared linked descriptor zeroImports report
              have hasMemory :=
                FirTalos.Binary.CompilerImports.residentReportLink_hasMemory
                  config policy prepared linked descriptor report
              have publicEq : policy.publicExports =
                  some (requestedExports ++ Fir.Wasm.Emit.ResidentLinker.allocatorExports) := by
                simp [policy, Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy]
              have linkedExports := residentReportLink_exports_eq config policy prepared linked
                descriptor _ publicEq report
              have encodedLinked : Fir.Wasm.Emit.encode linked = .ok bytes := by
                simp [lowered, report, config, prepared, requestedExports, policy,
                  Bind.bind, Except.bind, Except.mapError] at success
                repeat' first
                  | split at success
                  | simp_all
              exact ⟨linked, noImports, hasMemory, linkedExports, encodedLinked⟩

/-- The precise module equations witnessed when `compileBinary` returns these
bytes. This relation ties any byte-bound premise to the concrete linked
output equations instead of quantifying over arbitrary Wasm modules. -/
def CompileBinaryLinkedOutput (program : Fir.LeanIR.ImpureProgram)
    (entries : Array Lean.Name) (bytes : ByteArray) (linked : Fir.Wasm.Module) : Prop :=
  Fir.Compiler.Contract.compileBinary program entries = .ok bytes ∧
    linked.imports = #[] ∧ linked.memory.isSome ∧
    linked.exports =
      ((entries.map Fir.Wasm.Symbol.binaryName) ++
        Fir.Wasm.Emit.ResidentLinker.allocatorExports).push
          Fir.Wasm.Emit.ResidentPanicReport.resetName ∧
    Fir.Wasm.Emit.encode linked = .ok bytes

/-- A bound-carrying witness for the exact successful linked output. -/
def BoundedCompileBinaryLinkedOutput (program : Fir.LeanIR.ImpureProgram)
    (entries : Array Lean.Name) (bytes : ByteArray) : Prop :=
  ∃ linked, CompileBinaryLinkedOutput program entries bytes linked ∧
    ModuleByteBounds linked

theorem compileBinary_success_has_linked_output
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name)
    (bytes : ByteArray)
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes) :
    ∃ linked, CompileBinaryLinkedOutput program entries bytes linked := by
  obtain ⟨linked, importsEmpty, hasMemory, linkedExports, encoded⟩ :=
    compileBinary_success_has_linked_exports program entries bytes success
  exact ⟨linked, success, importsEmpty, hasMemory, linkedExports, encoded⟩

/-- A successful decoder run over exact encoder output preserves the source
function export rows. The statement is conditional on decoding success; it
does not require adapter or function-body round-trip premises. -/
theorem decodeWasmModule_exports_eq_of_encode_success (source : Fir.Wasm.Module)
    (bytes : ByteArray) (decoded : Wasm.Module)
    (indices : ModuleIndexAgreement source) (bounds : ModuleByteBounds source)
    (sourceExportsNonempty : source.exports.toList ≠ [])
    (encoded : Fir.Wasm.Emit.encode source = .ok bytes)
    (decodedOk : decodeWasmModule bytes = .ok decoded) :
    decoded.exports = exportRows source := by
  have valid := FirTalos.Binary.CompilerImports.encode_success_valid source bytes encoded
  have encodedValidated := encoded
  rw [FirTalos.Binary.CompilerImports.encode_eq_encodeValidated_of_valid source valid]
    at encodedValidated
  rw [encodeValidated_sections] at encodedValidated
  cases fieldsResult : emittedSections source with
  | error error => simp [fieldsResult, Except.map] at encodedValidated
  | ok fields =>
      rw [fieldsResult] at encodedValidated
      change (Except.ok (ByteArray.mk (Fir.Wasm.Emit.header ++ frameSections fields)) :
        Except Fir.Wasm.Emit.EncodeError ByteArray) = .ok bytes at encodedValidated
      have bytesEq : ByteArray.mk (Fir.Wasm.Emit.header ++ frameSections fields) = bytes :=
        Except.ok.inj encodedValidated
      have emittedRows := emittedSections_export_fields source indices sourceExportsNonempty
        fields fieldsResult
      obtain ⟨payloadEq, sectionPresent⟩ := emittedRows
      have exportRead : readExact (readVector readExport)
          (encodeVector ((exportList source).map exportItemBytes)).toList =
            .ok (exportList source) := by
        exact readExact_production (exportPayload source indices bounds).2
      have everyExport : ∀ payload, (7, payload) ∈ fields →
          readExact (readVector readExport) payload.toList = .ok (exportList source) := by
        intro payload member
        rw [payloadEq payload member]
        exact exportRead
      have decoded' := decodedOk
      rw [← bytesEq] at decoded'
      unfold decodeWasmModule at decoded'
      simp only [Array.toList_append, Fir.Wasm.Emit.header, List.cons_append,
        List.nil_append, Bind.bind, Except.bind] at decoded'
      cases parsed : readSections (frameSections fields).size 0 emptySections
          (frameSections fields).toList with
      | error error =>
          change (do
            let result ← readSections (frameSections fields).size 0 emptySections
              (frameSections fields).toList
            assemble result) = .ok decoded at decoded'
          exfalso
          simp [parsed, Bind.bind, Except.bind] at decoded'
      | ok final =>
          have assembled : assemble final = .ok decoded := by
            change (do
              let result ← readSections (frameSections fields).size 0 emptySections
                (frameSections fields).toList
              assemble result) = .ok decoded at decoded'
            simpa only [parsed, Bind.bind, Except.bind] using decoded'
          have exportRowsParsed := readSections_exports_of_framed fields
            (frameSections fields).size 0 emptySections final (exportList source)
            everyExport parsed
          rcases exportRowsParsed with ⟨hasExport, sectionsEq⟩ | ⟨noExport, _⟩
          · have decodedRows := assemble_exports_eq final decoded assembled
            rw [sectionsEq] at decodedRows
            have filterExports :
                (exportList source).filterMap (fun (kind, name, index) =>
                  if kind == 0 then some { name, funcIdx := index : Wasm.Export } else none) =
                  exportRows source := by
              simp [exportList, List.filterMap_map, Function.comp_def,
                functionExportItem, memoryExportItem]
            exact decodedRows.trans filterExports
          · obtain ⟨payload, member⟩ := sectionPresent
            exact (noExport payload member).elim

theorem compileBinary_success_decoded_exports_requested
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name)
    (bytes : ByteArray) (decoded : Wasm.Module)
    (decodedOk : decodeWasmModule bytes = .ok decoded)
    (boundedOutput : BoundedCompileBinaryLinkedOutput program entries bytes)
    (entry : Lean.Name) (entryMem : entry ∈ entries) :
    ∃ exported, exported ∈ decoded.exports ∧
      exported.name = (Fir.Wasm.Symbol.binaryName entry).toString := by
  obtain ⟨linked, output, linkedBounds⟩ := boundedOutput
  obtain ⟨_success, importsEmpty, _memory, linkedExports, encoded⟩ := output
  have sourceExportsNonempty : linked.exports.toList ≠ [] := by
    rw [linkedExports]
    simp
  have valid := FirTalos.Binary.CompilerImports.encode_success_valid linked bytes encoded
  have indices := FirTalos.Binary.CompilerImports.moduleIndexAgreement_of_valid_closed
    linked valid importsEmpty bytes encoded
  have decodedExports := decodeWasmModule_exports_eq_of_encode_success linked bytes decoded
    indices linkedBounds sourceExportsNonempty encoded decodedOk
  have physicalMem : Fir.Wasm.Symbol.binaryName entry ∈ linked.exports.toList := by
    rw [linkedExports]
    simp only [Array.toList_push, Array.toList_append]
    have mappedMem : Fir.Wasm.Symbol.binaryName entry ∈
        (entries.map Fir.Wasm.Symbol.binaryName).toList := by
      have entryMemList : entry ∈ entries.toList := by simpa using entryMem
      simpa only [Array.toList_map] using
        (List.mem_map.mpr ⟨entry, entryMemList, rfl⟩)
    have withAllocator : Fir.Wasm.Symbol.binaryName entry ∈
        (entries.map Fir.Wasm.Symbol.binaryName).toList ++
          Fir.Wasm.Emit.ResidentLinker.allocatorExports.toList :=
      List.mem_append_left _ mappedMem
    exact List.mem_append_left _ withAllocator
  have rowName : (Fir.Wasm.Symbol.binaryName entry).toString ∈
      (exportRows linked).map Wasm.Export.name := by
    rw [(functionExports linked indices).2.1]
    exact List.mem_map.mpr ⟨Fir.Wasm.Symbol.binaryName entry, physicalMem, rfl⟩
  obtain ⟨exported, exportMem, exportName⟩ := List.mem_map.mp rowName
  rw [decodedExports]
  exact ⟨exported, exportMem, exportName⟩

/-- A decoded matching export is visible to Talos's actual exported-function
lookup, which scans the Wasm export vector and returns its function index. -/
private theorem findExport_some_of_export_mem (module : Wasm.Module) (name : String)
    (member : ∃ exported ∈ module.exports, exported.name = name) :
    ∃ index, module.findExport name = some index := by
  obtain ⟨exported, exportedMem, nameEq⟩ := member
  by_contra noIndex
  have lookupNone : module.exports.find? (·.name = name) = none := by
    cases found : module.exports.find? (·.name = name) with
    | none => rfl
    | some candidate =>
        have foundIndex : module.findExport name = some candidate.funcIdx := by
          simp [Wasm.Module.findExport, found]
        exact False.elim (noIndex ⟨candidate.funcIdx, foundIndex⟩)
  have noMatch := (List.find?_eq_none.mp lookupNone) exported exportedMem
  exact noMatch (by simp [nameEq])

/-- Canonical binary export lookup over decoded Talos modules. The second
component is a placeholder ABI; this lookup is used only for the backend's
presence check, and the index is Talos's real `Module.findExport` result. -/
def decodedWasmExportLookup (bytes : ByteArray) (name : Lean.Name) :
    Option (Nat × Unit) := do
  let decoded ← (decodeWasmModule bytes).toOption
  let index ← decoded.findExport name.toString
  pure (index, ())

theorem decodedWasmExportLookup_some_of_decoded_member (bytes : ByteArray)
    (decoded : Wasm.Module) (name : Lean.Name)
    (decodedOk : decodeWasmModule bytes = .ok decoded)
    (member : ∃ exported ∈ decoded.exports, exported.name = name.toString) :
    (decodedWasmExportLookup bytes name).isSome = true := by
  obtain ⟨index, found⟩ := findExport_some_of_export_mem decoded name.toString member
  unfold decodedWasmExportLookup
  rw [decodedOk]
  simp [Except.toOption, found]

theorem compileBinary_success_decoded_lookup_requested
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name)
    (bytes : ByteArray) (decoded : Wasm.Module)
    (decodedOk : decodeWasmModule bytes = .ok decoded)
    (boundedOutput : BoundedCompileBinaryLinkedOutput program entries bytes)
    (entry : Lean.Name) (entryMem : entry ∈ entries) :
    (decodedWasmExportLookup bytes (Fir.Wasm.Symbol.binaryName entry)).isSome = true := by
  obtain ⟨exported, exportMem, exportName⟩ :=
    compileBinary_success_decoded_exports_requested program entries bytes decoded
      decodedOk boundedOutput entry entryMem
  exact decodedWasmExportLookup_some_of_decoded_member bytes decoded
    (Fir.Wasm.Symbol.binaryName entry) decodedOk ⟨exported, exportMem, exportName⟩

theorem compileBinary_success_decoded_lookup_all_requested
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name)
    (bytes : ByteArray) (decoded : Wasm.Module)
    (decodedOk : decodeWasmModule bytes = .ok decoded)
    (boundedOutput : BoundedCompileBinaryLinkedOutput program entries bytes) :
    entries.all (fun entry =>
      (decodedWasmExportLookup bytes (Fir.Wasm.Symbol.binaryName entry)).isSome) = true := by
  rw [Array.all_eq_true_iff_forall_mem]
  intro entry entryMem
  exact compileBinary_success_decoded_lookup_requested program entries bytes decoded
    decodedOk boundedOutput entry entryMem

/-- Once the concrete decoder succeeds, the binary backend's real per-entry
`findExport` gate accepts the exact bytes produced by `compileBinary`. -/
theorem binaryBackend_decodedWasmLookup_compile_of_success
    (program : Fir.LeanIR.ImpureProgram) (entries : Array Lean.Name)
    (bytes : ByteArray) (decoded : Wasm.Module)
    (decodedOk : decodeWasmModule bytes = .ok decoded)
    (boundedOutput : BoundedCompileBinaryLinkedOutput program entries bytes) :
    (Fir.Compiler.Contract.binaryBackend decodedWasmExportLookup).compile program entries =
      .ok bytes := by
  have success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes := by
    obtain ⟨_, output, _⟩ := boundedOutput
    exact output.1
  change (do
    let artifact ← Fir.Compiler.Contract.compileBinary program entries
    if entries.all (fun entry =>
        (decodedWasmExportLookup artifact (Fir.Wasm.Symbol.binaryName entry)).isSome) then
      return artifact
    else throw "missing requested export in decoded .wasm binary") = .ok bytes
  simp only [success, Bind.bind, Except.bind]
  rw [compileBinary_success_decoded_lookup_all_requested program entries bytes decoded
    decodedOk boundedOutput]
  rfl

end FirTalos.Binary.CompilerExports
