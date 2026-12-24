import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.CompilerExports
import FirTalos.HostedAdapterCoverage

/-!
# Compiled binaries decode

The encoder writes sizes and indices as u32 and does not check that they fit.
This file bounds the source sizes by the size of the emitted file. A compiled
binary of at most `maxBytes` bytes therefore always decodes.
-/

set_option autoImplicit false

namespace FirTalos.Binary.CompiledDecode

open Fir.Wasm.Emit FirTalos.Binary.BinaryRoundTrip
open WasmBinaryDecoder
open FirTalos.Binary.CompilerImports
open FirTalos.Binary.BinaryRoundTrip.ClosedBinary
open private Context Context.mk encodeU32 encodeVector concat encodeSignature encodeInstruction encodeInstructions
  encodeFunctionBody encodeExport encodeMemoryExport encodeGlobal encodeDataSegment encodeName
  encodeSection buildEncodeIndex encodeValueType zeroGlobal encodeI32 encodeI64 encodeF32 encodeF64
  from Fir.Wasm.Emit.Binary
open private concat_size encodeInstructions_cons frameSections selectSections emittedChoices
  emittedSections encodeValidated_sections signatures globalRows memoryExportName costs_mono
  constantCosts cost_le_sum SectionChoice functionEncodeContext
  from FirTalos.Binary.RoundTrip
open private boundOk from FirTalos.HostedAdapterCoverage

/-- Every compiled binary up to this size decodes: 256 MiB. -/
def maxBytes : Nat := 2 ^ 28

/-! ## The emitted bytes bound the source sizes -/

private theorem u32_pos (n : Nat) : 1 ≤ (encodeU32 n).size := by
  rw [encodeU32.eq_def]
  split <;> simp

private theorem vector_ge (xs : List Bytes) :
    (xs.map Array.size).sum + 1 ≤ (encodeVector xs).size := by
  have := u32_pos xs.length
  simp only [encodeVector, Array.size_append, concat_size]
  omega

private theorem plain_ge {ctx : Context} {i : Fir.Wasm.Instruction} {bytes : Bytes}
    (plain : FirTalos.instructionLabelIndependent i = true ∨ ∃ label, i = .br label)
    (ok : encodeInstruction ctx i = .ok bytes) :
    instructionByteBound i ≤ 11 * bytes.size := by
  have bound : instructionByteBound i = 11 := by
    cases i <;> first
      | (rcases plain with h | ⟨_, h⟩ <;> contradiction)
      | rw [instructionByteBound.eq_def]
  rw [bound]
  suffices 1 ≤ bytes.size by omega
  cases i <;> rw [encodeInstruction.eq_def] at ok <;>
    try (rcases plain with h | ⟨_, h⟩ <;> contradiction)
  all_goals
    simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at ok
    first
    | (cases ok; simp only [Array.size_append, List.size_toArray, List.length_cons]; omega)
    | (split at ok
       · cases ok; simp only [Array.size_append, List.size_toArray, List.length_cons]; omega
       · cases ok)

mutual

private theorem instruction_ge {ctx : Context} {i : Fir.Wasm.Instruction} {bytes : Bytes}
    (ok : encodeInstruction ctx i = .ok bytes) :
    instructionByteBound i ≤ 11 * bytes.size := by
  cases i with
  | block label body | loop label body =>
    rw [encodeInstruction.eq_def] at ok
    obtain ⟨inner, emitted, eq⟩ := boundOk ok
    cases eq
    have := instructions_ge emitted
    simp only [instructionByteBound.eq_def, Array.size_append, List.size_toArray,
      List.length_cons, List.length_nil]
    omega
  | ifElse yes no =>
    rw [encodeInstruction.eq_def] at ok
    obtain ⟨a, ha, next⟩ := boundOk ok
    obtain ⟨b, hb, eq⟩ := boundOk next
    cases eq
    have := instructions_ge ha
    have := instructions_ge hb
    simp only [instructionByteBound.eq_def, Array.size_append, List.size_toArray,
      List.length_cons, List.length_nil]
    omega
  | br label => exact plain_ge (.inr ⟨label, rfl⟩) ok
  | _ => exact plain_ge (.inl rfl) ok
termination_by sizeOf i

private theorem instructions_ge {ctx : Context} {is : List Fir.Wasm.Instruction} {bytes : Bytes}
    (ok : encodeInstructions ctx #[] is = .ok bytes) :
    instructionsByteBound is ≤ 11 * bytes.size := by
  cases is with
  | nil => rw [instructionsByteBound.eq_def]; exact Nat.zero_le _
  | cons i rest =>
    rw [encodeInstructions_cons] at ok
    obtain ⟨a, ha, next⟩ := boundOk ok
    obtain ⟨b, hb, eq⟩ := boundOk next
    cases eq
    have := instruction_ge ha
    have := instructions_ge hb
    rw [instructionsByteBound.eq_def]
    simp only [Array.size_append]
    omega
termination_by sizeOf is

end

private theorem function_ge {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {bytes : Bytes}
    (ok : encodeFunctionBody m m.checkIndex (buildEncodeIndex m) fn = .ok bytes) :
    functionByteBound fn ≤ 11 * bytes.size := by
  unfold encodeFunctionBody at ok
  obtain ⟨body, emitted, next⟩ := boundOk ok
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at next
  split at next <;> try contradiction
  cases next
  have code := instructions_ge emitted
  have locals := vector_ge (fn.locals.toList.map fun (_, kind) => encodeU32 1 ++ #[encodeValueType kind.valueType])
  have one : (encodeU32 1).size = 1 := by rw [encodeU32.eq_def]; rfl
  simp only [List.map_map, Function.comp_def, Array.size_append, one, List.size_toArray,
    List.length_cons, List.length_nil, constantCosts, Array.length_toList] at locals
  simp only [functionByteBound, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
  omega

private theorem signature_ge (sig : Fir.Wasm.Signature) :
    3 + sig.params.size + sig.results.size ≤ (encodeSignature sig).size := by
  have lane (a : Array Fir.Wasm.AbiKind) := vector_ge (a.toList.map fun k => #[encodeValueType k.valueType])
  have ps := lane sig.params
  have rs := lane sig.results
  simp only [List.map_map, Function.comp_def, List.size_toArray, List.length_cons, List.length_nil,
    constantCosts, Array.length_toList] at ps rs
  simp only [encodeSignature, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
  omega

private theorem name_ge (s : String) : 1 + s.toUTF8.size ≤ (encodeName s).size := by
  have := u32_pos s.toUTF8.size
  simp only [encodeName, Array.size_append]
  change _ ≤ _ + s.toUTF8.size
  omega

private theorem export_ge {index} {n : Lean.Name} {bytes : Bytes}
    (ok : encodeExport index n = .ok bytes) : 11 + n.toString.toUTF8.size ≤ 11 * bytes.size := by
  unfold encodeExport at ok
  split at ok
  · cases ok
    have := name_ge n.toString
    simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
    omega
  · cases ok

private theorem memoryExport_ge (s : String) :
    11 + s.toUTF8.size ≤ 11 * (encodeMemoryExport s).size := by
  have := name_ge s
  simp only [encodeMemoryExport, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
  omega

private theorem global_ge (g : Fir.Wasm.GlobalDecl) : 14 ≤ 11 * (encodeGlobal g).size := by
  unfold encodeGlobal
  simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
  omega

private theorem data_ge (d : Fir.Wasm.DataSegment) :
    13 + d.bytes.size ≤ 11 * (encodeDataSegment d).size := by
  simp only [encodeDataSegment, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
  omega

private theorem map_sum {α : Type} (k : Nat) (xs : List α) (f : α → Bytes) (cost : α → Nat)
    (each : ∀ x, cost x ≤ k * (f x).size) :
    (xs.map cost).sum ≤ k * ((xs.map f).map Array.size).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := each x
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

private theorem mapM_sum {α ε : Type} {f : α → Except ε Bytes} {cost : α → Nat}
    (each : ∀ x y, f x = .ok y → cost x ≤ 11 * y.size) {xs : List α} {ys : List Bytes}
    (ok : xs.mapM f = .ok ys) : (xs.map cost).sum ≤ 11 * (ys.map Array.size).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, hy, next⟩ := boundOk ok
    obtain ⟨rest, hr, eq⟩ := boundOk next
    cases eq
    have := each x y hy
    have := ih hr
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

private theorem section_sum {skip : Bool} {id : UInt8} {ys : List Bytes} {choices : List SectionChoice}
    (present : (skip, id, encodeVector ys) ∈ choices) (empty : skip = true → ys = []) :
    (ys.map Array.size).sum ≤ (frameSections (selectSections choices)).size := by
  cases skip with
  | true => simp [empty rfl]
  | false =>
    suffices (encodeVector ys).size ≤ (frameSections (selectSections choices)).size by
      have := vector_ge ys
      omega
    induction choices with
    | nil => cases present
    | cons c rest ih =>
      rcases List.mem_cons.mp present with rfl | later
      · simp only [selectSections, List.filterMap_cons, Bool.false_eq_true, ite_false,
          frameSections, encodeSection, Array.size_append]
        omega
      · have := ih later
        obtain ⟨skip, id', payload⟩ := c
        cases skip <;>
          simp only [selectSections, List.filterMap_cons, Bool.false_eq_true, ite_false, ite_true,
            frameSections, encodeSection, Array.size_append] at this ⊢ <;> omega

/-- The file size bounds every count and section size of its source module. -/
theorem bounds_of_size {source : Fir.Wasm.Module} {bytes : ByteArray}
    (encoded : encodeValidated source = .ok bytes) (closed : source.imports = #[])
    (size : bytes.size ≤ maxBytes) :
    ModuleByteBounds source ∧
      ∀ fn ∈ source.functions.toList, fn.params.size + fn.locals.size < 2 ^ 32 := by
  rw [encodeValidated_sections, emittedSections] at encoded
  cases emitted : emittedChoices source with
  | error => simp [emitted, Except.map] at encoded
  | ok choices =>
    simp only [emitted, Except.map, Except.ok.injEq] at encoded
    have total : (frameSections (selectSections choices)).size ≤ maxBytes := by
      refine Nat.le_trans ?_ size
      rw [← encoded]
      change _ ≤ (header ++ frameSections (selectSections choices)).size
      simp
    unfold emittedChoices at emitted
    obtain ⟨functionExports, exportsOk, next⟩ := boundOk emitted
    obtain ⟨code, codeOk, eq⟩ := boundOk next
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at eq
    have types := section_sum (choices := choices) (id := 1) (ys := (signatures source).map encodeSignature)
      (skip := (signatures source).isEmpty) (by rw [← eq]; simp [signatures]) (by simp)
    have functions := section_sum (choices := choices) (id := 3) (skip := source.functions.isEmpty)
      (ys := source.functions.toList.zipIdx.map fun (_, n) => encodeU32 (source.imports.size + n))
      (by rw [← eq]; simp) (by intro h; simp [Array.isEmpty_iff.mp h])
    have globals := section_sum (choices := choices) (id := 6) (ys := (globalRows source).map encodeGlobal)
      (skip := (source.cacheGlobalKinds.map zeroGlobal ++ source.globals).isEmpty)
      (by rw [← eq]; simp [globalRows]) (by intro h; simp [globalRows, Array.isEmpty_iff.mp h])
    have codes := section_sum (choices := choices) (id := 10) (skip := source.functions.isEmpty) (ys := code)
      (by rw [← eq]; simp) (by
        intro h
        rw [Array.isEmpty_iff.mp h] at codeOk
        cases codeOk; rfl)
    have datas := section_sum (choices := choices) (id := 11) (skip := source.dataSegments.isEmpty)
      (ys := source.dataSegments.toList.map encodeDataSegment)
      (by rw [← eq]; simp) (by intro h; simp [Array.isEmpty_iff.mp h])
    have exports : ((functionExports ++ (memoryExportName source).toList.map encodeMemoryExport).map
        Array.size).sum ≤ (frameSections (selectSections choices)).size := by
      cases name : source.memory.bind (·.exportName) with
      | none =>
        exact section_sum (id := 7) (skip := functionExports.isEmpty) (by
          rw [← eq]; simp [name, memoryExportName]) (by simp [name, memoryExportName])
      | some n =>
        exact section_sum (id := 7) (skip := false) (by
          rw [← eq]; simp [name, memoryExportName]) (by simp)
    have typeCost := map_sum 11 (signatures source) encodeSignature
      (fun s => 11 + s.params.size + s.results.size) (fun s => by have := signature_ge s; omega)
    have functionCost : 5 * source.functions.size ≤ 5 * ((source.functions.toList.zipIdx.map
        fun (_, n) => encodeU32 (source.imports.size + n)).map Array.size).sum := by
      have := map_sum 5 source.functions.toList.zipIdx
        (fun (_, n) => encodeU32 (source.imports.size + n)) (fun _ => 5)
        (fun x => by have := u32_pos (source.imports.size + x.2); simp only; omega)
      rwa [constantCosts, List.length_zipIdx, Array.length_toList] at this
    have globalCost := map_sum 11 (globalRows source) encodeGlobal (fun _ => 14) global_ge
    have codeCost := mapM_sum (cost := functionByteBound) (fun _ _ => function_ge) codeOk
    have dataCost := map_sum 11 source.dataSegments.toList encodeDataSegment
      (fun d => 13 + d.bytes.size) data_ge
    have exportCost := mapM_sum (fun _ _ => export_ge) exportsOk
    have memoryCost := map_sum 11 (memoryExportName source).toList encodeMemoryExport
      (fun n => 11 + n.toUTF8.size) memoryExport_ge
    simp only [constantCosts] at globalCost
    simp only [List.map_append, List.sum_append] at exports
    simp only [maxBytes] at total
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show 5 + _ < 2 ^ 32; omega
    · simp [closed]
    · exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (functionCost.trans (Nat.mul_le_mul_left 5 functions)) 5) (by omega)
    · show 5 + _ < 2 ^ 32; omega
    · show 5 + _ + _ < 2 ^ 32; omega
    · show 5 + _ < 2 ^ 32; omega
    · show 5 + _ < 2 ^ 32; omega
    · intro fn member
      have params := map_sum 1 (signatures source) encodeSignature (fun s => s.params.size)
        (fun s => by have := signature_ge s; omega)
      have one := cost_le_sum (fun s : Fir.Wasm.Signature => s.params.size)
        (x := fn.signature) (xs := signatures source) (by
          simp only [signatures, List.mem_append, List.mem_map]
          exact .inr ⟨fn, member, rfl⟩)
      have locals := cost_le_sum functionByteBound member
      simp only [functionByteBound] at locals
      have same : fn.signature.params.size = fn.params.size := by simp [Fir.Wasm.Function.signature]
      rw [same] at one
      omega

/-! ## Checked code uses indices that fit -/

private theorem controls_fit {ctx : Fir.Wasm.CheckContext} {stack : Option Fir.Wasm.OperandStack}
    {flow : Fir.Wasm.Flow} {body : List Fir.Wasm.Instruction} {depth : Nat}
    (few : ctx.globalKinds.size < 2 ^ 32) (room : depth + instructionsByteBound body < 2 ^ 32)
    (checked : Fir.Wasm.checkInstructions ctx stack body = .ok flow) :
    controlsFit depth body = true := by
  cases hBody : body with
  | nil => rw [controlsFit.eq_def]
  | cons inst rest =>
    rw [hBody, Fir.Wasm.checkInstructions_cons] at checked
    rw [hBody, instructionsByteBound.eq_def] at room
    simp only at room
    obtain ⟨first, one, next⟩ := boundOk checked
    obtain ⟨last, tail, _⟩ := boundOk next
    have restFits : controlsFit depth rest = true := controls_fit few (by omega) tail
    rw [controlsFit.eq_def]
    simp only [restFits, Bool.and_true]
    generalize hInst : inst = tag at one room ⊢
    cases tag
    case globalGet i k | globalSet i k =>
      cases found : ctx.globalKinds[i]? with
      | none => simp [Fir.Wasm.checkInstruction, found] at one
      | some _ =>
        have := (Array.getElem?_eq_some_iff.mp found).1
        rw [controlFits.eq_def]
        exact decide_eq_true (by omega)
    case br x =>
      rw [controlFits.eq_def]
      exact decide_eq_true (by omega)
    case block x code | loop x code =>
      rw [Fir.Wasm.checkInstruction] at one
      obtain ⟨inner, validated, _⟩ := boundOk one
      rw [instructionByteBound.eq_def] at room
      simp only at room
      rw [controlFits.eq_def]
      refine controls_fit (body := code) ?_ (by omega) validated
      exact few
    case ifElse yes no =>
      rw [Fir.Wasm.checkInstruction] at one
      obtain ⟨arg, _, next⟩ := boundOk one
      obtain ⟨_, hYes, more⟩ := boundOk next
      obtain ⟨_, hNo, _⟩ := boundOk more
      rw [instructionByteBound.eq_def] at room
      simp only at room
      rw [controlFits.eq_def]
      exact Bool.and_eq_true_iff.mpr
        ⟨controls_fit few (by omega) hYes, controls_fit few (by omega) hNo⟩
    all_goals rw [controlFits.eq_def]
termination_by sizeOf body
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals omega

theorem instructionsFit_of_size {source : Fir.Wasm.Module} {bytes : ByteArray}
    (valid : Fir.Wasm.validateModule source = .ok ())
    (encoded : encode source = .ok bytes) (closed : source.imports = #[])
    (size : bytes.size ≤ maxBytes) : ModuleInstructionsFit source := by
  obtain ⟨bounds, locals⟩ := bounds_of_size
    (encode_eq_encodeValidated_of_valid source valid ▸ encoded) closed size
  intro fn member
  obtain ⟨flow, checked⟩ := Fir.Wasm.checkInstructions_ok_of_validateFunction source fn
    (Fir.Wasm.validateFunction_ok_of_validateModule source fn valid member)
  have distinct : (source.functions.toList.map Fir.Wasm.Function.name).Nodup := by
    simpa using (List.nodup_append.mp
      (FirTalos.Concrete.declarationNames_nodup_of_validateModule valid)).2.1
  have count := bounds.functions
  have code := cost_le_sum functionByteBound member
  have codes := bounds.code
  have globals := bounds.globals
  simp only [functionByteBound] at code
  refine closedFit source fn closed (locals fn member) (by omega)
    (closedLookups source closed distinct).1 (controls_fit ?_ (by omega) checked)
  change source.globalKinds.size < 2 ^ 32
  simp only [globalRows, Array.length_toList, Array.size_append, Array.size_map] at globals
  simp only [Fir.Wasm.Module.globalKinds, Array.size_append, Array.size_map]
  omega

/-! ## Compiled binaries -/

/-- The bytes of `source`, its translated functions and the decoded module. -/
structure Decoded (source : Fir.Wasm.Module) (bytes : ByteArray) (rows : List Wasm.Function)
    (decoded : Wasm.Module) : Prop where
  valid : Fir.Wasm.validateModule source = .ok ()
  closed : source.imports = #[]
  hasMemory : source.memory.isSome
  encoded : encode source = .ok bytes
  translated : source.functions.toList.mapM (FirTalos.function source) = .ok rows
  parsed : decodeWasmModule bytes = .ok decoded
  layout : DecodedLayout source rows decoded

/-- Every compiled binary of at most 256 MiB decodes, and the decoded module
has the functions, memory, data, globals and exports of its source module. -/
theorem compileBinary_decodes {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {bytes : ByteArray} (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes)
    (size : bytes.size ≤ maxBytes) :
    ∃ source rows decoded, Decoded source bytes rows decoded := by
  obtain ⟨source, closed, hasMemory, encoded⟩ :=
    compileBinary_success_has_closed_encoded_module program entries bytes success
  have valid := encode_success_valid source bytes encoded
  have same := encode_eq_encodeValidated_of_valid source valid ▸ encoded
  obtain ⟨rows, translated⟩ := FirTalos.HostedSteps.functions_of_checked valid
  obtain ⟨bytes', decoded, encoded', _, parsed, layout⟩ :=
    decodeModule_of_translated source rows valid translated
      (moduleIndexAgreement_of_valid_closed source valid closed bytes encoded)
      (instructionsFit_of_size valid encoded closed size)
      (bounds_of_size same closed size).1 (.inr hasMemory)
  cases Except.ok.inj (encoded'.symm.trans same)
  exact ⟨source, rows, decoded, valid, closed, hasMemory, encoded, translated, parsed, layout⟩

/-- A compiled binary of at most 256 MiB gives an artifact for each requested
entry. Coverage of the binary backend is then a question about the compiler. -/
theorem artifact_of_compileBinary {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {entry : Lean.Name} (member : entry ∈ entries) {bytes : ByteArray}
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes)
    (size : bytes.size ≤ maxBytes) :
    Nonempty (Fir.Compiler.CompiledArtifact (Fir.Compiler.Contract.binaryBackend
      FirTalos.Binary.CompilerExports.decodedWasmExportLookup) program entries entry) := by
  obtain ⟨_, _, decoded, d⟩ := compileBinary_decodes success size
  exact (FirTalos.Binary.CompilerExports.decodedArtifact_iff program entries entry member).mpr
    ⟨bytes, decoded, success, d.parsed⟩

end FirTalos.Binary.CompiledDecode
