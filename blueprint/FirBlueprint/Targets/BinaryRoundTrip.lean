import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.Binary
import FirBlueprint.Targets.NatAddResidentLinked
import FirBlueprint.Targets.WasmBinaryDecoder

/-!
Byte-level round trips for the FIR WebAssembly binary encoder.
-/

set_option autoImplicit false

namespace FirBlueprint.Targets.BinaryRoundTrip

open WasmBinaryDecoder
open private encodeU32 encodeI32 encodeI64 encodeCore from Fir.Wasm.Emit.Binary

/-- Canonical unsigned LEB128, with no trailing high zero groups. -/
def encodeUnsigned (value : Nat) : List UInt8 :=
  if value < 128 then [UInt8.ofNat value]
  else UInt8.ofNat (value % 128 + 128) :: encodeUnsigned (value / 128)
termination_by value
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem byteNat (value : Nat) (bounded : value < 256) :
    (UInt8.ofNat value).toNat = value :=
  UInt8.toNat_ofNat_of_lt bounded

private theorem decodeLEB_continue (signed : Bool) (width value : Nat)
    (wide : 7 < width) (low : 128 ≤ value) (high : value < 256) (input : List UInt8) :
    decodeLEB signed width (UInt8.ofNat value :: input) =
      (decodeLEB signed (width - 7) input).map
        (fun (upper, rest) => (value - 128 + 128 * upper, rest)) := by
  rw [decodeLEB.eq_def]
  simp only [byteNat _ high, low, wide, ite_true]
  cases decodeLEB signed (width - 7) input <;> rfl

private theorem splitWidth (width : Nat) (wide : 7 ≤ width) :
    2 ^ width = 128 * 2 ^ (width - 7) := by
  conv => lhs; rw [show width = 7 + (width - 7) by omega, Nat.pow_add]

private theorem decodeLEB_encodeUnsigned (width value : Nat)
    (bounded : value < 2 ^ width) (rest : List UInt8) :
    decodeLEB false width (encodeUnsigned value ++ rest) = .ok (value, rest) := by
  induction width using Nat.strongRecOn generalizing value with
  | ind width ih =>
    rw [encodeUnsigned.eq_def]
    split
    next small =>
      simp only [List.singleton_append]
      rw [decodeLEB.eq_def]
      simp [byteNat value (by omega), Nat.not_le.mpr small, bounded]
    next large =>
      have wide : 7 < width := by
        by_cases narrow : width ≤ 7
        · have := Nat.pow_le_pow_right (show 0 < 2 by decide) narrow
          omega
        · omega
      have quotientBound : value / 128 < 2 ^ (width - 7) := by
        rw [splitWidth width (by omega)] at bounded
        omega
      simp only [List.cons_append]
      rw [decodeLEB_continue false width _ wide (by omega) (by omega)]
      rw [ih (width - 7) (by omega) (value / 128) quotientBound]
      simp [Except.map, Nat.mod_add_div]

/-- Decode any canonical u32 prefix and leave the byte suffix untouched. -/
theorem decodeU32_encodeU32 (value : Nat) (bounded : value < 2 ^ 32) (rest : List UInt8) :
    decodeU32 (encodeUnsigned value ++ rest) = .ok (value, rest) :=
  decodeLEB_encodeUnsigned 32 value bounded rest

private theorem encodeU32_toList (value : Nat) :
    (encodeU32 value).toList = encodeUnsigned value := by
  induction value using Nat.strongRecOn with
  | ind value ih =>
    rw [encodeU32.eq_def, encodeUnsigned.eq_def]
    split
    next small => simp [Nat.mod_eq_of_lt small]
    next large =>
      have decreases : value / 128 < value := Nat.div_lt_self (by omega) (by decide)
      simp [ih _ decreases]

/-- FIR's production u32 encoding decodes to the original bounded value. -/
theorem decodeU32_production (value : Nat) (bounded : value < 2 ^ 32) (rest : List UInt8) :
    decodeU32 ((encodeU32 value).toList ++ rest) = .ok (value, rest) := by
  rw [encodeU32_toList]
  exact decodeU32_encodeU32 value bounded rest

/-- Produce `groups` continuation bytes followed by a sign-extended final byte. -/
private def encodeSignedFixed (terminalBits : Nat) : Nat → Nat → List UInt8
  | 0, value =>
    [UInt8.ofNat (if value < 2 ^ (terminalBits - 1) then value
      else value + (128 - 2 ^ terminalBits))]
  | groups + 1, value =>
    UInt8.ofNat (value % 128 + 128) :: encodeSignedFixed terminalBits groups (value / 128)

private theorem decodeLEB_encodeSignedFixed (terminalBits : Nat)
    (nonzero : 0 < terminalBits) (small : terminalBits ≤ 7) (groups value : Nat)
    (bounded : value < 2 ^ (terminalBits + 7 * groups)) (rest : List UInt8) :
    decodeLEB true (terminalBits + 7 * groups)
      (encodeSignedFixed terminalBits groups value ++ rest) = .ok (value, rest) := by
  induction groups generalizing value with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at bounded ⊢
    have half : 2 ^ terminalBits = 2 * 2 ^ (terminalBits - 1) := by
      conv => lhs; rw [show terminalBits = 1 + (terminalBits - 1) by omega, Nat.pow_add]
    have limit : 2 ^ terminalBits ≤ 128 := Nat.pow_le_pow_right (by decide) small
    simp only [encodeSignedFixed, List.singleton_append]
    by_cases sign : value < 2 ^ (terminalBits - 1)
    · rw [ite_eq_left sign, decodeLEB.eq_def]
      simp [byteNat value (by omega), Nat.not_le.mpr (show value < 64 by omega),
        Nat.not_le.mpr (show value < 128 by omega), sign]
    · have lo : 64 ≤ value + (128 - 2 ^ terminalBits) := by omega
      have hi : value + (128 - 2 ^ terminalBits) < 128 := by omega
      rw [ite_eq_right sign, decodeLEB.eq_def]
      simp only [byteNat _ (show value + (128 - 2 ^ terminalBits) < 256 by omega),
        Nat.not_le.mpr hi, ite_false, lo, decide_true, Bool.true_and, ite_true]
      rw [ite_eq_left (show 128 - (value + (128 - 2 ^ terminalBits)) ≤
        2 ^ (terminalBits - 1) by omega)]
      rw [show 2 ^ terminalBits - (128 - (value + (128 - 2 ^ terminalBits))) = value by omega]
  | succ groups ih =>
    have width : terminalBits + 7 * (groups + 1) - 7 = terminalBits + 7 * groups := by omega
    have quotientBound : value / 128 < 2 ^ (terminalBits + 7 * groups) := by
      rw [splitWidth _ (by omega), width] at bounded
      omega
    simp only [encodeSignedFixed, List.cons_append]
    rw [decodeLEB_continue true _ _ (by omega) (by omega) (by omega), width]
    rw [ih _ quotientBound]
    simp [Except.map, Nat.mod_add_div]

private theorem encodeI32_toList (value : UInt32) :
    (encodeI32 value).toList = encodeSignedFixed 4 4 value.toNat := by
  have sign : ((value >>> (31 : UInt32)) == 0) = decide (value.toNat / 268435456 < 8) := by
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq, ← UInt32.toNat_inj, Nat.shiftRight_eq_div_pow]
    omega
  have top : value.toNat / 268435456 % 16 = value.toNat / 268435456 := by
    have := value.toNat_lt
    omega
  simp [encodeI32, encodeSignedFixed, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    sign, top]

private theorem encodeI64_toList (value : UInt64) :
    (encodeI64 value).toList = encodeSignedFixed 1 9 value.toNat := by
  have bounded : value.toNat / 9223372036854775808 < 2 := by
    have := value.toNat_lt
    omega
  simp only [encodeI64, encodeSignedFixed, List.toList_toArray, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have sign : (value >>> (63 : UInt64)) == 0 ↔
      value.toNat / 9223372036854775808 = 0 := by
    simp [beq_iff_eq, ← UInt64.toNat_inj, Nat.shiftRight_eq_div_pow]
  by_cases zero : value.toNat / 9223372036854775808 = 0
  · have := sign.mpr zero
    simp [this, zero]
  · have := mt sign.mp zero
    have one : value.toNat / 9223372036854775808 = 1 := by omega
    simp [this, one]

/-- FIR's five-byte signed i32 encoding decodes to the original bit pattern. -/
theorem decodeS32_encodeS32 (value : UInt32) (rest : List UInt8) :
    decodeS32 ((encodeI32 value).toList ++ rest) = .ok (value, rest) := by
  rw [encodeI32_toList]
  have h := decodeLEB_encodeSignedFixed 4 (by decide) (by decide) 4
    value.toNat value.toNat_lt rest
  unfold decodeS32
  change (decodeLEB true 32 _).map _ = _
  rw [h]
  simp [Except.map]

/-- FIR's ten-byte signed i64 encoding decodes to the original bit pattern. -/
theorem decodeS64_encodeS64 (value : UInt64) (rest : List UInt8) :
    decodeS64 ((encodeI64 value).toList ++ rest) = .ok (value, rest) := by
  rw [encodeI64_toList]
  have h := decodeLEB_encodeSignedFixed 1 (by decide) (by decide) 9
    value.toNat value.toNat_lt rest
  unfold decodeS64
  change (decodeLEB true 64 _).map _ = _
  rw [h]
  simp [Except.map]

/-- A byte-level section frame with its canonical payload length. -/
def encodeSectionFrame (id : UInt8) (payload : List UInt8) : List UInt8 :=
  id :: encodeUnsigned payload.length ++ payload

private theorem splitAt_length_append {α : Type} (payload rest : List α) :
    (payload ++ rest).splitAt payload.length = (payload, rest) := by
  simp [List.splitAt_eq]

/-- The section reader consumes precisely the declared payload. -/
theorem decodeSection_encodeSection (id : UInt8) (payload rest : List UInt8)
    (bounded : payload.length < 2 ^ 32) :
    decodeSection (encodeSectionFrame id payload ++ rest) = .ok ((id, payload), rest) := by
  simp only [encodeSectionFrame, List.cons_append, List.append_assoc, decodeSection,
    Bind.bind, Pure.pure, StateT.bind, readByte, Except.bind, decodeU32_encodeU32 _ bounded, readBytes,
    splitAt_length_append, beq_self_eq_true, ite_true, StateT.pure, Except.pure]

private theorem extractHeader (tail : Array UInt8) :
    (ByteArray.mk (Fir.Wasm.Emit.header ++ tail)).extract 0 8 =
      ByteArray.mk Fir.Wasm.Emit.header := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  change (Fir.Wasm.Emit.header ++ tail).extract 0 Fir.Wasm.Emit.header.size = Fir.Wasm.Emit.header
  exact Array.extract_append_left.trans Array.extract_size

/-!
The encoder adds an unreachable instruction after this explicit return.
The adapter leaves just the return. Both paths retain the active data segment.
-/

private def layoutProbe : Fir.Wasm.Module := {
  imports := #[]
  functions := #[{
    name := `probe, params := #[], results := #[], locals := #[], body := [.ret] }]
  exports := #[]
  initializers := #[]
  runtimeOperations := #[]
  memory := some { pagesMin := 1 }
  dataSegments := #[{ offset := 0, bytes := #[42] }] }

private def layoutProbeBytes : ByteArray :=
  ⟨#[0, 0x61, 0x73, 0x6d, 1, 0, 0, 0,
    1, 4, 1, 0x60, 0, 0,
    3, 2, 1, 0,
    5, 3, 1, 0, 1,
    10, 6, 1, 4, 0, 0x0f, 0x00, 0x0b,
    11, 11, 1, 0, 0x41, 0x80, 0x80, 0x80, 0x80, 0, 0x0b, 1, 42]⟩

private def bodies (m : Wasm.Module) : List Wasm.Program := m.funcs.map (·.body)

private def dataBytes (m : Wasm.Module) : Option (List (List UInt8)) :=
  m.memory.map fun mem => mem.data.map (·.bytes)

private theorem layoutProbe_valid : Fir.Wasm.validateModule layoutProbe = .ok () := by
  cbv

private theorem layoutProbe_adapted :
    (FirTalos.adapt layoutProbe).map (fun a => (bodies a.wasmModule, dataBytes a.wasmModule)) =
      .ok ([[.ret]], some [[42]]) := by
  cbv

private theorem layoutProbe_encoded :
    Fir.Wasm.Emit.encodeValidated layoutProbe = .ok layoutProbeBytes := by
  cbv

attribute [local cbv_opaque] decodeInstr

@[local cbv_eval] private theorem decodeInstr_unreachable (input : List UInt8) :
    decodeInstr 0x00 input = .ok (.unreachable, input) := rfl

@[local cbv_eval] private theorem decodeInstr_ret (input : List UInt8) :
    decodeInstr 0x0f input = .ok (.ret, input) := rfl

@[local cbv_eval] private theorem decodeInstr_i32 (input : List UInt8) :
    decodeInstr 0x41 input = (Wasm.Instruction.const <$> decodeS32 : Parser _) input := rfl

set_option maxRecDepth 8192 in
private theorem layoutProbe_decoded :
    (decodeWasmModule layoutProbeBytes).map (fun m => (bodies m, dataBytes m)) =
      .ok ([[.ret, .unreachable]], some [[42]]) := by
  cbv

-- Executable coverage of the production bytes, independent of the kernel proofs.
open Fir.Wasm.Emit in
@[noinline] private def encodeAndDecode (linked : Fir.Wasm.Module) : Except String (Nat × Wasm.Module) := do
  let bytes ← (encodeValidated linked).mapError fun _ => "Nat.add binary encoding failed"
  unless bytes.extract 0 8 == ByteArray.mk header do
    throw "Nat.add binary header mismatch"
  return (bytes.size, ← decodeWasmModule bytes)

open Lean in
@[noinline] private def checkDecodedNatAdd (linked : Fir.Wasm.Module) (decoded : Wasm.Module) :
    Except String Unit := do
  decoded.validate
  unless decoded.imports.isEmpty do
    throw "decoded Nat.add unexpectedly imports functions"
  let some entry := decoded.findExport (``sourceNatAdd).toString
    | throw "decoded Nat.add export missing"
  let store := FirTalos.Concrete.initialStore linked decoded
  match Wasm.run 64 decoded entry store [.i32 45, .i32 41] Wasm.HostEnv.empty with
  | .Success values _ =>
    unless values == [.i32 85] do throw "decoded Nat.add did not return i32 85"
  | _ => throw "decoded Nat.add did not terminate successfully"

open Lean Lean.Elab.Command Fir.Wasm Fir.Wasm.Emit in
run_cmd do
  let program ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``natAddProgram
  let .ok symbolic := lowerSupported program | throwError "Nat.add lowering failed"
  let .ok linked := ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic
    | throwError "Nat.add resident linking failed"
  let (size, decoded) ← ofExcept (encodeAndDecode linked)
  ofExcept (checkDecodedNatAdd linked decoded)
  logInfo m!"Decoded resident Nat.add: {size} bytes, version-1 header, zero imports, 20 + 22 returns i32 85"

open private Context Context.mk Context.module Context.function Context.labels Context.index
  Context.localIndices EncodeIndex.callTargets encodeInstruction encodeInstructions findLabelIndex?
  encodeF32 encodeF64 from Fir.Wasm.Emit.Binary
open private Delimiter Delimiter.endBlock Delimiter.elseBranch
  readInstructions readBlockResults readMemArg readLittleEndian decodeSaturatingConversion
  from FirBlueprint.Targets.WasmBinaryDecoder

section Instructions

set_option maxRecDepth 8192

private def pushLabel (context : Context) (label : Option Lean.FVarId) : Context :=
  Context.mk (Context.module context) (Context.index context) (Context.function context)
    (Context.localIndices context) (label :: Context.labels context)

/-- The fast encoder indices agree with the symbolic adapter's lookup order. -/
private structure IndexAgreement (context : Context) : Prop where
  locals : ∀ id, (Context.localIndices context).get? id.name =
    FirTalos.findFVar? ((Context.function context).params.toList ++ (Context.function context).locals.toList) id
  calls : ∀ target, (EncodeIndex.callTargets (Context.index context)).get? target = FirTalos.callIndex? (Context.module context) target

private theorem findLabelIndex_eq (labels : FirTalos.LabelContext) (id : Lean.FVarId) :
    findLabelIndex? labels id = FirTalos.findLabel? labels id := by
  induction labels with
  | nil => rfl
  | cons label labels ih => cases label <;> simp [findLabelIndex?, FirTalos.findLabel?, ih]

private def FitsIndex (result : Option Nat) : Prop :=
  ∀ index, result = some index → index < 2 ^ 32

mutual

/-- The binary grammar uses u32 indices. Memory offsets already have type UInt32. -/
private def InstructionFits (context : Context) : Fir.Wasm.Instruction → Prop
  | .localGet id | .localGetObject id | .localSet id => FitsIndex ((Context.localIndices context).get? id.name)
  | .call target => FitsIndex ((EncodeIndex.callTargets (Context.index context)).get? target)
  | .globalGet index _ | .globalSet index _ => index < 2 ^ 32
  | .br label => FitsIndex (findLabelIndex? (Context.labels context) label)
  | .block label body | .loop label body =>
      InstructionsFit (pushLabel context (some label)) body
  | .ifElse thn els =>
      let nested := (pushLabel context none)
      InstructionsFit nested thn ∧ InstructionsFit nested els
  | _ => True
termination_by source => sizeOf source

private def InstructionsFit (context : Context) : List Fir.Wasm.Instruction → Prop
  | [] => True
  | instruction :: rest => InstructionFits context instruction ∧ InstructionsFit context rest
termination_by source => sizeOf source

end

private theorem decodeU32_single (byte : UInt8) (small : byte.toNat < 128)
    (rest : List UInt8) :
    decodeU32 (byte :: rest) = .ok (byte.toNat, rest) := by
  unfold decodeU32
  rw [decodeLEB.eq_def]
  have bounded : byte.toNat < 4294967296 := Nat.lt_trans small (by decide)
  simp [Nat.not_le.mpr small, bounded]

private theorem readMemArg_production (alignment : UInt8) (small : alignment.toNat < 128)
    (offset : UInt32) (rest : List UInt8) :
    readMemArg (alignment :: ((encodeU32 offset.toNat).toList ++ rest)) =
      .ok (offset, rest) := by
  simp only [readMemArg, Bind.bind, Pure.pure, StateT.bind, StateT.pure, Except.bind, Except.pure,
    decodeU32_single _ small, decodeU32_production _ offset.toNat_lt, UInt32.ofNat_toNat]

private theorem readLittleEndian_prefix (bytes rest : List UInt8) :
    readLittleEndian bytes.length (bytes ++ rest) =
      .ok (bytes.foldr (fun byte n => byte.toNat + 256 * n) 0, rest) := by
  simp only [readLittleEndian, Bind.bind, Pure.pure, StateT.bind, StateT.pure,
    Except.bind, Except.pure, readBytes, splitAt_length_append, beq_self_eq_true, ite_true]

private theorem decodeF32_production (value : UInt32) (rest : List UInt8) :
    decodeInstr 0x43 ((encodeF32 value).toList ++ rest) = .ok (.f32Const value, rest) := by
  have word : UInt32.ofNat
      ((encodeF32 value).toList.foldr (fun byte n => byte.toNat + 256 * n) 0) = value := by
    rw [← UInt32.toNat_inj]
    have bound := value.toNat_lt
    simp [encodeF32, Nat.shiftRight_eq_div_pow, UInt32.toNat_ofNat'] at *
    omega
  have read : readLittleEndian 4 ((encodeF32 value).toList ++ rest) = _ :=
    readLittleEndian_prefix (encodeF32 value).toList rest
  change (do
    let (bits, remaining) ← readLittleEndian 4 ((encodeF32 value).toList ++ rest)
    return (Wasm.Instruction.f32Const (UInt32.ofNat bits), remaining)) = _
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure, read, word]

private theorem decodeF64_production (value : UInt64) (rest : List UInt8) :
    decodeInstr 0x44 ((encodeF64 value).toList ++ rest) = .ok (.f64Const value, rest) := by
  have word : UInt64.ofNat
      ((encodeF64 value).toList.foldr (fun byte n => byte.toNat + 256 * n) 0) = value := by
    rw [← UInt64.toNat_inj]
    have bound := value.toNat_lt
    simp [encodeF64, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat'] at *
    omega
  have read : readLittleEndian 8 ((encodeF64 value).toList ++ rest) = _ :=
    readLittleEndian_prefix (encodeF64 value).toList rest
  change (do
    let (bits, remaining) ← readLittleEndian 8 ((encodeF64 value).toList ++ rest)
    return (Wasm.Instruction.f64Const (UInt64.ofNat bits), remaining)) = _
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure, read, word]

/-- An instruction prefix can be consumed with the same continuation as the unprefixed stream. -/
private def ReadsInstruction (bytes : Fir.Wasm.Emit.Bytes) (instruction : Wasm.Instruction) : Prop :=
  0 < bytes.size ∧ ∀ (fuel : Nat) (allowElse : Bool) (rest suffix : List UInt8)
    (tail : Wasm.Program) (delimiter : Delimiter),
    bytes.size ≤ fuel + 1 →
    readInstructions fuel allowElse rest = .ok ((tail, delimiter), suffix) →
    readInstructions (fuel + 1) allowElse (bytes.toList ++ rest) =
      .ok ((instruction :: tail, delimiter), suffix)

private theorem readPlain (opcode : UInt8) (immediate : List UInt8) (instruction : Wasm.Instruction)
    (plain : opcode ≠ 0x02 ∧ opcode ≠ 0x03 ∧ opcode ≠ 0x04 ∧ opcode ≠ 0x05 ∧ opcode ≠ 0x0b)
    (decoded : ∀ rest, decodeInstr opcode (immediate ++ rest) = .ok (instruction, rest)) :
    ReadsInstruction (opcode :: immediate).toArray instruction := by
  refine ⟨by simp, ?_⟩
  intro fuel allowElse rest suffix tail delimiter _ continued
  simp only [List.toList_toArray, List.cons_append, readInstructions, readByte,
    Bind.bind, Pure.pure, StateT.bind, StateT.pure, Except.bind, Except.pure]
  split <;> try contradiction
  next =>
    split <;> try contradiction
    simp only [StateT.bind, StateT.pure, Bind.bind, Pure.pure, Except.bind, Except.pure,
      decoded, continued]

private theorem readPlain_ofBytes (bytes : Fir.Wasm.Emit.Bytes) (instruction : Wasm.Instruction)
    (nonempty : bytes.toList ≠ [])
    (plain : let opcode := bytes.toList.headD 0
      opcode ≠ 0x02 ∧ opcode ≠ 0x03 ∧ opcode ≠ 0x04 ∧ opcode ≠ 0x05 ∧ opcode ≠ 0x0b)
    (decoded : ∀ rest, decodeInstr (bytes.toList.headD 0) (bytes.toList.tail ++ rest) =
      .ok (instruction, rest)) :
    ReadsInstruction bytes instruction := by
  cases shape : bytes.toList with
  | nil => exact False.elim (nonempty shape)
  | cons opcode immediate =>
    have eq := congrArg List.toArray shape
    rw [Array.toArray_toList] at eq
    rw [eq]
    simpa only [shape, List.headD_cons, List.tail_cons] using
      readPlain opcode immediate instruction (by simpa only [shape, List.headD_cons] using plain)
        (by simpa only [shape, List.headD_cons, List.tail_cons] using decoded)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem readPlain_production (context : Context) (agrees : IndexAgreement context)
    (source : Fir.Wasm.Instruction) (plain : FirTalos.instructionLabelIndependent source = true ∨
      ∃ label, source = .br label)
    (fits : InstructionFits context source) (bytes : Fir.Wasm.Emit.Bytes)
    (instruction : Wasm.Instruction)
    (encoded : encodeInstruction context source = .ok bytes)
    (adapted : FirTalos.instruction (Context.module context) (Context.function context) (Context.labels context) source =
      .ok instruction) :
    ReadsInstruction bytes instruction := by
  cases source <;>
    simp only [encodeInstruction.eq_def, FirTalos.instruction.eq_def, InstructionFits.eq_def,
      FirTalos.instructionLabelIndependent, agrees.locals, agrees.calls, findLabelIndex_eq,
      Bind.bind, Pure.pure, Except.bind, Except.pure, Except.ok.injEq] at encoded adapted fits plain
  all_goals try solve | rcases plain with h | ⟨_, h⟩ <;> contradiction
  case' localGet id =>
    cases lookup : FirTalos.findFVar? ((Context.function context).params.toList ++ (Context.function context).locals.toList) id <;>
      try (rw [lookup] at encoded; contradiction)
    rename_i index
    have bounded := fits index lookup
    rw [lookup] at encoded adapted
    simp only [Except.ok.injEq] at encoded adapted
  case' localGetObject id =>
    cases lookup : FirTalos.findFVar? ((Context.function context).params.toList ++ (Context.function context).locals.toList) id <;>
      try (rw [lookup] at encoded; contradiction)
    rename_i index
    have bounded := fits index lookup
    rw [lookup] at encoded adapted
    simp only [Except.ok.injEq] at encoded adapted
  case' localSet id =>
    cases lookup : FirTalos.findFVar? ((Context.function context).params.toList ++ (Context.function context).locals.toList) id <;>
      try (rw [lookup] at encoded; contradiction)
    rename_i index
    have bounded := fits index lookup
    rw [lookup] at encoded adapted
    simp only [Except.ok.injEq] at encoded adapted
  case' call target =>
    cases lookup : FirTalos.callIndex? (Context.module context) target <;>
      try (rw [lookup] at encoded; contradiction)
    rename_i index
    have bounded := fits index lookup
    rw [lookup] at encoded adapted
    simp only [Except.ok.injEq] at encoded adapted
  case' br label =>
    cases lookup : FirTalos.findLabel? (Context.labels context) label <;>
      try (rw [lookup] at encoded; contradiction)
    rename_i index
    have bounded := fits index lookup
    rw [lookup] at encoded adapted
    simp only [Except.ok.injEq] at encoded adapted
  all_goals
    subst bytes
    subst instruction
    apply readPlain_ofBytes
    · simp only [Array.toList_append, List.toList_toArray, List.cons_append, List.nil_append]
      exact List.cons_ne_nil _ _
    · simp only [Array.toList_append, List.toList_toArray, List.cons_append, List.nil_append,
        List.headD_cons]
      decide
    · intro rest
      simp only [Array.toList_append, List.toList_toArray, List.cons_append, List.nil_append,
        List.headD_cons, List.tail_cons, List.append_assoc]
      first
      | guard_target = decodeInstr 0x43 _ = _
        exact decodeF32_production _ _
      | guard_target = decodeInstr 0x44 _ = _
        exact decodeF64_production _ _
      | first
        | guard_target = decodeInstr _ ((encodeI32 _).toList ++ _) = _
        | guard_target = decodeInstr _ ((encodeI64 _).toList ++ _) = _
        | guard_target = decodeInstr _ ((encodeU32 _).toList ++ _) = _
        | guard_target = decodeInstr _ (_ :: ((encodeU32 _).toList ++ _)) = _
        delta decodeInstr
        try dsimp only
        simp (disch := first | assumption | decide) only [List.cons_append,
          Functor.map, StateT.map, Except.map, decodeS32_encodeS32, decodeS64_encodeS64,
          decodeU32_production, readMemArg_production] <;> rfl
      | guard_target = decodeInstr 0xfc _ = _
        delta decodeInstr
        try dsimp only
        simp (disch := decide) only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, Except.bind,
          Except.pure, decodeU32_single, UInt8.reduceToNat, decodeSaturatingConversion] <;> rfl
      | rfl

private theorem encodeInstructions_acc (context : Context) (left right : Fir.Wasm.Emit.Bytes)
    (source : List Fir.Wasm.Instruction) :
    encodeInstructions context (left ++ right) source =
      (encodeInstructions context right source).map (left ++ ·) := by
  induction source generalizing right with
  | nil => simp [encodeInstructions.eq_def, Pure.pure, Except.pure, Except.map]
  | cons instruction rest ih =>
    rw [encodeInstructions.eq_def context (left ++ right) (instruction :: rest),
      encodeInstructions.eq_def context right (instruction :: rest)]
    cases encoded : encodeInstruction context instruction with
    | error => simp [encoded, Bind.bind, Except.bind, Except.map]
    | ok bytes => simpa [encoded, Bind.bind, Except.bind, Array.append_assoc] using ih (right ++ bytes)

private theorem encodeInstructions_cons (context : Context) (instruction : Fir.Wasm.Instruction)
    (rest : List Fir.Wasm.Instruction) :
    encodeInstructions context #[] (instruction :: rest) = (do
      let head ← encodeInstruction context instruction
      let tail ← encodeInstructions context #[] rest
      return head ++ tail) := by
  rw [encodeInstructions.eq_def]
  cases encoded : encodeInstruction context instruction with
  | error => simp [encoded, Bind.bind, Except.bind]
  | ok bytes =>
    simp only [encoded, Bind.bind, Except.bind]
    have acc := encodeInstructions_acc context bytes #[] rest
    rw [Array.append_empty] at acc
    rw [Array.empty_append, acc]
    cases encodeInstructions context #[] rest <;> rfl

/-- A program prefix can be consumed before any sufficiently fueled continuation. -/
private def ReadsProgram (bytes : Fir.Wasm.Emit.Bytes) (program : Wasm.Program) : Prop :=
  ∀ (fuel need : Nat) (allowElse : Bool) (rest suffix : List UInt8)
    (tail : Wasm.Program) (delimiter : Delimiter),
    bytes.size + need ≤ fuel →
    (∀ n, need ≤ n → readInstructions n allowElse rest = .ok ((tail, delimiter), suffix)) →
    readInstructions fuel allowElse (bytes.toList ++ rest) =
      .ok ((program ++ tail, delimiter), suffix)

private theorem readEnd (fuel : Nat) (allowElse : Bool) (rest : List UInt8)
    (bound : 1 ≤ fuel) :
    readInstructions fuel allowElse (0x0b :: rest) = .ok (([], Delimiter.endBlock), rest) := by
  cases fuel with
  | zero => omega
  | succ => rfl

private theorem readElse (fuel : Nat) (rest : List UInt8) (bound : 1 ≤ fuel) :
    readInstructions fuel true (0x05 :: rest) = .ok (([], Delimiter.elseBranch), rest) := by
  cases fuel with
  | zero => omega
  | succ => rfl

private theorem readBlockProduction (isBlock : Bool) (bytes : Fir.Wasm.Emit.Bytes)
    (program : Wasm.Program) (body : ReadsProgram bytes program) :
    ReadsInstruction (#[(if isBlock then 0x02 else 0x03), 0x40] ++ bytes ++ #[0x0b])
      (if isBlock then .block 0 0 program else .loop 0 0 program) := by
  refine ⟨by simp, ?_⟩
  intro fuel allowElse rest suffix tail delimiter bound continued
  have enough : bytes.size + 1 ≤ fuel := by
    simp only [Array.size_append,
      show (#[(if isBlock then 0x02 else 0x03), 0x40] : Array UInt8).size = 2 from rfl,
      show (#[0x0b] : Array UInt8).size = 1 from rfl] at bound
    omega
  have nested := body fuel 1 false (0x0b :: rest) rest [] Delimiter.endBlock enough
    (fun n sufficient => readEnd n false rest sufficient)
  cases isBlock <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_append, List.toList_toArray,
      List.append_assoc, List.cons_append, List.nil_append]
  · change (do
      let (body, afterBody) ← readInstructions fuel false (bytes.toList ++ 0x0b :: rest)
      let (rest, suffix) ← readInstructions fuel allowElse afterBody
      return ((Wasm.Instruction.loop 0 0 body.1 :: rest.1, rest.2), suffix)) = _
    simp [Bind.bind, Except.bind, Pure.pure, Except.pure, nested, continued]
  · change (do
      let (body, afterBody) ← readInstructions fuel false (bytes.toList ++ 0x0b :: rest)
      let (rest, suffix) ← readInstructions fuel allowElse afterBody
      return ((Wasm.Instruction.block 0 0 body.1 :: rest.1, rest.2), suffix)) = _
    simp [Bind.bind, Except.bind, Pure.pure, Except.pure, nested, continued]

private theorem readIfProduction (thenBytes elseBytes : Fir.Wasm.Emit.Bytes)
    (thenProgram elseProgram : Wasm.Program)
    (thenBody : ReadsProgram thenBytes thenProgram)
    (elseBody : ReadsProgram elseBytes elseProgram) :
    ReadsInstruction (#[0x04, 0x40] ++ thenBytes ++ #[0x05] ++ elseBytes ++ #[0x0b])
      (.iff 0 0 thenProgram elseProgram) := by
  refine ⟨by simp, ?_⟩
  intro fuel allowElse rest suffix tail delimiter bound continued
  simp only [Array.size_append, show (#[0x04, 0x40] : Array UInt8).size = 2 from rfl,
    show (#[0x05] : Array UInt8).size = 1 from rfl,
    show (#[0x0b] : Array UInt8).size = 1 from rfl] at bound
  let elseInput := elseBytes.toList ++ 0x0b :: rest
  have thn := thenBody fuel 1 true (0x05 :: elseInput) elseInput [] Delimiter.elseBranch
    (by omega) (fun n enough => readElse n elseInput enough)
  have els := elseBody fuel 1 false (0x0b :: rest) rest [] Delimiter.endBlock
    (by omega) (fun n enough => readEnd n false rest enough)
  simp only [Array.toList_append, List.toList_toArray, List.append_assoc,
    List.cons_append, List.nil_append]
  change ((do
    let (thenExpr, delimiter) ← readInstructions fuel true
    let elseExpr ← match delimiter with
      | Delimiter.endBlock => pure []
      | Delimiter.elseBranch => Prod.fst <$> readInstructions fuel false
    let (rest, delimiter) ← readInstructions fuel allowElse
    return (Wasm.Instruction.iff 0 0 thenExpr elseExpr :: rest, delimiter)) :
      WasmBinaryDecoder.Parser (Wasm.Program × Delimiter))
      (thenBytes.toList ++ 0x05 :: elseInput) = _
  simp [StateT.bind, StateT.map, StateT.pure, Bind.bind, Functor.map, Pure.pure,
    Except.bind, Except.pure, Except.map, thn, elseInput, els, continued]

private theorem except_error_ne_ok {ε α : Type} (error : ε) (value : α) :
    Except.error error ≠ Except.ok value := by
  intro impossible
  cases impossible

mutual

/-- An emitted instruction prefix decodes to the adapter's physical instruction. -/
private theorem readInstruction_production (context : Context) (agrees : IndexAgreement context)
    (source : Fir.Wasm.Instruction) (fits : InstructionFits context source)
    (bytes : Fir.Wasm.Emit.Bytes) (instruction : Wasm.Instruction)
    (encoded : encodeInstruction context source = .ok bytes)
    (adapted : FirTalos.instruction (Context.module context) (Context.function context) (Context.labels context) source =
      .ok instruction) :
    ReadsInstruction bytes instruction := by
  cases source with
  | block label body | loop label body =>
    let nested := (pushLabel context (some label))
    rw [InstructionFits.eq_def] at fits
    dsimp only at fits
    rw [encodeInstruction.eq_def] at encoded
    rw [FirTalos.instruction.eq_def] at adapted
    change (encodeInstructions nested #[] body >>= _) = _ at encoded
    change (FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) body >>= _) = _ at adapted
    cases bodyOk : encodeInstructions nested #[] body <;>
      simp only [bodyOk, Bind.bind, Except.bind, Pure.pure, Except.pure,
        except_error_ne_ok, Except.ok.injEq] at encoded
    cases bodyAdapted : FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) body <;>
      simp only [bodyAdapted, Bind.bind, Except.bind, Pure.pure, Except.pure,
        except_error_ne_ok, Except.ok.injEq] at adapted
    subst bytes
    subst instruction
    have bodyReads := readProgram_production nested ⟨agrees.locals, agrees.calls⟩
      body fits _ _ bodyOk bodyAdapted
    first
    | exact readBlockProduction true _ _ bodyReads
    | exact readBlockProduction false _ _ bodyReads
  | ifElse thn els =>
    let nested := (pushLabel context none)
    rw [InstructionFits.eq_def] at fits
    dsimp only at fits
    rw [encodeInstruction.eq_def] at encoded
    rw [FirTalos.instruction.eq_def] at adapted
    change (do
      let thenBytes ← encodeInstructions nested #[] thn
      let elseBytes ← encodeInstructions nested #[] els
      return #[0x04, 0x40] ++ thenBytes ++ #[0x05] ++ elseBytes ++ #[0x0b]) = _ at encoded
    change (do
      let thenBody ← FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) thn
      let elseBody ← FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) els
      return Wasm.Instruction.iff 0 0 thenBody elseBody) = _ at adapted
    cases thnOk : encodeInstructions nested #[] thn <;>
      simp only [thnOk, Bind.bind, Except.bind, Pure.pure, Except.pure, except_error_ne_ok] at encoded
    cases elsOk : encodeInstructions nested #[] els <;>
      simp only [elsOk, Bind.bind, Except.bind, Pure.pure, Except.pure,
        except_error_ne_ok, Except.ok.injEq] at encoded
    cases thnAdapted : FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) thn <;>
      simp only [thnAdapted, Bind.bind, Except.bind, Pure.pure, Except.pure, except_error_ne_ok] at adapted
    cases elsAdapted : FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) els <;>
      simp only [elsAdapted, Bind.bind, Except.bind, Pure.pure, Except.pure,
        except_error_ne_ok, Except.ok.injEq] at adapted
    subst bytes
    subst instruction
    have nestedAgrees : IndexAgreement nested := ⟨agrees.locals, agrees.calls⟩
    exact readIfProduction _ _ _ _
      (readProgram_production nested nestedAgrees thn fits.1 _ _ thnOk thnAdapted)
      (readProgram_production nested nestedAgrees els fits.2 _ _ elsOk elsAdapted)
  | br label =>
    exact readPlain_production context agrees _ (.inr ⟨label, rfl⟩)
      fits bytes instruction encoded adapted
  | _ => exact readPlain_production context agrees _ (.inl rfl) fits bytes instruction encoded adapted
termination_by sizeOf source

private theorem readProgram_production (context : Context) (agrees : IndexAgreement context)
    (source : List Fir.Wasm.Instruction) (fits : InstructionsFit context source)
    (bytes : Fir.Wasm.Emit.Bytes) (program : Wasm.Program)
    (encoded : encodeInstructions context #[] source = .ok bytes)
    (adapted : FirTalos.instructions (Context.module context) (Context.function context) (Context.labels context) source =
      .ok program) :
    ReadsProgram bytes program := by
  cases source with
  | nil =>
    simp [encodeInstructions.eq_def, Pure.pure, Except.pure] at encoded
    simp [FirTalos.instructions.eq_def, Pure.pure, Except.pure] at adapted
    subst bytes
    subst program
    intro fuel need allowElse rest suffix tail delimiter bounded continued
    exact continued fuel (by simpa using bounded)
  | cons head tail =>
    rw [InstructionsFit.eq_def] at fits
    rw [encodeInstructions_cons] at encoded
    rw [FirTalos.instructions.eq_def] at adapted
    cases headOk : encodeInstruction context head <;>
      simp [headOk, Bind.bind, Except.bind] at encoded
    cases tailOk : encodeInstructions context #[] tail <;>
      simp [tailOk, Bind.bind, Except.bind, Pure.pure, Except.pure] at encoded
    cases headAdapted : FirTalos.instruction (Context.module context) (Context.function context) (Context.labels context) head <;>
      simp [headAdapted, Bind.bind, Except.bind] at adapted
    cases tailAdapted : FirTalos.instructions (Context.module context) (Context.function context) (Context.labels context) tail <;>
      simp [tailAdapted, Bind.bind, Except.bind, Pure.pure, Except.pure] at adapted
    subst bytes
    subst program
    rename_i headBytes tailBytes headInstruction tailProgram
    have readHead := readInstruction_production context agrees head fits.1 _ _ headOk headAdapted
    have readTail := readProgram_production context agrees tail fits.2 _ _ tailOk tailAdapted
    intro fuel need allowElse rest suffix program delimiter bounded continued
    simp only [Array.size_append] at bounded
    cases fuel with
    | zero => have := readHead.1; omega
    | succ fuel =>
      simpa only [Array.toList_append, List.append_assoc, List.cons_append] using
        readHead.2 fuel allowElse (tailBytes.toList ++ rest) suffix (tailProgram ++ program) delimiter
          (by omega) (readTail fuel need allowElse rest suffix program delimiter
            (by have := readHead.1; omega) continued)
termination_by sizeOf source

end

/-- Decode a production instruction followed by an expression terminator. -/
theorem decodeInstruction_production (context : Context) (agrees : IndexAgreement context)
    (source : Fir.Wasm.Instruction) (fits : InstructionFits context source)
    (bytes : Fir.Wasm.Emit.Bytes) (instruction : Wasm.Instruction) (rest : List UInt8)
    (encoded : encodeInstruction context source = .ok bytes)
    (adapted : FirTalos.instruction (Context.module context) (Context.function context) (Context.labels context) source =
      .ok instruction) :
    decodeExpr (bytes.toList ++ 0x0b :: rest) = .ok ([instruction], rest) := by
  have reads := readInstruction_production context agrees source fits bytes instruction encoded adapted
  unfold decodeExpr
  simp only [List.length_append, Array.length_toList, List.length_cons]
  rw [show bytes.size + (rest.length + 1) = bytes.size + rest.length + 1 by omega,
    reads.2 _ false _ rest [] Delimiter.endBlock (by omega) (readEnd _ false rest (by have := reads.1; omega))]
  rfl

/-- Decode a production instruction sequence followed by an expression terminator. -/
theorem decodeExpr_production (context : Context) (agrees : IndexAgreement context)
    (source : List Fir.Wasm.Instruction) (fits : InstructionsFit context source)
    (bytes : Fir.Wasm.Emit.Bytes) (program : Wasm.Program) (rest : List UInt8)
    (encoded : encodeInstructions context #[] source = .ok bytes)
    (adapted : FirTalos.instructions (Context.module context) (Context.function context) (Context.labels context) source =
      .ok program) :
    decodeExpr (bytes.toList ++ 0x0b :: rest) = .ok (program, rest) := by
  have reads := readProgram_production context agrees source fits bytes program encoded adapted
  unfold decodeExpr
  rw [reads _ 1 false _ rest [] Delimiter.endBlock (by simp)
    (fun n enough => readEnd n false rest enough)]
  simp [Except.map]

private theorem encodeU32_size_lt_pow (groups n : Nat) (bounded : n < 128 ^ (groups + 1)) :
    (encodeU32 n).size ≤ groups + 1 := by
  induction groups generalizing n with
  | zero =>
    rw [encodeU32.eq_def, ite_eq_left (by simpa using bounded)]
    decide +revert
  | succ groups ih =>
    rw [encodeU32.eq_def]
    split
    · simp
    · have h := ih (n / 128) ((Nat.div_lt_iff_lt_mul (by decide)).mpr
          (by rw [← Nat.pow_succ]; exact bounded))
      simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
      omega

theorem encodeU32_size_le (n : Nat) (bounded : n < 2 ^ 32) : (encodeU32 n).size ≤ 5 :=
  encodeU32_size_lt_pow 4 n (Nat.lt_trans bounded (by decide))

private theorem encodeI32_size (n : UInt32) : (encodeI32 n).size = 5 := rfl
private theorem encodeI64_size (n : UInt64) : (encodeI64 n).size = 10 := rfl

mutual

/-- Maximum bytes for one instruction, including its nested expressions. -/
def instructionByteBound : Fir.Wasm.Instruction → Nat
  | .block _ body | .loop _ body => 3 + instructionsByteBound body
  | .ifElse thn els => 4 + instructionsByteBound thn + instructionsByteBound els
  | _ => 11
termination_by i => sizeOf i

def instructionsByteBound : List Fir.Wasm.Instruction → Nat
  | [] => 0
  | i :: rest => instructionByteBound i + instructionsByteBound rest
termination_by is => sizeOf is

end

private theorem encodePlain_exists (ctx : Context) (agrees : IndexAgreement ctx)
    (i : Fir.Wasm.Instruction) (plain : FirTalos.instructionLabelIndependent i = true ∨
      ∃ label, i = .br label) (fits : InstructionFits ctx i) (op : Wasm.Instruction)
    (adapted : FirTalos.instruction (Context.module ctx) (Context.function ctx) (Context.labels ctx) i =
      .ok op) :
    ∃ bytes, encodeInstruction ctx i = .ok bytes ∧ bytes.size ≤ instructionByteBound i := by
  cases i <;>
    simp only [encodeInstruction.eq_def, FirTalos.instruction.eq_def, InstructionFits.eq_def,
      instructionByteBound.eq_def, FirTalos.instructionLabelIndependent, agrees.locals, agrees.calls,
      findLabelIndex_eq, Bind.bind, Pure.pure, Except.bind, Except.pure] at *
  all_goals try solve | rcases plain with h | ⟨_, h⟩ <;> contradiction
  all_goals try (
    split at adapted
    · rename_i idx lookup
      simp only [lookup]
      have h := encodeU32_size_le idx (fits idx lookup)
      exact ⟨_, rfl, by simp; omega⟩
    · contradiction)
  all_goals
    refine ⟨_, rfl, ?_⟩
    first
    | rfl
    | decide
    | simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil,
        encodeI32_size, encodeF32, encodeF64]
      first
      | omega
      | have h := encodeU32_size_le _ fits; omega
      | rename_i off; have h := encodeU32_size_le off.toNat off.toNat_lt; omega

mutual

private theorem encodeInstruction_exists (ctx : Context) (agrees : IndexAgreement ctx)
    (i : Fir.Wasm.Instruction) (fits : InstructionFits ctx i) (op : Wasm.Instruction)
    (adapted : FirTalos.instruction (Context.module ctx) (Context.function ctx) (Context.labels ctx) i =
      .ok op) :
    ∃ bytes, encodeInstruction ctx i = .ok bytes ∧ bytes.size ≤ instructionByteBound i := by
  cases i with
  | block label body | loop label body =>
    let nested := pushLabel ctx (some label)
    rw [FirTalos.instruction.eq_def] at adapted
    change (FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) body >>= _) = _ at adapted
    cases sub : FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) body with
    | error => simp [sub, Bind.bind, Except.bind] at adapted
    | ok prog =>
      obtain ⟨bytes, encoded, bound⟩ := encodeInstructions_exists nested ⟨agrees.locals, agrees.calls⟩
        body (by simpa only [InstructionFits.eq_def] using fits) prog sub
      rw [encodeInstruction.eq_def]
      change ∃ bytes, (encodeInstructions nested #[] body >>= _) = .ok bytes ∧ _
      rw [encoded]
      refine ⟨_, rfl, ?_⟩
      simp only [instructionByteBound.eq_def, Array.size_append, List.size_toArray,
        List.length_cons, List.length_nil]
      omega
  | ifElse thn els =>
    let nested := pushLabel ctx none
    rw [InstructionFits.eq_def] at fits
    rw [FirTalos.instruction.eq_def] at adapted
    change (do
      let t ← FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) thn
      let e ← FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) els
      return Wasm.Instruction.iff 0 0 t e) = _ at adapted
    cases ht : FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) thn <;>
      simp only [ht, Bind.bind, Except.bind, except_error_ne_ok] at adapted
    cases he : FirTalos.instructions (Context.module nested) (Context.function nested) (Context.labels nested) els <;>
      simp only [he, except_error_ne_ok] at adapted
    have ag : IndexAgreement nested := ⟨agrees.locals, agrees.calls⟩
    obtain ⟨bt, et, st⟩ := encodeInstructions_exists nested ag thn fits.1 _ ht
    obtain ⟨be, ee, se⟩ := encodeInstructions_exists nested ag els fits.2 _ he
    rw [encodeInstruction.eq_def]
    change ∃ bytes, (do
      let t ← encodeInstructions nested #[] thn
      let e ← encodeInstructions nested #[] els
      return #[0x04, 0x40] ++ t ++ #[0x05] ++ e ++ #[0x0b]) = .ok bytes ∧ _
    rw [et, ee]
    refine ⟨_, rfl, ?_⟩
    simp only [instructionByteBound.eq_def, Array.size_append, List.size_toArray,
      List.length_cons, List.length_nil]
    omega
  | br label => exact encodePlain_exists ctx agrees _ (.inr ⟨label, rfl⟩) fits op adapted
  | _ => exact encodePlain_exists ctx agrees _ (.inl rfl) fits op adapted
termination_by sizeOf i

private theorem encodeInstructions_exists (ctx : Context) (agrees : IndexAgreement ctx)
    (is : List Fir.Wasm.Instruction) (fits : InstructionsFit ctx is) (prog : Wasm.Program)
    (adapted : FirTalos.instructions (Context.module ctx) (Context.function ctx) (Context.labels ctx) is =
      .ok prog) :
    ∃ bytes, encodeInstructions ctx #[] is = .ok bytes ∧ bytes.size ≤ instructionsByteBound is := by
  cases is with
  | nil => exact ⟨#[], by rw [encodeInstructions.eq_def]; rfl, by rw [instructionsByteBound.eq_def]; rfl⟩
  | cons i rest =>
    rw [InstructionsFit.eq_def] at fits
    rw [FirTalos.instructions.eq_def] at adapted
    cases hi : FirTalos.instruction (Context.module ctx) (Context.function ctx) (Context.labels ctx) i <;>
      simp only [hi, Bind.bind, Except.bind, except_error_ne_ok] at adapted
    cases hr : FirTalos.instructions (Context.module ctx) (Context.function ctx) (Context.labels ctx) rest <;>
      simp only [hr, except_error_ne_ok] at adapted
    obtain ⟨bi, ei, si⟩ := encodeInstruction_exists ctx agrees i fits.1 _ hi
    obtain ⟨br, er, sr⟩ := encodeInstructions_exists ctx agrees rest fits.2 _ hr
    rw [encodeInstructions_cons, ei, er]
    exact ⟨_, rfl, by rw [Array.size_append, instructionsByteBound.eq_def]; exact Nat.add_le_add si sr⟩
termination_by sizeOf is

end

end Instructions

section FunctionBodies

open private concat encodeVector encodeValueType buildLocalIndex encodeFunctionBody EncodeIndex
  from Fir.Wasm.Emit.Binary
open private readCode readExact readValueType readVectorItems
  from FirBlueprint.Targets.WasmBinaryDecoder

private def Reads {α : Type} (parser : WasmBinaryDecoder.Parser α)
    (bytes : Fir.Wasm.Emit.Bytes) (value : α) : Prop :=
  ∀ rest, parser (bytes.toList ++ rest) = .ok (value, rest)

private theorem concat_acc (encoded : List Fir.Wasm.Emit.Bytes) (before : Fir.Wasm.Emit.Bytes) :
    encoded.foldl (· ++ ·) before = before ++ concat encoded := by
  induction encoded generalizing before with
  | nil => simp [concat]
  | cons head rest ih =>
    simp only [List.foldl_cons, concat, Array.empty_append]
    change rest.foldl (· ++ ·) (before ++ head) =
      before ++ rest.foldl (· ++ ·) head
    rw [ih, ih, Array.append_assoc]

private theorem concat_cons (head : Fir.Wasm.Emit.Bytes) (rest : List Fir.Wasm.Emit.Bytes) :
    concat (head :: rest) = head ++ concat rest := by
  change rest.foldl (· ++ ·) (#[] ++ head) = _
  rw [Array.empty_append, concat_acc]

private theorem readVectorItems_production {α : Type} {parser : WasmBinaryDecoder.Parser α}
    {encoded : List Fir.Wasm.Emit.Bytes} {values : List α}
    (rows : List.Forall₂ (Reads parser) encoded values)
    (acc : List α) (rest : List UInt8) :
    readVectorItems parser encoded.length acc ((concat encoded).toList ++ rest) =
      .ok (acc.reverse ++ values, rest) := by
  induction rows generalizing acc with
  | nil => simp [readVectorItems, concat, Pure.pure, StateT.pure, Except.pure]
  | cons row _ ih =>
    unfold Reads at row
    rw [concat_cons, Array.toList_append, List.append_assoc]
    simp only [readVectorItems, List.length_cons, Bind.bind, StateT.bind, Except.bind, row]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (_ :: acc)

private theorem readVector_production {α : Type} {parser : WasmBinaryDecoder.Parser α}
    {encoded : List Fir.Wasm.Emit.Bytes} {values : List α}
    (rows : List.Forall₂ (Reads parser) encoded values) (bounded : encoded.length < 2 ^ 32) :
    Reads (readVector parser) (encodeVector encoded) values := by
  intro rest
  simp only [encodeVector, Array.toList_append, List.append_assoc, readVector, Bind.bind,
    StateT.bind, Except.bind, decodeU32_production _ bounded]
  simpa using readVectorItems_production rows [] rest

private def readLocalGroup : WasmBinaryDecoder.Parser (Nat × Wasm.ValueType) := do
  let count ← decodeU32
  return (count, ← readValueType)

private def encodeLocalGroup (entry : Lean.FVarId × Fir.Wasm.AbiKind) : Fir.Wasm.Emit.Bytes :=
  encodeU32 1 ++ #[encodeValueType entry.2.valueType]

private theorem readLocalGroup_production (entry : Lean.FVarId × Fir.Wasm.AbiKind) :
    Reads readLocalGroup (encodeLocalGroup entry) (1, FirTalos.abiKind entry.2) := by
  intro rest
  simp only [encodeLocalGroup, Array.toList_append, List.toList_toArray, List.append_assoc,
    readLocalGroup, Bind.bind, StateT.bind, Except.bind, decodeU32_production 1 (by decide)]
  cases valueType : entry.2.valueType <;> simp only [valueType, encodeValueType, FirTalos.abiKind]
  all_goals rfl

private theorem readLocalGroups_production (locals : List (Lean.FVarId × Fir.Wasm.AbiKind))
    (bounded : locals.length < 2 ^ 32) :
    Reads (readVector readLocalGroup) (encodeVector (locals.map encodeLocalGroup))
      (locals.map fun entry => (1, FirTalos.abiKind entry.2)) := by
  apply readVector_production _ (by simpa using bounded)
  clear bounded
  induction locals with
  | nil => exact .nil
  | cons entry rest ih => exact .cons (readLocalGroup_production entry) ih

private def readCodePayload : WasmBinaryDecoder.Parser (List Wasm.ValueType × Wasm.Program) := do
  let groups ← readVector readLocalGroup
  let count := groups.foldl (fun size group => size + group.1) 0
  if count ≥ 2 ^ 32 then throw "local count exceeds u32"
  let locals := groups.flatMap fun (size, type) => List.replicate size type
  return (locals, ← decodeExpr)

private theorem localGroupCount (locals : List (Lean.FVarId × Fir.Wasm.AbiKind)) (acc : Nat) :
    (locals.map fun entry => (1, FirTalos.abiKind entry.2)).foldl
      (fun size group => size + group.1) acc = acc + locals.length := by
  induction locals generalizing acc with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons, List.foldl_cons, List.length_cons, ih]
    omega

private theorem localGroupTypes (locals : List (Lean.FVarId × Fir.Wasm.AbiKind)) :
    (locals.map fun entry => (1, FirTalos.abiKind entry.2)).flatMap
      (fun (count, type) => List.replicate count type) =
      locals.map (fun entry => FirTalos.abiKind entry.2) := by
  induction locals with
  | nil => rfl
  | cons head tail ih => simp [ih]

private theorem readCodePayload_production (locals : List (Lean.FVarId × Fir.Wasm.AbiKind))
    (body : Fir.Wasm.Emit.Bytes) (program : Wasm.Program)
    (localsBound : locals.length < 2 ^ 32)
    (parsed : decodeExpr body.toList = .ok (program, [])) :
    readCodePayload ((encodeVector (locals.map encodeLocalGroup) ++ body).toList) =
      .ok ((locals.map fun entry => FirTalos.abiKind entry.2, program), []) := by
  have groups := readLocalGroups_production locals localsBound body.toList
  simp only [readCodePayload, Array.toList_append, Bind.bind, StateT.bind, Except.bind,
    groups, localGroupCount, Nat.zero_add, Nat.not_le.mpr localsBound, ↓reduceIte,
    localGroupTypes, Pure.pure, StateT.pure, Except.pure, parsed]

private theorem readCode_production (locals : List (Lean.FVarId × Fir.Wasm.AbiKind))
    (body : Fir.Wasm.Emit.Bytes) (program : Wasm.Program)
    (localsBound : locals.length < 2 ^ 32)
    (bodyBound : (encodeVector (locals.map encodeLocalGroup) ++ body).size < 2 ^ 32)
    (parsed : decodeExpr body.toList = .ok (program, [])) :
    Reads readCode
      (let payload := encodeVector (locals.map encodeLocalGroup) ++ body
       encodeU32 payload.size ++ payload)
      (locals.map fun entry => FirTalos.abiKind entry.2, program) := by
  intro rest
  let payload := encodeVector (locals.map encodeLocalGroup) ++ body
  have payloadRead : readCodePayload payload.toList =
      .ok ((locals.map fun entry => FirTalos.abiKind entry.2, program), []) :=
    readCodePayload_production locals body program localsBound parsed
  have width : (payload.toList ++ rest).splitAt payload.size = (payload.toList, rest) := by
    simpa only [Array.length_toList] using splitAt_length_append payload.toList rest
  change (do
    let bytes ← readBytes (← decodeU32)
    liftM (readExact readCodePayload bytes)) ((encodeU32 payload.size ++ payload).toList ++ rest) = _
  have n : payload.size < 2 ^ 32 := bodyBound
  have lengthRead := decodeU32_production payload.size n (payload.toList ++ rest)
  simp only [Array.toList_append, List.append_assoc, Bind.bind, StateT.bind, Except.bind,
    lengthRead, readBytes, width, Array.length_toList, beq_self_eq_true,
    ↓reduceIte, liftM, MonadLift.monadLift, StateT.lift, readExact, payloadRead, List.isEmpty_nil,
    Pure.pure, Except.pure, Except.map] <;> rfl

private def functionEncodeContext (source : Fir.Wasm.Module) (index : EncodeIndex)
    (function : Fir.Wasm.Function) : Context :=
  Context.mk source index function (buildLocalIndex function) []

private def encoderFunctionFlow (source : Fir.Wasm.Module) (checkIndex : Fir.Wasm.CheckIndex)
    (function : Fir.Wasm.Function) : Except Fir.Wasm.SymbolicError Fir.Wasm.Flow :=
  let locals := function.params ++ function.locals
  Fir.Wasm.checkInstructions {
    module := source
    function
    locals := locals.toList
    localIndex? := some <| locals.foldl
      (init := Std.HashMap.emptyWithCapacity locals.size)
      fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
    index? := some checkIndex } (some []) function.body

private theorem decodeExpr_terminal {bytes : Fir.Wasm.Emit.Bytes} {program : Wasm.Program}
    (reads : ReadsProgram bytes program) (terminal : Bool) :
    decodeExpr (bytes ++ (if terminal then #[0x00] else #[]) ++ #[0x0b]).toList =
      .ok (program ++ (if terminal then [.unreachable] else []), []) := by
  cases terminal
  · simpa only [Bool.false_eq_true, ↓reduceIte, Array.append_empty, Array.toList_append,
      List.toList_toArray, List.append_nil] using (show decodeExpr (bytes.toList ++ [0x0b]) =
        .ok (program, []) from by
          unfold decodeExpr
          rw [reads _ 1 false _ [] [] Delimiter.endBlock (by simp)
            (fun n enough => readEnd n false [] enough)]
          simp [Except.map])
  · simp only [Bool.true_eq, ↓reduceIte, Array.toList_append, List.toList_toArray,
      List.append_assoc, List.cons_append, List.nil_append]
    unfold decodeExpr
    rw [reads _ 2 false [0x00, 0x0b] [] [.unreachable] Delimiter.endBlock (by simp)
      (by
        intro n enough
        obtain ⟨fuel, rfl⟩ : ∃ fuel, n = fuel + 1 := ⟨n - 1, by omega⟩
        have h := readEnd fuel false [] (by omega)
        change (do
          let (remaining, suffix) ← readInstructions fuel false [0x0b]
          return ((Wasm.Instruction.unreachable :: remaining.1, remaining.2), suffix)) = _
        simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h])]
    rfl

/-- Production function code retains the physical locals and appends the checked flow marker. -/
theorem decodeFunctionBody_production (source : Fir.Wasm.Module) (checkIndex : Fir.Wasm.CheckIndex)
    (index : EncodeIndex) (function : Fir.Wasm.Function) (flow : Fir.Wasm.Flow)
    (body bytes : Fir.Wasm.Emit.Bytes) (program : Wasm.Program)
    (agrees : IndexAgreement (functionEncodeContext source index function))
    (fits : InstructionsFit (functionEncodeContext source index function) function.body)
    (bodyEncoded : encodeInstructions (functionEncodeContext source index function) #[] function.body =
      .ok body)
    (adapted : FirTalos.instructions source function [] function.body = .ok program)
    (checked : encoderFunctionFlow source checkIndex function = .ok flow)
    (encoded : encodeFunctionBody source checkIndex index function = .ok bytes)
    (localsBound : function.locals.size < 2 ^ 32)
    (bodyBound : bytes.size < 2 ^ 32) :
    Reads readCode bytes
      (function.locals.toList.map (fun entry => FirTalos.abiKind entry.2),
        program ++ if flow.fallthrough.isNone then [.unreachable] else []) := by
  let code := body ++ (if flow.fallthrough.isNone then #[0] else #[]) ++ #[0x0b]
  let payload := encodeVector (function.locals.toList.map encodeLocalGroup) ++ code
  have bytesEq : bytes = encodeU32 payload.size ++ payload := by
    unfold encodeFunctionBody at encoded
    change (do
      let codeBody ← encodeInstructions (functionEncodeContext source index function) #[] function.body
      let observed ← match encoderFunctionFlow source checkIndex function with
        | .ok flow => pure flow
        | .error error => throw (Fir.Wasm.Emit.EncodeError.invalidModule error)
      let terminal := if observed.fallthrough.isNone then #[0] else #[]
      let result := encodeVector (function.locals.toList.map encodeLocalGroup) ++
        codeBody ++ terminal ++ #[0x0b]
      return encodeU32 result.size ++ result) = .ok bytes at encoded
    simpa only [bodyEncoded, checked, Bind.bind, Except.bind, Pure.pure,
      Except.pure, Except.ok.injEq, payload, code, Array.append_assoc] using encoded.symm
  have payloadBound : payload.size < 2 ^ 32 := by
    rw [bytesEq, Array.size_append] at bodyBound
    omega
  have bodyDecoded := decodeExpr_terminal
    (readProgram_production (functionEncodeContext source index function) agrees _ fits body program
      bodyEncoded adapted) flow.fallthrough.isNone
  rw [bytesEq]
  exact readCode_production _ code _ (by simpa using localsBound) payloadBound bodyDecoded

private theorem concat_size (xs : List Fir.Wasm.Emit.Bytes) :
    (concat xs).size = (xs.map Array.size).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [concat_cons, ih]

private theorem encodeVector_size_le (xs : List Fir.Wasm.Emit.Bytes) (bounded : xs.length < 2 ^ 32) :
    (encodeVector xs).size ≤ 5 + (xs.map Array.size).sum := by
  simpa only [encodeVector, Array.size_append, concat_size] using
    Nat.add_le_add_right (encodeU32_size_le xs.length bounded) (xs.map Array.size).sum

/-- Includes the size prefix, local declarations and possible flow marker. -/
def functionByteBound (fn : Fir.Wasm.Function) : Nat :=
  12 + 2 * fn.locals.size + instructionsByteBound fn.body

private theorem encodeFunctionBody_exists (source : Fir.Wasm.Module) (checkIndex : Fir.Wasm.CheckIndex)
    (index : EncodeIndex) (fn : Fir.Wasm.Function) (flow : Fir.Wasm.Flow) (prog : Wasm.Program)
    (agrees : IndexAgreement (functionEncodeContext source index fn))
    (fits : InstructionsFit (functionEncodeContext source index fn) fn.body)
    (adapted : FirTalos.instructions source fn [] fn.body = .ok prog)
    (checked : encoderFunctionFlow source checkIndex fn = .ok flow)
    (bounded : functionByteBound fn < 2 ^ 32) :
    ∃ bytes, encodeFunctionBody source checkIndex index fn = .ok bytes ∧
      bytes.size ≤ functionByteBound fn ∧ Reads readCode bytes
        (fn.locals.toList.map (fun entry => FirTalos.abiKind entry.2),
          prog ++ if flow.fallthrough.isNone then [.unreachable] else []) := by
  obtain ⟨body, encoded, bodyBound⟩ := encodeInstructions_exists
    (functionEncodeContext source index fn) agrees fn.body fits prog adapted
  let locals := fn.locals.toList.map encodeLocalGroup
  let terminal : Fir.Wasm.Emit.Bytes := if flow.fallthrough.isNone then #[0] else #[]
  let payload := encodeVector locals ++ body ++ terminal ++ #[0x0b]
  have lt : fn.locals.size < 2 ^ 32 := by unfold functionByteBound at bounded; omega
  have localSize : (locals.map Array.size).sum = 2 * fn.locals.size := by
    change ((fn.locals.toList.map encodeLocalGroup).map Array.size).sum = _
    rw [← Array.length_toList (xs := fn.locals)]
    generalize fn.locals.toList = entries
    induction entries with
    | nil => rfl
    | cons hd tl ih =>
      have single : (encodeLocalGroup hd).size = 2 := by
        simp only [encodeLocalGroup, Array.size_append, encodeU32.eq_def (value := 1)]
        rfl
      simp only [List.map_cons, List.sum_cons, List.length_cons, single]
      omega
  have localBound := encodeVector_size_le locals (by simpa [locals] using lt)
  have termBound : terminal.size ≤ 1 := by unfold terminal; split <;> decide
  have payloadBound : payload.size + 5 ≤ functionByteBound fn := by
    simp only [payload, Array.size_append, functionByteBound, List.size_toArray, List.length_cons,
      List.length_nil]
    omega
  have prefixBound := encodeU32_size_le payload.size (by omega)
  let bytes := encodeU32 payload.size ++ payload
  have sizeBound : bytes.size ≤ functionByteBound fn := by simp only [bytes, Array.size_append]; omega
  have ok : encodeFunctionBody source checkIndex index fn = .ok bytes := by
    unfold encodeFunctionBody
    change (do
      let codeBody ← encodeInstructions (functionEncodeContext source index fn) #[] fn.body
      let observed ← match encoderFunctionFlow source checkIndex fn with
        | .ok flow => pure flow
        | .error error => throw (Fir.Wasm.Emit.EncodeError.invalidModule error)
      let result := encodeVector locals ++ codeBody ++
        (if observed.fallthrough.isNone then #[0] else #[]) ++ #[0x0b]
      return encodeU32 result.size ++ result) = _
    rw [encoded, checked]
    rfl
  exact ⟨bytes, ok, sizeBound, decodeFunctionBody_production source checkIndex index fn flow body bytes prog
    agrees fits encoded adapted checked ok lt (Nat.lt_of_le_of_lt sizeBound bounded)⟩

end FunctionBodies

section Modules

open private buildEncodeIndex encodeSection encodeSignature encodeVector encodeImport encodeExport
  encodeMemoryExport encodeMemory encodeGlobal encodeDataSegment encodeFunctionBody zeroGlobal
  from Fir.Wasm.Emit.Binary
open private Sections Sections.mk parseSection readSections assemble
  from FirBlueprint.Targets.WasmBinaryDecoder

open private encodeName encodeValueType EncodeIndex EncodeIndex.functionTargets from Fir.Wasm.Emit.Binary
open private readType readLimits readMemory readGlobalType readGlobal readValueType readCode readExact
  readImport typeAt Import Import.func readExport readOffset readData from FirBlueprint.Targets.WasmBinaryDecoder

private theorem readVector_map {α β : Type} (p : WasmBinaryDecoder.Parser β) (xs : List α)
    (enc : α → Fir.Wasm.Emit.Bytes) (val : α → β)
    (each : ∀ x ∈ xs, Reads p (enc x) (val x)) (bound : xs.length < 2 ^ 32) :
    Reads (readVector p) (encodeVector (xs.map enc)) (xs.map val) := by
  apply readVector_production _ (by simpa using bound)
  clear bound
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (each x (by simp)) (ih fun y hy => each y (by simp [hy]))

private theorem readBytes_prefix (bytes : Array UInt8) (rest : List UInt8) :
    readBytes bytes.size (bytes.toList ++ rest) = .ok (bytes.toList, rest) := by
  simp only [← Array.length_toList (xs := bytes), readBytes, splitAt_length_append,
    beq_self_eq_true, ite_true]

private theorem readName_production (name : String) (bounded : name.toUTF8.size < 2 ^ 32) :
    Reads decodeName (encodeName name) name := by
  intro rest
  have utf : String.fromUTF8? name.toUTF8 = some name := by
    simp [String.fromUTF8?, name.isValidUTF8]
  have dataRead := readBytes_prefix name.toUTF8.data rest
  change readBytes name.toUTF8.size _ = _ at dataRead
  simp only [decodeName, encodeName, Array.toList_append, List.append_assoc, Bind.bind, StateT.bind,
    Except.bind, decodeU32_production _ bounded, dataRead, Array.toArray_toList, utf,
    Pure.pure, StateT.pure, Except.pure]

private def binaryType (sig : Fir.Wasm.Signature) : Wasm.FuncType :=
  { params := sig.params.toList.map FirTalos.abiKind, results := sig.results.toList.map FirTalos.abiKind }

private theorem readKinds (xs : List Fir.Wasm.AbiKind) (bound : xs.length < 2 ^ 32) :
    Reads (readVector readValueType) (encodeVector (xs.map fun k => #[encodeValueType k.valueType]))
      (xs.map FirTalos.abiKind) := by
  apply readVector_map _ _ _ _ _ bound
  intro k _ rest
  cases h : k.valueType <;> simp only [encodeValueType, FirTalos.abiKind, h] <;> rfl

private theorem readType_production (sig : Fir.Wasm.Signature)
    (params : sig.params.size < 2 ^ 32) (results : sig.results.size < 2 ^ 32) :
    Reads readType (encodeSignature sig) (binaryType sig) := by
  intro rest
  simp only [readType, encodeSignature, Array.toList_append, List.cons_append,
    List.nil_append, List.append_assoc, Bind.bind, StateT.bind, Except.bind,
    show ∀ xs, expectByte 0x60 (0x60 :: xs) = .ok ((), xs) from fun _ => rfl,
    readKinds sig.params.toList (by simpa using params) _, readKinds sig.results.toList (by simpa using results) _]
  rfl

private theorem readImport_production (types : List Wasm.FuncType) (index : Nat) (i : Fir.Wasm.Import)
    (found : types[index]? = some (binaryType i.signature)) (idx : index < 2 ^ 32)
    (origin : i.moduleName.toUTF8.size < 2 ^ 32) (name : i.itemName.toUTF8.size < 2 ^ 32) :
    Reads (readImport types) (encodeImport index i) (Import.func (FirTalos.importDecl i)) := by
  intro rest
  simp only [readImport, encodeImport, Array.toList_append, List.cons_append,
    List.nil_append, List.append_assoc, Bind.bind, StateT.bind, Except.bind, readName_production _ origin _,
    readName_production _ name _, readByte, decodeU32_production _ idx, typeAt, found]
  rfl

private theorem readExport_name (name : String) (kind : UInt8) (idx : Nat)
    (k : kind ≤ 3) (n : name.toUTF8.size < 2 ^ 32) (i : idx < 2 ^ 32) :
    Reads readExport (encodeName name ++ #[kind] ++ encodeU32 idx) (kind, name, idx) := by
  intro rest
  simp only [readExport, Array.toList_append, List.cons_append, List.nil_append,
    List.append_assoc, Bind.bind, StateT.bind, Except.bind, readName_production _ n _, readByte,
    UInt8.not_lt.mpr k, ↓reduceIte, decodeU32_production _ i]
  rfl

private def binaryMemory (m : Fir.Wasm.MemoryDecl) : Wasm.MemDecl :=
  { pagesMin := m.pagesMin, pagesMax := m.pagesMax }

private theorem readMemory_production (m : Fir.Wasm.MemoryDecl) :
    Reads readMemory (encodeMemory m) (binaryMemory m) := by
  intro rest
  cases h : m.pagesMax with
  | none | some _ =>
    simp only [readMemory, readLimits, encodeMemory, Array.toList_append,
      List.append_assoc, List.cons_append, List.nil_append, Bind.bind, StateT.bind, Except.bind,
      readByte, decodeU32_production _ (UInt32.toNat_lt _), Pure.pure, StateT.pure, Except.pure,
      Option.map, UInt32.ofNat_toNat, binaryMemory, h]

private def globalOpcode : Fir.Wasm.GlobalInit → UInt8
  | .i32 _ => 0x41 | .i64 _ => 0x42 | .f32 _ => 0x43 | .f64 _ => 0x44

private def globalImmediate : Fir.Wasm.GlobalInit → Fir.Wasm.Emit.Bytes
  | .i32 v => encodeI32 v | .i64 v => encodeI64 v | .f32 v => encodeF32 v | .f64 v => encodeF64 v

private def globalConst : Fir.Wasm.GlobalInit → Wasm.Instruction
  | .i32 v => .const v | .i64 v => .constI64 v | .f32 v => .f32Const v | .f64 v => .f64Const v

private theorem globalConst_production (init : Fir.Wasm.GlobalInit) (rest : List UInt8) :
    decodeExpr (globalOpcode init :: ((globalImmediate init).toList ++ 0x0b :: rest)) =
      .ok ([globalConst init], rest) := by
  have reads := readPlain (globalOpcode init) (globalImmediate init).toList (globalConst init)
    (by cases init <;> simp only [globalOpcode] <;> decide) (by
      intro suffix
      cases init with
      | i32 v =>
        change (Wasm.Instruction.const <$> decodeS32 : WasmBinaryDecoder.Parser _) _ = _
        simp [Functor.map, StateT.map, Except.map, decodeS32_encodeS32, globalImmediate, globalConst]
      | i64 v =>
        change (Wasm.Instruction.constI64 <$> decodeS64 : WasmBinaryDecoder.Parser _) _ = _
        simp [Functor.map, StateT.map, Except.map, decodeS64_encodeS64, globalImmediate, globalConst]
      | f32 v => exact decodeF32_production v suffix
      | f64 v => exact decodeF64_production v suffix)
  unfold decodeExpr
  let imm := (globalImmediate init).toList
  have parsed := reads.2 (imm.length + (rest.length + 1)) false (0x0b :: rest) rest []
    Delimiter.endBlock (by simp [imm]) (readEnd _ false rest (by omega))
  simpa only [List.toList_toArray, List.cons_append, List.length_cons, List.length_append,
    imm, Except.map] using congrArg (Except.map fun ((p, _), s) => (p, s)) parsed

private def binaryGlobal (g : Fir.Wasm.GlobalDecl) : Wasm.GlobalDecl :=
  { init := FirTalos.globalValue g.init, declaredType := some (FirTalos.abiKind g.kind),
    isMut := true, sourceInit := some [globalConst g.init] }

private theorem readGlobal_production (g : Fir.Wasm.GlobalDecl) :
    Reads readGlobal (encodeGlobal g) (binaryGlobal g) := by
  intro rest
  have enc : encodeGlobal g = #[encodeValueType g.kind.valueType, 1, globalOpcode g.init] ++
      globalImmediate g.init ++ #[0x0b] := by
    cases g with
    | mk k i => cases i <;> simp [encodeGlobal, globalOpcode, globalImmediate]
  have typeRead (tail : List UInt8) :
      readGlobalType (encodeValueType g.kind.valueType :: 1 :: tail) =
        .ok ((FirTalos.abiKind g.kind, true), tail) := by
    cases h : g.kind.valueType <;> simp only [h, encodeValueType, FirTalos.abiKind] <;> rfl
  rw [enc]
  simp only [Array.toList_append, List.cons_append, List.nil_append,
    List.append_assoc, readGlobal, Bind.bind, StateT.bind, Except.bind, typeRead, globalConst_production]
  cases g with
  | mk k i => cases i <;> rfl

private theorem readData_production (d : Fir.Wasm.DataSegment) (bound : d.bytes.size < 2 ^ 32) :
    Reads readData (encodeDataSegment d) (FirTalos.dataSegment d) := by
  intro rest
  have expr := globalConst_production (.i32 d.offset)
  simp only [globalOpcode, globalImmediate, globalConst] at expr
  simp only [readData, encodeDataSegment, Array.toList_append, List.cons_append,
    List.nil_append, List.append_assoc, Bind.bind, StateT.bind, Except.bind, readOffset,
    decodeU32_single 0 (by decide), expr, Pure.pure, StateT.pure, Except.pure,
    decodeU32_production _ bound, readBytes_prefix]
  rfl

private theorem encodeSection_size_le (id : UInt8) (payload : Fir.Wasm.Emit.Bytes)
    (bounded : payload.size < 2 ^ 32) : (encodeSection id payload).size ≤ 6 + payload.size := by
  have := encodeU32_size_le _ bounded
  simp only [encodeSection, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
  omega

private theorem decodeSection_production (id : UInt8) (payload : Fir.Wasm.Emit.Bytes)
    (rest : List UInt8) (bounded : payload.size < 2 ^ 32) :
    decodeSection ((encodeSection id payload).toList ++ rest) =
      .ok ((id, payload.toList), rest) := by
  simpa only [encodeSection, encodeSectionFrame, Array.toList_append, List.toList_toArray,
    List.cons_append, List.nil_append, encodeU32_toList, Array.length_toList, List.append_assoc]
    using decodeSection_encodeSection id payload.toList rest (by simpa using bounded)

private def frameSections : List (UInt8 × Fir.Wasm.Emit.Bytes) → Fir.Wasm.Emit.Bytes
  | [] => #[]
  | (id, payload) :: rest => encodeSection id payload ++ frameSections rest

private theorem frameSections_size (fields : List (UInt8 × Fir.Wasm.Emit.Bytes)) :
    fields.length ≤ (frameSections fields).size := by
  induction fields with
  | nil => simp
  | cons field rest ih =>
    obtain ⟨id, payload⟩ := field
    simp only [frameSections, encodeSection, Array.size_append, List.length_cons,
      show (#[id] : Array UInt8).size = 1 from rfl]
    omega

-- The condition records whether the encoder omits this section.
private abbrev SectionChoice := Bool × UInt8 × Fir.Wasm.Emit.Bytes

private def selectSections :
    List SectionChoice → List (UInt8 × Fir.Wasm.Emit.Bytes) :=
  List.filterMap fun (skip, id, payload) => if skip then none else some (id, payload)

private def serializeChoices (before : Fir.Wasm.Emit.Bytes) :
    List SectionChoice → Fir.Wasm.Emit.Bytes
  | [] => before
  | (skip, id, payload) :: rest =>
    if skip then serializeChoices before rest
    else serializeChoices (before ++ encodeSection id payload) rest

private theorem serializeChoices_eq (before : Fir.Wasm.Emit.Bytes)
    (choices : List SectionChoice) :
    serializeChoices before choices = before ++ frameSections (selectSections choices) := by
  induction choices generalizing before with
  | nil => simp [serializeChoices, selectSections, frameSections]
  | cons choice rest ih =>
    obtain ⟨skip, id, payload⟩ := choice
    cases skip <;> simp [serializeChoices, selectSections, frameSections, ih, Array.append_assoc]

private def emittedChoices (source : Fir.Wasm.Module) : Except Fir.Wasm.Emit.EncodeError
    (List SectionChoice) := do
  let index := buildEncodeIndex source
  let signatures := source.imports.toList.map (·.signature) ++
    source.functions.toList.map Fir.Wasm.Function.signature
  let globals := source.cacheGlobalKinds.map zeroGlobal ++ source.globals
  let functionExports ← source.exports.toList.mapM (encodeExport index)
  let memoryExports :=
    match source.memory.bind (·.exportName) with
    | none => []
    | some name => [encodeMemoryExport name]
  let code ← source.functions.toList.mapM (encodeFunctionBody source source.checkIndex index)
  let memory := match source.memory with
    | none => (true, 0x05, #[])
    | some decl => (false, 0x05, encodeVector [encodeMemory decl])
  return [
    (signatures.isEmpty, 0x01, encodeVector (signatures.map encodeSignature)),
    (source.imports.isEmpty, 0x02,
      encodeVector (source.imports.toList.zipIdx.map fun (i, n) => encodeImport n i)),
    (source.functions.isEmpty, 0x03,
      encodeVector (source.functions.toList.zipIdx.map fun (_, n) =>
        encodeU32 (source.imports.size + n))),
    memory,
    (globals.isEmpty, 0x06, encodeVector (globals.toList.map encodeGlobal)),
    (functionExports.isEmpty && memoryExports.isEmpty, 0x07,
      encodeVector (functionExports ++ memoryExports)),
    (source.functions.isEmpty, 0x0a, encodeVector code),
    (source.dataSegments.isEmpty, 0x0b, encodeVector (source.dataSegments.toList.map encodeDataSegment))]

private def emittedSections (source : Fir.Wasm.Module) :
    Except Fir.Wasm.Emit.EncodeError (List (UInt8 × Fir.Wasm.Emit.Bytes)) :=
  (emittedChoices source).map selectSections

private theorem wrapSectionChoice (skipped : Prop) [Decidable skipped] (yes no : Fir.Wasm.Emit.Bytes) :
    (Except.ok (ByteArray.mk (if skipped then yes else no)) : Except Fir.Wasm.Emit.EncodeError _) =
      if skipped then .ok (ByteArray.mk yes) else .ok (ByteArray.mk no) := by
  split <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem encodeValidated_choices (source : Fir.Wasm.Module) :
    Fir.Wasm.Emit.encodeValidated source =
      (emittedChoices source).map (fun choices =>
        ByteArray.mk (serializeChoices Fir.Wasm.Emit.header choices)) := by
  cases exports : source.exports.toList.mapM (encodeExport (buildEncodeIndex source)) <;>
    cases code : source.functions.toList.mapM
      (encodeFunctionBody source source.checkIndex (buildEncodeIndex source)) <;>
    cases memory : source.memory <;>
    simp only [Fir.Wasm.Emit.encodeValidated, encodeCore, emittedChoices, Bool.false_eq_true,
      ↓reduceIte, Bind.bind, Pure.pure, Except.bind, Except.pure, Functor.map, Except.map,
      exports, code, memory, Option.bind, serializeChoices, wrapSectionChoice]
  rename_i memoryDecl
  cases exportName : memoryDecl.exportName <;>
    simp only [exportName, List.isEmpty_nil, List.isEmpty_cons, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem encodeValidated_sections (source : Fir.Wasm.Module) :
    Fir.Wasm.Emit.encodeValidated source =
      (emittedSections source).map (fun fields =>
        ByteArray.mk (Fir.Wasm.Emit.header ++ frameSections fields)) := by
  rw [encodeValidated_choices]
  cases choices : emittedChoices source <;>
    simp [emittedSections, choices, Except.map, serializeChoices_eq]

/-- Every successful production encoding starts with the version-1 magic and header. -/
theorem encodeValidated_header (source : Fir.Wasm.Module) (bytes : ByteArray)
    (encoded : Fir.Wasm.Emit.encodeValidated source = .ok bytes) :
    bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header := by
  rw [encodeValidated_sections] at encoded
  cases h : emittedSections source <;> simp [h, Except.map] at encoded
  subst bytes
  apply extractHeader

private inductive SectionChain : UInt8 → Sections → List (UInt8 × Fir.Wasm.Emit.Bytes) → Sections → Prop
  | nil (previous : UInt8) (sections : Sections) : SectionChain previous sections [] sections
  | cons {previous id : UInt8} {before next final : Sections}
      {payload : Fir.Wasm.Emit.Bytes} {rest : List (UInt8 × Fir.Wasm.Emit.Bytes)}
      (ordered : previous < id) (bounded : payload.size < 2 ^ 32)
      (parsed : parseSection before id payload.toList = .ok next)
      (tail : SectionChain id next rest final) :
      SectionChain previous before ((id, payload) :: rest) final

private theorem readSections_production {previous : UInt8} {initial final : Sections}
    {fields : List (UInt8 × Fir.Wasm.Emit.Bytes)}
    (chain : SectionChain previous initial fields final) (fuel : Nat)
    (enough : fields.length ≤ fuel) :
    readSections fuel previous initial (frameSections fields).toList = .ok final := by
  induction chain generalizing fuel with
  | nil => cases fuel <;> rfl
  | @cons previous id before next final payload rest ordered bounded parsed tail ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have frame := decodeSection_production id payload (frameSections rest).toList bounded
      have ne : (encodeSection id payload).toList ++ (frameSections rest).toList ≠ [] := by
        simp [encodeSection]
      have inequality : ¬id ≤ previous := UInt8.not_le.mpr ordered
      have prev : max previous id = id := by
        change (if previous ≤ id then id else previous) = id
        exact ite_eq_left (UInt8.le_of_lt ordered)
      simp only [frameSections, Array.toList_append]
      generalize hInput : (encodeSection id payload).toList ++ (frameSections rest).toList = input at *
      cases input with
      | nil => contradiction
      | cons byte input =>
        simp only [readSections, Bind.bind, Pure.pure, Except.bind, Except.pure,
          frame, inequality, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          parsed, prev]
        exact ih fuel (by simpa using enough)

/--
Decode the production module framing from its ordered section payloads.
Section readers retain the type indices and active data in the binary AST.
-/
theorem decodeModule_production (source : Fir.Wasm.Module) (bytes : ByteArray)
    (fields : List (UInt8 × Fir.Wasm.Emit.Bytes)) (final : Sections) (decoded : Wasm.Module)
    (encoded : Fir.Wasm.Emit.encodeValidated source = .ok bytes)
    (emitted : emittedSections source = .ok fields)
    (chain : SectionChain 0 (Sections.mk [] [] [] [] [] [] [] none [] [] []) fields final)
    (assembled : assemble final = .ok decoded) :
    decodeWasmModule bytes = .ok decoded := by
  rw [encodeValidated_sections, emitted] at encoded
  have bytesEq : bytes = ⟨Fir.Wasm.Emit.header ++ frameSections fields⟩ :=
    (Except.ok.inj encoded).symm
  subst bytes
  have parsed := readSections_production chain _ (frameSections_size fields)
  simp only [decodeWasmModule, Array.toList_append, Fir.Wasm.Emit.header,
    List.toList_toArray, List.cons_append, List.nil_append, Bind.bind, Except.bind,
    Array.length_toList, parsed, assembled]

open private validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex
  from Fir.Wasm.Validate

private def signatures (m : Fir.Wasm.Module) : List Fir.Wasm.Signature :=
  m.imports.toList.map (·.signature) ++ m.functions.toList.map Fir.Wasm.Function.signature

private def globalRows (m : Fir.Wasm.Module) :=
  (m.cacheGlobalKinds.map zeroGlobal ++ m.globals).toList

private def memoryExportName (m : Fir.Wasm.Module) := m.memory.bind (·.exportName)

private def exportRows (m : Fir.Wasm.Module) : List Wasm.Export :=
  m.exports.toList.filterMap fun name =>
    (m.functions.findIdx? (·.name == name)).map fun n =>
      { name := name.toString, funcIdx := m.imports.size + n }

private abbrev small (n : Nat) := n < 2 ^ 32

/-- All sizes are computed on source syntax, before byte serialization. -/
structure ModuleByteBounds (m : Fir.Wasm.Module) : Prop where
  types : small (5 + ((signatures m).map fun s => 11 + s.params.size + s.results.size).sum)
  imports : small (5 + (m.imports.toList.map fun i =>
    16 + i.moduleName.toUTF8.size + i.itemName.toUTF8.size).sum)
  functions : small (5 + 5 * m.functions.size)
  globals : small (5 + 14 * (globalRows m).length)
  exports : small (5 + (m.exports.toList.map fun n => 11 + n.toString.toUTF8.size).sum +
    (((memoryExportName m).toList.map fun n => 11 + n.toUTF8.size).sum))
  code : small (5 + (m.functions.toList.map functionByteBound).sum)
  data : small (5 + (m.dataSegments.toList.map fun d => 13 + d.bytes.size).sum)

/-- All indices appearing in instructions fit in the u32 wire representation. -/
def ModuleInstructionsFit (m : Fir.Wasm.Module) : Prop :=
  ∀ fn ∈ m.functions.toList, InstructionsFit (functionEncodeContext m (buildEncodeIndex m) fn) fn.body

/-- Agreement between the encoder's acceleration tables and the adapter's source order. -/
structure ModuleIndexAgreement (m : Fir.Wasm.Module) : Prop where
  functions : ∀ fn ∈ m.functions.toList, IndexAgreement (functionEncodeContext m (buildEncodeIndex m) fn)
  exports : ∀ n ∈ m.exports.toList, ∃ i, m.functions.findIdx? (·.name == n) = some i ∧
    (EncodeIndex.functionTargets (buildEncodeIndex m)).get? n = some (m.imports.size + i)

private theorem cost_le_sum {α : Type} {x : α} {xs : List α} (cost : α → Nat) (hx : x ∈ xs) :
    cost x ≤ (xs.map cost).sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with rfl | h
    · omega
    · exact Nat.le_add_left_of_le (ih h)

private theorem costs_mono {α : Type} (xs : List α) (a b : α → Nat)
    (le : ∀ x ∈ xs, a x ≤ b x) : (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (le _ (by simp)) (ih fun y hy => le _ (by simp [hy]))

private theorem constantCosts {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add, Nat.add_comm, Nat.mul_comm]

private theorem mappedVectorBound {α : Type} (xs : List α) (enc : α → Fir.Wasm.Emit.Bytes)
    (cost : α → Nat) (count : small xs.length) (each : ∀ x ∈ xs, (enc x).size ≤ cost x) :
    (encodeVector (xs.map enc)).size ≤ 5 + (xs.map cost).sum := by
  apply Nat.le_trans (encodeVector_size_le _ (by simpa using count))
  apply Nat.add_le_add_left
  simpa only [List.map_map, Function.comp_def] using costs_mono xs (fun x => (enc x).size) cost each

private theorem typeCount (m : Fir.Wasm.Module) (b : ModuleByteBounds m) :
    small (m.imports.size + m.functions.size) := by
  have h := costs_mono (signatures m) (fun _ => 1) (fun s => 11 + s.params.size + s.results.size)
    (fun _ _ => by omega)
  rw [constantCosts, Nat.one_mul] at h
  rw [show (signatures m).length = m.imports.size + m.functions.size by simp [signatures]] at h
  exact Nat.lt_of_le_of_lt (by omega) b.types

private theorem checkedFlow (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (valid : Fir.Wasm.validateFunction m fn = .ok ()) :
    ∃ flow, encoderFunctionFlow m m.checkIndex fn = .ok flow := by
  cases h : encoderFunctionFlow m m.checkIndex fn with
  | ok flow => exact ⟨flow, rfl⟩
  | error err =>
    unfold Fir.Wasm.validateFunction validateFunctionWithIndex at valid
    unfold encoderFunctionFlow at h
    simp only [Bind.bind, Except.bind] at valid
    repeat' split at valid
    all_goals first | contradiction | simp_all

private theorem checkedFunctions (m : Fir.Wasm.Module) (valid : Fir.Wasm.validateModule m = .ok ()) :
    ∀ fn ∈ m.functions.toList, Fir.Wasm.validateFunction m fn = .ok () := by
  unfold Fir.Wasm.validateModule at valid
  cases hs : validateModuleShapeWithIndex m.checkIndex m <;>
    simp only [hs, Bind.bind, Except.bind, except_error_ne_ok] at valid
  cases hc : validateLazyCacheInitializers m <;>
    simp only [hc, except_error_ne_ok] at valid
  have listRun : m.functions.toList.forM (Fir.Wasm.validateFunction m) = .ok () := by
    change m.functions.forM (Fir.Wasm.validateFunction m) = .ok () at valid
    have eq {α : Type} (a : Array α) (f : α → Except Fir.Wasm.SymbolicError PUnit) :
        a.forM f = a.toList.forM f := by
      obtain ⟨xs⟩ := a
      rw [Array.forM_eq_forM, List.forM_toArray]
    exact (eq _ _).symm.trans valid
  generalize m.functions.toList = fs at listRun ⊢
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.forM_eq_forM, List.forM_cons] at listRun
    cases hf : Fir.Wasm.validateFunction m f <;>
      simp only [hf, Bind.bind, Except.bind, except_error_ne_ok] at listRun
    intro fn mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact hf
    · exact ih listRun _ h

private structure BodyRow where
  fn : Fir.Wasm.Function
  prog : Wasm.Program
  flow : Fir.Wasm.Flow
  bytes : Fir.Wasm.Emit.Bytes

private def BodyRow.code (r : BodyRow) : List Wasm.ValueType × Wasm.Program :=
  (r.fn.locals.toList.map (fun entry => FirTalos.abiKind entry.2),
    r.prog ++ if r.flow.fallthrough.isNone then [.unreachable] else [])

private def BodyRow.adapted (m : Fir.Wasm.Module) (r : BodyRow) : Wasm.Function :=
  { params := r.fn.params.toList.map fun e => FirTalos.abiKind e.2
    locals := r.code.1, results := r.fn.results.toList.map FirTalos.abiKind
    body := r.prog ++ FirTalos.functionTerminal m r.fn }

private def BodyRow.decoded (r : BodyRow) (idx : Nat) : Wasm.Function :=
  { params := r.fn.params.toList.map fun e => FirTalos.abiKind e.2
    locals := r.code.1, results := r.fn.results.toList.map FirTalos.abiKind
    body := r.code.2, typeIdx := some idx }

private theorem functionRows (m : Fir.Wasm.Module) (fs : List Fir.Wasm.Function)
    (gs : List Wasm.Function) (mapped : fs.mapM (FirTalos.function m) = .ok gs)
    (valid : ∀ fn ∈ fs, Fir.Wasm.validateFunction m fn = .ok ())
    (agree : ∀ fn ∈ fs, IndexAgreement (functionEncodeContext m (buildEncodeIndex m) fn))
    (fit : ∀ fn ∈ fs, InstructionsFit (functionEncodeContext m (buildEncodeIndex m) fn) fn.body)
    (bounds : ∀ fn ∈ fs, small (functionByteBound fn)) :
    ∃ rows : List BodyRow, rows.map BodyRow.fn = fs ∧ rows.map (BodyRow.adapted m) = gs ∧
      fs.mapM (encodeFunctionBody m m.checkIndex (buildEncodeIndex m)) = .ok (rows.map BodyRow.bytes) ∧
      ∀ r ∈ rows, r.bytes.size ≤ functionByteBound r.fn ∧ Reads readCode r.bytes r.code ∧
        encoderFunctionFlow m m.checkIndex r.fn = .ok r.flow ∧
        FirTalos.instructions m r.fn [] r.fn.body = .ok r.prog := by
  induction fs generalizing gs with
  | nil =>
    have eq : [] = gs := Except.ok.inj mapped
    exact ⟨[], rfl, eq, rfl, by simp⟩
  | cons f fs ih =>
    rw [List.mapM_cons] at mapped
    cases h : FirTalos.instructions m f [] f.body with
    | error err => simp [FirTalos.function, h, Bind.bind, Except.bind] at mapped
    | ok prog =>
      cases tail : fs.mapM (FirTalos.function m) <;>
        simp only [FirTalos.function, h, tail, Bind.bind, Pure.pure, Except.bind, Except.pure,
          except_error_ne_ok, Except.ok.injEq] at mapped
      obtain ⟨rs, rfs, rgs, enc, good⟩ := ih _ tail (fun x hx => valid x (by simp [hx]))
        (fun x hx => agree x (by simp [hx])) (fun x hx => fit x (by simp [hx]))
        (fun x hx => bounds x (by simp [hx]))
      obtain ⟨flow, run⟩ := checkedFlow m f (valid f (by simp))
      obtain ⟨bytes, encoded, size, read⟩ := encodeFunctionBody_exists m m.checkIndex _ f flow prog
        (agree f (by simp)) (fit f (by simp)) h run (bounds f (by simp))
      refine ⟨⟨f, prog, flow, bytes⟩ :: rs, by simp [rfs], ?_, ?_, ?_⟩
      · simpa only [List.map_cons, rgs, BodyRow.adapted, BodyRow.code] using mapped
      · simp [List.mapM_cons, encoded, enc, Bind.bind, Except.bind, Pure.pure, Except.pure]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨size, read, run, h⟩
        · exact good r hr

private theorem signatureSize (sig : Fir.Wasm.Signature)
    (ps : small sig.params.size) (rs : small sig.results.size) :
    (encodeSignature sig).size ≤ 11 + sig.params.size + sig.results.size := by
  have lane (a : Array Fir.Wasm.AbiKind) (h : small a.size) :
      (encodeVector (a.toList.map fun k => #[encodeValueType k.valueType])).size ≤ 5 + a.size := by
    simpa only [constantCosts, Nat.one_mul, Array.length_toList] using
      mappedVectorBound a.toList (fun k => #[encodeValueType k.valueType]) (fun _ => 1)
        (by simpa using h) (fun _ _ => by rfl)
  have := lane sig.params ps
  have := lane sig.results rs
  simp only [encodeSignature, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
  omega

private theorem typePayload (m : Fir.Wasm.Module) (b : ModuleByteBounds m) :
    let sigs := signatures m
    let bs := encodeVector (sigs.map encodeSignature)
    small bs.size ∧ Reads (readVector readType) bs (sigs.map binaryType) := by
  have count : small (signatures m).length := by simpa [signatures] using typeCount m b
  have each (s) (hs : s ∈ signatures m) : small s.params.size ∧ small s.results.size := by
    have := cost_le_sum (fun s : Fir.Wasm.Signature => 11 + s.params.size + s.results.size) hs
    have := b.types
    unfold small at *
    omega
  exact ⟨Nat.lt_of_le_of_lt (mappedVectorBound _ _ _ count (fun s h =>
    signatureSize s (each s h).1 (each s h).2)) b.types,
    readVector_map _ _ _ _ (fun s h => readType_production s (each s h).1 (each s h).2) count⟩

private theorem encodeName_size (s : String) (bound : small s.toUTF8.size) :
    (encodeName s).size ≤ 5 + s.toUTF8.size := by
  rw [encodeName, Array.size_append]
  exact Nat.add_le_add_right (encodeU32_size_le _ bound) s.toUTF8.size

private theorem importPayload (m : Fir.Wasm.Module) (b : ModuleByteBounds m) :
    let types := (signatures m).map binaryType
    let bs := encodeVector (m.imports.toList.zipIdx.map fun (i, n) => encodeImport n i)
    small bs.size ∧ Reads (readVector (readImport types)) bs
      (m.imports.toList.map (fun i => Import.func (FirTalos.importDecl i))) := by
  let xs := m.imports.toList
  let types := (signatures m).map binaryType
  let cost := fun i : Fir.Wasm.Import => 16 + i.moduleName.toUTF8.size + i.itemName.toUTF8.size
  have each (row : Fir.Wasm.Import × Nat) (h : row ∈ xs.zipIdx) :
      small row.2 ∧ small row.1.moduleName.toUTF8.size ∧ small row.1.itemName.toUTF8.size ∧
        types[row.2]? = some (binaryType row.1.signature) := by
    have mem := List.fst_mem_of_mem_zipIdx h
    have hi : row.2 < m.imports.size := by simpa [xs] using List.snd_lt_add_of_mem_zipIdx h
    have c := cost_le_sum cost mem
    have bc := b.imports
    have ct := typeCount m b
    change 5 + (xs.map cost).sum < 2 ^ 32 at bc
    dsimp only [cost] at c bc
    refine ⟨by unfold small at *; omega, by unfold small at *; omega, by unfold small at *; omega, ?_⟩
    have pos : row.2 < (m.imports.toList.map (·.signature)).length := by simpa only [List.length_map, Array.length_toList] using hi
    have get : m.imports.toList[row.2]? = some row.1 := List.mem_zipIdx_iff_getElem?.mp h
    simp only [types, signatures, List.getElem?_map, List.getElem?_append_left pos, get, Option.map_some]
  have count : small xs.zipIdx.length := by
    have ct := typeCount m b
    simp only [xs, List.length_zipIdx, Array.length_toList]
    unfold small at *
    omega
  have sizes := mappedVectorBound xs.zipIdx (fun (i, n) => encodeImport n i) (fun r => cost r.1)
    count (by
      intro r hr
      have ⟨n, a, b, _⟩ := each r hr
      have := encodeName_size _ a
      have := encodeName_size _ b
      have := encodeU32_size_le _ n
      simp only [encodeImport, Array.size_append, cost, List.size_toArray, List.length_cons, List.length_nil]
      omega)
  have proj {α β : Type} (f : α → β) (ls : List α) :
      (ls.zipIdx.map fun r => f r.1) = ls.map f := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map f) (List.zipIdx_map_fst 0 ls)
  refine ⟨Nat.lt_of_le_of_lt sizes (by rw [proj]; exact b.imports), ?_⟩
  rw [← proj (fun i => Import.func (FirTalos.importDecl i)) xs]
  exact readVector_map _ _ _ _ (fun r h => readImport_production types r.2 r.1
    (each r h).2.2.2 (each r h).1 (each r h).2.1 (each r h).2.2.1) count

private def functionIndices (m : Fir.Wasm.Module) :=
  m.functions.toList.zipIdx.map fun (_, i) => m.imports.size + i

private theorem functionPayload (m : Fir.Wasm.Module) (b : ModuleByteBounds m) :
    let bs := encodeVector (m.functions.toList.zipIdx.map fun (_, i) => encodeU32 (m.imports.size + i))
    small bs.size ∧ Reads (readVector decodeU32) bs (functionIndices m) := by
  have count := typeCount m b
  have fit (r : Fir.Wasm.Function × Nat) (h : r ∈ m.functions.toList.zipIdx) :
      small (m.imports.size + r.2) := by
    have hi := List.snd_lt_add_of_mem_zipIdx h
    simp at hi
    unfold small at *
    omega
  have n : small m.functions.toList.zipIdx.length := by simp; unfold small at *; omega
  refine ⟨Nat.lt_of_le_of_lt (mappedVectorBound _ _ (fun _ => 5) n
    (fun r hr => encodeU32_size_le _ (fit r hr))) (by simpa [constantCosts, Nat.mul_comm] using b.functions), ?_⟩
  exact readVector_map _ _ _ _ (fun r hr => decodeU32_production _ (fit r hr)) n

private theorem globalPayload (m : Fir.Wasm.Module) (b : ModuleByteBounds m) :
    let bs := encodeVector ((globalRows m).map encodeGlobal)
    small bs.size ∧ Reads (readVector readGlobal) bs ((globalRows m).map binaryGlobal) := by
  have bound := b.globals
  have count : small (globalRows m).length := by unfold small at *; omega
  refine ⟨Nat.lt_of_le_of_lt (mappedVectorBound _ _ (fun _ => 14) count ?_)
    (by simpa [constantCosts, Nat.mul_comm] using bound), readVector_map _ _ _ _ (fun g _ => readGlobal_production g) count⟩
  intro g _
  cases g with
  | mk k i => cases i <;> simp [encodeGlobal, encodeI32, encodeI64, encodeF32, encodeF64]

private theorem memoryPayload (d : Fir.Wasm.MemoryDecl) :
    let bs := encodeVector [encodeMemory d]
    small bs.size ∧ Reads (readVector readMemory) bs [binaryMemory d] := by
  refine ⟨?_, readVector_production (.cons (readMemory_production d) .nil) (by change 1 < 2 ^ 32; decide)⟩
  have pre := encodeVector_size_le [encodeMemory d] (by change 1 < 2 ^ 32; decide)
  have lo := encodeU32_size_le d.pagesMin.toNat d.pagesMin.toNat_lt
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at pre
  unfold small
  cases h : d.pagesMax with
  | none => simp [encodeMemory, h] at pre ⊢; omega
  | some mx =>
    have := encodeU32_size_le mx.toNat mx.toNat_lt
    simp [encodeMemory, h] at pre ⊢
    omega

private abbrev ExportItem := UInt8 × String × Nat

private def functionExportItem (e : Wasm.Export) : ExportItem := (0, e.name, e.funcIdx)
private def memoryExportItem (s : String) : ExportItem := (2, s, 0)
private def exportItemBytes (e : ExportItem) := encodeName e.2.1 ++ #[e.1] ++ encodeU32 e.2.2

private def exportList (m : Fir.Wasm.Module) : List ExportItem :=
  (exportRows m).map functionExportItem ++ (memoryExportName m).toList.map memoryExportItem

private theorem functionExports (m : Fir.Wasm.Module) (a : ModuleIndexAgreement m) :
    m.exports.toList.mapM (encodeExport (buildEncodeIndex m)) =
      .ok ((exportRows m).map (fun e => exportItemBytes (functionExportItem e))) ∧
    (exportRows m).map Wasm.Export.name = m.exports.toList.map Lean.Name.toString ∧
    ∀ e ∈ exportRows m, e.funcIdx < m.imports.size + m.functions.size := by
  have ag := a.exports
  unfold exportRows
  generalize m.exports.toList = xs at ag ⊢
  induction xs with
  | nil => exact ⟨rfl, rfl, by simp⟩
  | cons n xs ih =>
    obtain ⟨i, found, enc⟩ := ag n (by simp)
    obtain ⟨tail, names, bounds⟩ := ih fun x hx => ag x (by simp [hx])
    simp only [List.filterMap_cons, found, Option.map_some, List.map_cons, List.mapM_cons]
    refine ⟨?_, congrArg (_ :: ·) names, ?_⟩
    · simp only [encodeExport, enc, Bind.bind, Pure.pure, Except.bind, Except.pure] at tail ⊢
      rw [tail]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.add_lt_add_left (Array.findIdx?_eq_some_iff_findIdx_eq.mp found).1 _
      · exact bounds _ he

private theorem exportPayload (m : Fir.Wasm.Module) (a : ModuleIndexAgreement m) (b : ModuleByteBounds m) :
    let items := exportList m
    let bs := encodeVector (items.map exportItemBytes)
    small bs.size ∧ Reads (readVector readExport) bs items := by
  obtain ⟨_, names, bounds⟩ := functionExports m a
  let cost := fun e : ExportItem => 11 + e.2.1.toUTF8.size
  have bc : small (5 + ((exportList m).map cost).sum) := by
    have eq := congrArg (List.map fun s : String => 11 + s.toUTF8.size) names
    simp only [List.map_map, Function.comp_def] at eq
    simpa only [exportList, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      cost, functionExportItem, memoryExportItem, eq, Nat.add_assoc] using b.exports
  have count : small (exportList m).length := by
    have := costs_mono (exportList m) (fun _ => 1) cost (fun _ _ => by dsimp [cost]; omega)
    rw [constantCosts, Nat.one_mul] at this
    unfold small at *
    omega
  have each (e : ExportItem) (he : e ∈ exportList m) : e.1 ≤ 3 ∧ small e.2.1.toUTF8.size ∧ small e.2.2 := by
    have name : small e.2.1.toUTF8.size := by
      have := cost_le_sum cost he
      change 11 + e.2.1.toUTF8.size ≤ _ at this
      unfold small at *
      omega
    rcases List.mem_append.mp he with h | h <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    · exact ⟨by change (0 : UInt8) ≤ 3; decide, name, Nat.lt_trans (bounds x hx) (typeCount m b)⟩
    · exact ⟨by change (2 : UInt8) ≤ 3; decide, name, by change 0 < 2 ^ 32; decide⟩
  refine ⟨Nat.lt_of_le_of_lt (mappedVectorBound _ _ cost count ?_) bc, ?_⟩
  · intro e he
    have := encodeName_size _ (each e he).2.1
    have := encodeU32_size_le _ (each e he).2.2
    simp only [exportItemBytes, cost, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
    omega
  · simpa using readVector_map readExport (exportList m) exportItemBytes
      (fun e => e) (fun e h => readExport_name _ _ _ (each e h).1 (each e h).2.1 (each e h).2.2) count

private theorem codePayload (m : Fir.Wasm.Module) (b : ModuleByteBounds m) (rs : List BodyRow)
    (fs : rs.map BodyRow.fn = m.functions.toList)
    (each : ∀ r ∈ rs, r.bytes.size ≤ functionByteBound r.fn ∧ Reads readCode r.bytes r.code) :
    let bs := encodeVector (rs.map BodyRow.bytes)
    small bs.size ∧ Reads (readVector readCode) bs (rs.map BodyRow.code) := by
  have len := congrArg List.length fs
  simp only [List.length_map, Array.length_toList] at len
  have count : small rs.length := by have := typeCount m b; unfold small at *; omega
  have costs := congrArg (List.map functionByteBound) fs
  simp only [List.map_map, Function.comp_def] at costs
  exact ⟨Nat.lt_of_le_of_lt (mappedVectorBound _ _ (fun r => functionByteBound r.fn) count
    (fun r h => (each r h).1)) (by rw [costs]; exact b.code),
    readVector_map _ _ _ _ (fun r h => (each r h).2) count⟩

private theorem dataPayload (m : Fir.Wasm.Module) (b : ModuleByteBounds m) :
    let xs := m.dataSegments.toList
    let bs := encodeVector (xs.map encodeDataSegment)
    small bs.size ∧ Reads (readVector readData) bs (xs.map FirTalos.dataSegment) := by
  let xs := m.dataSegments.toList
  let cost := fun d : Fir.Wasm.DataSegment => 13 + d.bytes.size
  have bc : small (5 + (xs.map cost).sum) := b.data
  have count : small xs.length := by
    have := costs_mono xs (fun _ => 1) cost (fun _ _ => by dsimp [cost]; omega)
    rw [constantCosts, Nat.one_mul] at this
    unfold small at *
    omega
  have fit (d) (hd : d ∈ xs) : small d.bytes.size := by
    have := cost_le_sum cost hd
    change 13 + d.bytes.size ≤ _ at this
    unfold small at *
    omega
  refine ⟨Nat.lt_of_le_of_lt (mappedVectorBound xs _ cost count ?_) bc,
    readVector_map _ xs _ _ (fun d hd => readData_production d (fit d hd)) count⟩
  intro d hd
  have := encodeU32_size_le _ (fit d hd)
  simp only [cost, encodeDataSegment, Array.size_append, encodeI32_size, List.size_toArray,
    List.length_cons, List.length_nil]
  omega

open private Sections.types Sections.imports Sections.signatures Sections.memories Sections.globals
  Sections.exports Sections.code Sections.data from FirBlueprint.Targets.WasmBinaryDecoder

private def vectorChoice (id : UInt8) (bs : List Fir.Wasm.Emit.Bytes) : SectionChoice :=
  (bs.isEmpty, id, encodeVector bs)

private def memoryChoice : Option Fir.Wasm.MemoryDecl → SectionChoice
  | none => (true, 5, #[])
  | some d => vectorChoice 5 [encodeMemory d]

private def moduleChoices (m : Fir.Wasm.Module) (rs : List BodyRow) : List SectionChoice := [
  vectorChoice 1 ((signatures m).map encodeSignature),
  vectorChoice 2 (m.imports.toList.zipIdx.map fun (i, n) => encodeImport n i),
  vectorChoice 3 (m.functions.toList.zipIdx.map fun (_, n) => encodeU32 (m.imports.size + n)),
  memoryChoice m.memory,
  vectorChoice 6 ((globalRows m).map encodeGlobal),
  vectorChoice 7 ((exportList m).map exportItemBytes),
  vectorChoice 10 (rs.map BodyRow.bytes),
  vectorChoice 11 (m.dataSegments.toList.map encodeDataSegment)]

private theorem emitted_moduleChoices (m : Fir.Wasm.Module) (rs : List BodyRow)
    (a : ModuleIndexAgreement m) (fs : rs.map BodyRow.fn = m.functions.toList)
    (encoded : m.functions.toList.mapM (encodeFunctionBody m m.checkIndex (buildEncodeIndex m)) =
      .ok (rs.map BodyRow.bytes)) :
    emittedSections m = .ok (selectSections (moduleChoices m rs)) := by
  have ex := (functionExports m a).1
  have emptyRs : rs.isEmpty = m.functions.isEmpty := by
    simpa using congrArg List.isEmpty fs
  have memoryExports : (match m.memory.bind (·.exportName) with
      | none => [] | some n => [encodeMemoryExport n]) =
      (memoryExportName m).toList.map (fun n => exportItemBytes (memoryExportItem n)) := by
    unfold memoryExportName
    cases m.memory.bind (·.exportName) <;> rfl
  simp only [emittedSections, emittedChoices, ex, encoded, Except.map, Bind.bind, Pure.pure,
    Except.bind, Except.pure, moduleChoices, memoryChoice, vectorChoice, memoryExports, exportList, List.map_append,
    List.map_map, Function.comp_def, signatures, globalRows]
  have zipEmpty {α : Type} (xs : List α) : xs.zipIdx.isEmpty = xs.isEmpty := by cases xs <;> rfl
  have globalsEmpty : (m.cacheGlobalKinds.map zeroGlobal ++ m.globals).isEmpty =
      (m.cacheGlobalKinds.isEmpty && m.globals.isEmpty) := by
    rw [← Array.isEmpty_toList]
    simp
  simp [emptyRs, zipEmpty, globalsEmpty, List.isEmpty_append]

private def binarySections (m : Fir.Wasm.Module) (rs : List BodyRow) : Sections :=
  Sections.mk ((signatures m).map binaryType) (m.imports.toList.map fun i => Import.func (FirTalos.importDecl i))
    (functionIndices m) [] (m.memory.toList.map binaryMemory) ((globalRows m).map binaryGlobal)
    (exportList m) none [] (rs.map BodyRow.code) (m.dataSegments.toList.map FirTalos.dataSegment)

private theorem readExact_production {α : Type} {p : WasmBinaryDecoder.Parser α}
    {bs : Fir.Wasm.Emit.Bytes} {v : α} (r : Reads p bs v) : readExact p bs.toList = .ok v := by
  have h := r []
  simp only [List.append_nil] at h
  simp [readExact, h, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem lowerPrevious {lo hi : UInt8} {s f : Sections} {xs : List (UInt8 × Fir.Wasm.Emit.Bytes)}
    (lt : lo < hi) (chain : SectionChain hi s xs f) : SectionChain lo s xs f := by
  cases chain with
  | nil => exact .nil ..
  | cons ord bound parse tail => exact .cons (UInt8.lt_trans lt ord) bound parse tail

private theorem vectorStep {α : Type} {prev id : UInt8} {p : WasmBinaryDecoder.Parser α}
    {items : List Fir.Wasm.Emit.Bytes} {vs : List α} {s final : Sections}
    {put : Sections → List α → Sections} {rest : List SectionChoice}
    (ordered : prev < id) (empty : put s [] = s) (skip : items.isEmpty = vs.isEmpty)
    (read : small (encodeVector items).size ∧ Reads (readVector p) (encodeVector items) vs)
    (parse : ∀ bs : List UInt8, parseSection s id bs = (readExact (readVector p) bs).map (put s))
    (tail : SectionChain id (put s vs) (selectSections rest) final) :
    SectionChain prev s (selectSections (vectorChoice id items :: rest)) final := by
  by_cases h : items.isEmpty
  · have e := List.isEmpty_iff.mp (skip ▸ h : vs.isEmpty)
    rw [e, empty] at tail
    simpa [vectorChoice, selectSections, h] using lowerPrevious ordered tail
  · have parsed := (parse (encodeVector items).toList).trans
      (congrArg (Except.map (put s)) (readExact_production read.2))
    simpa [vectorChoice, selectSections, h] using SectionChain.cons ordered read.1 parsed tail

private def setTypes : Sections → List Wasm.FuncType → Sections
  | Sections.mk _ imports signatures tables memories globals exports start elements code data, v =>
    Sections.mk v imports signatures tables memories globals exports start elements code data

private def setImports : Sections → List Import → Sections
  | Sections.mk types _ signatures tables memories globals exports start elements code data, v =>
    Sections.mk types v signatures tables memories globals exports start elements code data

private def setSignatures : Sections → List Nat → Sections
  | Sections.mk types imports _ tables memories globals exports start elements code data, v =>
    Sections.mk types imports v tables memories globals exports start elements code data

private def setMemories : Sections → List Wasm.MemDecl → Sections
  | Sections.mk types imports signatures tables _ globals exports start elements code data, v =>
    Sections.mk types imports signatures tables v globals exports start elements code data

private def setGlobals : Sections → List Wasm.GlobalDecl → Sections
  | Sections.mk types imports signatures tables memories _ exports start elements code data, v =>
    Sections.mk types imports signatures tables memories v exports start elements code data

private def setExports : Sections → List ExportItem → Sections
  | Sections.mk types imports signatures tables memories globals _ start elements code data, v =>
    Sections.mk types imports signatures tables memories globals v start elements code data

private def setCode : Sections → List (List Wasm.ValueType × Wasm.Program) → Sections
  | Sections.mk types imports signatures tables memories globals exports start elements _ data, v =>
    Sections.mk types imports signatures tables memories globals exports start elements v data

private def setData : Sections → List Wasm.DataSegment → Sections
  | Sections.mk types imports signatures tables memories globals exports start elements code _, v =>
    Sections.mk types imports signatures tables memories globals exports start elements code v

private theorem memoryStep {prev : UInt8} {m : Option Fir.Wasm.MemoryDecl} {s final : Sections}
    {rest : List SectionChoice} (ord : prev < 5) (empty : Sections.memories s = [])
    (tail : SectionChain 5 (setMemories s (m.toList.map binaryMemory)) (selectSections rest) final) :
    SectionChain prev s (selectSections (memoryChoice m :: rest)) final := by
  have reset : setMemories s [] = s := by cases s; simp_all [setMemories]
  cases m with
  | none =>
    simpa only [memoryChoice, Option.toList_none, List.map_nil, reset, selectSections, List.filterMap_cons, ite_true] using
      lowerPrevious ord tail
  | some d =>
    exact vectorStep (p := readMemory) (put := setMemories)
      ord reset rfl (memoryPayload d) (fun bs => by
        cases s
        simp only [parseSection]
        cases readExact (readVector readMemory) bs <;> rfl) tail

private theorem moduleChain (m : Fir.Wasm.Module) (rs : List BodyRow) (a : ModuleIndexAgreement m)
    (b : ModuleByteBounds m) (fs : rs.map BodyRow.fn = m.functions.toList)
    (each : ∀ r ∈ rs, r.bytes.size ≤ functionByteBound r.fn ∧ Reads readCode r.bytes r.code) :
    SectionChain 0 (Sections.mk [] [] [] [] [] [] [] none [] [] [])
      (selectSections (moduleChoices m rs)) (binarySections m rs) := by
  unfold moduleChoices
  have zipEmpty {α : Type} (xs : List α) : xs.zipIdx.isEmpty = xs.isEmpty := by cases xs <;> rfl
  apply vectorStep (p := readType) (put := setTypes)
    (by decide) rfl (by simp) (typePayload m b)
  · intro bs
    simp only [parseSection]
    cases readExact (readVector readType) bs <;> rfl
  apply vectorStep (p := (readImport _)) (put := setImports)
    (by decide) rfl (by simp [zipEmpty]) (importPayload m b)
  · intro bs
    simp only [parseSection]
    dsimp only [setTypes]
    cases readExact (readVector (readImport ((signatures m).map binaryType))) bs <;> rfl
  apply vectorStep (p := decodeU32) (put := setSignatures)
    (by decide) rfl (by simp [functionIndices]) (functionPayload m b)
  · intro bs
    simp only [parseSection]
    cases readExact (readVector decodeU32) bs <;> rfl
  apply memoryStep (by decide) rfl
  apply vectorStep (p := readGlobal) (put := setGlobals)
    (by decide) rfl (by simp) (globalPayload m b)
  · intro bs
    simp only [parseSection]
    cases readExact (readVector readGlobal) bs <;> rfl
  apply vectorStep (p := readExport) (put := setExports)
    (by decide) rfl (by simp) (exportPayload m a b)
  · intro bs
    simp only [parseSection]
    cases readExact (readVector readExport) bs <;> rfl
  apply vectorStep (p := readCode) (put := setCode)
    (by decide) rfl (by simp) (codePayload m b rs fs each)
  · intro bs
    simp only [parseSection]
    cases readExact (readVector readCode) bs <;> rfl
  apply vectorStep (p := readData) (put := setData)
    (by decide) rfl (by simp) (dataPayload m b)
  · intro bs
    simp only [parseSection]
    cases readExact (readVector readData) bs <;> rfl
  exact .nil ..

private def assembleFunction (types : List Wasm.FuncType) :
    Nat × (List Wasm.ValueType × Wasm.Program) → Except String Wasm.Function :=
  fun (idx, locals, body) => do
    let some sig := types[idx]? | throw "unknown function type index"
    return { params := sig.params, locals, results := sig.results, body, typeIdx := some idx }

private theorem assembleRows (types : List Wasm.FuncType) (rs : List BodyRow) (start : Nat)
    (lookup : ∀ row ∈ rs.zipIdx start, types[row.2]? = some (binaryType row.1.fn.signature)) :
    (((rs.zipIdx start).map Prod.snd).zip (rs.map BodyRow.code)).mapM (assembleFunction types) =
      .ok ((rs.zipIdx start).map fun (r, i) => r.decoded i) := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    have head := lookup (r, start) (by simp [List.zipIdx_cons])
    have rest := ih (start + 1) (fun x hx => lookup x (by simp [List.zipIdx_cons, hx]))
    simp only [List.zipIdx_cons, List.map_cons, List.zip_cons_cons, List.mapM_cons, assembleFunction,
      head, Bind.bind, Pure.pure, Except.bind, Except.pure] at rest ⊢
    rw [rest]
    simp [BodyRow.decoded, binaryType, Fir.Wasm.Function.signature, List.map_map]

private theorem physicalIndices (m : Fir.Wasm.Module) (rs : List BodyRow)
    (fs : rs.map BodyRow.fn = m.functions.toList) :
    functionIndices m = (rs.zipIdx m.imports.size).map Prod.snd := by
  simp only [functionIndices, ← fs, ← List.map_zipIdx, List.map_map,
    Function.comp_def, Prod.map, id_eq, List.zipIdx_eq_map_add (i := m.imports.size)]

private theorem physicalTypeAt (m : Fir.Wasm.Module) (rs : List BodyRow)
    (fs : rs.map BodyRow.fn = m.functions.toList) (r : BodyRow × Nat) (hr : r ∈ rs.zipIdx m.imports.size) :
    ((signatures m).map binaryType)[r.2]? = some (binaryType r.1.fn.signature) := by
  have ⟨le, atIndex⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr
  have le' : (m.imports.toList.map (·.signature)).length ≤ r.2 := by simpa using le
  simp only [signatures, List.getElem?_map, List.getElem?_append_right le', List.length_map,
    Array.length_toList, ← fs, List.getElem?_map, atIndex, Option.map_some]

private theorem assembleModule (m : Fir.Wasm.Module) (rs : List BodyRow)
    (fs : rs.map BodyRow.fn = m.functions.toList) (hasMemory : m.dataSegments = #[] ∨ m.memory.isSome) :
    ∃ decoded, assemble (binarySections m rs) = .ok decoded ∧
      decoded.imports = m.imports.toList.map FirTalos.importDecl ∧ decoded.exports = exportRows m ∧
      decoded.funcs = ((rs.zipIdx m.imports.size).map fun (r, i) => r.decoded i) ∧
      decoded.memory = (m.memory.map fun mem =>
        { pagesMin := mem.pagesMin, pagesMax := mem.pagesMax
          data := m.dataSegments.toList.map FirTalos.dataSegment }) := by
  have assembled := assembleRows ((signatures m).map binaryType) rs m.imports.size (physicalTypeAt m rs fs)
  rw [← physicalIndices m rs fs] at assembled
  have len : (functionIndices m).length = (rs.map BodyRow.code).length := by
    rw [physicalIndices m rs fs]
    simp
  have exp : ((exportList m).filterMap fun (kind, name, idx) =>
      if kind == 0 then some {name, funcIdx := idx : Wasm.Export} else none) = exportRows m := by
    simp [exportList, List.filterMap_map, Function.comp_def, functionExportItem, memoryExportItem]
  have noError : ¬ (m.memory = none ∧ m.dataSegments ≠ #[]) := by
    rintro ⟨empty, active⟩
    rcases hasMemory with h | h
    · exact active h
    · simp [empty] at h
  unfold assemble
  simp only [binarySections, len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Pure.pure, Except.bind, Except.pure]
  generalize he : (List.mapM _ ((functionIndices m).zip (rs.map BodyRow.code)) : Except String (List Wasm.Function)) = actual
  have eq : actual = .ok ((rs.zipIdx m.imports.size).map fun (r, i) => r.decoded i) := by
    refine he.symm.trans (Eq.trans ?_ assembled)
    congr 1
  rw [eq]
  simp at exp
  simp [List.filterMap_map, Function.comp_def, noError, exp]
  cases m.memory <;> rfl

private theorem decodeModule_encodeValidated_layout
    (source : Fir.Wasm.Module) (adapted : FirTalos.AdaptedModule)
    (valid : Fir.Wasm.validateModule source = .ok ())
    (adapt : FirTalos.adapt source = .ok adapted) (indices : ModuleIndexAgreement source)
    (fits : ModuleInstructionsFit source)
    (bounds : ModuleByteBounds source) (data : source.dataSegments = #[] ∨ source.memory.isSome) :
    ∃ bytes decoded, Fir.Wasm.Emit.encodeValidated source = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header ∧ decodeWasmModule bytes = .ok decoded ∧
      decoded.memory = adapted.wasmModule.memory ∧
      decoded.imports = adapted.wasmModule.imports ∧ decoded.exports = adapted.wasmModule.exports ∧
      decoded.funcs.length = adapted.wasmModule.funcs.length ∧
      ∀ (i : Nat) (g : Wasm.Function), adapted.wasmModule.funcs[i]? = some g →
        ∃ fn prog flow, source.functions[i]? = some fn ∧
          FirTalos.instructions source fn [] fn.body = .ok prog ∧
          encoderFunctionFlow source source.checkIndex fn = .ok flow ∧
          g.body = prog ++ FirTalos.functionTerminal source fn ∧
          decoded.funcs[i]? = some {g with
            typeIdx := some (source.imports.size + i)
            body := prog ++ if flow.fallthrough.isNone then [.unreachable] else []} := by
  obtain ⟨gs, mapped, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapt
  obtain ⟨rs, fs, gsEq, encoded, each⟩ := functionRows source _ gs mapped
    (checkedFunctions source valid) indices.functions fits
    (fun f hf => Nat.lt_of_le_of_lt (by have := cost_le_sum functionByteBound hf; omega) bounds.code)
  have fields := emitted_moduleChoices source rs indices fs encoded
  have chain := moduleChain source rs indices bounds fs (fun r hr => ⟨(each r hr).1, (each r hr).2.1⟩)
  obtain ⟨decoded, assembled, imports, exports, funcs, memory⟩ := assembleModule source rs fs data
  have result := (encodeValidated_sections source).trans (congrArg (Except.map _) fields)
  refine ⟨_, decoded, result, encodeValidated_header _ _ result,
    decodeModule_production _ _ _ _ _ result fields chain assembled, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [layout] using memory
  · simpa only [layout] using imports
  · simpa only [layout, exportRows] using exports
  · simp [layout, funcs, ← gsEq]
  · intro i g found
    simp only [layout, ← gsEq, List.getElem?_map] at found
    cases pos : rs[i]? with
    | none => simp [pos] at found
    | some r =>
      simp only [pos, Option.map_some, Option.some.injEq] at found
      subst g
      have hr := List.mem_of_getElem? pos
      obtain ⟨_, _, flow, prog⟩ := each r hr
      refine ⟨r.fn, r.prog, r.flow, ?_, prog, flow, rfl, ?_⟩
      · have row := congrArg (fun xs : List Fir.Wasm.Function => xs[i]?) fs
        simpa [List.getElem?_map, pos] using row.symm
      · simp only [funcs, List.getElem?_map, List.getElem?_zipIdx, pos, Option.map_some]
        rfl

/-- Every function is parsed with its declared type index and checked terminal marker.
The adapter's own terminal policy is recorded against the same source program. -/
theorem decodeModule_encodeValidated (source : Fir.Wasm.Module) (adapted : FirTalos.AdaptedModule)
    (valid : Fir.Wasm.validateModule source = .ok ())
    (adapt : FirTalos.adapt source = .ok adapted) (indices : ModuleIndexAgreement source)
    (fits : ModuleInstructionsFit source)
    (bounds : ModuleByteBounds source) (data : source.dataSegments = #[] ∨ source.memory.isSome) :
    ∃ bytes decoded, Fir.Wasm.Emit.encodeValidated source = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header ∧ decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = adapted.wasmModule.imports ∧ decoded.exports = adapted.wasmModule.exports ∧
      decoded.funcs.length = adapted.wasmModule.funcs.length ∧
      ∀ (i : Nat) (g : Wasm.Function), adapted.wasmModule.funcs[i]? = some g →
        ∃ fn prog flow, source.functions[i]? = some fn ∧
          FirTalos.instructions source fn [] fn.body = .ok prog ∧
          encoderFunctionFlow source source.checkIndex fn = .ok flow ∧
          g.body = prog ++ FirTalos.functionTerminal source fn ∧
          decoded.funcs[i]? = some {g with
            typeIdx := some (source.imports.size + i)
            body := prog ++ if flow.fallthrough.isNone then [.unreachable] else []} := by
  obtain ⟨bytes, decoded, encoded, header, decodedOk, _, related⟩ :=
    decodeModule_encodeValidated_layout source adapted valid adapt indices fits bounds data
  exact ⟨bytes, decoded, encoded, header, decodedOk, related⟩

/-- The primary memory declaration determines its initialized bytes and segment state. -/
theorem initialStore_memory_eq_of_memory_eq {m₁ m₂ : Wasm.Module}
    (memory : m₁.memory = m₂.memory) {α : Type} [Inhabited α] :
    (m₁.initialStore : Wasm.Store α).mem = (m₂.initialStore : Wasm.Store α).mem ∧
    (m₁.initialStore : Wasm.Store α).dataSegments =
      (m₂.initialStore : Wasm.Store α).dataSegments := by
  simp only [Wasm.Module.initialStore, memory, and_self]

/-- Decoding the production bytes gives the adapter's primary memory declaration,
including the active data segments, and the same initialized memory and segment state. -/
theorem decodeModule_encodeValidated_memory (source : Fir.Wasm.Module)
    (adapted : FirTalos.AdaptedModule) (valid : Fir.Wasm.validateModule source = .ok ())
    (adapt : FirTalos.adapt source = .ok adapted) (indices : ModuleIndexAgreement source)
    (fits : ModuleInstructionsFit source) (bounds : ModuleByteBounds source)
    (data : source.dataSegments = #[] ∨ source.memory.isSome)
    {bytes : ByteArray} {decoded : Wasm.Module}
    (encoded : Fir.Wasm.Emit.encodeValidated source = .ok bytes)
    (decodedOk : decodeWasmModule bytes = .ok decoded) :
    decoded.memory = adapted.wasmModule.memory ∧
    ∀ {α : Type} [Inhabited α],
      (decoded.initialStore : Wasm.Store α).mem = (adapted.wasmModule.initialStore : Wasm.Store α).mem ∧
      (decoded.initialStore : Wasm.Store α).dataSegments =
        (adapted.wasmModule.initialStore : Wasm.Store α).dataSegments := by
  obtain ⟨expectedBytes, expected, encoded', _, decodedOk', memory, _⟩ :=
    decodeModule_encodeValidated_layout source adapted valid adapt indices fits bounds data
  have bytesEq := Except.ok.inj (encoded'.symm.trans encoded)
  subst expectedBytes
  have decodedEq := Except.ok.inj (decodedOk'.symm.trans decodedOk)
  subst expected
  exact ⟨memory, initialStore_memory_eq_of_memory_eq memory⟩

end Modules

section ActiveDataSegmentRead

/-- A zero-import module whose exported function reads an active data byte. -/
def activeDataSegmentReadSource : Fir.Wasm.Module := {
  imports := #[]
  functions := #[{
    name := `readByte, params := #[], results := #[.uint32], locals := #[]
    body := [.i32Const .uint32 0, .i32Load8U .uint32 0, .ret] }]
  exports := #[`readByte]
  initializers := #[]
  runtimeOperations := #[]
  memory := some { pagesMin := 1 }
  dataSegments := #[{ offset := 0, bytes := #[42] }] }

private def activeDataSegmentReadAdapted : FirTalos.AdaptedModule := {
  wasmModule := {
    funcs := [{ results := [.i32], body := [.const 0, .load8U 0, .ret] }]
    exports := [{ name := "readByte", funcIdx := 0 }]
    memory := some {
      pagesMin := 1
      data := [{ offset := some 0, bytes := [42], offsetType := some .i32 }] } }
  sourceMap := { functionOrigins := #[.definition `readByte] } }

private def activeDataSegmentReadDecoded : Wasm.Module :=
  { activeDataSegmentReadAdapted.wasmModule with
    types := [{ results := [.i32] }]
    funcs := [{
      results := [.i32], typeIdx := some 0
      body := [.const 0, .load8U 0, .ret, .unreachable] }] }

private def activeDataSegmentReadSections : List (UInt8 × Fir.Wasm.Emit.Bytes) :=
  [(1, #[1, 0x60, 0, 1, 0x7f]),
   (3, #[1, 0]),
   (5, #[1, 0, 1]),
   (7, #[1, 8, 0x72, 0x65, 0x61, 0x64, 0x42, 0x79, 0x74, 0x65, 0, 0]),
   (10, #[1, 13, 0, 0x41, 0x80, 0x80, 0x80, 0x80, 0, 0x2d, 0, 0, 0x0f, 0x00, 0x0b]),
   (11, #[1, 0, 0x41, 0x80, 0x80, 0x80, 0x80, 0, 0x0b, 1, 42])]

private def activeDataSegmentReadBytes : ByteArray :=
  ByteArray.mk (Fir.Wasm.Emit.header ++ frameSections activeDataSegmentReadSections)

open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  from Init.Data.ToString.Name

@[local cbv_eval] private theorem activeDataSegmentRead_exportName :
    (`readByte : Lean.Name).toString = "readByte" := by
  have nonempty : 0 < "readByte".utf8ByteSize := by decide
  have first : Lean.isIdFirst ("readByte".front?.getD 'A') = true := by cbv
  have rest : ("readByte".toRawSubstring.drop 1).all Lean.isIdRest = true := by cbv
  have escaped : Lean.Name.escapePart "readByte" false = some "readByte" := by
    simp [Lean.Name.escapePart, Lean.Name.needsNoEscape, nonempty, first, rest]
  simp [Lean.Name.toString, Lean.Name.toStringWithToken, Lean.Name.toStringWithSep,
    Lean.Name.toStringWithSep.maybeEscape, escaped]

@[local cbv_eval] private theorem decodeInstr_load8U (input : List UInt8) :
    decodeInstr 0x2d input = (Wasm.Instruction.load8U <$> readMemArg : Parser _) input := rfl

attribute [local cbv_opaque] decodeName

open private encodeName encodeExport encodeFunctionBody buildEncodeIndex from Fir.Wasm.Emit.Binary

@[local cbv_eval] private theorem encodeName_readByte :
    encodeName "readByte" = #[8, 0x72, 0x65, 0x61, 0x64, 0x42, 0x79, 0x74, 0x65] := by
  cbv

@[local cbv_eval] private theorem decodeName_readByte (rest : List UInt8) :
    decodeName (8 :: 0x72 :: 0x65 :: 0x61 :: 0x64 :: 0x42 :: 0x79 :: 0x74 :: 0x65 :: rest) =
      .ok ("readByte", rest) := by
  have read := readName_production "readByte" (by decide) rest
  rw [encodeName_readByte] at read
  exact read

set_option maxRecDepth 8192 in
private theorem activeDataSegmentRead_encoded :
    Fir.Wasm.Emit.encodeValidated activeDataSegmentReadSource = .ok activeDataSegmentReadBytes := by
  have exports : activeDataSegmentReadSource.exports.toList.mapM
      (encodeExport (buildEncodeIndex activeDataSegmentReadSource)) =
        .ok [#[8, 0x72, 0x65, 0x61, 0x64, 0x42, 0x79, 0x74, 0x65, 0, 0]] := by cbv
  have code : activeDataSegmentReadSource.functions.toList.mapM
      (encodeFunctionBody activeDataSegmentReadSource activeDataSegmentReadSource.checkIndex
        (buildEncodeIndex activeDataSegmentReadSource)) =
        .ok [#[13, 0, 0x41, 0x80, 0x80, 0x80, 0x80, 0, 0x2d, 0, 0, 0x0f, 0x00, 0x0b]] := by cbv
  have sections : emittedSections activeDataSegmentReadSource = .ok activeDataSegmentReadSections := by
    unfold emittedSections emittedChoices
    simp only [exports, code, Bind.bind, Except.bind, Pure.pure, Except.pure]
    cbv
  rw [encodeValidated_sections, sections]
  rfl

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem activeDataSegmentRead_decoded :
    decodeWasmModule activeDataSegmentReadBytes = .ok activeDataSegmentReadDecoded := by
  cbv

set_option maxRecDepth 8192 in
/-- Both paths retain the active segment and the exported `readByte` returns its byte. -/
theorem activeDataSegmentRead_wasmBytes :
    ∃ bytes adapted decoded,
      Fir.Wasm.validateModule activeDataSegmentReadSource = .ok () ∧
      FirTalos.adapt activeDataSegmentReadSource = .ok adapted ∧
      Fir.Wasm.Emit.encodeValidated activeDataSegmentReadSource = .ok bytes ∧
      decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧ adapted.wasmModule.imports = [] ∧
      decoded.findExport "readByte" = some 0 ∧ adapted.wasmModule.findExport "readByte" = some 0 ∧
      decoded.memory = some {
        pagesMin := 1
        data := [{ offset := some 0, bytes := [42], offsetType := some .i32 }] } ∧
      decoded.memory = adapted.wasmModule.memory ∧
      (decoded.initialStore : Wasm.Store Unit).mem = (adapted.wasmModule.initialStore : Wasm.Store Unit).mem ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) adapted.wasmModule 0
        adapted.wasmModule.initialStore [] (fun _ values => values = [.i32 42]) ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) decoded 0
        decoded.initialStore [] (fun _ values => values = [.i32 42]) := by
  refine ⟨activeDataSegmentReadBytes, activeDataSegmentReadAdapted, activeDataSegmentReadDecoded,
    ?_, ?_, activeDataSegmentRead_encoded, activeDataSegmentRead_decoded,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Wasm.TerminatesWith.of_run_eq 4 _ activeDataSegmentReadAdapted.wasmModule.initialStore ?_,
    Wasm.TerminatesWith.of_run_eq 4 _ activeDataSegmentReadDecoded.initialStore ?_⟩
  · cbv
  · cbv
  all_goals
    simp only [Wasm.run.eq_def, activeDataSegmentReadAdapted, activeDataSegmentReadDecoded,
      List.getElem?_nil, List.getElem?_cons_zero, Nat.sub_zero, List.length_nil]
    repeat' (rw [Wasm.exec, Wasm.execOne.eq_def]; dsimp only)
    rw [ite_eq_right]
    · dsimp only
      rw [Wasm.exec, Wasm.execOne.eq_def]
      rfl
    · decide

end ActiveDataSegmentRead

section ReturnSuffix

variable {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}

/-- An explicit return never evaluates its suffix, even after an arbitrary beforeReturn. -/
theorem exec_return_suffix (fuel : Nat) (st : Wasm.Store α) (locals : Wasm.Locals)
    (beforeReturn suffix : Wasm.Program) :
    Wasm.exec fuel m st locals (beforeReturn ++ .ret :: suffix) env =
      Wasm.exec fuel m st locals (beforeReturn ++ [.ret]) env := by
  induction beforeReturn generalizing st locals with
  | nil => cases fuel <;> simp [Wasm.exec, Wasm.execOne.eq_def]
  | cons instruction beforeReturn ih =>
    simp only [List.cons_append, Wasm.exec]
    split <;> first | apply ih | rfl

theorem wp_return_suffix (st : Wasm.Store α) (locals : Wasm.Locals)
    (beforeReturn suffix : Wasm.Program) (post : Wasm.Assertion α) :
    Wasm.wp m (beforeReturn ++ .ret :: suffix) post st locals env ↔
      Wasm.wp m (beforeReturn ++ [.ret]) post st locals env := by
  apply Wasm.wp_of_exec_eq_succ
  intro fuel
  exact exec_return_suffix (env := env) (fuel + 1) st locals beforeReturn suffix

/-- At a defined entry, the body WP can omit all bytes after its explicit return. -/
theorem terminatesWith_of_wp_return_suffix {st : Wasm.Store α} {entry : Nat}
    {f : Wasm.Function} {args : List Wasm.Value} {post : Wasm.Store α → List Wasm.Value → Prop}
    {beforeReturn suffix : Wasm.Program}
    (noImport : m.imports[entry]? = none)
    (found : m.funcs[entry - m.imports.length]? =
      some { f with body := beforeReturn ++ .ret :: suffix })
    (wp : Wasm.wp m (beforeReturn ++ [.ret]) (FirTalos.Correctness.FunctionBodyPost f args post)
      st (f.toLocals (args.take f.numParams).reverse) env) :
    Wasm.TerminatesWith env m entry st args post := by
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at noImport found
  exact (wp_return_suffix st _ beforeReturn suffix _).2 wp

end ReturnSuffix

end FirBlueprint.Targets.BinaryRoundTrip
