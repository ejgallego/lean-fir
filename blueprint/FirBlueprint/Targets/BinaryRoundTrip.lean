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

private def extractEncodedHeader (encoded : Except Fir.Wasm.Emit.EncodeError ByteArray) :
    Except Fir.Wasm.Emit.EncodeError ByteArray :=
  encoded.map (fun bytes => bytes.extract 0 8)

private theorem extractEncodedHeader_if (condition : Prop) [Decidable condition]
    (yes no : Except Fir.Wasm.Emit.EncodeError ByteArray) :
    extractEncodedHeader (if condition then yes else no) =
      if condition then extractEncodedHeader yes else extractEncodedHeader no := by
  split <;> rfl

private theorem extractEncodedHeader_ok (bytes : ByteArray) :
    extractEncodedHeader (.ok bytes) = .ok (bytes.extract 0 8) := rfl

private theorem extractHeader_self :
    (ByteArray.mk Fir.Wasm.Emit.header).extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header := by
  simpa only [Array.append_empty] using extractHeader #[]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Every successful production encoding starts with the version-1 magic and header. -/
theorem encodeValidated_header (source : Fir.Wasm.Module) (bytes : ByteArray)
    (encoded : Fir.Wasm.Emit.encodeValidated source = .ok bytes) :
    bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] := by
  simp only [Fir.Wasm.Emit.encodeValidated, encodeCore, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Pure.pure, Except.bind, Except.pure] at encoded
  split at encoded
  · contradiction
  split at encoded
  · contradiction
  cases h : source.memory <;> simp only [h] at encoded
  all_goals
    have extracted := congrArg extractEncodedHeader encoded
    simp only [extractEncodedHeader_if, extractEncodedHeader_ok, Array.append_assoc,
      extractHeader, extractHeader_self, ite_self] at extracted
    exact (Except.ok.inj extracted).symm

/-!
The encoder adds an unreachable instruction after this explicit return.
The adapter leaves just the return, and also omits the active data segment.
The kernel checks the adapter layout, production bytes and decoded layout.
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
      .ok ([[.ret]], some []) := by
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

end FunctionBodies

section Modules

open private buildEncodeIndex encodeSection encodeSignature encodeVector encodeImport encodeExport
  encodeMemoryExport encodeMemory encodeGlobal encodeDataSegment encodeFunctionBody zeroGlobal
  from Fir.Wasm.Emit.Binary
open private Sections Sections.mk parseSection readSections assemble
  from FirBlueprint.Targets.WasmBinaryDecoder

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

end Modules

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
