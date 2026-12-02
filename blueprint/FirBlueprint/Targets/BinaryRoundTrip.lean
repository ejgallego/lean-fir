import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.Binary
import FirBlueprint.Targets.NatAddResidentLinkedUnconditional
import FirBlueprint.Targets.WasmBinaryDecoder

/-!
Byte-level round trips for bounded LEB128 and section framing. The unsigned
encoder below is a total reference for the canonical encoding. FIR's
production unsigned encoder is a private `partial def`, so its equations
are unavailable to the kernel.
-/

set_option autoImplicit false

namespace FirBlueprint.Targets.BinaryRoundTrip

open WasmBinaryDecoder
open private encodeI32 encodeI64 encodeCore from Fir.Wasm.Emit.Binary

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
The kernel checks the adapter layout. The build-time check below verifies
the production bytes and the decoded layout.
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

open Lean.Elab.Command in
run_cmd do
  let .ok actual := Fir.Wasm.Emit.encodeValidated layoutProbe
    | throwError "layout probe failed production encoding"
  unless actual == layoutProbeBytes do
    throwError "layout probe byte fixture disagrees with production encoding"
  let .ok decoded := decodeWasmModule actual | throwError "layout probe did not decode"
  match bodies decoded with
  | [[.ret, .unreachable]] => pure ()
  | _ => throwError "layout probe did not preserve the emitted terminal"
  unless dataBytes decoded == some [[42]] do
    throwError "layout probe did not preserve the emitted data"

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

end FirBlueprint.Targets.BinaryRoundTrip
