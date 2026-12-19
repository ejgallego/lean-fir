import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.WasmBinaryDecoder

/-! Small kernel equations for decoding individual opcodes. Each binary proof
selects the rules it needs locally, leaving the full opcode matcher opaque. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.WasmDecoderEquations

open WasmBinaryDecoder
open private readMemArg from FirBlueprint.Targets.WasmBinaryDecoder

theorem decodeInstr_br (input : List UInt8) :
    decodeInstr 0x0c input = (Wasm.Instruction.br <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_brIf (input : List UInt8) :
    decodeInstr 0x0d input = (Wasm.Instruction.br_if <$> decodeU32) input := rfl

theorem decodeInstr_call (input : List UInt8) :
    decodeInstr 0x10 input = (Wasm.Instruction.call <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_drop (input : List UInt8) :
    decodeInstr 0x1a input = .ok (.drop, input) := rfl

theorem decodeInstr_localGet (input : List UInt8) :
    decodeInstr 0x20 input = (Wasm.Instruction.localGet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_localSet (input : List UInt8) :
    decodeInstr 0x21 input = (Wasm.Instruction.localSet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_globalGet (input : List UInt8) :
    decodeInstr 0x23 input = (Wasm.Instruction.globalGet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_globalSet (input : List UInt8) :
    decodeInstr 0x24 input = (Wasm.Instruction.globalSet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_load32 (input : List UInt8) :
    decodeInstr 0x28 input = (Wasm.Instruction.load32 <$> readMemArg : WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_load64 (input : List UInt8) :
    decodeInstr 0x29 input = (Wasm.Instruction.load64 <$> readMemArg) input := rfl

theorem decodeInstr_store32 (input : List UInt8) :
    decodeInstr 0x36 input = (Wasm.Instruction.store32 <$> readMemArg : WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_store64 (input : List UInt8) :
    decodeInstr 0x37 input = (Wasm.Instruction.store64 <$> readMemArg) input := rfl

theorem decodeInstr_store8 (input : List UInt8) :
    decodeInstr 0x3a input = (Wasm.Instruction.store8 <$> readMemArg) input := rfl

theorem decodeInstr_store16 (input : List UInt8) :
    decodeInstr 0x3b input = (Wasm.Instruction.store16 <$> readMemArg) input := rfl

theorem decodeInstr_memorySize (input : List UInt8) :
    decodeInstr 0x3f input = ((do expectByte 0; pure Wasm.Instruction.memorySize) :
      WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_memoryGrow (input : List UInt8) :
    decodeInstr 0x40 input = ((do expectByte 0; pure Wasm.Instruction.memoryGrow) :
      WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_constI64 (input : List UInt8) :
    decodeInstr 0x42 input = (Wasm.Instruction.constI64 <$> decodeS64 : WasmBinaryDecoder.Parser _) input := rfl

theorem decodeInstr_eqz (input : List UInt8) :
    decodeInstr 0x45 input = .ok (.eqz, input) := rfl

theorem decodeInstr_eq (input : List UInt8) :
    decodeInstr 0x46 input = .ok (.eq, input) := rfl

theorem decodeInstr_ne (input : List UInt8) :
    decodeInstr 0x47 input = .ok (.ne, input) := rfl

theorem decodeInstr_ltU (input : List UInt8) :
    decodeInstr 0x49 input = .ok (.ltU, input) := rfl

theorem decodeInstr_gtU (input : List UInt8) :
    decodeInstr 0x4b input = .ok (.gtU, input) := rfl

theorem decodeInstr_leU (input : List UInt8) :
    decodeInstr 0x4d input = .ok (.leU, input) := rfl

theorem decodeInstr_geU (input : List UInt8) :
    decodeInstr 0x4f input = .ok (.geU, input) := rfl

theorem decodeInstr_ltUI64 (input : List UInt8) :
    decodeInstr 0x54 input = .ok (.ltUI64, input) := rfl

theorem decodeInstr_add (input : List UInt8) :
    decodeInstr 0x6a input = .ok (.add, input) := rfl

theorem decodeInstr_sub (input : List UInt8) :
    decodeInstr 0x6b input = .ok (.sub, input) := rfl

theorem decodeInstr_mul (input : List UInt8) :
    decodeInstr 0x6c input = .ok (.mul, input) := rfl

theorem decodeInstr_and (input : List UInt8) :
    decodeInstr 0x71 input = .ok (.and, input) := rfl

theorem decodeInstr_or (input : List UInt8) :
    decodeInstr 0x72 input = .ok (.or, input) := rfl

theorem decodeInstr_shl (input : List UInt8) :
    decodeInstr 0x74 input = .ok (.shl, input) := rfl

theorem decodeInstr_shrU (input : List UInt8) :
    decodeInstr 0x76 input = .ok (.shrU, input) := rfl

theorem decodeInstr_orI64 (input : List UInt8) :
    decodeInstr 0x84 input = .ok (.orI64, input) := rfl

theorem decodeInstr_shlI64 (input : List UInt8) :
    decodeInstr 0x86 input = .ok (.shlI64, input) := rfl

theorem decodeInstr_shrUI64 (input : List UInt8) :
    decodeInstr 0x88 input = .ok (.shrUI64, input) := rfl

theorem decodeInstr_f64Add (input : List UInt8) :
    decodeInstr 0xa0 input = .ok (.f64Add, input) := rfl

theorem decodeInstr_f64Mul (input : List UInt8) :
    decodeInstr 0xa2 input = .ok (.f64Mul, input) := rfl

theorem decodeInstr_wrapI64 (input : List UInt8) :
    decodeInstr 0xa7 input = .ok (.wrapI64, input) := rfl

theorem decodeInstr_extendUI32 (input : List UInt8) :
    decodeInstr 0xad input = .ok (.extendUI32, input) := rfl

theorem decodeInstr_i64ReinterpretF64 (input : List UInt8) :
    decodeInstr 0xbd input = .ok (.i64ReinterpretF64, input) := rfl

theorem decodeInstr_f64ReinterpretI64 (input : List UInt8) :
    decodeInstr 0xbf input = .ok (.f64ReinterpretI64, input) := rfl

end FirBlueprint.Targets.WasmDecoderEquations
