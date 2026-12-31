module

public import Interpreter.Wasm.Syntax

/-!
A total decoder for the WebAssembly core binary format. It preserves the
declarations needed by Talos, including the type section and active segments.
It checks binary framing and syntax. Static WebAssembly validation is a
separate operation.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.WasmBinaryDecoder

open Wasm

abbrev Parser (α : Type) := StateT (List UInt8) (Except String) α

def readByte : Parser UInt8
  | [] => .error "unexpected end of input"
  | byte :: rest => .ok (byte, rest)

def expectByte (expected : UInt8) : Parser Unit := do
  let byte ← readByte
  unless byte == expected do
    throw s!"expected byte {expected}, found {byte}"

def readBytes (count : Nat) : Parser (List UInt8) := fun input =>
  let (payload, rest) := input.splitAt count
  if payload.length == count then .ok (payload, rest)
  else .error "truncated byte sequence"

/--
Read a width-bounded LEB128 integer as a bit pattern. The unused bits of
the terminating group must agree with the signed or unsigned extension.
-/
def decodeLEB (signed : Bool) (width : Nat) : Parser Nat
  | [] => .error "truncated LEB128 integer"
  | byte :: rest =>
    let group := byte.toNat
    if group ≥ 128 then
      if width > 7 then
        match decodeLEB signed (width - 7) rest with
        | .ok (upper, tail) => .ok (group - 128 + 128 * upper, tail)
        | .error message => .error message
      else .error "LEB128 integer exceeds its byte limit"
    else if signed && group ≥ 64 then
      if 128 - group ≤ 2 ^ (width - 1) then
        .ok (2 ^ width - (128 - group), rest)
      else .error "invalid negative LEB128 terminal byte"
    else if group < 2 ^ (width - if signed then 1 else 0) then
      .ok (group, rest)
    else .error "invalid nonnegative LEB128 terminal byte"
termination_by width

def decodeU32 : Parser Nat := decodeLEB false 32

def decodeS32 : Parser UInt32 := UInt32.ofNat <$> decodeLEB true 32

def decodeS64 : Parser UInt64 := UInt64.ofNat <$> decodeLEB true 64

def decodeName : Parser String := do
  let bytes ← readBytes (← decodeU32)
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some name => return name
  | none => throw "invalid UTF-8 name"

private def readVectorItems {α : Type} (readItem : Parser α) :
    Nat → List α → Parser (List α)
  | 0, items => pure items.reverse
  | count + 1, items => do
    let item ← readItem
    readVectorItems readItem count (item :: items)

@[no_expose] def readVector {α : Type} (readItem : Parser α) : Parser (List α) := do
  readVectorItems readItem (← decodeU32) []

/-- A sized payload gets its own byte stream and must consume it completely. -/
def decodeSection : Parser (UInt8 × List UInt8) := do
  let id ← readByte
  return (id, ← readBytes (← decodeU32))

private def readExact {α : Type} (parser : Parser α) (input : List UInt8) :
    Except String α := do
  let (value, rest) ← parser input
  if rest.isEmpty then return value
  else throw "bytes left over in a sized payload"

private def decodeValueType : UInt8 → Except String ValueType
  | 0x7f => .ok .i32
  | 0x7e => .ok .i64
  | 0x7d => .ok .f32
  | 0x7c => .ok .f64
  | _ => .error "invalid numeric value type"

private def readValueType : Parser ValueType := do
  liftM (decodeValueType (← readByte))

private def readBlockResults : Parser (List ValueType) := do
  let kind ← readByte
  if kind == 0x40 then return []
  return [← liftM (decodeValueType kind)]

private def readLittleEndian (count : Nat) : Parser Nat := do
  let bytes ← readBytes count
  return bytes.foldr (fun byte word => byte.toNat + 256 * word) 0

private def readMemArg : Parser UInt32 := do
  let _alignment ← decodeU32
  return UInt32.ofNat (← decodeU32)

private def decodeSaturatingConversion : Nat → Parser Instruction
  | 0 => pure .i32TruncSatF32S
  | 1 => pure .i32TruncSatF32U
  | 2 => pure .i32TruncSatF64S
  | 3 => pure .i32TruncSatF64U
  | 4 => pure .i64TruncSatF32S
  | 5 => pure .i64TruncSatF32U
  | 6 => pure .i64TruncSatF64S
  | 7 => pure .i64TruncSatF64U
  | _ => throw "unknown saturating conversion"

/-- Decode a non-structured instruction after reading its opcode. -/
@[no_expose] def decodeInstr : UInt8 → Parser Instruction
  | 0x00 => pure .unreachable
  | 0x01 => pure .nop
  | 0x0c => .br <$> decodeU32
  | 0x0d => .br_if <$> decodeU32
  | 0x0e => do return .brTable (← readVector decodeU32) (← decodeU32)
  | 0x0f => pure .ret
  | 0x10 => .call <$> decodeU32
  | 0x11 => do
    let typeIndex ← decodeU32
    expectByte 0
    return .callIndirect typeIndex 0
  | 0x1a => pure .drop
  | 0x1b => pure (.select none)
  | 0x20 => .localGet <$> decodeU32
  | 0x21 => .localSet <$> decodeU32
  | 0x22 => .localTee <$> decodeU32
  | 0x23 => .globalGet <$> decodeU32
  | 0x24 => .globalSet <$> decodeU32
  | 0x28 => .load32 <$> readMemArg
  | 0x29 => .load64 <$> readMemArg
  | 0x2a => .f32Load <$> readMemArg
  | 0x2b => .f64Load <$> readMemArg
  | 0x2c => .load8S <$> readMemArg
  | 0x2d => .load8U <$> readMemArg
  | 0x2e => .load16S <$> readMemArg
  | 0x2f => .load16U <$> readMemArg
  | 0x30 => .load8SI64 <$> readMemArg
  | 0x31 => .load8UI64 <$> readMemArg
  | 0x32 => .load16SI64 <$> readMemArg
  | 0x33 => .load16UI64 <$> readMemArg
  | 0x34 => .load32SI64 <$> readMemArg
  | 0x35 => .load32UI64 <$> readMemArg
  | 0x36 => .store32 <$> readMemArg
  | 0x37 => .store64 <$> readMemArg
  | 0x38 => .f32Store <$> readMemArg
  | 0x39 => .f64Store <$> readMemArg
  | 0x3a => .store8 <$> readMemArg
  | 0x3b => .store16 <$> readMemArg
  | 0x3c => .store8I64 <$> readMemArg
  | 0x3d => .store16I64 <$> readMemArg
  | 0x3e => .store32I64 <$> readMemArg
  | 0x3f => do
    expectByte 0
    return .memorySize
  | 0x40 => do
    expectByte 0
    return .memoryGrow
  | 0x41 => .const <$> decodeS32
  | 0x42 => .constI64 <$> decodeS64
  | 0x43 => do return .f32Const (UInt32.ofNat (← readLittleEndian 4))
  | 0x44 => do return .f64Const (UInt64.ofNat (← readLittleEndian 8))
  | 0x45 => pure .eqz
  | 0x46 => pure .eq
  | 0x47 => pure .ne
  | 0x48 => pure .ltS
  | 0x49 => pure .ltU
  | 0x4a => pure .gtS
  | 0x4b => pure .gtU
  | 0x4c => pure .leS
  | 0x4d => pure .leU
  | 0x4e => pure .geS
  | 0x4f => pure .geU
  | 0x50 => pure .eqzI64
  | 0x51 => pure .eqI64
  | 0x52 => pure .neI64
  | 0x53 => pure .ltSI64
  | 0x54 => pure .ltUI64
  | 0x55 => pure .gtSI64
  | 0x56 => pure .gtUI64
  | 0x57 => pure .leSI64
  | 0x58 => pure .leUI64
  | 0x59 => pure .geSI64
  | 0x5a => pure .geUI64
  | 0x5b => pure .f32Eq
  | 0x5c => pure .f32Ne
  | 0x5d => pure .f32Lt
  | 0x5e => pure .f32Gt
  | 0x5f => pure .f32Le
  | 0x60 => pure .f32Ge
  | 0x61 => pure .f64Eq
  | 0x62 => pure .f64Ne
  | 0x63 => pure .f64Lt
  | 0x64 => pure .f64Gt
  | 0x65 => pure .f64Le
  | 0x66 => pure .f64Ge
  | 0x67 => pure .clz
  | 0x68 => pure .ctz
  | 0x69 => pure .popcnt
  | 0x6a => pure .add
  | 0x6b => pure .sub
  | 0x6c => pure .mul
  | 0x6d => pure .divS
  | 0x6e => pure .divU
  | 0x6f => pure .remS
  | 0x70 => pure .remU
  | 0x71 => pure .and
  | 0x72 => pure .or
  | 0x73 => pure .xor
  | 0x74 => pure .shl
  | 0x75 => pure .shrS
  | 0x76 => pure .shrU
  | 0x77 => pure .rotl
  | 0x78 => pure .rotr
  | 0x79 => pure .clzI64
  | 0x7a => pure .ctzI64
  | 0x7b => pure .popcntI64
  | 0x7c => pure .addI64
  | 0x7d => pure .subI64
  | 0x7e => pure .mulI64
  | 0x7f => pure .divSI64
  | 0x80 => pure .divUI64
  | 0x81 => pure .remSI64
  | 0x82 => pure .remUI64
  | 0x83 => pure .andI64
  | 0x84 => pure .orI64
  | 0x85 => pure .xorI64
  | 0x86 => pure .shlI64
  | 0x87 => pure .shrSI64
  | 0x88 => pure .shrUI64
  | 0x89 => pure .rotlI64
  | 0x8a => pure .rotrI64
  | 0x8b => pure .f32Abs
  | 0x8c => pure .f32Neg
  | 0x8d => pure .f32Ceil
  | 0x8e => pure .f32Floor
  | 0x8f => pure .f32Trunc
  | 0x90 => pure .f32Nearest
  | 0x91 => pure .f32Sqrt
  | 0x92 => pure .f32Add
  | 0x93 => pure .f32Sub
  | 0x94 => pure .f32Mul
  | 0x95 => pure .f32Div
  | 0x96 => pure .f32Min
  | 0x97 => pure .f32Max
  | 0x98 => pure .f32Copysign
  | 0x99 => pure .f64Abs
  | 0x9a => pure .f64Neg
  | 0x9b => pure .f64Ceil
  | 0x9c => pure .f64Floor
  | 0x9d => pure .f64Trunc
  | 0x9e => pure .f64Nearest
  | 0x9f => pure .f64Sqrt
  | 0xa0 => pure .f64Add
  | 0xa1 => pure .f64Sub
  | 0xa2 => pure .f64Mul
  | 0xa3 => pure .f64Div
  | 0xa4 => pure .f64Min
  | 0xa5 => pure .f64Max
  | 0xa6 => pure .f64Copysign
  | 0xa7 => pure .wrapI64
  | 0xac => pure .extendSI32
  | 0xad => pure .extendUI32
  | 0xc0 => pure .extend8S
  | 0xc1 => pure .extend16S
  | 0xc2 => pure .extend8SI64
  | 0xc3 => pure .extend16SI64
  | 0xc4 => pure .extend32SI64
  | 0xb2 => pure .f32ConvertI32S
  | 0xb3 => pure .f32ConvertI32U
  | 0xb4 => pure .f32ConvertI64S
  | 0xb5 => pure .f32ConvertI64U
  | 0xb7 => pure .f64ConvertI32S
  | 0xb8 => pure .f64ConvertI32U
  | 0xb9 => pure .f64ConvertI64S
  | 0xba => pure .f64ConvertI64U
  | 0xa8 => pure .i32TruncF32S
  | 0xa9 => pure .i32TruncF32U
  | 0xaa => pure .i32TruncF64S
  | 0xab => pure .i32TruncF64U
  | 0xae => pure .i64TruncF32S
  | 0xaf => pure .i64TruncF32U
  | 0xb0 => pure .i64TruncF64S
  | 0xb1 => pure .i64TruncF64U
  | 0xb6 => pure .f32DemoteF64
  | 0xbb => pure .f64PromoteF32
  | 0xbc => pure .i32ReinterpretF32
  | 0xbd => pure .i64ReinterpretF64
  | 0xbe => pure .f32ReinterpretI32
  | 0xbf => pure .f64ReinterpretI64
  | 0xfc => do decodeSaturatingConversion (← decodeU32)
  | opcode => throw s!"unknown instruction opcode {opcode}"

private inductive Delimiter where
  | endBlock
  | elseBranch

/--
The fuel bounds the number of opcodes on a recursive path. Each invocation
consumes an opcode before any recursive calls, so the byte count is a bound
even when an instruction has nested expressions and a continuation.
-/
private def readInstructions :
    Nat → Bool → Parser (Program × Delimiter)
  | 0, _ => throw "missing expression terminator"
  | fuel + 1, allowElse => do
    match ← readByte with
    | 0x0b => return ([], .endBlock)
    | 0x05 =>
      if allowElse then return ([], .elseBranch)
      else throw "unexpected else opcode"
    | opcode =>
      let instruction ←
        match opcode with
        | 0x02 | 0x03 => do
          let results ← readBlockResults
          let (body, _) ← readInstructions fuel false
          pure (if opcode == 0x02 then .block 0 results.length body [] results
            else .loop 0 results.length body [] results)
        | 0x04 => do
          let results ← readBlockResults
          let (thenBody, delimiter) ← readInstructions fuel true
          let elseBody ← match delimiter with
            | .endBlock => pure []
            | .elseBranch => Prod.fst <$> readInstructions fuel false
          pure (.iff 0 results.length thenBody elseBody [] results)
        | _ => decodeInstr opcode
      let (rest, delimiter) ← readInstructions fuel allowElse
      return (instruction :: rest, delimiter)

/-- Decode instructions through the expression's terminating `end`. -/
@[no_expose] def decodeExpr : Parser Program := fun input =>
  (readInstructions input.length false input).map fun ((body, _), rest) => (body, rest)

private def readType : Parser FuncType := do
  expectByte 0x60
  return { params := ← readVector readValueType, results := ← readVector readValueType }

private def readLimits : Parser (Nat × Option Nat) := do
  match ← readByte with
  | 0 => return (← decodeU32, none)
  | 1 => return (← decodeU32, some (← decodeU32))
  | _ => throw "invalid limits tag"

private def readTable : Parser TableDecl := do
  expectByte 0x70
  let (min, max) ← readLimits
  return { min, max }

private def readMemory : Parser MemDecl := do
  let (min, max) ← readLimits
  return { pagesMin := UInt32.ofNat min, pagesMax := max.map UInt32.ofNat }

private def readGlobalType : Parser (ValueType × Bool) := do
  let valueType ← readValueType
  match ← readByte with
  | 0 => return (valueType, false)
  | 1 => return (valueType, true)
  | _ => throw "invalid global mutability"

private def typeAt (types : List FuncType) (index : Nat) : Parser FuncType :=
  match types[index]? with
  | some signature => pure signature
  | none => throw "unknown function type index"

inductive Import where
  | func (decl : ImportDecl)
  | table (name : String × String) (decl : TableDecl)
  | memory (name : String × String) (decl : MemDecl)
  | global (name : String × String) (decl : GlobalDecl)

private def readImport (types : List FuncType) : Parser Import := do
  let origin ← decodeName
  let name ← decodeName
  match ← readByte with
  | 0 =>
    let signature ← typeAt types (← decodeU32)
    return .func { module := origin, name, params := signature.params, results := signature.results }
  | 1 => return .table (origin, name) (← readTable)
  | 2 => return .memory (origin, name) (← readMemory)
  | 3 =>
    let (type, isMut) ← readGlobalType
    return .global (origin, name) { init := type.zero, declaredType := some type, isMut }
  | _ => throw "invalid import kind"

private def readGlobal : Parser GlobalDecl := do
  let (type, isMut) ← readGlobalType
  let sourceInit ← decodeExpr
  let (init, initExpr) ← match sourceInit with
    | [.const value] => pure (.i32 value, [])
    | [.constI64 value] => pure (.i64 value, [])
    | [.f32Const bits] => pure (.f32 bits, [])
    | [.f64Const bits] => pure (.f64 bits, [])
    | [.globalGet _] => pure (type.zero, sourceInit)
    | _ => throw "invalid core global initializer"
  return { init, declaredType := some type, isMut, sourceInit := some sourceInit, initExpr }

private def readExport : Parser (UInt8 × String × Nat) := do
  let name ← decodeName
  let kind ← readByte
  if kind > 3 then throw "invalid export kind"
  return (kind, name, ← decodeU32)

private def readOffset : Parser (UInt32 × Program) := do
  let expr ← decodeExpr
  match expr with
  | [.const offset] => return (offset, [])
  | [.globalGet _] => return (0, expr)
  | _ => throw "invalid core segment offset"

private def readElement : Parser ElementSegment := do
  let index ← decodeU32
  let (offset, expr) ← readOffset
  let functions ← readVector decodeU32
  return {
    tableIdx := some index, offset := some offset.toNat
    offsetType := if expr.isEmpty then some .i32 else none
    offsetExprPresent := !expr.isEmpty, offsetExpr := expr
    funcs := functions.map some }

private def readData : Parser DataSegment := do
  let index ← decodeU32
  let (offset, expr) ← readOffset
  let bytes ← readBytes (← decodeU32)
  return {
    offset := some offset, bytes, memIdx := index
    offsetType := if expr.isEmpty then some .i32 else none
    offsetExprPresent := !expr.isEmpty, offsetExpr := expr }

@[no_expose] def readCode : Parser (List ValueType × Program) := do
  let bytes ← readBytes (← decodeU32)
  liftM <| readExact (input := bytes) do
    let groups ← readVector do
      let count ← decodeU32
      return (count, ← readValueType)
    let count := groups.foldl (fun size group => size + group.1) 0
    if count ≥ 2 ^ 32 then throw "local count exceeds u32"
    let locals := groups.flatMap fun (size, type) => List.replicate size type
    return (locals, ← decodeExpr)

structure Sections where
  types : List FuncType := []
  imports : List Import := []
  signatures : List Nat := []
  tables : List TableDecl := []
  memories : List MemDecl := []
  globals : List GlobalDecl := []
  exports : List (UInt8 × String × Nat) := []
  start : Option Nat := none
  elements : List ElementSegment := []
  code : List (List ValueType × Program) := []
  data : List DataSegment := []

private def parseSection (sections : Sections) (id : UInt8) (bytes : List UInt8) :
    Except String Sections := do
  match id with
  | 0 =>
    -- The custom section name is part of the core grammar. Its payload is opaque.
    let _ ← decodeName bytes
    return sections
  | 1 => return { sections with types := ← readExact (readVector readType) bytes }
  | 2 =>
    return { sections with imports := ← readExact (readVector (readImport sections.types)) bytes }
  | 3 => return { sections with signatures := ← readExact (readVector decodeU32) bytes }
  | 4 => return { sections with tables := ← readExact (readVector readTable) bytes }
  | 5 => return { sections with memories := ← readExact (readVector readMemory) bytes }
  | 6 => return { sections with globals := ← readExact (readVector readGlobal) bytes }
  | 7 => return { sections with exports := ← readExact (readVector readExport) bytes }
  | 8 => return { sections with start := some (← readExact decodeU32 bytes) }
  | 9 => return { sections with elements := ← readExact (readVector readElement) bytes }
  | 10 => return { sections with code := ← readExact (readVector readCode) bytes }
  | 11 => return { sections with data := ← readExact (readVector readData) bytes }
  | _ => throw s!"unknown section {id}"

private def readSections : Nat → UInt8 → Sections → List UInt8 → Except String Sections
  | _, _, sections, [] => .ok sections
  | 0, _, _, _ => .error "section count exceeds input size"
  | fuel + 1, previous, sections, bytes => do
    let ((id, payload), rest) ← decodeSection bytes
    if id != 0 && id ≤ previous then throw "duplicate or out-of-order section"
    let sections ← parseSection sections id payload
    readSections fuel (max previous id) sections rest

def assemble (sections : Sections) : Except String Module := do
  if sections.signatures.length != sections.code.length then
    throw "function and code sections disagree on function count"
  let funcs : List Function ← (sections.signatures.zip sections.code).mapM fun (index, locals, body) => do
    let some signature := sections.types[index]? | throw "unknown function type index"
    return {
      params := signature.params, locals, results := signature.results
      body, typeIdx := some index }
  let (importedTables, tableDecls) := (sections.imports.filterMap fun
    | .table name decl => some (name, decl)
    | _ => none).unzip
  let (importedMemories, memoryDecls) := (sections.imports.filterMap fun
    | .memory name decl => some (name, decl)
    | _ => none).unzip
  let (importedGlobals, globalDecls) := (sections.imports.filterMap fun
    | .global name decl => some (name, decl)
    | _ => none).unzip
  let memories := memoryDecls ++ sections.memories
  if memories.isEmpty && !sections.data.isEmpty then
    throw "data section requires a memory"
  let memory := memories.head?.map fun decl => { decl with data := sections.data }
  return {
    funcs
    imports := sections.imports.filterMap fun | .func decl => some decl | _ => none
    exports := sections.exports.filterMap fun (kind, name, index) =>
      if kind == 0 then some { name, funcIdx := index } else none
    tableExports := sections.exports.filterMap fun (kind, name, index) =>
      if kind == 1 then some (name, index) else none
    memoryExports := sections.exports.filterMap fun (kind, name, index) =>
      if kind == 2 then some (name, index) else none
    globalExports := sections.exports.filterMap fun (kind, name, index) =>
      if kind == 3 then some (name, index) else none
    importedTables, importedMemories, importedGlobals
    types := sections.types
    tables := tableDecls ++ sections.tables
    memory
    extraMemories := memories.drop 1
    globals := globalDecls ++ sections.globals
    startFunc := sections.start
    elements := sections.elements }

/-- Parse a version-1 WebAssembly module, including FIR's numeric extensions. -/
@[no_expose] def decodeWasmModule (bytes : ByteArray) : Except String Module :=
  match bytes.data.toList with
  | 0x00 :: 0x61 :: 0x73 :: 0x6d :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest => do
    assemble (← readSections rest.length 0 {} rest)
  | _ => .error "invalid WebAssembly magic or version"

end FirTalos.Binary.WasmBinaryDecoder
