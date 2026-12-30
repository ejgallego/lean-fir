module

public import Fir.LeanIR.Runtime.External
public import Fir.LeanIR.Runtime.Heap
public import Fir.LeanIR.Phase
public import Lean.Parser
public meta import Lean.Parser

/-!
# Executable LCNF operations on the reference runtime
-/

@[expose] public section

namespace Fir.LeanIR.Impure

open Lean
open Lean.Compiler

def bind (env : Env) (fvarId : FVarId) (value : Value) : Env :=
  (fvarId, value) :: env

def bindParams (params : Array (LCNF.Param .impure)) (args : Array Value) :
    Except RuntimeFault Env :=
  if params.size == args.size then
    .ok <| (params.toList.zip args.toList).foldl
      (fun env pair => bind env pair.fst.fvarId pair.snd) []
  else
    .error (.arityMismatch params.size args.size)

def evalArg (env : Env) : LCNF.Arg .impure → Except RuntimeFault Value
  | .erased => .ok .erased
  | .fvar fvarId =>
      match lookup env fvarId with
      | some value => .ok value
      | none => .error (.unknownVar fvarId)
  | .type _ h => nomatch h

def evalArgs (env : Env) (args : Array (LCNF.Arg .impure)) :
    Except RuntimeFault (Array Value) :=
  args.mapM (evalArg env)

/-- Largest tagged payload on wasm32 (`LEAN_MAX_SMALL_NAT`). It is the `bits32`
limit of `Fir.LeanIR.WordSize.maxTaggedPayload`. -/
def maxTaggedPayload : Nat := 2147483647

def ScalarValue.rawBits : ScalarValue → UInt64
  | .uint8 value => UInt64.ofNat value.toNat
  | .uint16 value => UInt64.ofNat value.toNat
  | .uint32 value => UInt64.ofNat value.toNat
  | .uint64 value => value
  | .float32Bits bits => UInt64.ofNat bits.toNat
  | .float64Bits bits => bits

/--
The physical scalar payload as a `UInt64`.

Kept as the established interface for concrete-runtime consumers; unlike the
old integer-only domain, float cases return their raw IEEE bits.
-/
def ScalarValue.toUInt64 (value : ScalarValue) : UInt64 :=
  value.rawBits

def literal (runtime : RuntimeState) : LCNF.LitValue → RuntimeState × Value
  | .nat value =>
      if value ≤ maxTaggedPayload then
        (runtime, .object (.tagged (UInt64.ofNat value)))
      else
        let (runtime, reference) := alloc runtime (.natural value)
        (runtime, .object reference)
  | .str value =>
      let (runtime, reference) := alloc runtime (.string value)
      (runtime, .object reference)
  | .uint8 value => (runtime, .scalar (.uint8 value))
  | .uint16 value => (runtime, .scalar (.uint16 value))
  | .uint32 value => (runtime, .scalar (.uint32 value))
  | .uint64 value => (runtime, .scalar (.uint64 value))
  | .usize value => (runtime, .usize value)

def allocCtor (runtime : RuntimeState) (info : LCNF.CtorInfo) (args : Array Value) :
    Except RuntimeFault (RuntimeState × Value) := do
  if args.size != info.size then
    throw (.malformed s!"constructor {info.name} expected {info.size} object fields, got {args.size}")
  if info.size == 0 && info.usize == 0 && info.ssize == 0 then
    return (runtime, .object (.tagged (UInt64.ofNat info.cidx)))
  let object : ConstructorObject := {
    tag := info.cidx
    objectFields := args
    usizeFields := Array.replicate info.usize 0
    scalarFields := [] }
  let (runtime, reference) := alloc runtime (.ctor object)
  return (runtime, .object reference)

def getConstructor (runtime : RuntimeState) (value : Value) :
    Except RuntimeFault (Location × HeapCell × ConstructorObject) := do
  let .object (.heap location) := value | throw .expectedConstructor
  let cell ← getLiveCell runtime location
  let .ctor object := cell.object | throw .expectedConstructor
  return (location, cell, object)

def getTag (runtime : RuntimeState) (value : Value) : Except RuntimeFault Nat :=
  match value with
  | .object (.tagged payload) => .ok payload.toNat
  | .object (.heap location) => do
      let cell ← getLiveCell runtime location
      let .ctor object := cell.object | throw .expectedConstructor
      return object.tag
  | .scalar value => .ok value.toUInt64.toNat
  | .usize value => .ok value.toNat
  | _ => .error .expectedConstructor

def getObjectField (runtime : RuntimeState) (value : Value) (index : Nat) :
    Except RuntimeFault Value := do
  let (_, _, object) ← getConstructor runtime value
  match object.objectFields[index]? with
  | some field => return field
  | none => throw (.objectFieldOutOfBounds index object.objectFields.size)

/-- Read one type-local entry from the semantic `USize` field array.

This is a representation-level helper. Final impure LCNF carries an absolute
fixed-slot coordinate; instruction interpreters should use `getUSizeSlot`. -/
def getUSizeField (runtime : RuntimeState) (value : Value) (index : Nat) :
    Except RuntimeFault Value := do
  let (_, _, object) ← getConstructor runtime value
  match object.usizeFields[index]? with
  | some field => return .usize field
  | none => throw (.usizeFieldOutOfBounds index object.usizeFields.size)

/-- Translate Lean final-LCNF's absolute fixed-slot coordinate to FIR's
type-local `usizeFields` representation. Object fields occupy the fixed-slot
prefix; packed scalars follow the `USize` interval. -/
def getUSizeSlot (runtime : RuntimeState) (value : Value) (slot : Nat) :
    Except RuntimeFault Value := do
  let (_, _, object) ← getConstructor runtime value
  let start := object.objectFields.size
  if start ≤ slot then
    let index := slot - start
    match object.usizeFields[index]? with
    | some field => return .usize field
    | none => throw (.usizeFieldOutOfBounds slot (start + object.usizeFields.size))
  else
    throw (.usizeFieldOutOfBounds slot (start + object.usizeFields.size))

def getScalarField (runtime : RuntimeState) (value : Value) (width offset : Nat) :
    Except RuntimeFault Value := do
  let (_, _, object) ← getConstructor runtime value
  match object.scalarFields.find? fun field => field.width == width && field.offset == offset with
  | some field => return .scalar field.value
  | none => throw (.scalarFieldMissing width offset)

def modifyConstructor (runtime : RuntimeState) (value : Value)
    (modify : ConstructorObject → Except RuntimeFault ConstructorObject) :
    Except RuntimeFault RuntimeState := do
  let (location, cell, object) ← getConstructor runtime value
  let object ← modify object
  setCell runtime location { cell with object := .ctor object }

def setObjectField (runtime : RuntimeState) (value : Value) (index : Nat) (field : Value) :
    Except RuntimeFault RuntimeState :=
  modifyConstructor runtime value fun object =>
    if h : index < object.objectFields.size then
      .ok { object with objectFields := object.objectFields.set index field }
    else
      .error (.objectFieldOutOfBounds index object.objectFields.size)

/-- Write one type-local entry in the semantic `USize` field array.

This is a representation-level helper. Final impure LCNF carries an absolute
fixed-slot coordinate; instruction interpreters should use `setUSizeSlot`. -/
def setUSizeField (runtime : RuntimeState) (value : Value) (index : Nat) (field : Value) :
    Except RuntimeFault RuntimeState := do
  let .usize field := field | throw .expectedUSize
  modifyConstructor runtime value fun object =>
    if h : index < object.usizeFields.size then
      .ok { object with usizeFields := object.usizeFields.set index field }
    else
      .error (.usizeFieldOutOfBounds index object.usizeFields.size)

/-- Write a `USize` field addressed by Lean final-LCNF's absolute fixed-slot
coordinate. -/
def setUSizeSlot (runtime : RuntimeState) (value : Value) (slot : Nat) (field : Value) :
    Except RuntimeFault RuntimeState := do
  let .usize field := field | throw .expectedUSize
  modifyConstructor runtime value fun object =>
    let start := object.objectFields.size
    if start ≤ slot then
      let index := slot - start
      if h : index < object.usizeFields.size then
        .ok { object with usizeFields := object.usizeFields.set index field }
      else
        .error (.usizeFieldOutOfBounds slot (start + object.usizeFields.size))
    else
      .error (.usizeFieldOutOfBounds slot (start + object.usizeFields.size))

def setScalarField (runtime : RuntimeState) (value : Value) (width offset : Nat) (field : Value) :
    Except RuntimeFault RuntimeState := do
  let .scalar field := field | throw .expectedScalar
  modifyConstructor runtime value fun object =>
    let entry : ScalarField := { width, offset, value := field }
    let fields := entry :: object.scalarFields.filter fun old =>
      old.width != width || old.offset != offset
    .ok { object with scalarFields := fields }

def setTag (runtime : RuntimeState) (value : Value) (tag : Nat) : Except RuntimeFault RuntimeState :=
  modifyConstructor runtime value fun object => .ok { object with tag }

open LCNF.ImpureType.Lean.Expr (isScalar isObj) in
/-- Compare a canonical impure type with a canonical scalar type by name.
The structural patterns require an empty universe list. All other pairs
use Lean's `Expr.eqv`. -/
@[inline] def beqScalarType (type expected : Expr) : Bool :=
  if isScalar expected && (isScalar type || isObj type || (type matches LCNF.ImpureType.erased)) then
    type.constName == expected.constName
  else
    type.eqv expected

open Lean.Parser in
meta def impureTypeTerm : Parser :=
  termParser 51 >> checkStackTop (fun term =>
    match term.getId.getPrefix with
    | `LCNF.ImpureType | `Compiler.LCNF.ImpureType | `Lean.Compiler.LCNF.ImpureType => true
    | _ => false) "expected a qualified impure type"

-- Keep unfolded runtime guards and existing proofs in the `Impure` scope
-- on the same comparison for the named scalar constants. Comparisons between
-- two named impure types use Lean's expression equality.
scoped macro:50 (name := impureScalarTypeBeq) (priority := high)
    type:term:50 " == " rhs:impureTypeTerm : term => do
  let expected : Term := ⟨rhs.raw⟩
  let original := `(BEq.beq $type $expected)
  if type.raw.isIdent then
    if let [(name, [])] ← Macro.resolveGlobalName type.raw.getId then
      if name.getPrefix == `Lean.Compiler.LCNF.ImpureType then
        return ← original
  match ← Macro.resolveGlobalName expected.raw.getId with
  | [(name, [])] =>
      match name with
      | ``LCNF.ImpureType.uint8 | ``LCNF.ImpureType.uint16 | ``LCNF.ImpureType.uint32
      | ``LCNF.ImpureType.uint64 | ``LCNF.ImpureType.usize | ``LCNF.ImpureType.float32
      | ``LCNF.ImpureType.float => `(beqScalarType $type $expected)
      | _ => original
  | _ => original

def scalarFromType (type : Expr) (payload : UInt64) : Except RuntimeFault Value :=
  if beqScalarType type LCNF.ImpureType.uint8 then
    .ok (.scalar (.uint8 payload.toUInt8))
  else if beqScalarType type LCNF.ImpureType.uint16 then
    .ok (.scalar (.uint16 payload.toUInt16))
  else if beqScalarType type LCNF.ImpureType.uint32 then
    .ok (.scalar (.uint32 payload.toUInt32))
  else if beqScalarType type LCNF.ImpureType.uint64 then
    .ok (.scalar (.uint64 payload))
  else if beqScalarType type LCNF.ImpureType.usize then
    .ok (.usize payload)
  else
    .error (.malformed "unbox has an unknown scalar result type")

/--
Whether final-LCNF `box` may use Lean's tagged immediate representation.

Float32, Float, UInt32, UInt64, and USize boxes are always heap objects on
wasm32: their type-specific upstream boxing primitives allocate constructors,
and compiler-generated boxed wrappers may release them with unchecked
`dec[ref]`. A `UInt8` or `UInt16` always fits a tagged payload.
-/
def boxUsesTaggedRepresentation (type : Expr) (payload : UInt64) : Bool :=
  !(beqScalarType type LCNF.ImpureType.float32 || beqScalarType type LCNF.ImpureType.float ||
      beqScalarType type LCNF.ImpureType.uint32 || beqScalarType type LCNF.ImpureType.uint64 || beqScalarType type LCNF.ImpureType.usize) &&
    decide (payload.toNat ≤ maxTaggedPayload)

def box (runtime : RuntimeState) (type : Expr) (value : Value) :
    Except RuntimeFault (RuntimeState × Value) := do
  let payload ←
    match value with
    | .scalar scalar => .ok scalar.toUInt64
    | .usize value => .ok value
    | _ => .error .expectedScalar
  if boxUsesTaggedRepresentation type payload then
    return (runtime, .object (.tagged payload))
  let (runtime, reference) := alloc runtime (.boxed type value)
  return (runtime, .object reference)

def unbox (runtime : RuntimeState) (type : Expr) (value : Value) : Except RuntimeFault Value :=
  match value with
  | .object (.tagged payload) =>
      if beqScalarType type LCNF.ImpureType.uint32 || beqScalarType type LCNF.ImpureType.uint64 ||
          beqScalarType type LCNF.ImpureType.usize then
        .error .expectedScalar
      else
        scalarFromType type payload
  | .object (.heap location) => do
      let cell ← getLiveCell runtime location
      let .boxed _ value := cell.object | throw .expectedScalar
      return value
  | _ => .error .expectedObject

def isShared (runtime : RuntimeState) (value : Value) : Except RuntimeFault Value :=
  match value with
  | .object (.tagged _) => .ok (.scalar (.uint8 1))
  | .object (.heap location) => do
      let cell ← getLiveCell runtime location
      let shared := cell.persistent || cell.rc != 1
      return .scalar (.uint8 (if shared then 1 else 0))
  | _ => .error .expectedObject

/-- Release one constructor ownership slot while executing reset.

Erased is the canonical non-owning object-field sentinel, so clearing such a
slot performs no reference-count transition. Other values retain the checked
decrement behavior, including faults for invalid scalar and reuse-token slots.
-/
def releaseResetField (runtime : RuntimeState) (value : Value) :
    Except RuntimeFault RuntimeState :=
  match value with
  | .erased => .ok runtime
  | _ => decValueOnce runtime value true

def reset (runtime : RuntimeState) (count : Nat) (value : Value) :
    Except RuntimeFault (RuntimeState × Value) :=
  match value with
  | .object (.tagged _) => .ok (runtime, .reuseToken none)
  | .object (.heap location) => do
      let cell ← getLiveCell runtime location
      if cell.persistent || cell.rc != 1 then
        let runtime ← decLocation runtime location
        return (runtime, .reuseToken none)
      let .ctor object := cell.object | throw .expectedConstructor
      if count > object.objectFields.size then
        throw (.objectFieldOutOfBounds count object.objectFields.size)
      let released := object.objectFields.extract 0 count
      let cleared := object.objectFields.mapIdx fun index field =>
        if index < count then .object (.tagged 0) else field
      let runtime ← setCell runtime location { cell with object := .ctor { object with objectFields := cleared } }
      let runtime ← released.foldlM (init := runtime) fun runtime field =>
        releaseResetField runtime field
      return (runtime, .reuseToken (some location))
  | _ => .error .expectedObject

def reuse (runtime : RuntimeState) (token : Value) (info : LCNF.CtorInfo)
    (updateHeader : Bool) (args : Array Value) : Except RuntimeFault (RuntimeState × Value) := do
  let .reuseToken location? := token | throw .expectedReuseToken
  match location? with
  | none => allocCtor runtime info args
  | some location =>
      if args.size != info.size then
        throw (.malformed s!"reuse for {info.name} expected {info.size} object fields, got {args.size}")
      let cell ← getLiveCell runtime location
      let .ctor old := cell.object | throw .expectedConstructor
      let tag := if updateHeader then info.cidx else old.tag
      let object : ConstructorObject := {
        tag
        objectFields := args
        usizeFields := Array.replicate info.usize 0
        scalarFields := [] }
      let runtime ← setCell runtime location { cell with object := .ctor object }
      return (runtime, .object (.heap location))

def rejectExternals : ExternalImpl where
  call request _ := .error (.externalFailure request.name "no external implementation installed")

end Fir.LeanIR.Impure
