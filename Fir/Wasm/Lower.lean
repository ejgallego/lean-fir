module

public import Fir.Wasm.ABI
import Fir.LeanIR.CoreBodies

@[expose] public section

namespace Fir.Wasm

open Lean
open Lean.Compiler

inductive CallTarget where
  | declaration (name : Name)
  | runtime (operation : RuntimeOp)
  deriving Inhabited, BEq, Hashable

inductive Instruction where
  | i32Const (kind : AbiKind) (value : UInt32)
  | i64Const (kind : AbiKind) (value : UInt64)
  /-- A bit-exact IEEE-754 binary32 constant. -/
  | f32Const (bits : UInt32)
  /-- A bit-exact IEEE-754 binary64 constant. -/
  | f64Const (bits : UInt64)
  | localGet (fvarId : FVarId)
  /-- Read a `tobject` local under a proved `isShared(value) == 0` heap refinement. -/
  | localGetObject (fvarId : FVarId)
  | localSet (fvarId : FVarId)
  | globalGet (index : Nat) (kind : AbiKind)
  | globalSet (index : Nat) (kind : AbiKind)
  | call (target : CallTarget)
  /-- Complete core wasm32 integer comparison surface. -/
  | i32Eqz
  | i32Eq
  | i32Ne
  | i32LtS
  | i32LtU
  | i32GtS
  | i32GtU
  | i32LeS
  | i32LeU
  | i32GeS
  | i32GeU
  /-- Complete core wasm32 integer arithmetic and bit-operation surface. -/
  | i32Clz
  | i32Ctz
  | i32Popcnt
  | i32Add
  | i32Sub
  | i32Mul
  | i32DivS
  | i32DivU
  | i32RemS
  | i32RemU
  | i32And
  | i32Or
  | i32Xor
  | i32Shl
  | i32ShrU
  | i32ShrS
  | i32Rotl
  | i32Rotr
  /-- Complete core wasm64 integer comparison surface. -/
  | i64Eqz
  | i64Eq
  | i64Ne
  | i64LtS
  | i64LtU
  | i64GtS
  | i64GtU
  | i64LeS
  | i64LeU
  | i64GeS
  | i64GeU
  /-- Complete core wasm64 integer arithmetic and bit-operation surface. -/
  | i64Clz
  | i64Ctz
  | i64Popcnt
  | i64Add
  | i64Sub
  | i64Mul
  | i64DivS
  | i64DivU
  | i64RemS
  | i64RemU
  | i64And
  | i64Or
  | i64Xor
  | i64Shl
  | i64ShrU
  | i64ShrS
  | i64Rotl
  | i64Rotr
  /-- Complete IEEE-754 binary32 scalar surface. -/
  | f32Eq
  | f32Ne
  | f32Lt
  | f32Gt
  | f32Le
  | f32Ge
  | f32Abs
  | f32Neg
  | f32Ceil
  | f32Floor
  | f32Trunc
  | f32Nearest
  | f32Sqrt
  | f32Add
  | f32Sub
  | f32Mul
  | f32Div
  | f32Min
  | f32Max
  | f32Copysign
  /-- Complete IEEE-754 binary64 scalar surface. -/
  | f64Eq
  | f64Ne
  | f64Lt
  | f64Gt
  | f64Le
  | f64Ge
  | f64Abs
  | f64Neg
  | f64Ceil
  | f64Floor
  | f64Trunc
  | f64Nearest
  | f64Sqrt
  | f64Add
  | f64Sub
  | f64Mul
  | f64Div
  | f64Min
  | f64Max
  | f64Copysign
  /-- Load from the module-owned memory at `address + offset`. -/
  | i32Load (result : AbiKind) (offset : UInt32)
  | i32Load8S (result : AbiKind) (offset : UInt32)
  /-- Zero-extend one byte from module-owned memory at `address + offset`. -/
  | i32Load8U (result : AbiKind) (offset : UInt32)
  | i32Load16S (result : AbiKind) (offset : UInt32)
  /-- Zero-extend two bytes from module-owned memory at `address + offset`. -/
  | i32Load16U (result : AbiKind) (offset : UInt32)
  | i64Load (result : AbiKind) (offset : UInt32)
  | i64Load8S (result : AbiKind) (offset : UInt32)
  | i64Load8U (result : AbiKind) (offset : UInt32)
  | i64Load16S (result : AbiKind) (offset : UInt32)
  | i64Load16U (result : AbiKind) (offset : UInt32)
  | i64Load32S (result : AbiKind) (offset : UInt32)
  | i64Load32U (result : AbiKind) (offset : UInt32)
  | f32Load (offset : UInt32)
  | f64Load (offset : UInt32)
  /-- Store a typed physical lane into module-owned memory. -/
  | i32Store8 (value : AbiKind) (offset : UInt32)
  | i32Store16 (value : AbiKind) (offset : UInt32)
  | i32Store (value : AbiKind) (offset : UInt32)
  | i64Store8 (value : AbiKind) (offset : UInt32)
  | i64Store16 (value : AbiKind) (offset : UInt32)
  | i64Store32 (value : AbiKind) (offset : UInt32)
  | i64Store (value : AbiKind) (offset : UInt32)
  | f32Store (offset : UInt32)
  | f64Store (offset : UInt32)
  /-- Query or grow the module-owned wasm32 memory in 64-KiB pages. -/
  | memorySize
  | memoryGrow
  /-- Retag the low 32 bits of an i64 physical lane. -/
  | i32WrapI64 (result : AbiKind)
  /-- Sign-extend an i32 physical lane to i64. -/
  | i64ExtendI32S (result : AbiKind)
  /-- Zero-extend an i32 physical lane to i64. -/
  | i64ExtendI32U (result : AbiKind)
  /-- Sign-extend narrow integer lanes in place. -/
  | i32Extend8S (result : AbiKind)
  | i32Extend16S (result : AbiKind)
  | i64Extend8S (result : AbiKind)
  | i64Extend16S (result : AbiKind)
  | i64Extend32S (result : AbiKind)
  /-- Convert integer lanes to IEEE-754 binary32 or binary64. -/
  | f32ConvertI32S
  | f32ConvertI32U
  | f32ConvertI64S
  | f32ConvertI64U
  | f64ConvertI32S
  | f64ConvertI32U
  | f64ConvertI64S
  | f64ConvertI64U
  /-- Trapping float-to-integer conversions. -/
  | i32TruncF32S (result : AbiKind)
  | i32TruncF32U (result : AbiKind)
  | i32TruncF64S (result : AbiKind)
  | i32TruncF64U (result : AbiKind)
  | i64TruncF32S (result : AbiKind)
  | i64TruncF32U (result : AbiKind)
  | i64TruncF64S (result : AbiKind)
  | i64TruncF64U (result : AbiKind)
  /-- Non-trapping saturating float-to-integer conversions. -/
  | i32TruncSatF32S (result : AbiKind)
  | i32TruncSatF32U (result : AbiKind)
  | i32TruncSatF64S (result : AbiKind)
  | i32TruncSatF64U (result : AbiKind)
  | i64TruncSatF32S (result : AbiKind)
  | i64TruncSatF32U (result : AbiKind)
  | i64TruncSatF64S (result : AbiKind)
  | i64TruncSatF64U (result : AbiKind)
  /-- Convert between IEEE-754 widths. -/
  | f32DemoteF64
  | f64PromoteF32
  /-- Preserve the exact 32-bit payload while retagging an `f32` lane as `i32`. -/
  | i32ReinterpretF32 (result : AbiKind)
  /-- Preserve the exact 64-bit payload while retagging an `f64` lane as `i64`. -/
  | i64ReinterpretF64 (result : AbiKind)
  /-- Preserve the exact 32-bit payload while retagging an `i32` lane as `f32`. -/
  | f32ReinterpretI32 (result : AbiKind)
  /-- Preserve the exact 64-bit payload while retagging an `i64` lane as `f64`. -/
  | f64ReinterpretI64 (result : AbiKind)
  | block (label : FVarId) (body : List Instruction)
  /-- Structured repetition; branching to `label` starts the next iteration. -/
  | loop (label : FVarId) (body : List Instruction)
  | ifElse (thenBody elseBody : List Instruction)
  | br (label : FVarId)
  | ret
  | unreachable
  deriving Inhabited

/-- Equality of instructions without nested code. Instructions without operands
are equal when their constructors are. `Fir.Wasm.InstructionLaws` proves that this is equality. -/
def Instruction.sameLeaf : Instruction → Instruction → Bool
  | .i32Const x y, .i32Const x' y' => x == x' && y == y'
  | .i64Const x y, .i64Const x' y' => x == x' && y == y'
  | .f32Const x, .f32Const x' => x == x'
  | .f64Const x, .f64Const x' => x == x'
  | .localGet x, .localGet x' => x == x'
  | .localGetObject x, .localGetObject x' => x == x'
  | .localSet x, .localSet x' => x == x'
  | .globalGet x y, .globalGet x' y' => x == x' && y == y'
  | .globalSet x y, .globalSet x' y' => x == x' && y == y'
  | .call x, .call x' => x == x'
  | .i32Load x y, .i32Load x' y' => x == x' && y == y'
  | .i32Load8S x y, .i32Load8S x' y' => x == x' && y == y'
  | .i32Load8U x y, .i32Load8U x' y' => x == x' && y == y'
  | .i32Load16S x y, .i32Load16S x' y' => x == x' && y == y'
  | .i32Load16U x y, .i32Load16U x' y' => x == x' && y == y'
  | .i64Load x y, .i64Load x' y' => x == x' && y == y'
  | .i64Load8S x y, .i64Load8S x' y' => x == x' && y == y'
  | .i64Load8U x y, .i64Load8U x' y' => x == x' && y == y'
  | .i64Load16S x y, .i64Load16S x' y' => x == x' && y == y'
  | .i64Load16U x y, .i64Load16U x' y' => x == x' && y == y'
  | .i64Load32S x y, .i64Load32S x' y' => x == x' && y == y'
  | .i64Load32U x y, .i64Load32U x' y' => x == x' && y == y'
  | .f32Load x, .f32Load x' => x == x'
  | .f64Load x, .f64Load x' => x == x'
  | .i32Store8 x y, .i32Store8 x' y' => x == x' && y == y'
  | .i32Store16 x y, .i32Store16 x' y' => x == x' && y == y'
  | .i32Store x y, .i32Store x' y' => x == x' && y == y'
  | .i64Store8 x y, .i64Store8 x' y' => x == x' && y == y'
  | .i64Store16 x y, .i64Store16 x' y' => x == x' && y == y'
  | .i64Store32 x y, .i64Store32 x' y' => x == x' && y == y'
  | .i64Store x y, .i64Store x' y' => x == x' && y == y'
  | .f32Store x, .f32Store x' => x == x'
  | .f64Store x, .f64Store x' => x == x'
  | .i32WrapI64 x, .i32WrapI64 x' => x == x'
  | .i64ExtendI32S x, .i64ExtendI32S x' => x == x'
  | .i64ExtendI32U x, .i64ExtendI32U x' => x == x'
  | .i32Extend8S x, .i32Extend8S x' => x == x'
  | .i32Extend16S x, .i32Extend16S x' => x == x'
  | .i64Extend8S x, .i64Extend8S x' => x == x'
  | .i64Extend16S x, .i64Extend16S x' => x == x'
  | .i64Extend32S x, .i64Extend32S x' => x == x'
  | .i32TruncF32S x, .i32TruncF32S x' => x == x'
  | .i32TruncF32U x, .i32TruncF32U x' => x == x'
  | .i32TruncF64S x, .i32TruncF64S x' => x == x'
  | .i32TruncF64U x, .i32TruncF64U x' => x == x'
  | .i64TruncF32S x, .i64TruncF32S x' => x == x'
  | .i64TruncF32U x, .i64TruncF32U x' => x == x'
  | .i64TruncF64S x, .i64TruncF64S x' => x == x'
  | .i64TruncF64U x, .i64TruncF64U x' => x == x'
  | .i32TruncSatF32S x, .i32TruncSatF32S x' => x == x'
  | .i32TruncSatF32U x, .i32TruncSatF32U x' => x == x'
  | .i32TruncSatF64S x, .i32TruncSatF64S x' => x == x'
  | .i32TruncSatF64U x, .i32TruncSatF64U x' => x == x'
  | .i64TruncSatF32S x, .i64TruncSatF32S x' => x == x'
  | .i64TruncSatF32U x, .i64TruncSatF32U x' => x == x'
  | .i64TruncSatF64S x, .i64TruncSatF64S x' => x == x'
  | .i64TruncSatF64U x, .i64TruncSatF64U x' => x == x'
  | .i32ReinterpretF32 x, .i32ReinterpretF32 x' => x == x'
  | .i64ReinterpretF64 x, .i64ReinterpretF64 x' => x == x'
  | .f32ReinterpretI32 x, .f32ReinterpretI32 x' => x == x'
  | .f64ReinterpretI64 x, .f64ReinterpretI64 x' => x == x'
  | .br x, .br x' => x == x'
  | .block _ _, _ | .loop _ _, _ | .ifElse _ _, _ => false
  | x, y => x.ctorIdx == y.ctorIdx

mutual
/-- Equality of instructions. The derived one is a `partial` function, about which
nothing can be proved, because the type is nested. -/
def Instruction.same : Instruction → Instruction → Bool
  | .block x y, .block x' y' => x == x' && sameCode y y'
  | .loop x y, .loop x' y' => x == x' && sameCode y y'
  | .ifElse x y, .ifElse x' y' => sameCode x x' && sameCode y y'
  | x, y => x.sameLeaf y

def Instruction.sameCode : List Instruction → List Instruction → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.same y && sameCode xs ys
  | _, _ => false
end

instance : BEq Instruction := ⟨Instruction.same⟩

structure Function where
  name : Name
  params : Array (FVarId × AbiKind)
  results : Array AbiKind
  locals : Array (FVarId × AbiKind)
  body : List Instruction
  deriving Inhabited, BEq

structure MemoryDecl where
  pagesMin : UInt32
  pagesMax : Option UInt32 := none
  exportName : Option String := none
  deriving Inhabited, BEq

/--
One active data segment copied into the module-owned wasm32 memory during
instantiation. FIR deliberately starts with constant offsets: resident-runtime
images need deterministic bytes, not a second initializer expression language.
-/
structure DataSegment where
  offset : UInt32
  bytes : Array UInt8
  deriving Inhabited, BEq

inductive GlobalInit where
  | i32 (value : UInt32)
  | i64 (value : UInt64)
  | f32 (bits : UInt32)
  | f64 (bits : UInt64)
  deriving Inhabited, BEq, Repr

def GlobalInit.valueType : GlobalInit → ValueType
  | .i32 _ => .i32
  | .i64 _ => .i64
  | .f32 _ => .f32
  | .f64 _ => .f64

/--
An initialized mutable Wasm global owned by resident runtime code. These
globals are appended after the lazy-cache flag/value pairs, preserving every
existing cache index while giving resident helpers stable private state.
-/
structure GlobalDecl where
  kind : AbiKind
  init : GlobalInit
  deriving Inhabited, BEq, Repr

structure Module where
  imports : Array Import
  functions : Array Function
  exports : Array Name
  initializers : Array Name
  runtimeOperations : Array RuntimeOp
  /--
  Stable target-ID table for concrete closure headers. Unlike runtime imports,
  this metadata survives resident-runtime internalization.
  -/
  closureDispatch : Array Name := #[]
  /--
  Stable descriptor-ID table for concrete closure capture layouts. This
  survives removal of every `partialApply` runtime import.
  -/
  closureDescriptors : Array (Array AbiKind) := #[]
  /-- Optional module-owned wasm32 memory. Existing semantic-host modules omit it. -/
  memory : Option MemoryDecl := none
  /-- Ordered active segments initialized in the module-owned memory. -/
  dataSegments : Array DataSegment := #[]
  /-- Resident-runtime globals, physically appended after lazy-cache globals. -/
  globals : Array GlobalDecl := #[]
  deriving Inhabited, BEq

inductive CompileError where
  | abi (error : AbiError)
  | unknownVariable (fvarId : FVarId)
  | unknownDeclaration (name : Name)
  | unknownJoinPoint (fvarId : FVarId)
  | arityMismatch (expected actual : Nat)
  | malformed (message : String)
  deriving Inhabited, BEq, Repr

abbrev LocalKinds := List (FVarId × AbiKind)
abbrev JoinPoints := List (FVarId × LCNF.FunDecl .impure)

structure Context where
  program : Fir.LeanIR.ImpureProgram
  localKinds : LocalKinds
  joins : JoinPoints := []
  cachedDeclarations : Array Name := #[]
  /--
  Optional finite declaration set for closure application dispatch. `none` keeps
  the generic all-declaration path required when a host may supply an opaque
  Lean closure; `some candidates` is valid only at a separately checked closed
  heap-closure boundary.
  -/
  closureCandidates? : Option (Array (LCNF.Decl .impure)) := none

def addUniqueName (names : Array Name) (name : Name) : Array Name :=
  if names.contains name then names else names.push name

private theorem cachedCallsCaseAlts_sizeOf_lt (cases : LCNF.Cases .impure) :
    sizeOf cases.alts < sizeOf (LCNF.Code.cases cases) := by
  rcases cases with ⟨typeName, resultType, discr, alts⟩
  simp only [Fir.LeanIR.CoreBodies.cases_alts_mk]
  simp_wf
  omega

private theorem cachedCallsFunValue_sizeOf_lt
    (declaration : LCNF.FunDecl .impure) (continuation : LCNF.Code .impure) :
    sizeOf declaration.value < sizeOf (LCNF.Code.jp declaration continuation) := by
  cases declaration
  simp_wf
  simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]
  omega

mutual

def collectCachedCallsCode (names : Array Name) :
    LCNF.Code .impure → Array Name
  | .let decl continuation =>
      let names :=
        match decl.value with
        | .fap name args => if args.isEmpty then addUniqueName names name else names
        | _ => names
      collectCachedCallsCode names continuation
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      collectCachedCallsCode (collectCachedCallsCode names decl.value) continuation
  | .cases cases => cases.alts.attach.foldl (fun acc alt => collectCachedCallsAlt acc alt.val) names
  | .oset _ _ _ continuation
  | .uset _ _ _ continuation
  | .sset _ _ _ _ _ continuation
  | .setTag _ _ continuation
  | .inc _ _ _ _ continuation
  | .dec _ _ _ _ _ continuation
  | .del _ continuation => collectCachedCallsCode names continuation
  | .jmp .. | .return .. | .unreach .. => names

termination_by code => sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | apply cachedCallsFunValue_sizeOf_lt
    | exact Nat.lt_trans (Array.sizeOf_lt_of_mem alt.property)
        (cachedCallsCaseAlts_sizeOf_lt cases)

def collectCachedCallsAlt (names : Array Name) :
    LCNF.Alt .impure → Array Name
  | .ctorAlt _ code | .default code => collectCachedCallsCode names code
  | .alt _ _ _ h => nomatch h

termination_by alt => sizeOf alt
decreasing_by all_goals simp_wf <;> omega

end

/-- A terminal return discovers no additional cache names. -/
theorem collectCachedCallsCode_return (names : Array Name) (returned : FVarId) :
    collectCachedCallsCode names (.return returned) = names := by
  simp only [collectCachedCallsCode]

/-- A named call with any arguments does not add a lazy-cache initializer. -/
theorem collectCachedCallsCode_nonemptyFap (names : Array Name)
    (decl : LCNF.LetDecl .impure) (continuation : LCNF.Code .impure)
    (name : Name) (args : Array (LCNF.Arg .impure))
    (value : decl.value = .fap name args) (nonempty : args.isEmpty = false) :
    collectCachedCallsCode names (.let decl continuation) =
      collectCachedCallsCode names continuation := by
  simp only [collectCachedCallsCode, value, nonempty, Bool.false_eq_true, ↓reduceIte]

def cachedDeclarationNames (program : Fir.LeanIR.ImpureProgram) : Array Name :=
  program.decls.foldl (init := #[]) fun names decl =>
    match decl.value with
    | .code code => collectCachedCallsCode names code
    | .extern _ => names

def insertLocal (locals : LocalKinds) (fvarId : FVarId) (kind : AbiKind) : LocalKinds :=
  (fvarId, kind) :: locals.filter fun entry => entry.fst.name != fvarId.name

def findLocalKind? : LocalKinds → FVarId → Option AbiKind
  | [], _ => none
  | (candidate, kind) :: rest, fvarId =>
      if candidate.name == fvarId.name then some kind else findLocalKind? rest fvarId

/-- The two source representations for which final-impure constructor cases are lowered. -/
inductive CaseDiscriminatorMode where
  | objectTag
  | scalarUInt8
  deriving Inhabited, BEq, DecidableEq, Repr

/-- Select direct scalar comparison only for the compiler's `UInt8` case lane.
All other kinds retain the historical object-tag lowering; `WasmSupported`
separately rejects kinds outside the two accepted modes. -/
def caseDiscriminatorMode (context : Context) (discr : FVarId) :
    CaseDiscriminatorMode :=
  if findLocalKind? context.localKinds discr == some .uint8 then
    .scalarUInt8
  else
    .objectTag

def caseConstructorTagFits : CaseDiscriminatorMode → LCNF.CtorInfo → Bool
  | .objectTag => constructorTagFitsUInt64
  | .scalarUInt8 => constructorTagFitsUInt8

def caseTagTest (mode : CaseDiscriminatorMode) (discr : FVarId)
    (info : LCNF.CtorInfo) : List Instruction :=
  match mode with
  | .objectTag =>
      [.localGet discr,
        .call (.runtime .getTag),
        .i64Const .uint64 (UInt64.ofNat info.cidx)]
  | .scalarUInt8 =>
      [.localGet discr,
        .i32Const .uint8 (UInt32.ofNat info.cidx)]

def caseTagEq : CaseDiscriminatorMode → Instruction
  | .objectTag => .i64Eq
  | .scalarUInt8 => .i32Eq

def findJoinPoint? : JoinPoints → FVarId → Option (LCNF.FunDecl .impure)
  | [], _ => none
  | (candidate, decl) :: rest, fvarId =>
      if candidate.name == fvarId.name then some decl else findJoinPoint? rest fvarId

def checkedAbiKind? (type : Expr) : Except CompileError (Option AbiKind) :=
  match abiKind? type with
  | .ok kind? => pure kind?
  | .error error => throw (.abi error)

def checkedAbiKind (type : Expr) : Except CompileError AbiKind :=
  match abiKind type with
  | .ok kind => pure kind
  | .error error => throw (.abi error)

def sameFVar (left right : FVarId) : Bool :=
  left.name == right.name

def argReferencesFVar (target : FVarId) : LCNF.Arg .impure → Bool
  | .erased => false
  | .fvar fvarId => sameFVar target fvarId
  | .type _ h => nomatch h

def argsReferenceFVar (target : FVarId) (args : Array (LCNF.Arg .impure)) : Bool :=
  args.any (argReferencesFVar target)

def letValueReferencesFVar (target : FVarId) : LCNF.LetValue .impure → Bool
  | .lit _ | .erased => false
  | .proj _ _ _ h | .const _ _ _ h => nomatch h
  | .fvar fvarId args => sameFVar target fvarId || argsReferenceFVar target args
  | .ctor _ args | .fap _ args | .pap _ args => argsReferenceFVar target args
  | .oproj _ fvarId | .uproj _ fvarId | .sproj _ _ fvarId
  | .reset _ fvarId | .box _ fvarId | .unbox fvarId | .isShared fvarId =>
      sameFVar target fvarId
  | .reuse fvarId _ _ args =>
      sameFVar target fvarId || argsReferenceFVar target args

/-- Raw source parameter types whose physical Wasm argument lane is erased.
`void` contributes no semantic value, while source `erased` carries the
canonical erased sentinel. Other canonical ABI types retain their lanes. -/
def erasedParameterSinkType (type : Expr) : Bool :=
  match type with
  | LCNF.ImpureType.erased | LCNF.ImpureType.void => true
  | LCNF.ImpureType.object | LCNF.ImpureType.tagged | LCNF.ImpureType.tobject
  | LCNF.ImpureType.uint8 | LCNF.ImpureType.uint16 | LCNF.ImpureType.uint32
  | LCNF.ImpureType.uint64 | LCNF.ImpureType.usize
  | LCNF.ImpureType.float | LCNF.ImpureType.float32 => false
  | _ => type == LCNF.ImpureType.erased || type == LCNF.ImpureType.void

/-- Compiler-selected object carriers which may be refined to an erased
physical lane after structural use checking. `tagged` is included only for
Lean's explicit-boxing wrappers; this is not a global tagged/erased ABI rule. -/
def erasedParameterCarrierType (type : Expr) : Bool :=
  match type with
  | LCNF.ImpureType.tobject | LCNF.ImpureType.tagged => true
  | LCNF.ImpureType.object | LCNF.ImpureType.erased | LCNF.ImpureType.void
  | LCNF.ImpureType.uint8 | LCNF.ImpureType.uint16 | LCNF.ImpureType.uint32
  | LCNF.ImpureType.uint64 | LCNF.ImpureType.usize
  | LCNF.ImpureType.float | LCNF.ImpureType.float32 => false
  | _ => type == LCNF.ImpureType.tobject || type == LCNF.ImpureType.tagged

theorem erasedParameterSinkType_tobject :
    erasedParameterSinkType LCNF.ImpureType.tobject = false := rfl

theorem erasedParameterSinkType_uint8 :
    erasedParameterSinkType LCNF.ImpureType.uint8 = false := rfl

theorem erasedParameterSinkType_uint16 :
    erasedParameterSinkType LCNF.ImpureType.uint16 = false := rfl

theorem erasedParameterSinkType_uint32 :
    erasedParameterSinkType LCNF.ImpureType.uint32 = false := rfl

theorem erasedParameterSinkType_uint64 :
    erasedParameterSinkType LCNF.ImpureType.uint64 = false := rfl

theorem erasedParameterSinkType_usize :
    erasedParameterSinkType LCNF.ImpureType.usize = false := rfl

theorem erasedParameterSinkType_float :
    erasedParameterSinkType LCNF.ImpureType.float = false := rfl

theorem erasedParameterSinkType_float32 :
    erasedParameterSinkType LCNF.ImpureType.float32 = false := rfl

theorem erasedParameterCarrierType_tobject :
    erasedParameterCarrierType LCNF.ImpureType.tobject = true := rfl

theorem erasedParameterCarrierType_uint8 :
    erasedParameterCarrierType LCNF.ImpureType.uint8 = false := rfl

theorem erasedParameterCarrierType_uint16 :
    erasedParameterCarrierType LCNF.ImpureType.uint16 = false := rfl

theorem erasedParameterCarrierType_uint32 :
    erasedParameterCarrierType LCNF.ImpureType.uint32 = false := rfl

theorem erasedParameterCarrierType_uint64 :
    erasedParameterCarrierType LCNF.ImpureType.uint64 = false := rfl

theorem erasedParameterCarrierType_usize :
    erasedParameterCarrierType LCNF.ImpureType.usize = false := rfl

theorem erasedParameterCarrierType_float :
    erasedParameterCarrierType LCNF.ImpureType.float = false := rfl

theorem erasedParameterCarrierType_float32 :
    erasedParameterCarrierType LCNF.ImpureType.float32 = false := rfl

/-- One argument position either does not mention the tracked parameter or
forwards it exactly to a raw physical-erased parameter. This is the base case
consumed by the transitive declaration/parameter query below. -/
def argUsesOnlyAtErasedParameter (tracked : FVarId)
    (param : LCNF.Param .impure) (arg : LCNF.Arg .impure) : Bool :=
  match arg with
  | .erased => true
  | .fvar fvarId =>
      !sameFVar tracked fvarId || erasedParameterSinkType param.type
  | .type _ h => nomatch h

/-- A finite upper bound for simple declaration/parameter forwarding paths.
Every recursive edge consumes one unit, so malformed cycles cannot make the
classifier diverge or manufacture erased admission. -/
private def erasedParameterTraversalFuel
    (program : Fir.LeanIR.ImpureProgram) : Nat :=
  program.decls.foldl (init := 1) fun fuel decl => fuel + decl.params.size

private def erasedParameterNodeVisited (decl : LCNF.Decl .impure)
    (param : LCNF.Param .impure) (visited : List (Name × Name)) : Bool :=
  visited.any fun node =>
    node.fst == decl.name && node.snd == param.fvarId.name

/-
One conservative query is shared by the universal use condition and the
existential physical-erased-sink condition. A raw `erased` or `void` target is
the base case; a `tobject` or `tagged` carrier is admitted only by recursively
classifying that exact declaration/parameter node. Unknown declarations,
arity mismatches, exhausted fuel, revisited nodes, and external carrier
parameters all fail closed.
-/
private theorem erasedLetValue_size (decl : LCNF.LetDecl .impure) :
    sizeOf decl.value < sizeOf decl := by cases decl; simp +arith

private theorem erasedFunValue_size (decl : LCNF.FunDecl .impure) :
    sizeOf decl.value < sizeOf decl := by cases decl; simp +arith [Fir.LeanIR.CoreBodies.funDecl_value_mk]

private theorem erasedCasesAlts_size (cases : LCNF.Cases .impure) :
    sizeOf cases.alts < sizeOf cases := by cases cases; simp +arith [Fir.LeanIR.CoreBodies.cases_alts_mk]

mutual

private def erasedOnlyParameterAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (decl : LCNF.Decl .impure)
    (param : LCNF.Param .impure) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
      erasedParameterCarrierType param.type &&
        !erasedParameterNodeVisited decl param visited &&
        match decl.value with
        | .code code =>
            let visited := (decl.name, param.fvarId.name) :: visited
            fvarUsesOnlyAtErasedParametersAux program fuel visited param.fvarId code &&
              fvarForwardedToErasedParameterAux program fuel visited param.fvarId code
        | .extern _ => false
termination_by (fuel, 0, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]

private def parameterAcceptsErasedForwardingAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (decl : LCNF.Decl .impure)
    (param : LCNF.Param .impure) : Bool :=
  if erasedParameterSinkType param.type then
    true
  else if erasedParameterCarrierType param.type then
    erasedOnlyParameterAux program fuel visited decl param
  else
    false
termination_by (fuel, 0, 1)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]

private def argUsesOnlyAtErasedParameterAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (target : LCNF.Decl .impure)
    (tracked : FVarId) (param : LCNF.Param .impure) (arg : LCNF.Arg .impure) : Bool :=
  match arg with
  | .erased => true
  | .fvar fvarId =>
      !sameFVar tracked fvarId ||
        parameterAcceptsErasedForwardingAux program fuel visited target param
  | .type _ h => nomatch h
termination_by (fuel, sizeOf arg, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]

private def namedArgsUseOnlyAtErasedParametersAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked : FVarId) (name : Name)
    (args : Array (LCNF.Arg .impure)) : Bool :=
  if !argsReferenceFVar tracked args then
    true
  else
    match program.findDecl? name with
    | some target =>
        args.size <= target.params.size &&
          ((target.params.extract 0 args.size).zip args |>.attach.all fun pair =>
            argUsesOnlyAtErasedParameterAux program fuel visited target tracked
              pair.val.fst pair.val.snd)
    | none => false
termination_by (fuel, sizeOf args, 1)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]
  all_goals
    have h := Array.sizeOf_lt_of_mem (Array.of_mem_zip pair.property).2
    simp_all +arith <;> omega

private def letValueUsesOnlyAtErasedParametersAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked : FVarId) (value : LCNF.LetValue .impure) : Bool :=
  match value with
  | .fap name args | .pap name args =>
      namedArgsUseOnlyAtErasedParametersAux program fuel visited tracked name args
  | value => !letValueReferencesFVar tracked value
termination_by (fuel, sizeOf value, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]
  all_goals
    have h : 0 < sizeOf args := by cases args; simp +arith
    simp_all +arith <;> omega

private def fvarUsesOnlyAtErasedParametersAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked : FVarId) (code : LCNF.Code .impure) : Bool :=
  match code with
  | .let decl continuation =>
      !sameFVar decl.fvarId tracked &&
        letValueUsesOnlyAtErasedParametersAux program fuel visited tracked decl.value &&
        fvarUsesOnlyAtErasedParametersAux program fuel visited tracked continuation
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      !decl.params.any (fun param => sameFVar param.fvarId tracked) &&
        fvarUsesOnlyAtErasedParametersAux program fuel visited tracked decl.value &&
        fvarUsesOnlyAtErasedParametersAux program fuel visited tracked continuation
  | .jmp _ args => !argsReferenceFVar tracked args
  | .cases cases =>
      !sameFVar tracked cases.discr &&
        cases.alts.attach.all
          (fun alt => fvarUsesOnlyAtErasedParametersAltAux program fuel visited tracked alt.val)
  | .return fvarId => !sameFVar tracked fvarId
  | .unreach _ => true
  | .oset objectId _ arg continuation =>
      !(sameFVar tracked objectId || argReferencesFVar tracked arg) &&
        fvarUsesOnlyAtErasedParametersAux program fuel visited tracked continuation
  | .uset objectId _ fieldId continuation
  | .sset objectId _ _ fieldId _ continuation =>
      !(sameFVar tracked objectId || sameFVar tracked fieldId) &&
        fvarUsesOnlyAtErasedParametersAux program fuel visited tracked continuation
  | .setTag objectId _ continuation
  | .inc objectId _ _ _ continuation
  | .dec objectId _ _ _ _ continuation
  | .del objectId continuation =>
      !sameFVar tracked objectId &&
        fvarUsesOnlyAtErasedParametersAux program fuel visited tracked continuation
termination_by (fuel, sizeOf code, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]
  all_goals first
    | have h := erasedLetValue_size decl
      simp_all +arith <;> omega
    | have h := erasedFunValue_size decl
      simp_all +arith <;> omega
    | have h := Array.sizeOf_lt_of_mem alt.property
      have h' := erasedCasesAlts_size cases
      simp_all +arith <;> omega

private def fvarUsesOnlyAtErasedParametersAltAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked : FVarId) (alt : LCNF.Alt .impure) : Bool :=
  match alt with
  | .ctorAlt _ code | .default code =>
      fvarUsesOnlyAtErasedParametersAux program fuel visited tracked code
  | .alt _ _ _ h => nomatch h
termination_by (fuel, sizeOf alt, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]

private def namedArgsForwardToErasedParameterAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked : FVarId) (name : Name)
    (args : Array (LCNF.Arg .impure)) : Bool :=
  match program.findDecl? name with
  | some target =>
      args.size <= target.params.size &&
        ((target.params.extract 0 args.size).zip args).attach.any fun pair =>
          match pair.val.snd with
          | .fvar fvarId =>
              sameFVar tracked fvarId &&
                parameterAcceptsErasedForwardingAux program fuel visited target pair.val.fst
          | .erased => false
          | .type _ h => nomatch h
  | none => false
termination_by (fuel, sizeOf args, 1)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]
  all_goals
    have h := Array.sizeOf_lt_of_mem (Array.of_mem_zip pair.property).2
    simp_all +arith <;> omega

private def letValueForwardsToErasedParameterAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked : FVarId) (value : LCNF.LetValue .impure) : Bool :=
  match value with
  | .fap name args | .pap name args =>
      namedArgsForwardToErasedParameterAux program fuel visited tracked name args
  | _ => false
termination_by (fuel, sizeOf value, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]
  all_goals
    have h : 0 < sizeOf args := by cases args; simp +arith
    simp_all +arith <;> omega

private def fvarForwardedToErasedParameterAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked : FVarId) (code : LCNF.Code .impure) : Bool :=
  match code with
  | .let decl continuation =>
      letValueForwardsToErasedParameterAux program fuel visited tracked decl.value ||
        fvarForwardedToErasedParameterAux program fuel visited tracked continuation
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      fvarForwardedToErasedParameterAux program fuel visited tracked decl.value ||
        fvarForwardedToErasedParameterAux program fuel visited tracked continuation
  | .cases cases =>
      cases.alts.attach.any
        (fun alt => fvarForwardedToErasedParameterAltAux program fuel visited tracked alt.val)
  | .oset _ _ _ continuation
  | .uset _ _ _ continuation
  | .sset _ _ _ _ _ continuation
  | .setTag _ _ continuation
  | .inc _ _ _ _ continuation
  | .dec _ _ _ _ _ continuation
  | .del _ continuation =>
      fvarForwardedToErasedParameterAux program fuel visited tracked continuation
  | .jmp .. | .return .. | .unreach .. => false
termination_by (fuel, sizeOf code, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]
  all_goals first
    | have h := erasedLetValue_size decl
      simp_all +arith <;> omega
    | have h := erasedFunValue_size decl
      simp_all +arith <;> omega
    | have h := Array.sizeOf_lt_of_mem alt.property
      have h' := erasedCasesAlts_size cases
      simp_all +arith <;> omega

private def fvarForwardedToErasedParameterAltAux
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked : FVarId) (alt : LCNF.Alt .impure) : Bool :=
  match alt with
  | .ctorAlt _ code | .default code =>
      fvarForwardedToErasedParameterAux program fuel visited tracked code
  | .alt _ _ _ h => nomatch h
termination_by (fuel, sizeOf alt, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp +arith [Prod.lex_def]

end

private theorem externalParameterRejects
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (target : LCNF.Decl .impure)
    (param : LCNF.Param .impure) (metadata : ExternAttrData)
    (external : target.value = .extern metadata)
    (notSink : erasedParameterSinkType param.type = false) :
    parameterAcceptsErasedForwardingAux program fuel visited target param = false := by
  have no : erasedOnlyParameterAux program fuel visited target param = false := by
    cases fuel <;> simp [erasedOnlyParameterAux, external]
  simp [parameterAcceptsErasedForwardingAux, notSink, no]

private theorem namedExternalUseRejected
    {program : Fir.LeanIR.ImpureProgram} {fuel : Nat}
    {visited : List (Name × Name)} {tracked : FVarId} {name : Name}
    {args : Array (LCNF.Arg .impure)} {target : LCNF.Decl .impure}
    {param : LCNF.Param .impure}
    (lookup : program.findDecl? name = some target)
    (external : ∃ metadata, target.value = .extern metadata)
    (paired : (param, .fvar tracked) ∈ (target.params.extract 0 args.size).zip args)
    (notSink : erasedParameterSinkType param.type = false) :
    namedArgsUseOnlyAtErasedParametersAux program fuel visited tracked name args = false := by
  obtain ⟨metadata, external⟩ := external
  have reference : argsReferenceFVar tracked args = true := by
    exact Array.any_eq_true'.mpr ⟨.fvar tracked, (Array.of_mem_zip paired).2,
      by simp [argReferencesFVar, sameFVar]⟩
  have rejected : ((target.params.extract 0 args.size).zip args).attach.all
      (fun pair => argUsesOnlyAtErasedParameterAux program fuel visited target tracked
        pair.val.fst pair.val.snd) = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    have acceptedPair := Array.all_eq_true'.mp accepted
      ⟨(param, .fvar tracked), paired⟩ (Array.mem_attach _ _)
    simp [argUsesOnlyAtErasedParameterAux, sameFVar,
      externalParameterRejects program fuel visited target param metadata external notSink]
      at acceptedPair
  simp only [namedArgsUseOnlyAtErasedParametersAux, reference, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, lookup, rejected, Bool.and_false]

/-- Check the tracked parameter's uses in one statically named call. Every
tracked occurrence must reach either a raw physical-erased target or a
transitively erased-only object carrier. -/
@[no_expose] def namedArgsUseOnlyAtErasedParameters (program : Fir.LeanIR.ImpureProgram)
    (tracked : FVarId) (name : Name) (args : Array (LCNF.Arg .impure)) : Bool :=
  namedArgsUseOnlyAtErasedParametersAux program
    (erasedParameterTraversalFuel program) [] tracked name args

/-- A let-value use is admissible for an erased-only parameter exactly when
it is forwarded through a statically named transitive erased lane. -/
@[no_expose] def letValueUsesOnlyAtErasedParameters (program : Fir.LeanIR.ImpureProgram)
    (tracked : FVarId) (value : LCNF.LetValue .impure) : Bool :=
  letValueUsesOnlyAtErasedParametersAux program
    (erasedParameterTraversalFuel program) [] tracked value

/-
Conservative structural recognizer for the compiler's erased type-parameter
facade. A tracked parameter may be absent or forwarded through named
transitively erased parameters, but may not participate in a value operation,
ownership effect, closure call, branch, case, or return.
-/
@[no_expose] def fvarUsesOnlyAtErasedParameters (program : Fir.LeanIR.ImpureProgram)
    (tracked : FVarId) (code : LCNF.Code .impure) : Bool :=
  fvarUsesOnlyAtErasedParametersAux program
    (erasedParameterTraversalFuel program) [] tracked code

/-- A use in a raw non-erased argument position of a direct external call
rejects universal erasure, regardless of the other uses or continuation.
This does not exclude other occurrences forwarding to a physical-erased sink. -/
theorem directExternalUseBlocksUniversalErasure
    {program : Fir.LeanIR.ImpureProgram} {tracked : FVarId} {name : Name}
    {args : Array (LCNF.Arg .impure)} {decl : LCNF.LetDecl .impure}
    {continuation : LCNF.Code .impure} {target : LCNF.Decl .impure}
    {param : LCNF.Param .impure}
    (call : decl.value = .fap name args)
    (lookup : program.findDecl? name = some target)
    (external : ∃ metadata, target.value = .extern metadata)
    (paired : (param, .fvar tracked) ∈ (target.params.extract 0 args.size).zip args)
    (notSink : erasedParameterSinkType param.type = false) :
    fvarUsesOnlyAtErasedParameters program tracked (.let decl continuation) = false := by
  simp [fvarUsesOnlyAtErasedParameters, fvarUsesOnlyAtErasedParametersAux,
    call, letValueUsesOnlyAtErasedParametersAux,
    namedExternalUseRejected lookup external paired notSink]

@[no_expose] def fvarUsesOnlyAtErasedParametersAlt (program : Fir.LeanIR.ImpureProgram)
    (tracked : FVarId) (alt : LCNF.Alt .impure) : Bool :=
  fvarUsesOnlyAtErasedParametersAltAux program
    (erasedParameterTraversalFuel program) [] tracked alt

/-- Some tracked occurrence reaches a raw `erased` or `void` parameter through
zero or more transitively erased-only object-carrier declaration parameters. -/
@[no_expose] def namedArgsForwardToErasedParameter (program : Fir.LeanIR.ImpureProgram)
    (tracked : FVarId) (name : Name) (args : Array (LCNF.Arg .impure)) : Bool :=
  namedArgsForwardToErasedParameterAux program
    (erasedParameterTraversalFuel program) [] tracked name args

@[no_expose] def letValueForwardsToErasedParameter (program : Fir.LeanIR.ImpureProgram)
    (tracked : FVarId) (value : LCNF.LetValue .impure) : Bool :=
  letValueForwardsToErasedParameterAux program
    (erasedParameterTraversalFuel program) [] tracked value

@[no_expose] def fvarForwardedToErasedParameter (program : Fir.LeanIR.ImpureProgram)
    (tracked : FVarId) (code : LCNF.Code .impure) : Bool :=
  fvarForwardedToErasedParameterAux program
    (erasedParameterTraversalFuel program) [] tracked code

@[no_expose] def fvarForwardedToErasedParameterAlt (program : Fir.LeanIR.ImpureProgram)
    (tracked : FVarId) (alt : LCNF.Alt .impure) : Bool :=
  fvarForwardedToErasedParameterAltAux program
    (erasedParameterTraversalFuel program) [] tracked alt

/-- A compiler-declared `tobject` or `tagged` parameter which is semantically
erased by every use in its declaration body, with at least one finite
forwarding path to a raw `erased` or `void` parameter. -/
def erasedOnlyParameter (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.Decl .impure) (param : LCNF.Param .impure) : Bool :=
  erasedParameterCarrierType param.type &&
    match decl.value with
    | .code code =>
        fvarUsesOnlyAtErasedParameters program param.fvarId code &&
          fvarForwardedToErasedParameter program param.fvarId code
    | .extern _ => false

/-- Proof-facing inversion for a code declaration. Clients need not unfold
the traversal fuel or visited-node implementation. -/
theorem erasedOnlyParameter_code_eq_true_iff
    (program : Fir.LeanIR.ImpureProgram) (decl : LCNF.Decl .impure)
    (param : LCNF.Param .impure) (code : LCNF.Code .impure)
    (value : decl.value = .code code) :
    erasedOnlyParameter program decl param = true ↔
      erasedParameterCarrierType param.type = true ∧
        fvarUsesOnlyAtErasedParameters program param.fvarId code = true ∧
        fvarForwardedToErasedParameter program param.fvarId code = true := by
  simp [erasedOnlyParameter, value]

/-
Check the source-level control invariant emitted by Lean 4.33's
`ExpandResetReuse`: an optional object parameter may be consumed only below
the constructor-zero arm of its companion `UInt8` sharing discriminator.
The explicit `del` operation is the sole exception because the shared runtime
contract treats its erased failed-reset sentinel as a no-op.
-/
private theorem guardCode_caseAlts_sizeOf_lt (cases : LCNF.Cases .impure) :
    sizeOf cases.alts.toList < sizeOf (LCNF.Code.cases cases) := by
  rcases cases with ⟨typeName, resultType, discr, alts⟩
  rcases alts with ⟨alts⟩
  simp [Fir.LeanIR.CoreBodies.cases_alts_mk]
  omega

private theorem guardCode_funDeclValue_sizeOf_lt
    (declaration : LCNF.FunDecl .impure)
    (continuation : LCNF.Code .impure) :
    sizeOf declaration.value <
      sizeOf (LCNF.Code.jp declaration continuation) := by
  cases declaration
  simp_wf
  simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]
  omega

mutual

def fvarUsesOnlyInFalseGuard (target guard : FVarId) (guarded : Bool) :
    LCNF.Code .impure → Bool
  | .let decl continuation =>
      !sameFVar decl.fvarId target && !sameFVar decl.fvarId guard &&
        (!letValueReferencesFVar target decl.value || guarded) &&
        fvarUsesOnlyInFalseGuard target guard guarded continuation
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      !decl.params.any (fun param =>
          sameFVar param.fvarId target || sameFVar param.fvarId guard) &&
        fvarUsesOnlyInFalseGuard target guard guarded decl.value &&
        fvarUsesOnlyInFalseGuard target guard guarded continuation
  | .jmp _ args => !argsReferenceFVar target args || guarded
  | .cases cases =>
      (!sameFVar target cases.discr || guarded) &&
        fvarUsesOnlyInFalseGuardAlts target guard guarded cases.discr cases.alts.toList
  | .return fvarId => !sameFVar target fvarId || guarded
  | .unreach _ => true
  | .oset objectId _ arg continuation =>
      (!(sameFVar target objectId || argReferencesFVar target arg) || guarded) &&
        fvarUsesOnlyInFalseGuard target guard guarded continuation
  | .uset objectId _ fieldId continuation
  | .sset objectId _ _ fieldId _ continuation =>
      (!(sameFVar target objectId || sameFVar target fieldId) || guarded) &&
        fvarUsesOnlyInFalseGuard target guard guarded continuation
  | .setTag objectId _ continuation
  | .inc objectId _ _ _ continuation
  | .dec objectId _ _ _ _ continuation =>
      (!sameFVar target objectId || guarded) &&
        fvarUsesOnlyInFalseGuard target guard guarded continuation
  | .del _ continuation =>
      fvarUsesOnlyInFalseGuard target guard guarded continuation
termination_by code => sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | apply guardCode_caseAlts_sizeOf_lt
    | apply guardCode_funDeclValue_sizeOf_lt

def fvarUsesOnlyInFalseGuardAlts (target guard : FVarId) (guarded : Bool)
    (discr : FVarId) : List (LCNF.Alt .impure) → Bool
  | [] => true
  | .ctorAlt info code :: rest =>
      let guarded' := guarded || (sameFVar discr guard && info.cidx == 0)
      fvarUsesOnlyInFalseGuard target guard guarded' code &&
        fvarUsesOnlyInFalseGuardAlts target guard guarded discr rest
  | .default code :: rest =>
      fvarUsesOnlyInFalseGuard target guard guarded code &&
        fvarUsesOnlyInFalseGuardAlts target guard guarded discr rest
  | .alt _ _ _ h :: _ => nomatch h
termination_by alts => sizeOf alts
decreasing_by all_goals simp_all <;> omega

end

def fvarUsesOnlyInFalseGuardAlt (target guard : FVarId) (guarded : Bool)
    (discr : FVarId) : LCNF.Alt .impure → Bool
  | .ctorAlt info code =>
      let guarded := guarded || (sameFVar discr guard && info.cidx == 0)
      fvarUsesOnlyInFalseGuard target guard guarded code
  | .default code => fvarUsesOnlyInFalseGuard target guard guarded code
  | .alt _ _ _ h => nomatch h

private def isCanonicalTobjectType (type : Expr) : Bool :=
  match type with
  | LCNF.ImpureType.tobject => true
  | LCNF.ImpureType.object | LCNF.ImpureType.tagged
  | LCNF.ImpureType.erased | LCNF.ImpureType.void
  | LCNF.ImpureType.uint8 | LCNF.ImpureType.uint16 | LCNF.ImpureType.uint32
  | LCNF.ImpureType.uint64 | LCNF.ImpureType.usize
  | LCNF.ImpureType.float | LCNF.ImpureType.float32 => false
  | _ => type == LCNF.ImpureType.tobject

private def isCanonicalUInt8Type (type : Expr) : Bool :=
  match type with
  | LCNF.ImpureType.uint8 => true
  | LCNF.ImpureType.object | LCNF.ImpureType.tagged | LCNF.ImpureType.tobject
  | LCNF.ImpureType.erased | LCNF.ImpureType.void
  | LCNF.ImpureType.uint16 | LCNF.ImpureType.uint32
  | LCNF.ImpureType.uint64 | LCNF.ImpureType.usize
  | LCNF.ImpureType.float | LCNF.ImpureType.float32 => false
  | _ => type == LCNF.ImpureType.uint8

/-- A `tobject` reset-join parameter whose live path is known to contain a heap object. -/
@[no_expose] def guardedObjectJoinParam (decl : LCNF.FunDecl .impure)
    (targetParam : LCNF.Param .impure) : Bool :=
  isCanonicalTobjectType targetParam.type &&
    decl.params.any fun guardParam =>
      isCanonicalUInt8Type guardParam.type &&
        fvarUsesOnlyInFalseGuard targetParam.fvarId guardParam.fvarId false decl.value

def joinParamAbiKind? (decl : LCNF.FunDecl .impure)
    (param : LCNF.Param .impure) : Option AbiKind :=
  match abiKind? param.type with
  | .ok (some kind) =>
      if kind == .tobject && guardedObjectJoinParam decl param then some .object else some kind
  | _ => none

def checkedJoinParamKind (decl : LCNF.FunDecl .impure)
    (param : LCNF.Param .impure) : Except CompileError AbiKind := do
  let kind ← checkedAbiKind param.type
  return if kind == .tobject && guardedObjectJoinParam decl param then .object else kind

/--
Refine compiler-declared `tobject` boxes when their source type fixes the
representation. Every `UInt8` payload is tagged; Lean 4.33 always
heap-allocates Float32 and Float boxes. Precise kinds let closure capture and
ownership retain those facts without changing the physical i32 lane.

Canonical scalar constants reduce structurally. Other expressions use the
original `Expr.eqv` comparisons.
-/
def boxResultKind (type : Expr) (declared : AbiKind) : AbiKind :=
  match type with
  | LCNF.ImpureType.uint8 => .tagged
  | LCNF.ImpureType.float32 | LCNF.ImpureType.float => .object
  | LCNF.ImpureType.uint16 | LCNF.ImpureType.uint32
  | LCNF.ImpureType.uint64 | LCNF.ImpureType.usize => declared
  | _ =>
      if type == LCNF.ImpureType.uint8 then
        .tagged
      else if type == LCNF.ImpureType.float32 || type == LCNF.ImpureType.float then
        .object
      else
        declared

/--
The exact result annotation selected by Lean's final-LCNF explicit-boxing
pass.  Keep this derived from upstream's `Lean.Expr.boxed` classification so
FIR does not duplicate the seven-family scalar boxing table.
-/
def upstreamBoxResultKind? (type : Expr) : Option AbiKind :=
  match abiKind? (Lean.Compiler.LCNF.ImpureType.Lean.Expr.boxed type) with
  | .ok kind => kind
  | .error _ => none

@[simp] theorem boxResultKind_uint8_tobject :
    boxResultKind LCNF.ImpureType.uint8 .tobject = .tagged := rfl

@[simp] theorem boxResultKind_uint16_tobject :
    boxResultKind LCNF.ImpureType.uint16 .tobject = .tobject := rfl

@[simp] theorem boxResultKind_uint32_tobject :
    boxResultKind LCNF.ImpureType.uint32 .tobject = .tobject := rfl

@[simp] theorem boxResultKind_uint64_tobject :
    boxResultKind LCNF.ImpureType.uint64 .tobject = .tobject := rfl

@[simp] theorem boxResultKind_usize_tobject :
    boxResultKind LCNF.ImpureType.usize .tobject = .tobject := rfl

def letValueKind (decl : LCNF.LetDecl .impure) : Except CompileError AbiKind :=
  match decl.value with
  | .erased => pure .erased
  | .reset .. => pure .reuseToken
  | .box type _ => return boxResultKind type (← checkedAbiKind decl.type)
  | _ => checkedAbiKind decl.type

/--
Conservatively recover a more precise result kind from straight-line LCNF.

Lean's explicit-boxing pass deliberately gives generated boxed constants the
public result type `tobject`, even when their body returns a definite heap box.
The native backend can forget that distinction because every object-family
kind is `lean_object*`; FIR retains it for the concrete refinement relation.
This analysis therefore refines only results established by local parameter
types and let-value construction, and falls back at joins or branches.
-/
private def straightLineResultKind? (locals : LocalKinds) :
    LCNF.Code .impure → Option AbiKind
  | .let decl continuation =>
      match letValueKind decl with
      | .ok kind => straightLineResultKind?
          (insertLocal locals decl.fvarId kind) continuation
      | .error _ => none
  | .return fvarId => findLocalKind? locals fvarId
  | .oset _ _ _ continuation
  | .uset _ _ _ continuation
  | .sset _ _ _ _ _ continuation
  | .setTag _ _ continuation
  | .inc _ _ _ _ continuation
  | .dec _ _ _ _ _ continuation
  | .del _ continuation => straightLineResultKind? locals continuation
  | .fun _ _ h => nomatch h
  | .jp .. | .jmp .. | .cases .. | .unreach .. => none

private def declaredParameterKinds? (decl : LCNF.Decl .impure) :
    Option LocalKinds :=
  decl.params.foldlM (init := []) fun locals param =>
    match abiKind? param.type with
    | .ok none => some locals
    | .ok (some kind) => some (insertLocal locals param.fvarId kind)
    | .error _ => none

/--
The exact singleton result lane selected for one internal declaration when its
body proves a strict refinement of the public LCNF annotation. Externals and
control-flow-rich bodies retain their declared ABI kind.
-/
@[no_expose] def effectiveDeclarationResultKind? (decl : LCNF.Decl .impure) :
    Option AbiKind := do
  let declared ← match abiKind? decl.type with
    | .ok kind? => kind?
    | .error _ => none
  if declared != .tobject then return declared
  let .code code := decl.value | return declared
  let some locals := declaredParameterKinds? decl | return declared
  let some actual := straightLineResultKind? locals code | return declared
  if actual.refines declared then some actual else some declared

/-- Use a known internal callee's proved result kind for a named call local. -/
def effectiveLetValueKind (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.LetDecl .impure) : Except CompileError AbiKind := do
  let declared ← letValueKind decl
  let .fap name _ := decl.value | return declared
  let some target := program.findDecl? name | throw (.unknownDeclaration name)
  let some actual := effectiveDeclarationResultKind? target |
    throw (.malformed s!"named call {name} has no value result")
  unless actual.leanCompatible declared do
    throw (.malformed s!"named call {name} result is incompatible with its let ABI")
  return actual

/-- Proof-relevant physical parameter kind selected for one complete declaration.
Source `void` parameters retain Lean's physical erased argument lane, while
compiler-declared `tobject` or `tagged` parameters whose uses are structurally
erased are refined to that same `.erased` lane. Every other parameter retains
its declared ABI kind. -/
def declarationParamKind? (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.Decl .impure) (param : LCNF.Param .impure) : Option AbiKind :=
  match abiKind? param.type with
  | .ok none => some .erased
  | .ok (some kind) =>
      if erasedOnlyParameter program decl param then
        some .erased
      else
        some kind
  | _ => none

def checkedDeclarationParamKind (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.Decl .impure) (param : LCNF.Param .impure) :
    Except CompileError AbiKind := do
  match ← checkedAbiKind? param.type with
  | none => return .erased
  | some kind =>
      return if erasedOnlyParameter program decl param then
        .erased
      else
        kind

def declarationParameterKinds? (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.Decl .impure) : Option (Array AbiKind) :=
  decl.params.mapM (declarationParamKind? program decl)

def checkedDeclarationParameterKinds (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.Decl .impure) : Except CompileError (Array AbiKind) :=
  decl.params.mapM (checkedDeclarationParamKind program decl)

/-- The refined erased ABI is selected exactly at the structural admission
boundary: the compiler declared an ordinary `tobject` lane, while this
declaration uses it only by forwarding it to a physical-erased parameter. This
is the proof-facing contract; no declaration-name convention and no global ABI
subtyping rule is involved. -/
theorem declarationParamKind?_eq_erased_iff
    (program : Fir.LeanIR.ImpureProgram) (decl : LCNF.Decl .impure)
    (param : LCNF.Param .impure)
    (declared : abiKind? param.type = .ok (some .tobject)) :
    declarationParamKind? program decl param = some .erased ↔
      erasedOnlyParameter program decl param = true := by
  unfold declarationParamKind?
  rw [declared]
  change (if erasedOnlyParameter program decl param = true then
      some AbiKind.erased else some AbiKind.tobject) = some AbiKind.erased ↔
    erasedOnlyParameter program decl param = true
  simp

/-- The same structural admission boundary for Lean's explicit-boxing
`tagged` carrier. Ordinary tagged parameters are unaffected because the
classifier also requires forwarding-only use and a finite erased sink. -/
theorem declarationParamKind?_eq_erased_iff_of_tagged
    (program : Fir.LeanIR.ImpureProgram) (decl : LCNF.Decl .impure)
    (param : LCNF.Param .impure)
    (declared : abiKind? param.type = .ok (some .tagged)) :
    declarationParamKind? program decl param = some .erased ↔
      erasedOnlyParameter program decl param = true := by
  unfold declarationParamKind?
  rw [declared]
  change (if erasedOnlyParameter program decl param = true then
      some AbiKind.erased else some AbiKind.tagged) = some AbiKind.erased ↔
    erasedOnlyParameter program decl param = true
  simp

def addParams (locals : LocalKinds) (params : Array (LCNF.Param .impure)) :
    Except CompileError LocalKinds := do
  params.foldlM (init := locals) fun locals param => do
    match ← checkedAbiKind? param.type with
    | some kind => return insertLocal locals param.fvarId kind
    | none => return locals

/-- Add every physical declaration parameter using the same source-void and
erased-only classification consumed by named calls, partial-application
descriptors, and closure dispatch. -/
def addDeclarationParams (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.Decl .impure) (locals : LocalKinds := []) :
    Except CompileError LocalKinds := do
  decl.params.foldlM (init := locals) fun locals param => do
    let kind ← checkedDeclarationParamKind program decl param
    return insertLocal locals param.fvarId kind

def addJoinParams (locals : LocalKinds) (decl : LCNF.FunDecl .impure) :
    Except CompileError LocalKinds := do
  decl.params.foldlM (init := locals) fun locals param => do
    let kind ← checkedJoinParamKind decl param
    return insertLocal locals param.fvarId kind

/-- The alternative array embedded in a `cases` node is structurally smaller
than that node. This is the shared termination fact for both transparent
declaration-local traversals below. -/
private theorem localKindsCaseAlts_sizeOf_lt (cases : LCNF.Cases .impure) :
    sizeOf cases.alts.toList < sizeOf (LCNF.Code.cases cases) := by
  rcases cases with ⟨typeName, resultType, discr, alts⟩
  rcases alts with ⟨alts⟩
  simp [Fir.LeanIR.CoreBodies.cases_alts_mk]
  omega

/-- A join body is structurally smaller than the join node containing it. -/
private theorem localKindsFunDeclValue_sizeOf_lt
    (declaration : LCNF.FunDecl .impure)
    (continuation : LCNF.Code .impure) :
    sizeOf declaration.value <
      sizeOf (LCNF.Code.jp declaration continuation) := by
  cases declaration
  simp_wf
  simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]
  omega

/-- The code selected from one alternative is structurally smaller than the
nonempty alternative list containing it. -/
private theorem localKindsAltCode_sizeOf_lt_cons
    (alternative : LCNF.Alt .impure)
    (rest : List (LCNF.Alt .impure)) :
    sizeOf alternative.getCode < sizeOf (alternative :: rest) := by
  cases alternative with
  | ctorAlt info code =>
      simp [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]
      omega
  | default code =>
      simp [Fir.LeanIR.CoreBodies.alt_getCode_default]
      omega
  | alt _ _ _ impossible => nomatch impossible

/-- Collect join-parameter rows in production parameter order.  Keeping this
small traversal transparent gives local-layout proofs an exact equation for
the names inserted by a successful collection. -/
def collectJoinParamKindInsertions (declaration : LCNF.FunDecl .impure) :
    List (LCNF.Param .impure) →
      Except CompileError (List (FVarId × AbiKind))
  | [] => .ok []
  | parameter :: parameters => do
      let kind ← checkedJoinParamKind declaration parameter
      let rest ← collectJoinParamKindInsertions declaration parameters
      return (parameter.fvarId, kind) :: rest

/-- Successful join-parameter collection preserves the source parameter names
exactly; only their ABI annotations are computed. -/
theorem collectJoinParamKindInsertions_names
    (declaration : LCNF.FunDecl .impure)
    (parameters : List (LCNF.Param .impure))
    (rows : List (FVarId × AbiKind))
    (collected :
      collectJoinParamKindInsertions declaration parameters = .ok rows) :
    rows.map Prod.fst = parameters.map (·.fvarId) := by
  induction parameters generalizing rows with
  | nil =>
      change Except.ok [] = Except.ok rows at collected
      cases collected
      rfl
  | cons parameter rest ih =>
      simp only [collectJoinParamKindInsertions] at collected
      cases headResult : checkedJoinParamKind declaration parameter with
      | error fault =>
          simp [headResult, Bind.bind, Except.bind] at collected
      | ok kind =>
          cases tailResult :
              collectJoinParamKindInsertions declaration rest with
          | error fault =>
              simp [headResult, tailResult, Bind.bind, Except.bind] at collected
          | ok values =>
              simp [headResult, tailResult, Bind.bind, Except.bind,
                pure, Except.pure] at collected
              subst rows
              simp [ih values tailResult]

mutual

/-- Collect the raw local-row insertions selected by production lowering.
Each pair is applied in source traversal order, so later duplicate names keep
the historical replacement behavior even before hygiene is consulted. -/
def collectLocalKindInsertions :
    LCNF.Code .impure → Except CompileError (List (FVarId × AbiKind))
  | .let decl continuation => do
      let kind ← letValueKind decl
      let rest ← collectLocalKindInsertions continuation
      return (decl.fvarId, kind) :: rest
  | .jp decl continuation => do
      let parameters ←
        collectJoinParamKindInsertions decl decl.params.toList
      let body ← collectLocalKindInsertions decl.value
      let rest ← collectLocalKindInsertions continuation
      return parameters ++ body ++ rest
  | .cases cases => collectLocalKindInsertionsAlts cases.alts.toList
  | .oset _ _ _ continuation
  | .uset _ _ _ continuation
  | .sset _ _ _ _ _ continuation
  | .setTag _ _ continuation
  | .inc _ _ _ _ continuation
  | .dec _ _ _ _ _ continuation
  | .del _ continuation => collectLocalKindInsertions continuation
  | .fun _ _ h => nomatch h
  | .jmp .. | .return .. | .unreach .. => .ok []

  termination_by code => sizeOf code
  decreasing_by
    all_goals simp_all <;> try omega
    all_goals first
      | apply localKindsCaseAlts_sizeOf_lt
      | apply localKindsFunDeclValue_sizeOf_lt

/-- Collect raw local-row insertions from constructor/default alternatives in
production left-to-right order. -/
def collectLocalKindInsertionsAlts :
    List (LCNF.Alt .impure) →
      Except CompileError (List (FVarId × AbiKind))
  | [] => .ok []
  | alternative :: alternatives => do
      let current ← collectLocalKindInsertions alternative.getCode
      let rest ← collectLocalKindInsertionsAlts alternatives
      return current ++ rest

  termination_by alternatives => sizeOf alternatives
  decreasing_by
    all_goals simp_all <;> try omega
    all_goals apply localKindsAltCode_sizeOf_lt_cons

end

/-- Every row produced by raw local collection names a genuine source binder.
Join-point identifiers are control binders and are therefore skipped; join
parameters and value binders retain their production traversal order. -/
theorem collectLocalKindInsertions_names_sublist
    (code : LCNF.Code .impure)
    (insertions : List (FVarId × AbiKind))
    (collected : collectLocalKindInsertions code = .ok insertions) :
    (insertions.map Prod.fst).Sublist
      (Fir.LeanIR.ImpureHygiene.codeBinders code) := by
  revert insertions
  apply collectLocalKindInsertions.induct
    (motive1 := fun code => ∀ insertions,
      collectLocalKindInsertions code = .ok insertions →
      (insertions.map Prod.fst).Sublist
        (Fir.LeanIR.ImpureHygiene.codeBinders code))
    (motive2 := fun alternatives => ∀ insertions,
      collectLocalKindInsertionsAlts alternatives = .ok insertions →
      (insertions.map Prod.fst).Sublist
        (Fir.LeanIR.ImpureHygiene.altsBinders alternatives))
  all_goals
    intros
    simp_all [collectLocalKindInsertions, collectLocalKindInsertionsAlts,
      Fir.LeanIR.ImpureHygiene.codeBinders,
      Fir.LeanIR.ImpureHygiene.altsBinders, Bind.bind, Except.bind,
      pure, Except.pure]
  case case1 decl continuation ih insertions collected =>
    split at collected <;> try simp_all
    split at collected <;> try simp_all
    next rest restEq kind kindEq =>
      cases collected
      exact List.Sublist.cons_cons decl.fvarId ih
  case case2 decl continuation bodyIH continuationIH insertions collected =>
    split at collected <;> try simp_all
    next parameters parametersEq =>
      split at collected <;> try simp_all
      next body bodyEq =>
        split at collected <;> try simp_all
        next rest restEq =>
          cases collected
          have parameterNames :
              parameters.map Prod.fst =
                Fir.LeanIR.ImpureHygiene.paramIds decl.params := by
            simpa [Fir.LeanIR.ImpureHygiene.paramIds] using
              collectJoinParamKindInsertions_names decl decl.params.toList
                parameters parametersEq
          have bodyRest := List.Sublist.append bodyIH continuationIH
          have allRows :=
            List.Sublist.append
              (List.Sublist.refl
                (Fir.LeanIR.ImpureHygiene.paramIds decl.params))
              bodyRest
          apply List.Sublist.cons decl.fvarId
          simpa [parameterNames, List.map_append, List.append_assoc] using allRows
  case case15 alternative alternatives codeIH alternativesIH insertions collected =>
    split at collected <;> try simp_all
    next current currentEq =>
      split at collected <;> try simp_all
      next rest restEq =>
        cases collected
        simpa [List.map_append] using
          List.Sublist.append codeIH alternativesIH

/-- Apply raw local-row insertions in production traversal order. -/
def applyLocalKindInsertions (locals : LocalKinds)
    (insertions : List (FVarId × AbiKind)) : LocalKinds :=
  insertions.foldl (fun locals insertion =>
    insertLocal locals insertion.fst insertion.snd) locals

/-- Compiler insertion preserves duplicate-freedom of local names. -/
theorem insertLocal_names_nodup
    (locals : LocalKinds) (fvarId : FVarId) (kind : AbiKind)
    (unique : (locals.map (·.fst.name)).Nodup) :
    ((insertLocal locals fvarId kind).map (·.fst.name)).Nodup := by
  unfold insertLocal
  simp only [List.map_cons, List.nodup_cons]
  constructor
  · simp
  · exact
      (List.filter_sublist.map
        (fun (entry : FVarId × AbiKind) => entry.fst.name)).nodup unique

/-- Applying any raw compiler insertion list preserves name uniqueness. -/
theorem applyLocalKindInsertions_names_nodup
    (locals : LocalKinds) (insertions : List (FVarId × AbiKind))
    (unique : (locals.map (·.fst.name)).Nodup) :
    ((applyLocalKindInsertions locals insertions).map (·.fst.name)).Nodup := by
  induction insertions generalizing locals with
  | nil => exact unique
  | cons insertion rest ih =>
      obtain ⟨fvarId, kind⟩ := insertion
      exact ih (insertLocal locals fvarId kind)
        (insertLocal_names_nodup locals fvarId kind unique)

/-- Filtering away one local name preserves lookup of every different name. -/
theorem findLocalKind?_filter_different
    (locals : LocalKinds) (removed query : FVarId)
    (different : removed.name ≠ query.name) :
    findLocalKind?
        (locals.filter fun entry => entry.fst.name != removed.name) query =
      findLocalKind? locals query := by
  induction locals with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨candidate, candidateKind⟩ := entry
      by_cases candidateRemoved : candidate.name = removed.name
      · have candidateQuery : candidate.name ≠ query.name := by
          simpa [candidateRemoved] using different
        have removedTest : (candidate.name != removed.name) = false := by
          simp [candidateRemoved]
        have queryTest : (candidate.name == query.name) = false :=
          beq_eq_false_iff_ne.mpr candidateQuery
        simp only [List.filter_cons, removedTest, Bool.false_eq_true,
          ↓reduceIte, findLocalKind?, queryTest]
        exact ih
      · have removedTest : (candidate.name != removed.name) = true :=
          bne_iff_ne.mpr candidateRemoved
        simp only [List.filter_cons, removedTest, ↓reduceIte,
          findLocalKind?]
        by_cases candidateQuery : candidate.name = query.name
        · have queryTest : (candidate.name == query.name) = true :=
            beq_iff_eq.mpr candidateQuery
          simp [queryTest]
        · have queryTest : (candidate.name == query.name) = false :=
            beq_eq_false_iff_ne.mpr candidateQuery
          simp [queryTest, ih]

/-- Inserting one compiler local has the expected name-directed lookup. -/
theorem findLocalKind?_insertLocal
    (locals : LocalKinds) (inserted query : FVarId) (kind : AbiKind) :
    findLocalKind? (insertLocal locals inserted kind) query =
      if inserted.name = query.name then some kind
      else findLocalKind? locals query := by
  unfold insertLocal
  by_cases same : inserted.name = query.name
  · simp [findLocalKind?, same]
  · simp [findLocalKind?, same,
      findLocalKind?_filter_different locals inserted query same]

/-- Insertions for locals with different names leave a queried lookup exact. -/
theorem findLocalKind?_applyLocalKindInsertions_of_avoids
    (locals : LocalKinds) (insertions : List (FVarId × AbiKind))
    (query : FVarId)
    (avoids : ∀ insertion ∈ insertions,
      insertion.fst.name ≠ query.name) :
    findLocalKind? (applyLocalKindInsertions locals insertions) query =
      findLocalKind? locals query := by
  induction insertions generalizing locals with
  | nil => rfl
  | cons insertion rest ih =>
      obtain ⟨inserted, kind⟩ := insertion
      have headDifferent : inserted.name ≠ query.name :=
        avoids (inserted, kind) (by simp)
      have restAvoids : ∀ insertion ∈ rest,
          insertion.fst.name ≠ query.name := by
        intro insertion member
        exact avoids insertion (by simp [member])
      change
        findLocalKind?
            (applyLocalKindInsertions
              (insertLocal locals inserted kind) rest) query =
          findLocalKind? locals query
      rw [ih _ restAvoids]
      rw [findLocalKind?_insertLocal, if_neg headDifferent]

/-- In a name-unique insertion list, every listed compiler binder has exactly
the ABI kind selected by production raw-local collection. -/
theorem findLocalKind?_applyLocalKindInsertions_of_mem
    (locals : LocalKinds) (insertions : List (FVarId × AbiKind))
    (fvarId : FVarId) (kind : AbiKind)
    (unique : (insertions.map Prod.fst).Pairwise
      fun left right => left.name ≠ right.name)
    (member : (fvarId, kind) ∈ insertions) :
    findLocalKind? (applyLocalKindInsertions locals insertions) fvarId =
      some kind := by
  induction insertions generalizing locals with
  | nil => simp at member
  | cons insertion rest ih =>
      obtain ⟨inserted, insertedKind⟩ := insertion
      simp only [List.map_cons, List.pairwise_cons] at unique
      simp only [List.mem_cons] at member
      change
        findLocalKind?
            (applyLocalKindInsertions
              (insertLocal locals inserted insertedKind) rest) fvarId =
          some kind
      rcases member with headEq | tailMember
      · cases headEq
        have insertedFound :
            findLocalKind? (insertLocal locals fvarId kind) fvarId =
              some kind := by
          rw [findLocalKind?_insertLocal, if_pos rfl]
        have tailAvoids : ∀ insertion ∈ rest,
            insertion.fst.name ≠ fvarId.name := by
          intro insertion insertionMember
          apply Ne.symm
          exact unique.1 insertion.fst
            (List.mem_map.mpr ⟨insertion, insertionMember, rfl⟩)
        rw [findLocalKind?_applyLocalKindInsertions_of_avoids
          _ rest fvarId tailAvoids]
        exact insertedFound
      · exact ih (insertLocal locals inserted insertedKind) unique.2 tailMember

/-- Proof-transparent declaration-local collection used by production
lowering. -/
def collectLocals (locals : LocalKinds) (code : LCNF.Code .impure) :
    Except CompileError LocalKinds := do
  let insertions ← collectLocalKindInsertions code
  return applyLocalKindInsertions locals insertions

def replaceLocalKind (locals : LocalKinds) (fvarId : FVarId)
    (kind : AbiKind) : LocalKinds :=
  locals.map fun entry =>
    if sameFVar entry.fst fvarId then (entry.fst, kind) else entry

/-- Effective kind replacement preserves the local-name row exactly. -/
theorem replaceLocalKind_names
    (locals : LocalKinds) (fvarId : FVarId) (kind : AbiKind) :
    (replaceLocalKind locals fvarId kind).map (·.fst.name) =
      locals.map (·.fst.name) := by
  unfold replaceLocalKind
  simp only [List.map_map]
  apply List.map_congr_left
  intro entry member
  by_cases same : sameFVar entry.fst fvarId = true <;> simp [same]

mutual

/-- Collect the exact local-kind rewrites selected by production lowering.

The list order is the old state-threading order: a `let` precedes its
continuation, join bodies precede join continuations, and case alternatives
are visited from left to right. Keeping this traversal total and transparent
lets correctness proofs inspect the compiler's real row computation rather
than postulating a separate local-layout certificate. -/
def collectEffectiveLocalKindUpdates (program : Fir.LeanIR.ImpureProgram) :
    LCNF.Code .impure → Except CompileError (List (FVarId × AbiKind))
  | .let decl continuation => do
      let kind ← effectiveLetValueKind program decl
      let rest ← collectEffectiveLocalKindUpdates program continuation
      return (decl.fvarId, kind) :: rest
  | .jp decl continuation => do
      let body ← collectEffectiveLocalKindUpdates program decl.value
      let rest ← collectEffectiveLocalKindUpdates program continuation
      return body ++ rest
  | .cases cases =>
      collectEffectiveLocalKindUpdatesAlts program cases.alts.toList
  | .oset _ _ _ continuation
  | .uset _ _ _ continuation
  | .sset _ _ _ _ _ continuation
  | .setTag _ _ continuation
  | .inc _ _ _ _ continuation
  | .dec _ _ _ _ _ continuation
  | .del _ continuation =>
      collectEffectiveLocalKindUpdates program continuation
  | .fun _ _ h => nomatch h
  | .jmp .. | .return .. | .unreach .. => .ok []

  termination_by code => sizeOf code
  decreasing_by
    all_goals simp_all <;> try omega
    all_goals first
      | apply localKindsCaseAlts_sizeOf_lt
      | apply localKindsFunDeclValue_sizeOf_lt

/-- Collect exact local-kind rewrites from case alternatives in production
left-to-right order. -/
def collectEffectiveLocalKindUpdatesAlts
    (program : Fir.LeanIR.ImpureProgram) :
    List (LCNF.Alt .impure) →
      Except CompileError (List (FVarId × AbiKind))
  | [] => .ok []
  | alternative :: alternatives => do
      let current ← collectEffectiveLocalKindUpdates program alternative.getCode
      let rest ← collectEffectiveLocalKindUpdatesAlts program alternatives
      return current ++ rest

  termination_by alternatives => sizeOf alternatives
  decreasing_by
    all_goals simp_all <;> try omega
    all_goals apply localKindsAltCode_sizeOf_lt_cons

end

/-- Effective named-call rewrites never invent a compiler local: their names
form a sublist of the raw rows collected from the same source code. -/
theorem collectEffectiveLocalKindUpdates_names_sublist
    (program : Fir.LeanIR.ImpureProgram)
    (code : LCNF.Code .impure)
    (insertions updates : List (FVarId × AbiKind))
    (rawCollected : collectLocalKindInsertions code = .ok insertions)
    (effectiveCollected :
      collectEffectiveLocalKindUpdates program code = .ok updates) :
    (updates.map Prod.fst).Sublist (insertions.map Prod.fst) := by
  revert insertions updates
  apply collectEffectiveLocalKindUpdates.induct
    (motive1 := fun code => ∀ insertions updates,
      collectLocalKindInsertions code = .ok insertions →
      collectEffectiveLocalKindUpdates program code = .ok updates →
      (updates.map Prod.fst).Sublist (insertions.map Prod.fst))
    (motive2 := fun alternatives => ∀ insertions updates,
      collectLocalKindInsertionsAlts alternatives = .ok insertions →
      collectEffectiveLocalKindUpdatesAlts program alternatives = .ok updates →
      (updates.map Prod.fst).Sublist (insertions.map Prod.fst))
  all_goals
    intros
    simp_all [collectLocalKindInsertions, collectLocalKindInsertionsAlts,
      collectEffectiveLocalKindUpdates,
      collectEffectiveLocalKindUpdatesAlts, Bind.bind, Except.bind,
      pure, Except.pure]
  case case1 decl continuation ih insertions updates rawCollected
      effectiveCollected =>
    split at rawCollected <;> try simp_all
    split at rawCollected <;> try simp_all
    next rawRest rawRestEq rawKind rawKindEq =>
      split at effectiveCollected <;> try simp_all
      split at effectiveCollected <;> try simp_all
      next effectiveRest effectiveRestEq effectiveKind effectiveKindEq =>
        cases rawCollected
        cases effectiveCollected
        exact List.Sublist.cons_cons decl.fvarId ih
  case case2 decl continuation bodyIH continuationIH insertions updates
      rawCollected effectiveCollected =>
    split at rawCollected <;> try simp_all
    next parameters parametersEq =>
      split at rawCollected <;> try simp_all
      next rawBody rawBodyEq =>
        split at rawCollected <;> try simp_all
        next rawRest rawRestEq =>
          split at effectiveCollected <;> try simp_all
          next effectiveBody effectiveBodyEq =>
            split at effectiveCollected <;> try simp_all
            next effectiveRest effectiveRestEq =>
              cases rawCollected
              cases effectiveCollected
              have bodyRest := List.Sublist.append bodyIH continuationIH
              have afterParameters :=
                List.sublist_append_right
                  (parameters.map Prod.fst)
                  (rawBody.map Prod.fst ++ rawRest.map Prod.fst)
              simpa [List.map_append, List.append_assoc] using
                bodyRest.trans afterParameters
  case case15 alternative alternatives codeIH alternativesIH insertions updates
      rawCollected effectiveCollected =>
    split at rawCollected <;> try simp_all
    next rawCurrent rawCurrentEq =>
      split at rawCollected <;> try simp_all
      next rawRest rawRestEq =>
        split at effectiveCollected <;> try simp_all
        next effectiveCurrent effectiveCurrentEq =>
          split at effectiveCollected <;> try simp_all
          next effectiveRest effectiveRestEq =>
            cases rawCollected
            cases effectiveCollected
            simpa [List.map_append] using
              List.Sublist.append codeIH alternativesIH

/-- Apply exact kind rewrites without changing declaration-local row order. -/
def applyEffectiveLocalKindUpdates (locals : LocalKinds)
    (updates : List (FVarId × AbiKind)) : LocalKinds :=
  updates.foldl (fun locals update =>
    replaceLocalKind locals update.fst update.snd) locals

/-- Effective named-call refinement changes kinds but not compiler local
names, independently of update order. -/
theorem applyEffectiveLocalKindUpdates_names
    (locals : LocalKinds) (updates : List (FVarId × AbiKind)) :
    (applyEffectiveLocalKindUpdates locals updates).map (·.fst.name) =
      locals.map (·.fst.name) := by
  induction updates generalizing locals with
  | nil => rfl
  | cons update rest ih =>
      obtain ⟨fvarId, kind⟩ := update
      change
        (applyEffectiveLocalKindUpdates
          (replaceLocalKind locals fvarId kind) rest).map (·.fst.name) =
          locals.map (·.fst.name)
      rw [ih, replaceLocalKind_names]

/-- Replacing one existing row kind changes exactly lookups of the same local
name and never creates or removes a binding. -/
theorem findLocalKind?_replaceLocalKind
    (locals : LocalKinds) (updated query : FVarId) (kind : AbiKind) :
    findLocalKind? (replaceLocalKind locals updated kind) query =
      if updated.name = query.name then
        (findLocalKind? locals query).map fun _ => kind
      else
        findLocalKind? locals query := by
  induction locals with
  | nil => simp [replaceLocalKind, findLocalKind?]
  | cons entry rest ih =>
      obtain ⟨candidate, candidateKind⟩ := entry
      by_cases candidateUpdated : candidate.name = updated.name <;>
        by_cases candidateQuery : candidate.name = query.name <;>
          by_cases updatedQuery : updated.name = query.name <;>
            simp_all [replaceLocalKind, findLocalKind?, sameFVar]

/-- A sequence of row-kind rewrites preserves whether a queried local exists. -/
theorem findLocalKind?_applyEffectiveLocalKindUpdates_isSome
    (locals : LocalKinds) (updates : List (FVarId × AbiKind))
    (query : FVarId) :
    (findLocalKind? (applyEffectiveLocalKindUpdates locals updates) query).isSome =
      (findLocalKind? locals query).isSome := by
  induction updates generalizing locals with
  | nil => rfl
  | cons update rest ih =>
      obtain ⟨updated, kind⟩ := update
      change
        (findLocalKind?
          (applyEffectiveLocalKindUpdates
            (replaceLocalKind locals updated kind) rest) query).isSome =
          (findLocalKind? locals query).isSome
      rw [ih]
      rw [findLocalKind?_replaceLocalKind]
      split <;> simp

/-- Rewrites for locals with different names leave a queried lookup exact. -/
theorem findLocalKind?_applyEffectiveLocalKindUpdates_of_avoids
    (locals : LocalKinds) (updates : List (FVarId × AbiKind))
    (query : FVarId)
    (avoids : ∀ update ∈ updates, update.fst.name ≠ query.name) :
    findLocalKind? (applyEffectiveLocalKindUpdates locals updates) query =
      findLocalKind? locals query := by
  induction updates generalizing locals with
  | nil => rfl
  | cons update rest ih =>
      obtain ⟨updated, kind⟩ := update
      have headDifferent : updated.name ≠ query.name :=
        avoids (updated, kind) (by simp)
      have restAvoids : ∀ update ∈ rest,
          update.fst.name ≠ query.name := by
        intro update member
        exact avoids update (by simp [member])
      change
        findLocalKind?
            (applyEffectiveLocalKindUpdates
              (replaceLocalKind locals updated kind) rest) query =
          findLocalKind? locals query
      rw [ih _ restAvoids]
      rw [findLocalKind?_replaceLocalKind, if_neg headDifferent]

/-- In a name-unique update list, every listed destination has exactly the
kind selected by its production refinement, independent of update order. -/
theorem findLocalKind?_applyEffectiveLocalKindUpdates_of_mem
    (locals : LocalKinds) (updates : List (FVarId × AbiKind))
    (fvarId : FVarId) (kind initialKind : AbiKind)
    (unique : (updates.map Prod.fst).Pairwise
      fun left right => left.name ≠ right.name)
    (member : (fvarId, kind) ∈ updates)
    (initial : findLocalKind? locals fvarId = some initialKind) :
    findLocalKind? (applyEffectiveLocalKindUpdates locals updates) fvarId =
      some kind := by
  induction updates generalizing locals with
  | nil => simp at member
  | cons update rest ih =>
      obtain ⟨updated, updatedKind⟩ := update
      simp only [List.map_cons, List.pairwise_cons] at unique
      simp only [List.mem_cons] at member
      change
        findLocalKind?
            (applyEffectiveLocalKindUpdates
              (replaceLocalKind locals updated updatedKind) rest) fvarId =
          some kind
      rcases member with headEq | tailMember
      · cases headEq
        have updatedFound :
            findLocalKind? (replaceLocalKind locals fvarId kind) fvarId =
              some kind := by
          rw [findLocalKind?_replaceLocalKind, if_pos rfl, initial]
          rfl
        have tailAvoids : ∀ update ∈ rest,
            update.fst.name ≠ fvarId.name := by
          intro update updateMember
          apply Ne.symm
          exact unique.1 update.fst
            (List.mem_map.mpr ⟨update, updateMember, rfl⟩)
        rw [findLocalKind?_applyEffectiveLocalKindUpdates_of_avoids
          _ rest fvarId tailAvoids]
        exact updatedFound
      · have updatedDifferent : updated.name ≠ fvarId.name :=
          unique.1 fvarId
            (List.mem_map.mpr ⟨(fvarId, kind), tailMember, rfl⟩)
        have initialAfter :
            findLocalKind? (replaceLocalKind locals updated updatedKind) fvarId =
              some initialKind := by
          simpa [findLocalKind?_replaceLocalKind, updatedDifferent] using initial
        exact ih (replaceLocalKind locals updated updatedKind) unique.2
          tailMember initialAfter

/-- A hygienic successful raw/effective collection gives every effective
compiler binder its exact final ABI kind.  This is the reusable local-row
boundary needed by source admission: clients supply source hygiene and the
production collection equations, not a separate layout certificate. -/
theorem findLocalKind?_of_collected_effective_mem
    (program : Fir.LeanIR.ImpureProgram)
    (code : LCNF.Code .impure)
    (locals : LocalKinds)
    (insertions updates : List (FVarId × AbiKind))
    (rawCollected : collectLocalKindInsertions code = .ok insertions)
    (effectiveCollected :
      collectEffectiveLocalKindUpdates program code = .ok updates)
    (hygienic :
      Fir.LeanIR.ImpureHygiene.BinderNamesUnique
        (Fir.LeanIR.ImpureHygiene.codeBinders code))
    (fvarId : FVarId) (kind : AbiKind)
    (member : (fvarId, kind) ∈ updates) :
    findLocalKind?
        (applyEffectiveLocalKindUpdates
          (applyLocalKindInsertions locals insertions) updates) fvarId =
      some kind := by
  have rawNames :=
    collectLocalKindInsertions_names_sublist code insertions rawCollected
  have effectiveNames :=
    collectEffectiveLocalKindUpdates_names_sublist program code insertions
      updates rawCollected effectiveCollected
  have rawUnique :
      (insertions.map Prod.fst).Pairwise
        fun left right => left.name ≠ right.name :=
    List.Pairwise.sublist rawNames hygienic
  have effectiveUnique :
      (updates.map Prod.fst).Pairwise
        fun left right => left.name ≠ right.name :=
    List.Pairwise.sublist effectiveNames rawUnique
  have updateNameMember : fvarId ∈ updates.map Prod.fst :=
    List.mem_map.mpr ⟨(fvarId, kind), member, rfl⟩
  have rawNameMember : fvarId ∈ insertions.map Prod.fst :=
    List.Sublist.mem updateNameMember effectiveNames
  obtain ⟨rawInsertion, rawMember, rawNameEq⟩ :=
    List.mem_map.mp rawNameMember
  obtain ⟨rawFvarId, rawKind⟩ := rawInsertion
  simp only at rawNameEq
  subst rawFvarId
  have rawFound :=
    findLocalKind?_applyLocalKindInsertions_of_mem locals insertions
      fvarId rawKind rawUnique rawMember
  exact findLocalKind?_applyEffectiveLocalKindUpdates_of_mem
    (applyLocalKindInsertions locals insertions) updates
    fvarId kind rawKind effectiveUnique member rawFound

/--
Refine the declaration-local rows produced by `collectLocals` with exact
internal named-call results. Keeping the original row order preserves numeric
local assignment; only the proof-relevant ABI annotation changes.
-/
def refineNamedCallLocalKinds (program : Fir.LeanIR.ImpureProgram)
    (locals : LocalKinds) (code : LCNF.Code .impure) :
    Except CompileError LocalKinds := do
  let updates ← collectEffectiveLocalKindUpdates program code
  return applyEffectiveLocalKindUpdates locals updates

def compileArg (context : Context) :
    LCNF.Arg .impure → Except CompileError (List Instruction × AbiKind)
  | .erased => .ok ([.i32Const .erased 0], .erased)
  | .fvar fvarId =>
      match findLocalKind? context.localKinds fvarId with
      | some kind => .ok ([.localGet fvarId], kind)
      | none => .error (.unknownVariable fvarId)
  | .type _ h => nomatch h

def compileArgs (context : Context) (args : Array (LCNF.Arg .impure)) :
    Except CompileError (List Instruction × Array AbiKind) := do
  args.foldlM (init := ([], #[])) fun (instructions, kinds) arg => do
    let (argument, kind) ← compileArg context arg
    return (instructions ++ argument, kinds.push kind)

/-- Compile one named-call argument against its exact source parameter.
Lean keeps `void` declaration parameters as physical pointer lanes, but their
value is unobservable. Canonicalize that lane to zero so generated boxed
wrappers may pass any compiler-selected object representation without widening
the semantic compatibility relation for ordinary values. -/
def compileDeclarationArgument (context : Context)
    (param : LCNF.Param .impure) (arg : LCNF.Arg .impure) :
    Except CompileError (List Instruction × AbiKind) := do
  let compiled@(_, _) ← compileArg context arg
  match ← checkedAbiKind? param.type with
  | none => return ([.i32Const .erased 0], .erased)
  | some _ => return compiled

def compileDeclarationArguments (context : Context)
    (target : LCNF.Decl .impure) (args : Array (LCNF.Arg .impure)) :
    Except CompileError (List Instruction × Array AbiKind) := do
  if args.size != target.params.size then
    throw (.arityMismatch target.params.size args.size)
  (target.params.zip args).foldlM (init := ([], #[]))
      fun (instructions, kinds) pair => do
    let expected ← checkedDeclarationParamKind context.program target pair.fst
    let (argument, actual) ← compileDeclarationArgument context pair.fst pair.snd
    unless actual.leanCompatible expected do
      throw (.malformed "named-call argument is not Lean-compatible with its parameter ABI")
    return (instructions ++ argument, kinds.push actual)

/-- Compile one fixed argument against the effective parameter slot it will
occupy in a closure. Compiler-declared object carriers which are structurally
erased have already been refined to `.erased`; no global object-family/erased
compatibility is introduced here. -/
def compilePartialArgument (context : Context) (param : LCNF.Param .impure)
    (expected : AbiKind) (arg : LCNF.Arg .impure) :
    Except CompileError (List Instruction × AbiKind) := do
  let (argument, actual) ← compileDeclarationArgument context param arg
  if !actual.leanCompatible expected then
    throw (.malformed "partial-application argument is not Lean-compatible with its parameter ABI")
  return (argument, actual)

/-- Compile the supplied prefix of a partial application's effective target
parameters. The returned kinds are the exact closure-capture descriptor. -/
def compilePartialArguments (context : Context)
    (target : LCNF.Decl .impure) (args : Array (LCNF.Arg .impure)) :
    Except CompileError (List Instruction × Array AbiKind) := do
  if args.size > target.params.size then
    throw (.malformed "partial application fixes too many parameters")
  let expectedKinds ← checkedDeclarationParameterKinds context.program target
  let params := target.params.extract 0 args.size
  ((params.zip args).zip (expectedKinds.extract 0 args.size)) |>.foldlM
    (init := ([], #[])) fun (instructions, kinds) pair => do
      let param := pair.fst.fst
      let arg := pair.fst.snd
      let expected := pair.snd
      let (argument, kind) ← compilePartialArgument context param expected arg
      return (instructions ++ argument, kinds.push kind)

def directAbiKind? (type : Expr) : Option AbiKind :=
  match abiKind? type with
  | .ok (some kind) => some kind
  | _ => none

def parameterKinds? (params : Array (LCNF.Param .impure)) : Option (Array AbiKind) :=
  params.mapM fun param => directAbiKind? param.type

def kindsRefine (actual expected : Array AbiKind) : Bool :=
  actual.size == expected.size &&
    (actual.zip expected).all fun pair => pair.fst.refines pair.snd

/-- Ordinary arguments supplied to an already allocated Lean closure use the
same object-family calling convention as named calls and joins. Capture
descriptors remain exact and semantic refinement remains directional. -/
def kindsLeanCompatible (actual expected : Array AbiKind) : Bool :=
  actual.size == expected.size &&
    (actual.zip expected).all fun pair => pair.fst.leanCompatible pair.snd

@[simp] theorem kindsLeanCompatible_of_kindsRefine
    {actual expected : Array AbiKind}
    (refines : kindsRefine actual expected = true) :
    kindsLeanCompatible actual expected = true := by
  simp only [kindsRefine, Bool.and_eq_true] at refines
  simp only [kindsLeanCompatible, Bool.and_eq_true]
  refine ⟨refines.1, ?_⟩
  rw [Array.all_eq_true] at refines ⊢
  intro index indexLt
  exact AbiKind.leanCompatible_of_refines (refines.2 index indexLt)

def closureProjectionKind (kind : AbiKind) : AbiKind :=
  if kind.isObjectLike then .tobject else kind

def compileFixedClosureField (closureId : FVarId) (target : LCNF.Decl .impure)
    (arity fixed : Nat) (kinds : Array AbiKind) (index : Nat) :
    List Instruction :=
  match kinds[index]? with
  | some AbiKind.erased => [.i32Const .erased 0]
  | some kind => [
      .localGet closureId,
      .call (.runtime (.closureProj target.name arity fixed index
        (closureProjectionKind kind)))]
  | none => []

def compileFixedClosureFields (closureId : FVarId) (target : LCNF.Decl .impure)
    (arity fixed : Nat) (kinds : Array AbiKind) : List Instruction :=
  (List.range fixed).flatMap
    (compileFixedClosureField closureId target arity fixed kinds)

def compileClosureCandidateAt (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (paramKinds : Array AbiKind)
    (fixed : Nat) : Option (List Instruction × List Instruction) := do
  if fixed >= paramKinds.size || fixed + argumentKinds.size > paramKinds.size then none else
  let newFixed := fixed + argumentKinds.size
  let expectedArgs := paramKinds.extract fixed newFixed
  if !kindsLeanCompatible argumentKinds expectedArgs then none else
  let matcher := [
    .localGet closureId,
    .call (.runtime (.closureMatches target.name paramKinds.size fixed))]
  let fields :=
    compileFixedClosureFields closureId target paramKinds.size fixed paramKinds ++
      argumentCode
  if newFixed < paramKinds.size then
    if !resultKind.isObjectLike then none else
    let body := fields ++ [
      .call (.runtime (.partialApply target.name paramKinds.size newFixed
        (paramKinds.extract 0 newFixed) resultKind)),
      .localSet declId]
    some (matcher, body)
  else
    let targetResult ← effectiveDeclarationResultKind? target
    if !targetResult.leanCompatible resultKind then none else
    some (matcher, fields ++ [.call (.declaration target.name), .localSet declId])

def compileClosureCandidatesForTarget (program : Fir.LeanIR.ImpureProgram)
    (declId closureId : FVarId)
    (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (target : LCNF.Decl .impure) : List (List Instruction × List Instruction) :=
  match declarationParameterKinds? program target with
  | none => []
  | some paramKinds =>
      if argumentKinds.isEmpty || argumentKinds.size > paramKinds.size then [] else
      (List.range (paramKinds.size - argumentKinds.size + 1)).filterMap fun fixed =>
        compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
          target paramKinds fixed

/-- The nested matcher/branch chain of a closure application. `final` runs
when no row matches. -/
def compileClosureCandidateChainFrom (final : List Instruction)
    (candidates : List (List Instruction × List Instruction)) :
    List Instruction :=
  candidates.foldr (init := final) fun candidate rest =>
    candidate.fst ++ [.ifElse candidate.snd rest]

/-- Build the nested matcher/branch chain used by generated closure dispatch.
Naming this compiler boundary lets correctness proofs follow the exact fold
without duplicating its executable definition. -/
def compileClosureCandidateChain
    (candidates : List (List Instruction × List Instruction)) :
    List Instruction :=
  candidates.foldr (init := [.unreachable]) fun candidate rest =>
    candidate.fst ++ [.ifElse candidate.snd rest]

theorem compileClosureCandidateChain_eq
    (candidates : List (List Instruction × List Instruction)) :
    compileClosureCandidateChain candidates =
      compileClosureCandidateChainFrom [.unreachable] candidates := rfl

/-! ### Generated apply functions

`apply_n` takes a closure and `n` object words, as `lean_apply_n` does in Lean's
runtime. An erased value is the word 0. It has a row for every target and every
number of captures: too few, exactly enough and too many arguments. An
application site calls it when `apply_n` has a row that the site itself lacks. -/

def applyName (n : Nat) : Name := .num (.str .anonymous "fir_apply") n

def applyArity? : Name → Option Nat
  | .num (.str .anonymous "fir_apply") n => some n
  | _ => none

@[simp] theorem applyArity?_applyName (n : Nat) : applyArity? (applyName n) = some n := rfl

def applyClosureId : FVarId := ⟨.str .anonymous "fir_apply_closure"⟩
def applyResultId : FVarId := ⟨.str .anonymous "fir_apply_result"⟩
def applyErasedId : FVarId := ⟨.str .anonymous "fir_apply_erased"⟩
def applyArgId (i : Nat) : FVarId := ⟨.num (.str .anonymous "fir_apply_arg") i⟩

/-- Pass argument `i` of an apply function at a parameter. An erased parameter
gets the word 0. A closure target has no scalar parameters. -/
def applyArgument (expected : AbiKind) (i : Nat) : Option (Instruction × AbiKind) :=
  if expected == .erased then some (.i32Const .erased 0, .erased)
  else if expected.isObjectLike then some (.localGet (applyArgId i), .tobject)
  else none

def applyArguments (expected : Array AbiKind) :
    Option (List Instruction × Array AbiKind) := do
  let arguments ← expected.toList.zipIdx.mapM fun (kind, i) => applyArgument kind i
  return (arguments.map (·.fst), (arguments.map (·.snd)).toArray)

/-- Apply the result of a row to the arguments that its target did not take. -/
def applyExcess (n taken : Nat) : List Instruction :=
  [.localGet applyResultId] ++
    (List.range (n - taken)).map (fun i => .localGet (applyArgId (taken + i))) ++
    [.call (.declaration (applyName (n - taken))), .localSet applyResultId]

/-- The row of `apply_n` for a closure of `target` with `fixed` captures. It is
the row of an ordinary site for the arguments that the target takes. With too many
arguments the result is applied to the others. An erased result is the object word 0.
No row matches it, so applying it traps after the call, where the source fails. -/
def applyCandidateAt (n : Nat) (target : LCNF.Decl .impure)
    (paramKinds : Array AbiKind) (fixed : Nat) :
    Option (List Instruction × List Instruction) := do
  let taken := min n (paramKinds.size - fixed)
  let (code, kinds) ← applyArguments (paramKinds.extract fixed (fixed + taken))
  if fixed + taken == paramKinds.size &&
      effectiveDeclarationResultKind? target == some .erased then
    let (matcher, body) ← compileClosureCandidateAt applyErasedId applyClosureId .erased
      code kinds target paramKinds fixed
    let body := body ++ [.i32Const .tobject 0, .localSet applyResultId]
    if taken < n then return (matcher, body ++ applyExcess n taken)
    return (matcher, body)
  let (matcher, body) ← compileClosureCandidateAt applyResultId applyClosureId .tobject
    code kinds target paramKinds fixed
  if taken < n then return (matcher, body ++ applyExcess n taken)
  return (matcher, body)

def applyCandidates (program : Fir.LeanIR.ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    List (List Instruction × List Instruction) :=
  targets.toList.flatMap fun target =>
    match declarationParameterKinds? program target with
    | none => []
    | some paramKinds =>
      (List.range paramKinds.size).filterMap (applyCandidateAt n target paramKinds)

def applyFunction (program : Fir.LeanIR.ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (n : Nat) : Function := {
  name := applyName n
  params := #[(applyClosureId, .tobject)] ++
    (Array.range n).map fun i => (applyArgId i, .tobject)
  results := #[.tobject]
  locals := #[(applyResultId, .tobject), (applyErasedId, .erased)]
  body := compileClosureCandidateChain (applyCandidates program targets n) ++
    [.localGet applyResultId, .ret] }

mutual
/-- The largest `n` for which the code calls `apply_n`, or 0. -/
def Instruction.applyCount : Instruction → Nat
  | .call (.declaration name) => (applyArity? name).getD 0
  | .block _ body | .loop _ body => applyCountCode body
  | .ifElse thenBody elseBody => max (applyCountCode thenBody) (applyCountCode elseBody)
  | _ => 0

def Instruction.applyCountCode : List Instruction → Nat
  | [] => 0
  | i :: rest => max i.applyCount (applyCountCode rest)
end

/-- The apply functions that the code of `functions` needs. A row of `apply_n`
only calls apply functions for fewer arguments. -/
def applyFunctions (program : Fir.LeanIR.ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (functions : Array Function) : Array Function :=
  let count := functions.foldl (init := 0) fun n f => max n (Instruction.applyCountCode f.body)
  (Array.range count).map fun i => applyFunction program targets (i + 1)

def Context.closureTargets (context : Context) : Array (LCNF.Decl .impure) :=
  match context.closureCandidates? with
  | none => context.program.decls
  | some candidates => candidates

/-- Some closure has a row in the apply function and none at the site. -/
def needsApply (context : Context) (declId closureId : FVarId)
    (resultKind : AbiKind) (argumentCode : List Instruction)
    (argumentKinds : Array AbiKind) : Bool :=
  !argumentKinds.isEmpty && argumentKinds.all AbiKind.isObjectField &&
    resultKind.isObjectLike &&
    (findLocalKind? context.localKinds closureId).any AbiKind.isObjectLike &&
    context.closureTargets.any fun target =>
      match declarationParameterKinds? context.program target with
      | none => false
      | some paramKinds => (List.range paramKinds.size).any fun fixed =>
          (compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
            target paramKinds fixed).isNone &&
          (applyCandidateAt argumentKinds.size target paramKinds fixed).isSome

/-- What a site does when none of its rows matches. The code of the arguments
has one instruction for each. -/
def compileClosureFallback (context : Context) (declId closureId : FVarId)
    (resultKind : AbiKind) (argumentCode : List Instruction)
    (argumentKinds : Array AbiKind) : List Instruction :=
  if needsApply context declId closureId resultKind argumentCode argumentKinds then
    [.localGet closureId] ++
      (argumentCode.zip argumentKinds.toList).map (fun (instruction, kind) =>
        if kind == .erased then .i32Const .tobject 0 else instruction) ++
      [.call (.declaration (applyName argumentKinds.size)), .localSet declId]
  else [.unreachable]

def compileClosureDispatch (context : Context) (declId closureId : FVarId)
    (resultKind : AbiKind) (argumentCode : List Instruction)
    (argumentKinds : Array AbiKind) : List Instruction :=
  let candidates := context.closureTargets.toList.flatMap fun target =>
    compileClosureCandidatesForTarget context.program declId closureId resultKind
      argumentCode argumentKinds target
  compileClosureCandidateChainFrom
    (compileClosureFallback context declId closureId resultKind argumentCode argumentKinds)
    candidates ++ [.localGet declId]

def getLocal (context : Context) (fvarId : FVarId) :
    Except CompileError (Instruction × AbiKind) :=
  match findLocalKind? context.localKinds fvarId with
  | some kind => .ok (.localGet fvarId, kind)
  | none => .error (.unknownVariable fvarId)

def compileLiteral (result : AbiKind) : LCNF.LitValue → List Instruction
  | .uint8 value => [.i32Const .uint8 (UInt32.ofNat value.toNat)]
  | .uint16 value => [.i32Const .uint16 (UInt32.ofNat value.toNat)]
  | .uint32 value => [.i32Const .uint32 value]
  | .uint64 value => [.i64Const .uint64 value]
  | .usize value => [.i32Const .usize (UInt32.ofNat value.toNat)]
  | value@(.nat _) | value@(.str _) => [.call (.runtime (.literal value result))]

def compileLetValue (context : Context) (decl : LCNF.LetDecl .impure) :
    Except CompileError (List Instruction) := do
  let resultKind ← letValueKind decl
  match decl.value with
  | .lit literal =>
      unless resultKind.acceptsLiteral literal do
        throw (.malformed "literal kind does not match its declaration")
      return compileLiteral resultKind literal
  | .erased => return [.i32Const .erased 0]
  | .proj _ _ _ h => nomatch h
  | .const _ _ _ h => nomatch h
  | .fvar fvarId args =>
      let (function, _) ← getLocal context fvarId
      let (arguments, kinds) ← compileArgs context args
      if args.isEmpty then
        return [function]
      return compileClosureDispatch context decl.fvarId fvarId resultKind arguments kinds
  | .ctor info args =>
      unless constructorTagFitsI32 info do
        throw (.malformed s!"allocated constructor tag {info.cidx} does not fit the i32 tag ABI")
      let (arguments, kinds) ← compileArgs context args
      return arguments ++ [.call (.runtime (.allocCtor info kinds resultKind))]
  | .oproj index fvarId =>
      let (object, _) ← getLocal context fvarId
      return [object, .call (.runtime (.objectProj index resultKind))]
  | .uproj index fvarId =>
      let (object, _) ← getLocal context fvarId
      unless resultKind == .usize do
        throw (.malformed "usize projection must produce USize")
      return [object, .call (.runtime (.usizeProj index))]
  | .sproj width offset fvarId =>
      let (object, _) ← getLocal context fvarId
      return [object, .call (.runtime (.scalarProj width offset resultKind))]
  | .fap name args =>
      let some target := context.program.findDecl? name | throw (.unknownDeclaration name)
      if args.isEmpty && target.params.isEmpty then
        let some targetResultKind := effectiveDeclarationResultKind? target |
          throw (.malformed s!"cached declaration {name} has no value result")
        let some cacheIndex := context.cachedDeclarations.findIdx? (· == name) |
          throw (.malformed s!"missing lazy cache slot for {name}")
        let flagIndex := 2 * cacheIndex
        let valueIndex := flagIndex + 1
        return [
          .globalGet flagIndex .uint32,
          .ifElse
            []
            ([.call (.declaration name),
              .call (.runtime (.cacheSet name targetResultKind)),
              .globalSet valueIndex targetResultKind,
              .i32Const .uint32 1,
              .globalSet flagIndex .uint32]),
          .globalGet valueIndex targetResultKind]
      else
        let (arguments, _) ← compileDeclarationArguments context target args
        return arguments ++ [.call (.declaration name)]
  | .pap name args =>
      let some target := context.program.findDecl? name | throw (.unknownDeclaration name)
      if args.size >= target.params.size then
        throw (.malformed s!"partial application {name} fixes too many parameters")
      let (arguments, kinds) ← compilePartialArguments context target args
      return arguments ++ [
        .call (.runtime (.partialApply name target.params.size args.size kinds resultKind))]
  | .reset count fvarId =>
      let (object, _) ← getLocal context fvarId
      return [object, .call (.runtime (.reset count))]
  | .reuse fvarId info updateHeader args =>
      let (token, _) ← getLocal context fvarId
      let (arguments, kinds) ← compileArgs context args
      return token :: arguments ++
        [.call (.runtime (.reuse info updateHeader kinds resultKind))]
  | .box type fvarId =>
      let (scalar, scalarKind) ← getLocal context fvarId
      let annotationKind ← checkedAbiKind type
      if annotationKind != scalarKind then
        throw (.malformed "box operand type does not match its annotation")
      return [scalar, .call (.runtime (.box scalarKind resultKind))]
  | .unbox fvarId =>
      let (object, _) ← getLocal context fvarId
      return [object, .call (.runtime (.unbox resultKind))]
  | .isShared fvarId =>
      let (object, _) ← getLocal context fvarId
      unless resultKind == .uint8 do
        throw (.malformed "isShared must produce UInt8")
      return [object, .call (.runtime .isShared)]

/-- Transparent compiler equation for a zero-argument call with an allocated
lazy-cache slot. This fixes the exact flag/value layout and miss sequence used
by the adapter and semantic proofs. -/
theorem compileLetValue_fap_cached
    (context : Context) (fvarId : FVarId) (type : Expr) (name : Name)
    (target : LCNF.Decl .impure) (resultKind targetResultKind : AbiKind)
    (cacheIndex : Nat)
    (kindEq : checkedAbiKind type = .ok resultKind)
    (targetEq : context.program.findDecl? name = some target)
    (targetResultEq : effectiveDeclarationResultKind? target = some targetResultKind)
    (paramsEq : target.params.isEmpty = true)
    (cacheEq : context.cachedDeclarations.findIdx? (· == name) = some cacheIndex) :
    compileLetValue context {
      fvarId
      binderName := fvarId.name
      type
      value := .fap name #[] } = .ok [
        .globalGet (2 * cacheIndex) .uint32,
        .ifElse [] [
          .call (.declaration name),
          .call (.runtime (.cacheSet name targetResultKind)),
          .globalSet (2 * cacheIndex + 1) targetResultKind,
          .i32Const .uint32 1,
          .globalSet (2 * cacheIndex) .uint32],
        .globalGet (2 * cacheIndex + 1) targetResultKind] := by
  simp [compileLetValue, letValueKind, kindEq, targetEq, targetResultEq,
    paramsEq, cacheEq]
  rfl

/-- Transparent compiler equation for closure allocation by partial
application. -/
theorem compileLetValue_pap
    (context : Context) (fvarId : FVarId) (type : Expr) (name : Name)
    (args : Array (LCNF.Arg .impure)) (target : LCNF.Decl .impure)
    (resultKind : AbiKind) (argumentCode : List Instruction)
    (argumentKinds : Array AbiKind)
    (kindEq : checkedAbiKind type = .ok resultKind)
    (argumentsEq :
      compilePartialArguments context target args =
        .ok (argumentCode, argumentKinds))
    (targetEq : context.program.findDecl? name = some target)
    (fixedLt : args.size < target.params.size) :
    compileLetValue context {
      fvarId
      binderName := fvarId.name
      type
      value := .pap name args } =
      .ok (argumentCode ++ [
        .call (.runtime (.partialApply name target.params.size args.size
          argumentKinds resultKind))]) := by
  simp [compileLetValue, letValueKind, kindEq, argumentsEq, targetEq,
    Nat.not_le.mpr fixedLt]
  rfl

/-- Transparent compiler equation for nonempty closure application. The
generated trampoline is pure Wasm control flow around semantic metadata and
capture reads; target declarations remain ordinary direct calls. -/
theorem compileLetValue_fvar_dispatch
    (context : Context) (declId closureId : FVarId) (type : Expr)
    (args : Array (LCNF.Arg .impure)) (resultKind closureKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (kindEq : checkedAbiKind type = .ok resultKind)
    (closureEq : getLocal context closureId =
      .ok (.localGet closureId, closureKind))
    (argumentsEq : compileArgs context args = .ok (argumentCode, argumentKinds))
    (nonempty : args.isEmpty = false) :
    compileLetValue context {
      fvarId := declId
      binderName := declId.name
      type
      value := .fvar closureId args } =
      .ok (compileClosureDispatch context declId closureId resultKind
        argumentCode argumentKinds) := by
  simp [compileLetValue, letValueKind, kindEq, closureEq, argumentsEq, nonempty]
  rfl

def compileJump (context : Context) (fvarId : FVarId) (args : Array (LCNF.Arg .impure)) :
    Except CompileError (List Instruction) := do
  let some decl := findJoinPoint? context.joins fvarId | throw (.unknownJoinPoint fvarId)
  if args.size != decl.params.size then
    throw (.arityMismatch decl.params.size args.size)
  let arguments ← (decl.params.zip args).foldlM (init := []) fun instructions pair => do
    let expected ← checkedJoinParamKind decl pair.fst
    let (argument, actual) ←
      match pair.snd, expected with
      | .erased, .object =>
          /-
          `ExpandResetReuse` uses zero as an optional-object sentinel on its
          guarded slow path. `WasmSupported` proves that the corresponding
          join parameter is dead outside the companion `Bool.false` arm.
          Physically the value is still zero; the annotation records the
          local lane selected by that proved source invariant.
          -/
          pure ([.i32Const .object 0], .object)
      | arg@(.fvar fvarId), .object =>
          let compiled@(_, actual) ← compileArg context arg
          if actual == .tobject && guardedObjectJoinParam decl pair.fst then
            /-
            The support gate ties this exact argument to the companion
            `isShared` discriminator's false path. Tagged values report true,
            so the unchanged physical local is a heap object on this path.
            -/
            pure ([.localGetObject fvarId], .object)
          else
            pure compiled
      | arg, _ => compileArg context arg
    unless actual.leanCompatible expected do
      throw (.malformed "jump argument is not Lean-compatible with its join parameter ABI")
    return instructions ++ argument
  let assignments := decl.params.toList.reverse.map fun param => .localSet param.fvarId
  return arguments ++ assignments ++ [.br fvarId]

def compileCaseChainWithM [Monad m] [MonadExceptOf CompileError m]
    (compile : LCNF.Code .impure → m (List Instruction))
    (mode : CaseDiscriminatorMode)
    (discr : FVarId)
    (alts : List (LCNF.Alt .impure)) (fallback : List Instruction) : m (List Instruction) := do
  match alts with
  | [] => return fallback
  | .default _ :: rest => compileCaseChainWithM compile mode discr rest fallback
  | .alt _ _ _ h :: _ => nomatch h
  | .ctorAlt info code :: rest =>
      unless caseConstructorTagFits mode info do
        throw (.malformed s!"constructor tag {info.cidx} does not fit the case discriminator ABI")
      let thenBody ← compile code
      let elseBody ← compileCaseChainWithM compile mode discr rest fallback
      return caseTagTest mode discr info ++ [
        caseTagEq mode, .ifElse thenBody elseBody]

termination_by sizeOf alts

def compileCaseChainWith
    (compile : LCNF.Code .impure → Except CompileError (List Instruction))
    (mode : CaseDiscriminatorMode)
    (discr : FVarId)
    (alts : List (LCNF.Alt .impure)) (fallback : List Instruction) :
    Except CompileError (List Instruction) :=
  compileCaseChainWithM compile mode discr alts fallback

def isDefaultAlt : LCNF.Alt .impure → Bool
  | .default _ => true
  | _ => false

def compileCaseFallbackWithM [Monad m]
    (compile : LCNF.Code .impure → m (List Instruction))
    (alts : List (LCNF.Alt .impure)) : m (List Instruction) := do
  match alts.find? isDefaultAlt with
  | some (.default code) => compile code
  | some (.alt _ _ _ h) => nomatch h
  | some (.ctorAlt _ _) | none => pure [.unreachable]

/--
Proof-transparent partiality for the recursive compiler. `Option.none` is the
least element used by `partial_fixpoint`; every finite compiler result observed
through `compileCode` is an `Except` value inside `some`.
-/
abbrev CompileM (α : Type) := ExceptT CompileError Option α

def liftCompileResult {α : Type} (result : Except CompileError α) : CompileM α :=
  some result

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_compileCaseChainWithM
    {γ : Type} [PartialOrder γ]
    (compile : γ → LCNF.Code .impure → CompileM (List Instruction))
    (mode : CaseDiscriminatorMode) (discr : FVarId)
    (alts : List (LCNF.Alt .impure)) (fallback : List Instruction)
    (hmono : monotone compile) :
    monotone (fun x => compileCaseChainWithM (compile x) mode discr alts fallback) := by
  induction alts with
  | nil =>
      simp only [compileCaseChainWithM]
      apply monotone_const
  | cons alt alts ih =>
      cases alt with
      | alt _ _ _ impossible => nomatch impossible
      | default code =>
          simp only [compileCaseChainWithM]
          exact ih
      | ctorAlt info code =>
          simp only [compileCaseChainWithM]
          by_cases fits : caseConstructorTagFits mode info = true
          · simp only [fits, ↓reduceIte]
            apply monotone_bind
            · apply monotone_apply
              exact hmono
            · apply monotone_of_monotone_apply
              intro thenBody
              apply monotone_bind
              · exact ih
              · apply monotone_const
          · simp [fits]
            apply monotone_const

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_compileCaseFallbackWithM
    {γ : Type} [PartialOrder γ]
    (compile : γ → LCNF.Code .impure → CompileM (List Instruction))
    (alts : List (LCNF.Alt .impure))
    (hmono : monotone compile) :
    monotone (fun x => compileCaseFallbackWithM (compile x) alts) := by
  intro left right less
  unfold compileCaseFallbackWithM
  generalize foundEq : alts.find? isDefaultAlt = found
  cases found with
  | none => exact PartialOrder.rel_refl
  | some alt =>
      cases alt with
      | alt _ _ _ impossible => nomatch impossible
      | ctorAlt info code => exact PartialOrder.rel_refl
      | default code =>
          exact hmono left right less code

def compileCodeCore (context : Context) : LCNF.Code .impure → CompileM (List Instruction)
  | .let decl continuation => do
      let value ← liftCompileResult (compileLetValue context decl)
      let rest ← compileCodeCore context continuation
      return value ++ [.localSet decl.fvarId] ++ rest
  | .fun _ _ h => nomatch h
  | .jp decl continuation => do
      let context := { context with joins := (decl.fvarId, decl) :: context.joins }
      let entry ← compileCodeCore context continuation
      let body ← compileCodeCore context decl.value
      return [.block decl.fvarId entry] ++ body
  | .jmp fvarId args => liftCompileResult (compileJump context fvarId args)
  | .cases cases => do
      let fallback ← compileCaseFallbackWithM (compileCodeCore context) cases.alts.toList
      compileCaseChainWithM (compileCodeCore context)
        (caseDiscriminatorMode context cases.discr) cases.discr cases.alts.toList fallback
  | .return fvarId => do
      let (value, _) ← liftCompileResult (getLocal context fvarId)
      return [value, .ret]
  | .unreach _ => return [.unreachable]
  | .oset fvarId index arg continuation => do
      let (object, _) ← liftCompileResult (getLocal context fvarId)
      let (field, fieldType) ← liftCompileResult (compileArg context arg)
      let rest ← compileCodeCore context continuation
      return object :: field ++ [.call (.runtime (.objectSet index fieldType))] ++ rest
  | .uset fvarId index fieldId continuation => do
      let (object, _) ← liftCompileResult (getLocal context fvarId)
      let (field, _) ← liftCompileResult (getLocal context fieldId)
      let rest ← compileCodeCore context continuation
      return [object, field, .call (.runtime (.usizeSet index))] ++ rest
  | .sset fvarId width offset fieldId _ continuation => do
      let (object, _) ← liftCompileResult (getLocal context fvarId)
      let (field, fieldType) ← liftCompileResult (getLocal context fieldId)
      let rest ← compileCodeCore context continuation
      return [object, field, .call (.runtime (.scalarSet width offset fieldType))] ++ rest
  | .setTag fvarId tag continuation => do
      let (object, _) ← liftCompileResult (getLocal context fvarId)
      let rest ← compileCodeCore context continuation
      return [object, .call (.runtime (.setTag tag))] ++ rest
  | .inc fvarId amount check persistent continuation => do
      let rest ← compileCodeCore context continuation
      if persistent then return rest
      let (object, _) ← liftCompileResult (getLocal context fvarId)
      return [object, .call (.runtime (.inc amount check))] ++ rest
  | .dec fvarId amount check persistent objectFields? continuation => do
      let rest ← compileCodeCore context continuation
      if persistent then return rest
      let (object, _) ← liftCompileResult (getLocal context fvarId)
      return [object, .call (.runtime (.dec amount check objectFields?))] ++ rest
  | .del fvarId continuation => do
      let (object, _) ← liftCompileResult (getLocal context fvarId)
      let rest ← compileCodeCore context continuation
      return [object, .call (.runtime .delete)] ++ rest
partial_fixpoint

def finishCompileResult {α : Type} (result : CompileM α) : Except CompileError α :=
  result.getD (.error (.malformed "recursive compiler produced no result"))

def compileCode (context : Context) (code : LCNF.Code .impure) :
    Except CompileError (List Instruction) :=
  finishCompileResult (compileCodeCore context code)

theorem finishCompileResult_eq_ok_iff {α : Type} {result : CompileM α} {value : α} :
    finishCompileResult result = .ok value ↔ result = some (.ok value) := by
  cases result with
  | none => simp [finishCompileResult]
  | some result =>
      change result = .ok value ↔ some result = some (.ok value)
      exact ⟨congrArg some, Option.some.inj⟩

/-- Transparent one-layer equation for a successfully compiled `let`. -/
theorem compileCode_let
    {context : Context} {decl : LCNF.LetDecl .impure}
    {continuation : LCNF.Code .impure} {valueCode restCode : List Instruction}
    (valueCompiled : compileLetValue context decl = .ok valueCode)
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context (.let decl continuation) =
      .ok (valueCode ++ [.localSet decl.fvarId] ++ restCode) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [valueCompiled, restCore]
  rfl

/-- Transparent successful equation for a source return. -/
theorem compileCode_return
    {context : Context} {fvarId : FVarId} {value : Instruction} {kind : AbiKind}
    (localCompiled : getLocal context fvarId = .ok (value, kind)) :
    compileCode context (.return fvarId) = .ok [value, .ret] := by
  apply finishCompileResult_eq_ok_iff.mpr
  rw [compileCodeCore.eq_def]
  simp only
  rw [localCompiled]
  rfl

/-- Transparent successful equation for source unreachability. -/
@[simp] theorem compileCode_unreach (context : Context) (type : Expr) :
    compileCode context (.unreach type) = .ok [.unreachable] := by
  apply finishCompileResult_eq_ok_iff.mpr
  rw [compileCodeCore.eq_def]
  rfl

theorem compileCode_oset
    {context : Context} {objectId : FVarId} {index : Nat}
    {arg : LCNF.Arg .impure} {continuation : LCNF.Code .impure}
    {objectInstruction : Instruction} {objectKind fieldKind : AbiKind}
    {fieldCode restCode : List Instruction}
    (objectCompiled :
      getLocal context objectId = .ok (objectInstruction, objectKind))
    (fieldCompiled : compileArg context arg = .ok (fieldCode, fieldKind))
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context (.oset objectId index arg continuation) =
      .ok (objectInstruction :: fieldCode ++
        [.call (.runtime (.objectSet index fieldKind))] ++ restCode) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [objectCompiled, fieldCompiled, restCore]
  change some (Except.ok (objectInstruction :: fieldCode ++
    [.call (.runtime (.objectSet index fieldKind))] ++ restCode)) = _
  rfl

theorem compileCode_uset
    {context : Context} {objectId fieldId : FVarId} {index : Nat}
    {continuation : LCNF.Code .impure}
    {objectInstruction fieldInstruction : Instruction}
    {objectKind fieldKind : AbiKind} {restCode : List Instruction}
    (objectCompiled :
      getLocal context objectId = .ok (objectInstruction, objectKind))
    (fieldCompiled :
      getLocal context fieldId = .ok (fieldInstruction, fieldKind))
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context (.uset objectId index fieldId continuation) =
      .ok ([objectInstruction, fieldInstruction,
        .call (.runtime (.usizeSet index))] ++ restCode) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [objectCompiled, fieldCompiled, restCore]
  change some (Except.ok ([objectInstruction, fieldInstruction,
    .call (.runtime (.usizeSet index))] ++ restCode)) = _
  rfl

theorem compileCode_sset
    {context : Context} {objectId fieldId : FVarId} {width offset : Nat}
    {type : Expr} {continuation : LCNF.Code .impure}
    {objectInstruction fieldInstruction : Instruction}
    {objectKind fieldKind : AbiKind} {restCode : List Instruction}
    (objectCompiled :
      getLocal context objectId = .ok (objectInstruction, objectKind))
    (fieldCompiled :
      getLocal context fieldId = .ok (fieldInstruction, fieldKind))
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context (.sset objectId width offset fieldId type continuation) =
      .ok ([objectInstruction, fieldInstruction,
        .call (.runtime (.scalarSet width offset fieldKind))] ++ restCode) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [objectCompiled, fieldCompiled, restCore]
  change some (Except.ok ([objectInstruction, fieldInstruction,
    .call (.runtime (.scalarSet width offset fieldKind))] ++ restCode)) = _
  rfl

theorem compileCode_setTag
    {context : Context} {objectId : FVarId} {tag : Nat}
    {continuation : LCNF.Code .impure}
    {objectInstruction : Instruction} {objectKind : AbiKind}
    {restCode : List Instruction}
    (objectCompiled :
      getLocal context objectId = .ok (objectInstruction, objectKind))
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context (.setTag objectId tag continuation) =
      .ok ([objectInstruction, .call (.runtime (.setTag tag))] ++ restCode) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [objectCompiled, restCore]
  change some (Except.ok ([objectInstruction,
    .call (.runtime (.setTag tag))] ++ restCode)) = _
  rfl

theorem compileCode_inc
    {context : Context} {objectId : FVarId} {amount : Nat} {check : Bool}
    {continuation : LCNF.Code .impure} {objectInstruction : Instruction}
    {objectKind : AbiKind} {restCode : List Instruction}
    (objectCompiled :
      getLocal context objectId = .ok (objectInstruction, objectKind))
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context (.inc objectId amount check false continuation) =
      .ok ([objectInstruction, .call (.runtime (.inc amount check))] ++ restCode) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [restCore, objectCompiled]
  change some (Except.ok ([objectInstruction,
    .call (.runtime (.inc amount check))] ++ restCode)) = _
  rfl

theorem compileCode_inc_persistent
    {context : Context} {objectId : FVarId} {amount : Nat} {check : Bool}
    {continuation : LCNF.Code .impure} {restCode : List Instruction}
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context (.inc objectId amount check true continuation) =
      .ok restCode := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [restCore]
  rfl

theorem compileCode_dec
    {context : Context} {objectId : FVarId} {amount : Nat} {check : Bool}
    {objectFields? : Option Nat} {continuation : LCNF.Code .impure}
    {objectInstruction : Instruction} {objectKind : AbiKind}
    {restCode : List Instruction}
    (objectCompiled :
      getLocal context objectId = .ok (objectInstruction, objectKind))
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context
        (.dec objectId amount check false objectFields? continuation) =
      .ok ([objectInstruction,
        .call (.runtime (.dec amount check objectFields?))] ++ restCode) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [restCore, objectCompiled]
  change some (Except.ok ([objectInstruction,
    .call (.runtime (.dec amount check objectFields?))] ++ restCode)) = _
  rfl

theorem compileCode_dec_persistent
    {context : Context} {objectId : FVarId} {amount : Nat} {check : Bool}
    {objectFields? : Option Nat} {continuation : LCNF.Code .impure}
    {restCode : List Instruction}
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context
        (.dec objectId amount check true objectFields? continuation) =
      .ok restCode := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [restCore]
  rfl

theorem compileCode_delete
    {context : Context} {objectId : FVarId}
    {continuation : LCNF.Code .impure} {objectInstruction : Instruction}
    {objectKind : AbiKind} {restCode : List Instruction}
    (objectCompiled :
      getLocal context objectId = .ok (objectInstruction, objectKind))
    (restCompiled : compileCode context continuation = .ok restCode) :
    compileCode context (.del objectId continuation) =
      .ok ([objectInstruction, .call (.runtime .delete)] ++ restCode) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have restCore : compileCodeCore context continuation = some (.ok restCode) := by
    apply finishCompileResult_eq_ok_iff.mp
    exact restCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [objectCompiled, restCore]
  change some (Except.ok
    ([objectInstruction, .call (.runtime .delete)] ++ restCode)) = _
  rfl

def compileCaseChain (context : Context) (discr : FVarId)
    (alts : List (LCNF.Alt .impure)) (fallback : List Instruction) :
    Except CompileError (List Instruction) :=
  compileCaseChainWith (compileCode context) (caseDiscriminatorMode context discr)
    discr alts fallback

def compileCaseFallback (context : Context) (alts : List (LCNF.Alt .impure)) :
    Except CompileError (List Instruction) :=
  compileCaseFallbackWithM (compileCode context) alts

/--
A successful public fallback selection exposes the corresponding recursive
compiler result. This is the bridge needed to unfold the `.cases` equation
without exposing `Option`-based partiality to downstream proofs.
-/
theorem compileCaseFallbackCore_of_compileCaseFallback
    {context : Context} {alts : List (LCNF.Alt .impure)}
    {fallback : List Instruction}
    (compiled : compileCaseFallback context alts = .ok fallback) :
    compileCaseFallbackWithM (compileCodeCore context) alts =
      some (.ok fallback) := by
  unfold compileCaseFallback at compiled
  unfold compileCaseFallbackWithM at compiled ⊢
  generalize foundEq : alts.find? isDefaultAlt = found at compiled ⊢
  cases found with
  | none =>
      change (.ok [.unreachable] : Except CompileError (List Instruction)) =
        .ok fallback at compiled
      change (some (.ok [.unreachable]) : CompileM (List Instruction)) =
        some (.ok fallback)
      exact congrArg some compiled
  | some alt =>
      cases alt with
      | alt _ _ _ impossible => nomatch impossible
      | ctorAlt info code =>
          change (.ok [.unreachable] : Except CompileError (List Instruction)) =
            .ok fallback at compiled
          change (some (.ok [.unreachable]) : CompileM (List Instruction)) =
            some (.ok fallback)
          exact congrArg some compiled
      | default code =>
          change compileCode context code = .ok fallback at compiled
          change compileCodeCore context code = some (.ok fallback)
          exact finishCompileResult_eq_ok_iff.mp compiled

/--
A successful public constructor chain likewise exposes the recursive compiler
result. Constructor bodies are converted one at a time, so the theorem follows
the executable chain rather than duplicating it in a proof-only definition.
-/
theorem compileCaseChainCore_of_compileCaseChain
    {context : Context} {discr : FVarId}
    {alts : List (LCNF.Alt .impure)} {fallback result : List Instruction}
    (compiled : compileCaseChain context discr alts fallback = .ok result) :
    compileCaseChainWithM (compileCodeCore context)
      (caseDiscriminatorMode context discr) discr alts fallback =
      some (.ok result) := by
  induction alts generalizing result with
  | nil =>
      simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM]
        at compiled ⊢
      exact compiled.symm ▸ rfl
  | cons alt alts ih =>
      cases alt with
      | alt _ _ _ impossible => nomatch impossible
      | default code =>
          rw [compileCaseChainWithM.eq_def]
          apply ih
          change compileCaseChainWithM (compileCode context)
            (caseDiscriminatorMode context discr) discr alts fallback =
            .ok result
          change compileCaseChainWithM (compileCode context)
            (caseDiscriminatorMode context discr) discr
            (.default code :: alts) fallback = .ok result at compiled
          rw [compileCaseChainWithM.eq_def] at compiled
          exact compiled
      | ctorAlt info code =>
          by_cases fits :
              caseConstructorTagFits (caseDiscriminatorMode context discr) info = true
          · cases thenResult : compileCode context code with
            | error error =>
                have fullError :
                    compileCaseChain context discr (.ctorAlt info code :: alts)
                        fallback = .error error := by
                  change compileCaseChainWithM (compileCode context)
                    (caseDiscriminatorMode context discr) discr
                    (.ctorAlt info code :: alts) fallback = .error error
                  rw [compileCaseChainWithM.eq_def]
                  simp only [fits, ↓reduceIte]
                  rw [thenResult]
                  rfl
                rw [fullError] at compiled
                contradiction
            | ok thenBody =>
                cases elseResult : compileCaseChain context discr alts fallback with
                | error error =>
                    have fullError :
                        compileCaseChain context discr
                            (.ctorAlt info code :: alts) fallback = .error error := by
                      change compileCaseChainWithM (compileCode context)
                        (caseDiscriminatorMode context discr) discr
                        (.ctorAlt info code :: alts) fallback = .error error
                      rw [compileCaseChainWithM.eq_def]
                      simp only [fits, ↓reduceIte]
                      rw [thenResult]
                      have elseResult' :
                          compileCaseChainWithM (compileCode context)
                            (caseDiscriminatorMode context discr) discr alts fallback =
                            .error error := elseResult
                      rw [elseResult']
                      rfl
                    rw [fullError] at compiled
                    contradiction
                | ok elseBody =>
                    change compileCaseChainWithM (compileCode context)
                      (caseDiscriminatorMode context discr) discr
                      (.ctorAlt info code :: alts) fallback = .ok result at compiled
                    rw [compileCaseChainWithM.eq_def] at compiled
                    simp only [fits, ↓reduceIte] at compiled
                    rw [thenResult] at compiled
                    have elseResult' :
                        compileCaseChainWithM (compileCode context)
                          (caseDiscriminatorMode context discr) discr alts fallback =
                          .ok elseBody := elseResult
                    rw [elseResult'] at compiled
                    injection compiled with resultEq
                    subst result
                    have thenCore :
                        compileCodeCore context code = some (.ok thenBody) :=
                      finishCompileResult_eq_ok_iff.mp thenResult
                    have elseCore :
                        compileCaseChainWithM (compileCodeCore context)
                          (caseDiscriminatorMode context discr) discr alts fallback =
                          some (.ok elseBody) :=
                      ih elseResult
                    rw [compileCaseChainWithM.eq_def]
                    simp only [fits, ↓reduceIte]
                    rw [thenCore, elseCore]
                    rfl
          · change compileCaseChainWithM (compileCode context)
              (caseDiscriminatorMode context discr) discr
              (.ctorAlt info code :: alts) fallback = .ok result at compiled
            have notFits :
                caseConstructorTagFits (caseDiscriminatorMode context discr) info = false := by
              cases tagFits :
                  caseConstructorTagFits (caseDiscriminatorMode context discr) info with
              | false => rfl
              | true => exact (fits tagFits).elim
            have fullError :
                compileCaseChainWithM (compileCode context)
                    (caseDiscriminatorMode context discr) discr
                    (.ctorAlt info code :: alts) fallback =
                  .error (.malformed
                    s!"constructor tag {info.cidx} does not fit the case discriminator ABI") := by
              rw [compileCaseChainWithM.eq_def]
              simp only [notFits, Bool.false_eq_true, ↓reduceIte]
              rfl
            rw [fullError] at compiled
            contradiction

/-- Transparent successful equation for source constructor cases. -/
theorem compileCode_cases
    {context : Context} {cases : LCNF.Cases .impure}
    {fallback body : List Instruction}
    (fallbackCompiled :
      compileCaseFallback context cases.alts.toList = .ok fallback)
    (bodyCompiled :
      compileCaseChain context cases.discr cases.alts.toList fallback = .ok body) :
    compileCode context (.cases cases) = .ok body := by
  apply finishCompileResult_eq_ok_iff.mpr
  have fallbackCore :=
    compileCaseFallbackCore_of_compileCaseFallback fallbackCompiled
  have bodyCore := compileCaseChainCore_of_compileCaseChain bodyCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [fallbackCore]
  change compileCaseChainWithM (compileCodeCore context)
    (caseDiscriminatorMode context cases.discr) cases.discr
    cases.alts.toList fallback = some (.ok body)
  exact bodyCore

def addUnique [BEq α] (values : Array α) (value : α) : Array α :=
  if values.contains value then values else values.push value

def collectRuntimeOpsFrom (operations : Array RuntimeOp)
    (functions : Array Function) : Array RuntimeOp :=
  let rec collectInstruction
      (state : Array RuntimeOp × Std.HashSet RuntimeOp) :
      Instruction → Array RuntimeOp × Std.HashSet RuntimeOp
    | .call (.runtime operation) =>
        if state.2.contains operation then state
        else (state.1.push operation, state.2.insert operation)
    | .block _ body | .loop _ body => body.foldl collectInstruction state
    | .ifElse thenBody elseBody =>
        elseBody.foldl collectInstruction (thenBody.foldl collectInstruction state)
    | _ => state
  let seen := operations.foldl
    (init := Std.HashSet.emptyWithCapacity (operations.size + functions.size))
    fun seen operation => seen.insert operation
  let state := functions.foldl
    (init := (operations, seen))
    fun state function => function.body.foldl collectInstruction state
  state.1

def collectRuntimeOps (functions : Array Function) : Array RuntimeOp :=
  collectRuntimeOpsFrom #[] functions

/--
Update first-use-ordered runtime-operation metadata after a linker pass removes
operations from existing functions and appends helper functions. This avoids
rescanning the already indexed function prefix after every resident family.
-/
def updateRuntimeOps (operations removed : Array RuntimeOp)
    (helpers : Array Function) : Array RuntimeOp :=
  let removed := removed.foldl
    (init := Std.HashSet.emptyWithCapacity removed.size)
    fun removed operation => removed.insert operation
  collectRuntimeOpsFrom
    (operations.filter fun operation => !removed.contains operation)
    helpers

/--
Proof-visible implementation shared by generic declaration lowering and the
closed-package closure-target path. Correctness proofs unfold this exact
production definition; it is not a separate lowering or application ABI.
-/
def lowerDeclWithClosureCandidates (program : Fir.LeanIR.ImpureProgram)
    (cachedDeclarations : Array Name)
    (closureCandidates? : Option (Array (LCNF.Decl .impure)))
    (decl : LCNF.Decl .impure) :
    Except CompileError (Option Function) := do
  match decl.value with
  | .extern _ => return none
  | .code code =>
      let paramLocals ← addDeclarationParams program decl
      let bodyLocals ← collectLocals [] code
      let bodyLocals ← refineNamedCallLocalKinds program bodyLocals code
      let params := paramLocals.reverse
      let locals := bodyLocals.reverse
      let localKinds := params ++ locals
      let context : Context := {
        program, localKinds, cachedDeclarations, closureCandidates? }
      let body ← compileCode context code
      let results ← match effectiveDeclarationResultKind? decl with
        | some kind => pure #[kind]
        | none =>
            match resultKinds decl.type with
            | .ok results => pure results
            | .error error => throw (.abi error)
      return some {
        name := decl.name
        params := params.toArray
        results
        locals := locals.toArray
        body }

/-- Lower one declaration with generic all-target closure dispatch. -/
def lowerDecl (program : Fir.LeanIR.ImpureProgram)
    (cachedDeclarations : Array Name) (decl : LCNF.Decl .impure) :
    Except CompileError (Option Function) :=
  lowerDeclWithClosureCandidates program cachedDeclarations none decl

/--
Proof-visible whole-module implementation shared by `lower` and
`lowerWithClosureTargets`. Keeping this definition visible lets correctness
proofs recover the exact function, import, initializer, and metadata equations
without duplicating the production traversal.
-/
def lowerWithClosureTargetFilter (program : Fir.LeanIR.ImpureProgram)
    (closureTargets? : Option (Array Name)) : Except CompileError Module := do
  let cachedDeclarations := cachedDeclarationNames program
  let closureCandidates? := closureTargets?.map fun names =>
    program.decls.filter fun target => names.contains target.name
  let declared ← program.decls.filterMapM
    (lowerDeclWithClosureCandidates program cachedDeclarations closureCandidates?)
  let applied := applyFunctions program (closureCandidates?.getD program.decls) declared
  unless program.decls.all fun decl => (applyArity? decl.name).isNone do
    throw (.malformed "a declaration uses the name of a generated apply function")
  let functions := declared ++ applied
  let operations := collectRuntimeOps functions
  unless operations.all RuntimeOp.abiWellFormed do
    throw (.malformed "generated runtime operation violates the semantic ABI")
  let runtimeImports := operations.mapIdx runtimeImport
  let externalImports ← program.decls.filterMapM fun decl =>
    match decl.value with
    | .extern _ => do
        match externalImport decl with
        | .ok import_ => return some import_
        | .error error => throw (.abi error)
    | .code _ => pure none
  let exports := declared.map (·.name)
  return {
    imports := runtimeImports ++ externalImports
    functions
    exports
    initializers := cachedDeclarations
    runtimeOperations := operations
    closureDispatch := collectClosureDispatch operations
    closureDescriptors := collectClosureDescriptors operations }

/-- Lower with generic all-declaration closure dispatch. -/
def lower (program : Fir.LeanIR.ImpureProgram) : Except CompileError Module :=
  lowerWithClosureTargetFilter program none

/--
Lower with closure-application dispatch restricted to a finite declaration
target set. The caller must separately establish that no closure outside this
set can reach a generated closure application.
-/
def lowerWithClosureTargets (program : Fir.LeanIR.ImpureProgram)
    (targets : Array Name) : Except CompileError Module :=
  lowerWithClosureTargetFilter program (some targets)

end Fir.Wasm
