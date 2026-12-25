import Fir.Compiler.Target
import Fir.LeanIR.Spec.PanicCore

/-! The source machine at saveImpure. Locations index an append-only arena.
A dead cell never names a new allocation. Open slots and loans belong to the
proof of well-formedness, never to the execution state. -/
namespace Fir.LeanIR.Spec

open Lean Lean.Compiler
abbrev USizeVal (a : WordSize) := BitVec a.bits
abbrev Location := Nat
abbrev Decl := LCNF.Decl .impure
abbrev Param := LCNF.Param .impure
abbrev Code := LCNF.Code .impure
abbrev Arg := LCNF.Arg .impure

inductive ScalarValue (a : WordSize) where
  | uint8 (v : UInt8)
  | uint16 (v : UInt16)
  | uint32 (v : UInt32)
  | uint64 (v : UInt64)
  | usize (v : USizeVal a)
  | float32 (bits : UInt32)
  | float (bits : UInt64)
  deriving BEq, Repr

variable {a : WordSize}

def ScalarValue.type : ScalarValue a → ScalarType
  | .uint8 _ => .uint8
  | .uint16 _ => .uint16
  | .uint32 _ => .uint32
  | .uint64 _ => .uint64
  | .usize _ => .usize
  | .float32 _ => .float32
  | .float _ => .float

def ScalarValue.bits : ScalarValue a → Nat
  | .uint8 v => v.toNat
  | .uint16 v => v.toNat
  | .uint32 v | .float32 v => v.toNat
  | .uint64 v | .float v => v.toNat
  | .usize v => v.toNat

def ScalarValue.ofBits (n : Nat) : ScalarType → ScalarValue a
  | .uint8 => .uint8 n.toUInt8
  | .uint16 => .uint16 n.toUInt16
  | .uint32 => .uint32 n.toUInt32
  | .uint64 => .uint64 n.toUInt64
  | .usize => .usize (BitVec.ofNat _ n)
  | .float32 => .float32 n.toUInt32
  | .float => .float n.toUInt64

inductive ObjectRef (a : WordSize) where
  | tagged (payload : Nat) (bound : payload ≤ a.maxTaggedPayload)
  | heap (loc : Location)
  deriving DecidableEq, Repr

inductive Value (a : WordSize) where
  | object (ref : ObjectRef a)
  | scalar (v : ScalarValue a)
  | erased
  deriving BEq, Repr

def Value.loc? : Value a → Option Location
  | .object (.heap l) => some l
  | _ => none

structure ConstructorLayout where
  numObjs : Nat
  numUSizes : Nat
  scalarBytes : Nat
  deriving Repr, BEq

structure Constructor (a : WordSize) where
  tag : Nat
  objectFields : Array (Value a)
  usizeFields : Array (Option (USizeVal a))
  scalarBytes : Array (Option UInt8)
  deriving Repr, BEq

def Constructor.layout (c : Constructor a) : ConstructorLayout :=
  ⟨c.objectFields.size, c.usizeFields.size, c.scalarBytes.size⟩

inductive HeapObject (a : WordSize) where
  | ctor (obj : Constructor a)
  | closure (fn : Name) (arity : Nat) (fixed : Array (Value a))
  | boxed (v : ScalarValue a)
  | string (s : String)
  | natural (n : Nat)
  | integer (i : Int)
  | byteArray (b : ByteArray)
  | array (values : Array (Value a))
  | opaque (name : Name)
  deriving BEq

def HeapObject.fields : HeapObject a → Array (Value a)
  | .ctor c => c.objectFields
  | .closure _ _ xs | .array xs => xs
  | _ => #[]

structure HeapCell (a : WordSize) where
  object : HeapObject a
  rc : Nat := 1
  persistent : Bool := false
  frozen : Bool := false
  live : Bool := true
  deriving BEq

abbrev Heap (a : WordSize) := Array (HeapCell a)

def HeapCell.exclusive (c : HeapCell a) : Bool :=
  c.live && !c.persistent && !c.frozen && c.rc == 1

/-- A policy may decline reuse. It cannot license mutation by a shared owner. -/
structure ExclusivityPolicy (a : WordSize) where
  choose : HeapCell a → Bool
  sound : ∀ c, choose c = true → c.exclusive = true

def stickyRcPolicy (a : WordSize) : ExclusivityPolicy a :=
  ⟨HeapCell.exclusive, fun _ h => h⟩

def alwaysShared (a : WordSize) : ExclusivityPolicy a :=
  ⟨fun _ => false, by simp⟩

def maxExactRC : Nat := 2^31 - 1

/-- Single-threaded saturation. A frozen count is not a global root. -/
def HeapCell.retain (c : HeapCell a) (n : Nat) : HeapCell a :=
  if !c.live || c.frozen || c.persistent then c
  else if c.rc + n > maxExactRC then { c with frozen := true, rc := maxExactRC + 1 }
  else { c with rc := c.rc + n }

inductive ResultMode where
  | owned
  | borrowed
  deriving Inhabited, BEq, DecidableEq, Repr

/-- ExplicitRC.lean 558–564 rewrites exactly these array reads. -/
def resultModeFor (f : Name) : ResultMode :=
  if f == `Array.getInternalBorrowed || f == `Array.get!InternalBorrowed ||
     f == `Array.ugetBorrowed then .borrowed else .owned

structure DeclMeta where
  resultMode : ResultMode := .owned
  initClass : DeclInitClass := .regular
  boxedABI : Bool := false
  /-- For an IO-initialized global, the name of the function producing IO.Result. -/
  initializer? : Option Name := none
  /-- Eager module constants use the same persistent storage as lazy closed terms,
  but must be evaluated in initOrder before they can be read. -/
  eager : Bool := false
  /-- Only explicitly listed private primitives may be hidden at comparison. -/
  publicIO : Bool := true
  deriving Inhabited

/-- Supplied by capture. Initialization order includes imports before local declarations. -/
structure Module where
  program : ImpureProgram
  metaOf : Name → DeclMeta
  initOrder : List Name := []

/-- Deep, immutable observations. Opaque values and closures reveal only their tag. -/
inductive ObservableValue (a : WordSize) where
  | tagged (p : Nat)
  | scalar (s : ScalarValue a)
  | erased
  | ctor (tag : Nat) (fields : List (ObservableValue a))
      (words : Array (Option (USizeVal a))) (bytes : Array (Option UInt8))
  | array (xs : List (ObservableValue a))
  | closure (fn : Name)
  | opaque (name : Name)
  | string (s : String)
  | natural (n : Nat)
  | integer (i : Int)
  | byteArray (b : ByteArray)

structure Event (a : WordSize) where
  name : Name
  args : Array (ObservableValue a)
  result : ObservableValue a
  worldAfter : Nat
  report? : Option String := none

structure Runtime (a : WordSize) where
  heap : Heap a := #[]
  globals : List (Name × Value a) := []
  world : Nat := 0
  trace : Array (Event a) := #[]

structure Request (a : WordSize) where
  name : Name
  params : Array Param
  result : ImpureType
  args : Array (Value a)
  publicIO : Bool
  attr : ExternAttrData
  resultMode : ResultMode := .owned

inductive Reply (a : WordSize) where
  /-- A leaf can report a recoverable bounds panic and still return a value. -/
  | ok (value : Value a) (heap : Heap a) (world : Nat) (report? : Option String := none)
  | refuse (reason : String)
  /-- Fatal abort only. Lean's panicCore reports and returns its default. -/
  | panic (message : String)

/-- Deterministic leaf interface. Admissibility is a separate semantic obligation in HeapWF. -/
abbrev ExternalOracle (a : WordSize) := Request a → Heap a → Nat → Reply a

abbrev Env (a : WordSize) := List (FVarId × Value a)

structure Join (a : WordSize) where
  decl : LCNF.FunDecl .impure
  env : Env a
  joins : List (FVarId × Join a)

structure Scope (a : WordSize) where
  env : Env a := []
  joins : List (FVarId × Join a) := []
  /-- Present on entry to a declaration. Lexical jumps keep this obligation. -/
  result : Option ImpureType := none

inductive Frame (a : WordSize) where
  | bind (scope : Scope a) (var : FVarId) (ty : ImpureType) (tail : Code)
  | apply (extra : Array (Value a))
  | ground
  | cache (name : Name)
  | init (name : Name) (kind : DeclInitClass) (rest : List Name)
      (entry : Name) (args : Array (Value a))

inductive Control (a : WordSize) where
  | initialize (rest : List Name) (entry : Name) (args : Array (Value a))
  | call (fn : Name) (args : Array (Value a))
  | apply (fn : Value a) (args : Array (Value a))
  | code (scope : Scope a) (body : Code)
  | ret (value : Value a) (mode : ResultMode := .owned)

structure State (a : WordSize) where
  control : Control a
  frames : List (Frame a) := []
  rt : Runtime a := {}

abbrev Outcome (a : WordSize) := Fir.Compiler.Behavior (Event a) (ObservableValue a) Empty

end Fir.LeanIR.Spec
