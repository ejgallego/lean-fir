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

/-- The Lean type of an argument, as far as a representation can contradict
it. The parameter types already fix scalars and erased arguments. -/
inductive ArgType where
  | any
  | nat
  /-- A number below a bound whose proof is erased, or part of the type. -/
  | below (bound : Nat)
  | int
  | string
  | bytes
  | array

/-- The number that an index argument stands for. -/
def indexOf (h : Heap a) : Value a → Option Nat
  | .object (.tagged n _) => some n
  | .scalar (.usize i) => some i.toNat
  | .object (.heap l) => match h[l]? with
    | some { object := .natural n, .. } => some n
    | _ => none
  | _ => none

/-- Liveness is no matter of types. The ownership invariant provides it. -/
def ArgType.admits (h : Heap a) (v : Value a) : ArgType → Bool
  | .any => true
  | .nat => kind fun | none | some (.natural _) => true | _ => false
  | .below bound => match indexOf h v with
    | some n => n < bound
    | none => false
  | .int => kind fun | none | some (.integer _) => true | _ => false
  | .string => kind fun | some (.string _) => true | _ => false
  | .bytes => kind fun | some (.byteArray _) => true | _ => false
  | .array => kind fun | some (.array _) => true | _ => false
where
  /-- `none` is an immediate object. -/
  kind (ok : Option (HeapObject a) → Bool) : Bool :=
    match v with
    | .object (.tagged ..) => ok none
    | .object (.heap l) => match h[l]? with
      | some c => ok (some c.object)
      | none => false
    | _ => false

/-- The arguments of Lean's private primitives. A name without an entry has no
condition. An operation on scalars needs none, since the parameter types fix
them. A new primitive that takes an object needs an entry. -/
def argTypes (a : WordSize) : Name → Option (List ArgType)
  | ``Nat.add | ``Nat.sub | ``Nat.mul | ``Nat.div | ``Nat.mod | ``Nat.pow | ``Nat.land | ``Nat.lor
  | ``Nat.shiftLeft | ``Nat.shiftRight | ``Nat.decEq | ``Nat.decLt | ``Nat.decLe => some [.nat,.nat]
  | ``Nat.log2 | ``Int.ofNat | ``Int.negSucc
  | ``UInt8.ofNat | ``UInt16.ofNat | ``UInt32.ofNat | ``UInt64.ofNat | ``USize.ofNat
  | ``ByteArray.emptyWithCapacity => some [.nat]
  | ``Int.natAbs | ``Int.neg => some [.int]
  | ``Int.add | ``Int.sub | ``Int.mul | ``Int.decEq | ``Int.decLt | ``Int.decLe => some [.int,.int]
  | ``UInt8.ofBitVec => some [.below (2^8)]
  | ``UInt32.ofBitVec => some [.below (2^32)]
  | ``UInt64.ofBitVec => some [.below (2^64)]
  | ``UInt8.ofNatLT => some [.below (2^8),.any]
  | ``UInt32.ofNatLT => some [.below (2^32),.any]
  | ``UInt64.ofNatLT => some [.below (2^64),.any]
  | ``USize.ofNatLT => some [.below (2^a.bits),.any]
  | ``String.decEq | ``String.decidableLT | ``String.compare => some [.string,.string]
  | ``String.length | ``String.utf8ByteSize => some [.string]
  | ``String.Pos.Raw.get | ``String.Pos.Raw.next | ``String.Pos.Raw.prev
  | ``String.Pos.Raw.isValid => some [.string,.nat]
  | ``String.Pos.Raw.extract => some [.string,.nat,.nat]
  | ``ByteArray.size => some [.bytes]
  | ``ByteArray.get => some [.bytes,.nat,.any]
  | ``ByteArray.uget => some [.bytes,.any,.any]
  | ``String.getUTF8Byte | ``String.decodeChar => some [.string,.nat,.any]
  | `Array.size | `Array.usize => some [.any,.array]
  | `Array.mkEmpty | `Array.emptyWithCapacity => some [.any,.nat]
  | `Array.push => some [.any,.array,.any]
  | `Array.getInternal | `Array.getInternalBorrowed => some [.any,.array,.nat,.any]
  | `Array.uget | `Array.ugetBorrowed => some [.any,.array,.any,.any]
  | `Array.get!Internal | `Array.get!InternalBorrowed => some [.any,.any,.array,.nat]
  | _ => none

/-- The number of elements that an index of the value may name. -/
def lengthOf (h : Heap a) : Value a → Option Nat
  | .object (.heap l) => match h[l]? with
    | some { object := .array xs, .. } => some xs.size
    | some { object := .byteArray b, .. } => some b.size
    | some { object := .string s, .. } => some s.utf8ByteSize
    | _ => none
  | _ => none

/-- Reads whose last argument is a proof that the index is in range. Lean
erases the proof, so the values alone must satisfy it. -/
def provedIndex (f : Name) : Bool :=
  f == `Array.getInternal || f == `Array.getInternalBorrowed ||
    f == `Array.uget || f == `Array.ugetBorrowed ||
    f == ``ByteArray.get || f == ``ByteArray.uget || f == ``String.getUTF8Byte

/-- An array read has the erased element type in front. -/
def inRange (h : Heap a) : List (Value a) → Bool
  | [_,xs,i,_] | [xs,i,_] => match lengthOf h xs, indexOf h i with
    | some n, some k => k < n
    | _, _ => false
  | _ => false

/-- A primitive without a condition on its arguments. -/
def unconditioned (a : WordSize) (f : Name) (publicIO : Bool) : Bool :=
  publicIO || ((argTypes a f).isNone && !provedIndex f)

/-- The arguments have the types that Lean gives to the primitive. A public
request has no condition: its host is arbitrary. -/
def Request.typed (q : Request a) (h : Heap a) : Bool :=
  q.publicIO ||
    ((match argTypes a q.name with
      | none => true
      | some ts => ts.length == q.args.size && (ts.zip q.args.toList).all fun (t,v) => t.admits h v) &&
    (!provedIndex q.name || inRange h q.args.toList))

theorem Request.typed_of_unconditioned {q : Request a} (free : unconditioned a q.name q.publicIO = true)
    (h : Heap a) : q.typed h = true := by
  unfold unconditioned at free
  unfold Request.typed
  cases pub : q.publicIO <;> cases ts : argTypes a q.name <;> simp_all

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
