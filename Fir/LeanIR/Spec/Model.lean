import Fir.Compiler.Target
import Fir.LeanIR.Spec.PanicCore

/-!
# Machine state of Final Impure LCNF

Values, heap, host interface and control state. Everything is parameterized by
the word size `a` of the target.

A location is an index into an append-only array of cells. Freeing a cell marks
it dead and never reuses its location, so a dangling reference is always detected.

Ownership is a matter of the proofs (`HeapWF`), not of the machine. The one trace
of it in the state is the `ResultMode` of a returned value, which no transition
reads.
-/
namespace Fir.LeanIR.Spec

open Lean Lean.Compiler
abbrev USizeVal (a : WordSize) := BitVec a.bits
abbrev Location := Nat
abbrev Decl := LCNF.Decl .impure
abbrev Param := LCNF.Param .impure
abbrev Code := LCNF.Code .impure
abbrev Arg := LCNF.Arg .impure

/-- Unboxed values. A float is its bit pattern, so NaN payloads are exact. -/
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

/-- What a `lean_object*` can be: an immediate number, or the address of a cell. -/
inductive ObjectRef (a : WordSize) where
  | tagged (payload : Nat) (bound : payload ≤ a.maxTaggedPayload)
  | heap (loc : Location)
  deriving DecidableEq, Repr

/-- The value of a variable. `erased` stands for a type, a proof or another
irrelevant term, which C represents by `lean_box(0)`. -/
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

/-- A constructor object. Its word and scalar fields are written after the
allocation: `none` is a word or byte that is not initialized yet. Scalar fields
share one little-endian byte area, as in C. -/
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
  /-- A scalar that does not fit an immediate value. -/
  | boxed (v : ScalarValue a)
  | string (s : String)
  | natural (n : Nat)
  | integer (i : Int)
  | byteArray (b : ByteArray)
  | array (values : Array (Value a))
  /-- An object of the host. The machine only passes it on. -/
  | opaque (name : Name)
  deriving BEq

/-- The values that an object owns. -/
def HeapObject.fields : HeapObject a → Array (Value a)
  | .ctor c => c.objectFields
  | .closure _ _ xs | .array xs => xs
  | _ => #[]

structure HeapCell (a : WordSize) where
  object : HeapObject a
  rc : Nat := 1
  /-- Reachable from a constant of the module. Such a cell is never freed. -/
  persistent : Bool := false
  /-- The count has overflowed. The cell is never freed or exclusive again. -/
  frozen : Bool := false
  /-- False once the cell is freed. -/
  live : Bool := true
  deriving BEq

abbrev Heap (a : WordSize) := Array (HeapCell a)

/-- The only reference to the cell is the one at hand (`lean_is_exclusive`). -/
def HeapCell.exclusive (c : HeapCell a) : Bool :=
  c.live && !c.persistent && !c.frozen && c.rc == 1

/-- How `isShared` answers. A policy can call an exclusive cell shared, and the
program then copies where it could have updated in place. It cannot do the
opposite. The safety theorems hold for every policy; the compiler uses
`stickyRcPolicy`. No other operation consults the policy. -/
structure ExclusivityPolicy (a : WordSize) where
  choose : HeapCell a → Bool
  sound : ∀ c, choose c = true → c.exclusive = true

/-- The exact answer, as in Lean's runtime. -/
def stickyRcPolicy (a : WordSize) : ExclusivityPolicy a :=
  ⟨HeapCell.exclusive, fun _ h => h⟩

def alwaysShared (a : WordSize) : ExclusivityPolicy a :=
  ⟨fun _ => false, by simp⟩

/-- The largest count before a cell freezes: `INT_MAX` in `lean.h`. -/
def maxExactRC : Nat := 2^31 - 1

/-- `lean_inc_n` on an object of one thread. The machine has no other threads. -/
def HeapCell.retain (c : HeapCell a) (n : Nat) : HeapCell a :=
  if !c.live || c.frozen || c.persistent then c
  else if c.rc + n > maxExactRC then { c with frozen := true, rc := maxExactRC + 1 }
  else { c with rc := c.rc + n }

/-- Whether the receiver of a result owns it. -/
inductive ResultMode where
  | owned
  | borrowed
  deriving Inhabited, BEq, DecidableEq, Repr

/-- The array reads that `ExplicitRC.lean` (558–566) replaces by borrowed versions. -/
def resultModeFor (f : Name) : ResultMode :=
  if f == `Array.getInternalBorrowed || f == `Array.get!InternalBorrowed ||
     f == `Array.ugetBorrowed then .borrowed else .owned

/-- What the compiler knows about a declaration beyond its code. -/
structure DeclMeta where
  resultMode : ResultMode := .owned
  initClass : DeclInitClass := .regular
  boxedABI : Bool := false
  /-- For an IO-initialized global, the name of the function producing IO.Result. -/
  initializer? : Option Name := none
  /-- A constant that Lean evaluates at initialization. It must be in `initOrder`.
  In Lean these are the constants that are neither closed terms (`_closed_N`) nor
  simple ground data (`emitDeclInit`). -/
  eager : Bool := false
  /-- Only explicitly listed private primitives may be hidden at comparison. -/
  publicIO : Bool := true
  deriving Inhabited

/-- A captured program. `Module.WF` relates its parts. -/
structure Module where
  program : ImpureProgram
  metaOf : Name → DeclMeta
  /-- The constants and effects to run before the entry, imports first. -/
  initOrder : List Name := []

/-- The declaration can be the target of a closure. An import cannot: Lean
always captures its `_boxed` declaration, which has a body. The runtime stores the
arity of a closure in 16 bits. -/
def boxedABI (d : Decl) : Bool :=
  !d.params.isEmpty && (match d.value with | .code _ => true | .extern _ => false) &&
  d.params.size < 65536 &&
  d.params.all (fun p => !p.borrow && (ImpureType.ofExpr? p.type).any (·.isObjectField)) &&
  (ImpureType.ofExpr? d.type).any (·.isObjectField)

/-- Capture the calling convention from the signature, never the spelling of a name. -/
def Module.ofProgram (p : ImpureProgram) (metadata : Name → DeclMeta := fun _ => {})
    (order : List Name := []) : Module :=
  { program := p, initOrder := order
    metaOf := fun f => { metadata f with boxedABI := (p.findDecl? f).any boxedABI,
                                         resultMode := resultModeFor f } }

/-- The limits of Lean's object header. A constructor without fields is no object:
its tag is the immediate value. -/
def layoutFits (a : WordSize) (lim : ObjectLayoutLimits) (i : LCNF.CtorInfo) : Bool :=
  if i.isRef then
    i.cidx ≤ lim.maxHeapCtorTag && i.size ≤ lim.maxObjectFields &&
      i.usize * a.wordBytes + i.ssize ≤ lim.maxScalarAreaBytes
  else i.cidx ≤ a.maxTaggedPayload

/-- An initializer takes no argument, or only the erased world token. -/
def initSignature (d : Decl) : Bool :=
  d.params.size ≤ 1 && d.params.all fun p => (ImpureType.ofExpr? p.type).any fun t =>
    t == .void || t == .erased

/-- A value with the contents of all objects it reaches, and without locations or
reference counts. A closure shows only the name of its function. -/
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

/-- One external call: the arguments before it, and the result and the state of
the world after it. -/
structure Event (a : WordSize) where
  name : Name
  args : Array (ObservableValue a)
  result : ObservableValue a
  worldAfter : Nat
  /-- The message, if an array read out of bounds has reported a panic. -/
  report? : Option String := none

structure Runtime (a : WordSize) where
  heap : Heap a := #[]
  /-- The constants evaluated so far. -/
  globals : List (Name × Value a) := []
  /-- A token for the state of the outside world, which only the host interprets. -/
  world : Nat := 0
  trace : Array (Event a) := #[]

/-- A call of an external function, with its declaration. -/
structure Request (a : WordSize) where
  name : Name
  params : Array Param
  result : ImpureType
  args : Array (Value a)
  publicIO : Bool
  attr : ExternAttrData
  resultMode : ResultMode := .owned

inductive Reply (a : WordSize) where
  /-- `report?` is the message of a bounds panic, after which Lean continues. -/
  | ok (value : Value a) (heap : Heap a) (world : Nat) (report? : Option String := none)
  /-- The host does not perform the call. -/
  | refuse (reason : String)
  /-- Fatal abort only. Lean's panicCore reports and returns its default. -/
  | panic (message : String)

/-- The host: a function from request, heap and world to a reply. A call is one
step, so the host cannot call back into the program. `Admissible` in `HeapWF`
states what the theorems assume about it. -/
abbrev ExternalOracle (a : WordSize) := Request a → Heap a → Nat → Reply a

abbrev Env (a : WordSize) := List (FVarId × Value a)

/-- A join point with the environment of its definition. A jump runs in that
environment, not in the one of the jump. -/
structure Join (a : WordSize) where
  decl : LCNF.FunDecl .impure
  env : Env a
  joins : List (FVarId × Join a)

/-- The variables and join points in scope of a function body. -/
structure Scope (a : WordSize) where
  env : Env a := []
  joins : List (FVarId × Join a) := []
  /-- The result type of the function. `none` only in states built by hand. -/
  result : Option ImpureType := none

/-- What to do with a returned value. -/
inductive Frame (a : WordSize) where
  /-- Bind it to the variable of a suspended `let`, and continue there. -/
  | bind (scope : Scope a) (var : FVarId) (ty : ImpureType) (tail : Code)
  /-- Apply it to the arguments beyond the arity of the first call. -/
  | apply (extra : Array (Value a))
  /-- Make it persistent. No transition creates this frame; constants use `cache`. -/
  | ground
  /-- Make it persistent and store it as the value of a constant. -/
  | cache (name : Name)
  /-- It ends the initializer of `name`. Continue with `rest`, then the entry. -/
  | init (name : Name) (kind : DeclInitClass) (rest : List Name)
      (entry : Name) (args : Array (Value a))

/-- The current action. A call and a return are actions of their own, so the
machine needs no recursion. -/
inductive Control (a : WordSize) where
  | initialize (rest : List Name) (entry : Name) (args : Array (Value a))
  | call (fn : Name) (args : Array (Value a))
  | apply (fn : Value a) (args : Array (Value a))
  | code (scope : Scope a) (body : Code)
  /-- No transition reads `mode`. It is there for the ownership invariant. -/
  | ret (value : Value a) (mode : ResultMode := .owned)

/-- The machine state. `frames` is the call stack, innermost first. -/
structure State (a : WordSize) where
  control : Control a
  frames : List (Frame a) := []
  rt : Runtime a := {}

abbrev Outcome (a : WordSize) := Fir.Compiler.Behavior (Event a) (ObservableValue a) Empty

end Fir.LeanIR.Spec
