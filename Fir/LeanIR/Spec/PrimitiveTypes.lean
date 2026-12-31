module

public import Fir.LeanIR.Spec.Model

/-!
# Argument types of private primitives

Final Impure LCNF keeps no Lean types: a `Nat` and a `String` both have type
`tobject`. Lean's typing still guarantees that `Nat.add` never receives a string,
and the compiler relies on it without a run-time check. `Request.typed` states
this guarantee for the primitives that FIR implements itself. A run that violates
it is undefined, and the machine stops before it asks the host.
-/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler

variable {a : WordSize}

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
  | ``ByteArray.push => some [.bytes,.any]
  | ``ByteArray.copySlice => some [.bytes,.nat,.bytes,.nat,.nat,.any]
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

/-- A character of the string starts at the position. Lean erases the proof of
this that `String.decodeChar` takes. -/
def decodes (h : Heap a) : List (Value a) → Bool
  | [.object (.heap l),i,_] => match h[l]?, indexOf h i with
    | some { object := .string s, .. }, some k => (s.toByteArray.utf8DecodeChar? k).isSome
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
    (!provedIndex q.name || inRange h q.args.toList) &&
    (q.name != ``String.decodeChar || decodes h q.args.toList))

theorem Request.typed_of_unconditioned {q : Request a} (free : unconditioned a q.name q.publicIO = true)
    (h : Heap a) : q.typed h = true := by
  unfold unconditioned at free
  unfold Request.typed
  cases pub : q.publicIO <;> cases ts : argTypes a q.name <;> simp_all
  have entry : (argTypes a ``String.decodeChar).isSome := rfl
  exact .inl fun is => by simp [← is, ts] at entry

end Fir.LeanIR.Spec
