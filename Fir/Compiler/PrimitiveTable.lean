module

public import Fir.Compiler.LeafPrimitives
public import Fir.LeanIR.FloatPrimitives
import all Fir.LeanIR.FloatPrimitives

@[expose] public section

set_option autoImplicit false

/-!
# The table of private primitives

Each entry applies a Lean function to the contents of its arguments. `leafPrimitives` supplies the ownership and purity laws.

An owned argument may be a scalar or an immediate value, not a heap object: the
primitive would have to release it. Arrays, whose elements refer to other
objects, are not covered either.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract

/-! ## Lean types as contents -/

/-- How a 32-bit target shows a Lean value to a leaf primitive. -/
class Leaf (α : Type) where
  read : Content → Option α
  give : α → Content
  read_give : ∀ x, read (give x) = some x
  allowed : ∀ x, answerable (give x) = true

instance : Leaf Nat where
  read
    | .tagged n _ | .leaf (.natural n) => some n
    | _ => none
  give n := if h : n ≤ WordSize.bits32.maxTaggedPayload then .tagged n h else .leaf (.natural n)
  read_give n := by
    by_cases h : n ≤ WordSize.bits32.maxTaggedPayload
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
  allowed n := by
    split
    · rfl
    · next big => simpa [answerable] using big

theorem smallInt_bound (i : Int) :
    WordSize.bits32.encodeSmallIntPayload i ≤ WordSize.bits32.maxTaggedPayload := by
  simp only [WordSize.encodeSmallIntPayload, WordSize.maxTaggedPayload]
  omega

instance : Leaf Int where
  read
    | .tagged n _ => some (WordSize.bits32.decodeSmallIntPayload n)
    | .leaf (.integer i) => some i
    | _ => none
  give i := if WordSize.bits32.isSmallInt i then .tagged _ (smallInt_bound i) else .leaf (.integer i)
  read_give i := by
    by_cases small : WordSize.bits32.isSmallInt i = true
    · rw [ite_eq_left small]
      have range : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true small
      simp only [WordSize.encodeSmallIntPayload, WordSize.decodeSmallIntPayload, Option.some.injEq]
      by_cases low : (i % 2 ^ 31).toNat < 2 ^ 30
      · refine (ite_eq_left low).trans ?_
        simp only [Int.ofNat_eq_natCast]
        omega
      · refine (ite_eq_right low).trans ?_
        simp only [Int.ofNat_eq_natCast]
        omega
    · rw [ite_eq_right small]
  allowed i := by
    split
    · rfl
    · next big => simpa [answerable] using big

instance : Leaf Bool where
  read
    | .scalar (.uint8 0) => some false
    | .scalar (.uint8 1) => some true
    | _ => none
  give b := .scalar (.uint8 (if b then 1 else 0))
  read_give b := by cases b <;> rfl
  allowed _ := rfl

instance : Leaf Ordering where
  read
    | .scalar (.uint8 0) => some .lt
    | .scalar (.uint8 1) => some .eq
    | .scalar (.uint8 2) => some .gt
    | _ => none
  give o := .scalar (.uint8 (match o with | .lt => 0 | .eq => 1 | .gt => 2))
  read_give o := by cases o <;> rfl
  allowed _ := rfl

instance : Leaf UInt8 where
  read | .scalar (.uint8 v) => some v | _ => none
  give v := .scalar (.uint8 v)
  read_give _ := rfl
  allowed _ := rfl

instance : Leaf UInt16 where
  read | .scalar (.uint16 v) => some v | _ => none
  give v := .scalar (.uint16 v)
  read_give _ := rfl
  allowed _ := rfl

instance : Leaf UInt32 where
  read | .scalar (.uint32 v) => some v | _ => none
  give v := .scalar (.uint32 v)
  read_give _ := rfl
  allowed _ := rfl

instance : Leaf UInt64 where
  read | .scalar (.uint64 v) => some v | _ => none
  give v := .scalar (.uint64 v)
  read_give _ := rfl
  allowed _ := rfl

/-- `USize` on the target. Lean's own type has the width of the compiling host. -/
abbrev Word := BitVec 32

instance : Leaf Word where
  read | .scalar (.usize v) => some v | _ => none
  give v := .scalar (.usize v)
  read_give _ := rfl
  allowed _ := rfl

instance : Leaf Char where
  read
    | .scalar (.uint32 v) => if h : v.isValidChar then some ⟨v, h⟩ else none
    | _ => none
  give c := .scalar (.uint32 c.val)
  read_give c := by simp [c.valid]
  allowed _ := rfl

instance : Leaf String where
  read | .leaf (.string s) => some s | _ => none
  give s := .leaf (.string s)
  read_give _ := rfl
  allowed _ := rfl

instance : Leaf ByteArray where
  read | .leaf (.byteArray b) => some b | _ => none
  give b := .leaf (.byteArray b)
  read_give _ := rfl
  allowed _ := rfl

instance : Leaf String.Pos.Raw where
  read c := (Leaf.read c : Option Nat).map (⟨·⟩)
  give p := Leaf.give p.byteIdx
  read_give p := by simp [Leaf.read_give]
  allowed p := Leaf.allowed p.byteIdx

/-- An erased argument, such as a proof. -/
structure Gone where

instance : Leaf Gone where
  read | .erased | .tagged .. => some {} | _ => none
  give _ := .erased
  read_give _ := rfl
  allowed _ := rfl

section Functions
variable {α β γ δ ε ζ : Type} [Leaf α] [Leaf β] [Leaf γ] [Leaf δ] [Leaf ε] [Leaf ζ]

def fn1? (f : α → Option β) : List Content → Option Content
  | [x] => do return Leaf.give (← f (← Leaf.read x))
  | _ => none

def fn2? (f : α → β → Option γ) : List Content → Option Content
  | [x, y] => do return Leaf.give (← f (← Leaf.read x) (← Leaf.read y))
  | _ => none

def fn3? (f : α → β → γ → Option δ) : List Content → Option Content
  | [x, y, z] => do return Leaf.give (← f (← Leaf.read x) (← Leaf.read y) (← Leaf.read z))
  | _ => none

def fn1 (f : α → β) := fn1? fun x => some (f x)
def fn2 (f : α → β → γ) := fn2? fun x y => some (f x y)
def fn3 (f : α → β → γ → δ) := fn3? fun x y z => some (f x y z)

theorem fn1_give (f : α → β) (x : α) : fn1 f [Leaf.give x] = some (Leaf.give (f x)) := by
  simp [fn1, fn1?, Leaf.read_give]

theorem fn2_give (f : α → β → γ) (x : α) (y : β) :
    fn2 f [Leaf.give x, Leaf.give y] = some (Leaf.give (f x y)) := by
  simp [fn2, fn2?, Leaf.read_give]

end Functions

/-! ## The table -/

/-- A function with a bound on its number, whose proof is erased. -/
def below (bound : Nat) {β : Type} (f : Nat → β) (n : Nat) (_ : Gone) : Option β :=
  if n < bound then some (f n) else none

def natTable : Name → Option (List Content → Option Content)
  | ``Nat.add => fn2 Nat.add
  | ``Nat.sub => fn2 Nat.sub
  | ``Nat.mul => fn2 Nat.mul
  | ``Nat.div => fn2 Nat.div
  | ``Nat.mod => fn2 Nat.mod
  | ``Nat.pow => fn2 Nat.pow
  | ``Nat.land => fn2 Nat.land
  | ``Nat.lor => fn2 Nat.lor
  | ``Nat.shiftLeft => fn2 Nat.shiftLeft
  | ``Nat.shiftRight => fn2 Nat.shiftRight
  | ``Nat.log2 => fn1 Nat.log2
  | ``Nat.decEq => fn2 fun x y : Nat => decide (x = y)
  | ``Nat.decLt => fn2 fun x y : Nat => decide (x < y)
  | ``Nat.decLe => fn2 fun x y : Nat => decide (x ≤ y)
  | _ => none

def intTable : Name → Option (List Content → Option Content)
  | ``Int.ofNat => fn1 Int.ofNat
  | ``Int.negSucc => fn1 Int.negSucc
  | ``Int.natAbs => fn1 Int.natAbs
  | ``Int.neg => fn1 Int.neg
  | ``Int.add => fn2 Int.add
  | ``Int.sub => fn2 Int.sub
  | ``Int.mul => fn2 Int.mul
  | ``Int.decEq => fn2 fun x y : Int => decide (x = y)
  | ``Int.decLt => fn2 fun x y : Int => decide (x < y)
  | ``Int.decLe => fn2 fun x y : Int => decide (x ≤ y)
  | _ => none

def byteTable : Name → Option (List Content → Option Content)
  | ``UInt8.ofBitVec => fn1? fun n : Nat => if n < 2 ^ 8 then some (UInt8.ofNat n) else none
  | ``UInt8.toBitVec => fn1 UInt8.toNat
  | ``UInt8.ofNat => fn1 UInt8.ofNat
  | ``UInt8.ofNatLT => fn2? (below (2 ^ 8) UInt8.ofNat)
  | ``UInt8.toNat => fn1 UInt8.toNat
  | ``UInt8.toUInt32 => fn1 UInt8.toUInt32
  | ``UInt8.toUInt64 => fn1 UInt8.toUInt64
  | ``UInt8.toUSize => fn1 fun x : UInt8 => (x.toBitVec.setWidth 32 : Word)
  | ``UInt8.decEq => fn2 fun x y : UInt8 => decide (x = y)
  | ``UInt8.decLt => fn2 fun x y : UInt8 => decide (x < y)
  | ``UInt8.decLe => fn2 fun x y : UInt8 => decide (x ≤ y)
  | ``UInt8.shiftRight => fn2 UInt8.shiftRight
  | ``UInt8.land => fn2 UInt8.land
  | ``UInt8.lor => fn2 UInt8.lor
  | ``UInt16.ofNat => fn1 UInt16.ofNat
  | ``UInt16.toNat => fn1 UInt16.toNat
  | ``UInt16.toUInt8 => fn1 UInt16.toUInt8
  | ``UInt16.toUInt32 => fn1 UInt16.toUInt32
  | ``UInt16.toUInt64 => fn1 UInt16.toUInt64
  | ``UInt16.decLt => fn2 fun x y : UInt16 => decide (x < y)
  | ``UInt16.shiftLeft => fn2 UInt16.shiftLeft
  | ``UInt16.shiftRight => fn2 UInt16.shiftRight
  | ``UInt16.land => fn2 UInt16.land
  | ``UInt16.lor => fn2 UInt16.lor
  | ``UInt16.xor => fn2 UInt16.xor
  | _ => none

def word32Table : Name → Option (List Content → Option Content)
  | ``UInt32.ofBitVec => fn1? fun n : Nat => if n < 2 ^ 32 then some (UInt32.ofNat n) else none
  | ``UInt32.ofNat => fn1 UInt32.ofNat
  | ``UInt32.ofNatLT => fn2? (below (2 ^ 32) UInt32.ofNat)
  | ``UInt32.toNat => fn1 UInt32.toNat
  | ``UInt32.toUInt8 => fn1 UInt32.toUInt8
  | ``UInt32.toUInt16 => fn1 UInt32.toUInt16
  | ``UInt32.toUInt64 => fn1 UInt32.toUInt64
  | ``UInt32.toUSize => fn1 fun x : UInt32 => (x.toBitVec : Word)
  | ``UInt32.add => fn2 UInt32.add
  | ``UInt32.sub => fn2 UInt32.sub
  | ``UInt32.mul => fn2 UInt32.mul
  | ``UInt32.land => fn2 UInt32.land
  | ``UInt32.lor => fn2 UInt32.lor
  | ``UInt32.xor => fn2 UInt32.xor
  | ``UInt32.shiftLeft => fn2 UInt32.shiftLeft
  | ``UInt32.shiftRight => fn2 UInt32.shiftRight
  | ``UInt32.decEq => fn2 fun x y : UInt32 => decide (x = y)
  | ``UInt32.decLt => fn2 fun x y : UInt32 => decide (x < y)
  | ``UInt32.decLe => fn2 fun x y : UInt32 => decide (x ≤ y)
  | _ => none

def word64Table : Name → Option (List Content → Option Content)
  | ``UInt64.ofBitVec => fn1? fun n : Nat => if n < 2 ^ 64 then some (UInt64.ofNat n) else none
  | ``UInt64.ofNat => fn1 UInt64.ofNat
  | ``UInt64.ofNatLT => fn2? (below (2 ^ 64) UInt64.ofNat)
  | ``UInt64.toNat => fn1 UInt64.toNat
  | ``UInt64.toUInt8 => fn1 UInt64.toUInt8
  | ``UInt64.toUInt16 => fn1 UInt64.toUInt16
  | ``UInt64.toUSize => fn1 fun x : UInt64 => (x.toBitVec.setWidth 32 : Word)
  | ``UInt64.add => fn2 UInt64.add
  | ``UInt64.sub => fn2 UInt64.sub
  | ``UInt64.mul => fn2 UInt64.mul
  | ``UInt64.mod => fn2 UInt64.mod
  | ``UInt64.land => fn2 UInt64.land
  | ``UInt64.lor => fn2 UInt64.lor
  | ``UInt64.xor => fn2 UInt64.xor
  | ``UInt64.shiftLeft => fn2 UInt64.shiftLeft
  | ``UInt64.shiftRight => fn2 UInt64.shiftRight
  | ``UInt64.complement => fn1 UInt64.complement
  | ``UInt64.decEq => fn2 fun x y : UInt64 => decide (x = y)
  | ``UInt64.decLt => fn2 fun x y : UInt64 => decide (x < y)
  | _ => none

/-- The runtime ignores Unit. Its tagged representation (normally zero)
and an erased argument both convey no data. Use the target width. -/
def platformNumBits (arch : WordSize) := fn1 fun _ : Gone => arch.bits

def usizeTable : Name → Option (List Content → Option Content)
  | `System.Platform.getNumBits => some (platformNumBits .bits32)
  | ``USize.ofNat => fn1 fun n : Nat => (BitVec.ofNat 32 n : Word)
  | ``USize.ofNatLT => fn2? (below (2 ^ 32) fun n => (BitVec.ofNat 32 n : Word))
  | ``USize.toNat => fn1 fun x : Word => x.toNat
  | ``USize.toUInt32 => fn1 fun x : Word => UInt32.ofBitVec x
  | ``USize.add => fn2 fun x y : Word => x + y
  | ``USize.sub => fn2 fun x y : Word => x - y
  | ``USize.mod => fn2 fun x y : Word => x % y
  | ``USize.land => fn2 fun x y : Word => x &&& y
  | ``USize.complement => fn1 fun x : Word => ~~~x
  | ``USize.shiftLeft => fn2 fun x y : Word => x <<< (y % 32#32)
  | ``USize.shiftRight => fn2 fun x y : Word => x >>> (y % 32#32)
  | ``USize.decEq => fn2 fun x y : Word => decide (x = y)
  | ``USize.decLt => fn2 fun x y : Word => decide (x < y)
  | ``USize.decLe => fn2 fun x y : Word => decide (x ≤ y)
  | ``USize.repr => fn1 fun x : Word => x.toNat.repr
  | _ => none

def stringTable : Name → Option (List Content → Option Content)
  | ``String.decEq => fn2 fun x y : String => decide (x = y)
  | ``String.decidableLT => fn2 fun x y : String => decide (x < y)
  | ``String.compare => fn2 String.compare
  | ``String.length => fn1 String.length
  | ``String.utf8ByteSize => fn1 String.utf8ByteSize
  | ``String.Pos.Raw.get => fn2 String.Pos.Raw.get
  | ``String.Pos.Raw.next => fn2 String.Pos.Raw.next
  | ``String.Pos.Raw.prev => fn2 String.Pos.Raw.prev
  | ``String.Pos.Raw.isValid => fn2 String.Pos.Raw.isValid
  | ``String.Pos.Raw.extract => fn3 String.Pos.Raw.extract
  | ``String.getUTF8Byte => fn3? fun (s : String) (p : String.Pos.Raw) (_ : Gone) =>
      if h : p < s.rawEndPos then some (s.getUTF8Byte p h) else none
  | ``String.decodeChar => fn3? fun (s : String) (i : Nat) (_ : Gone) =>
      if h : (s.toByteArray.utf8DecodeChar? i).isSome = true then some (s.decodeChar i h) else none
  | ``ByteArray.size => fn1 ByteArray.size
  | ``ByteArray.get => fn3? fun (b : ByteArray) (i : Nat) (_ : Gone) =>
      if h : i < b.size then some (b.get i h) else none
  | ``ByteArray.uget => fn3? fun (b : ByteArray) (i : Word) (_ : Gone) =>
      if h : i.toNat < b.size then some (b.get i.toNat h) else none
  | _ => none

instance : Leaf FloatPrimitives.Bits where
  read | .scalar (.float x) => some ⟨x⟩ | _ => none
  give x := .scalar (.float x.val)
  read_give _ := rfl
  allowed _ := rfl

/-- The same constructor determines the argument decoder, result encoder and
resident signature. In particular a raw word cannot be passed as a float. -/
def floatFunction : FloatPrimitives.Meaning → List Content → Option Content
  | .fromWord f => fn1 f
  | .toWord f => fn1 f
  | .unary f => fn1 f
  | .binary f => fn2 f
  | .decision f => fn2 f

def leafTable (f : Name) : Option (List Content → Option Content) :=
  natTable f <|> intTable f <|> byteTable f <|> word32Table f <|> word64Table f <|>
    usizeTable f <|> stringTable f <|>
    (FloatPrimitives.find? f).map (fun op => floatFunction op.entry.meaning)

/-- Check the actual dispatch, including possible shadowing by earlier families. -/
theorem leafTable_float (op : FloatPrimitives.Op) :
    leafTable op.entry.name = some (floatFunction op.entry.meaning) := by
  unfold leafTable
  rw [FloatPrimitives.find_entry]
  cases op <;> rfl

def scalarPrimitives : Primitives := leafPrimitives fun f args => do (← leafTable f) args

/-- This table is pure in every memory, also outside the calls of the machine. -/
theorem scalar_pure (q : Request .bits32) (ys : Array (Value .bits32)) (h k : Heap .bits32)
    (w z : Nat) (related : TraceRel (Same h k) q.args ys) :
    match scalarPrimitives.meaning q h w, scalarPrimitives.meaning { q with args := ys } k z with
    | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = w ∧ z' = z
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False :=
  leaf_pure _ q ys h k w z related

/-- On two strings that the caller lends, the table agrees with the earlier meaning
of `String.decEq`, for which the target proof exists. -/
theorem scalar_stringDecEq {q : Request .bits32} {h h' : Heap .bits32} {w w' : Nat}
    {v : Value .bits32} {r : Option String}
    (ok : stringDecEqPrimitives.meaning q h w = .ok v h' w' r) :
    scalarPrimitives.meaning q h w = .ok v h' w' r := by
  change stringDecEqMeaning q h w = _ at ok
  unfold stringDecEqMeaning at ok
  split at ok
  · next shape =>
    split at ok
    · next left right pair =>
      cases ok
      simp only [stringEqRequestShape, Bool.and_eq_true, decide_eq_true_eq] at shape
      obtain ⟨⟨⟨name, result⟩, mode⟩, params⟩ := shape
      obtain ⟨p, p', eq, lent, lent'⟩ := stringPairParams_sound params
      obtain ⟨i, j, c, d, args, ci, dj, cl, dl, cs, ds⟩ := stringPair_sound pair
      have entry : leafTable q.name = some (fn2 fun x y : String => decide (x = y)) := by
        rw [name]; rfl
      have read : contents h q.args = some [.leaf (.string left), .leaf (.string right)] := by
        simp [contents, args, content, ci, dj, cl, dl, cs, ds, isLeaf]
      have all : allLent q.params q.args = true := by
        simp [allLent, eq, args, lent, lent']
      have value : fn2 (fun x y : String => decide (x = y)) [.leaf (.string left), .leaf (.string right)] =
          some (.scalar (.uint8 (if left == right then 1 else 0))) := by
        rw [show ((Content.leaf (.string left)) = Leaf.give left) from rfl,
          show ((Content.leaf (.string right)) = Leaf.give right) from rfl, fn2_give]
        simp [Leaf.give]
      change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
      unfold leafMeaning
      simp only [all, mode, read, entry]
      simp [value, answerable, build, result, Value.matchesType, ScalarValue.type]
      rfl
    · cases ok
  · cases ok

end Fir.Compiler.Primitives
