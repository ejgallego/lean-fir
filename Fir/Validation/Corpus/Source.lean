module

public import Fir.Validation.Protocol
public import Init.Data.Ord.String

@[expose] public section

namespace Fir.Validation.Corpus

/-!
Source-level fixtures shared by the native oracle and candidate backends.

The functions in `Source` are deliberately small, but each non-trivial helper is
marked `noinline` so the final impure LCNF retains the operation that its case is
intended to exercise.  The native oracle calls these exact declarations; expected
answers are not stored in the corpus.
-/

namespace NativeEffects

private initialize effectLog : IO.Ref (Array EffectEvent) ← IO.mkRef #[]

private def byteArrayDatum (value : ByteArray) : ValidationDatum :=
  .bytes (value.data.map (UInt8.toNat ·))

@[no_expose] def reset : IO Unit :=
  effectLog.set #[]

@[no_expose] def take : IO (Array EffectEvent) :=
  effectLog.modifyGet fun effects => (effects, #[])

@[no_expose] unsafe def recordImpl (value : Nat) : Nat :=
  unsafeBaseIO do
    let result := value + 1
    effectLog.modify (·.push {
      operation := "validation.record"
      args := #[.nat value]
      result := some (.nat result) })
    return result

@[no_expose] unsafe def recordByteArrayImpl (value : ByteArray) (byte : UInt8) : ByteArray :=
  unsafeBaseIO do
    let argument := byteArrayDatum value
    let result := value.set! 0 byte
    let resultDatum := byteArrayDatum result
    effectLog.modify (·.push {
      operation := "validation.recordByteArray"
      args := #[argument, .bits 8 (UInt64.ofNat byte.toNat)]
      result := some resultDatum })
    return result

end NativeEffects

namespace Source

def litNat : Nat :=
  42

def idNat (x : Nat) : Nat :=
  x

def branchNat (b : Bool) : Nat :=
  if b then 1 else 0

def pairFirst (p : Nat × Nat) : Nat :=
  p.1

@[noinline]
def directTarget (x : Nat) : Nat :=
  x

def directCall (x : Nat) : Nat :=
  directTarget x

@[noinline]
def firstNat (x _y : Nat) : Nat :=
  x

@[noinline]
def applyNat (f : Nat → Nat) (x : Nat) : Nat :=
  f x

def capturedPartial (captured x : Nat) : Nat :=
  applyNat (firstNat captured) x

@[noinline]
def selectCapturedBool (captured : Bool) (_x : Nat) : Nat :=
  if captured then 1 else 0

def capturedBoolPartial (captured : Bool) (x : Nat) : Nat :=
  applyNat (selectCapturedBool captured) x

@[noinline]
def firstGeneric {α : Type} (captured _value : α) : α :=
  captured

@[noinline]
def applyGeneric {α : Type} (f : α → α) (value : α) : α :=
  f value

def capturedUInt8Partial (captured value : UInt8) : UInt8 :=
  applyGeneric (firstGeneric captured) value

def capturedUInt16Partial (captured value : UInt16) : UInt16 :=
  applyGeneric (firstGeneric captured) value

def capturedUInt32Partial (captured value : UInt32) : UInt32 :=
  applyGeneric (firstGeneric captured) value

def capturedUInt64Partial (captured value : UInt64) : UInt64 :=
  applyGeneric (firstGeneric captured) value

def capturedUSizePartial (captured value : USize) : USize :=
  applyGeneric (firstGeneric captured) value

def capturedInt8Partial (captured value : Int8) : Int8 :=
  applyGeneric (firstGeneric captured) value

def capturedInt16Partial (captured value : Int16) : Int16 :=
  applyGeneric (firstGeneric captured) value

def capturedInt32Partial (captured value : Int32) : Int32 :=
  applyGeneric (firstGeneric captured) value

def capturedInt64Partial (captured value : Int64) : Int64 :=
  applyGeneric (firstGeneric captured) value

def capturedISizePartial (captured value : ISize) : ISize :=
  applyGeneric (firstGeneric captured) value

@[noinline]
def lastOr (fallback : Nat) : List Nat → Nat
  | [] => fallback
  | x :: xs => lastOr x xs

def recursiveTraversal (xs : List Nat) : Nat :=
  lastOr 0 xs

def localTailControl (xs : List Nat) : Nat :=
  let rec loop : List Nat → Nat → Nat
    | [], acc => acc
    | x :: tail, _ => loop tail x
  loop xs 0

def largeNat : Nat :=
  18446744073709551616

def idNatList (xs : List Nat) : List Nat :=
  xs

def idUInt8List (xs : List UInt8) : List UInt8 :=
  xs

def idUInt8Array (xs : Array UInt8) : Array UInt8 :=
  xs

def idBoolArray (xs : Array Bool) : Array Bool :=
  xs

def idFloatArray (xs : Array Float) : Array Float :=
  xs

@[noinline]
def uint8ArrayGet (xs : Array UInt8) (index : Nat) : UInt8 :=
  xs[index]!

@[noinline]
def floatArrayGet (xs : Array Float) (index : Nat) : Float :=
  xs[index]!

@[noinline]
def floatArrayWithCapacity (capacity : Nat) (value : Float) : Array Float :=
  (Array.emptyWithCapacity capacity).push value

@[noinline]
def floatArrayUSize (xs : Array Float) : USize :=
  xs.usize

@[noinline]
def floatArrayUGet (xs : Array Float) (index : USize) : Float :=
  if h : index.toNat < xs.size then
    xs.uget index h
  else
    Float.ofBits 0

@[noinline]
def floatArrayUSetUnique
    (xs : Array Float) (index : USize) (replacement : Float) : Array Float :=
  if h : index.toNat < xs.size then
    xs.uset index replacement h
  else
    xs

@[noinline]
def uint8ArraySetUnique (xs : Array UInt8) : Array UInt8 :=
  xs.set! 0 255

@[noinline]
def uint8ArraySetShared (xs : Array UInt8) : Array UInt8 × Array UInt8 :=
  let updated := xs.set! 2 255
  (xs, updated)

@[noinline]
def floatArraySetUnique (xs : Array Float) (replacement : Float) : Array Float :=
  xs.set! 0 replacement

@[noinline]
def floatArraySetShared
    (xs : Array Float) (replacement : Float) : Array Float × Array Float :=
  let updated := xs.set! 0 replacement
  (xs, updated)

/-!
Retain a repeated-child Array across a copy-on-write replacement, then project
and mutate its surviving child. The child occurs twice in `original` and once
in `updated`, so both an under-retain while copying the Array and an
over-release while replacing its first slot become observable at the result
boundary.
-/
structure RepeatedByteArrayChildArrayInput where
  outside : ByteArray
  values : Array ByteArray

@[noinline]
def repeatedByteArrayChildArraySetShared
    (input : RepeatedByteArrayChildArrayInput) (replacement : ByteArray) :
    Array ByteArray × Array ByteArray × ByteArray :=
  let original := input.values
  let source := input.outside
  let updated := original.set! 0 replacement
  let changed := source.set! 0 42
  (original, updated, changed)

@[noinline]
def floatArrayPushUnique (xs : Array Float) (value : Float) : Array Float :=
  xs.push value

@[noinline]
def floatArrayPushShared
    (xs : Array Float) (value : Float) : Array Float × Array Float :=
  let updated := xs.push value
  (xs, updated)

@[noinline]
def floatArrayPopUnique (xs : Array Float) : Array Float :=
  xs.pop

@[noinline]
def floatArrayPopShared (xs : Array Float) : Array Float × Array Float :=
  let updated := xs.pop
  (xs, updated)

@[noinline]
def floatArrayReplicate (count : Nat) (value : Float) : Array Float :=
  Array.replicate count value

@[noinline]
def floatArraySwapUnique (xs : Array Float) : Array Float :=
  if h : 1 < xs.size then
    xs.swap 0 1 (Nat.zero_lt_of_lt h) h
  else
    xs

@[noinline]
def floatArraySwapShared (xs : Array Float) : Array Float × Array Float :=
  let updated := if h : 1 < xs.size then
      xs.swap 0 1 (Nat.zero_lt_of_lt h) h
    else
      xs
  (xs, updated)

@[noinline]
def floatListToArray (xs : List Float) : Array Float :=
  Array.mk xs

@[noinline]
def floatListToArrayShared (xs : List Float) : List Float × Array Float :=
  (xs, Array.mk xs)

@[noinline]
def floatArrayToList (xs : Array Float) : List Float :=
  xs.toList

@[noinline]
def floatArrayToListShared (xs : Array Float) : Array Float × List Float :=
  (xs, xs.toList)

def firstUInt8List : List UInt8 → UInt8
  | value :: _ => value
  | [] => 0

def firstBoolList : List Bool → Bool
  | value :: _ => value
  | [] => false

def firstFloatList : List Float → Float
  | value :: _ => value
  | [] => Float.ofBits 0

def optionBoolValue : Option Bool → Bool
  | some value => value
  | none => false

def someUInt64 (value : UInt64) : Option UInt64 :=
  some value

/-- Keep the generic argument live across the call by returning it.
The caller releases its original reference after the call, then unboxes
and releases the returned reference. -/
@[noinline, nospecialize]
def passBoxedGeneric {α : Type} (value : α) : α :=
  value

def roundTripBoxedUInt64 (value : UInt64) : UInt64 :=
  passBoxedGeneric value

def roundTripBoxedUSize (value : USize) : USize :=
  passBoxedGeneric value

def okFloat (value : Float) : Except String Float :=
  .ok value

def classifyNatList (xs : List Nat) : UInt64 :=
  match xs with
  | [] => 0
  | _ :: _ => 1

def hasNatListElements (xs : List Nat) : Bool :=
  match xs with
  | [] => false
  | _ :: _ => true

def idString (value : String) : String :=
  value

@[noinline]
def stringLength (value : String) : Nat :=
  String.Internal.length value

@[noinline]
def stringUtf8ByteSize (value : String) : Nat :=
  value.utf8ByteSize

@[noinline]
def stringPosOfNonBmp (value : String) : Nat :=
  (String.Internal.posOf value '😀').byteIdx

@[noinline]
def stringOffsetOfPos (value : String) (position : Nat) : Nat :=
  String.Internal.offsetOfPos value ⟨position⟩

@[noinline]
def stringNext (value : String) (position : Nat) : Nat :=
  (String.Internal.next value ⟨position⟩).byteIdx

@[noinline]
def stringExtract (value : String) (beginPos endPos : Nat) : String :=
  String.Internal.extract value ⟨beginPos⟩ ⟨endPos⟩

@[noinline]
def stringAppend (left right : String) : String :=
  String.Internal.append left right

@[noinline]
def stringAppendShared (left right : String) : String × String :=
  let result := String.Internal.append left right
  (left, result)

@[noinline]
def stringAppendSelfShared (value : String) : String × String :=
  let result := String.Internal.append value value
  (value, result)

/-!
A nullary declaration returns a heap owner with two heap children. Lean marks
the complete reachable graph persistent when it publishes the declaration
cache. Reusing the declaration after an ownership-sensitive String operation
therefore distinguishes recursive cache persistence from a shallow cached
root.
-/
structure CachedHeapOwner where
  text : String
  payload : Nat

@[noinline]
def cachedHeapOwner : CachedHeapOwner :=
  { text := "cached\nα🙂", payload := 18446744073709551616 }

@[noinline]
def cachedHeapOwnerChildReuse
    (mutate : Bool) : CachedHeapOwner × String × CachedHeapOwner :=
  let first := cachedHeapOwner
  let child := first.text
  let result := if mutate then String.Internal.append child "!" else child
  let second := cachedHeapOwner
  (first, result, second)

/-!
The cached owner below contains the same heap child in both String fields. The
consumer retains one projected alias outside the owner, optionally mutates the
other, and then reads the nullary declaration again. This makes recursive cache
persistence, repeated-child ownership, and copy-on-write preservation jointly
observable.
-/
structure CachedSharedStringOwner where
  left : String
  right : String
  payload : Nat

@[noinline]
def cachedSharedStringOwner : CachedSharedStringOwner :=
  let child := "cached-shared\nα🙂"
  { left := child, right := child, payload := 18446744073709551616 }

@[noinline]
def cachedSharedStringDagReuse
    (mutate : Bool) :
    CachedSharedStringOwner × String × String × CachedSharedStringOwner :=
  let first := cachedSharedStringOwner
  let outside := first.left
  let selected := first.right
  let result := if mutate then String.Internal.append selected "!" else selected
  let second := cachedSharedStringOwner
  (first, outside, result, second)

/-!
This cached owner repeats one generic UInt8 Array child. Retaining one
projection while conditionally mutating the sibling makes recursive
persistence, copy-on-write behavior, and reference-count fidelity observable
before the cache is read again.
-/
structure CachedSharedUInt8ArrayOwner where
  left : Array UInt8
  right : Array UInt8
  payload : Nat

@[noinline]
def cachedSharedUInt8ArrayOwner : CachedSharedUInt8ArrayOwner :=
  let data : Array UInt8 :=
    ((((Array.emptyWithCapacity 4).push 0).push 127).push 128).push 255
  { left := data, right := data, payload := 18446744073709551616 }

@[noinline]
def cachedSharedUInt8ArrayDagReuse
    (mutate : Bool) :
    CachedSharedUInt8ArrayOwner × Array UInt8 × Array UInt8 ×
      CachedSharedUInt8ArrayOwner :=
  let first := cachedSharedUInt8ArrayOwner
  let outside := first.left
  let selected := first.right
  let result := if mutate then selected.set! 2 255 else selected
  let second := cachedSharedUInt8ArrayOwner
  (first, outside, result, second)

/-- Lean compiles the constructor `ByteArray.mk` to a runtime call that consumes the array. -/
@[noinline]
def byteArrayPack (bytes : Array UInt8) : ByteArray :=
  ⟨bytes⟩

@[noinline]
def byteArrayPackShared (bytes : Array UInt8) : Array UInt8 × ByteArray :=
  (bytes, ⟨bytes⟩)

/-- With a large enough `capacity` the packed array has more room than elements. -/
@[noinline]
def byteArrayPackPushed (capacity : Nat) (first second : UInt8) : ByteArray :=
  ⟨((Array.emptyWithCapacity capacity).push first).push second⟩

/-- `cachedSharedUInt8ArrayOwner` with a `ByteArray` child, which source code packs itself. -/
structure CachedSharedByteArrayOwner where
  left : ByteArray
  right : ByteArray
  payload : Nat

@[noinline]
def cachedSharedByteArrayOwner : CachedSharedByteArrayOwner :=
  let data : Array UInt8 :=
    ((((Array.emptyWithCapacity 4).push 0).push 127).push 128).push 255
  let child : ByteArray := ⟨data⟩
  { left := child, right := child, payload := 18446744073709551616 }

@[noinline]
def cachedSharedByteArrayCopyOnWrite (index : Nat) :
    CachedSharedByteArrayOwner × ByteArray × ByteArray × CachedSharedByteArrayOwner :=
  let first := cachedSharedByteArrayOwner
  let outside := first.left
  let result := first.right.set! index 255
  let second := cachedSharedByteArrayOwner
  (first, outside, result, second)

@[noinline]
def stringPushnNonBmp (source : String) (count : Nat) : String :=
  String.Internal.pushn source '😀' count

@[noinline]
def stringPushnNonBmpShared (source : String) (count : Nat) : String × String :=
  let result := String.Internal.pushn source '😀' count
  (source, result)

@[noinline]
def stringDecEq (left right : String) : Bool :=
  decide (left = right)

@[noinline]
def stringDecLt (left right : String) : Bool :=
  decide (left < right)

@[noinline]
def stringCompareClassify (left right : String) : Nat :=
  match String.compare left right with
  | .lt => 0
  | .eq => 1
  | .gt => 2

@[noinline]
def addInt8 (left right : Int8) : Int8 :=
  Int8.add left right

@[noinline]
def subInt8 (left right : Int8) : Int8 :=
  Int8.sub left right

@[noinline]
def mulInt8 (left right : Int8) : Int8 :=
  Int8.mul left right

@[noinline]
def divInt8 (left right : Int8) : Int8 :=
  Int8.div left right

@[noinline]
def modInt8 (left right : Int8) : Int8 :=
  Int8.mod left right

@[noinline]
def landInt8 (left right : Int8) : Int8 :=
  Int8.land left right

@[noinline]
def lorInt8 (left right : Int8) : Int8 :=
  Int8.lor left right

@[noinline]
def xorInt8 (left right : Int8) : Int8 :=
  Int8.xor left right

@[noinline]
def shiftLeftInt8 (value count : Int8) : Int8 :=
  Int8.shiftLeft value count

@[noinline]
def shiftRightInt8 (value count : Int8) : Int8 :=
  Int8.shiftRight value count

@[noinline]
def complementInt8 (value : Int8) : Int8 :=
  Int8.complement value

@[noinline]
def negInt8 (value : Int8) : Int8 :=
  Int8.neg value

@[noinline]
def absInt8 (value : Int8) : Int8 :=
  Int8.abs value

@[noinline]
def decideInt8Eq (left right : Int8) : Bool :=
  decide (left = right)

@[noinline]
def decideInt8Lt (left right : Int8) : Bool :=
  decide (left < right)

@[noinline]
def decideInt8Le (left right : Int8) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToInt8 (value : Nat) : Int8 :=
  Int8.ofNat value

@[noinline]
def intToInt8 (value : Int) : Int8 :=
  Int8.ofInt value

@[noinline]
def int8ToInt (value : Int8) : Int :=
  Int8.toInt value

@[noinline]
def addInt16 (left right : Int16) : Int16 :=
  Int16.add left right

@[noinline]
def subInt16 (left right : Int16) : Int16 :=
  Int16.sub left right

@[noinline]
def mulInt16 (left right : Int16) : Int16 :=
  Int16.mul left right

@[noinline]
def divInt16 (left right : Int16) : Int16 :=
  Int16.div left right

@[noinline]
def modInt16 (left right : Int16) : Int16 :=
  Int16.mod left right

@[noinline]
def landInt16 (left right : Int16) : Int16 :=
  Int16.land left right

@[noinline]
def lorInt16 (left right : Int16) : Int16 :=
  Int16.lor left right

@[noinline]
def xorInt16 (left right : Int16) : Int16 :=
  Int16.xor left right

@[noinline]
def shiftLeftInt16 (value count : Int16) : Int16 :=
  Int16.shiftLeft value count

@[noinline]
def shiftRightInt16 (value count : Int16) : Int16 :=
  Int16.shiftRight value count

@[noinline]
def complementInt16 (value : Int16) : Int16 :=
  Int16.complement value

@[noinline]
def negInt16 (value : Int16) : Int16 :=
  Int16.neg value

@[noinline]
def absInt16 (value : Int16) : Int16 :=
  Int16.abs value

@[noinline]
def decideInt16Eq (left right : Int16) : Bool :=
  decide (left = right)

@[noinline]
def decideInt16Lt (left right : Int16) : Bool :=
  decide (left < right)

@[noinline]
def decideInt16Le (left right : Int16) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToInt16 (value : Nat) : Int16 :=
  Int16.ofNat value

@[noinline]
def intToInt16 (value : Int) : Int16 :=
  Int16.ofInt value

@[noinline]
def int16ToInt (value : Int16) : Int :=
  Int16.toInt value

@[noinline]
def int8ToInt16 (value : Int8) : Int16 :=
  Int8.toInt16 value

@[noinline]
def int16ToInt8 (value : Int16) : Int8 :=
  Int16.toInt8 value

@[noinline]
def addInt32 (left right : Int32) : Int32 :=
  Int32.add left right

@[noinline]
def subInt32 (left right : Int32) : Int32 :=
  Int32.sub left right

@[noinline]
def mulInt32 (left right : Int32) : Int32 :=
  Int32.mul left right

@[noinline]
def divInt32 (left right : Int32) : Int32 :=
  Int32.div left right

@[noinline]
def modInt32 (left right : Int32) : Int32 :=
  Int32.mod left right

@[noinline]
def landInt32 (left right : Int32) : Int32 :=
  Int32.land left right

@[noinline]
def lorInt32 (left right : Int32) : Int32 :=
  Int32.lor left right

@[noinline]
def xorInt32 (left right : Int32) : Int32 :=
  Int32.xor left right

@[noinline]
def shiftLeftInt32 (value count : Int32) : Int32 :=
  Int32.shiftLeft value count

@[noinline]
def shiftRightInt32 (value count : Int32) : Int32 :=
  Int32.shiftRight value count

@[noinline]
def complementInt32 (value : Int32) : Int32 :=
  Int32.complement value

@[noinline]
def negInt32 (value : Int32) : Int32 :=
  Int32.neg value

@[noinline]
def absInt32 (value : Int32) : Int32 :=
  Int32.abs value

@[noinline]
def decideInt32Eq (left right : Int32) : Bool :=
  decide (left = right)

@[noinline]
def decideInt32Lt (left right : Int32) : Bool :=
  decide (left < right)

@[noinline]
def decideInt32Le (left right : Int32) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToInt32 (value : Nat) : Int32 :=
  Int32.ofNat value

@[noinline]
def intToInt32 (value : Int) : Int32 :=
  Int32.ofInt value

@[noinline]
def int32ToInt (value : Int32) : Int :=
  Int32.toInt value

@[noinline]
def int8ToInt32 (value : Int8) : Int32 :=
  Int8.toInt32 value

@[noinline]
def int16ToInt32 (value : Int16) : Int32 :=
  Int16.toInt32 value

@[noinline]
def int32ToInt8 (value : Int32) : Int8 :=
  Int32.toInt8 value

@[noinline]
def int32ToInt16 (value : Int32) : Int16 :=
  Int32.toInt16 value

@[noinline]
def addInt64 (left right : Int64) : Int64 :=
  Int64.add left right

@[noinline]
def subInt64 (left right : Int64) : Int64 :=
  Int64.sub left right

@[noinline]
def mulInt64 (left right : Int64) : Int64 :=
  Int64.mul left right

@[noinline]
def divInt64 (left right : Int64) : Int64 :=
  Int64.div left right

@[noinline]
def modInt64 (left right : Int64) : Int64 :=
  Int64.mod left right

@[noinline]
def landInt64 (left right : Int64) : Int64 :=
  Int64.land left right

@[noinline]
def lorInt64 (left right : Int64) : Int64 :=
  Int64.lor left right

@[noinline]
def xorInt64 (left right : Int64) : Int64 :=
  Int64.xor left right

@[noinline]
def shiftLeftInt64 (value count : Int64) : Int64 :=
  Int64.shiftLeft value count

@[noinline]
def shiftRightInt64 (value count : Int64) : Int64 :=
  Int64.shiftRight value count

@[noinline]
def complementInt64 (value : Int64) : Int64 :=
  Int64.complement value

@[noinline]
def negInt64 (value : Int64) : Int64 :=
  Int64.neg value

@[noinline]
def absInt64 (value : Int64) : Int64 :=
  Int64.abs value

@[noinline]
def decideInt64Eq (left right : Int64) : Bool :=
  decide (left = right)

@[noinline]
def decideInt64Lt (left right : Int64) : Bool :=
  decide (left < right)

@[noinline]
def decideInt64Le (left right : Int64) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToInt64 (value : Nat) : Int64 :=
  Int64.ofNat value

@[noinline]
def intToInt64 (value : Int) : Int64 :=
  Int64.ofInt value

@[noinline]
def int64ToInt (value : Int64) : Int :=
  Int64.toInt value

@[noinline]
def int8ToInt64 (value : Int8) : Int64 :=
  Int8.toInt64 value

@[noinline]
def int16ToInt64 (value : Int16) : Int64 :=
  Int16.toInt64 value

@[noinline]
def int32ToInt64 (value : Int32) : Int64 :=
  Int32.toInt64 value

@[noinline]
def int64ToInt8 (value : Int64) : Int8 :=
  Int64.toInt8 value

@[noinline]
def int64ToInt16 (value : Int64) : Int16 :=
  Int64.toInt16 value

@[noinline]
def int64ToInt32 (value : Int64) : Int32 :=
  Int64.toInt32 value

@[noinline]
def addISize (left right : ISize) : ISize :=
  ISize.add left right

@[noinline]
def subISize (left right : ISize) : ISize :=
  ISize.sub left right

@[noinline]
def mulISize (left right : ISize) : ISize :=
  ISize.mul left right

@[noinline]
def divISize (left right : ISize) : ISize :=
  ISize.div left right

@[noinline]
def modISize (left right : ISize) : ISize :=
  ISize.mod left right

@[noinline]
def landISize (left right : ISize) : ISize :=
  ISize.land left right

@[noinline]
def lorISize (left right : ISize) : ISize :=
  ISize.lor left right

@[noinline]
def xorISize (left right : ISize) : ISize :=
  ISize.xor left right

@[noinline]
def shiftLeftISize (value count : ISize) : ISize :=
  ISize.shiftLeft value count

@[noinline]
def shiftRightISize (value count : ISize) : ISize :=
  ISize.shiftRight value count

@[noinline]
def complementISize (value : ISize) : ISize :=
  ISize.complement value

@[noinline]
def negISize (value : ISize) : ISize :=
  ISize.neg value

@[noinline]
def absISize (value : ISize) : ISize :=
  ISize.abs value

@[noinline]
def decideISizeEq (left right : ISize) : Bool :=
  decide (left = right)

@[noinline]
def decideISizeLt (left right : ISize) : Bool :=
  decide (left < right)

@[noinline]
def decideISizeLe (left right : ISize) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToISize (value : Nat) : ISize :=
  ISize.ofNat value

@[noinline]
def intToISize (value : Int) : ISize :=
  ISize.ofInt value

@[noinline]
def isizeToInt (value : ISize) : Int :=
  ISize.toInt value

@[noinline]
def int8ToISize (value : Int8) : ISize :=
  Int8.toISize value

@[noinline]
def int16ToISize (value : Int16) : ISize :=
  Int16.toISize value

@[noinline]
def int32ToISize (value : Int32) : ISize :=
  Int32.toISize value

@[noinline]
def int64ToISize (value : Int64) : ISize :=
  Int64.toISize value

@[noinline]
def isizeToInt8 (value : ISize) : Int8 :=
  ISize.toInt8 value

@[noinline]
def isizeToInt16 (value : ISize) : Int16 :=
  ISize.toInt16 value

@[noinline]
def isizeToInt32 (value : ISize) : Int32 :=
  ISize.toInt32 value

@[noinline]
def isizeToInt64 (value : ISize) : Int64 :=
  ISize.toInt64 value

def idUInt8 (value : UInt8) : UInt8 :=
  value

def idUInt16 (value : UInt16) : UInt16 :=
  value

@[noinline]
def addUInt8 (left right : UInt8) : UInt8 :=
  UInt8.add left right

@[noinline]
def subUInt8 (left right : UInt8) : UInt8 :=
  UInt8.sub left right

@[noinline]
def mulUInt8 (left right : UInt8) : UInt8 :=
  UInt8.mul left right

@[noinline]
def divUInt8 (left right : UInt8) : UInt8 :=
  UInt8.div left right

@[noinline]
def modUInt8 (left right : UInt8) : UInt8 :=
  UInt8.mod left right

@[noinline]
def landUInt8 (left right : UInt8) : UInt8 :=
  UInt8.land left right

@[noinline]
def lorUInt8 (left right : UInt8) : UInt8 :=
  UInt8.lor left right

@[noinline]
def xorUInt8 (left right : UInt8) : UInt8 :=
  UInt8.xor left right

@[noinline]
def shiftLeftUInt8 (value count : UInt8) : UInt8 :=
  UInt8.shiftLeft value count

@[noinline]
def shiftRightUInt8 (value count : UInt8) : UInt8 :=
  UInt8.shiftRight value count

@[noinline]
def complementUInt8 (value : UInt8) : UInt8 :=
  UInt8.complement value

@[noinline]
def negUInt8 (value : UInt8) : UInt8 :=
  UInt8.neg value

@[noinline]
def decideUInt8Eq (left right : UInt8) : Bool :=
  decide (left = right)

@[noinline]
def decideUInt8Lt (left right : UInt8) : Bool :=
  decide (left < right)

@[noinline]
def decideUInt8Le (left right : UInt8) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToUInt8 (value : Nat) : UInt8 :=
  UInt8.ofNat value

@[noinline]
def uint8ToNat (value : UInt8) : Nat :=
  UInt8.toNat value

@[noinline]
def uint8ToUInt16 (value : UInt8) : UInt16 :=
  UInt8.toUInt16 value

@[noinline]
def uint8ToUInt32 (value : UInt8) : UInt32 :=
  UInt8.toUInt32 value

@[noinline]
def uint8ToUInt64 (value : UInt8) : UInt64 :=
  UInt8.toUInt64 value

@[noinline]
def uint8ToUSize (value : UInt8) : USize :=
  UInt8.toUSize value

@[noinline]
def addUInt16 (left right : UInt16) : UInt16 :=
  UInt16.add left right

@[noinline]
def subUInt16 (left right : UInt16) : UInt16 :=
  UInt16.sub left right

@[noinline]
def mulUInt16 (left right : UInt16) : UInt16 :=
  UInt16.mul left right

@[noinline]
def divUInt16 (left right : UInt16) : UInt16 :=
  UInt16.div left right

@[noinline]
def modUInt16 (left right : UInt16) : UInt16 :=
  UInt16.mod left right

@[noinline]
def landUInt16 (left right : UInt16) : UInt16 :=
  UInt16.land left right

@[noinline]
def lorUInt16 (left right : UInt16) : UInt16 :=
  UInt16.lor left right

@[noinline]
def xorUInt16 (left right : UInt16) : UInt16 :=
  UInt16.xor left right

@[noinline]
def shiftLeftUInt16 (value count : UInt16) : UInt16 :=
  UInt16.shiftLeft value count

@[noinline]
def shiftRightUInt16 (value count : UInt16) : UInt16 :=
  UInt16.shiftRight value count

@[noinline]
def complementUInt16 (value : UInt16) : UInt16 :=
  UInt16.complement value

@[noinline]
def negUInt16 (value : UInt16) : UInt16 :=
  UInt16.neg value

@[noinline]
def decideUInt16Eq (left right : UInt16) : Bool :=
  decide (left = right)

@[noinline]
def decideUInt16Lt (left right : UInt16) : Bool :=
  decide (left < right)

@[noinline]
def decideUInt16Le (left right : UInt16) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToUInt16 (value : Nat) : UInt16 :=
  UInt16.ofNat value

@[noinline]
def uint16ToNat (value : UInt16) : Nat :=
  UInt16.toNat value

@[noinline]
def uint16ToUInt8 (value : UInt16) : UInt8 :=
  UInt16.toUInt8 value

@[noinline]
def uint16ToUInt32 (value : UInt16) : UInt32 :=
  UInt16.toUInt32 value

@[noinline]
def uint16ToUInt64 (value : UInt16) : UInt64 :=
  UInt16.toUInt64 value

@[noinline]
def uint16ToUSize (value : UInt16) : USize :=
  UInt16.toUSize value

def idUInt32 (value : UInt32) : UInt32 :=
  value

@[noinline]
def addUInt32 (left right : UInt32) : UInt32 :=
  UInt32.add left right

@[noinline]
def subUInt32 (left right : UInt32) : UInt32 :=
  UInt32.sub left right

@[noinline]
def mulUInt32 (left right : UInt32) : UInt32 :=
  UInt32.mul left right

@[noinline]
def divUInt32 (left right : UInt32) : UInt32 :=
  UInt32.div left right

@[noinline]
def modUInt32 (left right : UInt32) : UInt32 :=
  UInt32.mod left right

@[noinline]
def landUInt32 (left right : UInt32) : UInt32 :=
  UInt32.land left right

@[noinline]
def lorUInt32 (left right : UInt32) : UInt32 :=
  UInt32.lor left right

@[noinline]
def xorUInt32 (left right : UInt32) : UInt32 :=
  UInt32.xor left right

@[noinline]
def shiftLeftUInt32 (value count : UInt32) : UInt32 :=
  UInt32.shiftLeft value count

@[noinline]
def shiftRightUInt32 (value count : UInt32) : UInt32 :=
  UInt32.shiftRight value count

@[noinline]
def complementUInt32 (value : UInt32) : UInt32 :=
  UInt32.complement value

@[noinline]
def negUInt32 (value : UInt32) : UInt32 :=
  UInt32.neg value

@[noinline]
def decideUInt32Eq (left right : UInt32) : Bool :=
  decide (left = right)

@[noinline]
def decideUInt32Lt (left right : UInt32) : Bool :=
  decide (left < right)

@[noinline]
def decideUInt32Le (left right : UInt32) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToUInt32 (value : Nat) : UInt32 :=
  UInt32.ofNat value

@[noinline]
def uint32ToNat (value : UInt32) : Nat :=
  UInt32.toNat value

@[noinline]
def uint32ToUInt8 (value : UInt32) : UInt8 :=
  UInt32.toUInt8 value

@[noinline]
def uint32ToUInt16 (value : UInt32) : UInt16 :=
  UInt32.toUInt16 value

@[noinline]
def uint32ToUInt64 (value : UInt32) : UInt64 :=
  UInt32.toUInt64 value

@[noinline]
def uint32ToUSize (value : UInt32) : USize :=
  UInt32.toUSize value

def idUInt64 (value : UInt64) : UInt64 :=
  value

@[noinline]
def addUInt64 (left right : UInt64) : UInt64 :=
  UInt64.add left right

@[noinline]
def subUInt64 (left right : UInt64) : UInt64 :=
  UInt64.sub left right

@[noinline]
def mulUInt64 (left right : UInt64) : UInt64 :=
  UInt64.mul left right

@[noinline]
def divUInt64 (left right : UInt64) : UInt64 :=
  UInt64.div left right

@[noinline]
def modUInt64 (left right : UInt64) : UInt64 :=
  UInt64.mod left right

@[noinline]
def landUInt64 (left right : UInt64) : UInt64 :=
  UInt64.land left right

@[noinline]
def lorUInt64 (left right : UInt64) : UInt64 :=
  UInt64.lor left right

@[noinline]
def xorUInt64 (left right : UInt64) : UInt64 :=
  UInt64.xor left right

@[noinline]
def shiftLeftUInt64 (value count : UInt64) : UInt64 :=
  UInt64.shiftLeft value count

@[noinline]
def shiftRightUInt64 (value count : UInt64) : UInt64 :=
  UInt64.shiftRight value count

@[noinline]
def complementUInt64 (value : UInt64) : UInt64 :=
  UInt64.complement value

@[noinline]
def negUInt64 (value : UInt64) : UInt64 :=
  UInt64.neg value

@[noinline]
def decideUInt64Eq (left right : UInt64) : Bool :=
  decide (left = right)

@[noinline]
def decideUInt64Lt (left right : UInt64) : Bool :=
  decide (left < right)

@[noinline]
def decideUInt64Le (left right : UInt64) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToUInt64 (value : Nat) : UInt64 :=
  UInt64.ofNat value

@[noinline]
def uint64ToNat (value : UInt64) : Nat :=
  UInt64.toNat value

@[noinline]
def uint64ToUInt8 (value : UInt64) : UInt8 :=
  UInt64.toUInt8 value

@[noinline]
def uint64ToUInt16 (value : UInt64) : UInt16 :=
  UInt64.toUInt16 value

@[noinline]
def uint64ToUInt32 (value : UInt64) : UInt32 :=
  UInt64.toUInt32 value

@[noinline]
def uint64ToUSize (value : UInt64) : USize :=
  UInt64.toUSize value

@[noinline]
def addUSize (left right : USize) : USize :=
  USize.add left right

@[noinline]
def subUSize (left right : USize) : USize :=
  USize.sub left right

@[noinline]
def mulUSize (left right : USize) : USize :=
  USize.mul left right

@[noinline]
def divUSize (left right : USize) : USize :=
  USize.div left right

@[noinline]
def modUSize (left right : USize) : USize :=
  USize.mod left right

@[noinline]
def landUSize (left right : USize) : USize :=
  USize.land left right

@[noinline]
def lorUSize (left right : USize) : USize :=
  USize.lor left right

@[noinline]
def xorUSize (left right : USize) : USize :=
  USize.xor left right

@[noinline]
def shiftLeftUSize (value count : USize) : USize :=
  USize.shiftLeft value count

@[noinline]
def shiftRightUSize (value count : USize) : USize :=
  USize.shiftRight value count

@[noinline]
def complementUSize (value : USize) : USize :=
  USize.complement value

@[noinline]
def negUSize (value : USize) : USize :=
  USize.neg value

@[noinline]
def decideUSizeEq (left right : USize) : Bool :=
  decide (left = right)

@[noinline]
def decideUSizeLt (left right : USize) : Bool :=
  decide (left < right)

@[noinline]
def decideUSizeLe (left right : USize) : Bool :=
  decide (left ≤ right)

@[noinline]
def natToUSize (value : Nat) : USize :=
  USize.ofNat value

@[noinline]
def usizeToNat (value : USize) : Nat :=
  USize.toNat value

@[noinline]
def usizeToUInt8 (value : USize) : UInt8 :=
  USize.toUInt8 value

@[noinline]
def usizeToUInt16 (value : USize) : UInt16 :=
  USize.toUInt16 value

@[noinline]
def usizeToUInt32 (value : USize) : UInt32 :=
  USize.toUInt32 value

@[noinline]
def usizeToUInt64 (value : USize) : UInt64 :=
  USize.toUInt64 value

def maxUInt8 : UInt8 := 255

def maxUInt16 : UInt16 := 65535

def maxUInt32 : UInt32 := 4294967295

def maxUInt64 : UInt64 := 18446744073709551615

def maxUSize : USize := 18446744073709551615

def resultInt8Minimum : Int8 := ⟨0x80⟩

def resultInt8NegativeOne : Int8 := ⟨0xff⟩

def resultInt8Zero : Int8 := ⟨0⟩

def resultInt8Maximum : Int8 := ⟨0x7f⟩

def resultInt16Minimum : Int16 := ⟨0x8000⟩

def resultInt16NegativeOne : Int16 := ⟨0xffff⟩

def resultInt16Zero : Int16 := ⟨0⟩

def resultInt16Maximum : Int16 := ⟨0x7fff⟩

def resultInt32Minimum : Int32 := ⟨0x80000000⟩

def resultInt32NegativeOne : Int32 := ⟨0xffffffff⟩

def resultInt32Zero : Int32 := ⟨0⟩

def resultInt32Maximum : Int32 := ⟨0x7fffffff⟩

def resultInt64Minimum : Int64 := ⟨0x8000000000000000⟩

def resultInt64NegativeOne : Int64 := ⟨0xffffffffffffffff⟩

def resultInt64Zero : Int64 := ⟨0⟩

def resultInt64Maximum : Int64 := ⟨0x7fffffffffffffff⟩

def resultISizeMinimum : ISize := ⟨0x8000000000000000⟩

def resultISizeNegativeOne : ISize := ⟨0xffffffffffffffff⟩

def resultISizeZero : ISize := ⟨0⟩

def resultISizeMaximum : ISize := ⟨0x7fffffffffffffff⟩

@[noinline]
def polyId (α : Type) (value : α) : α :=
  value

def boxedUInt32 (value : UInt32) : UInt32 :=
  polyId UInt32 value

structure PackedPoint where
  x : USize
  y : UInt32

@[noinline]
def PackedPoint.setX (point : PackedPoint) : PackedPoint :=
  { point with x := 1 }

@[noinline]
def PackedPoint.getX (point : PackedPoint) : USize :=
  point.x

def packedPreserve (y : UInt32) : UInt32 :=
  (PackedPoint.setX { x := 0, y }).y

def packedProjectUSize (value : USize) : USize :=
  PackedPoint.getX { x := value, y := 0 }

/-- A source-level aggregate spanning every final-LCNF constructor storage class. -/
structure MixedLayout where
  natural : Nat
  text : String
  bytes : ByteArray
  usize : USize
  scalar : UInt32

@[noinline]
def mkMixedLayout (natural : Nat) (text : String) (bytes : ByteArray)
    (usize : USize) (scalar : UInt32) : MixedLayout :=
  { natural, text, bytes, usize, scalar }

def mixedLayoutNatural (natural : Nat) (text : String) (bytes : ByteArray)
    (usize : USize) (scalar : UInt32) : Nat :=
  (mkMixedLayout natural text bytes usize scalar).natural

def mixedLayoutText (natural : Nat) (text : String) (bytes : ByteArray)
    (usize : USize) (scalar : UInt32) : String :=
  (mkMixedLayout natural text bytes usize scalar).text

def mixedLayoutBytes (natural : Nat) (text : String) (bytes : ByteArray)
    (usize : USize) (scalar : UInt32) : ByteArray :=
  (mkMixedLayout natural text bytes usize scalar).bytes

def mixedLayoutUSize (natural : Nat) (text : String) (bytes : ByteArray)
    (usize : USize) (scalar : UInt32) : USize :=
  (mkMixedLayout natural text bytes usize scalar).usize

def mixedLayoutUInt32 (natural : Nat) (text : String) (bytes : ByteArray)
    (usize : USize) (scalar : UInt32) : UInt32 :=
  (mkMixedLayout natural text bytes usize scalar).scalar

/-- Two adjacent `USize` fields after a nonempty object-field prefix. -/
structure MultiUSizeLayout where
  natural : Nat
  text : String
  first : USize
  second : USize
  scalar : UInt32

@[noinline]
def mkMultiUSizeLayout (natural : Nat) (text : String) (first second : USize)
    (scalar : UInt32) : MultiUSizeLayout :=
  { natural, text, first, second, scalar }

@[noinline]
def MultiUSizeLayout.setFirst (value : MultiUSizeLayout)
    (replacement : USize) : MultiUSizeLayout :=
  { value with first := replacement }

@[noinline]
def MultiUSizeLayout.setSecond (value : MultiUSizeLayout)
    (replacement : USize) : MultiUSizeLayout :=
  { value with second := replacement }

def multiUSizeUpdateFirstPreservesSecond (natural : Nat) (text : String)
    (first second : USize) (scalar : UInt32) (replacement : USize) : USize :=
  (MultiUSizeLayout.setFirst
    (mkMultiUSizeLayout natural text first second scalar) replacement).second

def multiUSizeUpdateSecondPreservesFirst (natural : Nat) (text : String)
    (first second : USize) (scalar : UInt32) (replacement : USize) : USize :=
  (MultiUSizeLayout.setSecond
    (mkMultiUSizeLayout natural text first second scalar) replacement).first

@[noinline]
def chooseUSize (selectUpdated : Bool) (updated original : USize) : USize :=
  if selectUpdated then updated else original

def multiUSizeSharedUpdate (natural : Nat) (text : String)
    (first second : USize) (scalar : UInt32) (replacement : USize)
    (selectUpdated : Bool) : USize :=
  let original := mkMultiUSizeLayout natural text first second scalar
  let updated := MultiUSizeLayout.setFirst original replacement
  chooseUSize selectUpdated updated.first original.first

/-- Every packed scalar width after one object field and one `USize` field. -/
structure MultiScalarLayout where
  natural : Nat
  usize : USize
  byte : UInt8
  half : UInt16
  word : UInt32
  wide : UInt64

@[noinline]
def mkMultiScalarLayout (natural : Nat) (usize : USize) (byte : UInt8)
    (half : UInt16) (word : UInt32) (wide : UInt64) : MultiScalarLayout :=
  { natural, usize, byte, half, word, wide }

@[noinline]
def MultiScalarLayout.setByte (value : MultiScalarLayout)
    (replacement : UInt8) : MultiScalarLayout :=
  { value with byte := replacement }

@[noinline]
def MultiScalarLayout.setHalf (value : MultiScalarLayout)
    (replacement : UInt16) : MultiScalarLayout :=
  { value with half := replacement }

@[noinline]
def MultiScalarLayout.setWord (value : MultiScalarLayout)
    (replacement : UInt32) : MultiScalarLayout :=
  { value with word := replacement }

@[noinline]
def MultiScalarLayout.setWide (value : MultiScalarLayout)
    (replacement : UInt64) : MultiScalarLayout :=
  { value with wide := replacement }

def multiScalarUpdateBytePreservesWide (natural : Nat) (usize : USize)
    (byte : UInt8) (half : UInt16) (word : UInt32) (wide : UInt64)
    (replacement : UInt8) : UInt64 :=
  (MultiScalarLayout.setByte
    (mkMultiScalarLayout natural usize byte half word wide) replacement).wide

def multiScalarUpdateHalfPreservesWord (natural : Nat) (usize : USize)
    (byte : UInt8) (half : UInt16) (word : UInt32) (wide : UInt64)
    (replacement : UInt16) : UInt32 :=
  (MultiScalarLayout.setHalf
    (mkMultiScalarLayout natural usize byte half word wide) replacement).word

def multiScalarUpdateWidePreservesByte (natural : Nat) (usize : USize)
    (byte : UInt8) (half : UInt16) (word : UInt32) (wide : UInt64)
    (replacement : UInt64) : UInt8 :=
  (MultiScalarLayout.setWide
    (mkMultiScalarLayout natural usize byte half word wide) replacement).byte

@[noinline]
def chooseUInt32 (selectUpdated : Bool) (updated original : UInt32) : UInt32 :=
  if selectUpdated then updated else original

def multiScalarSharedWordUpdate (natural : Nat) (usize : USize)
    (byte : UInt8) (half : UInt16) (word : UInt32) (wide : UInt64)
    (replacement : UInt32) (selectUpdated : Bool) : UInt32 :=
  let original := mkMultiScalarLayout natural usize byte half word wide
  let updated := MultiScalarLayout.setWord original replacement
  chooseUInt32 selectUpdated updated.word original.word

/-- Three heap fields before `USize` and scalar neighbors. -/
structure MultiObjectLayout where
  first : Nat
  middle : String
  last : ByteArray
  usize : USize
  scalar : UInt32

@[noinline]
def mkMultiObjectLayout (first : Nat) (middle : String) (last : ByteArray)
    (usize : USize) (scalar : UInt32) : MultiObjectLayout :=
  { first, middle, last, usize, scalar }

@[noinline]
def MultiObjectLayout.setFirst (value : MultiObjectLayout)
    (replacement : Nat) : MultiObjectLayout :=
  { value with first := replacement }

@[noinline]
def MultiObjectLayout.setMiddle (value : MultiObjectLayout)
    (replacement : String) : MultiObjectLayout :=
  { value with middle := replacement }

@[noinline]
def MultiObjectLayout.setLast (value : MultiObjectLayout)
    (replacement : ByteArray) : MultiObjectLayout :=
  { value with last := replacement }

def multiObjectUpdateFirstPreservesLast (first : Nat) (middle : String)
    (last : ByteArray) (usize : USize) (scalar : UInt32)
    (replacement : Nat) : ByteArray :=
  (MultiObjectLayout.setFirst
    (mkMultiObjectLayout first middle last usize scalar) replacement).last

def multiObjectUpdateMiddlePreservesFirst (first : Nat) (middle : String)
    (last : ByteArray) (usize : USize) (scalar : UInt32)
    (replacement : String) : Nat :=
  (MultiObjectLayout.setMiddle
    (mkMultiObjectLayout first middle last usize scalar) replacement).first

def multiObjectUpdateLastPreservesMiddle (first : Nat) (middle : String)
    (last : ByteArray) (usize : USize) (scalar : UInt32)
    (replacement : ByteArray) : String :=
  (MultiObjectLayout.setLast
    (mkMultiObjectLayout first middle last usize scalar) replacement).middle

@[noinline]
def chooseNat (selectUpdated : Bool) (updated original : Nat) : Nat :=
  if selectUpdated then updated else original

def multiObjectSharedFirstUpdate (first : Nat) (middle : String)
    (last : ByteArray) (usize : USize) (scalar : UInt32)
    (replacement : Nat) (selectUpdated : Bool) : Nat :=
  let original := mkMultiObjectLayout first middle last usize scalar
  let updated := MultiObjectLayout.setFirst original replacement
  chooseNat selectUpdated updated.first original.first

/-- Object-only pair exercising `ExpandResetReuse` omitted self-`oset` on slot 0. -/
structure ExpandResetReuseObjPair where
  kept : String
  changed : List Nat

@[noinline]
def mkExpandResetReuseObjPair (kept : String) (changed : List Nat) :
    ExpandResetReuseObjPair :=
  { kept, changed }

@[noinline]
def bumpExpandResetReuseList (xs : List Nat) : List Nat :=
  1 :: xs

@[noinline]
def updateExpandResetReuseObjPair (p : ExpandResetReuseObjPair) :
    ExpandResetReuseObjPair :=
  match p with
  | ⟨a, b⟩ => ⟨a, bumpExpandResetReuseList b⟩

def expandResetReuseObjExclusive (kept : String) (changed : List Nat) :
    String × List Nat :=
  let updated := updateExpandResetReuseObjPair (mkExpandResetReuseObjPair kept changed)
  (updated.kept, updated.changed)

def expandResetReuseObjShared (kept : String) (changed : List Nat) :
    (String × List Nat) × (String × List Nat) :=
  let original := mkExpandResetReuseObjPair kept changed
  let updated := updateExpandResetReuseObjPair original
  ((updated.kept, updated.changed), (original.kept, original.changed))

/-- Mixed constructor exercising `ExpandResetReuse` omitted self-`oset`,
preserved unchanged `USize`, and preserved unchanged scalar simultaneously. -/
structure ExpandResetReuseMixed where
  keptObj : String
  mutatedObj : List Nat
  keptUSize : USize
  mutatedUSize : USize
  keptScalar : UInt32
  mutatedScalar : UInt32

@[noinline]
def mkExpandResetReuseMixed
    (keptObj : String)
    (mutatedObj : List Nat)
    (keptUSize mutatedUSize : USize)
    (keptScalar mutatedScalar : UInt32) : ExpandResetReuseMixed :=
  { keptObj, mutatedObj, keptUSize, mutatedUSize, keptScalar, mutatedScalar }

@[noinline]
def updateExpandResetReuseMixed
    (r : ExpandResetReuseMixed)
    (headVal : Nat)
    (deltaUSize : USize)
    (deltaScalar : UInt32) : ExpandResetReuseMixed :=
  match r with
  | ⟨a, b, u1, u2, s1, s2⟩ =>
    ⟨a, headVal :: b, u1, u2 + deltaUSize, s1, s2 + deltaScalar⟩

def expandResetReuseMixedExclusive
    (keptObj : String)
    (mutatedObj : List Nat)
    (headVal : Nat)
    (keptUSize mutatedUSize deltaUSize : USize)
    (keptScalar mutatedScalar deltaScalar : UInt32) :
    String × List Nat × USize × USize × UInt32 × UInt32 :=
  let updated := updateExpandResetReuseMixed
    (mkExpandResetReuseMixed keptObj mutatedObj keptUSize mutatedUSize
      keptScalar mutatedScalar)
    headVal deltaUSize deltaScalar
  (updated.keptObj, updated.mutatedObj, updated.keptUSize,
    updated.mutatedUSize, updated.keptScalar, updated.mutatedScalar)

def expandResetReuseMixedShared
    (keptObj : String)
    (mutatedObj : List Nat)
    (headVal : Nat)
    (keptUSize mutatedUSize deltaUSize : USize)
    (keptScalar mutatedScalar deltaScalar : UInt32) :
    (String × List Nat × USize × USize × UInt32 × UInt32) ×
    (String × List Nat × USize × USize × UInt32 × UInt32) :=
  let original := mkExpandResetReuseMixed keptObj mutatedObj keptUSize
    mutatedUSize keptScalar mutatedScalar
  let updated := updateExpandResetReuseMixed original headVal deltaUSize deltaScalar
  ((updated.keptObj, updated.mutatedObj, updated.keptUSize,
      updated.mutatedUSize, updated.keptScalar, updated.mutatedScalar),
    (original.keptObj, original.mutatedObj, original.keptUSize,
      original.mutatedUSize, original.keptScalar, original.mutatedScalar))

/-- Two object fields sharing one `ByteArray`, followed by fixed-width neighbors. -/
structure AliasedByteArrayLayout where
  first : ByteArray
  second : ByteArray
  usize : USize
  scalar : UInt32

@[noinline]
def mkAliasedByteArrayLayout (shared : ByteArray) (usize : USize)
    (scalar : UInt32) : AliasedByteArrayLayout :=
  { first := shared, second := shared, usize, scalar }

@[noinline]
def mkByteArrayPairLayout (first second : ByteArray) (usize : USize)
    (scalar : UInt32) : AliasedByteArrayLayout :=
  { first, second, usize, scalar }

@[noinline]
def AliasedByteArrayLayout.setFirst (value : AliasedByteArrayLayout)
    (replacement : ByteArray) : AliasedByteArrayLayout :=
  { value with first := replacement }

@[noinline]
def AliasedByteArrayLayout.setSecond (value : AliasedByteArrayLayout)
    (replacement : ByteArray) : AliasedByteArrayLayout :=
  { value with second := replacement }

@[noinline]
def AliasedByteArrayLayout.swap (value : AliasedByteArrayLayout) :
    AliasedByteArrayLayout :=
  { value with first := value.second, second := value.first }

def aliasedByteArrayUpdateFirst (shared : ByteArray) (usize : USize)
    (scalar : UInt32) (replacement : ByteArray) : ByteArray × ByteArray :=
  let updated := AliasedByteArrayLayout.setFirst
    (mkAliasedByteArrayLayout shared usize scalar) replacement
  (updated.first, updated.second)

def aliasedByteArrayUpdateSecond (shared : ByteArray) (usize : USize)
    (scalar : UInt32) (replacement : ByteArray) : ByteArray × ByteArray :=
  let updated := AliasedByteArrayLayout.setSecond
    (mkAliasedByteArrayLayout shared usize scalar) replacement
  (updated.first, updated.second)

def aliasedByteArraySharedFirstUpdate (shared : ByteArray) (usize : USize)
    (scalar : UInt32) (replacement : ByteArray) :
    (ByteArray × ByteArray) × (ByteArray × ByteArray) :=
  let original := mkAliasedByteArrayLayout shared usize scalar
  let updated := AliasedByteArrayLayout.setFirst original replacement
  ((updated.first, updated.second), (original.first, original.second))

def aliasedByteArrayChildCopyOnWrite (shared : ByteArray) (usize : USize)
    (scalar : UInt32) (replacement : ByteArray) : ByteArray × ByteArray :=
  let layout := AliasedByteArrayLayout.setFirst
    (mkAliasedByteArrayLayout shared usize scalar) replacement
  let original := layout.second
  let updated := original.set! 0 42
  (original, updated)

def aliasedByteArraySelfReplace (shared : ByteArray) (usize : USize)
    (scalar : UInt32) : ByteArray × ByteArray :=
  let updated := AliasedByteArrayLayout.setFirst
    (mkAliasedByteArrayLayout shared usize scalar) shared
  (updated.first, updated.second)

def aliasedByteArraySharedSelfReplace (shared : ByteArray) (usize : USize)
    (scalar : UInt32) :
    (ByteArray × ByteArray) × (ByteArray × ByteArray) :=
  let original := mkAliasedByteArrayLayout shared usize scalar
  let updated := AliasedByteArrayLayout.setFirst original shared
  ((updated.first, updated.second), (original.first, original.second))

def aliasedByteArraySelfReplaceChildCopyOnWrite (shared : ByteArray)
    (usize : USize) (scalar : UInt32) : ByteArray × ByteArray :=
  let layout := AliasedByteArrayLayout.setFirst
    (mkAliasedByteArrayLayout shared usize scalar) shared
  let original := layout.second
  let updated := layout.first.set! 0 42
  (original, updated)

def byteArrayObjectSwap (first second : ByteArray) (usize : USize)
    (scalar : UInt32) : ByteArray × ByteArray :=
  let swapped := AliasedByteArrayLayout.swap
    (mkByteArrayPairLayout first second usize scalar)
  (swapped.first, swapped.second)

def byteArrayObjectSwapShared (first second : ByteArray) (usize : USize)
    (scalar : UInt32) :
    (ByteArray × ByteArray) × (ByteArray × ByteArray) :=
  let original := mkByteArrayPairLayout first second usize scalar
  let swapped := AliasedByteArrayLayout.swap original
  ((swapped.first, swapped.second), (original.first, original.second))

def tupleRotate (value : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (value.2.2, value.1, value.2.1)

def idUSize (value : USize) : USize :=
  value

inductive Assoc where
  | atom (value : Nat)
  | node (left right : Assoc)

namespace Assoc

@[noinline] partial def reassoc : Assoc → Assoc
  | .node (.node a b) c => reassoc (.node a (.node b c))
  | value => value

end Assoc

inductive GrowSwitch where
  | left (value : Nat)
  | right (value : Nat)
  | big (first second : Nat)

@[noinline]
def holdNat (value : Nat) : Nat :=
  value

@[noinline]
def changeOrGrow (change : Bool) : GrowSwitch → GrowSwitch
  | .left value =>
      let value := holdNat value
      if change then .right value else .big value value
  | value => value

@[noinline]
def changeOrGrowShared (change : Bool) (value : GrowSwitch) : GrowSwitch × GrowSwitch :=
  let updated := changeOrGrow change value
  (value, updated)

@[noinline]
def applyCaptureList (f : Nat → List Nat) (y : Nat) : List Nat :=
  f y

def capture17List
    (x01 x02 x03 x04 x05 x06 x07 x08 x09 : Nat)
    (x10 x11 x12 x13 x14 x15 x16 x17 : Nat)
    (y : Nat) : List Nat :=
  applyCaptureList
    (fun z =>
      [x01, x02, x03, x04, x05, x06, x07, x08, x09,
       x10, x11, x12, x13, x14, x15, x16, x17, z])
    y

/--
An internal closure result spanning every final-LCNF storage lane.  Validation
observes only its `argument` projection so this ownership regression does not
depend on the general mixed-constructor wire codec.
-/
structure MixedClosureCapture where
  natural : Nat
  text : String
  bytes : ByteArray
  usize : USize
  word : UInt32
  single : Float32
  double : Float
  argument : Nat

@[noinline]
def applyMixedClosureCapture
    (f : Nat → MixedClosureCapture) (argument : Nat) : Nat :=
  (f argument).argument

@[noinline]
def applyMixedClosureCaptureTwice
    (f : Nat → MixedClosureCapture) (first second : Nat) : Nat × Nat :=
  ((f first).argument, (f second).argument)

/-- Keep the captured fields live at a call boundary without calling the closure.
Even if presence is known, the returned container has to release its payload. -/
@[noinline]
def retainMixedClosureCapture
    (f : Nat → MixedClosureCapture) : Option (Nat → MixedClosureCapture) :=
  some f

@[noinline]
def applyMixedClosureCaptureThrice
    (f : Nat → MixedClosureCapture) (first second third : Nat) : Nat × Nat × Nat :=
  ((f first).argument, (f second).argument, (f third).argument)

def captureMixedClosureZero
    (natural : Nat) (text : String) (bytes : ByteArray) (usize : USize)
    (word : UInt32) (single : Float32) (double : Float) : Nat :=
  match retainMixedClosureCapture (fun capturedArgument =>
      { natural, text, bytes, usize, word, single, double,
        argument := capturedArgument }) with
  | none => 1
  | some _ => 0

def captureMixedClosure
    (natural : Nat) (text : String) (bytes : ByteArray) (usize : USize)
    (word : UInt32) (single : Float32) (double : Float) (argument : Nat) : Nat :=
  applyMixedClosureCapture
    (fun capturedArgument =>
      { natural, text, bytes, usize, word, single, double,
        argument := capturedArgument })
    argument

def captureMixedClosureTwice
    (natural : Nat) (text : String) (bytes : ByteArray) (usize : USize)
    (word : UInt32) (single : Float32) (double : Float)
    (first second : Nat) : Nat × Nat :=
  applyMixedClosureCaptureTwice
    (fun capturedArgument =>
      { natural, text, bytes, usize, word, single, double,
        argument := capturedArgument })
    first second

def captureMixedClosureThrice
    (natural : Nat) (text : String) (bytes : ByteArray) (usize : USize)
    (word : UInt32) (single : Float32) (double : Float)
    (first second third : Nat) : Nat × Nat × Nat :=
  applyMixedClosureCaptureThrice
    (fun capturedArgument =>
      { natural, text, bytes, usize, word, single, double,
        argument := capturedArgument })
    first second third

@[noinline]
def applyCapturedByteArrayRead
    (f : Nat → Nat) (index : Nat) : Nat :=
  f index

@[noinline]
def applyCapturedByteArrayByteRead
    (f : Nat → UInt8) (index : Nat) : UInt8 :=
  f index

@[noinline]
def applyCapturedByteArrayMutation
    (f : UInt8 → ByteArray) (byte : UInt8) : ByteArray :=
  f byte

structure ReturnedByteArrayMutator where
  mutate : UInt8 → ByteArray

/-- Return a closure-bearing owner across a named call boundary. -/
@[noinline]
def makeReturnedByteArrayMutator
    (source : ByteArray) : ReturnedByteArrayMutator :=
  { mutate := fun byte => source.set! 0 byte }

/-- Apply a closure only after it has crossed the maker's return boundary. -/
@[noinline]
def applyReturnedByteArrayMutator
    (mutator : ReturnedByteArrayMutator) (byte : UInt8) : ByteArray :=
  mutator.mutate byte

/--
Transfer the sole ByteArray owner into a returned closure, then consume the
capture on its unique final application.
-/
def returnedByteArrayClosureUniqueMutation
    (source : ByteArray) : ByteArray :=
  let mutator := makeReturnedByteArrayMutator source
  applyReturnedByteArrayMutator mutator 42

/--
Retain the original ByteArray after returning its capturing closure. Applying
the closure must copy before mutation and leave the outside alias unchanged.
-/
def returnedByteArrayClosureSharedMutation
    (source : ByteArray) : ByteArray × ByteArray :=
  let mutator := makeReturnedByteArrayMutator source
  let updated := applyReturnedByteArrayMutator mutator 42
  (source, updated)

/--
A proof-erased aggregate whose live payload is nested under an inductive case.
The proof field must not occupy a runtime slot.
-/
structure ErasedNestedCaptureOwner where
  proof : True
  payload : Option ByteArray
  marker : Nat

@[noinline]
def mkErasedNestedCaptureOwner
    (source : ByteArray) : ErasedNestedCaptureOwner :=
  { proof := True.intro, payload := some source, marker := 41 }

/-- Project and case-select the nested payload before capturing it. -/
@[noinline]
def makeErasedNestedCaptureMutator
    (owner : ErasedNestedCaptureOwner) : UInt8 → ByteArray :=
  match owner.payload with
  | none => fun _ => ⟨#[]⟩
  | some source => fun byte => source.set! 0 byte

@[noinline]
def applyErasedNestedCaptureMutator
    (mutator : UInt8 → ByteArray) (byte : UInt8) : ByteArray :=
  mutator byte

/-- Observe the nested payload only after the ownership-sensitive application. -/
@[noinline]
def observeErasedNestedCaptureOwner
    (owner : ErasedNestedCaptureOwner) : ByteArray :=
  match owner.payload with
  | none => ⟨#[]⟩
  | some source => source

/--
Release the proof-bearing aggregate after projecting its nested payload, before
the final closure application. The captured ByteArray should then be unique.
-/
def aggregateErasedBeforeClosureApplication
    (source : ByteArray) : ByteArray :=
  let owner := mkErasedNestedCaptureOwner source
  let mutator := makeErasedNestedCaptureMutator owner
  applyErasedNestedCaptureMutator mutator 42

/--
Retain the proof-bearing aggregate across final closure application. Its nested
payload keeps the captured ByteArray shared, so mutation must preserve it.
-/
def aggregateRetainedAcrossClosureApplication
    (source : ByteArray) : ByteArray × ByteArray :=
  let owner := mkErasedNestedCaptureOwner source
  let mutator := makeErasedNestedCaptureMutator owner
  let updated := applyErasedNestedCaptureMutator mutator 42
  let original := observeErasedNestedCaptureOwner owner
  (original, updated)

/--
A runtime typeclass dictionary whose sibling method closures capture the same
ByteArray. Consuming or retaining the dictionary changes whether mutation may
reuse that capture.
-/
class CapturedByteArrayOps where
  mutate : UInt8 → ByteArray
  observe : Unit → Nat

set_option warn.classDefReducibility false in
@[noinline]
def makeCapturedByteArrayOps (source : ByteArray) : CapturedByteArrayOps :=
  { mutate := fun byte => source.set! 0 byte
    observe := fun _ => (source.get! 0).toNat }

/-- Keep the dictionary behind a named, non-class owner boundary. -/
structure CapturedByteArrayOpsOwner where
  operations : CapturedByteArrayOps
  marker : Nat

@[noinline]
def makeCapturedByteArrayOpsOwner
    (source : ByteArray) : CapturedByteArrayOpsOwner :=
  { operations := makeCapturedByteArrayOps source, marker := 41 }

/-- Project and indirectly invoke the mutating dictionary method. -/
@[noinline]
def applyCapturedDictionaryMutation
    (owner : CapturedByteArrayOpsOwner) (byte : UInt8) : ByteArray :=
  owner.operations.mutate byte

/-- Project and invoke the sibling observer after an ownership-sensitive call. -/
@[noinline]
def observeCapturedDictionary
    (owner : CapturedByteArrayOpsOwner) : Nat :=
  owner.operations.observe ()

/--
Consume the dictionary during its final method application. Releasing the
unused observer closure must release its duplicate capture before mutation.
-/
def capturedDictionaryUniqueFinalMutation
    (source : ByteArray) : ByteArray :=
  let owner := makeCapturedByteArrayOpsOwner source
  applyCapturedDictionaryMutation owner 42

/--
Retain the dictionary across mutation, then invoke its sibling observer. The
mutator must copy and the observer must still see the original byte.
-/
def capturedDictionaryRetainedObserver
    (source : ByteArray) : ByteArray × Nat :=
  let owner := makeCapturedByteArrayOpsOwner source
  let updated := applyCapturedDictionaryMutation owner 42
  let original := observeCapturedDictionary owner
  (updated, original)

/-- Retain a ByteArray outside a closure while borrowing its captured alias. -/
def capturedByteArrayOutsideAliasRead
    (source : ByteArray) : ByteArray × Nat :=
  let observed := applyCapturedByteArrayRead
    (fun index => (source.get! index).toNat) 0
  (source, observed)

/--
Retain a ByteArray outside a closure and expose the borrowed byte through the
generic `Prod` field that boxes fixed-width scalars.
-/
def capturedByteArrayOutsideAliasByteRead
    (source : ByteArray) : ByteArray × UInt8 :=
  let observed := applyCapturedByteArrayByteRead
    (fun index => source.get! index) 0
  (source, observed)

@[noinline]
def boxedByteArrayUInt8Second (value : ByteArray × UInt8) : UInt8 :=
  value.2

/--
Retain a ByteArray outside a closure while consuming its captured alias. The
captured mutation must copy, leaving the independently retained alias intact.
-/
def capturedByteArrayOutsideAliasMutation
    (source : ByteArray) : ByteArray × ByteArray :=
  let updated := applyCapturedByteArrayMutation
    (fun byte => source.set! 0 byte) 42
  (source, updated)

@[noinline]
def applyRepeatedCapturedByteArray
    (first second : ByteArray) (mutate : Bool) : ByteArray × ByteArray :=
  if mutate then
    (first, second.set! 0 42)
  else
    (first, second)

@[noinline]
def invokeRepeatedCapturedByteArray
    (f : Bool → ByteArray × ByteArray) (mutate : Bool) : ByteArray × ByteArray :=
  f mutate

/--
Capture the same ByteArray in two partial-application slots while retaining a
third alias outside the closure. The selected branch either returns both
captures or consumes the second through copy-on-write.
-/
def repeatedCapturedByteArrayOutsideAlias
    (mutate : Bool) (source : ByteArray) : ByteArray × ByteArray × ByteArray :=
  let captured := invokeRepeatedCapturedByteArray
    (applyRepeatedCapturedByteArray source source) mutate
  (source, captured)

@[noinline]
def inspectRepeatedCapturedByteArray
    (first second : ByteArray) (readSecond : Bool) : ByteArray × Nat :=
  if readSecond then
    (first, (second.get! 2).toNat)
  else
    (first, 0)

@[noinline]
def invokeRepeatedCapturedByteArrayRead
    (f : Bool → ByteArray × Nat) (readSecond : Bool) : ByteArray × Nat :=
  f readSecond

def repeatedCapturedByteArrayOutsideAliasRead
    (readSecond : Bool) (source : ByteArray) : ByteArray × ByteArray × Nat :=
  let captured := invokeRepeatedCapturedByteArrayRead
    (inspectRepeatedCapturedByteArray source source) readSecond
  (source, captured)

structure RepeatedCaptureBox where
  value : Nat
  marker : String

@[noinline]
def mkRepeatedCaptureBox (value : Nat) : RepeatedCaptureBox :=
  { value, marker := "capture" }

@[noinline]
def inspectRepeatedCapturedBox
    (first second : RepeatedCaptureBox) (readSecond : Bool) :
    RepeatedCaptureBox × Nat :=
  if readSecond then
    (first, second.value)
  else
    (first, 0)

@[noinline]
def invokeRepeatedCapturedBoxRead
    (f : Bool → RepeatedCaptureBox × Nat) (readSecond : Bool) :
    RepeatedCaptureBox × Nat :=
  f readSecond

def repeatedCapturedBoxOutsideAliasRead
    (readSecond : Bool) (value : Nat) :
    RepeatedCaptureBox × RepeatedCaptureBox × Nat :=
  let source := mkRepeatedCaptureBox value
  let captured := invokeRepeatedCapturedBoxRead
    (inspectRepeatedCapturedBox source source) readSecond
  (source, captured)

structure TailByteOwner where
  bytes : ByteArray
  marker : String

@[noinline]
def mkTailByteOwner (bytes : ByteArray) : TailByteOwner :=
  { bytes, marker := "tail-owner" }

@[noinline]
def TailByteOwner.setByte (owner : TailByteOwner) (index : Nat) : TailByteOwner :=
  { owner with bytes := owner.bytes.set! index 255 }

@[noinline]
def tailUpdateByteOwner : Nat → TailByteOwner → TailByteOwner
  | 0, owner => owner
  | remaining + 1, owner =>
      tailUpdateByteOwner remaining (owner.setByte remaining)

def tailByteOwnerUnique (steps : Nat) (bytes : ByteArray) : TailByteOwner :=
  tailUpdateByteOwner steps (mkTailByteOwner bytes)

def tailByteOwnerShared
    (steps : Nat) (bytes : ByteArray) : TailByteOwner × TailByteOwner :=
  let owner := mkTailByteOwner bytes
  let updated := tailUpdateByteOwner steps owner
  (owner, updated)

structure ReleaseLeaf where
  payload : Nat
  marker : String

structure ReleaseChild where
  leaf : ReleaseLeaf
  marker : Nat

structure ReleaseOwner where
  proof : True
  child : ReleaseChild
  marker : Nat

structure ReleaseReplacement where
  payload : Nat
  marker : Nat

inductive GrowReleaseOwner where
  | small (seed : Nat) (leaf : ReleaseLeaf)
  | big (firstPayload secondPayload thirdPayload : Nat)

structure RepeatedReleaseOwner where
  proof : True
  first : ReleaseLeaf
  second : ReleaseLeaf
  marker : Nat

structure RepeatedReleaseReplacement where
  firstPayload : Nat
  secondPayload : Nat
  marker : Nat

@[noinline]
def mkReleaseLeaf (payload : Nat) : ReleaseLeaf :=
  { payload, marker := "release-leaf" }

@[noinline]
def mkReleaseChild (leaf : ReleaseLeaf) : ReleaseChild :=
  { leaf, marker := 17 }

@[noinline]
def mkReleaseOwner (child : ReleaseChild) : ReleaseOwner :=
  { proof := True.intro, child, marker := 23 }

@[noinline]
def mkRepeatedReleaseOwner (leaf : ReleaseLeaf) : RepeatedReleaseOwner :=
  { proof := True.intro, first := leaf, second := leaf, marker := 31 }

@[noinline]
def replaceReleaseOwner
    (owner : ReleaseOwner) (payload : Nat) : ReleaseReplacement :=
  { payload, marker := owner.marker }

@[noinline]
def replaceRepeatedReleaseOwner
    (owner : RepeatedReleaseOwner) (payload : Nat) :
    RepeatedReleaseReplacement :=
  { firstPayload := payload, secondPayload := payload, marker := owner.marker }

@[noinline]
def ReleaseLeaf.bump (leaf : ReleaseLeaf) : ReleaseLeaf :=
  { leaf with payload := leaf.payload + 1 }

@[noinline]
def growReleaseOwner
    (grow : Bool) (replacementPayload : Nat) : GrowReleaseOwner → GrowReleaseOwner
  | .small seed leaf =>
      let seed := holdNat seed
      let replacementPayload := holdNat replacementPayload
      if grow then
        .big seed replacementPayload replacementPayload
      else
        .small seed leaf
  | value => value

/--
Consume a unique owner and child while retaining the leaf. Recursive release of
the child must decrement the retained leaf to exclusive ownership, allowing the
subsequent update to reuse it.
-/
def recursiveReleaseLeafUniqueReuse
    (payload replacementPayload : Nat) : ReleaseReplacement × ReleaseLeaf :=
  let leaf := mkReleaseLeaf payload
  let child := mkReleaseChild leaf
  let owner := mkReleaseOwner child
  let replacement := replaceReleaseOwner owner replacementPayload
  (replacement, leaf.bump)

/--
Retain the child while consuming its owner. Release must stop at the shared
child; retaining the original child then keeps its leaf shared while the update
allocates a distinct leaf.
-/
def recursiveReleaseSharedChildStop
    (payload replacementPayload : Nat) :
    ReleaseReplacement × ReleaseChild × ReleaseLeaf :=
  let leaf := mkReleaseLeaf payload
  let child := mkReleaseChild leaf
  let owner := mkReleaseOwner child
  let replacement := replaceReleaseOwner owner replacementPayload
  (replacement, child, child.leaf.bump)

/--
Store the same leaf in both fields of a unique owner while retaining a third
alias outside. Replacing the owner must release both fields before the outside
leaf becomes reusable.
-/
def repeatedChildReleaseUniqueReuse
    (payload replacementPayload : Nat) :
    RepeatedReleaseReplacement × ReleaseLeaf :=
  let leaf := mkReleaseLeaf payload
  let owner := mkRepeatedReleaseOwner leaf
  let replacement := replaceRepeatedReleaseOwner owner replacementPayload
  (replacement, leaf.bump)

/--
Retain the repeated-child owner while replacing it. Release must stop at the
shared owner, preserving both original leaf fields and forcing the outside
leaf update to allocate.
-/
def repeatedChildReleaseSharedOwnerStop
    (payload replacementPayload : Nat) :
    RepeatedReleaseReplacement × RepeatedReleaseOwner × ReleaseLeaf :=
  let leaf := mkReleaseLeaf payload
  let owner := mkRepeatedReleaseOwner leaf
  let replacement := replaceRepeatedReleaseOwner owner replacementPayload
  (replacement, owner, leaf.bump)

/--
Grow a unique leaf owner beyond its two-field size. Deleting the old owner must
release the outside-aliased leaf before its subsequent update, making that leaf
reusable.
-/
def growDeleteReleaseUniqueReuse
    (payload replacementPayload : Nat) : GrowReleaseOwner × ReleaseLeaf :=
  let leaf := mkReleaseLeaf payload
  let owner := GrowReleaseOwner.small 7 leaf
  let replacement := growReleaseOwner true replacementPayload owner
  (replacement, leaf.bump)

/--
Retain the small owner while growing its alias. Release must stop at the shared
owner, preserving its original leaf and forcing the outside leaf update to
allocate.
-/
def growDeleteReleaseSharedOwnerStop
    (payload replacementPayload : Nat) :
    GrowReleaseOwner × GrowReleaseOwner × ReleaseLeaf :=
  let leaf := mkReleaseLeaf payload
  let owner := GrowReleaseOwner.small 7 leaf
  let replacement := growReleaseOwner true replacementPayload owner
  (replacement, owner, leaf.bump)

set_option genInjectivity false in
structure BigCtor where
  f01 : Nat := 0
  f02 : Nat := 0
  f03 : Nat := 0
  f04 : Nat := 0
  f05 : Nat := 0
  f06 : Nat := 0
  f07 : Nat := 0
  f08 : Nat := 0
  f09 : Nat := 0
  f10 : Nat := 0
  f11 : Nat := 0
  f12 : Nat := 0
  f13 : Nat := 0
  f14 : Nat := 0
  f15 : Nat := 0
  f16 : Nat := 0
  f17 : Nat := 0
  f18 : Nat := 0
  f19 : Nat := 0
  f20 : Nat := 0
  f21 : Nat := 0
  f22 : Nat := 0
  f23 : Nat := 0
  f24 : Nat := 0
  f25 : Nat := 0
  f26 : Nat := 0
  f27 : Nat := 0
  f28 : Nat := 0
  f29 : Nat := 0
  f30 : Nat := 0
  f31 : Nat := 0
  f32 : Nat := 0
  f33 : Nat := 0
  f34 : Nat := 0
  f35 : Nat := 0
  f36 : Nat := 0
  f37 : Nat := 0
  f38 : Nat := 0
  f39 : Nat := 0
  f40 : Nat := 0
  f41 : Nat := 0
  f42 : Nat := 0
  f43 : Nat := 0
  f44 : Nat := 0
  f45 : Nat := 0
  f46 : Nat := 0
  f47 : Nat := 0
  f48 : Nat := 0
  f49 : Nat := 0
  f50 : Nat := 0
  f51 : Nat := 0
  f52 : Nat := 0
  f53 : Nat := 0
  f54 : Nat := 0
  f55 : Nat := 0
  f56 : Nat := 0
  f57 : Nat := 0
  f58 : Nat := 0
  f59 : Nat := 0
  f60 : Nat := 0
  f61 : Nat := 0
  f62 : Nat := 0
  f63 : Nat := 0
  f64 : Nat := 0
  f65 : Nat := 0
  f66 : Nat := 0
  f67 : Nat := 0
  f68 : Nat := 0
  f69 : Nat := 0
  f70 : Nat := 0

@[noinline]
def mkBigCtor (x : Nat) : BigCtor :=
  { f70 := x }

def bigCtorField (x : Nat) : Nat :=
  (mkBigCtor x).f70

inductive ScalarChoice where
  | first
  | second
  | third

@[noinline]
def selectScalarChoice : ScalarChoice → Nat
  | .first => 10
  | .second => 20
  | .third => 30

def scalarCasesInternal : Nat :=
  selectScalarChoice .third

@[noinline]
def idInt (value : Int) : Int :=
  value

@[noinline]
def negateInt (value : Int) : Int :=
  -value

@[noinline]
def intOfNat (value : Nat) : Int :=
  Int.ofNat value

@[noinline]
def negIntOfNat (value : Nat) : Int :=
  -(Int.ofNat value)

@[noinline]
def addInt (left right : Int) : Int :=
  left + right

@[noinline]
def subInt (left right : Int) : Int :=
  left - right

@[noinline]
def mulInt (left right : Int) : Int :=
  left * right

@[noinline]
def divModInt (left right : Int) : Int × Int :=
  (left / right, left % right)

@[noinline]
def shiftLeftInt (value : Int) (count : Nat) : Int :=
  Int.shiftLeft value count

@[noinline]
def shiftRightInt (value : Int) (count : Nat) : Int :=
  Int.shiftRight value count

@[noinline]
def decideIntEq (left right : Int) : Bool :=
  decide (left = right)

@[noinline]
def decideIntLt (left right : Int) : Bool :=
  decide (left < right)

@[noinline]
def decideIntLe (left right : Int) : Bool :=
  decide (left ≤ right)

@[noinline]
def natAbsInt (value : Int) : Nat :=
  value.natAbs

@[noinline]
def intPosImmediate : Int :=
  2147483647

@[noinline]
def intPosHeap : Int :=
  2147483648

@[noinline]
def intNegImmediate : Int :=
  -2147483648

@[noinline]
def intNegHeap : Int :=
  -2147483649

@[noinline]
def classifyInt : Int → Nat
  | .ofNat _ => 10
  | .negSucc _ => 20

@[noinline]
def addNat (left right : Nat) : Nat :=
  left + right

@[noinline]
def subNat (left right : Nat) : Nat :=
  left - right

@[noinline]
def mulNat (left right : Nat) : Nat :=
  left * right

@[noinline]
def divModNat (left right : Nat) : Nat × Nat :=
  (left / right, left % right)

@[noinline]
def landNat (left right : Nat) : Nat :=
  Nat.land left right

@[noinline]
def lorNat (left right : Nat) : Nat :=
  Nat.lor left right

@[noinline]
def xorNat (left right : Nat) : Nat :=
  Nat.xor left right

@[noinline]
def shiftLeftNat (value count : Nat) : Nat :=
  Nat.shiftLeft value count

@[noinline]
def shiftRightNat (value count : Nat) : Nat :=
  Nat.shiftRight value count

@[noinline]
def decideNatEq (left right : Nat) : Bool :=
  decide (left = right)

@[noinline]
def decideNatLt (left right : Nat) : Bool :=
  decide (left < right)

@[noinline]
def decideNatLe (left right : Nat) : Bool :=
  decide (left ≤ right)

@[implemented_by NativeEffects.recordImpl]
def record (value : Nat) : Nat :=
  value + 1

@[noinline]
def recordOnce (value : Nat) : Nat :=
  record value

@[noinline]
def recordTwice (value : Nat) : Nat :=
  record (record value)

@[implemented_by NativeEffects.recordByteArrayImpl]
def recordByteArray (value : ByteArray) (byte : UInt8) : ByteArray :=
  value.set! 0 byte

@[noinline]
def recordByteArrayTwice (value : ByteArray) : ByteArray :=
  recordByteArray (recordByteArray value 1) 2

/-!
Copy a repeated-child cached String DAG into a transient three-alias owner,
project the two surviving aliases, and release the ignored alias before an
ordered external suspension. The selected path then either preserves one
survivor or appends through it before the same cache is read again.
-/
structure TransientCachedStringAliases where
  left : String
  right : String
  ignored : String

@[noinline]
def makeTransientCachedStringAliases
    (source : CachedSharedStringOwner) : TransientCachedStringAliases :=
  { left := source.left, right := source.right, ignored := source.left }

@[noinline]
def cachedSharedStringDagAcrossEffect
    (mutate : Bool) :
    String × Nat × String × CachedSharedStringOwner :=
  let cached := cachedSharedStringOwner
  let aliases := makeTransientCachedStringAliases cached
  let outside := aliases.left
  let selected := aliases.right
  let marker := record 7
  let result := if mutate then String.Internal.append selected "!" else selected
  let second := cachedSharedStringOwner
  (outside, marker, result, second)

/-!
Carry one cached String survivor across a caught `Except` error while the
ignored error payload owns two more aliases of the same repeated child.
The success path avoids constructing and recursively releasing that payload.
-/
structure CachedStringAliasError where
  first : String
  second : String
  marker : Nat

@[noinline]
def cachedStringAliasAttempt
    (throwing : Bool) (success first second : String) :
    Except CachedStringAliasError String :=
  if throwing then
    .error { first, second, marker := 17 }
  else
    .ok success

@[noinline]
def recoverCachedStringAlias
    (fallback : String) (attempt : Except CachedStringAliasError String) : String :=
  match attempt.tryCatch (fun _ => .ok fallback) with
  | .ok value => value
  | .error _ => fallback

@[noinline]
def cachedSharedStringDagAcrossCatch
    (throwing : Bool) : String × String × CachedSharedStringOwner :=
  let cached := cachedSharedStringOwner
  let aliases := makeTransientCachedStringAliases cached
  let outside := aliases.left
  let attempt := cachedStringAliasAttempt throwing aliases.right aliases.ignored aliases.right
  let selected := recoverCachedStringAlias outside attempt
  let result := String.Internal.append selected "!"
  let second := cachedSharedStringOwner
  (outside, result, second)

/-!
Carry two aliases of the same cached String through a self-tail loop while a
third alias remains live outside it. Every iteration swaps the carried aliases,
flips the selector, constructs a fresh owner, and releases the previous owner.
-/
structure TailCachedStringState where
  primary : String
  secondary : String
  choosePrimary : Bool

@[noinline]
def tailTransferCachedString : Nat → TailCachedStringState → String
  | 0, state =>
      if state.choosePrimary then state.primary else state.secondary
  | remaining + 1, state =>
      tailTransferCachedString remaining {
        primary := state.secondary
        secondary := state.primary
        choosePrimary := !state.choosePrimary
      }

@[noinline]
def cachedSharedStringDagAcrossTail
    (steps : Nat) : String × String × CachedSharedStringOwner :=
  let cached := cachedSharedStringOwner
  let aliases := makeTransientCachedStringAliases cached
  let outside := aliases.left
  let selected := tailTransferCachedString steps {
    primary := aliases.right
    secondary := aliases.ignored
    choosePrimary := true
  }
  let result := String.Internal.append selected "!"
  let second := cachedSharedStringOwner
  (outside, result, second)

/-!
Retain every repeated-child state owner across a non-tail recursive call.
The noinline reconciler consumes both the returned child and the older state
only during unwind, while preserving the same observable String.
-/
@[noinline]
def reconcileNonTailCachedString
    (state : TailCachedStringState) (recursive : String) : String :=
  let current :=
    if state.choosePrimary then state.primary else state.secondary
  if recursive == current then recursive else current

@[noinline]
def retainCachedStringAcrossRecursion :
    Nat → TailCachedStringState → String
  | 0, state =>
      if state.choosePrimary then state.primary else state.secondary
  | remaining + 1, state =>
      let recursive := retainCachedStringAcrossRecursion remaining {
        primary := state.secondary
        secondary := state.primary
        choosePrimary := !state.choosePrimary
      }
      reconcileNonTailCachedString state recursive

@[noinline]
def cachedSharedStringDagAcrossNonTail
    (steps : Nat) : String × String × CachedSharedStringOwner :=
  let cached := cachedSharedStringOwner
  let aliases := makeTransientCachedStringAliases cached
  let outside := aliases.left
  let selected := retainCachedStringAcrossRecursion steps {
    primary := aliases.right
    secondary := aliases.ignored
    choosePrimary := true
  }
  let result := String.Internal.append selected "!"
  let second := cachedSharedStringOwner
  (outside, result, second)

/-!
Transfer the same repeated-child state through two mutually recursive
functions. Each call is tail-position, but no call targets the current
declaration, isolating cross-declaration tail ownership from S17's direct
self-tail update and S18's retained non-tail unwind.
-/
mutual
  @[noinline]
  def mutualTailCachedStringA :
      Nat → TailCachedStringState → String
    | 0, state =>
        if state.choosePrimary then state.primary else state.secondary
    | remaining + 1, state =>
        mutualTailCachedStringB remaining {
          primary := state.secondary
          secondary := state.primary
          choosePrimary := !state.choosePrimary
        }

  @[noinline]
  def mutualTailCachedStringB :
      Nat → TailCachedStringState → String
    | 0, state =>
        if state.choosePrimary then state.primary else state.secondary
    | remaining + 1, state =>
        mutualTailCachedStringA remaining {
          primary := state.secondary
          secondary := state.primary
          choosePrimary := !state.choosePrimary
        }
end

@[noinline]
def cachedSharedStringDagAcrossMutualTail
    (steps : Nat) : String × String × CachedSharedStringOwner :=
  let cached := cachedSharedStringOwner
  let aliases := makeTransientCachedStringAliases cached
  let outside := aliases.left
  let selected := mutualTailCachedStringA steps {
    primary := aliases.right
    secondary := aliases.ignored
    choosePrimary := true
  }
  let result := String.Internal.append selected "!"
  let second := cachedSharedStringOwner
  (outside, result, second)

/-!
Transfer two aliases of the same ByteArray through mutually recursive tail
calls, then mutate the selected survivor while an outside alias remains live.
The mutation must therefore preserve the outside alias through copy-on-write.
-/
structure MutualTailByteArrayState where
  primary : ByteArray
  secondary : ByteArray
  choosePrimary : Bool

mutual
  @[noinline]
  def mutualTailByteArrayA : Nat → MutualTailByteArrayState → ByteArray
    | 0, state =>
        if state.choosePrimary then state.primary else state.secondary
    | remaining + 1, state =>
        mutualTailByteArrayB remaining {
          primary := state.secondary
          secondary := state.primary
          choosePrimary := !state.choosePrimary
        }

  @[noinline]
  def mutualTailByteArrayB : Nat → MutualTailByteArrayState → ByteArray
    | 0, state =>
        if state.choosePrimary then state.primary else state.secondary
    | remaining + 1, state =>
        mutualTailByteArrayA remaining {
          primary := state.secondary
          secondary := state.primary
          choosePrimary := !state.choosePrimary
        }
end

@[noinline]
def sharedByteArrayAcrossMutualTail
    (steps : Nat) (source : ByteArray) : ByteArray × ByteArray :=
  let selected := mutualTailByteArrayA steps {
    primary := source
    secondary := source
    choosePrimary := true
  }
  let result := selected.set! 2 42
  (source, result)

/--
Use a captured ByteArray for the final time before passing its outside alias to
an ordered effect. The post-effect read observes the updated result.
-/
def effectCapturedByteArrayFinalUse
    (source : ByteArray) : ByteArray × Nat × Nat :=
  let reader := fun index => (source.get! index).toNat
  let before := applyCapturedByteArrayRead reader 1
  let updated := recordByteArray source 42
  let after := (updated.get! 0).toNat
  (updated, before, after)

/--
Keep a captured ByteArray live across an ordered effect, then invoke the same
closure again. The effect must return an updated copy while the capture still
observes the original array.
-/
def effectCapturedByteArrayRetainedUse
    (source : ByteArray) : ByteArray × Nat × Nat :=
  let reader := fun index => (source.get! index).toNat
  let before := applyCapturedByteArrayRead reader 1
  let updated := recordByteArray source 42
  let after := applyCapturedByteArrayRead reader 0
  (updated, before, after)

@[noinline]
def recordAliasedByteArrays (first second : ByteArray) : ByteArray × ByteArray :=
  (recordByteArray first 42, second)

structure NestedAliasedByteArrays where
  first : ByteArray
  second : ByteArray

structure MixedLayoutAliasedByteArrays where
  first : ByteArray
  second : ByteArray
  cursor : USize
  marker : UInt32

@[noinline]
def recordNestedAliasedByteArrayLayout (value : NestedAliasedByteArrays) :
    ByteArray × ByteArray :=
  (recordByteArray value.first 42, value.second)

@[noinline]
def recordNestedAliasedByteArrayMixedLayout
    (value : MixedLayoutAliasedByteArrays) : MixedLayoutAliasedByteArrays :=
  { value with first := recordByteArray value.first 42 }

@[noinline]
def recordNestedAliasedByteArrayList (values : List ByteArray) :
    ByteArray × ByteArray :=
  match values with
  | first :: second :: _ => (recordByteArray first 42, second)
  | _ => (⟨#[]⟩, ⟨#[]⟩)

@[noinline]
def recordTriplyAliasedByteArrays (first second third : ByteArray) :
    ByteArray × ByteArray × ByteArray :=
  (recordByteArray first 42, second, third)

@[noinline]
def recordTwoAliasedByteArrayGroups
    (first firstAlias second secondAlias : ByteArray) :
    (ByteArray × ByteArray) × (ByteArray × ByteArray) :=
  let firstUpdated := recordByteArray first 42
  let secondUpdated := recordByteArray second 99
  ((firstUpdated, firstAlias), (secondUpdated, secondAlias))

@[noinline]
def idByteArray (value : ByteArray) : ByteArray :=
  value

@[noinline]
def byteArraySize (value : ByteArray) : Nat :=
  value.size

@[noinline]
def byteArrayGet (value : ByteArray) (index : Nat) : UInt8 :=
  value.get! index

@[noinline]
def conditionalByteArrayGet (read : Bool) (value : ByteArray) : UInt8 :=
  if read then value.get! 0 else 42

@[noinline]
def byteArraySetUnique (value : ByteArray) : ByteArray :=
  value.set! 0 255

@[noinline]
def byteArraySetShared (value : ByteArray) : ByteArray × ByteArray :=
  let updated := value.set! 2 255
  (value, updated)

end Source

end Fir.Validation.Corpus
