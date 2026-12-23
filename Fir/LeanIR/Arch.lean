import Lean.Expr

/-!
# Target word-size parameters and finite Impure LCNF type surface

Shared target-independent definitions parameterized by `WordSize` (`bits32` for
Pure Wasm32 and `bits64` for future `arm64` / `x86_64` backends and 64-bit C
differential checks). Bounds match Lean `v4.37.0-rc2` (`lean.h`).
-/

namespace Fir.LeanIR

open Lean

/-- Machine pointer / `USize` word width. -/
inductive WordSize where
  | bits32
  | bits64
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

namespace WordSize

/-- Bit width of pointers and `USize`. -/
def bits : WordSize → Nat
  | .bits32 => 32
  | .bits64 => 64

/-- Byte width of a pointer / `USize` slot (`sizeof(void*)`). -/
def wordBytes : WordSize → Nat
  | .bits32 => 4
  | .bits64 => 8

/-- Maximum immediate tagged natural payload (`LEAN_MAX_SMALL_NAT`).
On 32-bit targets this is `2^31 - 1`; on 64-bit targets it is `2^63 - 1`. -/
def maxTaggedPayload : WordSize → Nat
  | .bits32 => 2 ^ 31 - 1
  | .bits64 => 2 ^ 63 - 1

/-- Inclusive lower bound of immediate tagged signed `Int` (`lean.h:1923-1968`). -/
def smallIntMin : WordSize → Int
  | .bits32 => -(2 ^ 30 : Int)
  | .bits64 => -(2 ^ 31 : Int)

/-- Inclusive upper bound of immediate tagged signed `Int` (`lean.h:1923-1968`). -/
def smallIntMax : WordSize → Int
  | .bits32 => (2 ^ 30 : Int) - 1
  | .bits64 => (2 ^ 31 : Int) - 1

/-- Maximum heap constructor tag reserved by Lean's object header (`0..243`,
distinct from `maxTaggedPayload` for nullary immediate constructors). -/
def maxHeapCtorTag : Nat := 243

/-- Lean C runtime profile bounds for heap constructors (`lean.h:118,133-134,864-865,893`). -/
def maxCProfileObjectFields : Nat := 255
def maxCProfileScalarAreaBytes : Nat := 1023

/-- Check whether a signed `Int` fits the canonical tagged immediate range. -/
def isSmallInt (arch : WordSize) (value : Int) : Bool :=
  decide (arch.smallIntMin ≤ value ∧ value ≤ arch.smallIntMax)

/-- Canonical tagged payload for a small signed `Int` (`-1` maps to `2^31 - 1`
on `bits32` and `2^32 - 1` on `bits64`, matching `lean.h:1923-1968`). -/
def encodeSmallIntPayload (arch : WordSize) (value : Int) : Nat :=
  match arch with
  | .bits32 => Int.toNat (value.emod (2 ^ 31 : Int))
  | .bits64 => Int.toNat (value.emod (2 ^ 32 : Int))

theorem encodeSmallIntPayload_le_maxTaggedPayload (arch : WordSize) (value : Int) :
    arch.encodeSmallIntPayload value ≤ arch.maxTaggedPayload := by
  cases arch <;> simp only [encodeSmallIntPayload, maxTaggedPayload]
  · have hlt : value.emod (2 ^ 31 : Int) < (2 ^ 31 : Int) := Int.emod_lt_of_pos value (by decide)
    have hge : 0 ≤ value.emod (2 ^ 31 : Int) := Int.emod_nonneg value (by decide)
    omega
  · have hlt : value.emod (2 ^ 32 : Int) < (2 ^ 32 : Int) := Int.emod_lt_of_pos value (by decide)
    have hge : 0 ≤ value.emod (2 ^ 32 : Int) := Int.emod_nonneg value (by decide)
    omega

end WordSize

/-- Finite unboxed scalar types in Final Impure LCNF. -/
inductive ScalarType where
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | float32
  | float
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

namespace ScalarType

/-- Storage width in bytes of a scalar value on architecture `arch`. -/
def byteWidth (arch : WordSize) : ScalarType → Nat
  | .uint8   => 1
  | .uint16  => 2
  | .uint32  => 4
  | .uint64  => 8
  | .usize   => arch.wordBytes
  | .float32 => 4
  | .float   => 8

/-- Whether `box ty x` yields an immediate tagged object rather than allocating
a heap cell (`lean_box_uint32` allocates on 32-bit targets and tags on 64-bit). -/
def boxIsTagged (arch : WordSize) : ScalarType → Bool
  | .uint8   => true
  | .uint16  => true
  | .uint32  => arch == .bits64
  | .uint64  => false
  | .usize   => false
  | .float32 => false
  | .float   => false

end ScalarType

/-- Finite classification of Final Impure LCNF types, avoiding dynamic `Expr.eqv`. -/
inductive ImpureType where
  | object
  | tagged
  | tobject
  | erased
  | void
  | scalar (ty : ScalarType)
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

namespace ImpureType

/-- Total classifier mapping canonical Lean Impure LCNF type expressions into
the finite `ImpureType` domain. -/
def ofExpr? : Expr → Option ImpureType
  | .const ``UInt8 _         => some (.scalar .uint8)
  | .const ``UInt16 _        => some (.scalar .uint16)
  | .const ``UInt32 _        => some (.scalar .uint32)
  | .const ``UInt64 _        => some (.scalar .uint64)
  | .const ``USize _         => some (.scalar .usize)
  | .const ``Float32 _       => some (.scalar .float32)
  | .const ``Float _         => some (.scalar .float)
  | .const `lcErased _       => some .erased
  | .const `lcAny _          => some .tobject
  | .const `obj _            => some .object
  | .const `tobj _           => some .tobject
  | .const `tagged _         => some .tagged
  | .const `void _           => some .void
  | _                        => none

end ImpureType

/-- Declaration initialization class in Lean `v4.37.0-rc2` (`EmitC.lean:625-663,988-1006`).
Zero arguments alone does not imply lazy caching. -/
inductive DeclInitClass where
  | simpleGround
  | closedLazy
  | moduleInit
  | regular
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

end Fir.LeanIR
