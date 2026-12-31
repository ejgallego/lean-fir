module

public import Lean.Compiler.LCNF.Basic

/-!
# Target word-size parameters, object layout profiles, and finite Impure LCNF types

Shared target-independent definitions parameterized by `WordSize` (`bits32` for
Pure Wasm32 and `bits64` for future `arm64` / `x86_64` backends and 64-bit C
differential checks). Bounds match Lean v4.37.1 (`lean.h`).
-/

@[expose] public section

namespace Fir.LeanIR

open Lean
open Lean.Compiler

/-- Machine pointer / `USize` word width. -/
inductive WordSize where
  | bits32
  | bits64
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

/-- Target byte ordering for multi-byte scalar loads/stores (`sproj`/`sset`). -/
inductive Endianness where
  | little
  | big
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

/-- Inclusive lower bound of immediate tagged signed `Int` (`lean.h:1923-1975`). -/
def smallIntMin : WordSize → Int
  | .bits32 => -(2 ^ 30 : Int)
  | .bits64 => -(2 ^ 31 : Int)

/-- Inclusive upper bound of immediate tagged signed `Int` (`lean.h:1923-1975`). -/
def smallIntMax : WordSize → Int
  | .bits32 => (2 ^ 30 : Int) - 1
  | .bits64 => (2 ^ 31 : Int) - 1

/-- Check whether a signed `Int` fits the canonical tagged immediate range. -/
def isSmallInt (arch : WordSize) (value : Int) : Bool :=
  decide (arch.smallIntMin ≤ value ∧ value ≤ arch.smallIntMax)

/-- Canonical tagged payload for a small signed `Int` (`-1` maps to `2^31 - 1`
on `bits32` and `2^32 - 1` on `bits64`, matching `lean.h:1923-1975`). -/
def encodeSmallIntPayload (arch : WordSize) (value : Int) : Nat :=
  match arch with
  | .bits32 => Int.toNat (value % (2 ^ 31 : Int))
  | .bits64 => Int.toNat (value % (2 ^ 32 : Int))

/-- Inverse of `encodeSmallIntPayload` on canonical tagged small `Int` payloads. -/
def decodeSmallIntPayload (arch : WordSize) (payload : Nat) : Int :=
  match arch with
  | .bits32 =>
      if payload < 2 ^ 30 then Int.ofNat payload
      else Int.ofNat payload - (2 ^ 31 : Int)
  | .bits64 =>
      if payload < 2 ^ 31 then Int.ofNat payload
      else Int.ofNat payload - (2 ^ 32 : Int)

theorem encodeSmallIntPayload_le_maxTaggedPayload (arch : WordSize) (value : Int) :
    arch.encodeSmallIntPayload value ≤ arch.maxTaggedPayload := by
  cases arch <;> simp only [encodeSmallIntPayload, maxTaggedPayload] <;> omega

theorem decodeSmallIntPayload_encodeSmallIntPayload (arch : WordSize) (value : Int)
    (hSmall : arch.isSmallInt value = true) :
    arch.decodeSmallIntPayload (arch.encodeSmallIntPayload value) = value := by
  cases arch
  · have ⟨hLo, hHi⟩ : -(2 ^ 30 : Int) ≤ value ∧ value ≤ (2 ^ 30 : Int) - 1 :=
      of_decide_eq_true hSmall
    unfold decodeSmallIntPayload encodeSmallIntPayload
    by_cases hNonNeg : 0 ≤ value
    · have hMod : value % (2 ^ 31 : Int) = value := by omega
      simp only [hMod, Int.ofNat_eq_natCast, Int.toNat_of_nonneg hNonNeg]
      split <;> omega
    · have hPos : 0 ≤ value + (2 ^ 31 : Int) := by omega
      have hMod : value % (2 ^ 31 : Int) = value + (2 ^ 31 : Int) := by omega
      simp only [hMod, Int.ofNat_eq_natCast, Int.toNat_of_nonneg hPos]
      split <;> omega
  · have ⟨hLo, hHi⟩ : -(2 ^ 31 : Int) ≤ value ∧ value ≤ (2 ^ 31 : Int) - 1 :=
      of_decide_eq_true hSmall
    unfold decodeSmallIntPayload encodeSmallIntPayload
    by_cases hNonNeg : 0 ≤ value
    · have hMod : value % (2 ^ 32 : Int) = value := by omega
      simp only [hMod, Int.ofNat_eq_natCast, Int.toNat_of_nonneg hNonNeg]
      split <;> omega
    · have hPos : 0 ≤ value + (2 ^ 32 : Int) := by omega
      have hMod : value % (2 ^ 32 : Int) = value + (2 ^ 32 : Int) := by omega
      simp only [hMod, Int.ofNat_eq_natCast, Int.toNat_of_nonneg hPos]
      split <;> omega

end WordSize

/-- Reference-counting overflow policy for a runtime profile.
Lean's C runtime (`lean.h:151-160, 658-732`) transitions saturated counts into
a sticky frozen state (never freed, never exclusive again) rather than trapping. -/
inductive RcOverflowPolicy where
  | stickyFreeze (threshold : Nat)
  | checkedTrap (limit : Nat)
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

/-- Object-header and runtime layout limits, kept separate from `WordSize` so
the word-size-parametric semantics is not coupled to C-header or Wasm limits. -/
structure ObjectLayoutLimits where
  maxHeapCtorTag : Nat
  maxObjectFields : Nat
  maxScalarAreaBytes : Nat
  rcPolicy : RcOverflowPolicy
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

namespace ObjectLayoutLimits

/-- Standard Lean `v4.37.1` C runtime object-header profile
(`lean.h:118, 133-134, 151-160, 659-669, 864-865, 893`):
- heap constructor tag `0..243`
- object field count `≤ 255` (`m_other : uint8_t`)
- total scalar area `usize * wordBytes + ssize ≤ 1023`
- sticky RC freeze when single-threaded `m_rc` passes `INT_MAX = 2^31 - 1`. -/
def leanC : ObjectLayoutLimits where
  maxHeapCtorTag := 243
  maxObjectFields := 255
  maxScalarAreaBytes := 1023
  rcPolicy := .stickyFreeze (2 ^ 31 - 1)

end ObjectLayoutLimits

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

/-- Total classifier matching the exact 12 canonical `LCNF.ImpureType.*`
constants (with empty universe lists `[]`, matching `Fir.Wasm.abiKind?`). -/
def ofExpr? : Expr → Option ImpureType
  | LCNF.ImpureType.object  => some .object
  | LCNF.ImpureType.tagged  => some .tagged
  | LCNF.ImpureType.tobject => some .tobject
  | LCNF.ImpureType.erased  => some .erased
  | LCNF.ImpureType.void    => some .void
  | LCNF.ImpureType.uint8   => some (.scalar .uint8)
  | LCNF.ImpureType.uint16  => some (.scalar .uint16)
  | LCNF.ImpureType.uint32  => some (.scalar .uint32)
  | LCNF.ImpureType.uint64  => some (.scalar .uint64)
  | LCNF.ImpureType.usize   => some (.scalar .usize)
  | LCNF.ImpureType.float32 => some (.scalar .float32)
  | LCNF.ImpureType.float   => some (.scalar .float)
  | _                       => none

theorem ofExpr?_object  : ofExpr? LCNF.ImpureType.object  = some .object            := rfl
theorem ofExpr?_tagged  : ofExpr? LCNF.ImpureType.tagged  = some .tagged            := rfl
theorem ofExpr?_tobject : ofExpr? LCNF.ImpureType.tobject = some .tobject           := rfl
theorem ofExpr?_erased  : ofExpr? LCNF.ImpureType.erased  = some .erased            := rfl
theorem ofExpr?_void    : ofExpr? LCNF.ImpureType.void    = some .void              := rfl
theorem ofExpr?_uint8   : ofExpr? LCNF.ImpureType.uint8   = some (.scalar .uint8)   := rfl
theorem ofExpr?_uint16  : ofExpr? LCNF.ImpureType.uint16  = some (.scalar .uint16)  := rfl
theorem ofExpr?_uint32  : ofExpr? LCNF.ImpureType.uint32  = some (.scalar .uint32)  := rfl
theorem ofExpr?_uint64  : ofExpr? LCNF.ImpureType.uint64  = some (.scalar .uint64)  := rfl
theorem ofExpr?_usize   : ofExpr? LCNF.ImpureType.usize   = some (.scalar .usize)   := rfl
theorem ofExpr?_float32 : ofExpr? LCNF.ImpureType.float32 = some (.scalar .float32) := rfl
theorem ofExpr?_float   : ofExpr? LCNF.ImpureType.float   = some (.scalar .float)   := rfl

def isScalar : ImpureType → Bool
  | .scalar _ => true
  | _ => false

def isObjectLike : ImpureType → Bool
  | .object | .tagged | .tobject => true
  | _ => false

def isObjectField : ImpureType → Bool
  | .object | .tagged | .tobject | .erased => true
  | _ => false

/-- Directional subtyping between Impure LCNF value types. -/
def refines (actual expected : ImpureType) : Bool :=
  actual == expected ||
    (expected == .tobject && (actual == .object || actual == .tagged || actual == .erased))

/-- Valid discriminator types for `cases` in Final Impure LCNF. -/
def isValidCasesDiscr : ImpureType → Bool
  | .object | .tagged | .tobject => true
  | .scalar .uint8 | .scalar .uint16 | .scalar .uint32 => true
  | _ => false

/-- Target-independent Impure LCNF type of a literal value. -/
def ofLiteral : LCNF.LitValue → ImpureType
  | .nat _    => .tobject
  | .str _    => .object
  | .uint8 _  => .scalar .uint8
  | .uint16 _ => .scalar .uint16
  | .uint32 _ => .scalar .uint32
  | .uint64 _ => .scalar .uint64
  | .usize _  => .scalar .usize

/-- Target-independent Impure LCNF type of a constructor allocation. -/
def ofCtor (info : LCNF.CtorInfo) : ImpureType :=
  if info.size == 0 && info.usize == 0 && info.ssize == 0 then .tagged else .object

end ImpureType

/-- Declaration initialization class in Lean `v4.37.1`
(`EmitC.lean:988-1007, 1040-1056`). Zero arguments alone does not imply lazy
caching; all six init classes govern module-init execution and persistence. -/
inductive DeclInitClass where
  /-- Nullary ground constant evaluated once on first use, persisted, and shared via the global cache. -/
  | simpleGround
  /-- Closed nullary constant initialized lazily or during module init and marked persistent. -/
  | closedLazy
  /-- Fallible `[init f]` initializer returning `EIO`/`IO` that can abort module init. -/
  | ioInit
  /-- Effect-only `initialize` block (`IO Unit`) executed during module init. -/
  | initEffect
  /-- Module-level initializer entry point (`initialize_<mod>`) running in import-first order. -/
  | moduleInit
  /-- Ordinary callable function declaration (not invoked automatically at module init). -/
  | regular
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

end Fir.LeanIR
