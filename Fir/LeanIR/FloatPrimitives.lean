module

public import Lean.Data.Name
public import Init.Data.Float.Model.Float

/-!
# Scalar floating-point externals of final impure LCNF

A declaration has exactly one shape. Its meaning takes that shape's arguments
and produces its result. Both the primitive table and the resident ABI consume
this description. No host floating-point instruction is needed to evaluate it.
-/

@[expose] public section

set_option autoImplicit false

namespace Fir.LeanIR.FloatPrimitives
open Lean

/-- Raw binary64 lane. This distinguishes a float argument from a UInt64. -/
structure Bits where
  val : UInt64
  deriving BEq, Repr

private def unary (f : Float.Model → Float.Model) (x : Bits) : Bits :=
  ⟨(f (.ofBits x.val)).toBits⟩

private def binary (f : Float.Model → Float.Model → Float.Model) (x y : Bits) : Bits :=
  ⟨(f (.ofBits x.val) (.ofBits y.val)).toBits⟩

private def compareBits (f : Float.Model → Float.Model → Bool) (x y : Bits) : Bool :=
  f (.ofBits x.val) (.ofBits y.val)

/-- Lean's floor and round externs are opaque. Round the exact finite
significand divided by its denominator. Negative floor rounds up in magnitude,
nearest rounds ties away from zero. Keep the sign when the magnitude is zero. -/
def integral (nearest : Bool) (x : Bits) : Bits :=
  let v := Float.Model.ofBits x.val
  match v.unpack with
  | .finite sign mantissa exponent _ =>
    if exponent ≥ 0 then x else
    let d := 2 ^ (-exponent).toNat
    let rem := mantissa % d
    let up := if nearest then decide (2 * rem ≥ d) else
      decide (sign = .negative) && rem != 0
    let n := mantissa / d + (if up then 1 else 0)
    if n == 0 then ⟨(Float.Model.pack (.zero sign)).toBits⟩
    else ⟨(Float.Model.ofInt (sign.apply n)).toBits⟩
  | _ => ⟨v.toBits⟩

inductive Meaning where
  | fromWord (f : UInt64 → Bits)
  | toWord (f : Bits → UInt64)
  | unary (f : Bits → Bits)
  | binary (f : Bits → Bits → Bits)
  | decision (f : Bits → Bits → Bool)

inductive Op where
  | fromUInt64 | ofModel | ofBits | add | sub | mul | div | neg
  | beq | decLt | decLe | abs | sqrt | floor | round | toUInt64
  deriving DecidableEq, Repr

structure Entry where
  name : Name
  meaning : Meaning
  /-- Historically, the math inventory excludes these calls from coverage. -/
  core : Bool := true

/-- FIR transports raw lanes through bit casts and sign operations, including
NaN payloads. Numeric operations use Lean's canonical NaN model. -/
@[no_expose] def Op.entry : Op → Entry
  | .fromUInt64 => ⟨`UInt64.toFloat, .fromWord fun u => ⟨(Float.Model.ofUInt64 u).toBits⟩, true⟩
  | .ofModel => ⟨`Float.ofModel, .fromWord Bits.mk, true⟩
  | .ofBits => ⟨`Float.ofBits, .fromWord Bits.mk, true⟩
  | .add => ⟨`Float.add, .binary (binary Float.Model.add), true⟩
  | .sub => ⟨`Float.sub, .binary (binary Float.Model.sub), true⟩
  | .mul => ⟨`Float.mul, .binary (binary Float.Model.mul), true⟩
  | .div => ⟨`Float.div, .binary (binary Float.Model.div), true⟩
  | .neg => ⟨`Float.neg, .unary fun x => ⟨x.val ^^^ 0x8000000000000000⟩, true⟩
  | .beq => ⟨`Float.beq, .decision (compareBits Float.Model.beq), true⟩
  | .decLt => ⟨`Float.decLt, .decision (compareBits Float.Model.lt), true⟩
  | .decLe => ⟨`Float.decLe, .decision (compareBits Float.Model.le), true⟩
  | .abs => ⟨`Float.abs, .unary fun x => ⟨x.val &&& 0x7fffffffffffffff⟩, true⟩
  | .sqrt => ⟨`Float.sqrt, .unary (unary Float.Model.sqrt), true⟩
  | .floor => ⟨`Float.floor, .unary (integral false), true⟩
  | .round => ⟨`Float.round, .unary (integral true), false⟩
  | .toUInt64 => ⟨`Float.toUInt64, .toWord fun x => (Float.Model.ofBits x.val).toUInt64, false⟩

def all : List Op :=
  [.fromUInt64, .ofModel, .ofBits, .add, .sub, .mul, .div, .neg,
   .beq, .decLt, .decLe, .abs, .sqrt, .floor, .round, .toUInt64]

def names := (all.map fun op => op.entry.name).toArray
def find? (name : Name) : Option Op := all.find? fun op => op.entry.name == name

theorem find_entry (op : Op) : find? op.entry.name = some op := by
  cases op <;> simp [find?, all, Op.entry]

theorem names_nodup : names.toList.Nodup := by
  simp [names, all, Op.entry]

end Fir.LeanIR.FloatPrimitives
