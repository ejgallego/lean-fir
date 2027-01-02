module

public import Fir.Validation.Corpus.Basic

/-! Validation cases for signed fixed-width integers. -/

public section

namespace Fir.Validation.Corpus

private def int8Value (value : Int) : Int8 :=
  Int8.ofInt value

def int8Cases : Array Case := #[
  exactInt8BinaryExternalCase
    "int8-add-overflow" ``Source.addInt8 Source.addInt8 ``Int8.add
    (int8Value 127) (int8Value 1)
    #["stress", "scalar", "int8", "signed", "arithmetic", "addition",
      "overflow", "wraparound", "boundary", "i32"]
    "Wrap signed Int8 maximum plus one to the minimum two's-complement value",
  exactInt8BinaryExternalCase
    "int8-sub-underflow" ``Source.subInt8 Source.subInt8 ``Int8.sub
    (int8Value (-128)) (int8Value 1)
    #["stress", "scalar", "int8", "signed", "arithmetic", "subtraction",
      "underflow", "wraparound", "boundary", "i32"]
    "Wrap signed Int8 minimum minus one to the maximum value",
  exactInt8BinaryExternalCase
    "int8-mul-overflow" ``Source.mulInt8 Source.mulInt8 ``Int8.mul
    (int8Value 64) (int8Value 2)
    #["stress", "scalar", "int8", "signed", "arithmetic", "multiplication",
      "overflow", "wraparound", "boundary", "i32"]
    "Wrap the exact high multiplication bit into the Int8 sign bit",
  exactInt8BinaryExternalCase
    "int8-div-negative-truncates" ``Source.divInt8 Source.divInt8 ``Int8.div
    (int8Value (-7)) (int8Value 3)
    #["stress", "scalar", "int8", "signed", "arithmetic", "division",
      "negative", "truncate-zero", "boundary", "i32"]
    "Truncate signed Int8 division of negative seven by positive three toward zero",
  exactInt8BinaryExternalCase
    "int8-div-min-neg-one" ``Source.divInt8 Source.divInt8 ``Int8.div
    (int8Value (-128)) (int8Value (-1))
    #["stress", "scalar", "int8", "signed", "arithmetic", "division",
      "overflow", "wraparound", "minimum", "boundary", "i32"]
    "Wrap the unique overflowing signed Int8 quotient min / -1 back to min",
  exactInt8BinaryExternalCase
    "int8-div-zero" ``Source.divInt8 Source.divInt8 ``Int8.div
    (int8Value (-7)) (int8Value 0)
    #["stress", "scalar", "int8", "signed", "arithmetic", "division",
      "negative", "zero-divisor", "boundary", "i32"]
    "Pin total signed Int8 division by zero to zero",
  exactInt8BinaryExternalCase
    "int8-mod-negative-dividend" ``Source.modInt8 Source.modInt8 ``Int8.mod
    (int8Value (-7)) (int8Value 3)
    #["stress", "scalar", "int8", "signed", "arithmetic", "remainder",
      "negative-dividend", "truncate-zero", "boundary", "i32"]
    "Retain the dividend sign for signed Int8 remainder of negative seven by three",
  exactInt8BinaryExternalCase
    "int8-mod-negative-divisor" ``Source.modInt8 Source.modInt8 ``Int8.mod
    (int8Value 7) (int8Value (-3))
    #["stress", "scalar", "int8", "signed", "arithmetic", "remainder",
      "negative-divisor", "truncate-zero", "boundary", "i32"]
    "Keep a positive signed Int8 remainder when only the divisor is negative",
  exactInt8BinaryExternalCase
    "int8-mod-zero" ``Source.modInt8 Source.modInt8 ``Int8.mod
    (int8Value (-7)) (int8Value 0)
    #["stress", "scalar", "int8", "signed", "arithmetic", "remainder",
      "negative", "zero-divisor", "boundary", "i32"]
    "Pin signed Int8 remainder by zero to the dividend",
  exactInt8BinaryExternalCase
    "int8-land-mixed" ``Source.landInt8 Source.landInt8 ``Int8.land
    (int8Value (-16)) (int8Value 60)
    #["stress", "scalar", "int8", "signed", "bitwise", "and",
      "mixed-bits", "twos-complement", "i32"]
    "Intersect negative and positive Int8 two's-complement bit groups",
  exactInt8BinaryExternalCase
    "int8-lor-mixed" ``Source.lorInt8 Source.lorInt8 ``Int8.lor
    (int8Value (-64)) (int8Value 60)
    #["stress", "scalar", "int8", "signed", "bitwise", "or",
      "mixed-bits", "twos-complement", "i32"]
    "Union negative and positive Int8 two's-complement bit groups",
  exactInt8BinaryExternalCase
    "int8-xor-mixed" ``Source.xorInt8 Source.xorInt8 ``Int8.xor
    (int8Value (-16)) (int8Value 60)
    #["stress", "scalar", "int8", "signed", "bitwise", "xor",
      "mixed-bits", "twos-complement", "i32"]
    "Exclusive-or negative and positive Int8 two's-complement bit groups",
  exactInt8BinaryExternalCase
    "int8-shift-left-negative-width" ``Source.shiftLeftInt8 Source.shiftLeftInt8
    ``Int8.shiftLeft (int8Value (-127)) (int8Value (-8))
    #["stress", "scalar", "int8", "signed", "bitwise", "shift-left",
      "negative-count", "masked-count", "identity", "boundary", "i32"]
    "Reduce a signed Int8 left-shift count of negative eight to zero",
  exactInt8BinaryExternalCase
    "int8-shift-left-negative-one" ``Source.shiftLeftInt8 Source.shiftLeftInt8
    ``Int8.shiftLeft (int8Value (-127)) (int8Value (-1))
    #["stress", "scalar", "int8", "signed", "bitwise", "shift-left",
      "negative-count", "masked-count", "overflow", "boundary", "i32"]
    "Reduce a signed Int8 left-shift count of negative one to seven",
  exactInt8BinaryExternalCase
    "int8-shift-left-width-plus-one" ``Source.shiftLeftInt8 Source.shiftLeftInt8
    ``Int8.shiftLeft (int8Value (-127)) (int8Value 9)
    #["stress", "scalar", "int8", "signed", "bitwise", "shift-left",
      "oversized-count", "masked-count", "overflow", "boundary", "i32"]
    "Reduce a signed Int8 left-shift count of nine to one",
  exactInt8BinaryExternalCase
    "int8-shift-right-negative-width" ``Source.shiftRightInt8 Source.shiftRightInt8
    ``Int8.shiftRight (int8Value (-127)) (int8Value (-8))
    #["stress", "scalar", "int8", "signed", "bitwise", "shift-right",
      "negative-count", "masked-count", "arithmetic", "identity", "boundary", "i32"]
    "Reduce a signed Int8 arithmetic-right-shift count of negative eight to zero",
  exactInt8BinaryExternalCase
    "int8-shift-right-negative-one" ``Source.shiftRightInt8 Source.shiftRightInt8
    ``Int8.shiftRight (int8Value (-127)) (int8Value (-1))
    #["stress", "scalar", "int8", "signed", "bitwise", "shift-right",
      "negative-count", "masked-count", "arithmetic", "sign-extension",
      "boundary", "i32"]
    "Reduce a signed Int8 right-shift count of negative one to seven and extend the sign",
  exactInt8BinaryExternalCase
    "int8-shift-right-width-plus-one" ``Source.shiftRightInt8 Source.shiftRightInt8
    ``Int8.shiftRight (int8Value (-127)) (int8Value 9)
    #["stress", "scalar", "int8", "signed", "bitwise", "shift-right",
      "oversized-count", "masked-count", "arithmetic", "sign-extension",
      "boundary", "i32"]
    "Reduce a signed Int8 arithmetic-right-shift count of nine to one",
  exactInt8UnaryExternalCase
    "int8-complement-zero" ``Source.complementInt8 Source.complementInt8
    ``Int8.complement (int8Value 0)
    #["stress", "scalar", "int8", "signed", "bitwise", "complement",
      "twos-complement", "boundary", "i32"]
    "Complement Int8 zero to negative one in two's-complement representation",
  exactInt8UnaryExternalCase
    "int8-neg-min" ``Source.negInt8 Source.negInt8 ``Int8.neg
    (int8Value (-128))
    #["stress", "scalar", "int8", "signed", "arithmetic", "negation",
      "minimum", "overflow", "wraparound", "boundary", "i32"]
    "Wrap negation of the signed Int8 minimum back to itself",
  exactInt8UnaryExternalCase
    "int8-abs-negative" ``Source.absInt8 Source.absInt8 ``Int8.abs
    (int8Value (-7))
    #["stress", "scalar", "int8", "signed", "arithmetic", "absolute-value",
      "negative", "i32"]
    "Compute a representable positive Int8 absolute value",
  exactInt8UnaryExternalCase
    "int8-abs-min" ``Source.absInt8 Source.absInt8 ``Int8.abs
    (int8Value (-128))
    #["stress", "scalar", "int8", "signed", "arithmetic", "absolute-value",
      "minimum", "overflow", "wraparound", "boundary", "i32"]
    "Wrap the unrepresentable absolute value of the Int8 minimum back to itself",
  exactInt8DecisionExternalCase
    "int8-dec-eq-negative-true" ``Source.decideInt8Eq Source.decideInt8Eq
    ``Int8.decEq (int8Value (-1)) (int8Value (-1))
    #["stress", "scalar", "int8", "signed", "decision", "equality",
      "negative", "true", "boundary", "i32"]
    "Decide equality of two negative-one Int8 values",
  exactInt8DecisionExternalCase
    "int8-dec-eq-sign-false" ``Source.decideInt8Eq Source.decideInt8Eq
    ``Int8.decEq (int8Value (-1)) (int8Value 1)
    #["stress", "scalar", "int8", "signed", "decision", "equality",
      "opposite-sign", "false", "boundary", "i32"]
    "Reject equality of opposite-sign Int8 bit patterns",
  exactInt8DecisionExternalCase
    "int8-dec-lt-negative-zero-true" ``Source.decideInt8Lt Source.decideInt8Lt
    ``Int8.decLt (int8Value (-1)) (int8Value 0)
    #["stress", "scalar", "int8", "signed", "decision", "ordering",
      "less-than", "opposite-sign", "true", "boundary", "i32"]
    "Order negative one before zero using signed Int8 comparison",
  exactInt8DecisionExternalCase
    "int8-dec-lt-max-min-false" ``Source.decideInt8Lt Source.decideInt8Lt
    ``Int8.decLt (int8Value 127) (int8Value (-128))
    #["stress", "scalar", "int8", "signed", "decision", "ordering",
      "less-than", "opposite-sign", "false", "boundary", "i32"]
    "Reject unsigned-style ordering of the Int8 maximum before the minimum",
  exactInt8DecisionExternalCase
    "int8-dec-le-min-min-true" ``Source.decideInt8Le Source.decideInt8Le
    ``Int8.decLe (int8Value (-128)) (int8Value (-128))
    #["stress", "scalar", "int8", "signed", "decision", "ordering",
      "less-or-equal", "minimum", "equality", "true", "boundary", "i32"]
    "Accept non-strict signed Int8 ordering at the minimum",
  exactInt8DecisionExternalCase
    "int8-dec-le-zero-negative-false" ``Source.decideInt8Le Source.decideInt8Le
    ``Int8.decLe (int8Value 0) (int8Value (-1))
    #["stress", "scalar", "int8", "signed", "decision", "ordering",
      "less-or-equal", "opposite-sign", "false", "boundary", "i32"]
    "Reject non-strict signed Int8 ordering from zero to negative one",
  exactNatToInt8ExternalCase
    "nat-to-int8-max-encoding" ``Source.natToInt8 Source.natToInt8
    ``Int8.ofNat 255
    #["stress", "scalar", "int8", "signed", "conversion", "nat",
      "maximum-encoding", "negative-result", "boundary", "i32"]
    "Wrap Nat 255 to the negative-one Int8 bit pattern",
  exactNatToInt8ExternalCase
    "nat-to-int8-modulus" ``Source.natToInt8 Source.natToInt8
    ``Int8.ofNat 256
    #["stress", "scalar", "int8", "signed", "conversion", "nat",
      "modulus", "overflow", "wraparound", "boundary", "i32"]
    "Wrap Nat 256 at the exact Int8 modulus to zero",
  exactNatToInt8ExternalCase
    "nat-to-int8-multi-limb" ``Source.natToInt8 Source.natToInt8
    ``Int8.ofNat 340282366920938463463374607431768211473
    #["stress", "scalar", "int8", "signed", "conversion", "nat",
      "heap-input", "multi-limb", "wraparound", "i32"]
    "Reduce 2^128 + 17 modulo 2^8 while converting a multi-limb Nat to Int8",
  exactIntToInt8ExternalCase
    "int-to-int8-positive-overflow" ``Source.intToInt8 Source.intToInt8
    ``Int8.ofInt 128
    #["stress", "scalar", "int8", "signed", "conversion", "int",
      "positive", "overflow", "wraparound", "boundary", "i32"]
    "Wrap Int 128 to the signed Int8 minimum",
  exactIntToInt8ExternalCase
    "int-to-int8-negative-underflow" ``Source.intToInt8 Source.intToInt8
    ``Int8.ofInt (-129)
    #["stress", "scalar", "int8", "signed", "conversion", "int",
      "negative", "underflow", "wraparound", "boundary", "i32"]
    "Wrap Int negative 129 to the signed Int8 maximum",
  exactIntToInt8ExternalCase
    "int-to-int8-multi-limb-positive" ``Source.intToInt8 Source.intToInt8
    ``Int8.ofInt 340282366920938463463374607431768211473
    #["stress", "scalar", "int8", "signed", "conversion", "int",
      "positive", "heap-input", "multi-limb", "wraparound", "i32"]
    "Reduce positive 2^128 + 17 modulo 2^8 while converting a heap Int to Int8",
  exactIntToInt8ExternalCase
    "int-to-int8-multi-limb-negative" ``Source.intToInt8 Source.intToInt8
    ``Int8.ofInt (-340282366920938463463374607431768211473)
    #["stress", "scalar", "int8", "signed", "conversion", "int",
      "negative", "heap-input", "multi-limb", "wraparound", "i32"]
    "Reduce negative 2^128 + 17 modulo 2^8 while converting a heap Int to Int8",
  exactInt8ToIntExternalCase
    "int8-to-int-min" ``Source.int8ToInt Source.int8ToInt
    ``Int8.toInt (int8Value (-128))
    #["stress", "scalar", "int8", "signed", "conversion", "int",
      "negative-result", "minimum", "immediate-result", "boundary", "i32"]
    "Sign-extend the signed Int8 minimum to an exact immediate Int",
  exactInt8ToIntExternalCase
    "int8-to-int-max" ``Source.int8ToInt Source.int8ToInt
    ``Int8.toInt (int8Value 127)
    #["stress", "scalar", "int8", "signed", "conversion", "int",
      "positive-result", "maximum", "immediate-result", "boundary", "i32"]
    "Sign-extend the signed Int8 maximum to an exact immediate Int"
]

private structure SignedFixedWidthCaseFamily (α : Type) where
  typeName : Lean.Name
  typeId : String
  sourceSuffix : String
  width : Nat
  wasmLaneTag : String
  codec : FixedWidthCaseCodec α
  ofNat : Nat → α
  ofInt : Int → α
  toInt : α → Int
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  modulo : α → α → α
  land : α → α → α
  lor : α → α → α
  xor : α → α → α
  shiftLeft : α → α → α
  shiftRight : α → α → α
  complement : α → α
  neg : α → α
  abs : α → α
  decEq : α → α → Bool
  decLt : α → α → Bool
  decLe : α → α → Bool

private def signedFixedWidthCases
    (family : SignedFixedWidthCaseFamily α) : Array Case :=
  let externalName (suffix : String) := Lean.Name.str family.typeName suffix
  let sourceNamespace := (``Source.addInt16).getPrefix
  let sourceName (stem : String) :=
    Lean.Name.str sourceNamespace (stem ++ family.sourceSuffix)
  let value := family.ofInt
  let magnitude : Nat := 2 ^ (family.width - 1)
  let minimum : Int := -(Int.ofNat magnitude)
  let maximum : Int := Int.ofNat (magnitude - 1)
  let nearMinimum := minimum + 1
  let tags (category : String) (extra : Array String) : Array String :=
    #["stress", "scalar", family.typeId, "signed", category] ++
      extra ++ #[family.wasmLaneTag]
  #[
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-add-overflow" (sourceName "add") family.add
      (externalName "add") (value maximum) (value 1)
      (tags "arithmetic" #["addition", "overflow", "wraparound", "boundary"])
      s!"Wrap the signed {family.typeId} maximum plus one to its minimum",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-sub-underflow" (sourceName "sub") family.sub
      (externalName "sub") (value minimum) (value 1)
      (tags "arithmetic" #["subtraction", "underflow", "wraparound", "boundary"])
      s!"Wrap the signed {family.typeId} minimum minus one to its maximum",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-mul-overflow" (sourceName "mul") family.mul
      (externalName "mul") (value (Int.ofNat (2 ^ (family.width - 2)))) (value 2)
      (tags "arithmetic" #["multiplication", "overflow", "wraparound", "boundary"])
      s!"Wrap the exact high multiplication bit into the {family.typeId} sign bit",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-div-negative-truncates" (sourceName "div") family.div
      (externalName "div") (value (-7)) (value 3)
      (tags "arithmetic" #["division", "negative", "truncate-zero", "boundary"])
      s!"Truncate signed {family.typeId} division toward zero",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-div-min-neg-one" (sourceName "div") family.div
      (externalName "div") (value minimum) (value (-1))
      (tags "arithmetic"
        #["division", "overflow", "wraparound", "minimum", "boundary"])
      s!"Wrap the unique overflowing {family.typeId} quotient min / -1 back to min",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-div-zero" (sourceName "div") family.div
      (externalName "div") (value (-7)) (value 0)
      (tags "arithmetic" #["division", "negative", "zero-divisor", "boundary"])
      s!"Pin total signed {family.typeId} division by zero to zero",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-mod-negative-dividend" (sourceName "mod") family.modulo
      (externalName "mod") (value (-7)) (value 3)
      (tags "arithmetic"
        #["remainder", "negative-dividend", "truncate-zero", "boundary"])
      s!"Retain the dividend sign for signed {family.typeId} remainder",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-mod-negative-divisor" (sourceName "mod") family.modulo
      (externalName "mod") (value 7) (value (-3))
      (tags "arithmetic"
        #["remainder", "negative-divisor", "truncate-zero", "boundary"])
      s!"Keep a positive {family.typeId} remainder when only the divisor is negative",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-mod-zero" (sourceName "mod") family.modulo
      (externalName "mod") (value (-7)) (value 0)
      (tags "arithmetic" #["remainder", "negative", "zero-divisor", "boundary"])
      s!"Pin signed {family.typeId} remainder by zero to the dividend",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-land-mixed" (sourceName "land") family.land
      (externalName "land") (value (-16)) (value 60)
      (tags "bitwise" #["and", "mixed-bits", "twos-complement"])
      s!"Intersect negative and positive {family.typeId} bit groups",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-lor-mixed" (sourceName "lor") family.lor
      (externalName "lor") (value (-64)) (value 60)
      (tags "bitwise" #["or", "mixed-bits", "twos-complement"])
      s!"Union negative and positive {family.typeId} bit groups",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-xor-mixed" (sourceName "xor") family.xor
      (externalName "xor") (value (-16)) (value 60)
      (tags "bitwise" #["xor", "mixed-bits", "twos-complement"])
      s!"Exclusive-or negative and positive {family.typeId} bit groups",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-shift-left-negative-width" (sourceName "shiftLeft")
      family.shiftLeft (externalName "shiftLeft")
      (value nearMinimum) (value (-(Int.ofNat family.width)))
      (tags "bitwise"
        #["shift-left", "negative-count", "masked-count", "identity", "boundary"])
      s!"Reduce a negative-width {family.typeId} left-shift count to zero",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-shift-left-negative-one" (sourceName "shiftLeft")
      family.shiftLeft (externalName "shiftLeft")
      (value nearMinimum) (value (-1))
      (tags "bitwise"
        #["shift-left", "negative-count", "masked-count", "overflow", "boundary"])
      s!"Reduce a negative-one {family.typeId} left-shift count to width minus one",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-shift-left-width-plus-one" (sourceName "shiftLeft")
      family.shiftLeft (externalName "shiftLeft")
      (value nearMinimum) (value (Int.ofNat family.width + 1))
      (tags "bitwise"
        #["shift-left", "oversized-count", "masked-count", "overflow", "boundary"])
      s!"Reduce a width-plus-one {family.typeId} left-shift count to one",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-shift-right-negative-width" (sourceName "shiftRight")
      family.shiftRight (externalName "shiftRight")
      (value nearMinimum) (value (-(Int.ofNat family.width)))
      (tags "bitwise"
        #["shift-right", "negative-count", "masked-count", "arithmetic",
          "identity", "boundary"])
      s!"Reduce a negative-width {family.typeId} right-shift count to zero",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-shift-right-negative-one" (sourceName "shiftRight")
      family.shiftRight (externalName "shiftRight")
      (value nearMinimum) (value (-1))
      (tags "bitwise"
        #["shift-right", "negative-count", "masked-count", "arithmetic",
          "sign-extension", "boundary"])
      s!"Reduce a negative-one {family.typeId} arithmetic shift to width minus one",
    exactFixedWidthBinaryExternalCase family.codec
      s!"{family.typeId}-shift-right-width-plus-one" (sourceName "shiftRight")
      family.shiftRight (externalName "shiftRight")
      (value nearMinimum) (value (Int.ofNat family.width + 1))
      (tags "bitwise"
        #["shift-right", "oversized-count", "masked-count", "arithmetic",
          "sign-extension", "boundary"])
      s!"Reduce a width-plus-one {family.typeId} arithmetic shift to one",
    exactFixedWidthUnaryExternalCase family.codec
      s!"{family.typeId}-complement-zero" (sourceName "complement") family.complement
      (externalName "complement") (value 0)
      (tags "bitwise" #["complement", "twos-complement", "boundary"])
      s!"Complement {family.typeId} zero to negative one",
    exactFixedWidthUnaryExternalCase family.codec
      s!"{family.typeId}-neg-min" (sourceName "neg") family.neg
      (externalName "neg") (value minimum)
      (tags "arithmetic"
        #["negation", "minimum", "overflow", "wraparound", "boundary"])
      s!"Wrap negation of the signed {family.typeId} minimum back to itself",
    exactFixedWidthUnaryExternalCase family.codec
      s!"{family.typeId}-abs-negative" (sourceName "abs") family.abs
      (externalName "abs") (value (-7))
      (tags "arithmetic" #["absolute-value", "negative"])
      s!"Compute a representable positive {family.typeId} absolute value",
    exactFixedWidthUnaryExternalCase family.codec
      s!"{family.typeId}-abs-min" (sourceName "abs") family.abs
      (externalName "abs") (value minimum)
      (tags "arithmetic"
        #["absolute-value", "minimum", "overflow", "wraparound", "boundary"])
      s!"Wrap the unrepresentable {family.typeId} minimum absolute value",
    exactFixedWidthDecisionExternalCase family.codec
      s!"{family.typeId}-dec-eq-negative-true" (Lean.Name.str sourceNamespace
        s!"decide{family.sourceSuffix}Eq") family.decEq (externalName "decEq")
      (value (-1)) (value (-1))
      (tags "decision" #["equality", "negative", "true", "boundary"])
      s!"Decide equality of two negative-one {family.typeId} values",
    exactFixedWidthDecisionExternalCase family.codec
      s!"{family.typeId}-dec-eq-sign-false" (Lean.Name.str sourceNamespace
        s!"decide{family.sourceSuffix}Eq") family.decEq (externalName "decEq")
      (value (-1)) (value 1)
      (tags "decision" #["equality", "opposite-sign", "false", "boundary"])
      s!"Reject equality of opposite-sign {family.typeId} values",
    exactFixedWidthDecisionExternalCase family.codec
      s!"{family.typeId}-dec-lt-negative-zero-true" (Lean.Name.str sourceNamespace
        s!"decide{family.sourceSuffix}Lt") family.decLt (externalName "decLt")
      (value (-1)) (value 0)
      (tags "decision"
        #["ordering", "less-than", "opposite-sign", "true", "boundary"])
      s!"Order negative one before zero using signed {family.typeId} comparison",
    exactFixedWidthDecisionExternalCase family.codec
      s!"{family.typeId}-dec-lt-max-min-false" (Lean.Name.str sourceNamespace
        s!"decide{family.sourceSuffix}Lt") family.decLt (externalName "decLt")
      (value maximum) (value minimum)
      (tags "decision"
        #["ordering", "less-than", "opposite-sign", "false", "boundary"])
      s!"Reject unsigned-style ordering of {family.typeId} maximum before minimum",
    exactFixedWidthDecisionExternalCase family.codec
      s!"{family.typeId}-dec-le-min-min-true" (Lean.Name.str sourceNamespace
        s!"decide{family.sourceSuffix}Le") family.decLe (externalName "decLe")
      (value minimum) (value minimum)
      (tags "decision"
        #["ordering", "less-or-equal", "minimum", "equality", "true", "boundary"])
      s!"Accept non-strict signed {family.typeId} ordering at the minimum",
    exactFixedWidthDecisionExternalCase family.codec
      s!"{family.typeId}-dec-le-zero-negative-false" (Lean.Name.str sourceNamespace
        s!"decide{family.sourceSuffix}Le") family.decLe (externalName "decLe")
      (value 0) (value (-1))
      (tags "decision"
        #["ordering", "less-or-equal", "opposite-sign", "false", "boundary"])
      s!"Reject non-strict signed {family.typeId} ordering from zero to negative one",
    exactNatToFixedWidthExternalCase family.codec
      s!"nat-to-{family.typeId}-max-encoding" (sourceName "natTo") family.ofNat
      (externalName "ofNat") (2 ^ family.width - 1)
      (tags "conversion"
        #["nat", "maximum-encoding", "negative-result", "boundary"])
      s!"Wrap the all-one Nat encoding to negative-one {family.typeId}",
    exactNatToFixedWidthExternalCase family.codec
      s!"nat-to-{family.typeId}-modulus" (sourceName "natTo") family.ofNat
      (externalName "ofNat") (2 ^ family.width)
      (tags "conversion" #["nat", "modulus", "overflow", "wraparound", "boundary"])
      s!"Wrap the exact {family.typeId} modulus to zero",
    exactNatToFixedWidthExternalCase family.codec
      s!"nat-to-{family.typeId}-multi-limb" (sourceName "natTo") family.ofNat
      (externalName "ofNat") 340282366920938463463374607431768211473
      (tags "conversion" #["nat", "heap-input", "multi-limb", "wraparound"])
      s!"Reduce 2^128 + 17 modulo the {family.typeId} width",
    exactIntToFixedWidthExternalCase family.codec
      s!"int-to-{family.typeId}-positive-overflow" (sourceName "intTo") family.ofInt
      (externalName "ofInt") (maximum + 1)
      (tags "conversion"
        #["int", "positive", "overflow", "wraparound", "boundary"])
      s!"Wrap maximum plus one to the signed {family.typeId} minimum",
    exactIntToFixedWidthExternalCase family.codec
      s!"int-to-{family.typeId}-negative-underflow" (sourceName "intTo") family.ofInt
      (externalName "ofInt") (minimum - 1)
      (tags "conversion"
        #["int", "negative", "underflow", "wraparound", "boundary"])
      s!"Wrap minimum minus one to the signed {family.typeId} maximum",
    exactIntToFixedWidthExternalCase family.codec
      s!"int-to-{family.typeId}-multi-limb-positive" (sourceName "intTo") family.ofInt
      (externalName "ofInt") 340282366920938463463374607431768211473
      (tags "conversion"
        #["int", "positive", "heap-input", "multi-limb", "wraparound"])
      s!"Reduce positive 2^128 + 17 modulo the {family.typeId} width",
    exactIntToFixedWidthExternalCase family.codec
      s!"int-to-{family.typeId}-multi-limb-negative" (sourceName "intTo") family.ofInt
      (externalName "ofInt") (-340282366920938463463374607431768211473)
      (tags "conversion"
        #["int", "negative", "heap-input", "multi-limb", "wraparound"])
      s!"Reduce negative 2^128 + 17 modulo the {family.typeId} width",
    exactFixedWidthToIntExternalCase family.codec
      s!"{family.typeId}-to-int-min"
      (Lean.Name.str sourceNamespace s!"{family.typeId}ToInt")
      family.toInt (externalName "toInt") (value minimum)
      (tags "conversion" #["int", "negative-result", "minimum", "boundary"])
      s!"Sign-extend the signed {family.typeId} minimum to an exact Int",
    exactFixedWidthToIntExternalCase family.codec
      s!"{family.typeId}-to-int-max"
      (Lean.Name.str sourceNamespace s!"{family.typeId}ToInt")
      family.toInt (externalName "toInt") (value maximum)
      (tags "conversion" #["int", "positive-result", "maximum", "boundary"])
      s!"Sign-extend the signed {family.typeId} maximum to an exact Int"
  ]

private def int16CaseFamily : SignedFixedWidthCaseFamily Int16 where
  typeName := ``Int16
  typeId := "int16"
  sourceSuffix := "Int16"
  width := 16
  wasmLaneTag := "i32"
  codec := int16CaseCodec
  ofNat := Source.natToInt16
  ofInt := Source.intToInt16
  toInt := Source.int16ToInt
  add := Source.addInt16
  sub := Source.subInt16
  mul := Source.mulInt16
  div := Source.divInt16
  modulo := Source.modInt16
  land := Source.landInt16
  lor := Source.lorInt16
  xor := Source.xorInt16
  shiftLeft := Source.shiftLeftInt16
  shiftRight := Source.shiftRightInt16
  complement := Source.complementInt16
  neg := Source.negInt16
  abs := Source.absInt16
  decEq := Source.decideInt16Eq
  decLt := Source.decideInt16Lt
  decLe := Source.decideInt16Le

private def int32CaseFamily : SignedFixedWidthCaseFamily Int32 where
  typeName := ``Int32
  typeId := "int32"
  sourceSuffix := "Int32"
  width := 32
  wasmLaneTag := "i32"
  codec := int32CaseCodec
  ofNat := Source.natToInt32
  ofInt := Source.intToInt32
  toInt := Source.int32ToInt
  add := Source.addInt32
  sub := Source.subInt32
  mul := Source.mulInt32
  div := Source.divInt32
  modulo := Source.modInt32
  land := Source.landInt32
  lor := Source.lorInt32
  xor := Source.xorInt32
  shiftLeft := Source.shiftLeftInt32
  shiftRight := Source.shiftRightInt32
  complement := Source.complementInt32
  neg := Source.negInt32
  abs := Source.absInt32
  decEq := Source.decideInt32Eq
  decLt := Source.decideInt32Lt
  decLe := Source.decideInt32Le

private def int64CaseFamily : SignedFixedWidthCaseFamily Int64 where
  typeName := ``Int64
  typeId := "int64"
  sourceSuffix := "Int64"
  width := 64
  wasmLaneTag := "i64"
  codec := int64CaseCodec
  ofNat := Source.natToInt64
  ofInt := Source.intToInt64
  toInt := Source.int64ToInt
  add := Source.addInt64
  sub := Source.subInt64
  mul := Source.mulInt64
  div := Source.divInt64
  modulo := Source.modInt64
  land := Source.landInt64
  lor := Source.lorInt64
  xor := Source.xorInt64
  shiftLeft := Source.shiftLeftInt64
  shiftRight := Source.shiftRightInt64
  complement := Source.complementInt64
  neg := Source.negInt64
  abs := Source.absInt64
  decEq := Source.decideInt64Eq
  decLt := Source.decideInt64Lt
  decLe := Source.decideInt64Le

private def isizeCaseFamily : SignedFixedWidthCaseFamily ISize where
  typeName := ``ISize
  typeId := "isize"
  sourceSuffix := "ISize"
  width := System.Platform.numBits
  wasmLaneTag := "i64"
  codec := isizeCaseCodec
  ofNat := Source.natToISize
  ofInt := Source.intToISize
  toInt := Source.isizeToInt
  add := Source.addISize
  sub := Source.subISize
  mul := Source.mulISize
  div := Source.divISize
  modulo := Source.modISize
  land := Source.landISize
  lor := Source.lorISize
  xor := Source.xorISize
  shiftLeft := Source.shiftLeftISize
  shiftRight := Source.shiftRightISize
  complement := Source.complementISize
  neg := Source.negISize
  abs := Source.absISize
  decEq := Source.decideISizeEq
  decLt := Source.decideISizeLt
  decLe := Source.decideISizeLe

def signedCrossConversionCases : Array Case := #[
  exactFixedWidthConversionExternalCase int8CaseCodec int16CaseCodec
    "int8-to-int16-sign-extend" ``Source.int8ToInt16 Source.int8ToInt16
    ``Int8.toInt16 (int8Value (-128))
    #["stress", "scalar", "int8", "int16", "signed", "conversion",
      "sign-extension", "widening", "boundary", "i32"]
    "Sign-extend the Int8 minimum through the lossless Int8-to-Int16 conversion",
  exactFixedWidthConversionExternalCase int16CaseCodec int8CaseCodec
    "int16-to-int8-truncate" ``Source.int16ToInt8 Source.int16ToInt8
    ``Int16.toInt8 (Int16.ofInt (-129))
    #["stress", "scalar", "int8", "int16", "signed", "conversion",
      "truncation", "narrowing", "underflow", "boundary", "i32"]
    "Truncate Int16 negative 129 to the signed Int8 maximum bit pattern",
  exactFixedWidthConversionExternalCase int8CaseCodec int32CaseCodec
    "int8-to-int32-sign-extend" ``Source.int8ToInt32 Source.int8ToInt32
    ``Int8.toInt32 (int8Value (-128))
    #["stress", "scalar", "int8", "int32", "signed", "conversion",
      "sign-extension", "widening", "boundary", "i32"]
    "Sign-extend the Int8 minimum through the lossless Int8-to-Int32 conversion",
  exactFixedWidthConversionExternalCase int16CaseCodec int32CaseCodec
    "int16-to-int32-sign-extend" ``Source.int16ToInt32 Source.int16ToInt32
    ``Int16.toInt32 (Int16.ofInt (-32768))
    #["stress", "scalar", "int16", "int32", "signed", "conversion",
      "sign-extension", "widening", "boundary", "i32"]
    "Sign-extend the Int16 minimum through the lossless Int16-to-Int32 conversion",
  exactFixedWidthConversionExternalCase int32CaseCodec int8CaseCodec
    "int32-to-int8-truncate" ``Source.int32ToInt8 Source.int32ToInt8
    ``Int32.toInt8 (Int32.ofInt (-129))
    #["stress", "scalar", "int8", "int32", "signed", "conversion",
      "truncation", "narrowing", "underflow", "boundary", "i32"]
    "Truncate Int32 negative 129 to the signed Int8 maximum bit pattern",
  exactFixedWidthConversionExternalCase int32CaseCodec int16CaseCodec
    "int32-to-int16-truncate" ``Source.int32ToInt16 Source.int32ToInt16
    ``Int32.toInt16 (Int32.ofInt (-32769))
    #["stress", "scalar", "int16", "int32", "signed", "conversion",
      "truncation", "narrowing", "underflow", "boundary", "i32"]
    "Truncate Int32 negative 32769 to the signed Int16 maximum bit pattern",
  exactFixedWidthConversionExternalCase int8CaseCodec int64CaseCodec
    "int8-to-int64-sign-extend" ``Source.int8ToInt64 Source.int8ToInt64
    ``Int8.toInt64 (int8Value (-128))
    #["stress", "scalar", "int8", "int64", "signed", "conversion",
      "sign-extension", "widening", "boundary", "i64"]
    "Sign-extend the Int8 minimum through the lossless Int8-to-Int64 conversion",
  exactFixedWidthConversionExternalCase int16CaseCodec int64CaseCodec
    "int16-to-int64-sign-extend" ``Source.int16ToInt64 Source.int16ToInt64
    ``Int16.toInt64 (Int16.ofInt (-32768))
    #["stress", "scalar", "int16", "int64", "signed", "conversion",
      "sign-extension", "widening", "boundary", "i64"]
    "Sign-extend the Int16 minimum through the lossless Int16-to-Int64 conversion",
  exactFixedWidthConversionExternalCase int32CaseCodec int64CaseCodec
    "int32-to-int64-sign-extend" ``Source.int32ToInt64 Source.int32ToInt64
    ``Int32.toInt64 (Int32.ofInt (-2147483648))
    #["stress", "scalar", "int32", "int64", "signed", "conversion",
      "sign-extension", "widening", "boundary", "i64"]
    "Sign-extend the Int32 minimum through the lossless Int32-to-Int64 conversion",
  exactFixedWidthConversionExternalCase int64CaseCodec int8CaseCodec
    "int64-to-int8-truncate" ``Source.int64ToInt8 Source.int64ToInt8
    ``Int64.toInt8 (Int64.ofInt (-129))
    #["stress", "scalar", "int8", "int64", "signed", "conversion",
      "truncation", "narrowing", "underflow", "boundary", "i64"]
    "Truncate Int64 negative 129 to the signed Int8 maximum bit pattern",
  exactFixedWidthConversionExternalCase int64CaseCodec int16CaseCodec
    "int64-to-int16-truncate" ``Source.int64ToInt16 Source.int64ToInt16
    ``Int64.toInt16 (Int64.ofInt (-32769))
    #["stress", "scalar", "int16", "int64", "signed", "conversion",
      "truncation", "narrowing", "underflow", "boundary", "i64"]
    "Truncate Int64 negative 32769 to the signed Int16 maximum bit pattern",
  exactFixedWidthConversionExternalCase int64CaseCodec int32CaseCodec
    "int64-to-int32-truncate" ``Source.int64ToInt32 Source.int64ToInt32
    ``Int64.toInt32 (Int64.ofInt (-2147483649))
    #["stress", "scalar", "int32", "int64", "signed", "conversion",
      "truncation", "narrowing", "underflow", "boundary", "i64"]
    "Truncate Int64 negative 2147483649 to the signed Int32 maximum bit pattern",
  exactFixedWidthConversionExternalCase int8CaseCodec isizeCaseCodec
    "int8-to-isize-sign-extend" ``Source.int8ToISize Source.int8ToISize
    ``Int8.toISize (int8Value (-128))
    #["stress", "scalar", "int8", "isize", "signed", "conversion",
      "sign-extension", "widening", "boundary", "i64"]
    "Sign-extend the Int8 minimum through the lossless Int8-to-ISize conversion",
  exactFixedWidthConversionExternalCase int16CaseCodec isizeCaseCodec
    "int16-to-isize-sign-extend" ``Source.int16ToISize Source.int16ToISize
    ``Int16.toISize (Int16.ofInt (-32768))
    #["stress", "scalar", "int16", "isize", "signed", "conversion",
      "sign-extension", "widening", "boundary", "i64"]
    "Sign-extend the Int16 minimum through the lossless Int16-to-ISize conversion",
  exactFixedWidthConversionExternalCase int32CaseCodec isizeCaseCodec
    "int32-to-isize-sign-extend" ``Source.int32ToISize Source.int32ToISize
    ``Int32.toISize (Int32.ofInt (-2147483648))
    #["stress", "scalar", "int32", "isize", "signed", "conversion",
      "sign-extension", "widening", "boundary", "i64"]
    "Sign-extend the Int32 minimum through the lossless Int32-to-ISize conversion",
  exactFixedWidthConversionExternalCase int64CaseCodec isizeCaseCodec
    "int64-to-isize-same-width" ``Source.int64ToISize Source.int64ToISize
    ``Int64.toISize (Int64.ofInt (-9223372036854775808))
    #["stress", "scalar", "int64", "isize", "signed", "conversion",
      "same-width", "bit-pattern", "minimum", "boundary", "i64"]
    "Preserve the signed minimum bit pattern across Int64-to-ISize conversion",
  exactFixedWidthConversionExternalCase isizeCaseCodec int8CaseCodec
    "isize-to-int8-truncate" ``Source.isizeToInt8 Source.isizeToInt8
    ``ISize.toInt8 (ISize.ofInt (-129))
    #["stress", "scalar", "int8", "isize", "signed", "conversion",
      "truncation", "narrowing", "underflow", "boundary", "i64"]
    "Truncate ISize negative 129 to the signed Int8 maximum bit pattern",
  exactFixedWidthConversionExternalCase isizeCaseCodec int16CaseCodec
    "isize-to-int16-truncate" ``Source.isizeToInt16 Source.isizeToInt16
    ``ISize.toInt16 (ISize.ofInt (-32769))
    #["stress", "scalar", "int16", "isize", "signed", "conversion",
      "truncation", "narrowing", "underflow", "boundary", "i64"]
    "Truncate ISize negative 32769 to the signed Int16 maximum bit pattern",
  exactFixedWidthConversionExternalCase isizeCaseCodec int32CaseCodec
    "isize-to-int32-truncate" ``Source.isizeToInt32 Source.isizeToInt32
    ``ISize.toInt32 (ISize.ofInt (-2147483649))
    #["stress", "scalar", "int32", "isize", "signed", "conversion",
      "truncation", "narrowing", "underflow", "boundary", "i64"]
    "Truncate ISize negative 2147483649 to the signed Int32 maximum bit pattern",
  exactFixedWidthConversionExternalCase isizeCaseCodec int64CaseCodec
    "isize-to-int64-same-width" ``Source.isizeToInt64 Source.isizeToInt64
    ``ISize.toInt64 (ISize.ofInt (-9223372036854775808))
    #["stress", "scalar", "int64", "isize", "signed", "conversion",
      "same-width", "bit-pattern", "minimum", "boundary", "i64"]
    "Preserve the signed minimum bit pattern across ISize-to-Int64 conversion"
]

def int16Cases : Array Case :=
  signedFixedWidthCases int16CaseFamily

def int32Cases : Array Case :=
  signedFixedWidthCases int32CaseFamily

def int64Cases : Array Case :=
  signedFixedWidthCases int64CaseFamily

def isizeCases : Array Case :=
  signedFixedWidthCases isizeCaseFamily

def signedEntryCases : Array Case :=
  signedFixedWidthEntryCases int8CaseCodec "int8" "i32"
      ``Source.capturedInt8Partial Source.capturedInt8Partial Int8.ofInt (-128) 127 #[] ++
    signedFixedWidthEntryCases int16CaseCodec "int16" "i32"
      ``Source.capturedInt16Partial Source.capturedInt16Partial Int16.ofInt (-32768) 32767 #[] ++
    signedFixedWidthEntryCases int32CaseCodec "int32" "i32"
      ``Source.capturedInt32Partial Source.capturedInt32Partial Int32.ofInt
      (-2147483648) 2147483647 #[] ++
    signedFixedWidthEntryCases int64CaseCodec "int64" "i64"
      ``Source.capturedInt64Partial Source.capturedInt64Partial Int64.ofInt
      (-9223372036854775808) 9223372036854775807 #[] ++
    signedFixedWidthEntryCases isizeCaseCodec "isize" "i64"
      ``Source.capturedISizePartial Source.capturedISizePartial ISize.ofInt
      (-9223372036854775808) 9223372036854775807 #["semantic-lean64"]

def signedResultCases : Array Case :=
  signedFixedWidthResultCases int8CaseCodec "int8" "i32"
      ``Source.resultInt8Minimum ``Source.resultInt8NegativeOne
      ``Source.resultInt8Zero ``Source.resultInt8Maximum
      Int8.ofInt (-128) 127 #[] ++
    signedFixedWidthResultCases int16CaseCodec "int16" "i32"
      ``Source.resultInt16Minimum ``Source.resultInt16NegativeOne
      ``Source.resultInt16Zero ``Source.resultInt16Maximum
      Int16.ofInt (-32768) 32767 #[] ++
    signedFixedWidthResultCases int32CaseCodec "int32" "i32"
      ``Source.resultInt32Minimum ``Source.resultInt32NegativeOne
      ``Source.resultInt32Zero ``Source.resultInt32Maximum
      Int32.ofInt (-2147483648) 2147483647 #[] ++
    signedFixedWidthResultCases int64CaseCodec "int64" "i64"
      ``Source.resultInt64Minimum ``Source.resultInt64NegativeOne
      ``Source.resultInt64Zero ``Source.resultInt64Maximum
      Int64.ofInt (-9223372036854775808) 9223372036854775807 #[] ++
    signedFixedWidthResultCases isizeCaseCodec "isize" "i64"
      ``Source.resultISizeMinimum ``Source.resultISizeNegativeOne
      ``Source.resultISizeZero ``Source.resultISizeMaximum
      ISize.ofInt (-9223372036854775808) 9223372036854775807 #["semantic-lean64"]

end Fir.Validation.Corpus
