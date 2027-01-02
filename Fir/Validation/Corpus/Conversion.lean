module

public import Fir.Validation.Corpus.Basic

/-! Validation cases: `conversionCases`, in corpus order. -/

public section

namespace Fir.Validation.Corpus

def conversionCases : Array Case := #[
  exactFixedWidthConversionExternalCase uint8CaseCodec uint16CaseCodec
    "uint8-to-uint16" ``Source.uint8ToUInt16 Source.uint8ToUInt16
    ``UInt8.toUInt16 255
    #["stress", "scalar", "uint8", "uint16", "external", "conversion",
      "cross-width", "widening", "i32"]
    "Zero-extend the maximum UInt8 to UInt16 without sign extension",
  exactFixedWidthConversionExternalCase uint8CaseCodec uint32CaseCodec
    "uint8-to-uint32" ``Source.uint8ToUInt32 Source.uint8ToUInt32
    ``UInt8.toUInt32 255
    #["stress", "scalar", "uint8", "uint32", "external", "conversion",
      "cross-width", "widening", "i32"]
    "Zero-extend the maximum UInt8 to UInt32 without sign extension",
  exactFixedWidthConversionExternalCase uint8CaseCodec uint64CaseCodec
    "uint8-to-uint64" ``Source.uint8ToUInt64 Source.uint8ToUInt64
    ``UInt8.toUInt64 255
    #["stress", "scalar", "uint8", "uint64", "external", "conversion",
      "cross-width", "widening", "i32-to-i64"]
    "Zero-extend the maximum UInt8 across the i32-to-i64 boundary",
  exactFixedWidthConversionExternalCase uint8CaseCodec usizeCaseCodec
    "uint8-to-usize" ``Source.uint8ToUSize Source.uint8ToUSize
    ``UInt8.toUSize 255
    #["stress", "uint8", "usize", "usize-external", "external", "conversion",
      "cross-width", "widening", "i32-to-i64", "semantic-lean64"]
    "Zero-extend the maximum UInt8 to semantic Lean64 USize",
  exactFixedWidthConversionExternalCase uint16CaseCodec uint8CaseCodec
    "uint16-to-uint8" ``Source.uint16ToUInt8 Source.uint16ToUInt8
    ``UInt16.toUInt8 273
    #["stress", "scalar", "uint16", "uint8", "external", "conversion",
      "cross-width", "narrowing", "modulo", "i32"]
    "Reduce 2^8 + 17 modulo 2^8 while narrowing UInt16 to UInt8",
  exactFixedWidthConversionExternalCase uint16CaseCodec uint32CaseCodec
    "uint16-to-uint32" ``Source.uint16ToUInt32 Source.uint16ToUInt32
    ``UInt16.toUInt32 65535
    #["stress", "scalar", "uint16", "uint32", "external", "conversion",
      "cross-width", "widening", "i32"]
    "Zero-extend the maximum UInt16 to UInt32 without sign extension",
  exactFixedWidthConversionExternalCase uint16CaseCodec uint64CaseCodec
    "uint16-to-uint64" ``Source.uint16ToUInt64 Source.uint16ToUInt64
    ``UInt16.toUInt64 65535
    #["stress", "scalar", "uint16", "uint64", "external", "conversion",
      "cross-width", "widening", "i32-to-i64"]
    "Zero-extend the maximum UInt16 across the i32-to-i64 boundary",
  exactFixedWidthConversionExternalCase uint16CaseCodec usizeCaseCodec
    "uint16-to-usize" ``Source.uint16ToUSize Source.uint16ToUSize
    ``UInt16.toUSize 65535
    #["stress", "uint16", "usize", "usize-external", "external", "conversion",
      "cross-width", "widening", "i32-to-i64", "semantic-lean64"]
    "Zero-extend the maximum UInt16 to semantic Lean64 USize",
  exactFixedWidthConversionExternalCase uint32CaseCodec uint8CaseCodec
    "uint32-to-uint8" ``Source.uint32ToUInt8 Source.uint32ToUInt8
    ``UInt32.toUInt8 273
    #["stress", "scalar", "uint32", "uint8", "external", "conversion",
      "cross-width", "narrowing", "modulo", "i32"]
    "Reduce 2^8 + 17 modulo 2^8 while narrowing UInt32 to UInt8",
  exactFixedWidthConversionExternalCase uint32CaseCodec uint16CaseCodec
    "uint32-to-uint16" ``Source.uint32ToUInt16 Source.uint32ToUInt16
    ``UInt32.toUInt16 65553
    #["stress", "scalar", "uint32", "uint16", "external", "conversion",
      "cross-width", "narrowing", "modulo", "i32"]
    "Reduce 2^16 + 17 modulo 2^16 while narrowing UInt32 to UInt16",
  exactFixedWidthConversionExternalCase uint32CaseCodec uint64CaseCodec
    "uint32-to-uint64" ``Source.uint32ToUInt64 Source.uint32ToUInt64
    ``UInt32.toUInt64 4294967295
    #["stress", "scalar", "uint32", "uint64", "external", "conversion",
      "cross-width", "widening", "i32-to-i64"]
    "Zero-extend the maximum UInt32 across the i32-to-i64 boundary",
  exactFixedWidthConversionExternalCase uint32CaseCodec usizeCaseCodec
    "uint32-to-usize" ``Source.uint32ToUSize Source.uint32ToUSize
    ``UInt32.toUSize 4294967295
    #["stress", "uint32", "usize", "usize-external", "external", "conversion",
      "cross-width", "widening", "i32-to-i64", "semantic-lean64"]
    "Zero-extend the maximum UInt32 to semantic Lean64 USize",
  exactFixedWidthConversionExternalCase uint64CaseCodec uint8CaseCodec
    "uint64-to-uint8" ``Source.uint64ToUInt8 Source.uint64ToUInt8
    ``UInt64.toUInt8 273
    #["stress", "scalar", "uint64", "uint8", "external", "conversion",
      "cross-width", "narrowing", "modulo", "i64-to-i32"]
    "Reduce 2^8 + 17 modulo 2^8 while narrowing UInt64 to UInt8",
  exactFixedWidthConversionExternalCase uint64CaseCodec uint16CaseCodec
    "uint64-to-uint16" ``Source.uint64ToUInt16 Source.uint64ToUInt16
    ``UInt64.toUInt16 65553
    #["stress", "scalar", "uint64", "uint16", "external", "conversion",
      "cross-width", "narrowing", "modulo", "i64-to-i32"]
    "Reduce 2^16 + 17 modulo 2^16 while narrowing UInt64 to UInt16",
  exactFixedWidthConversionExternalCase uint64CaseCodec uint32CaseCodec
    "uint64-to-uint32" ``Source.uint64ToUInt32 Source.uint64ToUInt32
    ``UInt64.toUInt32 4294967313
    #["stress", "scalar", "uint64", "uint32", "external", "conversion",
      "cross-width", "narrowing", "modulo", "i64-to-i32"]
    "Reduce 2^32 + 17 modulo 2^32 while narrowing UInt64 to UInt32",
  exactFixedWidthConversionExternalCase uint64CaseCodec usizeCaseCodec
    "uint64-to-usize" ``Source.uint64ToUSize Source.uint64ToUSize
    ``UInt64.toUSize 0x8000000000000011
    #["stress", "uint64", "usize", "usize-external", "external", "conversion",
      "cross-width", "same-width", "high-bit", "i64", "semantic-lean64"]
    "Preserve a high-bit UInt64 exactly when converting to semantic Lean64 USize",
  exactFixedWidthConversionExternalCase usizeCaseCodec uint8CaseCodec
    "usize-to-uint8" ``Source.usizeToUInt8 Source.usizeToUInt8
    ``USize.toUInt8 273
    #["stress", "usize", "usize-external", "uint8", "external", "conversion",
      "cross-width", "narrowing", "modulo", "i64-to-i32", "semantic-lean64"]
    "Reduce 2^8 + 17 modulo 2^8 while narrowing USize to UInt8",
  exactFixedWidthConversionExternalCase usizeCaseCodec uint16CaseCodec
    "usize-to-uint16" ``Source.usizeToUInt16 Source.usizeToUInt16
    ``USize.toUInt16 65553
    #["stress", "usize", "usize-external", "uint16", "external", "conversion",
      "cross-width", "narrowing", "modulo", "i64-to-i32", "semantic-lean64"]
    "Reduce 2^16 + 17 modulo 2^16 while narrowing USize to UInt16",
  exactFixedWidthConversionExternalCase usizeCaseCodec uint32CaseCodec
    "usize-to-uint32" ``Source.usizeToUInt32 Source.usizeToUInt32
    ``USize.toUInt32 4294967313
    #["stress", "usize", "usize-external", "uint32", "external", "conversion",
      "cross-width", "narrowing", "modulo", "i64-to-i32", "semantic-lean64"]
    "Reduce 2^32 + 17 modulo 2^32 while narrowing USize to UInt32",
  exactFixedWidthConversionExternalCase usizeCaseCodec uint64CaseCodec
    "usize-to-uint64" ``Source.usizeToUInt64 Source.usizeToUInt64
    ``USize.toUInt64 0x8000000000000011
    #["stress", "usize", "usize-external", "uint64", "external", "conversion",
      "cross-width", "same-width", "high-bit", "i64", "semantic-lean64"]
    "Preserve a high-bit semantic Lean64 USize exactly when converting to UInt64",
  exactNatToUInt8ExternalCase
    "nat-to-uint8-max" ``Source.natToUInt8 Source.natToUInt8
    ``UInt8.ofNat 255
    #["stress", "scalar", "uint8", "external", "conversion", "nat",
      "small-word-nat-conversion", "to-fixed-width", "immediate-input",
      "boundary", "maximum", "i32"]
    "Convert the maximum in-range Nat to the maximum UInt8",
  exactNatToUInt8ExternalCase
    "nat-to-uint8-modulus" ``Source.natToUInt8 Source.natToUInt8
    ``UInt8.ofNat 256
    #["stress", "scalar", "uint8", "external", "conversion", "nat",
      "small-word-nat-conversion", "to-fixed-width", "immediate-input",
      "boundary", "overflow", "wraparound", "i32"]
    "Wrap the first out-of-range Nat at exactly 2^8 to UInt8 zero",
  exactNatToUInt8ExternalCase
    "nat-to-uint8-multi-limb" ``Source.natToUInt8 Source.natToUInt8
    ``UInt8.ofNat 340282366920938463463374607431768211473
    #["stress", "scalar", "uint8", "external", "conversion", "nat",
      "small-word-nat-conversion", "to-fixed-width", "heap-input",
      "multi-limb", "wraparound", "i32"]
    "Reduce 2^128 + 17 modulo 2^8 while converting a multi-limb Nat to UInt8",
  exactUInt8ToNatExternalCase
    "uint8-to-nat-zero" ``Source.uint8ToNat Source.uint8ToNat
    ``UInt8.toNat 0
    #["stress", "scalar", "uint8", "external", "conversion", "nat",
      "small-word-nat-conversion", "from-fixed-width", "immediate-result",
      "boundary", "i32"]
    "Convert UInt8 zero to a tagged Nat",
  exactUInt8ToNatExternalCase
    "uint8-to-nat-max" ``Source.uint8ToNat Source.uint8ToNat
    ``UInt8.toNat 255
    #["stress", "scalar", "uint8", "external", "conversion", "nat",
      "small-word-nat-conversion", "from-fixed-width", "immediate-result",
      "boundary", "maximum", "i32"]
    "Convert the maximum UInt8 exactly to a tagged Nat",
  exactNatToUInt16ExternalCase
    "nat-to-uint16-max" ``Source.natToUInt16 Source.natToUInt16
    ``UInt16.ofNat 65535
    #["stress", "scalar", "uint16", "external", "conversion", "nat",
      "small-word-nat-conversion", "to-fixed-width", "immediate-input",
      "boundary", "maximum", "i32"]
    "Convert the maximum in-range Nat to the maximum UInt16",
  exactNatToUInt16ExternalCase
    "nat-to-uint16-modulus" ``Source.natToUInt16 Source.natToUInt16
    ``UInt16.ofNat 65536
    #["stress", "scalar", "uint16", "external", "conversion", "nat",
      "small-word-nat-conversion", "to-fixed-width", "immediate-input",
      "boundary", "overflow", "wraparound", "i32"]
    "Wrap the first out-of-range Nat at exactly 2^16 to UInt16 zero",
  exactNatToUInt16ExternalCase
    "nat-to-uint16-multi-limb" ``Source.natToUInt16 Source.natToUInt16
    ``UInt16.ofNat 340282366920938463463374607431768211473
    #["stress", "scalar", "uint16", "external", "conversion", "nat",
      "small-word-nat-conversion", "to-fixed-width", "heap-input",
      "multi-limb", "wraparound", "i32"]
    "Reduce 2^128 + 17 modulo 2^16 while converting a multi-limb Nat to UInt16",
  exactUInt16ToNatExternalCase
    "uint16-to-nat-zero" ``Source.uint16ToNat Source.uint16ToNat
    ``UInt16.toNat 0
    #["stress", "scalar", "uint16", "external", "conversion", "nat",
      "small-word-nat-conversion", "from-fixed-width", "immediate-result",
      "boundary", "i32"]
    "Convert UInt16 zero to a tagged Nat",
  exactUInt16ToNatExternalCase
    "uint16-to-nat-max" ``Source.uint16ToNat Source.uint16ToNat
    ``UInt16.toNat 65535
    #["stress", "scalar", "uint16", "external", "conversion", "nat",
      "small-word-nat-conversion", "from-fixed-width", "immediate-result",
      "boundary", "maximum", "i32"]
    "Convert the maximum UInt16 exactly to a tagged Nat",
  exactNatToUInt32ExternalCase
    "nat-to-uint32-max" ``Source.natToUInt32 Source.natToUInt32
    ``UInt32.ofNat 4294967295
    #["stress", "scalar", "uint32", "external", "conversion", "nat",
      "small-word-nat-conversion", "to-fixed-width", "immediate-input",
      "boundary", "maximum", "i32"]
    "Convert the maximum in-range Nat to the maximum UInt32",
  exactNatToUInt32ExternalCase
    "nat-to-uint32-modulus" ``Source.natToUInt32 Source.natToUInt32
    ``UInt32.ofNat 4294967296
    #["stress", "scalar", "uint32", "external", "conversion", "nat",
      "small-word-nat-conversion", "to-fixed-width", "immediate-input",
      "boundary", "overflow", "wraparound", "i32"]
    "Wrap the first out-of-range Nat at exactly 2^32 to UInt32 zero",
  exactNatToUInt32ExternalCase
    "nat-to-uint32-multi-limb" ``Source.natToUInt32 Source.natToUInt32
    ``UInt32.ofNat 340282366920938463463374607431768211473
    #["stress", "scalar", "uint32", "external", "conversion", "nat",
      "small-word-nat-conversion", "to-fixed-width", "heap-input",
      "multi-limb", "wraparound", "i32"]
    "Reduce 2^128 + 17 modulo 2^32 while converting a multi-limb Nat to UInt32",
  exactUInt32ToNatExternalCase
    "uint32-to-nat-zero" ``Source.uint32ToNat Source.uint32ToNat
    ``UInt32.toNat 0
    #["stress", "scalar", "uint32", "external", "conversion", "nat",
      "small-word-nat-conversion", "from-fixed-width", "immediate-result",
      "boundary", "i32"]
    "Convert UInt32 zero to a tagged Nat",
  exactUInt32ToNatExternalCase
    "uint32-to-nat-max" ``Source.uint32ToNat Source.uint32ToNat
    ``UInt32.toNat 4294967295
    #["stress", "scalar", "uint32", "external", "conversion", "nat",
      "small-word-nat-conversion", "from-fixed-width", "immediate-result",
      "boundary", "maximum", "i32"]
    "Convert the maximum UInt32 exactly to a tagged Nat",
  exactNatToUInt64ExternalCase
    "nat-to-uint64-small" ``Source.natToUInt64 Source.natToUInt64
    ``UInt64.ofNat 17
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "to-fixed-width", "immediate-input", "i64"]
    "Convert a small tagged Nat to an exact UInt64 scalar",
  exactNatToUInt64ExternalCase
    "nat-to-uint64-immediate-max" ``Source.natToUInt64 Source.natToUInt64
    ``UInt64.ofNat 9223372036854775807
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "to-fixed-width", "immediate-input", "boundary", "i64"]
    "Convert the maximum tagged Nat to UInt64 without losing its high payload bits",
  exactNatToUInt64ExternalCase
    "nat-to-uint64-first-heap" ``Source.natToUInt64 Source.natToUInt64
    ``UInt64.ofNat 9223372036854775808
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "to-fixed-width", "heap-input", "boundary", "i64"]
    "Convert the first heap Nat to the UInt64 value at bit 63",
  exactNatToUInt64ExternalCase
    "nat-to-uint64-max" ``Source.natToUInt64 Source.natToUInt64
    ``UInt64.ofNat 18446744073709551615
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "to-fixed-width", "heap-input", "boundary", "maximum", "i64"]
    "Convert the maximum in-range 64-bit Nat to the maximum UInt64",
  exactNatToUInt64ExternalCase
    "nat-to-uint64-modulus" ``Source.natToUInt64 Source.natToUInt64
    ``UInt64.ofNat 18446744073709551616
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "to-fixed-width", "heap-input", "boundary", "overflow", "wraparound", "i64"]
    "Wrap the first out-of-range Nat at exactly 2^64 to UInt64 zero",
  exactNatToUInt64ExternalCase
    "nat-to-uint64-multi-limb" ``Source.natToUInt64 Source.natToUInt64
    ``UInt64.ofNat 340282366920938463463374607431768211473
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "to-fixed-width", "heap-input", "multi-limb", "wraparound", "i64"]
    "Reduce 2^128 + 17 modulo 2^64 while converting a multi-limb Nat to UInt64",
  exactUInt64ToNatExternalCase
    "uint64-to-nat-zero" ``Source.uint64ToNat Source.uint64ToNat
    ``UInt64.toNat 0
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "from-fixed-width", "immediate-result", "boundary", "i64"]
    "Convert UInt64 zero to a tagged Nat",
  exactUInt64ToNatExternalCase
    "uint64-to-nat-immediate-max" ``Source.uint64ToNat Source.uint64ToNat
    ``UInt64.toNat 0x7fffffffffffffff
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "from-fixed-width", "immediate-result", "boundary", "i64"]
    "Convert bit-63-minus-one UInt64 to the maximum tagged Nat",
  exactUInt64ToNatExternalCase
    "uint64-to-nat-first-heap" ``Source.uint64ToNat Source.uint64ToNat
    ``UInt64.toNat 0x8000000000000000
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "from-fixed-width", "heap-result", "allocation", "boundary", "i64"]
    "Allocate the first heap Nat while converting the UInt64 bit-63 boundary",
  exactUInt64ToNatExternalCase
    "uint64-to-nat-max" ``Source.uint64ToNat Source.uint64ToNat
    ``UInt64.toNat 0xffffffffffffffff
    #["stress", "scalar", "uint64", "external", "conversion", "nat",
      "from-fixed-width", "heap-result", "allocation", "boundary", "maximum", "i64"]
    "Allocate an exact heap Nat for the maximum UInt64",
  exactNatToUSizeExternalCase
    "nat-to-usize-small" ``Source.natToUSize Source.natToUSize
    ``USize.ofNat 17
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "to-fixed-width", "immediate-input", "i64", "semantic-lean64"]
    "Convert a small tagged Nat to an exact semantic Lean64 USize",
  exactNatToUSizeExternalCase
    "nat-to-usize-immediate-max" ``Source.natToUSize Source.natToUSize
    ``USize.ofNat 9223372036854775807
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "to-fixed-width", "immediate-input", "boundary", "i64", "semantic-lean64"]
    "Convert the maximum tagged Nat to Lean64 USize without losing high payload bits",
  exactNatToUSizeExternalCase
    "nat-to-usize-first-heap" ``Source.natToUSize Source.natToUSize
    ``USize.ofNat 9223372036854775808
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "to-fixed-width", "heap-input", "boundary", "i64", "semantic-lean64"]
    "Convert the first heap Nat to semantic Lean64 USize at bit 63",
  exactNatToUSizeExternalCase
    "nat-to-usize-max" ``Source.natToUSize Source.natToUSize
    ``USize.ofNat 18446744073709551615
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "to-fixed-width", "heap-input", "boundary", "maximum", "i64",
      "semantic-lean64"]
    "Convert the maximum in-range 64-bit Nat to maximum semantic Lean64 USize",
  exactNatToUSizeExternalCase
    "nat-to-usize-modulus" ``Source.natToUSize Source.natToUSize
    ``USize.ofNat 18446744073709551616
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "to-fixed-width", "heap-input", "boundary", "overflow", "wraparound", "i64",
      "semantic-lean64"]
    "Wrap the first out-of-range Nat at exactly 2^64 to semantic Lean64 USize zero",
  exactNatToUSizeExternalCase
    "nat-to-usize-multi-limb" ``Source.natToUSize Source.natToUSize
    ``USize.ofNat 340282366920938463463374607431768211473
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "to-fixed-width", "heap-input", "multi-limb", "wraparound", "i64",
      "semantic-lean64"]
    "Reduce 2^128 + 17 modulo 2^64 while converting a multi-limb Nat to USize",
  exactUSizeToNatExternalCase
    "usize-to-nat-zero" ``Source.usizeToNat Source.usizeToNat
    ``USize.toNat 0
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "from-fixed-width", "immediate-result", "boundary", "i64", "semantic-lean64"]
    "Convert semantic Lean64 USize zero to a tagged Nat",
  exactUSizeToNatExternalCase
    "usize-to-nat-immediate-max" ``Source.usizeToNat Source.usizeToNat
    ``USize.toNat 0x7fffffffffffffff
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "from-fixed-width", "immediate-result", "boundary", "i64", "semantic-lean64"]
    "Convert bit-63-minus-one Lean64 USize to the maximum tagged Nat",
  exactUSizeToNatExternalCase
    "usize-to-nat-first-heap" ``Source.usizeToNat Source.usizeToNat
    ``USize.toNat 0x8000000000000000
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "from-fixed-width", "heap-result", "allocation", "boundary", "i64",
      "semantic-lean64"]
    "Allocate the first heap Nat while converting the Lean64 USize bit-63 boundary",
  exactUSizeToNatExternalCase
    "usize-to-nat-max" ``Source.usizeToNat Source.usizeToNat
    ``USize.toNat 0xffffffffffffffff
    #["stress", "usize", "usize-external", "external", "conversion", "nat",
      "from-fixed-width", "heap-result", "allocation", "boundary", "maximum", "i64",
      "semantic-lean64"]
    "Allocate an exact heap Nat for the maximum semantic Lean64 USize"]

end Fir.Validation.Corpus
