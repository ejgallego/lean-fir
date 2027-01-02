module

public import Fir.Validation.Corpus.Basic

/-! Validation cases: part 1 of 4 of `postConversionCases`, in corpus order. -/

public section

namespace Fir.Validation.Corpus

def postConversionCases1 : Array Case := #[
  exactUSizeBinaryExternalCase
    "usize-add-overflow" ``Source.addUSize Source.addUSize ``USize.add
    0xffffffffffffffff 1
    #["stress", "usize", "usize-external", "external", "arithmetic", "addition",
      "overflow", "wraparound", "boundary", "i64", "semantic-lean64"]
    "Wrap maximum Lean64 USize plus one to zero through the native runtime external",
  exactUSizeBinaryExternalCase
    "usize-sub-underflow" ``Source.subUSize Source.subUSize ``USize.sub
    0 1
    #["stress", "usize", "usize-external", "external", "arithmetic", "subtraction",
      "underflow", "wraparound", "boundary", "i64", "semantic-lean64"]
    "Wrap Lean64 USize zero minus one to the maximum value",
  exactUSizeBinaryExternalCase
    "usize-mul-overflow" ``Source.mulUSize Source.mulUSize ``USize.mul
    0x8000000000000000 2
    #["stress", "usize", "usize-external", "external", "arithmetic",
      "multiplication", "overflow", "wraparound", "boundary", "i64",
      "semantic-lean64"]
    "Discard the high multiplication bit at the frozen Lean64 USize width",
  exactUSizeBinaryExternalCase
    "usize-div-floor" ``Source.divUSize Source.divUSize ``USize.div
    0xffffffffffffffff 3
    #["stress", "usize", "usize-external", "external", "arithmetic", "division",
      "floor", "boundary", "i64", "semantic-lean64"]
    "Compute unsigned floor division at the maximum Lean64 USize",
  exactUSizeBinaryExternalCase
    "usize-div-zero" ``Source.divUSize Source.divUSize ``USize.div
    0xffffffffffffffff 0
    #["stress", "usize", "usize-external", "external", "arithmetic", "division",
      "zero-divisor", "boundary", "i64", "semantic-lean64"]
    "Pin total Lean64 USize division by zero to zero",
  exactUSizeBinaryExternalCase
    "usize-mod-remainder" ``Source.modUSize Source.modUSize ``USize.mod
    0xffffffffffffffff 16
    #["stress", "usize", "usize-external", "external", "arithmetic", "remainder",
      "boundary", "i64", "semantic-lean64"]
    "Retain the low four bits as the Lean64 USize remainder",
  exactUSizeBinaryExternalCase
    "usize-mod-zero" ``Source.modUSize Source.modUSize ``USize.mod
    0xffffffffffffffff 0
    #["stress", "usize", "usize-external", "external", "arithmetic", "remainder",
      "zero-divisor", "boundary", "i64", "semantic-lean64"]
    "Pin Lean64 USize remainder by zero to the dividend",
  exactUSizeBinaryExternalCase
    "usize-land-mixed" ``Source.landUSize Source.landUSize ``USize.land
    0xf0f0f0f0f0f0f0f0 0x0ff00ff00ff00ff0
    #["stress", "usize", "usize-external", "external", "bitwise", "and",
      "mixed-bits", "i64", "semantic-lean64"]
    "Intersect alternating Lean64 USize bit groups exactly",
  exactUSizeBinaryExternalCase
    "usize-lor-mixed" ``Source.lorUSize Source.lorUSize ``USize.lor
    0xf00000000000000f 0x0ff00ff00ff00ff0
    #["stress", "usize", "usize-external", "external", "bitwise", "or",
      "mixed-bits", "i64", "semantic-lean64"]
    "Union separated Lean64 USize bit groups across high and low boundaries",
  exactUSizeBinaryExternalCase
    "usize-xor-mixed" ``Source.xorUSize Source.xorUSize ``USize.xor
    0xf0f0f0f0f0f0f0f0 0x0ff00ff00ff00ff0
    #["stress", "usize", "usize-external", "external", "bitwise", "xor",
      "mixed-bits", "i64", "semantic-lean64"]
    "Exclusive-or alternating Lean64 USize bit groups exactly",
  exactUSizeBinaryExternalCase
    "usize-shift-left-count-64" ``Source.shiftLeftUSize Source.shiftLeftUSize
    ``USize.shiftLeft 0x8000000000000001 64
    #["stress", "usize", "usize-external", "external", "bitwise", "shift-left",
      "masked-count", "boundary", "i64", "semantic-lean64"]
    "Mask a Lean64 USize left-shift count of 64 to zero",
  exactUSizeBinaryExternalCase
    "usize-shift-left-count-65" ``Source.shiftLeftUSize Source.shiftLeftUSize
    ``USize.shiftLeft 0x8000000000000001 65
    #["stress", "usize", "usize-external", "external", "bitwise", "shift-left",
      "masked-count", "overflow", "boundary", "i64", "semantic-lean64"]
    "Mask a Lean64 USize left-shift count of 65 to one and discard the high bit",
  exactUSizeBinaryExternalCase
    "usize-shift-right-count-64" ``Source.shiftRightUSize Source.shiftRightUSize
    ``USize.shiftRight 0x8000000000000001 64
    #["stress", "usize", "usize-external", "external", "bitwise", "shift-right",
      "masked-count", "boundary", "i64", "semantic-lean64"]
    "Mask a Lean64 USize right-shift count of 64 to zero",
  exactUSizeBinaryExternalCase
    "usize-shift-right-count-65" ``Source.shiftRightUSize Source.shiftRightUSize
    ``USize.shiftRight 0x8000000000000001 65
    #["stress", "usize", "usize-external", "external", "bitwise", "shift-right",
      "masked-count", "logical", "boundary", "i64", "semantic-lean64"]
    "Mask a Lean64 USize right-shift count of 65 to one and shift logically",
  exactUSizeUnaryExternalCase
    "usize-complement-zero" ``Source.complementUSize Source.complementUSize
    ``USize.complement 0
    #["stress", "usize", "usize-external", "external", "bitwise", "complement",
      "boundary", "i64", "semantic-lean64"]
    "Complement Lean64 USize zero to the exact 64-bit maximum",
  exactUSizeUnaryExternalCase
    "usize-neg-one" ``Source.negUSize Source.negUSize ``USize.neg 1
    #["stress", "usize", "usize-external", "external", "arithmetic", "negation",
      "wraparound", "boundary", "i64", "semantic-lean64"]
    "Negate Lean64 USize one modulo 2^64",
  exactUSizeDecisionExternalCase
    "usize-dec-eq-max-true" ``Source.decideUSizeEq Source.decideUSizeEq
    ``USize.decEq 0xffffffffffffffff 0xffffffffffffffff
    #["stress", "usize", "usize-external", "external", "decision", "equality",
      "true", "boundary", "i64", "semantic-lean64"]
    "Decide equality of two maximum Lean64 USize values",
  exactUSizeDecisionExternalCase
    "usize-dec-eq-max-zero-false" ``Source.decideUSizeEq Source.decideUSizeEq
    ``USize.decEq 0xffffffffffffffff 0
    #["stress", "usize", "usize-external", "external", "decision", "equality",
      "false", "boundary", "i64", "semantic-lean64"]
    "Reject equality of maximum and zero Lean64 USize values",
  exactUSizeDecisionExternalCase
    "usize-dec-lt-zero-max-true" ``Source.decideUSizeLt Source.decideUSizeLt
    ``USize.decLt 0 0xffffffffffffffff
    #["stress", "usize", "usize-external", "external", "decision", "ordering",
      "less-than", "true", "boundary", "i64", "semantic-lean64"]
    "Order Lean64 USize zero strictly before the maximum",
  exactUSizeDecisionExternalCase
    "usize-dec-lt-max-zero-false" ``Source.decideUSizeLt Source.decideUSizeLt
    ``USize.decLt 0xffffffffffffffff 0
    #["stress", "usize", "usize-external", "external", "decision", "ordering",
      "less-than", "false", "boundary", "i64", "semantic-lean64"]
    "Reject strict unsigned ordering from maximum Lean64 USize to zero",
  exactUSizeDecisionExternalCase
    "usize-dec-le-max-max-true" ``Source.decideUSizeLe Source.decideUSizeLe
    ``USize.decLe 0xffffffffffffffff 0xffffffffffffffff
    #["stress", "usize", "usize-external", "external", "decision", "ordering",
      "less-or-equal", "true", "equality", "boundary", "i64",
      "semantic-lean64"]
    "Accept non-strict ordering at the Lean64 USize maximum",
  exactUSizeDecisionExternalCase
    "usize-dec-le-max-zero-false" ``Source.decideUSizeLe Source.decideUSizeLe
    ``USize.decLe 0xffffffffffffffff 0
    #["stress", "usize", "usize-external", "external", "decision", "ordering",
      "less-or-equal", "false", "boundary", "i64", "semantic-lean64"]
    "Reject non-strict unsigned ordering from maximum Lean64 USize to zero",
  { id := "uint8-max"
    entry := ``Source.maxUInt8
    resultSchema := .bits 8
    native := fun _ => .bits 8 (UInt64.ofNat Source.maxUInt8.toNat)
    tags := #["quick", "scalar", "boundary"]
    requiredLcnfForms := #["lit", "return"]
    requiredExecutedLcnfForms := #["lit", "return"]
    provenance := leanCompileProvenance "tests/compile/uint_fold.lean"
      "Maximum-width UInt8 literal" },
  { id := "uint16-max"
    entry := ``Source.maxUInt16
    resultSchema := .bits 16
    native := fun _ => .bits 16 (UInt64.ofNat Source.maxUInt16.toNat)
    tags := #["quick", "scalar", "boundary"]
    requiredLcnfForms := #["lit", "return"]
    requiredExecutedLcnfForms := #["lit", "return"]
    provenance := leanCompileProvenance "tests/compile/uint_fold.lean"
      "Maximum-width UInt16 literal" },
  { id := "uint32-max"
    entry := ``Source.maxUInt32
    resultSchema := .bits 32
    native := fun _ => .bits 32 (UInt64.ofNat Source.maxUInt32.toNat)
    tags := #["quick", "scalar", "boundary"]
    requiredLcnfForms := #["lit", "return"]
    requiredExecutedLcnfForms := #["lit", "return"]
    provenance := leanCompileProvenance "tests/compile/uint_fold.lean"
      "Maximum-width UInt32 literal" },
  { id := "uint64-max"
    entry := ``Source.maxUInt64
    resultSchema := .bits 64
    native := fun _ => .bits 64 Source.maxUInt64
    tags := #["quick", "scalar", "boundary"]
    requiredLcnfForms := #["lit", "return"]
    requiredExecutedLcnfForms := #["lit", "return"]
    provenance := leanCompileProvenance "tests/compile/uint_fold.lean"
      "Maximum-width UInt64 literal" },
  { id := "usize-max"
    entry := ``Source.maxUSize
    resultSchema := .usize
    native := fun _ => .usize (UInt64.ofNat Source.maxUSize.toNat)
    tags := #["quick", "scalar", "usize", "boundary", "semantic-lean64"]
    requiredLcnfForms := #["lit", "return"]
    requiredExecutedLcnfForms := #["lit", "return"]
    provenance := leanCompileProvenance "tests/compile/uint_fold.lean"
      "Maximum-width USize literal" },
  { id := "uint8-roundtrip"
    entry := ``Source.idUInt8
    args := #[.bits 8 255]
    argSchemas := #[.bits 8]
    resultSchema := .bits 8
    native := fun _ => .bits 8 (UInt64.ofNat (Source.idUInt8 255).toNat)
    tags := #["quick", "scalar", "roundtrip", "boundary"]
    requiredLcnfForms := #["return"]
    requiredExecutedLcnfForms := #["return"]
    provenance := firProvenance "Maximum-width UInt8 ABI round trip" },
  { id := "uint16-roundtrip"
    entry := ``Source.idUInt16
    args := #[.bits 16 65535]
    argSchemas := #[.bits 16]
    resultSchema := .bits 16
    native := fun _ => .bits 16 (UInt64.ofNat (Source.idUInt16 65535).toNat)
    tags := #["quick", "scalar", "roundtrip", "boundary"]
    requiredLcnfForms := #["return"]
    requiredExecutedLcnfForms := #["return"]
    provenance := firProvenance "Maximum-width UInt16 ABI round trip" },
  { id := "uint32-roundtrip"
    entry := ``Source.idUInt32
    args := #[.bits 32 4294967295]
    argSchemas := #[.bits 32]
    resultSchema := .bits 32
    native := fun _ => .bits 32 (UInt64.ofNat (Source.idUInt32 4294967295).toNat)
    tags := #["quick", "scalar", "roundtrip", "boundary"]
    requiredLcnfForms := #["return"]
    requiredExecutedLcnfForms := #["return"]
    provenance := firProvenance "Maximum-width UInt32 ABI round trip" },
  { id := "uint64-roundtrip"
    entry := ``Source.idUInt64
    args := #[.bits 64 18446744073709551615]
    argSchemas := #[.bits 64]
    resultSchema := .bits 64
    native := fun _ => .bits 64 (Source.idUInt64 18446744073709551615)
    tags := #["quick", "scalar", "roundtrip", "boundary"]
    requiredLcnfForms := #["return"]
    requiredExecutedLcnfForms := #["return"]
    provenance := firProvenance "Maximum-width UInt64 ABI round trip" },
  { id := "boxed-uint32"
    entry := ``Source.boxedUInt32
    dependencies := #[``Source.polyId]
    args := #[.bits 32 4294967295]
    argSchemas := #[.bits 32]
    resultSchema := .bits 32
    native := fun _ => .bits 32 (UInt64.ofNat (Source.boxedUInt32 4294967295).toNat)
    tags := #["quick", "scalar", "boxing", "polymorphism", "boundary"]
    requiredLcnfForms := #["box", "unbox", "fap", "return"]
    requiredExecutedLcnfForms := #["box", "unbox", "fap", "return"]
    provenance := leanCompileProvenance "tests/compile/typeFormerPolymorphism.lean"
      "Unboxed scalar passed through a noinline polymorphic identity" },
  { id := "packed-preserve"
    entry := ``Source.packedPreserve
    dependencies := #[``Source.PackedPoint.setX]
    args := #[.bits 32 4294967295]
    argSchemas := #[.bits 32]
    resultSchema := .bits 32
    native := fun _ => .bits 32 (UInt64.ofNat (Source.packedPreserve 4294967295).toNat)
    tags := #["quick", "scalar", "packed-layout", "update", "boundary"]
    requiredLcnfForms := #["ctor", "uset", "sset", "sproj", "fap", "return"]
    requiredExecutedLcnfForms :=
      #["ctor", "uset", "sset", "sproj", "fap", "isShared", "cases", "jump", "return"]
    provenance := leanCompileProvenance "tests/compile/uset.lean"
      "Packed USize/UInt32 structure update preserving the scalar field" },
  { id := "packed-project-usize"
    entry := ``Source.packedProjectUSize
    dependencies := #[``Source.PackedPoint.getX]
    args := #[.usize 42]
    argSchemas := #[.usize]
    resultSchema := .usize
    native := fun _ => .usize (UInt64.ofNat (Source.packedProjectUSize 42).toNat)
    tags := #["quick", "scalar", "packed-layout", "usize", "projection"]
    requiredLcnfForms := #["lit", "ctor", "uset", "sset", "fap", "dec", "return", "uproj"]
    requiredExecutedLcnfForms :=
      #["lit", "ctor", "uset", "sset", "fap", "uproj", "return", "dec"]
    provenance := firProvenance "Project a USize field from a packed mixed-scalar structure" },
  { id := "mixed-layout-natural"
    entry := ``Source.mixedLayoutNatural
    dependencies := #[``Source.mkMixedLayout]
    args := mixedLayoutArgs
    argSchemas := mixedLayoutArgSchemas
    resultSchema := .nat
    native := fun _ => .nat
      (Source.mixedLayoutNatural Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize Source.maxUInt32)
    tags := #["stress", "mixed-layout", "object", "projection", "heap", "boundary"]
    requiredLcnfForms := #["ctor", "uset", "sset", "fap", "oproj", "inc", "dec", "return"]
    requiredExecutedLcnfForms :=
      #["ctor", "uset", "sset", "fap", "oproj", "inc", "dec", "return"]
    provenance := firProvenance
      "Project a heap natural from an aggregate mixing object, USize, and scalar slots" },
  { id := "mixed-layout-string"
    entry := ``Source.mixedLayoutText
    dependencies := #[``Source.mkMixedLayout]
    args := mixedLayoutArgs
    argSchemas := mixedLayoutArgSchemas
    resultSchema := .string
    native := fun _ => .string
      (Source.mixedLayoutText Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize Source.maxUInt32)
    tags := #["stress", "mixed-layout", "object", "projection", "string", "unicode"]
    requiredLcnfForms := #["ctor", "uset", "sset", "fap", "oproj", "inc", "dec", "return"]
    requiredExecutedLcnfForms :=
      #["ctor", "uset", "sset", "fap", "oproj", "inc", "dec", "return"]
    provenance := firProvenance
      "Project a newline and non-BMP Unicode string from a mixed-layout aggregate" },
  { id := "mixed-layout-byte-array"
    entry := ``Source.mixedLayoutBytes
    dependencies := #[``Source.mkMixedLayout]
    args := mixedLayoutArgs
    argSchemas := mixedLayoutArgSchemas
    resultSchema := .bytes
    native := fun _ => byteArrayDatum
      (Source.mixedLayoutBytes Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize Source.maxUInt32)
    tags := #["stress", "mixed-layout", "object", "projection", "bytes", "boundary"]
    requiredLcnfForms := #["ctor", "uset", "sset", "fap", "oproj", "inc", "dec", "return"]
    requiredExecutedLcnfForms :=
      #["ctor", "uset", "sset", "fap", "oproj", "inc", "dec", "return"]
    provenance := firProvenance
      "Project packed boundary bytes from an aggregate with mixed storage classes" },
  { id := "mixed-layout-usize"
    entry := ``Source.mixedLayoutUSize
    dependencies := #[``Source.mkMixedLayout]
    args := mixedLayoutArgs
    argSchemas := mixedLayoutArgSchemas
    resultSchema := .usize
    native := fun _ => .usize (UInt64.ofNat
      (Source.mixedLayoutUSize Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize Source.maxUInt32).toNat)
    tags := #["stress", "mixed-layout", "usize", "projection", "boundary"]
    requiredLcnfForms := #["ctor", "uset", "sset", "fap", "uproj", "dec", "return"]
    requiredExecutedLcnfForms := #["ctor", "uset", "sset", "fap", "uproj", "dec", "return"]
    provenance := firProvenance
      "Project maximum USize from an aggregate mixing object and scalar slots" },
  { id := "mixed-layout-uint32"
    entry := ``Source.mixedLayoutUInt32
    dependencies := #[``Source.mkMixedLayout]
    args := mixedLayoutArgs
    argSchemas := mixedLayoutArgSchemas
    resultSchema := .bits 32
    native := fun _ => .bits 32 (UInt64.ofNat
      (Source.mixedLayoutUInt32 Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize Source.maxUInt32).toNat)
    tags := #["stress", "mixed-layout", "scalar", "projection", "boundary"]
    requiredLcnfForms := #["ctor", "uset", "sset", "fap", "sproj", "dec", "return"]
    requiredExecutedLcnfForms := #["ctor", "uset", "sset", "fap", "sproj", "dec", "return"]
    provenance := firProvenance
      "Project maximum UInt32 from an aggregate mixing object and USize slots" },
  { id := "multi-usize-update-first-preserves-second"
    entry := ``Source.multiUSizeUpdateFirstPreservesSecond
    dependencies := #[``Source.mkMultiUSizeLayout, ``Source.MultiUSizeLayout.setFirst]
    args := multiUSizeArgs
    argSchemas := multiUSizeArgSchemas
    resultSchema := .usize
    native := fun _ => .usize (UInt64.ofNat
      (Source.multiUSizeUpdateFirstPreservesSecond Source.largeNat mixedLayoutText
        17 Source.maxUSize Source.maxUInt32 42).toNat)
    tags :=
      #["stress", "mixed-layout", "usize", "mutation", "unique", "neighbor", "boundary"]
    requiredLcnfForms := mixedUpdateForms
    requiredExecutedLcnfForms := mixedUniqueUpdateExecutedForms
    provenance := firProvenance
      "Update absolute USize slot 2 while preserving adjacent slot 3 on the unique path" },
  { id := "multi-usize-update-second-preserves-first"
    entry := ``Source.multiUSizeUpdateSecondPreservesFirst
    dependencies := #[``Source.mkMultiUSizeLayout, ``Source.MultiUSizeLayout.setSecond]
    args := multiUSizeArgs
    argSchemas := multiUSizeArgSchemas
    resultSchema := .usize
    native := fun _ => .usize (UInt64.ofNat
      (Source.multiUSizeUpdateSecondPreservesFirst Source.largeNat mixedLayoutText
        17 Source.maxUSize Source.maxUInt32 42).toNat)
    tags :=
      #["stress", "mixed-layout", "usize", "mutation", "unique", "neighbor", "boundary"]
    requiredLcnfForms := mixedUpdateForms
    requiredExecutedLcnfForms := mixedUniqueUpdateExecutedForms
    provenance := firProvenance
      "Update absolute USize slot 3 while preserving adjacent slot 2 on the unique path" },
  { id := "multi-usize-shared-updated"
    entry := ``Source.multiUSizeSharedUpdate
    dependencies :=
      #[``Source.mkMultiUSizeLayout, ``Source.MultiUSizeLayout.setFirst, ``Source.chooseUSize]
    args := multiUSizeSharedArgs true
    argSchemas := multiUSizeSharedArgSchemas
    resultSchema := .usize
    native := fun _ => .usize (UInt64.ofNat
      (Source.multiUSizeSharedUpdate Source.largeNat mixedLayoutText
        17 Source.maxUSize Source.maxUInt32 42 true).toNat)
    tags :=
      #["stress", "mixed-layout", "usize", "mutation", "shared", "copy-on-write", "updated"]
    requiredLcnfForms := mixedUpdateForms
    requiredExecutedLcnfForms := mixedUpdateForms
    provenance := firProvenance
      "Force shared update of absolute USize slot 2 and observe the replacement" },
  { id := "multi-usize-shared-original"
    entry := ``Source.multiUSizeSharedUpdate
    dependencies :=
      #[``Source.mkMultiUSizeLayout, ``Source.MultiUSizeLayout.setFirst, ``Source.chooseUSize]
    args := multiUSizeSharedArgs false
    argSchemas := multiUSizeSharedArgSchemas
    resultSchema := .usize
    native := fun _ => .usize (UInt64.ofNat
      (Source.multiUSizeSharedUpdate Source.largeNat mixedLayoutText
        17 Source.maxUSize Source.maxUInt32 42 false).toNat)
    tags :=
      #["stress", "mixed-layout", "usize", "mutation", "shared", "copy-on-write", "original"]
    requiredLcnfForms := mixedUpdateForms
    requiredExecutedLcnfForms := mixedUpdateForms
    provenance := firProvenance
      "Force shared update of absolute USize slot 2 while observing the retained original" },
  { id := "multi-scalar-update-byte-preserves-wide"
    entry := ``Source.multiScalarUpdateBytePreservesWide
    dependencies := #[``Source.mkMultiScalarLayout, ``Source.MultiScalarLayout.setByte]
    args := multiScalarByteArgs
    argSchemas := multiScalarByteArgSchemas
    resultSchema := .bits 64
    native := fun _ =>
      .bits 64 (Source.multiScalarUpdateBytePreservesWide Source.largeNat Source.maxUSize
        17 4660 Source.maxUInt32 Source.maxUInt64 255)
    tags :=
      #["stress", "mixed-layout", "scalar", "mutation", "unique", "neighbor", "uint8",
        "uint64", "boundary"]
    requiredLcnfForms := mixedUpdateForms
    requiredExecutedLcnfForms := mixedUniqueUpdateExecutedForms
    provenance := firProvenance
      "Update source-leading UInt8 at scalar offset 14 while preserving UInt64 at offset 0" },
  { id := "multi-scalar-update-half-preserves-word"
    entry := ``Source.multiScalarUpdateHalfPreservesWord
    dependencies := #[``Source.mkMultiScalarLayout, ``Source.MultiScalarLayout.setHalf]
    args := multiScalarHalfArgs
    argSchemas := multiScalarHalfArgSchemas
    resultSchema := .bits 32
    native := fun _ => .bits 32 (UInt64.ofNat
      (Source.multiScalarUpdateHalfPreservesWord Source.largeNat Source.maxUSize
        17 4660 Source.maxUInt32 Source.maxUInt64 65535).toNat)
    tags :=
      #["stress", "mixed-layout", "scalar", "mutation", "unique", "neighbor", "uint16",
        "uint32", "boundary"]
    requiredLcnfForms := mixedUpdateForms
    requiredExecutedLcnfForms := mixedUniqueUpdateExecutedForms
    provenance := firProvenance
      "Update UInt16 at scalar offset 12 while preserving UInt32 at offset 8 on the unique path" },
  { id := "multi-scalar-update-wide-preserves-byte"
    entry := ``Source.multiScalarUpdateWidePreservesByte
    dependencies := #[``Source.mkMultiScalarLayout, ``Source.MultiScalarLayout.setWide]
    args := multiScalarWideArgs
    argSchemas := multiScalarWideArgSchemas
    resultSchema := .bits 8
    native := fun _ => .bits 8 (UInt64.ofNat
      (Source.multiScalarUpdateWidePreservesByte Source.largeNat Source.maxUSize
        17 4660 Source.maxUInt32 Source.maxUInt64 42).toNat)
    tags :=
      #["stress", "mixed-layout", "scalar", "mutation", "unique", "neighbor", "uint64",
        "uint8", "boundary"]
    requiredLcnfForms := mixedUpdateForms
    requiredExecutedLcnfForms := mixedUniqueUpdateExecutedForms
    provenance := firProvenance
      "Update source-trailing UInt64 at scalar offset 0 while preserving UInt8 at offset 14" },
  { id := "multi-scalar-shared-updated"
    entry := ``Source.multiScalarSharedWordUpdate
    dependencies :=
      #[``Source.mkMultiScalarLayout, ``Source.MultiScalarLayout.setWord, ``Source.chooseUInt32]
    args := multiScalarSharedArgs true
    argSchemas := multiScalarSharedArgSchemas
    resultSchema := .bits 32
    native := fun _ => .bits 32 (UInt64.ofNat
      (Source.multiScalarSharedWordUpdate Source.largeNat Source.maxUSize
        17 4660 Source.maxUInt32 Source.maxUInt64 42 true).toNat)
    tags :=
      #["stress", "mixed-layout", "scalar", "mutation", "shared", "copy-on-write", "uint32",
        "updated"]
    requiredLcnfForms := mixedUpdateForms
    requiredExecutedLcnfForms := mixedUpdateForms
    provenance := firProvenance
      "Force a shared UInt32 update at scalar offset 8 and observe the replacement" },
  { id := "multi-scalar-shared-original"
    entry := ``Source.multiScalarSharedWordUpdate
    dependencies :=
      #[``Source.mkMultiScalarLayout, ``Source.MultiScalarLayout.setWord, ``Source.chooseUInt32]
    args := multiScalarSharedArgs false
    argSchemas := multiScalarSharedArgSchemas
    resultSchema := .bits 32
    native := fun _ => .bits 32 (UInt64.ofNat
      (Source.multiScalarSharedWordUpdate Source.largeNat Source.maxUSize
        17 4660 Source.maxUInt32 Source.maxUInt64 42 false).toNat)
    tags :=
      #["stress", "mixed-layout", "scalar", "mutation", "shared", "copy-on-write", "uint32",
        "original"]
    requiredLcnfForms := mixedUpdateForms
    requiredExecutedLcnfForms := mixedUpdateForms
    provenance := firProvenance
      "Force a shared UInt32 update at scalar offset 8 while observing the retained original" },
  { id := "multi-object-update-first-preserves-last"
    entry := ``Source.multiObjectUpdateFirstPreservesLast
    dependencies := #[``Source.mkMultiObjectLayout, ``Source.MultiObjectLayout.setFirst]
    args := multiObjectFirstArgs
    argSchemas := multiObjectFirstArgSchemas
    resultSchema := .bytes
    native := fun _ => byteArrayDatum
      (Source.multiObjectUpdateFirstPreservesLast Source.largeNat mixedLayoutText
        mixedLayoutBytes Source.maxUSize Source.maxUInt32 multiObjectReplacementNat)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "unique", "neighbor", "nat",
        "bytearray", "heap", "boundary"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := objectUniqueUpdateExecutedForms
    provenance := firProvenance
      "Update object slot 0 with a heap natural while preserving ByteArray slot 2" },
  { id := "multi-object-update-middle-preserves-first"
    entry := ``Source.multiObjectUpdateMiddlePreservesFirst
    dependencies := #[``Source.mkMultiObjectLayout, ``Source.MultiObjectLayout.setMiddle]
    args := multiObjectMiddleArgs
    argSchemas := multiObjectMiddleArgSchemas
    resultSchema := .nat
    native := fun _ => .nat
      (Source.multiObjectUpdateMiddlePreservesFirst Source.largeNat mixedLayoutText
        mixedLayoutBytes Source.maxUSize Source.maxUInt32 multiObjectReplacementText)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "unique", "neighbor", "string",
        "nat", "heap", "unicode", "boundary"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := objectUniqueUpdateExecutedForms
    provenance := firProvenance
      "Update object slot 1 with a Unicode string while preserving heap-natural slot 0" },
  { id := "multi-object-update-last-preserves-middle"
    entry := ``Source.multiObjectUpdateLastPreservesMiddle
    dependencies := #[``Source.mkMultiObjectLayout, ``Source.MultiObjectLayout.setLast]
    args := multiObjectLastArgs
    argSchemas := multiObjectLastArgSchemas
    resultSchema := .string
    native := fun _ => .string
      (Source.multiObjectUpdateLastPreservesMiddle Source.largeNat mixedLayoutText
        mixedLayoutBytes Source.maxUSize Source.maxUInt32 multiObjectReplacementBytes)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "unique", "neighbor", "bytearray",
        "string", "heap", "unicode", "boundary"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := objectUniqueUpdateExecutedForms
    provenance := firProvenance
      "Update object slot 2 with a ByteArray while preserving Unicode string slot 1" },
  { id := "multi-object-shared-first-updated"
    entry := ``Source.multiObjectSharedFirstUpdate
    dependencies :=
      #[``Source.mkMultiObjectLayout, ``Source.MultiObjectLayout.setFirst, ``Source.chooseNat]
    args := multiObjectSharedArgs true
    argSchemas := multiObjectSharedArgSchemas
    resultSchema := .nat
    native := fun _ => .nat
      (Source.multiObjectSharedFirstUpdate Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize Source.maxUInt32 multiObjectReplacementNat true)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "shared", "copy-on-write", "nat",
        "heap", "boundary", "updated", "path-exclusion"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := mixedUpdateForms
    requiredExecutedLcnfFormCounts :=
      #[{ form := "oset", minimum := 0, maximum := some 0 }]
    provenance := firProvenance
      "Force shared replacement of heap-natural object slot 0 and observe the updated copy" },
  { id := "multi-object-shared-first-original"
    entry := ``Source.multiObjectSharedFirstUpdate
    dependencies :=
      #[``Source.mkMultiObjectLayout, ``Source.MultiObjectLayout.setFirst, ``Source.chooseNat]
    args := multiObjectSharedArgs false
    argSchemas := multiObjectSharedArgSchemas
    resultSchema := .nat
    native := fun _ => .nat
      (Source.multiObjectSharedFirstUpdate Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize Source.maxUInt32 multiObjectReplacementNat false)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "shared", "copy-on-write", "nat",
        "heap", "boundary", "original", "path-exclusion"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := mixedUpdateForms
    requiredExecutedLcnfFormCounts :=
      #[{ form := "oset", minimum := 0, maximum := some 0 }]
    provenance := firProvenance
      "Force shared replacement of heap-natural object slot 0 while retaining the original" },
  { id := "aliased-byte-array-update-first"
    entry := ``Source.aliasedByteArrayUpdateFirst
    dependencies :=
      #[``Source.mkAliasedByteArrayLayout, ``Source.AliasedByteArrayLayout.setFirst]
    args := aliasedByteArrayArgs
    argSchemas := aliasedByteArrayArgSchemas
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.aliasedByteArrayUpdateFirst mixedLayoutBytes Source.maxUSize
        Source.maxUInt32 multiObjectReplacementBytes)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "unique", "alias", "refcount",
        "bytearray", "heap", "boundary"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := objectUpdateForms
    provenance := firProvenance
      "Replace aliased object slot 0 while returning its replacement and surviving slot-1 alias" },
  { id := "aliased-byte-array-update-second"
    entry := ``Source.aliasedByteArrayUpdateSecond
    dependencies :=
      #[``Source.mkAliasedByteArrayLayout, ``Source.AliasedByteArrayLayout.setSecond]
    args := aliasedByteArrayArgs
    argSchemas := aliasedByteArrayArgSchemas
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.aliasedByteArrayUpdateSecond mixedLayoutBytes Source.maxUSize
        Source.maxUInt32 multiObjectReplacementBytes)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "unique", "alias", "refcount",
        "bytearray", "heap", "boundary"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := objectUpdateForms
    provenance := firProvenance
      "Replace aliased object slot 1 while returning the surviving slot-0 alias and replacement" },
  { id := "aliased-byte-array-shared-first"
    entry := ``Source.aliasedByteArraySharedFirstUpdate
    dependencies :=
      #[``Source.mkAliasedByteArrayLayout, ``Source.AliasedByteArrayLayout.setFirst]
    args := aliasedByteArrayArgs
    argSchemas := aliasedByteArrayArgSchemas
    resultSchema := byteArrayPairPairSchema
    native := fun _ => byteArrayPairPairDatum
      (Source.aliasedByteArraySharedFirstUpdate mixedLayoutBytes Source.maxUSize
        Source.maxUInt32 multiObjectReplacementBytes)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "shared", "copy-on-write", "alias",
        "refcount", "bytearray", "heap", "boundary", "path-exclusion"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := mixedUpdateForms
    requiredExecutedLcnfFormCounts :=
      #[{ form := "oset", minimum := 0, maximum := some 0 }]
    provenance := firProvenance
      "Return both updated and original field pairs after replacing slot 0 of a shared aggregate" },
  { id := "aliased-byte-array-child-copy-on-write"
    entry := ``Source.aliasedByteArrayChildCopyOnWrite
    dependencies :=
      #[``Source.mkAliasedByteArrayLayout, ``Source.AliasedByteArrayLayout.setFirst]
    args := aliasedByteArrayArgs
    argSchemas := aliasedByteArrayArgSchemas
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.aliasedByteArrayChildCopyOnWrite mixedLayoutBytes Source.maxUSize
        Source.maxUInt32 multiObjectReplacementBytes)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "unique", "alias", "refcount",
        "bytearray", "external", "copy-on-write", "heap", "boundary"]
    requiredLcnfForms := aliasedChildCopyOnWriteForms
    requiredExecutedLcnfForms := aliasedChildCopyOnWriteForms
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    provenance := firProvenance
      "Replace one alias, then retain and mutate the surviving child to test nested copy-on-write" },
  { id := "aliased-byte-array-self-replace"
    entry := ``Source.aliasedByteArraySelfReplace
    dependencies :=
      #[``Source.mkAliasedByteArrayLayout, ``Source.AliasedByteArrayLayout.setFirst]
    args := aliasedByteArraySelfArgs
    argSchemas := aliasedByteArraySelfArgSchemas
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.aliasedByteArraySelfReplace mixedLayoutBytes Source.maxUSize Source.maxUInt32)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "unique", "alias", "self-replace",
        "refcount", "bytearray", "heap", "boundary"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := objectUpdateForms
    provenance := firProvenance
      "Replace slot 0 with its existing aliased child and return both surviving occurrences" },
  { id := "aliased-byte-array-shared-self-replace"
    entry := ``Source.aliasedByteArraySharedSelfReplace
    dependencies :=
      #[``Source.mkAliasedByteArrayLayout, ``Source.AliasedByteArrayLayout.setFirst]
    args := aliasedByteArraySelfArgs
    argSchemas := aliasedByteArraySelfArgSchemas
    resultSchema := byteArrayPairPairSchema
    native := fun _ => byteArrayPairPairDatum
      (Source.aliasedByteArraySharedSelfReplace
        mixedLayoutBytes Source.maxUSize Source.maxUInt32)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "shared", "copy-on-write", "alias",
        "self-replace", "refcount", "bytearray", "heap", "boundary", "path-exclusion"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := mixedUpdateForms
    requiredExecutedLcnfFormCounts :=
      #[{ form := "oset", minimum := 0, maximum := some 0 }]
    provenance := firProvenance
      "Self-replace slot 0 on a shared aggregate and return updated and original field pairs" },
  { id := "aliased-byte-array-self-replace-child-copy-on-write"
    entry := ``Source.aliasedByteArraySelfReplaceChildCopyOnWrite
    dependencies :=
      #[``Source.mkAliasedByteArrayLayout, ``Source.AliasedByteArrayLayout.setFirst]
    args := aliasedByteArraySelfArgs
    argSchemas := aliasedByteArraySelfArgSchemas
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.aliasedByteArraySelfReplaceChildCopyOnWrite
        mixedLayoutBytes Source.maxUSize Source.maxUInt32)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "unique", "alias", "self-replace",
        "refcount", "bytearray", "external", "copy-on-write", "heap", "boundary"]
    requiredLcnfForms := aliasedChildCopyOnWriteForms
    requiredExecutedLcnfForms := aliasedChildCopyOnWriteForms
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    provenance := firProvenance
      "Self-replace one alias, then mutate it while returning the untouched sibling occurrence" },
  { id := "byte-array-object-swap-unique"
    entry := ``Source.byteArrayObjectSwap
    dependencies :=
      #[``Source.mkByteArrayPairLayout, ``Source.AliasedByteArrayLayout.swap]
    args := byteArrayObjectSwapArgs
    argSchemas := byteArrayObjectSwapArgSchemas
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.byteArrayObjectSwap mixedLayoutBytes multiObjectReplacementBytes
        Source.maxUSize Source.maxUInt32)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "unique", "swap", "refcount",
        "bytearray", "heap", "multiplicity", "boundary"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := objectUpdateForms
    requiredExecutedLcnfFormCounts :=
      #[{ form := "oset", minimum := 2, maximum := some 2 }]
    provenance := firProvenance
      "Swap two distinct heap children on the unique path and require both object writes" },
  { id := "byte-array-object-swap-shared"
    entry := ``Source.byteArrayObjectSwapShared
    dependencies :=
      #[``Source.mkByteArrayPairLayout, ``Source.AliasedByteArrayLayout.swap]
    args := byteArrayObjectSwapArgs
    argSchemas := byteArrayObjectSwapArgSchemas
    resultSchema := byteArrayPairPairSchema
    native := fun _ => byteArrayPairPairDatum
      (Source.byteArrayObjectSwapShared mixedLayoutBytes multiObjectReplacementBytes
        Source.maxUSize Source.maxUInt32)
    tags :=
      #["stress", "mixed-layout", "object", "mutation", "shared", "copy-on-write", "swap",
        "refcount", "bytearray", "heap", "boundary", "path-exclusion"]
    requiredLcnfForms := objectUpdateForms
    requiredExecutedLcnfForms := mixedUpdateForms
    requiredExecutedLcnfFormCounts :=
      #[{ form := "oset", minimum := 0, maximum := some 0 }]
    provenance := firProvenance
      "Swap two distinct heap children on a copied aggregate while retaining the original pair" },
  { id := "tuple-rotate"
    entry := ``Source.tupleRotate
    args := #[.ctor "Prod.mk" 0 #[.nat 1, .ctor "Prod.mk" 0 #[.nat 2, .nat 3]]]
    argSchemas := #[.ctor "Prod.mk" 0 #[.nat, .ctor "Prod.mk" 0 #[.nat, .nat]]]
    resultSchema := .ctor "Prod.mk" 0 #[.nat, .ctor "Prod.mk" 0 #[.nat, .nat]]
    native := fun _ =>
      let result := Source.tupleRotate (1, 2, 3)
      .ctor "Prod.mk" 0 #[.nat result.1, .ctor "Prod.mk" 0 #[.nat result.2.1, .nat result.2.2]]
    tags := #["quick", "constructor", "projection", "allocation", "multiplicity"]
    requiredLcnfForms := #["oproj", "ctor", "return"]
    requiredExecutedLcnfForms := #["oproj", "isShared", "cases", "oset", "jump", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "isShared", minimum := 2, maximum := some 2 },
        { form := "oproj", minimum := 4, maximum := some 4 },
        { form := "oset", minimum := 4, maximum := some 4 }]
    provenance := leanCompileProvenance "tests/compile/tuple.lean"
      "Tuple projection/allocation without IO" },
  { id := "usize-roundtrip"
    entry := ``Source.idUSize
    args := #[.usize 42]
    argSchemas := #[.usize]
    resultSchema := .usize
    native := fun _ => .usize (UInt64.ofNat (Source.idUSize 42).toNat)
    tags := #["quick", "usize", "roundtrip"]
    requiredLcnfForms := #["return"]
    requiredExecutedLcnfForms := #["return"]
    provenance := firProvenance "Portable USize fixture below the Wasm32 boundary" },
  { id := "reuse-assoc"
    entry := ``Source.Assoc.reassoc
    args := #[assocDatum assocInput]
    argSchemas := #[assocSchema assocInput]
    resultSchema := assocSchema assocExpected
    native := fun _ => assocDatum (Source.Assoc.reassoc assocInput)
    tags :=
      #["stress", "ownership", "reuse", "recursion", "constructor", "multiplicity"]
    fuel := 100000
    requiredLcnfForms :=
      #["cases", "oproj", "inc", "join", "fap", "oset", "jump", "ctor", "isShared",
        "dec", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "oproj", "inc", "join", "isShared", "dec", "jump", "oset", "fap",
        "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "dec", minimum := 2, maximum := some 2 },
        { form := "isShared", minimum := 2, maximum := some 2 },
        { form := "oset", minimum := 4, maximum := some 4 }]
    provenance := leanCompileProvenance "tests/compile/reusebug.lean"
      "Pure terminating reassociation adapted to execute the ownership/reuse path" },
  { id := "reuse-change-tag"
    entry := ``Source.changeOrGrow
    dependencies := #[``Source.holdNat]
    args := #[.bool true, .ctor "GrowSwitch.left" 0 #[.nat 7]]
    argSchemas := #[.bool, .ctor "GrowSwitch.left" 0 #[.nat]]
    resultSchema := .ctor "GrowSwitch.right" 1 #[.nat]
    native := fun _ => growSwitchDatum (Source.changeOrGrow true (.left 7))
    tags :=
      #["stress", "ownership", "reuse", "constructor", "set-tag", "boundary",
        "path-exclusion"]
    requiredLcnfForms :=
      #["cases", "oproj", "join", "fap", "dec", "del", "inc", "ctor", "return",
        "setTag", "oset", "jump", "isShared"]
    requiredExecutedLcnfForms :=
      #["cases", "oproj", "join", "isShared", "jump", "fap", "inc", "return", "dec",
        "setTag", "oset"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "isShared", minimum := 1, maximum := some 1 },
        { form := "setTag", minimum := 1, maximum := some 1 },
        { form := "oset", minimum := 1, maximum := some 1 },
        { form := "del", minimum := 0, maximum := some 0 },
        { form := "ctor", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace := some reuseChangeTagFormTrace
    provenance := firProvenance
      "Reuse a unique constructor at the same size while changing its runtime tag" },
  { id := "reuse-grow-delete"
    entry := ``Source.changeOrGrow
    dependencies := #[``Source.holdNat]
    args := #[.bool false, .ctor "GrowSwitch.left" 0 #[.nat 7]]
    argSchemas := #[.bool, .ctor "GrowSwitch.left" 0 #[.nat]]
    resultSchema := .ctor "GrowSwitch.big" 2 #[.nat, .nat]
    native := fun _ => growSwitchDatum (Source.changeOrGrow false (.left 7))
    tags :=
      #["stress", "ownership", "reuse", "constructor", "delete", "boundary",
        "path-exclusion"]
    requiredLcnfForms :=
      #["cases", "oproj", "join", "fap", "dec", "del", "inc", "ctor", "return",
        "setTag", "oset", "jump", "isShared"]
    requiredExecutedLcnfForms :=
      #["cases", "oproj", "join", "isShared", "jump", "fap", "inc", "return", "dec",
        "del", "ctor"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "isShared", minimum := 1, maximum := some 1 },
        { form := "del", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 1, maximum := some 1 },
        { form := "setTag", minimum := 0, maximum := some 0 },
        { form := "oset", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace := some reuseGrowDeleteFormTrace
    provenance := firProvenance
      "Delete a unique constructor before allocating a larger replacement" },
  { id := "reuse-grow-delete-shared"
    entry := ``Source.changeOrGrowShared
    dependencies := #[``Source.changeOrGrow, ``Source.holdNat]
    args := #[.bool false, .ctor "GrowSwitch.left" 0 #[.nat 7]]
    argSchemas := #[.bool, .ctor "GrowSwitch.left" 0 #[.nat]]
    resultSchema := .ctor "Prod.mk" 0 #[
      .ctor "GrowSwitch.left" 0 #[.nat],
      .ctor "GrowSwitch.big" 2 #[.nat, .nat]]
    native := fun _ => growSwitchPairDatum
      (Source.changeOrGrowShared false (.left 7))
    tags :=
      #["stress", "ownership", "reuse", "constructor", "delete", "shared",
        "path-exclusion"]
    requiredLcnfForms :=
      #["inc", "fap", "cases", "join", "isShared", "jump", "del", "ctor", "return",
        "setTag", "oset"]
    requiredExecutedLcnfForms :=
      #["inc", "fap", "cases", "join", "isShared", "jump", "del", "ctor", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "isShared", minimum := 1, maximum := some 1 },
        { form := "del", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 2, maximum := some 2 },
        { form := "setTag", minimum := 0, maximum := some 0 },
        { form := "oset", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace := some reuseGrowDeleteSharedFormTrace
    provenance := firProvenance
      "Retain the original constructor while growing a shared replacement" },
  { id := "capture-17-list"
    entry := ``Source.capture17List
    dependencies := #[``Source.applyCaptureList]
    args := #[
      .nat 1, .nat 2, .nat 3, .nat 4, .nat 5, .nat 6, .nat 7, .nat 8, .nat 9,
      .nat 10, .nat 11, .nat 12, .nat 13, .nat 14, .nat 15, .nat 16, .nat 17,
      .nat 18]
    argSchemas := #[
      .nat, .nat, .nat, .nat, .nat, .nat, .nat, .nat, .nat,
      .nat, .nat, .nat, .nat, .nat, .nat, .nat, .nat, .nat]
    resultSchema := .seq .nat
    native := fun _ => natListDatum
      (Source.capture17List 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18)
    tags := #["stress", "closure", "capture", "boundary", "constructor"]
    requiredLcnfForms := #["pap", "fap", "fvar", "ctor", "return"]
    requiredExecutedLcnfForms := #["pap", "fap", "fvar", "ctor", "return"]
    provenance := leanCompileProvenance "tests/compile/closure_bug1.lean"
      "Pure list-valued adaptation retaining 17 captured values" },
  { id := "mixed-closure-capture-zero"
    entry := ``Source.captureMixedClosureZero
    dependencies := #[``Source.retainMixedClosureCapture]
    args := mixedClosureBaseArgs
    argSchemas := mixedClosureBaseArgSchemas
    resultSchema := .nat
    native := fun _ => .nat
      (Source.captureMixedClosureZero Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize 0xdeadbeef mixedClosureSingle mixedClosureDouble)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "mixed-layout", "object", "usize", "scalar", "float", "float32", "float64",
        "exact-bits", "heap", "ownership", "allocation", "release", "multiplicity",
        "zero-use"]
    requiredLcnfForms :=
      #["box", "pap", "fap", "dec", "return", "unbox", "ctor", "uset", "sset",
        "lit"]
    requiredExecutedLcnfForms :=
      #["box", "pap", "fap", "dec", "return", "lit", "ctor"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "box", minimum := 4, maximum := some 4 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 2, maximum := some 2 },
        { form := "dec", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 0, maximum := some 0 },
        { form := "ctor", minimum := 1, maximum := some 1 },
        { form := "uset", minimum := 0, maximum := some 0 },
        { form := "sset", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace := some mixedClosureZeroFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-bind", "admin:yield-done"]
    provenance := firProvenance
      "Retain a mixed-kind closure in an Option and recursively release it without invoking its body" },
  { id := "mixed-closure-capture-once"
    entry := ``Source.captureMixedClosure
    dependencies := #[``Source.applyMixedClosureCapture]
    args := mixedClosureOnceArgs
    argSchemas := mixedClosureOnceArgSchemas
    resultSchema := .nat
    native := fun _ => .nat
      (Source.captureMixedClosure Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize 0xdeadbeef mixedClosureSingle mixedClosureDouble 99)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "mixed-layout", "constructor", "projection", "object", "usize", "scalar",
        "float", "float32", "float64", "exact-bits", "heap", "ownership", "unique",
        "single-use", "multiplicity", "one-use", "unique-final-application"]
    requiredLcnfForms :=
      #["box", "pap", "fap", "fvar", "unbox", "dec", "ctor", "uset", "sset",
        "return", "oproj", "inc"]
    requiredExecutedLcnfForms :=
      #["box", "pap", "fap", "fvar", "unbox", "dec", "ctor", "uset", "sset",
        "return", "oproj", "inc"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "box", minimum := 4, maximum := some 4 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 2, maximum := some 2 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 5, maximum := some 5 },
        { form := "ctor", minimum := 1, maximum := some 1 },
        { form := "uset", minimum := 1, maximum := some 1 },
        { form := "sset", minimum := 3, maximum := some 3 },
        { form := "return", minimum := 4, maximum := some 4 },
        { form := "oproj", minimum := 1, maximum := some 1 },
        { form := "inc", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some mixedClosureOnceFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind", "admin:yield-done"]
    provenance := firProvenance
      "Consume one mixed-kind closure application and observe its argument projection" },
  { id := "mixed-closure-capture-twice"
    entry := ``Source.captureMixedClosureTwice
    dependencies := #[``Source.applyMixedClosureCaptureTwice]
    args := mixedClosureTwiceArgs
    argSchemas := mixedClosureTwiceArgSchemas
    resultSchema := .ctor "Prod.mk" 0 #[.nat, .nat]
    native := fun _ => natPairDatum
      (Source.captureMixedClosureTwice Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize 0xdeadbeef mixedClosureSingle mixedClosureDouble 17
        340282366920938463463374607431768211473)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "mixed-layout", "constructor", "projection", "object", "usize", "scalar",
        "float", "float32", "float64", "exact-bits", "heap", "ownership", "shared",
        "multiplicity", "repeated-application", "two-use",
        "shared-intermediate-application", "unique-final-application"]
    requiredLcnfForms :=
      #["box", "pap", "fap", "inc", "fvar", "unbox", "dec", "ctor", "uset",
        "sset", "return", "oproj"]
    requiredExecutedLcnfForms :=
      #["box", "pap", "fap", "inc", "fvar", "unbox", "dec", "ctor", "uset",
        "sset", "return", "oproj"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "box", minimum := 4, maximum := some 4 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 3, maximum := some 3 },
        { form := "inc", minimum := 3, maximum := some 3 },
        { form := "fvar", minimum := 2, maximum := some 2 },
        { form := "unbox", minimum := 8, maximum := some 8 },
        { form := "dec", minimum := 10, maximum := some 10 },
        { form := "ctor", minimum := 3, maximum := some 3 },
        { form := "uset", minimum := 2, maximum := some 2 },
        { form := "sset", minimum := 6, maximum := some 6 },
        { form := "return", minimum := 6, maximum := some 6 },
        { form := "oproj", minimum := 2, maximum := some 2 }]
    requiredExecutedLcnfFormTrace := some mixedClosureTwiceFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind", "admin:yield-done"]
    provenance := firProvenance
      "Apply one shared mixed-kind closure twice and preserve both argument projections" },
  { id := "mixed-closure-capture-thrice"
    entry := ``Source.captureMixedClosureThrice
    dependencies := #[``Source.applyMixedClosureCaptureThrice]
    args := mixedClosureThriceArgs
    argSchemas := mixedClosureThriceArgSchemas
    resultSchema := .ctor "Prod.mk" 0 #[.nat, .ctor "Prod.mk" 0 #[.nat, .nat]]
    native := fun _ => natTripleDatum
      (Source.captureMixedClosureThrice Source.largeNat mixedLayoutText mixedLayoutBytes
        Source.maxUSize 0xdeadbeef mixedClosureSingle mixedClosureDouble 17
        340282366920938463463374607431768211473 99)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "mixed-layout", "constructor", "projection", "object", "usize", "scalar",
        "float", "float32", "float64", "exact-bits", "heap", "ownership", "shared",
        "multiplicity", "repeated-application", "three-use",
        "shared-intermediate-application", "unique-final-application"]
    requiredLcnfForms :=
      #["box", "pap", "fap", "inc", "fvar", "unbox", "dec", "ctor", "uset",
        "sset", "return", "oproj"]
    requiredExecutedLcnfForms :=
      #["box", "pap", "fap", "inc", "fvar", "unbox", "dec", "ctor", "uset",
        "sset", "return", "oproj"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "box", minimum := 4, maximum := some 4 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 4, maximum := some 4 },
        { form := "inc", minimum := 4, maximum := some 4 },
        { form := "fvar", minimum := 3, maximum := some 3 },
        { form := "unbox", minimum := 12, maximum := some 12 },
        { form := "dec", minimum := 15, maximum := some 15 },
        { form := "ctor", minimum := 5, maximum := some 5 },
        { form := "uset", minimum := 3, maximum := some 3 },
        { form := "sset", minimum := 9, maximum := some 9 },
        { form := "return", minimum := 8, maximum := some 8 },
        { form := "oproj", minimum := 3, maximum := some 3 }]
    requiredExecutedLcnfFormTrace := some mixedClosureThriceFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind", "admin:yield-done"]
    provenance := firProvenance
      "Apply one mixed-kind closure twice while shared and once as its unique final use" },
  { id := "returned-byte-array-closure-unique-mutation"
    entry := ``Source.returnedByteArrayClosureUniqueMutation
    dependencies :=
      #[``Source.makeReturnedByteArrayMutator,
        ``Source.applyReturnedByteArrayMutator]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := .bytes
    native := fun _ => byteArrayDatum
      (Source.returnedByteArrayClosureUniqueMutation mixedLayoutBytes)
    tags :=
      #["stress", "closure", "closure-ownership", "capture",
        "partial-application", "application-shape", "returned-closure",
        "closure-return-boundary", "bytearray", "bytes", "external", "heap",
        "ownership", "unique", "unique-transfer", "unique-final-application",
        "consume", "mutation"]
    requiredLcnfForms :=
      #["fap", "pap", "return", "lit", "box", "fvar", "unbox", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "pap", "return", "lit", "box", "fvar", "unbox", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 4, maximum := some 4 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 5, maximum := some 5 },
        { form := "lit", minimum := 2, maximum := some 2 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace :=
      some returnedByteArrayClosureUniqueMutationFormTrace
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    provenance := firProvenance
      "Return a ByteArray-capturing closure, then transfer its unique capture into mutation" }]

end Fir.Validation.Corpus
