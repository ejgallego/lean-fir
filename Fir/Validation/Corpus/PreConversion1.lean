module

public import Fir.Validation.Corpus.Basic

/-! Validation cases: part 1 of 3 of `preConversionCases`, in corpus order. -/

public section

namespace Fir.Validation.Corpus

def preConversionCases1 : Array Case := #[
  { id := "lit-nat"
    entry := ``Source.litNat
    resultSchema := .nat
    native := fun _ => .nat Source.litNat
    tags := #["quick", "literal"]
    requiredLcnfForms := #["lit", "return"]
    requiredExecutedLcnfForms := #["lit", "return"]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-cache", "admin:yield-done"] },
  { id := "id-nat"
    entry := ``Source.idNat
    args := #[.nat 42]
    argSchemas := #[.nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.idNat 42)
    tags := #["quick", "borrowed"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"] },
  { id := "nat-immediate-max-roundtrip"
    entry := ``Source.idNat
    args := #[.nat 9223372036854775807]
    argSchemas := #[.nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.idNat 9223372036854775807)
    tags := #["stress", "nat", "roundtrip", "boundary", "immediate"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip the maximum tagged immediate natural without an external" },
  { id := "nat-heap-boundary-roundtrip"
    entry := ``Source.idNat
    args := #[.nat 9223372036854775808]
    argSchemas := #[.nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.idNat 9223372036854775808)
    tags := #["stress", "nat", "roundtrip", "boundary", "heap"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip the first heap natural without an external" },
  { id := "nat-multi-limb-roundtrip"
    entry := ``Source.idNat
    args := #[.nat 340282366920938463463374607431768211473]
    argSchemas := #[.nat]
    resultSchema := .nat
    native := fun _ =>
      .nat (Source.idNat 340282366920938463463374607431768211473)
    tags := #["stress", "nat", "roundtrip", "boundary", "heap", "multi-limb"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip 2^128 + 17 to exercise a multi-limb natural without an external" },
  { id := "branch-nat"
    entry := ``Source.branchNat
    args := #[.bool true]
    argSchemas := #[.bool]
    resultSchema := .nat
    native := fun _ => .nat (Source.branchNat true)
    tags := #["quick", "control-flow"]
    requiredLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfFormTrace := some branchFormTrace },
  { id := "branch-nat-false"
    entry := ``Source.branchNat
    args := #[.bool false]
    argSchemas := #[.bool]
    resultSchema := .nat
    native := fun _ => .nat (Source.branchNat false)
    tags := #["quick", "control-flow", "boundary"]
    requiredLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfFormTrace := some branchFormTrace },
  { id := "pair-first"
    entry := ``Source.pairFirst
    args := #[.ctor "Prod.mk" 0 #[.nat 41, .nat 42]]
    argSchemas := #[.ctor "Prod.mk" 0 #[.nat, .nat]]
    resultSchema := .nat
    native := fun _ => .nat (Source.pairFirst (41, 42))
    tags := #["quick", "constructor", "projection"]
    requiredLcnfForms := #["oproj", "inc", "return"]
    requiredExecutedLcnfForms := #["oproj", "inc", "return"] },
  { id := "direct-call"
    entry := ``Source.directCall
    dependencies := #[``Source.directTarget]
    args := #[.nat 41]
    argSchemas := #[.nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.directCall 41)
    tags := #["quick", "call"]
    requiredLcnfForms := #["fap", "return"]
    requiredExecutedLcnfForms := #["fap", "return"]
    requiredAdministrativeStepKinds := #["admin:yield-bind"] },
  { id := "captured-partial"
    entry := ``Source.capturedPartial
    dependencies := #[``Source.firstNat, ``Source.applyNat]
    args := #[.nat 40, .nat 2]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.capturedPartial 40 2)
    tags := #["quick", "closure", "partial-application"]
    requiredLcnfForms := #["pap", "fap", "return"]
    requiredExecutedLcnfForms := #["pap", "fap", "return"]
    requiredAdministrativeStepKinds := #["admin:invoke-value"] },
  { id := "captured-bool-partial-true"
    entry := ``Source.capturedBoolPartial
    dependencies := #[``Source.selectCapturedBool, ``Source.applyNat]
    args := #[.bool true, .nat 2]
    argSchemas := #[.bool, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.capturedBoolPartial true 2)
    tags := #[
      "quick", "bool", "closure", "partial-application", "scalar", "boundary"]
    requiredLcnfForms :=
      #["box", "pap", "fap", "fvar", "unbox", "cases", "lit", "dec", "return"]
    requiredExecutedLcnfForms :=
      #["box", "pap", "fap", "fvar", "unbox", "cases", "lit", "dec", "return"]
    requiredExecutedLcnfFormCounts := capturedBoolPartialFormCounts
    requiredExecutedLcnfFormTrace := some capturedBoolPartialFormTrace
    requiredAdministrativeStepKinds := capturedBoolPartialAdministrativeKinds
    provenance := firProvenance
      "Capture runner-supplied Bool true through the scalar entry ABI" },
  { id := "captured-bool-partial-false"
    entry := ``Source.capturedBoolPartial
    dependencies := #[``Source.selectCapturedBool, ``Source.applyNat]
    args := #[.bool false, .nat 2]
    argSchemas := #[.bool, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.capturedBoolPartial false 2)
    tags := #[
      "quick", "bool", "closure", "partial-application", "scalar", "boundary"]
    requiredLcnfForms :=
      #["box", "pap", "fap", "fvar", "unbox", "cases", "lit", "dec", "return"]
    requiredExecutedLcnfForms :=
      #["box", "pap", "fap", "fvar", "unbox", "cases", "lit", "dec", "return"]
    requiredExecutedLcnfFormCounts := capturedBoolPartialFormCounts
    requiredExecutedLcnfFormTrace := some capturedBoolPartialFormTrace
    requiredAdministrativeStepKinds := capturedBoolPartialAdministrativeKinds
    provenance := firProvenance
      "Capture runner-supplied Bool false through the scalar entry ABI" },
  exactCapturedFixedWidthEntryCase uint8CaseCodec
    "captured-uint8-partial-zero" ``Source.capturedUInt8Partial
    Source.capturedUInt8Partial 0 255
    #["uint8", "unsigned", "zero", "i32"]
    "Capture runner-supplied UInt8 zero through generic application and return it",
  exactCapturedFixedWidthEntryCase uint8CaseCodec
    "captured-uint8-partial-max" ``Source.capturedUInt8Partial
    Source.capturedUInt8Partial 255 0
    #["uint8", "unsigned", "maximum", "i32"]
    "Capture runner-supplied UInt8 maximum through generic application and return it",
  exactCapturedFixedWidthEntryCase uint16CaseCodec
    "captured-uint16-partial-zero" ``Source.capturedUInt16Partial
    Source.capturedUInt16Partial 0 65535
    #["uint16", "unsigned", "zero", "i32"]
    "Capture runner-supplied UInt16 zero through generic application and return it",
  exactCapturedFixedWidthEntryCase uint16CaseCodec
    "captured-uint16-partial-max" ``Source.capturedUInt16Partial
    Source.capturedUInt16Partial 65535 0
    #["uint16", "unsigned", "maximum", "i32"]
    "Capture runner-supplied UInt16 maximum through generic application and return it",
  exactCapturedFixedWidthEntryCase uint32CaseCodec
    "captured-uint32-partial-zero" ``Source.capturedUInt32Partial
    Source.capturedUInt32Partial 0 0xffffffff
    #["uint32", "unsigned", "zero", "i32"]
    "Capture runner-supplied UInt32 zero through generic application and return it",
  exactCapturedFixedWidthEntryCase uint32CaseCodec
    "captured-uint32-partial-max" ``Source.capturedUInt32Partial
    Source.capturedUInt32Partial 0xffffffff 0
    #["uint32", "unsigned", "maximum", "i32"]
    "Capture runner-supplied UInt32 maximum through generic application and return it",
  exactCapturedFixedWidthEntryCase uint64CaseCodec
    "captured-uint64-partial-zero" ``Source.capturedUInt64Partial
    Source.capturedUInt64Partial 0 0xffffffffffffffff
    #["uint64", "unsigned", "zero", "i64"]
    "Capture runner-supplied UInt64 zero through generic application and return it",
  exactCapturedFixedWidthEntryCase uint64CaseCodec
    "captured-uint64-partial-max" ``Source.capturedUInt64Partial
    Source.capturedUInt64Partial 0xffffffffffffffff 0
    #["uint64", "unsigned", "maximum", "i64"]
    "Capture runner-supplied UInt64 maximum through generic application and return it",
  exactCapturedFixedWidthEntryCase usizeCaseCodec
    "captured-usize-partial-zero" ``Source.capturedUSizePartial
    Source.capturedUSizePartial 0 Source.maxUSize
    #["usize", "unsigned", "zero", "i64", "semantic-lean64"]
    "Capture runner-supplied USize zero through generic application and return it",
  exactCapturedFixedWidthEntryCase usizeCaseCodec
    "captured-usize-partial-max" ``Source.capturedUSizePartial
    Source.capturedUSizePartial Source.maxUSize 0
    #["usize", "unsigned", "maximum", "i64", "semantic-lean64"]
    "Capture runner-supplied USize maximum through generic application and return it",
  { id := "recursive-traversal"
    entry := ``Source.recursiveTraversal
    dependencies := #[``Source.lastOr]
    args := #[natListDatum [10, 20, 12]]
    argSchemas := #[.seq .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.recursiveTraversal [10, 20, 12])
    tags := #["quick", "constructor", "recursion", "multiplicity"]
    requiredLcnfForms := #["cases", "oproj", "inc", "fap", "return"]
    requiredExecutedLcnfForms := #["cases", "oproj", "inc", "fap", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 4, maximum := some 4 },
        { form := "fap", minimum := 4, maximum := some 4 },
        { form := "oproj", minimum := 6, maximum := some 6 }]
    requiredExecutedLcnfFormTrace := some recursiveListFormTrace },
  { id := "recursive-empty"
    entry := ``Source.recursiveTraversal
    dependencies := #[``Source.lastOr]
    args := #[natListDatum []]
    argSchemas := #[.seq .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.recursiveTraversal [])
    tags := #["quick", "constructor", "recursion", "boundary", "path-exclusion"]
    requiredLcnfForms := #["cases", "oproj", "inc", "fap", "return"]
    requiredExecutedLcnfForms := #["cases", "inc", "fap", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 1, maximum := some 1 },
        { form := "oproj", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace := some recursiveEmptyFormTrace },
  { id := "local-tail"
    entry := ``Source.localTailControl
    dependencies := #[`Fir.Validation.Corpus.Source.localTailControl.loop]
    args := #[natListDatum [10, 20, 42]]
    argSchemas := #[.seq .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.localTailControl [10, 20, 42])
    tags := #["quick", "tail-control", "multiplicity"]
    requiredLcnfForms := #["cases", "oproj", "inc", "fap", "return"]
    requiredExecutedLcnfForms := #["cases", "oproj", "inc", "fap", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 4, maximum := some 4 },
        { form := "fap", minimum := 4, maximum := some 4 },
        { form := "oproj", minimum := 6, maximum := some 6 }]
    requiredExecutedLcnfFormTrace := some recursiveListFormTrace },
  { id := "large-nat"
    entry := ``Source.largeNat
    resultSchema := .nat
    native := fun _ => .nat Source.largeNat
    tags := #["quick", "literal", "boundary", "heap"]
    requiredLcnfForms := #["lit", "return"]
    requiredExecutedLcnfForms := #["lit", "return"]
    provenance := firProvenance "Natural larger than the tagged immediate range" },
  { id := "nat-list-roundtrip"
    entry := ``Source.idNatList
    args := #[natListDatum [0, Source.largeNat, 42]]
    argSchemas := #[.seq .nat]
    resultSchema := .seq .nat
    native := fun _ => natListDatum (Source.idNatList [0, Source.largeNat, 42])
    tags := #["quick", "constructor", "boundary", "heap", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance "Recursive value round-trip containing a heap natural" },
  { id := "generic-uint8-list-roundtrip"
    entry := ``Source.idUInt8List
    args := #[uint8ListDatum [0, 127, 255]]
    argSchemas := #[.seq (.boxed (.bits 8))]
    resultSchema := .seq (.boxed (.bits 8))
    native := fun _ => uint8ListDatum (Source.idUInt8List [0, 127, 255])
    tags := #["quick", "constructor", "list", "generic", "boxed", "uint8", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip UInt8 through List's generic object-valued head field" },
  { id := "generic-uint8-array-roundtrip"
    entry := ``Source.idUInt8Array
    args := #[uint8ArrayDatum #[0, 127, 255]]
    argSchemas := #[.array (.boxed (.bits 8))]
    resultSchema := .array (.boxed (.bits 8))
    native := fun _ => uint8ArrayDatum (Source.idUInt8Array #[0, 127, 255])
    tags := #["quick", "array", "generic", "boxed", "uint8", "roundtrip",
      "ownership"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip a nonempty generic Array with tagged boxed UInt8 elements" },
  { id := "generic-bool-array-empty-roundtrip"
    entry := ``Source.idBoolArray
    args := #[boolArrayDatum #[]]
    argSchemas := #[.array (.boxed .bool)]
    resultSchema := .array (.boxed .bool)
    native := fun _ => boolArrayDatum (Source.idBoolArray #[])
    tags := #["quick", "array", "generic", "boxed", "bool", "empty", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip an empty generic Array as a heap object rather than List.nil" },
  { id := "generic-float-array-roundtrip"
    entry := ``Source.idFloatArray
    args := #[floatArrayDatum #[genericContainerFloat]]
    argSchemas := #[.array (.boxed .float64)]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum (Source.idFloatArray #[genericContainerFloat])
    tags := #["quick", "array", "generic", "boxed", "float", "heap", "roundtrip",
      "bit-exact"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip a generic Array containing a heap-only bit-exact Float box" },
  { id := "generic-uint8-array-get"
    entry := ``Source.uint8ArrayGet
    args := #[uint8ArrayDatum #[0, 127, 255], .nat 2]
    argSchemas := #[.array (.boxed (.bits 8)), .nat]
    resultSchema := .bits 8
    native := fun _ =>
      .bits 8 (UInt64.ofNat (Source.uint8ArrayGet #[0, 127, 255] 2).toNat)
    tags := #["quick", "array", "generic", "boxed", "uint8", "projection",
      "ownership"]
    requiredLcnfForms := #["fap", "box", "dec", "unbox", "return", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "extern", "box", "dec", "unbox", "return"]
    requiredExternals := uint8ArrayGetExternalTrace
    requiredExecutedExternals := uint8ArrayGetExternalTrace
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts uint8ArrayGetExternalTrace
    requiredExecutedExternalTrace :=
      some uint8ArrayGetExternalTrace
    provenance := firProvenance
      "Read and unbox a UInt8 through Array generic object-valued storage" },
  { id := "generic-float-array-get-heap"
    entry := ``Source.floatArrayGet
    args := #[floatArrayDatum #[genericContainerFloat], .nat 0]
    argSchemas := #[.array (.boxed .float64), .nat]
    resultSchema := .float64
    native := fun _ => float64Datum
      (Source.floatArrayGet #[genericContainerFloat] 0)
    tags := #["stress", "array", "generic", "boxed", "float", "heap",
      "projection", "ownership", "bit-exact"]
    requiredLcnfForms := #["fap", "box", "unbox", "return", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "extern", "box", "unbox", "return"]
    requiredExternals := #[``instInhabitedFloat, ``Array.get!InternalBorrowed]
    requiredExecutedExternals :=
      #[``instInhabitedFloat, ``Array.get!InternalBorrowed]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts
        #[``instInhabitedFloat, ``Array.get!InternalBorrowed]
    requiredExecutedExternalTrace :=
      some #[``instInhabitedFloat, ``Array.get!InternalBorrowed]
    provenance := firProvenance
      "Read a heap Float box through Array.get!Internal and retain it past Array release" },
  { id := "generic-float-array-capacity-push"
    entry := ``Source.floatArrayWithCapacity
    args := #[.nat 4, .bits 64 genericContainerFloat.toBits]
    argSchemas := #[.nat, .float64]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum
      (Source.floatArrayWithCapacity 4 genericContainerFloat)
    tags := #["stress", "array", "generic", "boxed", "float", "heap",
      "capacity", "push", "ownership", "bit-exact"]
    requiredLcnfForms := #["fap", "extern", "box", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "box", "return"]
    requiredExternals := #[``Array.emptyWithCapacity, ``Array.push]
    requiredExecutedExternals := #[``Array.emptyWithCapacity, ``Array.push]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Array.emptyWithCapacity, ``Array.push]
    requiredExecutedExternalTrace := some #[``Array.emptyWithCapacity, ``Array.push]
    provenance := firProvenance
      "Allocate spare generic Array capacity and consume it with one heap Float push" },
  { id := "generic-float-array-usize"
    entry := ``Source.floatArrayUSize
    args := #[floatArrayDatum #[genericContainerFloat, genericArrayReplacementFloat]]
    argSchemas := #[.array (.boxed .float64)]
    resultSchema := .usize
    native := fun _ => .usize
      (Source.floatArrayUSize
        #[genericContainerFloat, genericArrayReplacementFloat]).toUInt64
    tags := #["stress", "array", "generic", "float", "usize", "size"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``Array.usize]
    requiredExecutedExternals := #[``Array.usize]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.usize]
    requiredExecutedExternalTrace := some #[``Array.usize]
    provenance := firProvenance
      "Read generic Array size directly through the unboxed USize runtime lane" },
  { id := "generic-float-array-uget-heap"
    entry := ``Source.floatArrayUGet
    args := #[floatArrayDatum #[genericContainerFloat], .usize 0]
    argSchemas := #[.array (.boxed .float64), .usize]
    resultSchema := .float64
    native := fun _ => float64Datum
      (Source.floatArrayUGet #[genericContainerFloat] 0)
    tags := #["stress", "array", "generic", "boxed", "float", "heap",
      "usize", "projection", "ownership", "bit-exact"]
    requiredLcnfForms := #["cases", "fap", "extern", "unbox", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "fap", "extern", "unbox", "return"]
    requiredExternals :=
      #[``USize.toNat, ``Array.size, ``Nat.decLt, ``Array.ugetBorrowed]
    requiredExecutedExternals :=
      #[``USize.toNat, ``Array.size, ``Nat.decLt, ``Array.ugetBorrowed]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts
      #[``USize.toNat, ``Array.size, ``Nat.decLt, ``Array.ugetBorrowed]
    requiredExecutedExternalTrace :=
      some #[``USize.toNat, ``Array.size, ``Nat.decLt, ``Array.ugetBorrowed]
    provenance := firProvenance
      "Read a heap Float box through the proof-carrying USize Array access path" },
  { id := "generic-float-array-uset-unique"
    entry := ``Source.floatArrayUSetUnique
    args := #[floatArrayDatum #[genericContainerFloat], .usize 0,
      .bits 64 genericArrayReplacementFloat.toBits]
    argSchemas := #[.array (.boxed .float64), .usize, .float64]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum
      (Source.floatArrayUSetUnique #[genericContainerFloat] 0
        genericArrayReplacementFloat)
    tags := #["stress", "array", "generic", "boxed", "float", "heap",
      "usize", "mutation", "ownership", "unique", "bit-exact"]
    requiredLcnfForms := #["cases", "fap", "extern", "box", "return"]
    requiredExecutedLcnfForms := #["cases", "fap", "extern", "box", "return"]
    requiredExternals :=
      #[``USize.toNat, ``Array.size, ``Nat.decLt, ``Array.uset]
    requiredExecutedExternals :=
      #[``USize.toNat, ``Array.size, ``Nat.decLt, ``Array.uset]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts
      #[``USize.toNat, ``Array.size, ``Nat.decLt, ``Array.uset]
    requiredExecutedExternalTrace :=
      some #[``USize.toNat, ``Array.size, ``Nat.decLt, ``Array.uset]
    provenance := firProvenance
      "Replace a heap Float through proof-carrying USize Array mutation" },
  { id := "generic-uint8-array-set-unique"
    entry := ``Source.uint8ArraySetUnique
    args := #[uint8ArrayDatum #[0, 127, 128, 42]]
    argSchemas := #[.array (.boxed (.bits 8))]
    resultSchema := .array (.boxed (.bits 8))
    native := fun _ =>
      uint8ArrayDatum (Source.uint8ArraySetUnique #[0, 127, 128, 42])
    tags := #["stress", "array", "generic", "boxed", "uint8", "mutation",
      "ownership", "unique"]
    requiredLcnfForms := #["lit", "box", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["lit", "box", "fap", "extern", "return"]
    requiredExternals := #[``Array.set!]
    requiredExecutedExternals := #[``Array.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.set!]
    requiredExecutedExternalTrace := some #[``Array.set!]
    provenance := firProvenance
      "Mutate a uniquely owned generic Array through Array.set!" },
  { id := "generic-uint8-array-set-shared"
    entry := ``Source.uint8ArraySetShared
    args := #[uint8ArrayDatum #[0, 127, 128, 42]]
    argSchemas := #[.array (.boxed (.bits 8))]
    resultSchema := .ctor "Prod.mk" 0
      #[.array (.boxed (.bits 8)), .array (.boxed (.bits 8))]
    native := fun _ =>
      uint8ArrayPairDatum (Source.uint8ArraySetShared #[0, 127, 128, 42])
    tags := #["stress", "array", "generic", "boxed", "uint8", "mutation",
      "ownership", "shared", "copy-on-write"]
    requiredLcnfForms := #["lit", "box", "inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms :=
      #["lit", "box", "inc", "fap", "extern", "ctor", "return"]
    requiredExternals := #[``Array.set!]
    requiredExecutedExternals := #[``Array.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.set!]
    requiredExecutedExternalTrace := some #[``Array.set!]
    provenance := firProvenance
      "Copy a shared generic Array while preserving its original alias through Array.set!" },
  { id := "generic-float-array-set-unique"
    entry := ``Source.floatArraySetUnique
    args := #[floatArrayDatum #[genericContainerFloat],
      .bits 64 genericArrayReplacementFloat.toBits]
    argSchemas := #[.array (.boxed .float64), .float64]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum
      (Source.floatArraySetUnique #[genericContainerFloat] genericArrayReplacementFloat)
    tags := #["stress", "array", "generic", "boxed", "float", "heap", "mutation",
      "ownership", "unique", "bit-exact"]
    requiredLcnfForms := #["lit", "box", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["lit", "box", "fap", "extern", "return"]
    requiredExternals := #[``Array.set!]
    requiredExecutedExternals := #[``Array.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.set!]
    requiredExecutedExternalTrace := some #[``Array.set!]
    provenance := firProvenance
      "Transfer a heap Float box into a uniquely owned Array without changing its bits" },
  { id := "generic-float-array-set-shared"
    entry := ``Source.floatArraySetShared
    args := #[floatArrayDatum #[genericContainerFloat],
      .bits 64 genericArrayReplacementFloat.toBits]
    argSchemas := #[.array (.boxed .float64), .float64]
    resultSchema := .ctor "Prod.mk" 0
      #[.array (.boxed .float64), .array (.boxed .float64)]
    native := fun _ => floatArrayPairDatum
      (Source.floatArraySetShared #[genericContainerFloat]
        genericArrayReplacementFloat)
    tags := #["stress", "array", "generic", "boxed", "float", "heap", "mutation",
      "ownership", "shared", "copy-on-write", "bit-exact"]
    requiredLcnfForms := #["lit", "box", "inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms :=
      #["lit", "box", "inc", "fap", "extern", "ctor", "return"]
    requiredExternals := #[``Array.set!]
    requiredExecutedExternals := #[``Array.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.set!]
    requiredExecutedExternalTrace := some #[``Array.set!]
    provenance := firProvenance
      "Copy a shared Float Array with exact heap-box retention and replacement bits" },
  { id := "repeated-byte-array-child-array-set-shared"
    entry := ``Source.repeatedByteArrayChildArraySetShared
    args := #[.ctor "RepeatedByteArrayChildArrayInput.mk" 0 #[
        .bytes #[0, 127, 128, 255],
        .seq #[.bytes #[0, 127, 128, 255], .bytes #[0, 127, 128, 255]]],
      .bytes #[255, 1, 2, 3]]
    argSchemas := #[.ctor "RepeatedByteArrayChildArrayInput.mk" 0
      #[.bytes, .array .bytes], .bytes]
    nestedArgumentAliases := #[
      { source := { argument := 0, children := #[0] }
        target := { argument := 0, children := #[1, 0] } },
      { source := { argument := 0, children := #[0] }
        target := { argument := 0, children := #[1, 1] } }]
    resultSchema := .ctor "Prod.mk" 0 #[.array .bytes,
      .ctor "Prod.mk" 0 #[.array .bytes, .bytes]]
    native := fun _ => byteArrayArrayArrayByteArrayDatum
      (let shared : ByteArray := ⟨#[0, 127, 128, 255]⟩
       Source.repeatedByteArrayChildArraySetShared
         { outside := shared, values := #[shared, shared] }
         ⟨#[255, 1, 2, 3]⟩)
    tags := #["stress", "array", "generic", "bytearray", "bytes", "heap",
      "mutation", "ownership", "shared", "copy-on-write", "repeated-alias",
      "repeated-child-alias", "outside-alias", "nested-argument-alias",
      "release-fidelity"]
    requiredLcnfForms := #["oproj", "join", "lit", "inc", "fap", "ctor",
      "return", "cases", "oset", "jump", "isShared", "dec", "extern"]
    requiredExecutedLcnfForms := #["oproj", "join", "isShared", "cases",
      "jump", "lit", "inc", "fap", "extern", "oset", "ctor", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "oproj", minimum := 2, maximum := some 2 },
        { form := "join", minimum := 2, maximum := some 2 },
        { form := "isShared", minimum := 1, maximum := some 1 },
        { form := "cases", minimum := 2, maximum := some 2 },
        { form := "jump", minimum := 2, maximum := some 2 },
        { form := "lit", minimum := 2, maximum := some 2 },
        { form := "inc", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 2, maximum := some 2 },
        { form := "extern", minimum := 2, maximum := some 2 },
        { form := "oset", minimum := 2, maximum := some 2 },
        { form := "ctor", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some
      #["oproj", "oproj", "join", "isShared", "cases", "jump", "lit",
        "inc", "fap", "extern", "lit", "fap", "extern", "join", "cases",
        "oset", "oset", "jump", "ctor", "return"]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-bind", "admin:yield-done"]
    requiredExternals := #[``Array.set!, ``ByteArray.set!]
    requiredExecutedExternals := #[``Array.set!, ``ByteArray.set!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Array.set!, ``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``Array.set!, ``ByteArray.set!]
    provenance := firProvenance
      "Retain a repeated ByteArray child through shared Array replacement before mutating its outside alias" },
  { id := "generic-float-array-push-unique"
    entry := ``Source.floatArrayPushUnique
    args := #[floatArrayDatum #[genericContainerFloat],
      .bits 64 genericArrayReplacementFloat.toBits]
    argSchemas := #[.array (.boxed .float64), .float64]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum
      (Source.floatArrayPushUnique #[genericContainerFloat]
        genericArrayReplacementFloat)
    tags := #["stress", "array", "generic", "boxed", "float", "heap", "push",
      "ownership", "unique", "bit-exact"]
    requiredLcnfForms := #["box", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["box", "fap", "extern", "return"]
    requiredExternals := #[``Array.push]
    requiredExecutedExternals := #[``Array.push]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.push]
    requiredExecutedExternalTrace := some #[``Array.push]
    provenance := firProvenance
      "Grow an exclusive full Float Array while transferring both heap boxes" },
  { id := "generic-float-array-push-shared"
    entry := ``Source.floatArrayPushShared
    args := #[floatArrayDatum #[genericContainerFloat],
      .bits 64 genericArrayReplacementFloat.toBits]
    argSchemas := #[.array (.boxed .float64), .float64]
    resultSchema := .ctor "Prod.mk" 0
      #[.array (.boxed .float64), .array (.boxed .float64)]
    native := fun _ => floatArrayPairDatum
      (Source.floatArrayPushShared #[genericContainerFloat]
        genericArrayReplacementFloat)
    tags := #["stress", "array", "generic", "boxed", "float", "heap", "push",
      "ownership", "shared", "copy-on-write", "bit-exact"]
    requiredLcnfForms := #["box", "inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms :=
      #["box", "inc", "fap", "extern", "ctor", "return"]
    requiredExternals := #[``Array.push]
    requiredExecutedExternals := #[``Array.push]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.push]
    requiredExecutedExternalTrace := some #[``Array.push]
    provenance := firProvenance
      "Copy a shared Float Array while retaining its heap element and appending another" },
  { id := "generic-float-array-pop-unique"
    entry := ``Source.floatArrayPopUnique
    args := #[floatArrayDatum #[genericContainerFloat, genericArrayReplacementFloat]]
    argSchemas := #[.array (.boxed .float64)]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum
      (Source.floatArrayPopUnique #[genericContainerFloat, genericArrayReplacementFloat])
    tags := #["stress", "array", "generic", "boxed", "float", "heap", "pop",
      "ownership", "unique", "bit-exact"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``Array.pop]
    requiredExecutedExternals := #[``Array.pop]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.pop]
    requiredExecutedExternalTrace := some #[``Array.pop]
    provenance := firProvenance
      "Shrink an exclusive Float Array and recursively release its removed heap box" },
  { id := "generic-float-array-pop-shared"
    entry := ``Source.floatArrayPopShared
    args := #[floatArrayDatum #[genericContainerFloat, genericArrayReplacementFloat]]
    argSchemas := #[.array (.boxed .float64)]
    resultSchema := .ctor "Prod.mk" 0
      #[.array (.boxed .float64), .array (.boxed .float64)]
    native := fun _ => floatArrayPairDatum
      (Source.floatArrayPopShared
        #[genericContainerFloat, genericArrayReplacementFloat])
    tags := #["stress", "array", "generic", "boxed", "float", "heap", "pop",
      "ownership", "shared", "copy-on-write", "bit-exact"]
    requiredLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExternals := #[``Array.pop]
    requiredExecutedExternals := #[``Array.pop]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.pop]
    requiredExecutedExternalTrace := some #[``Array.pop]
    provenance := firProvenance
      "Copy a shared Float Array prefix while the original retains its removed heap box" },
  { id := "generic-float-array-replicate-heap"
    entry := ``Source.floatArrayReplicate
    args := #[.nat 3, .bits 64 genericContainerFloat.toBits]
    argSchemas := #[.nat, .float64]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum
      (Source.floatArrayReplicate 3 genericContainerFloat)
    tags := #["stress", "array", "generic", "boxed", "float", "heap",
      "replicate", "ownership", "multiplicity", "bit-exact"]
    requiredLcnfForms := #["box", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["box", "fap", "extern", "return"]
    requiredExternals := #[``Array.replicate]
    requiredExecutedExternals := #[``Array.replicate]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.replicate]
    requiredExecutedExternalTrace := some #[``Array.replicate]
    provenance := firProvenance
      "Replicate one heap Float box into three independently owned Array slots" },
  { id := "generic-float-array-replicate-empty"
    entry := ``Source.floatArrayReplicate
    args := #[.nat 0, .bits 64 genericContainerFloat.toBits]
    argSchemas := #[.nat, .float64]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum
      (Source.floatArrayReplicate 0 genericContainerFloat)
    tags := #["stress", "array", "generic", "boxed", "float", "heap",
      "replicate", "empty", "ownership", "release", "bit-exact"]
    requiredLcnfForms := #["box", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["box", "fap", "extern", "return"]
    requiredExternals := #[``Array.replicate]
    requiredExecutedExternals := #[``Array.replicate]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.replicate]
    requiredExecutedExternalTrace := some #[``Array.replicate]
    provenance := firProvenance
      "Consume an unused heap Float box when replicating an empty Array" },
  { id := "generic-float-array-swap-unique"
    entry := ``Source.floatArraySwapUnique
    args := #[floatArrayDatum #[genericContainerFloat, genericArrayReplacementFloat]]
    argSchemas := #[.array (.boxed .float64)]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum
      (Source.floatArraySwapUnique
        #[genericContainerFloat, genericArrayReplacementFloat])
    tags := #["stress", "array", "generic", "boxed", "float", "heap",
      "swap", "ownership", "unique", "bit-exact"]
    requiredLcnfForms := #["cases", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["cases", "fap", "extern", "return"]
    requiredExternals := #[``Array.size, ``Nat.decLt, ``Array.swap]
    requiredExecutedExternals := #[``Array.size, ``Nat.decLt, ``Array.swap]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Array.size, ``Nat.decLt, ``Array.swap]
    requiredExecutedExternalTrace :=
      some #[``Array.size, ``Nat.decLt, ``Array.swap]
    provenance := firProvenance
      "Swap two heap Float slots in an exclusive Array without changing ownership" },
  { id := "generic-float-array-swap-shared"
    entry := ``Source.floatArraySwapShared
    args := #[floatArrayDatum #[genericContainerFloat, genericArrayReplacementFloat]]
    argSchemas := #[.array (.boxed .float64)]
    resultSchema := .ctor "Prod.mk" 0
      #[.array (.boxed .float64), .array (.boxed .float64)]
    native := fun _ => floatArrayPairDatum
      (Source.floatArraySwapShared
        #[genericContainerFloat, genericArrayReplacementFloat])
    tags := #["stress", "array", "generic", "boxed", "float", "heap",
      "swap", "ownership", "shared", "copy-on-write", "bit-exact"]
    requiredLcnfForms := #["cases", "inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "inc", "fap", "extern", "ctor", "return"]
    requiredExternals := #[``Array.size, ``Nat.decLt, ``Array.swap]
    requiredExecutedExternals := #[``Array.size, ``Nat.decLt, ``Array.swap]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Array.size, ``Nat.decLt, ``Array.swap]
    requiredExecutedExternalTrace :=
      some #[``Array.size, ``Nat.decLt, ``Array.swap]
    provenance := firProvenance
      "Copy and swap a shared Float Array while retaining both heap elements" },
  { id := "generic-float-list-to-array"
    entry := ``Source.floatListToArray
    args := #[floatListDatum [genericContainerFloat, genericArrayReplacementFloat]]
    argSchemas := #[.seq (.boxed .float64)]
    resultSchema := .array (.boxed .float64)
    native := fun _ => floatArrayDatum
      (Source.floatListToArray
        [genericContainerFloat, genericArrayReplacementFloat])
    tags := #["stress", "array", "list", "generic", "boxed", "float", "heap",
      "conversion", "ownership", "bit-exact"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``Array.mk]
    requiredExecutedExternals := #[``Array.mk]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.mk]
    requiredExecutedExternalTrace := some #[``Array.mk]
    provenance := firProvenance
      "Consume a List spine while transferring its heap Float elements into an Array" },
  { id := "generic-float-list-to-array-shared"
    entry := ``Source.floatListToArrayShared
    args := #[floatListDatum [genericContainerFloat, genericArrayReplacementFloat]]
    argSchemas := #[.seq (.boxed .float64)]
    resultSchema := .ctor "Prod.mk" 0
      #[.seq (.boxed .float64), .array (.boxed .float64)]
    native := fun _ => floatListArrayPairDatum
      (Source.floatListToArrayShared
        [genericContainerFloat, genericArrayReplacementFloat])
    tags := #["stress", "array", "list", "generic", "boxed", "float", "heap",
      "conversion", "ownership", "shared", "bit-exact"]
    requiredLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExternals := #[``Array.mk]
    requiredExecutedExternals := #[``Array.mk]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.mk]
    requiredExecutedExternalTrace := some #[``Array.mk]
    provenance := firProvenance
      "Preserve a shared List while copying its heap Float elements into an Array" },
  { id := "generic-float-array-to-list"
    entry := ``Source.floatArrayToList
    args := #[floatArrayDatum #[genericContainerFloat, genericArrayReplacementFloat]]
    argSchemas := #[.array (.boxed .float64)]
    resultSchema := .seq (.boxed .float64)
    native := fun _ => floatListDatum
      (Source.floatArrayToList
        #[genericContainerFloat, genericArrayReplacementFloat])
    tags := #["stress", "array", "list", "generic", "boxed", "float", "heap",
      "conversion", "ownership", "bit-exact"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``Array.toList]
    requiredExecutedExternals := #[``Array.toList]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.toList]
    requiredExecutedExternalTrace := some #[``Array.toList]
    provenance := firProvenance
      "Consume an Array while transferring its heap Float elements into a List spine" },
  { id := "generic-float-array-to-list-shared"
    entry := ``Source.floatArrayToListShared
    args := #[floatArrayDatum #[genericContainerFloat, genericArrayReplacementFloat]]
    argSchemas := #[.array (.boxed .float64)]
    resultSchema := .ctor "Prod.mk" 0
      #[.array (.boxed .float64), .seq (.boxed .float64)]
    native := fun _ => floatArrayListPairDatum
      (Source.floatArrayToListShared
        #[genericContainerFloat, genericArrayReplacementFloat])
    tags := #["stress", "array", "list", "generic", "boxed", "float", "heap",
      "conversion", "ownership", "shared", "bit-exact"]
    requiredLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExternals := #[``Array.toList]
    requiredExecutedExternals := #[``Array.toList]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``Array.toList]
    requiredExecutedExternalTrace := some #[``Array.toList]
    provenance := firProvenance
      "Preserve a shared Array while copying its heap Float elements into a List" },
  { id := "generic-uint8-list-head"
    entry := ``Source.firstUInt8List
    args := #[uint8ListDatum [255, 1]]
    argSchemas := #[.seq (.boxed (.bits 8))]
    resultSchema := .bits 8
    native := fun _ => .bits 8 (UInt64.ofNat (Source.firstUInt8List [255, 1]).toNat)
    tags := #["quick", "constructor", "list", "generic", "boxed", "uint8", "projection"]
    requiredLcnfForms := #["cases", "oproj", "unbox", "return"]
    requiredExecutedLcnfForms := #["cases", "oproj", "unbox", "return"]
    provenance := firProvenance
      "Project and unbox a tagged UInt8 from List's generic head field" },
  { id := "generic-bool-list-head"
    entry := ``Source.firstBoolList
    args := #[boolListDatum [true, false]]
    argSchemas := #[.seq (.boxed .bool)]
    resultSchema := .bool
    native := fun _ => .bool (Source.firstBoolList [true, false])
    tags := #["quick", "constructor", "list", "generic", "boxed", "bool", "projection"]
    requiredLcnfForms := #["cases", "oproj", "unbox", "return"]
    requiredExecutedLcnfForms := #["cases", "oproj", "unbox", "return"]
    provenance := firProvenance
      "Project and unbox a Boolean through the generic UInt8 object path" },
  { id := "generic-float-list-head"
    entry := ``Source.firstFloatList
    args := #[floatListDatum [genericContainerFloat]]
    argSchemas := #[.seq (.boxed .float64)]
    resultSchema := .float64
    native := fun _ => float64Datum (Source.firstFloatList [genericContainerFloat])
    tags := #["quick", "constructor", "list", "generic", "boxed", "float", "projection",
      "bit-exact"]
    requiredLcnfForms := #["cases", "oproj", "unbox", "return"]
    requiredExecutedLcnfForms := #["cases", "oproj", "unbox", "return"]
    provenance := firProvenance
      "Project a heap-only bit-exact Float box from List's generic head field" },
  { id := "generic-option-bool-read"
    entry := ``Source.optionBoolValue
    args := #[.ctor "Option.some" 1 #[.bool true]]
    argSchemas := #[.ctor "Option.some" 1 #[.boxed .bool]]
    resultSchema := .bool
    native := fun _ => .bool (Source.optionBoolValue (some true))
    tags := #["quick", "constructor", "option", "generic", "boxed", "bool", "projection"]
    requiredLcnfForms := #["cases", "oproj", "unbox", "return"]
    requiredExecutedLcnfForms := #["cases", "oproj", "unbox", "return"]
    provenance := firProvenance
      "Read a Boolean from Option's generic object-valued payload field" },
  { id := "generic-option-uint64-build"
    entry := ``Source.someUInt64
    args := #[.bits 64 0xffffffffffffffff]
    argSchemas := #[.bits 64]
    resultSchema := .ctor "Option.some" 1 #[.boxed (.bits 64)]
    native := fun _ => .ctor "Option.some" 1 #[.bits 64 0xffffffffffffffff]
    tags := #["quick", "constructor", "option", "generic", "boxed", "uint64", "heap"]
    requiredLcnfForms := #["box", "ctor", "return"]
    requiredExecutedLcnfForms := #["box", "ctor", "return"]
    provenance := firProvenance
      "Construct Option.some with a heap-boxed maximal UInt64 payload" },
  { id := "generic-discard-boxed-uint64-small"
    entry := ``Source.roundTripBoxedUInt64
    dependencies := #[``Source.passBoxedGeneric]
    args := #[.bits 64 41]
    argSchemas := #[.bits 64]
    resultSchema := .bits 64
    native := fun _ => .bits 64 (Source.roundTripBoxedUInt64 41)
    tags := #["quick", "scalar", "generic", "boxed", "uint64", "heap", "ownership"]
    requiredLcnfForms := #["box", "dec", "fap", "inc", "unbox", "return"]
    requiredExecutedLcnfForms := #["box", "dec", "fap", "inc", "unbox", "return"]
    requiredExecutedLcnfFormCounts := boxedOwnedScalarReleaseFormCounts
    requiredExecutedLcnfFormTrace := some boxedOwnedScalarReleaseFormTrace
    provenance := firProvenance
      "Round-trip a small boxed UInt64 through a generic call and release both references" },
  { id := "generic-discard-boxed-uint64-max"
    entry := ``Source.roundTripBoxedUInt64
    dependencies := #[``Source.passBoxedGeneric]
    args := #[.bits 64 0xffffffffffffffff]
    argSchemas := #[.bits 64]
    resultSchema := .bits 64
    native := fun _ => .bits 64 (Source.roundTripBoxedUInt64 0xffffffffffffffff)
    tags := #["stress", "scalar", "generic", "boxed", "uint64", "heap", "ownership"]
    requiredLcnfForms := #["box", "dec", "fap", "inc", "unbox", "return"]
    requiredExecutedLcnfForms := #["box", "dec", "fap", "inc", "unbox", "return"]
    requiredExecutedLcnfFormCounts := boxedOwnedScalarReleaseFormCounts
    requiredExecutedLcnfFormTrace := some boxedOwnedScalarReleaseFormTrace
    provenance := firProvenance
      "Round-trip a maximal boxed UInt64 through a generic call and release both references" },
  { id := "generic-discard-boxed-usize-small"
    entry := ``Source.roundTripBoxedUSize
    dependencies := #[``Source.passBoxedGeneric]
    args := #[.usize 41]
    argSchemas := #[.usize]
    resultSchema := .usize
    native := fun _ => .usize (UInt64.ofNat (Source.roundTripBoxedUSize 41).toNat)
    tags := #["quick", "scalar", "generic", "boxed", "usize", "heap", "ownership"]
    requiredLcnfForms := #["box", "dec", "fap", "inc", "unbox", "return"]
    requiredExecutedLcnfForms := #["box", "dec", "fap", "inc", "unbox", "return"]
    requiredExecutedLcnfFormCounts := boxedOwnedScalarReleaseFormCounts
    requiredExecutedLcnfFormTrace := some boxedOwnedScalarReleaseFormTrace
    provenance := firProvenance
      "Round-trip a small boxed USize through a generic call and release both references" },
  { id := "generic-discard-boxed-usize-max"
    entry := ``Source.roundTripBoxedUSize
    dependencies := #[``Source.passBoxedGeneric]
    args := #[.usize (UInt64.ofNat Source.maxUSize.toNat)]
    argSchemas := #[.usize]
    resultSchema := .usize
    native := fun _ =>
      .usize (UInt64.ofNat (Source.roundTripBoxedUSize Source.maxUSize).toNat)
    tags := #["stress", "scalar", "generic", "boxed", "usize", "heap", "ownership"]
    requiredLcnfForms := #["box", "dec", "fap", "inc", "unbox", "return"]
    requiredExecutedLcnfForms := #["box", "dec", "fap", "inc", "unbox", "return"]
    requiredExecutedLcnfFormCounts := boxedOwnedScalarReleaseFormCounts
    requiredExecutedLcnfFormTrace := some boxedOwnedScalarReleaseFormTrace
    provenance := firProvenance
      "Round-trip a maximal boxed USize through a generic call and release both references" },
  { id := "generic-except-float-build"
    entry := ``Source.okFloat
    args := #[float64Datum genericContainerFloat]
    argSchemas := #[.float64]
    resultSchema := .ctor "Except.ok" 1 #[.boxed .float64]
    native := fun _ => .ctor "Except.ok" 1 #[float64Datum genericContainerFloat]
    tags := #["quick", "constructor", "except", "generic", "boxed", "float", "heap",
      "bit-exact"]
    requiredLcnfForms := #["box", "ctor", "return"]
    requiredExecutedLcnfForms := #["box", "ctor", "return"]
    provenance := firProvenance
      "Construct Except.ok with a heap-only bit-exact Float payload" },
  { id := "nat-list-nonempty"
    entry := ``Source.classifyNatList
    args := #[natListDatum [0, Source.largeNat, 42]]
    argSchemas := #[.seq .nat]
    resultSchema := .bits 64
    native := fun _ => .bits 64 (Source.classifyNatList [0, Source.largeNat, 42])
    tags := #["quick", "constructor", "control-flow", "boundary", "heap"]
    requiredLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfFormTrace := some branchFormTrace
    provenance := firProvenance "Nonempty constructor case over an initial heap graph" },
  { id := "nat-list-nonempty-bool"
    entry := ``Source.hasNatListElements
    args := #[natListDatum [0, Source.largeNat, 42]]
    argSchemas := #[.seq .nat]
    resultSchema := .bool
    native := fun _ => .bool (Source.hasNatListElements [0, Source.largeNat, 42])
    tags := #["quick", "constructor", "control-flow", "boundary", "heap", "bool"]
    requiredLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfFormTrace := some branchFormTrace
    provenance := firProvenance "Boolean result from a nonempty initial heap graph" },
  { id := "nat-list-empty-bool"
    entry := ``Source.hasNatListElements
    args := #[natListDatum []]
    argSchemas := #[.seq .nat]
    resultSchema := .bool
    native := fun _ => .bool (Source.hasNatListElements [])
    tags := #["quick", "constructor", "control-flow", "empty", "bool"]
    requiredLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfFormTrace := some branchFormTrace
    provenance := firProvenance "Scalar false result from the empty list constructor" },
  { id := "unicode-string-roundtrip"
    entry := ``Source.idString
    args := #[.string "hello α_world_β"]
    argSchemas := #[.string]
    resultSchema := .string
    native := fun _ => .string (Source.idString "hello α_world_β")
    tags := #["quick", "string", "unicode", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := leanCompileProvenance "tests/compile/str.lean"
      "Unicode fixture adapted to a pure source-level identity" },
  { id := "empty-string-roundtrip"
    entry := ``Source.idString
    args := #[.string ""]
    argSchemas := #[.string]
    resultSchema := .string
    native := fun _ => .string (Source.idString "")
    tags := #["stress", "string", "empty", "roundtrip", "boundary"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip the empty String heap representation without an external" },
  { id := "nul-nonbmp-string-roundtrip"
    entry := ``Source.idString
    args := #[.string "\u0000é😀"]
    argSchemas := #[.string]
    resultSchema := .string
    native := fun _ => .string (Source.idString "\u0000é😀")
    tags := #["stress", "string", "unicode", "nul", "non-bmp", "roundtrip",
      "boundary"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip embedded NUL and non-BMP UTF-8 without an external" },
  { id := "string-length-empty"
    entry := ``Source.stringLength
    args := #[.string ""]
    argSchemas := #[.string]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringLength "")
    tags := #["stress", "string", "unicode", "measurement", "length", "empty",
      "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.length]
    requiredExecutedExternals := #[``String.Internal.length]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.length]
    requiredExecutedExternalTrace := some #[``String.Internal.length]
    provenance := firProvenance
      "Measure zero Unicode scalar values in the empty String heap object" }]

end Fir.Validation.Corpus
