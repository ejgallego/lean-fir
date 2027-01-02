module

public import Fir.Validation.Corpus.Basic

/-! Validation cases: part 2 of 4 of `postConversionCases`, in corpus order. -/

public section

namespace Fir.Validation.Corpus

def postConversionCases2 : Array Case := #[
  { id := "returned-byte-array-closure-shared-mutation"
    entry := ``Source.returnedByteArrayClosureSharedMutation
    dependencies :=
      #[``Source.makeReturnedByteArrayMutator,
        ``Source.applyReturnedByteArrayMutator]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.returnedByteArrayClosureSharedMutation mixedLayoutBytes)
    tags :=
      #["stress", "closure", "closure-ownership", "capture",
        "partial-application", "application-shape", "returned-closure",
        "closure-return-boundary", "bytearray", "bytes", "external", "heap",
        "ownership", "shared", "outside-alias", "retain", "consume",
        "mutation", "copy-on-write", "allocation"]
    requiredLcnfForms :=
      #["inc", "fap", "pap", "return", "lit", "box", "fvar", "unbox",
        "extern", "ctor"]
    requiredExecutedLcnfForms :=
      #["inc", "fap", "pap", "return", "lit", "box", "fvar", "unbox",
        "extern", "ctor"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "inc", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 4, maximum := some 4 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 5, maximum := some 5 },
        { form := "lit", minimum := 2, maximum := some 2 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace :=
      some returnedByteArrayClosureSharedMutationFormTrace
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    provenance := firProvenance
      "Return a ByteArray-capturing closure, then mutate while preserving an outside alias" },
  { id := "aggregate-erased-before-closure-application"
    entry := ``Source.aggregateErasedBeforeClosureApplication
    dependencies :=
      #[``Source.mkErasedNestedCaptureOwner,
        ``Source.makeErasedNestedCaptureMutator,
        ``Source.applyErasedNestedCaptureMutator]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := .bytes
    native := fun _ => byteArrayDatum
      (Source.aggregateErasedBeforeClosureApplication mixedLayoutBytes)
    tags :=
      #["stress", "aggregate", "aggregate-erasure", "erased", "proof-erasure",
        "nested", "option", "constructor", "case-selection", "projection",
        "closure", "closure-ownership", "capture", "partial-application",
        "bytearray", "bytes", "external", "heap", "ownership", "unique",
        "release-before-application", "unique-final-application", "mutation",
        "reuse"]
    requiredLcnfForms :=
      #["fap", "ctor", "lit", "return", "pap", "box", "fvar", "unbox",
        "oproj", "inc", "dec", "cases", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "ctor", "lit", "return", "pap", "box", "fvar", "unbox",
        "oproj", "inc", "dec", "cases", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 4, maximum := some 4 },
        { form := "ctor", minimum := 2, maximum := some 2 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "return", minimum := 5, maximum := some 5 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "oproj", minimum := 2, maximum := some 2 },
        { form := "inc", minimum := 2, maximum := some 2 },
        { form := "dec", minimum := 2, maximum := some 2 },
        { form := "cases", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace :=
      some aggregateErasedBeforeClosureApplicationFormTrace
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    provenance := firProvenance
      "Release a proof-erased nested aggregate before mutating its projected closure capture" },
  { id := "aggregate-retained-across-closure-application"
    entry := ``Source.aggregateRetainedAcrossClosureApplication
    dependencies :=
      #[``Source.mkErasedNestedCaptureOwner,
        ``Source.makeErasedNestedCaptureMutator,
        ``Source.applyErasedNestedCaptureMutator,
        ``Source.observeErasedNestedCaptureOwner]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.aggregateRetainedAcrossClosureApplication mixedLayoutBytes)
    tags :=
      #["stress", "aggregate", "aggregate-erasure", "erased", "proof-erasure",
        "nested", "option", "constructor", "case-selection", "projection",
        "closure", "closure-ownership", "capture", "partial-application",
        "bytearray", "bytes", "external", "heap", "ownership", "shared",
        "retain-across-application", "outside-alias", "mutation", "copy-on-write",
        "allocation", "path-exclusion"]
    requiredLcnfForms :=
      #["fap", "ctor", "lit", "return", "inc", "pap", "box", "fvar",
        "unbox", "oproj", "dec", "cases", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "ctor", "lit", "return", "inc", "pap", "box", "fvar",
        "unbox", "oproj", "dec", "cases", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 5, maximum := some 5 },
        { form := "ctor", minimum := 3, maximum := some 3 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "return", minimum := 6, maximum := some 6 },
        { form := "inc", minimum := 4, maximum := some 4 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "oproj", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 3, maximum := some 3 },
        { form := "cases", minimum := 2, maximum := some 2 },
        { form := "extern", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace :=
      some aggregateRetainedAcrossClosureApplicationFormTrace
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    provenance := firProvenance
      "Retain a proof-erased nested aggregate across captured ByteArray mutation" },
  { id := "captured-dictionary-unique-final-mutation"
    entry := ``Source.capturedDictionaryUniqueFinalMutation
    dependencies :=
      #[``Source.makeCapturedByteArrayOps,
        ``Source.makeCapturedByteArrayOpsOwner,
        ``Source.applyCapturedDictionaryMutation]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := .bytes
    native := fun _ => byteArrayDatum
      (Source.capturedDictionaryUniqueFinalMutation mixedLayoutBytes)
    tags :=
      #["stress", "aggregate", "dictionary", "typeclass", "polymorphism",
        "higher-order", "closure", "closure-ownership", "capture",
        "repeated-capture", "constructor", "projection", "indirect-call",
        "bytearray", "bytes", "external", "heap", "ownership", "unique",
        "unique-final-application", "recursive-release", "sibling-release",
        "mutation", "reuse"]
    requiredLcnfForms :=
      #["fap", "inc", "pap", "ctor", "return", "lit", "oproj", "dec",
        "box", "fvar", "unbox", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "inc", "pap", "ctor", "return", "lit", "oproj", "dec",
        "box", "fvar", "unbox", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 5, maximum := some 5 },
        { form := "inc", minimum := 3, maximum := some 3 },
        { form := "pap", minimum := 2, maximum := some 2 },
        { form := "ctor", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 6, maximum := some 6 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "oproj", minimum := 2, maximum := some 2 },
        { form := "dec", minimum := 2, maximum := some 2 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace :=
      some capturedDictionaryUniqueFinalMutationFormTrace
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    provenance := firProvenance
      "Consume a two-method dictionary and release its sibling capture before mutation" },
  { id := "captured-dictionary-retained-observer"
    entry := ``Source.capturedDictionaryRetainedObserver
    dependencies :=
      #[``Source.makeCapturedByteArrayOps,
        ``Source.makeCapturedByteArrayOpsOwner,
        ``Source.applyCapturedDictionaryMutation,
        ``Source.observeCapturedDictionary]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := .ctor "Prod.mk" 0 #[.bytes, .nat]
    native := fun _ => byteArrayNatPairDatum
      (Source.capturedDictionaryRetainedObserver mixedLayoutBytes)
    tags :=
      #["stress", "aggregate", "dictionary", "typeclass", "polymorphism",
        "higher-order", "closure", "closure-ownership", "capture",
        "repeated-capture", "constructor", "projection", "indirect-call",
        "bytearray", "bytes", "external", "heap", "ownership", "shared",
        "retain-across-application", "recursive-release", "sibling-retain",
        "mutation", "copy-on-write", "allocation", "post-mutation-observer"]
    requiredLcnfForms :=
      #["fap", "inc", "pap", "ctor", "return", "lit", "oproj", "dec",
        "box", "fvar", "unbox", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "inc", "pap", "ctor", "return", "lit", "oproj", "dec",
        "box", "fvar", "unbox", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 9, maximum := some 9 },
        { form := "inc", minimum := 6, maximum := some 6 },
        { form := "pap", minimum := 2, maximum := some 2 },
        { form := "ctor", minimum := 4, maximum := some 4 },
        { form := "return", minimum := 9, maximum := some 9 },
        { form := "lit", minimum := 4, maximum := some 4 },
        { form := "oproj", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 5, maximum := some 5 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 2, maximum := some 2 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 3, maximum := some 3 }]
    requiredExecutedLcnfFormTrace :=
      some capturedDictionaryRetainedObserverFormTrace
    requiredExternals := #[``ByteArray.set!, ``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternals :=
      #[``ByteArray.set!, ``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.set!, ``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternalTrace :=
      some #[``ByteArray.set!, ``ByteArray.get!, ``UInt8.toNat]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    provenance := firProvenance
      "Retain a two-method dictionary across mutation and observe its original capture" },
  { id := "boxed-byte-array-uint8-input"
    entry := ``Source.boxedByteArrayUInt8Second
    args := #[byteArrayUInt8PairDatum (mixedLayoutBytes, 0xff)]
    argSchemas := #[byteArrayUInt8PairSchema]
    resultSchema := .bits 8
    native := fun _ => .bits 8 (UInt64.ofNat
      (Source.boxedByteArrayUInt8Second (mixedLayoutBytes, 0xff)).toNat)
    tags :=
      #["stress", "scalar", "uint8", "boxing", "generic-constructor",
        "input", "bytearray", "bytes", "heap", "boundary"]
    requiredLcnfForms := #["oproj", "unbox", "return"]
    requiredExecutedLcnfForms := #["oproj", "unbox", "return"]
    provenance := firProvenance
      "Decode a boxed UInt8 field from a runner-materialized generic product" },
  { id := "captured-byte-array-outside-alias-byte-read"
    entry := ``Source.capturedByteArrayOutsideAliasByteRead
    dependencies := #[``Source.applyCapturedByteArrayByteRead]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := byteArrayUInt8PairSchema
    native := fun _ => byteArrayUInt8PairDatum
      (Source.capturedByteArrayOutsideAliasByteRead mixedLayoutBytes)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "bytearray", "bytes", "external", "heap", "ownership", "outside-alias",
        "shared", "borrow", "read", "retain", "release", "single-use",
        "scalar", "uint8", "boxing", "generic-constructor"]
    requiredLcnfForms :=
      #["inc", "pap", "lit", "fap", "fvar", "extern", "return", "dec", "box",
        "ctor"]
    requiredExecutedLcnfForms :=
      #["inc", "pap", "lit", "fap", "fvar", "extern", "return", "dec", "box",
        "ctor"]
    requiredExternals := #[``ByteArray.get!]
    requiredExecutedExternals := #[``ByteArray.get!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``ByteArray.get!]
    requiredExecutedExternalTrace := some #[``ByteArray.get!]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    provenance := firProvenance
      "Decode a closure-produced UInt8 boxed in the object field of generic Prod" },
  { id := "captured-byte-array-outside-alias-read"
    entry := ``Source.capturedByteArrayOutsideAliasRead
    dependencies := #[``Source.applyCapturedByteArrayRead]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := .ctor "Prod.mk" 0 #[.bytes, .nat]
    native := fun _ => byteArrayNatPairDatum
      (Source.capturedByteArrayOutsideAliasRead mixedLayoutBytes)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "bytearray", "bytes", "external", "heap", "ownership", "outside-alias", "shared",
        "borrow", "read", "retain", "release", "single-use"]
    requiredLcnfForms :=
      #["inc", "pap", "lit", "fap", "fvar", "extern", "return", "dec", "ctor"]
    requiredExecutedLcnfForms :=
      #["inc", "pap", "lit", "fap", "fvar", "extern", "return", "dec", "ctor"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "inc", minimum := 1, maximum := some 1 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 4, maximum := some 4 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 2, maximum := some 2 },
        { form := "ctor", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some capturedByteArrayOutsideAliasReadFormTrace
    requiredExternals := #[``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternals := #[``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternalTrace := some #[``ByteArray.get!, ``UInt8.toNat]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind", "admin:yield-done"]
    provenance := firProvenance
      "Borrow one captured ByteArray while preserving an independently retained alias" },
  { id := "captured-byte-array-outside-alias-mutation"
    entry := ``Source.capturedByteArrayOutsideAliasMutation
    dependencies := #[``Source.applyCapturedByteArrayMutation]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.capturedByteArrayOutsideAliasMutation mixedLayoutBytes)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "bytearray", "bytes", "external", "heap", "ownership", "outside-alias", "shared",
        "consume", "mutation", "copy-on-write", "allocation", "retain", "release",
        "single-use"]
    requiredLcnfForms :=
      #["inc", "pap", "lit", "fap", "box", "fvar", "unbox", "extern", "return",
        "ctor"]
    requiredExecutedLcnfForms :=
      #["inc", "pap", "lit", "fap", "box", "fvar", "unbox", "extern", "return",
        "ctor"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "inc", minimum := 1, maximum := some 1 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 3, maximum := some 3 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 4, maximum := some 4 },
        { form := "ctor", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace :=
      some capturedByteArrayOutsideAliasMutationFormTrace
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind", "admin:yield-done"]
    provenance := firProvenance
      "Consume a captured ByteArray through copy-on-write while preserving its outside alias" },
  { id := "effect-captured-byte-array-final-use"
    entry := ``Source.effectCapturedByteArrayFinalUse
    dependencies := #[``Source.applyCapturedByteArrayRead]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := byteArrayNatNatSchema
    native := fun _ => byteArrayNatNatDatum
      (Source.effectCapturedByteArrayFinalUse mixedLayoutBytes)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags :=
      #["stress", "effect", "ordered-effect", "call-boundary",
        "alias-across-effect", "closure", "closure-ownership", "capture",
        "partial-application", "bytearray", "bytes", "external", "heap",
        "ownership", "outside-alias", "unique-final-application", "single-use",
        "unique", "release", "mutation", "copy-on-write", "snapshot",
        "post-effect-read"]
    requiredLcnfForms :=
      #["inc", "pap", "lit", "fap", "fvar", "extern", "return", "dec", "ctor"]
    requiredExecutedLcnfForms :=
      #["inc", "pap", "lit", "fap", "fvar", "extern", "return", "dec", "ctor"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "inc", minimum := 1, maximum := some 1 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "fap", minimum := 7, maximum := some 7 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 5, maximum := some 5 },
        { form := "return", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 2, maximum := some 2 },
        { form := "ctor", minimum := 2, maximum := some 2 }]
    requiredExecutedLcnfFormTrace := some effectCapturedByteArrayFinalUseFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals :=
      #[``ByteArray.get!, ``UInt8.toNat, ``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternals :=
      #[``ByteArray.get!, ``UInt8.toNat, ``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalCounts :=
      #[{ external := ``ByteArray.get!, minimum := 2, maximum := some 2 },
        { external := ``UInt8.toNat, minimum := 2, maximum := some 2 },
        { external := ``NativeEffects.recordByteArrayImpl,
          minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace :=
      some #[``ByteArray.get!, ``UInt8.toNat,
        ``NativeEffects.recordByteArrayImpl, ``ByteArray.get!, ``UInt8.toNat]
    effectProjections := #[{
      external := ``NativeEffects.recordByteArrayImpl
      operation := "validation.recordByteArray"
      argSchemas := #[.bytes, .bits 8]
      resultSchema := some .bytes }]
    provenance := firProvenance
      "Release a final-use ByteArray capture before an ordered mutating effect" },
  { id := "effect-captured-byte-array-retained-use"
    entry := ``Source.effectCapturedByteArrayRetainedUse
    dependencies := #[``Source.applyCapturedByteArrayRead]
    args := #[byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bytes]
    resultSchema := byteArrayNatNatSchema
    native := fun _ => byteArrayNatNatDatum
      (Source.effectCapturedByteArrayRetainedUse mixedLayoutBytes)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags :=
      #["stress", "effect", "ordered-effect", "call-boundary",
        "alias-across-effect", "closure", "closure-ownership", "capture",
        "partial-application", "bytearray", "bytes", "external", "heap",
        "ownership", "outside-alias", "shared-intermediate-application",
        "repeated-application", "two-use", "shared", "retain", "mutation",
        "copy-on-write", "allocation", "snapshot", "post-effect-read"]
    requiredLcnfForms :=
      #["inc", "pap", "lit", "fap", "fvar", "extern", "return", "dec", "ctor"]
    requiredExecutedLcnfForms :=
      #["inc", "pap", "lit", "fap", "fvar", "extern", "return", "dec", "ctor"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "inc", minimum := 2, maximum := some 2 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "fap", minimum := 9, maximum := some 9 },
        { form := "fvar", minimum := 2, maximum := some 2 },
        { form := "extern", minimum := 5, maximum := some 5 },
        { form := "return", minimum := 7, maximum := some 7 },
        { form := "dec", minimum := 4, maximum := some 4 },
        { form := "ctor", minimum := 2, maximum := some 2 }]
    requiredExecutedLcnfFormTrace :=
      some effectCapturedByteArrayRetainedUseFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals :=
      #[``ByteArray.get!, ``UInt8.toNat, ``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternals :=
      #[``ByteArray.get!, ``UInt8.toNat, ``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalCounts :=
      #[{ external := ``ByteArray.get!, minimum := 2, maximum := some 2 },
        { external := ``UInt8.toNat, minimum := 2, maximum := some 2 },
        { external := ``NativeEffects.recordByteArrayImpl,
          minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace :=
      some #[``ByteArray.get!, ``UInt8.toNat,
        ``NativeEffects.recordByteArrayImpl, ``ByteArray.get!, ``UInt8.toNat]
    effectProjections := #[{
      external := ``NativeEffects.recordByteArrayImpl
      operation := "validation.recordByteArray"
      argSchemas := #[.bytes, .bits 8]
      resultSchema := some .bytes }]
    provenance := firProvenance
      "Retain a ByteArray capture across an ordered mutating effect and reread it" },
  { id := "repeated-captured-byte-array-returned"
    entry := ``Source.repeatedCapturedByteArrayOutsideAlias
    dependencies :=
      #[``Source.applyRepeatedCapturedByteArray,
        ``Source.invokeRepeatedCapturedByteArray]
    args := #[.bool false, byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bool, .bytes]
    resultSchema := byteArrayTripleSchema
    native := fun _ => byteArrayTripleDatum
      (Source.repeatedCapturedByteArrayOutsideAlias false mixedLayoutBytes)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "bytearray", "bytes", "heap", "ownership", "shared", "capture-alias-topology",
        "repeated-capture", "outside-alias", "return-capture", "path-exclusion"]
    requiredLcnfForms :=
      #["inc", "pap", "fap", "box", "fvar", "unbox", "cases", "lit", "extern",
        "ctor", "return"]
    requiredExecutedLcnfForms :=
      #["inc", "pap", "fap", "box", "fvar", "unbox", "cases", "ctor", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "inc", minimum := 1, maximum := some 1 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 2, maximum := some 2 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "cases", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 0, maximum := some 0 },
        { form := "extern", minimum := 0, maximum := some 0 },
        { form := "ctor", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 4, maximum := some 4 }]
    requiredExecutedLcnfFormTrace :=
      some repeatedCapturedByteArrayReturnedFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts :=
      #[{ external := ``ByteArray.set!, minimum := 0, maximum := some 0 }]
    requiredExecutedExternalTrace := some #[]
    provenance := firProvenance
      "Return two identical captured aliases while retaining the caller's outside alias" },
  { id := "repeated-captured-byte-array-consumed"
    entry := ``Source.repeatedCapturedByteArrayOutsideAlias
    dependencies :=
      #[``Source.applyRepeatedCapturedByteArray,
        ``Source.invokeRepeatedCapturedByteArray]
    args := #[.bool true, byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bool, .bytes]
    resultSchema := byteArrayTripleSchema
    native := fun _ => byteArrayTripleDatum
      (Source.repeatedCapturedByteArrayOutsideAlias true mixedLayoutBytes)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "bytearray", "bytes", "external", "heap", "ownership", "shared",
        "capture-alias-topology", "repeated-capture", "outside-alias", "consume",
        "mutation", "copy-on-write", "allocation"]
    requiredLcnfForms :=
      #["inc", "pap", "fap", "box", "fvar", "unbox", "cases", "lit", "extern",
        "ctor", "return"]
    requiredExecutedLcnfForms :=
      #["inc", "pap", "fap", "box", "fvar", "unbox", "cases", "lit", "extern",
        "ctor", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "inc", minimum := 1, maximum := some 1 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 3, maximum := some 3 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "cases", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 2, maximum := some 2 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 4, maximum := some 4 }]
    requiredExecutedLcnfFormTrace :=
      some repeatedCapturedByteArrayConsumedFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    provenance := firProvenance
      "Consume one of two identical captures while preserving the other and an outside alias" },
  { id := "repeated-captured-byte-array-ignored"
    entry := ``Source.repeatedCapturedByteArrayOutsideAliasRead
    dependencies :=
      #[``Source.inspectRepeatedCapturedByteArray,
        ``Source.invokeRepeatedCapturedByteArrayRead]
    args := #[.bool false, byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bool, .bytes]
    resultSchema := byteArrayByteArrayNatSchema
    native := fun _ => byteArrayByteArrayNatDatum
      (Source.repeatedCapturedByteArrayOutsideAliasRead false mixedLayoutBytes)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "bytearray", "bytes", "external", "heap", "ownership", "shared",
        "capture-alias-topology", "repeated-capture", "outside-alias",
        "ignore-capture", "path-exclusion", "release"]
    requiredLcnfForms :=
      #["inc", "pap", "fap", "ctor", "return", "unbox", "dec", "cases", "lit",
        "box", "fvar", "extern"]
    requiredExecutedLcnfForms :=
      #["inc", "pap", "fap", "box", "fvar", "unbox", "cases", "lit", "ctor",
        "return", "dec"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "inc", minimum := 1, maximum := some 1 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 2, maximum := some 2 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "cases", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace :=
      some repeatedCapturedByteArrayIgnoredFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternalCounts :=
      #[{ external := ``ByteArray.get!, minimum := 0, maximum := some 0 },
        { external := ``UInt8.toNat, minimum := 0, maximum := some 0 }]
    requiredExecutedExternalTrace := some #[]
    provenance := firProvenance
      "Drop one repeated ByteArray capture while preserving its twin and the outside alias" },
  { id := "repeated-captured-byte-array-read"
    entry := ``Source.repeatedCapturedByteArrayOutsideAliasRead
    dependencies :=
      #[``Source.inspectRepeatedCapturedByteArray,
        ``Source.invokeRepeatedCapturedByteArrayRead]
    args := #[.bool true, byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.bool, .bytes]
    resultSchema := byteArrayByteArrayNatSchema
    native := fun _ => byteArrayByteArrayNatDatum
      (Source.repeatedCapturedByteArrayOutsideAliasRead true mixedLayoutBytes)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "bytearray", "bytes", "external", "heap", "ownership", "shared",
        "capture-alias-topology", "repeated-capture", "outside-alias", "borrow",
        "read", "retain", "release"]
    requiredLcnfForms :=
      #["inc", "pap", "fap", "ctor", "return", "unbox", "dec", "cases", "lit",
        "box", "fvar", "extern"]
    requiredExecutedLcnfForms :=
      #["inc", "pap", "fap", "box", "fvar", "unbox", "cases", "lit", "extern",
        "ctor", "return", "dec"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "inc", minimum := 1, maximum := some 1 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 4, maximum := some 4 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "cases", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 2, maximum := some 2 },
        { form := "ctor", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace :=
      some repeatedCapturedByteArrayReadFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternals := #[``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.get!, ``UInt8.toNat]
    requiredExecutedExternalTrace := some #[``ByteArray.get!, ``UInt8.toNat]
    provenance := firProvenance
      "Borrow one repeated ByteArray capture while preserving its twin and the outside alias" },
  { id := "repeated-captured-box-ignored"
    entry := ``Source.repeatedCapturedBoxOutsideAliasRead
    dependencies :=
      #[``Source.mkRepeatedCaptureBox, ``Source.inspectRepeatedCapturedBox,
        ``Source.invokeRepeatedCapturedBoxRead]
    args := #[.bool false, .nat Source.largeNat]
    argSchemas := #[.bool, .nat]
    resultSchema := repeatedCaptureBoxTripleSchema
    native := fun _ => repeatedCaptureBoxTripleDatum
      (Source.repeatedCapturedBoxOutsideAliasRead false Source.largeNat)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "constructor", "object", "heap", "ownership", "shared", "nested", "string",
        "allocation",
        "capture-alias-topology", "repeated-capture", "outside-alias",
        "ignore-capture", "path-exclusion", "release"]
    requiredLcnfForms :=
      #["fap", "inc", "pap", "ctor", "return", "lit", "unbox", "cases", "dec",
        "oproj", "join", "oset", "jump", "isShared", "box", "fvar"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "pap", "box", "fvar", "unbox",
        "cases", "dec"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 4, maximum := some 4 },
        { form := "lit", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 6, maximum := some 6 },
        { form := "inc", minimum := 2, maximum := some 2 },
        { form := "ctor", minimum := 3, maximum := some 3 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "cases", minimum := 1, maximum := some 1 },
        { form := "dec", minimum := 1, maximum := some 1 },
        { form := "oproj", minimum := 0, maximum := some 0 },
        { form := "join", minimum := 0, maximum := some 0 },
        { form := "oset", minimum := 0, maximum := some 0 },
        { form := "jump", minimum := 0, maximum := some 0 },
        { form := "isShared", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace := some repeatedCapturedBoxIgnoredFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-cache",
        "admin:yield-bind", "admin:yield-done"]
    provenance := firProvenance
      "Drop one repeated constructor capture while preserving its twin and outside alias" },
  { id := "repeated-captured-box-read"
    entry := ``Source.repeatedCapturedBoxOutsideAliasRead
    dependencies :=
      #[``Source.mkRepeatedCaptureBox, ``Source.inspectRepeatedCapturedBox,
        ``Source.invokeRepeatedCapturedBoxRead]
    args := #[.bool true, .nat Source.largeNat]
    argSchemas := #[.bool, .nat]
    resultSchema := repeatedCaptureBoxTripleSchema
    native := fun _ => repeatedCaptureBoxTripleDatum
      (Source.repeatedCapturedBoxOutsideAliasRead true Source.largeNat)
    tags :=
      #["stress", "closure", "closure-ownership", "capture", "partial-application",
        "constructor", "object", "heap", "ownership", "shared", "nested", "string",
        "allocation",
        "capture-alias-topology", "repeated-capture", "outside-alias", "read",
        "projection", "retain", "release"]
    requiredLcnfForms :=
      #["fap", "inc", "pap", "ctor", "return", "lit", "unbox", "cases", "dec",
        "oproj", "join", "oset", "jump", "isShared", "box", "fvar"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "pap", "box", "fvar", "unbox",
        "cases", "oproj", "join", "isShared", "dec", "jump"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 4, maximum := some 4 },
        { form := "lit", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 6, maximum := some 6 },
        { form := "inc", minimum := 3, maximum := some 3 },
        { form := "ctor", minimum := 3, maximum := some 3 },
        { form := "pap", minimum := 1, maximum := some 1 },
        { form := "box", minimum := 1, maximum := some 1 },
        { form := "fvar", minimum := 1, maximum := some 1 },
        { form := "unbox", minimum := 1, maximum := some 1 },
        { form := "cases", minimum := 3, maximum := some 3 },
        { form := "oproj", minimum := 1, maximum := some 1 },
        { form := "join", minimum := 2, maximum := some 2 },
        { form := "isShared", minimum := 1, maximum := some 1 },
        { form := "dec", minimum := 1, maximum := some 1 },
        { form := "jump", minimum := 2, maximum := some 2 },
        { form := "oset", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace := some repeatedCapturedBoxReadFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:invoke-value", "admin:yield-cache",
        "admin:yield-bind", "admin:yield-done"]
    provenance := firProvenance
      "Project one repeated constructor capture while preserving its twin and outside alias" },
  { id := "tail-byte-owner-unique-transfer"
    entry := ``Source.tailByteOwnerUnique
    dependencies :=
      #[``Source.mkTailByteOwner, ``Source.TailByteOwner.setByte,
        ``Source.tailUpdateByteOwner]
    args := #[.nat 3, byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.nat, .bytes]
    resultSchema := tailByteOwnerSchema
    native := fun _ => tailByteOwnerDatum
      (Source.tailByteOwnerUnique 3 mixedLayoutBytes)
    tags :=
      #["stress", "tail-control", "tail-ownership", "unique-transfer", "recursion",
        "multiplicity", "mutation", "bytearray", "bytes", "external", "heap",
        "ownership", "unique", "reuse", "constructor", "nested", "string"]
    requiredLcnfForms :=
      #["fap", "return", "inc", "ctor", "lit", "cases", "dec", "oproj", "join",
        "oset", "jump", "isShared", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "extern", "cases", "dec", "oproj",
        "join", "isShared", "jump", "oset"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 19, maximum := some 19 },
        { form := "lit", minimum := 11, maximum := some 11 },
        { form := "return", minimum := 10, maximum := some 10 },
        { form := "inc", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 10, maximum := some 10 },
        { form := "cases", minimum := 10, maximum := some 10 },
        { form := "dec", minimum := 4, maximum := some 4 },
        { form := "oproj", minimum := 6, maximum := some 6 },
        { form := "join", minimum := 6, maximum := some 6 },
        { form := "isShared", minimum := 3, maximum := some 3 },
        { form := "jump", minimum := 6, maximum := some 6 },
        { form := "oset", minimum := 3, maximum := some 3 }]
    requiredExecutedLcnfFormTrace := some tailByteOwnerUniqueFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-cache", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``Nat.decEq, ``Nat.sub, ``ByteArray.set!]
    requiredExecutedExternals := #[``Nat.decEq, ``Nat.sub, ``ByteArray.set!]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.decEq, minimum := 4, maximum := some 4 },
        { external := ``Nat.sub, minimum := 3, maximum := some 3 },
        { external := ``ByteArray.set!, minimum := 3, maximum := some 3 }]
    requiredExecutedExternalTrace :=
      some #[``Nat.decEq, ``Nat.sub, ``ByteArray.set!, ``Nat.decEq, ``Nat.sub,
        ``ByteArray.set!, ``Nat.decEq, ``Nat.sub, ``ByteArray.set!, ``Nat.decEq]
    provenance := firProvenance
      "Transfer a nested ByteArray owner through three tail-recursive mutations" },
  { id := "tail-byte-owner-shared-retain"
    entry := ``Source.tailByteOwnerShared
    dependencies :=
      #[``Source.mkTailByteOwner, ``Source.TailByteOwner.setByte,
        ``Source.tailUpdateByteOwner]
    args := #[.nat 3, byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.nat, .bytes]
    resultSchema := tailByteOwnerPairSchema
    native := fun _ => tailByteOwnerPairDatum
      (Source.tailByteOwnerShared 3 mixedLayoutBytes)
    tags :=
      #["stress", "tail-control", "tail-ownership", "shared-retain", "recursion",
        "multiplicity", "mutation", "bytearray", "bytes", "external", "heap",
        "ownership", "shared", "outside-alias", "retain", "release", "copy-on-write",
        "allocation", "reuse", "constructor", "nested", "string"]
    requiredLcnfForms :=
      #["fap", "inc", "ctor", "return", "lit", "cases", "dec", "oproj", "join",
        "oset", "jump", "isShared", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "extern", "cases", "dec", "oproj",
        "join", "isShared", "jump", "oset"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 19, maximum := some 19 },
        { form := "lit", minimum := 11, maximum := some 11 },
        { form := "return", minimum := 10, maximum := some 10 },
        { form := "inc", minimum := 4, maximum := some 4 },
        { form := "ctor", minimum := 3, maximum := some 3 },
        { form := "extern", minimum := 10, maximum := some 10 },
        { form := "cases", minimum := 10, maximum := some 10 },
        { form := "dec", minimum := 5, maximum := some 5 },
        { form := "oproj", minimum := 6, maximum := some 6 },
        { form := "join", minimum := 6, maximum := some 6 },
        { form := "isShared", minimum := 3, maximum := some 3 },
        { form := "jump", minimum := 6, maximum := some 6 },
        { form := "oset", minimum := 2, maximum := some 2 }]
    requiredExecutedLcnfFormTrace := some tailByteOwnerSharedFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-cache", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``Nat.decEq, ``Nat.sub, ``ByteArray.set!]
    requiredExecutedExternals := #[``Nat.decEq, ``Nat.sub, ``ByteArray.set!]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.decEq, minimum := 4, maximum := some 4 },
        { external := ``Nat.sub, minimum := 3, maximum := some 3 },
        { external := ``ByteArray.set!, minimum := 3, maximum := some 3 }]
    requiredExecutedExternalTrace :=
      some #[``Nat.decEq, ``Nat.sub, ``ByteArray.set!, ``Nat.decEq, ``Nat.sub,
        ``ByteArray.set!, ``Nat.decEq, ``Nat.sub, ``ByteArray.set!, ``Nat.decEq]
    provenance := firProvenance
      "Retain the original nested owner across three tail-recursive mutations" },
  { id := "recursive-release-leaf-unique-reuse"
    entry := ``Source.recursiveReleaseLeafUniqueReuse
    dependencies :=
      #[``Source.mkReleaseLeaf, ``Source.mkReleaseChild, ``Source.mkReleaseOwner,
        ``Source.replaceReleaseOwner, ``Source.ReleaseLeaf.bump]
    args := #[.nat Source.largeNat, .nat 29]
    argSchemas := #[.nat, .nat]
    resultSchema := releaseUniqueResultSchema
    native := fun _ => releaseUniqueResultDatum
      (Source.recursiveReleaseLeafUniqueReuse Source.largeNat 29)
    tags :=
      #["stress", "ownership", "reference-count", "recursive-release", "nested",
        "erased", "unique", "reuse", "constructor", "object", "heap", "string",
        "large-nat", "allocation", "release-fidelity"]
    requiredLcnfForms :=
      #["fap", "inc", "ctor", "return", "lit", "oproj", "join", "cases",
        "oset", "jump", "isShared", "dec", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "oproj", "join", "isShared",
        "cases", "dec", "jump", "oset", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 7, maximum := some 7 },
        { form := "lit", minimum := 4, maximum := some 4 },
        { form := "return", minimum := 7, maximum := some 7 },
        { form := "inc", minimum := 2, maximum := some 2 },
        { form := "ctor", minimum := 4, maximum := some 4 },
        { form := "oproj", minimum := 4, maximum := some 4 },
        { form := "join", minimum := 4, maximum := some 4 },
        { form := "isShared", minimum := 2, maximum := some 2 },
        { form := "cases", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 2, maximum := some 2 },
        { form := "jump", minimum := 4, maximum := some 4 },
        { form := "oset", minimum := 2, maximum := some 2 },
        { form := "extern", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some recursiveReleaseUniqueFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-cache", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``Nat.add]
    requiredExecutedExternals := #[``Nat.add]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.add, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some #[``Nat.add]
    provenance := firProvenance
      "Recursively release a unique child so its retained leaf becomes reusable" },
  { id := "recursive-release-shared-child-stop"
    entry := ``Source.recursiveReleaseSharedChildStop
    dependencies :=
      #[``Source.mkReleaseLeaf, ``Source.mkReleaseChild, ``Source.mkReleaseOwner,
        ``Source.replaceReleaseOwner, ``Source.ReleaseLeaf.bump]
    args := #[.nat Source.largeNat, .nat 29]
    argSchemas := #[.nat, .nat]
    resultSchema := releaseSharedResultSchema
    native := fun _ => releaseSharedResultDatum
      (Source.recursiveReleaseSharedChildStop Source.largeNat 29)
    tags :=
      #["stress", "ownership", "reference-count", "recursive-release", "nested",
        "erased", "shared", "stop-recursion", "outside-alias", "retain", "release",
        "copy-on-write", "constructor", "object", "heap", "string", "large-nat",
        "allocation", "release-fidelity", "path-exclusion"]
    requiredLcnfForms :=
      #["fap", "oproj", "inc", "ctor", "return", "lit", "join", "cases",
        "oset", "jump", "isShared", "dec", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "oproj", "join", "isShared",
        "cases", "dec", "jump", "oset", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 7, maximum := some 7 },
        { form := "lit", minimum := 4, maximum := some 4 },
        { form := "return", minimum := 7, maximum := some 7 },
        { form := "inc", minimum := 5, maximum := some 5 },
        { form := "ctor", minimum := 6, maximum := some 6 },
        { form := "oproj", minimum := 5, maximum := some 5 },
        { form := "join", minimum := 4, maximum := some 4 },
        { form := "isShared", minimum := 2, maximum := some 2 },
        { form := "cases", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 3, maximum := some 3 },
        { form := "jump", minimum := 4, maximum := some 4 },
        { form := "oset", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some recursiveReleaseSharedFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-cache", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``Nat.add]
    requiredExecutedExternals := #[``Nat.add]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.add, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some #[``Nat.add]
    provenance := firProvenance
      "Stop recursive owner release at a retained child and preserve its original leaf" },
  { id := "repeated-child-release-unique-reuse"
    entry := ``Source.repeatedChildReleaseUniqueReuse
    dependencies :=
      #[``Source.mkReleaseLeaf, ``Source.mkRepeatedReleaseOwner,
        ``Source.replaceRepeatedReleaseOwner, ``Source.ReleaseLeaf.bump]
    args := #[.nat Source.largeNat, .nat 37]
    argSchemas := #[.nat, .nat]
    resultSchema := repeatedReleaseUniqueResultSchema
    native := fun _ => repeatedReleaseUniqueResultDatum
      (Source.repeatedChildReleaseUniqueReuse Source.largeNat 37)
    tags :=
      #["stress", "ownership", "reference-count", "recursive-release",
        "release-fidelity", "repeated-alias", "repeated-child-alias", "multiplicity",
        "outside-alias", "unique", "unique-owner-release", "release", "reuse",
        "constructor", "object", "heap", "string", "large-nat", "erased",
        "allocation"]
    requiredLcnfForms :=
      #["fap", "inc", "ctor", "return", "lit", "oproj", "join", "cases",
        "oset", "jump", "isShared", "dec", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "oproj", "join", "isShared",
        "cases", "dec", "jump", "oset", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 6, maximum := some 6 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "return", minimum := 6, maximum := some 6 },
        { form := "inc", minimum := 4, maximum := some 4 },
        { form := "ctor", minimum := 3, maximum := some 3 },
        { form := "oproj", minimum := 5, maximum := some 5 },
        { form := "join", minimum := 4, maximum := some 4 },
        { form := "isShared", minimum := 2, maximum := some 2 },
        { form := "cases", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 3, maximum := some 3 },
        { form := "jump", minimum := 4, maximum := some 4 },
        { form := "oset", minimum := 3, maximum := some 3 },
        { form := "extern", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some repeatedChildReleaseUniqueFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-cache", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``Nat.add]
    requiredExecutedExternals := #[``Nat.add]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.add, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some #[``Nat.add]
    provenance := firProvenance
      "Release both fields of a unique repeated-child owner before reusing its outside leaf" },
  { id := "repeated-child-release-shared-owner-stop"
    entry := ``Source.repeatedChildReleaseSharedOwnerStop
    dependencies :=
      #[``Source.mkReleaseLeaf, ``Source.mkRepeatedReleaseOwner,
        ``Source.replaceRepeatedReleaseOwner, ``Source.ReleaseLeaf.bump]
    args := #[.nat Source.largeNat, .nat 37]
    argSchemas := #[.nat, .nat]
    resultSchema := repeatedReleaseSharedResultSchema
    native := fun _ => repeatedReleaseSharedResultDatum
      (Source.repeatedChildReleaseSharedOwnerStop Source.largeNat 37)
    tags :=
      #["stress", "ownership", "reference-count", "recursive-release",
        "release-fidelity", "repeated-alias", "repeated-child-alias", "multiplicity",
        "outside-alias", "shared", "shared-owner-stop", "stop-recursion", "retain",
        "release", "copy-on-write", "constructor", "object", "heap", "string",
        "large-nat", "erased", "allocation", "path-exclusion"]
    requiredLcnfForms :=
      #["fap", "inc", "ctor", "return", "lit", "oproj", "join", "cases",
        "oset", "jump", "isShared", "dec", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "oproj", "join", "isShared",
        "cases", "dec", "jump", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 6, maximum := some 6 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "return", minimum := 6, maximum := some 6 },
        { form := "inc", minimum := 8, maximum := some 8 },
        { form := "ctor", minimum := 6, maximum := some 6 },
        { form := "oproj", minimum := 3, maximum := some 3 },
        { form := "join", minimum := 4, maximum := some 4 },
        { form := "isShared", minimum := 2, maximum := some 2 },
        { form := "cases", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 3, maximum := some 3 },
        { form := "jump", minimum := 4, maximum := some 4 },
        { form := "oset", minimum := 0, maximum := some 0 },
        { form := "extern", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some repeatedChildReleaseSharedFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-cache", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``Nat.add]
    requiredExecutedExternals := #[``Nat.add]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.add, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some #[``Nat.add]
    provenance := firProvenance
      "Stop at a shared repeated-child owner and preserve both original leaf fields" }]

end Fir.Validation.Corpus
