module

public import Fir.Validation.Corpus.Basic

/-! Validation cases: part 3 of 3 of `preConversionCases`, in corpus order. -/

public section

namespace Fir.Validation.Corpus

def preConversionCases3 : Array Case := #[
  { id := "cached-shared-string-dag-mutual-tail-three"
    entry := ``Source.cachedSharedStringDagAcrossMutualTail
    dependencies :=
      #[``Source.cachedSharedStringOwner,
        ``Source.makeTransientCachedStringAliases,
        ``Source.mutualTailCachedStringA,
        ``Source.mutualTailCachedStringB]
    args := #[.nat 3]
    argSchemas := #[.nat]
    resultSchema := cachedSharedStringDagAcrossCatchSchema
    native := fun _ => cachedSharedStringDagAcrossCatchDatum
      (Source.cachedSharedStringDagAcrossMutualTail 3)
    tags := #["stress", "ownership", "persistent", "cache", "string",
      "cached-recursion-transfer", "cached-mutual-tail",
      "cached-mutual-tail-transfer",
      "repeated-child-alias", "outside-alias", "tail-control",
      "tail-ownership", "mutual-recursion", "cross-declaration-call",
      "loop-carried-owner",
      "release-fidelity", "multiplicity", "copy-on-write", "external",
      "constructor", "object", "heap", "alias", "shared",
      "repeated-alias", "alias-preservation", "shared-dag", "cache-miss",
      "cache-hit", "repeated-call", "initialization", "mixed-layout",
      "scalar-field", "tail-state", "object-update", "recursive-release",
      "release"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return", "sproj", "sset"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return", "sproj", "sset"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 16, maximum := some 16 },
        { form := "ctor", minimum := 5, maximum := some 5 },
        { form := "dec", minimum := 5, maximum := some 5 },
        { form := "extern", minimum := 8, maximum := some 8 },
        { form := "fap", minimum := 20, maximum := some 20 },
        { form := "inc", minimum := 12, maximum := some 12 },
        { form := "isShared", minimum := 4, maximum := some 4 },
        { form := "join", minimum := 11, maximum := some 11 },
        { form := "jump", minimum := 11, maximum := some 11 },
        { form := "lit", minimum := 12, maximum := some 12 },
        { form := "oproj", minimum := 12, maximum := some 12 },
        { form := "oset", minimum := 6, maximum := some 6 },
        { form := "return", minimum := 12, maximum := some 12 },
        { form := "sproj", minimum := 4, maximum := some 4 },
        { form := "sset", minimum := 4, maximum := some 4 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedStringDagMutualTailThreeFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals :=
      #[``Nat.decEq, ``Nat.sub, ``String.Internal.append]
    requiredExecutedExternals :=
      #[``Nat.decEq, ``Nat.sub, ``String.Internal.append]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.decEq, minimum := 4, maximum := some 4 },
        { external := ``Nat.sub, minimum := 3, maximum := some 3 },
        { external := ``String.Internal.append, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace :=
      some #[``Nat.decEq, ``Nat.sub, ``Nat.decEq, ``Nat.sub,
        ``Nat.decEq, ``Nat.sub, ``Nat.decEq, ``String.Internal.append]
    provenance := firProvenance
      "Transfer a repeated-child owner through three cross-declaration mutual tail calls before append and cache reuse" },
  { id := "shared-byte-array-mutual-tail-three"
    entry := ``Source.sharedByteArrayAcrossMutualTail
    dependencies :=
      #[``Source.mutualTailByteArrayA, ``Source.mutualTailByteArrayB]
    args := #[.nat 3, byteArrayDatum mixedLayoutBytes]
    argSchemas := #[.nat, .bytes]
    resultSchema := byteArrayPairSchema
    native := fun _ => byteArrayPairDatum
      (Source.sharedByteArrayAcrossMutualTail 3 mixedLayoutBytes)
    tags := #["stress", "ownership", "bytearray", "bytes", "heap", "alias",
      "shared", "repeated-alias", "outside-alias", "alias-preservation",
      "copy-on-write", "mutation", "external", "tail-control", "tail-ownership",
      "mutual-bytearray-tail", "mutual-recursion", "cross-declaration-call",
      "loop-carried-owner",
      "release-fidelity", "recursive-release", "release"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return", "sproj", "sset"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return", "sproj", "sset"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 14, maximum := some 14 },
        { form := "ctor", minimum := 2, maximum := some 2 },
        { form := "dec", minimum := 4, maximum := some 4 },
        { form := "extern", minimum := 8, maximum := some 8 },
        { form := "fap", minimum := 12, maximum := some 12 },
        { form := "inc", minimum := 2, maximum := some 2 },
        { form := "isShared", minimum := 3, maximum := some 3 },
        { form := "join", minimum := 9, maximum := some 9 },
        { form := "jump", minimum := 9, maximum := some 9 },
        { form := "lit", minimum := 11, maximum := some 11 },
        { form := "oproj", minimum := 7, maximum := some 7 },
        { form := "oset", minimum := 6, maximum := some 6 },
        { form := "return", minimum := 5, maximum := some 5 },
        { form := "sproj", minimum := 4, maximum := some 4 },
        { form := "sset", minimum := 4, maximum := some 4 }]
    requiredExecutedLcnfFormTrace := some sharedByteArrayMutualTailThreeFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-bind", "admin:yield-done"]
    requiredExternals := #[``ByteArray.set!, ``Nat.decEq, ``Nat.sub]
    requiredExecutedExternals := #[``ByteArray.set!, ``Nat.decEq, ``Nat.sub]
    requiredExecutedExternalCounts :=
      #[{ external := ``ByteArray.set!, minimum := 1, maximum := some 1 },
        { external := ``Nat.decEq, minimum := 4, maximum := some 4 },
        { external := ``Nat.sub, minimum := 3, maximum := some 3 }]
    requiredExecutedExternalTrace := some
      #[``Nat.decEq, ``Nat.sub, ``Nat.decEq, ``Nat.sub, ``Nat.decEq, ``Nat.sub,
        ``Nat.decEq, ``ByteArray.set!]
    provenance := firProvenance
      "Transfer two ByteArray aliases through three mutual tail calls before copy-on-write mutation while preserving an outside alias" },
  { id := "cached-shared-uint8-array-dag-reuse-skipped"
    entry := ``Source.cachedSharedUInt8ArrayDagReuse
    dependencies := #[``Source.cachedSharedUInt8ArrayOwner]
    args := #[.bool false]
    argSchemas := #[.bool]
    resultSchema := cachedSharedUInt8ArrayDagReuseSchema
    native := fun _ => cachedSharedUInt8ArrayDagReuseDatum
      (Source.cachedSharedUInt8ArrayDagReuse false)
    tags := #["stress", "ownership", "persistent", "cache", "cached-array-dag",
      "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "array",
      "generic", "boxed", "uint8", "explicit-capacity", "push", "external",
      "large-nat",
      "repeated-call", "cache-miss", "cache-hit", "initialization", "alias",
      "shared", "repeated-alias", "repeated-child-alias", "outside-alias",
      "alias-preservation", "shared-dag", "path-exclusion"]
    requiredLcnfForms :=
      #["box", "cases", "ctor", "extern", "fap", "inc", "join", "jump", "lit",
        "oproj", "return"]
    requiredExecutedLcnfForms :=
      #["box", "cases", "ctor", "extern", "fap", "inc", "join", "jump", "lit",
        "oproj", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "box", minimum := 4, maximum := some 4 },
        { form := "cases", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 4, maximum := some 4 },
        { form := "extern", minimum := 5, maximum := some 5 },
        { form := "fap", minimum := 12, maximum := some 12 },
        { form := "inc", minimum := 9, maximum := some 9 },
        { form := "join", minimum := 1, maximum := some 1 },
        { form := "jump", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 6, maximum := some 6 },
        { form := "oproj", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 8, maximum := some 8 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedUInt8ArrayDagReuseSkippedFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals :=
      #[``Array.emptyWithCapacity, ``Array.push, ``Array.set!]
    requiredExecutedExternals :=
      #[``Array.emptyWithCapacity, ``Array.push]
    requiredExecutedExternalCounts :=
      #[{ external := ``Array.emptyWithCapacity, minimum := 1, maximum := some 1 },
        { external := ``Array.push, minimum := 4, maximum := some 4 },
        { external := ``Array.set!, minimum := 0, maximum := some 0 }]
    requiredExecutedExternalTrace := some
      #[``Array.emptyWithCapacity, ``Array.push, ``Array.push, ``Array.push,
        ``Array.push]
    provenance := firProvenance
      "Build a cached UInt8 Array through explicit capacity/push operations, retain one repeated-child alias, skip mutation, and reuse the cache" },
  { id := "cached-shared-uint8-array-dag-reuse-taken"
    entry := ``Source.cachedSharedUInt8ArrayDagReuse
    dependencies := #[``Source.cachedSharedUInt8ArrayOwner]
    args := #[.bool true]
    argSchemas := #[.bool]
    resultSchema := cachedSharedUInt8ArrayDagReuseSchema
    native := fun _ => cachedSharedUInt8ArrayDagReuseDatum
      (Source.cachedSharedUInt8ArrayDagReuse true)
    tags := #["stress", "ownership", "persistent", "cache", "cached-array-dag",
      "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "array",
      "generic", "boxed", "uint8", "explicit-capacity", "push", "large-nat",
      "repeated-call", "cache-miss", "cache-hit", "initialization", "alias",
      "shared", "repeated-alias", "repeated-child-alias", "outside-alias",
      "alias-preservation", "shared-dag", "copy-on-write", "mutation", "external"]
    requiredLcnfForms :=
      #["box", "cases", "ctor", "dec", "extern", "fap", "inc", "join", "jump",
        "lit", "oproj", "return"]
    requiredExecutedLcnfForms :=
      #["box", "cases", "ctor", "dec", "extern", "fap", "inc", "join", "jump",
        "lit", "oproj", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "box", minimum := 5, maximum := some 5 },
        { form := "cases", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 4, maximum := some 4 },
        { form := "dec", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 7, maximum := some 7 },
        { form := "fap", minimum := 14, maximum := some 14 },
        { form := "inc", minimum := 9, maximum := some 9 },
        { form := "join", minimum := 1, maximum := some 1 },
        { form := "jump", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 9, maximum := some 9 },
        { form := "oproj", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 8, maximum := some 8 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedUInt8ArrayDagReuseTakenFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals :=
      #[``Array.emptyWithCapacity, ``Array.push, ``Array.set!]
    requiredExecutedExternals :=
      #[``Array.emptyWithCapacity, ``Array.push, ``Array.set!]
    requiredExecutedExternalCounts :=
      #[{ external := ``Array.emptyWithCapacity, minimum := 2, maximum := some 2 },
        { external := ``Array.push, minimum := 4, maximum := some 4 },
        { external := ``Array.set!, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some
      #[``Array.emptyWithCapacity, ``Array.emptyWithCapacity, ``Array.push,
        ``Array.push, ``Array.push, ``Array.push, ``Array.set!]
    provenance := firProvenance
      "Build a cached UInt8 Array through explicit capacity/push operations, then mutate one repeated child while retaining its sibling and outside alias" },
  { id := "string-pushn-zero"
    entry := ``Source.stringPushnNonBmp
    args := #[.string "Aé", .nat 0]
    argSchemas := #[.string, .nat]
    resultSchema := .string
    native := fun _ => .string (Source.stringPushnNonBmp "Aé" 0)
    tags := #["stress", "string", "unicode", "construction", "pushn", "zero",
      "external", "ownership", "unique", "no-op", "boundary"]
    requiredLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some stringPushnFormTrace
    requiredExternals := #[``String.Internal.pushn]
    requiredExecutedExternals := #[``String.Internal.pushn]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.pushn]
    requiredExecutedExternalTrace := some #[``String.Internal.pushn]
    provenance := firProvenance
      "Require zero-count pushn to return its exact consumed source without allocation" },
  { id := "string-pushn-nonbmp-two"
    entry := ``Source.stringPushnNonBmp
    args := #[.string "Aé", .nat 2]
    argSchemas := #[.string, .nat]
    resultSchema := .string
    native := fun _ => .string (Source.stringPushnNonBmp "Aé" 2)
    tags := #["stress", "string", "unicode", "construction", "pushn", "non-bmp",
      "external", "ownership", "unique", "multiplicity"]
    requiredLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some stringPushnFormTrace
    requiredExternals := #[``String.Internal.pushn]
    requiredExecutedExternals := #[``String.Internal.pushn]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.pushn]
    requiredExecutedExternalTrace := some #[``String.Internal.pushn]
    provenance := firProvenance
      "Append two complete non-BMP scalars while consuming a unique source" },
  { id := "string-pushn-zero-shared"
    entry := ``Source.stringPushnNonBmpShared
    args := #[.string "Aé", .nat 0]
    argSchemas := #[.string, .nat]
    resultSchema := .ctor "Prod.mk" 0 #[.string, .string]
    native := fun _ => stringPairDatum (Source.stringPushnNonBmpShared "Aé" 0)
    tags := #["stress", "string", "unicode", "construction", "pushn", "zero",
      "external", "ownership", "shared", "alias", "no-op", "boundary"]
    requiredLcnfForms := #["inc", "lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["inc", "lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfFormTrace := some sharedStringPushnFormTrace
    requiredExternals := #[``String.Internal.pushn]
    requiredExecutedExternals := #[``String.Internal.pushn]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.pushn]
    requiredExecutedExternalTrace := some #[``String.Internal.pushn]
    provenance := firProvenance
      "Retain a shared source across zero-count pushn and return both aliases" },
  { id := "string-pushn-shared-nonbmp-two"
    entry := ``Source.stringPushnNonBmpShared
    args := #[.string "Aé", .nat 2]
    argSchemas := #[.string, .nat]
    resultSchema := .ctor "Prod.mk" 0 #[.string, .string]
    native := fun _ => stringPairDatum (Source.stringPushnNonBmpShared "Aé" 2)
    tags := #["stress", "string", "unicode", "construction", "pushn", "non-bmp",
      "external", "ownership", "shared", "copy-on-write", "alias", "multiplicity"]
    requiredLcnfForms := #["inc", "lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["inc", "lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfFormTrace := some sharedStringPushnFormTrace
    requiredExternals := #[``String.Internal.pushn]
    requiredExecutedExternals := #[``String.Internal.pushn]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.pushn]
    requiredExecutedExternalTrace := some #[``String.Internal.pushn]
    provenance := firProvenance
      "Retain the source while repeated non-BMP push takes its shared copy-on-write path" },
  { id := "string-dec-eq-nul-nonbmp-true"
    entry := ``Source.stringDecEq
    args := #[.string "A\u0000é😀", .string "A\u0000é😀"]
    argSchemas := #[.string, .string]
    resultSchema := .bool
    native := fun _ => .bool (Source.stringDecEq "A\u0000é😀" "A\u0000é😀")
    tags := #["stress", "string", "unicode", "comparison", "equality", "true",
      "nul", "non-bmp", "external", "borrowed"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.decEq]
    requiredExecutedExternals := #[``String.decEq]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.decEq]
    requiredExecutedExternalTrace := some #[``String.decEq]
    provenance := firProvenance
      "Decide exact equality across NUL, BMP, and non-BMP UTF-8 contents" },
  { id := "string-dec-eq-nonbmp-false"
    entry := ``Source.stringDecEq
    args := #[.string "A\u0000é😀", .string "A\u0000é😁"]
    argSchemas := #[.string, .string]
    resultSchema := .bool
    native := fun _ => .bool (Source.stringDecEq "A\u0000é😀" "A\u0000é😁")
    tags := #["stress", "string", "unicode", "comparison", "equality", "false",
      "nul", "non-bmp", "external", "borrowed", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.decEq]
    requiredExecutedExternals := #[``String.decEq]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.decEq]
    requiredExecutedExternalTrace := some #[``String.decEq]
    provenance := firProvenance
      "Reject strings that differ only at one non-BMP scalar" },
  { id := "string-dec-eq-prefix-false"
    entry := ``Source.stringDecEq
    args := #[.string "A", .string "A\u0000"]
    argSchemas := #[.string, .string]
    resultSchema := .bool
    native := fun _ => .bool (Source.stringDecEq "A" "A\u0000")
    tags := #["stress", "string", "comparison", "equality", "false", "prefix",
      "nul", "external", "borrowed", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.decEq]
    requiredExecutedExternals := #[``String.decEq]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.decEq]
    requiredExecutedExternalTrace := some #[``String.decEq]
    provenance := firProvenance
      "Reject a proper prefix when the longer String continues with NUL" },
  { id := "string-dec-lt-bmp-supplementary-true"
    entry := ``Source.stringDecLt
    args := #[.string bmpPrivateUseString, .string supplementaryPlaneString]
    argSchemas := #[.string, .string]
    resultSchema := .bool
    native := fun _ => .bool
      (Source.stringDecLt bmpPrivateUseString supplementaryPlaneString)
    tags := #["stress", "string", "unicode", "comparison", "ordering", "true",
      "bmp", "non-bmp", "external", "borrowed", "utf8", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.decidableLT]
    requiredExecutedExternals := #[``String.decidableLT]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.decidableLT]
    requiredExecutedExternalTrace := some #[``String.decidableLT]
    provenance := firProvenance
      "Order BMP U+E000 before supplementary U+10000 by UTF-8 rather than JS UTF-16" },
  { id := "string-dec-lt-supplementary-bmp-false"
    entry := ``Source.stringDecLt
    args := #[.string supplementaryPlaneString, .string bmpPrivateUseString]
    argSchemas := #[.string, .string]
    resultSchema := .bool
    native := fun _ => .bool
      (Source.stringDecLt supplementaryPlaneString bmpPrivateUseString)
    tags := #["stress", "string", "unicode", "comparison", "ordering", "false",
      "bmp", "non-bmp", "external", "borrowed", "utf8", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.decidableLT]
    requiredExecutedExternals := #[``String.decidableLT]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.decidableLT]
    requiredExecutedExternalTrace := some #[``String.decidableLT]
    provenance := firProvenance
      "Reject the reverse supplementary/BMP order at the UTF-16 discriminator" },
  { id := "string-dec-lt-prefix-true"
    entry := ``Source.stringDecLt
    args := #[.string "A", .string "A\u0000"]
    argSchemas := #[.string, .string]
    resultSchema := .bool
    native := fun _ => .bool (Source.stringDecLt "A" "A\u0000")
    tags := #["stress", "string", "comparison", "ordering", "true", "prefix",
      "nul", "external", "borrowed", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.decidableLT]
    requiredExecutedExternals := #[``String.decidableLT]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.decidableLT]
    requiredExecutedExternalTrace := some #[``String.decidableLT]
    provenance := firProvenance
      "Order a proper String prefix before the longer NUL-extended value" },
  { id := "string-compare-equal"
    entry := ``Source.stringCompareClassify
    args := #[.string "A\u0000é😀", .string "A\u0000é😀"]
    argSchemas := #[.string, .string]
    resultSchema := .nat
    native := fun _ => .nat
      (Source.stringCompareClassify "A\u0000é😀" "A\u0000é😀")
    tags := #["stress", "string", "unicode", "comparison", "ordering", "equal",
      "nul", "non-bmp", "external", "control-flow", "scalar-enum"]
    requiredLcnfForms := #["fap", "extern", "cases", "lit", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "cases", "lit", "return"]
    requiredExecutedLcnfFormTrace := some stringCompareClassifyFormTrace
    requiredExternals := #[``String.compare]
    requiredExecutedExternals := #[``String.compare]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.compare]
    requiredExecutedExternalTrace := some #[``String.compare]
    provenance := firProvenance
      "Classify the scalar Ordering.eq result returned by exact String comparison" },
  { id := "string-compare-bmp-supplementary-lt"
    entry := ``Source.stringCompareClassify
    args := #[.string bmpPrivateUseString, .string supplementaryPlaneString]
    argSchemas := #[.string, .string]
    resultSchema := .nat
    native := fun _ => .nat
      (Source.stringCompareClassify bmpPrivateUseString supplementaryPlaneString)
    tags := #["stress", "string", "unicode", "comparison", "ordering", "less",
      "bmp", "non-bmp", "external", "control-flow", "scalar-enum", "utf8", "boundary"]
    requiredLcnfForms := #["fap", "extern", "cases", "lit", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "cases", "lit", "return"]
    requiredExecutedLcnfFormTrace := some stringCompareClassifyFormTrace
    requiredExternals := #[``String.compare]
    requiredExecutedExternals := #[``String.compare]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.compare]
    requiredExecutedExternalTrace := some #[``String.compare]
    provenance := firProvenance
      "Take the Ordering.lt branch for BMP U+E000 versus supplementary U+10000" },
  { id := "string-compare-supplementary-bmp-gt"
    entry := ``Source.stringCompareClassify
    args := #[.string supplementaryPlaneString, .string bmpPrivateUseString]
    argSchemas := #[.string, .string]
    resultSchema := .nat
    native := fun _ => .nat
      (Source.stringCompareClassify supplementaryPlaneString bmpPrivateUseString)
    tags := #["stress", "string", "unicode", "comparison", "ordering", "greater",
      "bmp", "non-bmp", "external", "control-flow", "scalar-enum", "utf8", "boundary"]
    requiredLcnfForms := #["fap", "extern", "cases", "lit", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "cases", "lit", "return"]
    requiredExecutedLcnfFormTrace := some stringCompareClassifyFormTrace
    requiredExternals := #[``String.compare]
    requiredExecutedExternals := #[``String.compare]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.compare]
    requiredExecutedExternalTrace := some #[``String.compare]
    provenance := firProvenance
      "Take the Ordering.gt branch for the reverse supplementary/BMP order" },
  { id := "string-compare-prefix-lt"
    entry := ``Source.stringCompareClassify
    args := #[.string "A", .string "A\u0000"]
    argSchemas := #[.string, .string]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringCompareClassify "A" "A\u0000")
    tags := #["stress", "string", "comparison", "ordering", "less", "prefix",
      "nul", "external", "control-flow", "scalar-enum", "boundary"]
    requiredLcnfForms := #["fap", "extern", "cases", "lit", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "cases", "lit", "return"]
    requiredExecutedLcnfFormTrace := some stringCompareClassifyFormTrace
    requiredExternals := #[``String.compare]
    requiredExecutedExternals := #[``String.compare]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``String.compare]
    requiredExecutedExternalTrace := some #[``String.compare]
    provenance := firProvenance
      "Take the Ordering.lt branch when equal bytes end at the shorter prefix" },
  exactUInt8BinaryExternalCase
    "uint8-add-overflow" ``Source.addUInt8 Source.addUInt8 ``UInt8.add 255 1
    #["stress", "scalar", "uint8", "external", "arithmetic", "addition",
      "overflow", "wraparound", "boundary"]
    "Wrap maximum UInt8 plus one to zero through the native runtime external",
  exactUInt8BinaryExternalCase
    "uint8-sub-underflow" ``Source.subUInt8 Source.subUInt8 ``UInt8.sub 0 1
    #["stress", "scalar", "uint8", "external", "arithmetic", "subtraction",
      "underflow", "wraparound", "boundary"]
    "Wrap UInt8 zero minus one to the maximum value",
  exactUInt8BinaryExternalCase
    "uint8-mul-overflow" ``Source.mulUInt8 Source.mulUInt8 ``UInt8.mul 128 2
    #["stress", "scalar", "uint8", "external", "arithmetic", "multiplication",
      "overflow", "wraparound", "boundary"]
    "Discard the high multiplication bit at the exact UInt8 width",
  exactUInt8BinaryExternalCase
    "uint8-div-floor" ``Source.divUInt8 Source.divUInt8 ``UInt8.div 255 3
    #["stress", "scalar", "uint8", "external", "arithmetic", "division",
      "floor", "boundary"]
    "Compute unsigned floor division at the UInt8 maximum",
  exactUInt8BinaryExternalCase
    "uint8-div-zero" ``Source.divUInt8 Source.divUInt8 ``UInt8.div 255 0
    #["stress", "scalar", "uint8", "external", "arithmetic", "division",
      "zero-divisor", "boundary"]
    "Pin total UInt8 division by zero to zero",
  exactUInt8BinaryExternalCase
    "uint8-mod-remainder" ``Source.modUInt8 Source.modUInt8 ``UInt8.mod 255 16
    #["stress", "scalar", "uint8", "external", "arithmetic", "remainder",
      "boundary"]
    "Retain the low four bits as the UInt8 remainder",
  exactUInt8BinaryExternalCase
    "uint8-mod-zero" ``Source.modUInt8 Source.modUInt8 ``UInt8.mod 255 0
    #["stress", "scalar", "uint8", "external", "arithmetic", "remainder",
      "zero-divisor", "boundary"]
    "Pin UInt8 remainder by zero to the dividend",
  exactUInt8BinaryExternalCase
    "uint8-land-mixed" ``Source.landUInt8 Source.landUInt8 ``UInt8.land 0xf0 0x3c
    #["stress", "scalar", "uint8", "external", "bitwise", "and", "mixed-bits"]
    "Intersect mixed UInt8 bit groups exactly",
  exactUInt8BinaryExternalCase
    "uint8-lor-mixed" ``Source.lorUInt8 Source.lorUInt8 ``UInt8.lor 0xc0 0x3c
    #["stress", "scalar", "uint8", "external", "bitwise", "or", "mixed-bits"]
    "Union separated UInt8 bit groups across both nibbles",
  exactUInt8BinaryExternalCase
    "uint8-xor-mixed" ``Source.xorUInt8 Source.xorUInt8 ``UInt8.xor 0xf0 0x3c
    #["stress", "scalar", "uint8", "external", "bitwise", "xor", "mixed-bits"]
    "Exclusive-or mixed UInt8 bit groups exactly",
  exactUInt8BinaryExternalCase
    "uint8-shift-left-count-8" ``Source.shiftLeftUInt8 Source.shiftLeftUInt8
    ``UInt8.shiftLeft 0x81 8
    #["stress", "scalar", "uint8", "external", "bitwise", "shift-left",
      "masked-count", "boundary"]
    "Mask a UInt8 left-shift count of eight to zero",
  exactUInt8BinaryExternalCase
    "uint8-shift-left-count-9" ``Source.shiftLeftUInt8 Source.shiftLeftUInt8
    ``UInt8.shiftLeft 0x81 9
    #["stress", "scalar", "uint8", "external", "bitwise", "shift-left",
      "masked-count", "overflow", "boundary"]
    "Mask a UInt8 left-shift count of nine to one and discard the high bit",
  exactUInt8BinaryExternalCase
    "uint8-shift-right-count-8" ``Source.shiftRightUInt8 Source.shiftRightUInt8
    ``UInt8.shiftRight 0x81 8
    #["stress", "scalar", "uint8", "external", "bitwise", "shift-right",
      "masked-count", "boundary"]
    "Mask a UInt8 right-shift count of eight to zero",
  exactUInt8BinaryExternalCase
    "uint8-shift-right-count-9" ``Source.shiftRightUInt8 Source.shiftRightUInt8
    ``UInt8.shiftRight 0x81 9
    #["stress", "scalar", "uint8", "external", "bitwise", "shift-right",
      "masked-count", "logical", "boundary"]
    "Mask a UInt8 right-shift count of nine to one and shift logically",
  exactUInt8UnaryExternalCase
    "uint8-complement-zero" ``Source.complementUInt8 Source.complementUInt8
    ``UInt8.complement 0
    #["stress", "scalar", "uint8", "external", "bitwise", "complement",
      "boundary"]
    "Complement UInt8 zero to the exact eight-bit maximum",
  exactUInt8UnaryExternalCase
    "uint8-neg-one" ``Source.negUInt8 Source.negUInt8 ``UInt8.neg 1
    #["stress", "scalar", "uint8", "external", "arithmetic", "negation",
      "wraparound", "boundary"]
    "Negate UInt8 one modulo 2^8",
  exactUInt8DecisionExternalCase
    "uint8-dec-eq-max-true" ``Source.decideUInt8Eq Source.decideUInt8Eq
    ``UInt8.decEq 255 255
    #["stress", "scalar", "uint8", "external", "decision", "equality",
      "true", "boundary"]
    "Decide equality of two maximum UInt8 values",
  exactUInt8DecisionExternalCase
    "uint8-dec-eq-max-zero-false" ``Source.decideUInt8Eq Source.decideUInt8Eq
    ``UInt8.decEq 255 0
    #["stress", "scalar", "uint8", "external", "decision", "equality",
      "false", "boundary"]
    "Reject equality of maximum and zero UInt8 values",
  exactUInt8DecisionExternalCase
    "uint8-dec-lt-zero-max-true" ``Source.decideUInt8Lt Source.decideUInt8Lt
    ``UInt8.decLt 0 255
    #["stress", "scalar", "uint8", "external", "decision", "ordering",
      "less-than", "true", "boundary"]
    "Order UInt8 zero strictly before the maximum",
  exactUInt8DecisionExternalCase
    "uint8-dec-lt-max-zero-false" ``Source.decideUInt8Lt Source.decideUInt8Lt
    ``UInt8.decLt 255 0
    #["stress", "scalar", "uint8", "external", "decision", "ordering",
      "less-than", "false", "boundary"]
    "Reject strict unsigned ordering from maximum UInt8 to zero",
  exactUInt8DecisionExternalCase
    "uint8-dec-le-max-max-true" ``Source.decideUInt8Le Source.decideUInt8Le
    ``UInt8.decLe 255 255
    #["stress", "scalar", "uint8", "external", "decision", "ordering",
      "less-or-equal", "true", "equality", "boundary"]
    "Accept non-strict ordering at the UInt8 maximum",
  exactUInt8DecisionExternalCase
    "uint8-dec-le-max-zero-false" ``Source.decideUInt8Le Source.decideUInt8Le
    ``UInt8.decLe 255 0
    #["stress", "scalar", "uint8", "external", "decision", "ordering",
      "less-or-equal", "false", "boundary"]
    "Reject non-strict unsigned ordering from maximum UInt8 to zero",
  exactUInt16BinaryExternalCase
    "uint16-add-overflow" ``Source.addUInt16 Source.addUInt16 ``UInt16.add
    0xffff 1
    #["stress", "scalar", "uint16", "external", "arithmetic", "addition",
      "overflow", "wraparound", "boundary"]
    "Wrap maximum UInt16 plus one to zero through the native runtime external",
  exactUInt16BinaryExternalCase
    "uint16-sub-underflow" ``Source.subUInt16 Source.subUInt16 ``UInt16.sub 0 1
    #["stress", "scalar", "uint16", "external", "arithmetic", "subtraction",
      "underflow", "wraparound", "boundary"]
    "Wrap UInt16 zero minus one to the maximum value",
  exactUInt16BinaryExternalCase
    "uint16-mul-overflow" ``Source.mulUInt16 Source.mulUInt16 ``UInt16.mul
    0x8000 2
    #["stress", "scalar", "uint16", "external", "arithmetic", "multiplication",
      "overflow", "wraparound", "boundary"]
    "Discard the high multiplication bit at the exact UInt16 width",
  exactUInt16BinaryExternalCase
    "uint16-div-floor" ``Source.divUInt16 Source.divUInt16 ``UInt16.div
    0xffff 3
    #["stress", "scalar", "uint16", "external", "arithmetic", "division",
      "floor", "boundary"]
    "Compute unsigned floor division at the UInt16 maximum",
  exactUInt16BinaryExternalCase
    "uint16-div-zero" ``Source.divUInt16 Source.divUInt16 ``UInt16.div
    0xffff 0
    #["stress", "scalar", "uint16", "external", "arithmetic", "division",
      "zero-divisor", "boundary"]
    "Pin total UInt16 division by zero to zero",
  exactUInt16BinaryExternalCase
    "uint16-mod-remainder" ``Source.modUInt16 Source.modUInt16 ``UInt16.mod
    0xffff 16
    #["stress", "scalar", "uint16", "external", "arithmetic", "remainder",
      "boundary"]
    "Retain the low four bits as the UInt16 remainder",
  exactUInt16BinaryExternalCase
    "uint16-mod-zero" ``Source.modUInt16 Source.modUInt16 ``UInt16.mod
    0xffff 0
    #["stress", "scalar", "uint16", "external", "arithmetic", "remainder",
      "zero-divisor", "boundary"]
    "Pin UInt16 remainder by zero to the dividend",
  exactUInt16BinaryExternalCase
    "uint16-land-mixed" ``Source.landUInt16 Source.landUInt16 ``UInt16.land
    0xf0f0 0x0ff0
    #["stress", "scalar", "uint16", "external", "bitwise", "and", "mixed-bits"]
    "Intersect alternating UInt16 bit groups exactly",
  exactUInt16BinaryExternalCase
    "uint16-lor-mixed" ``Source.lorUInt16 Source.lorUInt16 ``UInt16.lor
    0xf00f 0x0ff0
    #["stress", "scalar", "uint16", "external", "bitwise", "or", "mixed-bits"]
    "Union separated UInt16 bit groups across the high and low boundaries",
  exactUInt16BinaryExternalCase
    "uint16-xor-mixed" ``Source.xorUInt16 Source.xorUInt16 ``UInt16.xor
    0xf0f0 0x0ff0
    #["stress", "scalar", "uint16", "external", "bitwise", "xor", "mixed-bits"]
    "Exclusive-or alternating UInt16 bit groups exactly",
  exactUInt16BinaryExternalCase
    "uint16-shift-left-count-16" ``Source.shiftLeftUInt16 Source.shiftLeftUInt16
    ``UInt16.shiftLeft 0x8001 16
    #["stress", "scalar", "uint16", "external", "bitwise", "shift-left",
      "masked-count", "boundary"]
    "Mask a UInt16 left-shift count of 16 to zero",
  exactUInt16BinaryExternalCase
    "uint16-shift-left-count-17" ``Source.shiftLeftUInt16 Source.shiftLeftUInt16
    ``UInt16.shiftLeft 0x8001 17
    #["stress", "scalar", "uint16", "external", "bitwise", "shift-left",
      "masked-count", "overflow", "boundary"]
    "Mask a UInt16 left-shift count of 17 to one and discard the high bit",
  exactUInt16BinaryExternalCase
    "uint16-shift-right-count-16" ``Source.shiftRightUInt16 Source.shiftRightUInt16
    ``UInt16.shiftRight 0x8001 16
    #["stress", "scalar", "uint16", "external", "bitwise", "shift-right",
      "masked-count", "boundary"]
    "Mask a UInt16 right-shift count of 16 to zero",
  exactUInt16BinaryExternalCase
    "uint16-shift-right-count-17" ``Source.shiftRightUInt16 Source.shiftRightUInt16
    ``UInt16.shiftRight 0x8001 17
    #["stress", "scalar", "uint16", "external", "bitwise", "shift-right",
      "masked-count", "logical", "boundary"]
    "Mask a UInt16 right-shift count of 17 to one and shift logically",
  exactUInt16UnaryExternalCase
    "uint16-complement-zero" ``Source.complementUInt16 Source.complementUInt16
    ``UInt16.complement 0
    #["stress", "scalar", "uint16", "external", "bitwise", "complement",
      "boundary"]
    "Complement UInt16 zero to the exact 16-bit maximum",
  exactUInt16UnaryExternalCase
    "uint16-neg-one" ``Source.negUInt16 Source.negUInt16 ``UInt16.neg 1
    #["stress", "scalar", "uint16", "external", "arithmetic", "negation",
      "wraparound", "boundary"]
    "Negate UInt16 one modulo 2^16",
  exactUInt16DecisionExternalCase
    "uint16-dec-eq-max-true" ``Source.decideUInt16Eq Source.decideUInt16Eq
    ``UInt16.decEq 0xffff 0xffff
    #["stress", "scalar", "uint16", "external", "decision", "equality",
      "true", "boundary"]
    "Decide equality of two maximum UInt16 values",
  exactUInt16DecisionExternalCase
    "uint16-dec-eq-max-zero-false" ``Source.decideUInt16Eq Source.decideUInt16Eq
    ``UInt16.decEq 0xffff 0
    #["stress", "scalar", "uint16", "external", "decision", "equality",
      "false", "boundary"]
    "Reject equality of maximum and zero UInt16 values",
  exactUInt16DecisionExternalCase
    "uint16-dec-lt-zero-max-true" ``Source.decideUInt16Lt Source.decideUInt16Lt
    ``UInt16.decLt 0 0xffff
    #["stress", "scalar", "uint16", "external", "decision", "ordering",
      "less-than", "true", "boundary"]
    "Order UInt16 zero strictly before the maximum",
  exactUInt16DecisionExternalCase
    "uint16-dec-lt-max-zero-false" ``Source.decideUInt16Lt Source.decideUInt16Lt
    ``UInt16.decLt 0xffff 0
    #["stress", "scalar", "uint16", "external", "decision", "ordering",
      "less-than", "false", "boundary"]
    "Reject strict unsigned ordering from maximum UInt16 to zero",
  exactUInt16DecisionExternalCase
    "uint16-dec-le-max-max-true" ``Source.decideUInt16Le Source.decideUInt16Le
    ``UInt16.decLe 0xffff 0xffff
    #["stress", "scalar", "uint16", "external", "decision", "ordering",
      "less-or-equal", "true", "equality", "boundary"]
    "Accept non-strict ordering at the UInt16 maximum",
  exactUInt16DecisionExternalCase
    "uint16-dec-le-max-zero-false" ``Source.decideUInt16Le Source.decideUInt16Le
    ``UInt16.decLe 0xffff 0
    #["stress", "scalar", "uint16", "external", "decision", "ordering",
      "less-or-equal", "false", "boundary"]
    "Reject non-strict unsigned ordering from maximum UInt16 to zero",
  exactUInt32BinaryExternalCase
    "uint32-add-overflow" ``Source.addUInt32 Source.addUInt32 ``UInt32.add
    4294967295 1
    #["stress", "scalar", "uint32", "external", "arithmetic", "addition",
      "overflow", "wraparound", "boundary"]
    "Wrap maximum UInt32 plus one to zero through the native runtime external",
  exactUInt32BinaryExternalCase
    "uint32-sub-underflow" ``Source.subUInt32 Source.subUInt32 ``UInt32.sub
    0 1
    #["stress", "scalar", "uint32", "external", "arithmetic", "subtraction",
      "underflow", "wraparound", "boundary"]
    "Wrap UInt32 zero minus one to the maximum value",
  exactUInt32BinaryExternalCase
    "uint32-mul-overflow" ``Source.mulUInt32 Source.mulUInt32 ``UInt32.mul
    2147483648 2
    #["stress", "scalar", "uint32", "external", "arithmetic", "multiplication",
      "overflow", "wraparound", "boundary"]
    "Discard the high multiplication bit at the exact UInt32 width",
  exactUInt32BinaryExternalCase
    "uint32-div-floor" ``Source.divUInt32 Source.divUInt32 ``UInt32.div
    4294967295 3
    #["stress", "scalar", "uint32", "external", "arithmetic", "division",
      "floor", "boundary"]
    "Compute unsigned floor division at the UInt32 maximum",
  exactUInt32BinaryExternalCase
    "uint32-div-zero" ``Source.divUInt32 Source.divUInt32 ``UInt32.div
    4294967295 0
    #["stress", "scalar", "uint32", "external", "arithmetic", "division",
      "zero-divisor", "boundary"]
    "Pin total UInt32 division by zero to zero",
  exactUInt32BinaryExternalCase
    "uint32-mod-remainder" ``Source.modUInt32 Source.modUInt32 ``UInt32.mod
    4294967295 16
    #["stress", "scalar", "uint32", "external", "arithmetic", "remainder",
      "boundary"]
    "Retain the low four bits as the UInt32 remainder",
  exactUInt32BinaryExternalCase
    "uint32-mod-zero" ``Source.modUInt32 Source.modUInt32 ``UInt32.mod
    4294967295 0
    #["stress", "scalar", "uint32", "external", "arithmetic", "remainder",
      "zero-divisor", "boundary"]
    "Pin UInt32 remainder by zero to the dividend",
  exactUInt32BinaryExternalCase
    "uint32-land-mixed" ``Source.landUInt32 Source.landUInt32 ``UInt32.land
    0xf0f0f0f0 0x0ff00ff0
    #["stress", "scalar", "uint32", "external", "bitwise", "and", "mixed-bits"]
    "Intersect alternating UInt32 bit groups exactly",
  exactUInt32BinaryExternalCase
    "uint32-lor-mixed" ``Source.lorUInt32 Source.lorUInt32 ``UInt32.lor
    0xf000000f 0x0ff00ff0
    #["stress", "scalar", "uint32", "external", "bitwise", "or", "mixed-bits"]
    "Union separated UInt32 bit groups across the high and low boundaries",
  exactUInt32BinaryExternalCase
    "uint32-xor-mixed" ``Source.xorUInt32 Source.xorUInt32 ``UInt32.xor
    0xf0f0f0f0 0x0ff00ff0
    #["stress", "scalar", "uint32", "external", "bitwise", "xor", "mixed-bits"]
    "Exclusive-or alternating UInt32 bit groups exactly",
  exactUInt32BinaryExternalCase
    "uint32-shift-left-count-32" ``Source.shiftLeftUInt32 Source.shiftLeftUInt32
    ``UInt32.shiftLeft 0x80000001 32
    #["stress", "scalar", "uint32", "external", "bitwise", "shift-left",
      "masked-count", "boundary"]
    "Mask a UInt32 left-shift count of 32 to zero",
  exactUInt32BinaryExternalCase
    "uint32-shift-left-count-33" ``Source.shiftLeftUInt32 Source.shiftLeftUInt32
    ``UInt32.shiftLeft 0x80000001 33
    #["stress", "scalar", "uint32", "external", "bitwise", "shift-left",
      "masked-count", "overflow", "boundary"]
    "Mask a UInt32 left-shift count of 33 to one and discard the high bit",
  exactUInt32BinaryExternalCase
    "uint32-shift-right-count-32" ``Source.shiftRightUInt32 Source.shiftRightUInt32
    ``UInt32.shiftRight 0x80000001 32
    #["stress", "scalar", "uint32", "external", "bitwise", "shift-right",
      "masked-count", "boundary"]
    "Mask a UInt32 right-shift count of 32 to zero",
  exactUInt32BinaryExternalCase
    "uint32-shift-right-count-33" ``Source.shiftRightUInt32 Source.shiftRightUInt32
    ``UInt32.shiftRight 0x80000001 33
    #["stress", "scalar", "uint32", "external", "bitwise", "shift-right",
      "masked-count", "logical", "boundary"]
    "Mask a UInt32 right-shift count of 33 to one and shift logically",
  exactUInt32UnaryExternalCase
    "uint32-complement-zero" ``Source.complementUInt32 Source.complementUInt32
    ``UInt32.complement 0
    #["stress", "scalar", "uint32", "external", "bitwise", "complement",
      "boundary"]
    "Complement UInt32 zero to the exact 32-bit maximum",
  exactUInt32UnaryExternalCase
    "uint32-neg-one" ``Source.negUInt32 Source.negUInt32 ``UInt32.neg 1
    #["stress", "scalar", "uint32", "external", "arithmetic", "negation",
      "wraparound", "boundary"]
    "Negate UInt32 one modulo 2^32",
  exactUInt32DecisionExternalCase
    "uint32-dec-eq-max-true" ``Source.decideUInt32Eq Source.decideUInt32Eq
    ``UInt32.decEq 4294967295 4294967295
    #["stress", "scalar", "uint32", "external", "decision", "equality",
      "true", "boundary"]
    "Decide equality of two maximum UInt32 values",
  exactUInt32DecisionExternalCase
    "uint32-dec-eq-max-zero-false" ``Source.decideUInt32Eq Source.decideUInt32Eq
    ``UInt32.decEq 4294967295 0
    #["stress", "scalar", "uint32", "external", "decision", "equality",
      "false", "boundary"]
    "Reject equality of maximum and zero UInt32 values",
  exactUInt32DecisionExternalCase
    "uint32-dec-lt-zero-max-true" ``Source.decideUInt32Lt Source.decideUInt32Lt
    ``UInt32.decLt 0 4294967295
    #["stress", "scalar", "uint32", "external", "decision", "ordering",
      "less-than", "true", "boundary"]
    "Order UInt32 zero strictly before the maximum",
  exactUInt32DecisionExternalCase
    "uint32-dec-lt-max-zero-false" ``Source.decideUInt32Lt Source.decideUInt32Lt
    ``UInt32.decLt 4294967295 0
    #["stress", "scalar", "uint32", "external", "decision", "ordering",
      "less-than", "false", "boundary"]
    "Reject strict unsigned ordering from maximum UInt32 to zero",
  exactUInt32DecisionExternalCase
    "uint32-dec-le-max-max-true" ``Source.decideUInt32Le Source.decideUInt32Le
    ``UInt32.decLe 4294967295 4294967295
    #["stress", "scalar", "uint32", "external", "decision", "ordering",
      "less-or-equal", "true", "equality", "boundary"]
    "Accept non-strict ordering at the UInt32 maximum",
  exactUInt32DecisionExternalCase
    "uint32-dec-le-max-zero-false" ``Source.decideUInt32Le Source.decideUInt32Le
    ``UInt32.decLe 4294967295 0
    #["stress", "scalar", "uint32", "external", "decision", "ordering",
      "less-or-equal", "false", "boundary"]
    "Reject non-strict unsigned ordering from maximum UInt32 to zero",
  exactUInt64BinaryExternalCase
    "uint64-add-overflow" ``Source.addUInt64 Source.addUInt64 ``UInt64.add
    0xffffffffffffffff 1
    #["stress", "scalar", "uint64", "external", "arithmetic", "addition",
      "overflow", "wraparound", "boundary", "i64"]
    "Wrap maximum UInt64 plus one to zero through the native runtime external",
  exactUInt64BinaryExternalCase
    "uint64-sub-underflow" ``Source.subUInt64 Source.subUInt64 ``UInt64.sub
    0 1
    #["stress", "scalar", "uint64", "external", "arithmetic", "subtraction",
      "underflow", "wraparound", "boundary", "i64"]
    "Wrap UInt64 zero minus one to the maximum value",
  exactUInt64BinaryExternalCase
    "uint64-mul-overflow" ``Source.mulUInt64 Source.mulUInt64 ``UInt64.mul
    0x8000000000000000 2
    #["stress", "scalar", "uint64", "external", "arithmetic", "multiplication",
      "overflow", "wraparound", "boundary", "i64"]
    "Discard the high multiplication bit at the exact UInt64 width",
  exactUInt64BinaryExternalCase
    "uint64-div-floor" ``Source.divUInt64 Source.divUInt64 ``UInt64.div
    0xffffffffffffffff 3
    #["stress", "scalar", "uint64", "external", "arithmetic", "division",
      "floor", "boundary", "i64"]
    "Compute unsigned floor division at the UInt64 maximum",
  exactUInt64BinaryExternalCase
    "uint64-div-zero" ``Source.divUInt64 Source.divUInt64 ``UInt64.div
    0xffffffffffffffff 0
    #["stress", "scalar", "uint64", "external", "arithmetic", "division",
      "zero-divisor", "boundary", "i64"]
    "Pin total UInt64 division by zero to zero",
  exactUInt64BinaryExternalCase
    "uint64-mod-remainder" ``Source.modUInt64 Source.modUInt64 ``UInt64.mod
    0xffffffffffffffff 16
    #["stress", "scalar", "uint64", "external", "arithmetic", "remainder",
      "boundary", "i64"]
    "Retain the low four bits as the UInt64 remainder",
  exactUInt64BinaryExternalCase
    "uint64-mod-zero" ``Source.modUInt64 Source.modUInt64 ``UInt64.mod
    0xffffffffffffffff 0
    #["stress", "scalar", "uint64", "external", "arithmetic", "remainder",
      "zero-divisor", "boundary", "i64"]
    "Pin UInt64 remainder by zero to the dividend",
  exactUInt64BinaryExternalCase
    "uint64-land-mixed" ``Source.landUInt64 Source.landUInt64 ``UInt64.land
    0xf0f0f0f0f0f0f0f0 0x0ff00ff00ff00ff0
    #["stress", "scalar", "uint64", "external", "bitwise", "and", "mixed-bits",
      "i64"]
    "Intersect alternating UInt64 bit groups exactly",
  exactUInt64BinaryExternalCase
    "uint64-lor-mixed" ``Source.lorUInt64 Source.lorUInt64 ``UInt64.lor
    0xf00000000000000f 0x0ff00ff00ff00ff0
    #["stress", "scalar", "uint64", "external", "bitwise", "or", "mixed-bits",
      "i64"]
    "Union separated UInt64 bit groups across the high and low boundaries",
  exactUInt64BinaryExternalCase
    "uint64-xor-mixed" ``Source.xorUInt64 Source.xorUInt64 ``UInt64.xor
    0xf0f0f0f0f0f0f0f0 0x0ff00ff00ff00ff0
    #["stress", "scalar", "uint64", "external", "bitwise", "xor", "mixed-bits",
      "i64"]
    "Exclusive-or alternating UInt64 bit groups exactly",
  exactUInt64BinaryExternalCase
    "uint64-shift-left-count-64" ``Source.shiftLeftUInt64 Source.shiftLeftUInt64
    ``UInt64.shiftLeft 0x8000000000000001 64
    #["stress", "scalar", "uint64", "external", "bitwise", "shift-left",
      "masked-count", "boundary", "i64"]
    "Mask a UInt64 left-shift count of 64 to zero",
  exactUInt64BinaryExternalCase
    "uint64-shift-left-count-65" ``Source.shiftLeftUInt64 Source.shiftLeftUInt64
    ``UInt64.shiftLeft 0x8000000000000001 65
    #["stress", "scalar", "uint64", "external", "bitwise", "shift-left",
      "masked-count", "overflow", "boundary", "i64"]
    "Mask a UInt64 left-shift count of 65 to one and discard the high bit",
  exactUInt64BinaryExternalCase
    "uint64-shift-right-count-64" ``Source.shiftRightUInt64 Source.shiftRightUInt64
    ``UInt64.shiftRight 0x8000000000000001 64
    #["stress", "scalar", "uint64", "external", "bitwise", "shift-right",
      "masked-count", "boundary", "i64"]
    "Mask a UInt64 right-shift count of 64 to zero",
  exactUInt64BinaryExternalCase
    "uint64-shift-right-count-65" ``Source.shiftRightUInt64 Source.shiftRightUInt64
    ``UInt64.shiftRight 0x8000000000000001 65
    #["stress", "scalar", "uint64", "external", "bitwise", "shift-right",
      "masked-count", "logical", "boundary", "i64"]
    "Mask a UInt64 right-shift count of 65 to one and shift logically",
  exactUInt64UnaryExternalCase
    "uint64-complement-zero" ``Source.complementUInt64 Source.complementUInt64
    ``UInt64.complement 0
    #["stress", "scalar", "uint64", "external", "bitwise", "complement",
      "boundary", "i64"]
    "Complement UInt64 zero to the exact 64-bit maximum",
  exactUInt64UnaryExternalCase
    "uint64-neg-one" ``Source.negUInt64 Source.negUInt64 ``UInt64.neg 1
    #["stress", "scalar", "uint64", "external", "arithmetic", "negation",
      "wraparound", "boundary", "i64"]
    "Negate UInt64 one modulo 2^64",
  exactUInt64DecisionExternalCase
    "uint64-dec-eq-max-true" ``Source.decideUInt64Eq Source.decideUInt64Eq
    ``UInt64.decEq 0xffffffffffffffff 0xffffffffffffffff
    #["stress", "scalar", "uint64", "external", "decision", "equality",
      "true", "boundary", "i64"]
    "Decide equality of two maximum UInt64 values",
  exactUInt64DecisionExternalCase
    "uint64-dec-eq-max-zero-false" ``Source.decideUInt64Eq Source.decideUInt64Eq
    ``UInt64.decEq 0xffffffffffffffff 0
    #["stress", "scalar", "uint64", "external", "decision", "equality",
      "false", "boundary", "i64"]
    "Reject equality of maximum and zero UInt64 values",
  exactUInt64DecisionExternalCase
    "uint64-dec-lt-zero-max-true" ``Source.decideUInt64Lt Source.decideUInt64Lt
    ``UInt64.decLt 0 0xffffffffffffffff
    #["stress", "scalar", "uint64", "external", "decision", "ordering",
      "less-than", "true", "boundary", "i64"]
    "Order UInt64 zero strictly before the maximum",
  exactUInt64DecisionExternalCase
    "uint64-dec-lt-max-zero-false" ``Source.decideUInt64Lt Source.decideUInt64Lt
    ``UInt64.decLt 0xffffffffffffffff 0
    #["stress", "scalar", "uint64", "external", "decision", "ordering",
      "less-than", "false", "boundary", "i64"]
    "Reject strict unsigned ordering from maximum UInt64 to zero",
  exactUInt64DecisionExternalCase
    "uint64-dec-le-max-max-true" ``Source.decideUInt64Le Source.decideUInt64Le
    ``UInt64.decLe 0xffffffffffffffff 0xffffffffffffffff
    #["stress", "scalar", "uint64", "external", "decision", "ordering",
      "less-or-equal", "true", "equality", "boundary", "i64"]
    "Accept non-strict ordering at the UInt64 maximum",
  exactUInt64DecisionExternalCase
    "uint64-dec-le-max-zero-false" ``Source.decideUInt64Le Source.decideUInt64Le
    ``UInt64.decLe 0xffffffffffffffff 0
    #["stress", "scalar", "uint64", "external", "decision", "ordering",
      "less-or-equal", "false", "boundary", "i64"]
    "Reject non-strict unsigned ordering from maximum UInt64 to zero"]

end Fir.Validation.Corpus
