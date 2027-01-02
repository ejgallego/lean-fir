module

public import Fir.Validation.Corpus.Basic

/-! Validation cases for `ByteArray.mk`, which packs an `Array UInt8`. -/

public section

namespace Fir.Validation.Corpus

private def packedPairDatum (value : Array UInt8 × ByteArray) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[uint8ArrayDatum value.1, byteArrayDatum value.2]

private def ownerDatum (value : Source.CachedSharedByteArrayOwner) : ValidationDatum :=
  .ctor "CachedSharedByteArrayOwner.mk" 0
    #[byteArrayDatum value.left, byteArrayDatum value.right, .nat value.payload]

private def ownerSchema : ValidationSchema :=
  .ctor "CachedSharedByteArrayOwner.mk" 0 #[.bytes, .bytes, .nat]

private def cachedResultDatum
    (value : Source.CachedSharedByteArrayOwner × ByteArray × ByteArray ×
      Source.CachedSharedByteArrayOwner) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[ownerDatum value.1,
    .ctor "Prod.mk" 0 #[byteArrayDatum value.2.1,
      .ctor "Prod.mk" 0 #[byteArrayDatum value.2.2.1, ownerDatum value.2.2.2]]]

private def cachedResultSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[ownerSchema,
    .ctor "Prod.mk" 0 #[.bytes, .ctor "Prod.mk" 0 #[.bytes, ownerSchema]]]

private def packCase (id : String) (bytes : Array UInt8) (tags : Array String)
    (description : String) : Case :=
  { id
    entry := ``Source.byteArrayPack
    args := #[uint8ArrayDatum bytes]
    argSchemas := #[.array (.boxed (.bits 8))]
    resultSchema := .bytes
    native := fun _ => byteArrayDatum (Source.byteArrayPack bytes)
    tags := #["stress", "byte-array", "byte-array-mk", "array", "uint8", "external",
      "ownership", "unique"] ++ tags
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some #["fap", "extern", "return"]
    requiredExternals := #[``ByteArray.mk]
    requiredExecutedExternals := #[``ByteArray.mk]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``ByteArray.mk]
    requiredExecutedExternalTrace := some #[``ByteArray.mk]
    provenance := firProvenance description }

def byteArrayMkCases : Array Case := #[
  packCase "byte-array-mk-empty" #[] #["empty", "boundary"]
    "Pack an empty array",
  packCase "byte-array-mk-bounds" #[0, 127, 128, 255] #["boundary"]
    "Pack the smallest and the largest byte, and both sides of the sign bit",
  { id := "byte-array-mk-shared"
    entry := ``Source.byteArrayPackShared
    args := #[uint8ArrayDatum #[0, 255]]
    argSchemas := #[.array (.boxed (.bits 8))]
    resultSchema := .ctor "Prod.mk" 0 #[.array (.boxed (.bits 8)), .bytes]
    native := fun _ => packedPairDatum (Source.byteArrayPackShared #[0, 255])
    tags := #["stress", "byte-array", "byte-array-mk", "array", "uint8", "external",
      "ownership", "shared", "alias-preservation"]
    requiredLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfFormTrace := some #["inc", "fap", "extern", "ctor", "return"]
    requiredExternals := #[``ByteArray.mk]
    requiredExecutedExternals := #[``ByteArray.mk]
    requiredExecutedExternalCounts := exactlyOnceExternalCounts #[``ByteArray.mk]
    requiredExecutedExternalTrace := some #[``ByteArray.mk]
    provenance := firProvenance
      "Pack an array with two owners: the call takes one and the other still reads it" },
  { id := "byte-array-mk-spare-capacity"
    entry := ``Source.byteArrayPackPushed
    args := #[.nat 4, .bits 8 0, .bits 8 255]
    argSchemas := #[.nat, .bits 8, .bits 8]
    resultSchema := .bytes
    native := fun _ => byteArrayDatum (Source.byteArrayPackPushed 4 0 255)
    tags := #["stress", "byte-array", "byte-array-mk", "array", "uint8", "external",
      "ownership", "unique", "capacity", "push"]
    requiredLcnfForms := #["fap", "extern", "box", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "box", "return"]
    requiredExecutedLcnfFormTrace := some
      #["fap", "extern", "box", "fap", "extern", "box", "fap", "extern", "fap", "extern",
        "return"]
    requiredExternals := #[``Array.emptyWithCapacity, ``Array.push, ``ByteArray.mk]
    requiredExecutedExternals := #[``Array.emptyWithCapacity, ``Array.push, ``ByteArray.mk]
    requiredExecutedExternalCounts :=
      #[{ external := ``Array.emptyWithCapacity, minimum := 1, maximum := some 1 },
        { external := ``Array.push, minimum := 2, maximum := some 2 },
        { external := ``ByteArray.mk, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some
      #[``Array.emptyWithCapacity, ``Array.push, ``Array.push, ``ByteArray.mk]
    provenance := firProvenance
      "Pack an array with four slots and two elements: only the elements count" },
  { id := "byte-array-mk-cached-copy-on-write"
    entry := ``Source.cachedSharedByteArrayCopyOnWrite
    dependencies := #[``Source.cachedSharedByteArrayOwner]
    args := #[.nat 2]
    argSchemas := #[.nat]
    resultSchema := cachedResultSchema
    native := fun _ => cachedResultDatum (Source.cachedSharedByteArrayCopyOnWrite 2)
    tags := #["stress", "byte-array", "byte-array-mk", "external", "ownership", "persistent",
      "nullary-cache", "recursive-persistence", "cache-miss", "cache-hit",
      "repeated-child-alias", "outside-alias", "alias-preservation", "shared-dag",
      "copy-on-write", "mutation"]
    requiredLcnfForms := #["fap", "lit", "return", "extern", "box", "inc", "ctor", "oproj"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "extern", "box", "inc", "ctor", "oproj"]
    requiredExecutedLcnfFormTrace := some
      #["fap", "fap", "fap", "lit", "return", "fap", "fap", "lit", "fap", "lit", "fap", "lit",
        "fap", "lit", "lit", "fap", "extern", "box", "fap", "extern", "return", "box", "inc",
        "fap", "extern", "return", "box", "inc", "fap", "extern", "return", "box", "inc",
        "fap", "extern", "return", "inc", "fap", "extern", "return", "inc", "inc", "ctor",
        "return", "inc", "return", "oproj", "oproj", "lit", "inc", "fap", "extern", "inc",
        "ctor", "inc", "ctor", "ctor", "return"]
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals :=
      #[``Array.emptyWithCapacity, ``Array.push, ``ByteArray.mk, ``ByteArray.set!]
    requiredExecutedExternals :=
      #[``Array.emptyWithCapacity, ``Array.push, ``ByteArray.mk, ``ByteArray.set!]
    requiredExecutedExternalCounts :=
      #[{ external := ``Array.emptyWithCapacity, minimum := 1, maximum := some 1 },
        { external := ``Array.push, minimum := 4, maximum := some 4 },
        { external := ``ByteArray.mk, minimum := 1, maximum := some 1 },
        { external := ``ByteArray.set!, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some
      #[``Array.emptyWithCapacity, ``Array.push, ``Array.push, ``Array.push, ``Array.push,
        ``ByteArray.mk, ``ByteArray.set!]
    provenance := firProvenance
      "Pack a cached ByteArray in compiled source, change a copy of one repeated child and read the cache again" }]

end Fir.Validation.Corpus
