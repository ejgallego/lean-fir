module

public import Fir.Validation.Corpus.Basic

/-! Validation cases: part 2 of 3 of `preConversionCases`, in corpus order. -/

public section

namespace Fir.Validation.Corpus

def preConversionCases2 : Array Case := #[
  { id := "string-length-ascii"
    entry := ``Source.stringLength
    args := #[.string "Lean"]
    argSchemas := #[.string]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringLength "Lean")
    tags := #["stress", "string", "unicode", "measurement", "length", "ascii",
      "external"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.length]
    requiredExecutedExternals := #[``String.Internal.length]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.length]
    requiredExecutedExternalTrace := some #[``String.Internal.length]
    provenance := firProvenance
      "Measure ASCII String character length through exact external dispatch" },
  { id := "string-length-nul-bmp-nonbmp"
    entry := ``Source.stringLength
    args := #[.string "\u0000é😀"]
    argSchemas := #[.string]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringLength "\u0000é😀")
    tags := #["stress", "string", "unicode", "measurement", "length", "nul",
      "bmp", "non-bmp", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.length]
    requiredExecutedExternals := #[``String.Internal.length]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.length]
    requiredExecutedExternalTrace := some #[``String.Internal.length]
    provenance := firProvenance
      "Count embedded NUL, BMP, and non-BMP characters as three scalar values" },
  { id := "string-utf8-byte-size-empty"
    entry := ``Source.stringUtf8ByteSize
    args := #[.string ""]
    argSchemas := #[.string]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringUtf8ByteSize "")
    tags := #["stress", "string", "unicode", "measurement", "utf8", "bytes",
      "empty", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.utf8ByteSize]
    requiredExecutedExternals := #[``String.utf8ByteSize]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.utf8ByteSize]
    requiredExecutedExternalTrace := some #[``String.utf8ByteSize]
    provenance := firProvenance
      "Measure zero UTF-8 bytes in the empty String heap object" },
  { id := "string-utf8-byte-size-ascii"
    entry := ``Source.stringUtf8ByteSize
    args := #[.string "Lean"]
    argSchemas := #[.string]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringUtf8ByteSize "Lean")
    tags := #["stress", "string", "unicode", "measurement", "utf8", "bytes",
      "ascii", "external"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.utf8ByteSize]
    requiredExecutedExternals := #[``String.utf8ByteSize]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.utf8ByteSize]
    requiredExecutedExternalTrace := some #[``String.utf8ByteSize]
    provenance := firProvenance
      "Measure one UTF-8 byte per ASCII character through exact dispatch" },
  { id := "string-utf8-byte-size-nul-bmp-nonbmp"
    entry := ``Source.stringUtf8ByteSize
    args := #[.string "\u0000é😀"]
    argSchemas := #[.string]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringUtf8ByteSize "\u0000é😀")
    tags := #["stress", "string", "unicode", "measurement", "utf8", "bytes",
      "nul", "bmp", "non-bmp", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.utf8ByteSize]
    requiredExecutedExternals := #[``String.utf8ByteSize]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.utf8ByteSize]
    requiredExecutedExternalTrace := some #[``String.utf8ByteSize]
    provenance := firProvenance
      "Measure NUL, BMP, and non-BMP UTF-8 widths as one, two, and four bytes" },
  { id := "string-pos-of-nonbmp-found"
    entry := ``Source.stringPosOfNonBmp
    args := #[.string "Aé😀Z"]
    argSchemas := #[.string]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringPosOfNonBmp "Aé😀Z")
    tags := #["stress", "string", "unicode", "navigation", "search", "non-bmp",
      "found", "byte-position", "external", "boundary"]
    requiredLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some #["lit", "fap", "extern", "return"]
    requiredExternals := #[``String.Internal.posOf]
    requiredExecutedExternals := #[``String.Internal.posOf]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.posOf]
    requiredExecutedExternalTrace := some #[``String.Internal.posOf]
    provenance := firProvenance
      "Find a non-BMP scalar at its raw UTF-8 byte position" },
  { id := "string-pos-of-nonbmp-missing"
    entry := ``Source.stringPosOfNonBmp
    args := #[.string "AéZ"]
    argSchemas := #[.string]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringPosOfNonBmp "AéZ")
    tags := #["stress", "string", "unicode", "navigation", "search", "non-bmp",
      "missing", "end-position", "external", "boundary"]
    requiredLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some #["lit", "fap", "extern", "return"]
    requiredExternals := #[``String.Internal.posOf]
    requiredExecutedExternals := #[``String.Internal.posOf]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.posOf]
    requiredExecutedExternalTrace := some #[``String.Internal.posOf]
    provenance := firProvenance
      "Return the UTF-8 end position when a non-BMP scalar is absent" },
  { id := "string-offset-of-pos-scalar-boundary"
    entry := ``Source.stringOffsetOfPos
    args := #[.string "Aé😀Z", .nat 3]
    argSchemas := #[.string, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringOffsetOfPos "Aé😀Z" 3)
    tags := #["stress", "string", "unicode", "navigation", "offset",
      "scalar-boundary", "byte-position", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.offsetOfPos]
    requiredExecutedExternals := #[``String.Internal.offsetOfPos]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.offsetOfPos]
    requiredExecutedExternalTrace := some #[``String.Internal.offsetOfPos]
    provenance := firProvenance
      "Convert the non-BMP scalar's exact UTF-8 boundary to character offset" },
  { id := "string-offset-of-pos-inside-nonbmp"
    entry := ``Source.stringOffsetOfPos
    args := #[.string "Aé😀Z", .nat 4]
    argSchemas := #[.string, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringOffsetOfPos "Aé😀Z" 4)
    tags := #["stress", "string", "unicode", "navigation", "offset", "non-bmp",
      "continuation-byte", "round-forward", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.offsetOfPos]
    requiredExecutedExternals := #[``String.Internal.offsetOfPos]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.offsetOfPos]
    requiredExecutedExternalTrace := some #[``String.Internal.offsetOfPos]
    provenance := firProvenance
      "Round a position inside a four-byte scalar to the following offset" },
  { id := "string-offset-of-pos-past-end"
    entry := ``Source.stringOffsetOfPos
    args := #[.string "Aé😀Z", .nat 50]
    argSchemas := #[.string, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringOffsetOfPos "Aé😀Z" 50)
    tags := #["stress", "string", "unicode", "navigation", "offset", "past-end",
      "character-length", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.offsetOfPos]
    requiredExecutedExternals := #[``String.Internal.offsetOfPos]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.offsetOfPos]
    requiredExecutedExternalTrace := some #[``String.Internal.offsetOfPos]
    provenance := firProvenance
      "Clamp a far past-end byte position to the String character length" },
  { id := "string-next-nonbmp-leader"
    entry := ``Source.stringNext
    args := #[.string "Aé😀Z", .nat 3]
    argSchemas := #[.string, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringNext "Aé😀Z" 3)
    tags := #["stress", "string", "unicode", "navigation", "next", "non-bmp",
      "leading-byte", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.next]
    requiredExecutedExternals := #[``String.Internal.next]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.next]
    requiredExecutedExternalTrace := some #[``String.Internal.next]
    provenance := firProvenance
      "Advance over all four UTF-8 bytes from a non-BMP leading byte" },
  { id := "string-next-continuation-byte"
    entry := ``Source.stringNext
    args := #[.string "Aé😀Z", .nat 4]
    argSchemas := #[.string, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringNext "Aé😀Z" 4)
    tags := #["stress", "string", "unicode", "navigation", "next", "non-bmp",
      "continuation-byte", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.next]
    requiredExecutedExternals := #[``String.Internal.next]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.next]
    requiredExecutedExternalTrace := some #[``String.Internal.next]
    provenance := firProvenance
      "Advance exactly one byte from inside a non-BMP UTF-8 scalar" },
  { id := "string-next-end"
    entry := ``Source.stringNext
    args := #[.string "Aé😀Z", .nat 8]
    argSchemas := #[.string, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.stringNext "Aé😀Z" 8)
    tags := #["stress", "string", "unicode", "navigation", "next", "end",
      "past-end", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.next]
    requiredExecutedExternals := #[``String.Internal.next]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.next]
    requiredExecutedExternalTrace := some #[``String.Internal.next]
    provenance := firProvenance
      "Advance one byte beyond the exact UTF-8 end position" },
  { id := "string-extract-full"
    entry := ``Source.stringExtract
    args := #[.string "Aé😀Z", .nat 0, .nat 8]
    argSchemas := #[.string, .nat, .nat]
    resultSchema := .string
    native := fun _ => .string (Source.stringExtract "Aé😀Z" 0 8)
    tags := #["stress", "string", "unicode", "extract", "allocation", "full",
      "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.extract]
    requiredExecutedExternals := #[``String.Internal.extract]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.extract]
    requiredExecutedExternalTrace := some #[``String.Internal.extract]
    provenance := firProvenance
      "Allocate the complete String from exact start and end byte positions" },
  { id := "string-extract-nonbmp"
    entry := ``Source.stringExtract
    args := #[.string "Aé😀Z", .nat 3, .nat 7]
    argSchemas := #[.string, .nat, .nat]
    resultSchema := .string
    native := fun _ => .string (Source.stringExtract "Aé😀Z" 3 7)
    tags := #["stress", "string", "unicode", "extract", "allocation", "non-bmp",
      "scalar-boundary", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.extract]
    requiredExecutedExternals := #[``String.Internal.extract]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.extract]
    requiredExecutedExternalTrace := some #[``String.Internal.extract]
    provenance := firProvenance
      "Extract exactly one non-BMP scalar across its four UTF-8 bytes" },
  { id := "string-extract-invalid-begin"
    entry := ``Source.stringExtract
    args := #[.string "Aé😀Z", .nat 4, .nat 7]
    argSchemas := #[.string, .nat, .nat]
    resultSchema := .string
    native := fun _ => .string (Source.stringExtract "Aé😀Z" 4 7)
    tags := #["stress", "string", "unicode", "extract", "allocation", "non-bmp",
      "invalid-begin", "continuation-byte", "regression", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.extract]
    requiredExecutedExternals := #[``String.Internal.extract]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.extract]
    requiredExecutedExternalTrace := some #[``String.Internal.extract]
    provenance := firProvenance
      "Return empty when the begin position is inside a non-BMP scalar" },
  { id := "string-extract-invalid-end"
    entry := ``Source.stringExtract
    args := #[.string "Aé😀Z", .nat 3, .nat 4]
    argSchemas := #[.string, .nat, .nat]
    resultSchema := .string
    native := fun _ => .string (Source.stringExtract "Aé😀Z" 3 4)
    tags := #["stress", "string", "unicode", "extract", "allocation", "non-bmp",
      "invalid-end", "continuation-byte", "suffix", "regression", "external",
      "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.extract]
    requiredExecutedExternals := #[``String.Internal.extract]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.extract]
    requiredExecutedExternalTrace := some #[``String.Internal.extract]
    provenance := firProvenance
      "Continue to String end when the end position is inside a scalar" },
  { id := "string-extract-past-end"
    entry := ``Source.stringExtract
    args := #[.string "Aé😀Z", .nat 1, .nat 50]
    argSchemas := #[.string, .nat, .nat]
    resultSchema := .string
    native := fun _ => .string (Source.stringExtract "Aé😀Z" 1 50)
    tags := #["stress", "string", "unicode", "extract", "allocation", "past-end",
      "suffix", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.extract]
    requiredExecutedExternals := #[``String.Internal.extract]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.extract]
    requiredExecutedExternalTrace := some #[``String.Internal.extract]
    provenance := firProvenance
      "Extract the complete suffix when the end position is far past end" },
  { id := "string-extract-reversed"
    entry := ``Source.stringExtract
    args := #[.string "Aé😀Z", .nat 7, .nat 3]
    argSchemas := #[.string, .nat, .nat]
    resultSchema := .string
    native := fun _ => .string (Source.stringExtract "Aé😀Z" 7 3)
    tags := #["stress", "string", "unicode", "extract", "allocation", "reversed",
      "empty", "external", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.extract]
    requiredExecutedExternals := #[``String.Internal.extract]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.extract]
    requiredExecutedExternalTrace := some #[``String.Internal.extract]
    provenance := firProvenance
      "Return empty for a begin position greater than the end position" },
  { id := "string-append-empty-right"
    entry := ``Source.stringAppend
    args := #[.string "Aé😀", .string ""]
    argSchemas := #[.string, .string]
    resultSchema := .string
    native := fun _ => .string (Source.stringAppend "Aé😀" "")
    tags := #["stress", "string", "unicode", "construction", "append", "empty",
      "external", "ownership", "unique", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.append]
    requiredExecutedExternalTrace := some #[``String.Internal.append]
    provenance := firProvenance
      "Append an empty borrowed right operand while consuming a unique Unicode source" },
  { id := "string-append-empty-left"
    entry := ``Source.stringAppend
    args := #[.string "", .string "\u0000é😀"]
    argSchemas := #[.string, .string]
    resultSchema := .string
    native := fun _ => .string (Source.stringAppend "" "\u0000é😀")
    tags := #["stress", "string", "unicode", "construction", "append", "empty",
      "nul", "non-bmp", "external", "ownership", "unique", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.append]
    requiredExecutedExternalTrace := some #[``String.Internal.append]
    provenance := firProvenance
      "Grow a consumed empty String with NUL, BMP, and non-BMP borrowed contents" },
  { id := "string-append-unicode"
    entry := ``Source.stringAppend
    args := #[.string "A\u0000é", .string "😀Z"]
    argSchemas := #[.string, .string]
    resultSchema := .string
    native := fun _ => .string (Source.stringAppend "A\u0000é" "😀Z")
    tags := #["stress", "string", "unicode", "construction", "append", "nul",
      "bmp", "non-bmp", "external", "ownership", "unique", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.append]
    requiredExecutedExternalTrace := some #[``String.Internal.append]
    provenance := firProvenance
      "Append NUL, BMP, and non-BMP contents across the consumed/borrowed boundary" },
  { id := "string-append-shared"
    entry := ``Source.stringAppendShared
    args := #[.string "Aé", .string "😀Z"]
    argSchemas := #[.string, .string]
    resultSchema := .ctor "Prod.mk" 0 #[.string, .string]
    native := fun _ => stringPairDatum (Source.stringAppendShared "Aé" "😀Z")
    tags := #["stress", "string", "unicode", "construction", "append", "external",
      "ownership", "shared", "copy-on-write", "alias", "non-bmp"]
    requiredLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfFormTrace := some sharedStringAppendFormTrace
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.append]
    requiredExecutedExternalTrace := some #[``String.Internal.append]
    provenance := firProvenance
      "Retain the consumed left alias while append takes its shared copy-on-write path" },
  { id := "string-append-self-shared"
    entry := ``Source.stringAppendSelfShared
    args := #[.string "Aé😀"]
    argSchemas := #[.string]
    resultSchema := .ctor "Prod.mk" 0 #[.string, .string]
    native := fun _ => stringPairDatum (Source.stringAppendSelfShared "Aé😀")
    tags := #["stress", "string", "unicode", "construction", "append", "external",
      "ownership", "shared", "copy-on-write", "alias", "self-alias", "non-bmp"]
    requiredLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfFormTrace := some sharedStringAppendFormTrace
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.append]
    requiredExecutedExternalTrace := some #[``String.Internal.append]
    provenance := firProvenance
      "Use one retained String as both consumed left and borrowed right append operands" },
  { id := "cached-heap-owner-child-reuse-skipped"
    entry := ``Source.cachedHeapOwnerChildReuse
    dependencies := #[``Source.cachedHeapOwner]
    args := #[.bool false]
    argSchemas := #[.bool]
    resultSchema := cachedHeapOwnerChildReuseSchema
    native := fun _ => cachedHeapOwnerChildReuseDatum
      (Source.cachedHeapOwnerChildReuse false)
    tags := #["stress", "ownership", "persistent", "cache", "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "string",
      "large-nat", "repeated-call", "cache-miss", "cache-hit", "initialization",
      "alias", "path-exclusion"]
    requiredLcnfForms :=
      #["cases", "ctor", "extern", "fap", "inc", "join", "jump", "lit", "oproj",
        "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "fap", "inc", "join", "jump", "lit", "oproj", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 3, maximum := some 3 },
        { form := "extern", minimum := 0, maximum := some 0 },
        { form := "fap", minimum := 4, maximum := some 4 },
        { form := "inc", minimum := 5, maximum := some 5 },
        { form := "join", minimum := 1, maximum := some 1 },
        { form := "jump", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 2, maximum := some 2 },
        { form := "oproj", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 5, maximum := some 5 }]
    requiredExecutedLcnfFormTrace := some cachedHeapOwnerChildReuseSkippedFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      #[{ external := ``String.Internal.append, minimum := 0, maximum := some 0 }]
    requiredExecutedExternalTrace := some #[]
    provenance := firProvenance
      "Reuse a recursively persistent cached owner while skipping child mutation" },
  { id := "cached-heap-owner-child-reuse-taken"
    entry := ``Source.cachedHeapOwnerChildReuse
    dependencies := #[``Source.cachedHeapOwner]
    args := #[.bool true]
    argSchemas := #[.bool]
    resultSchema := cachedHeapOwnerChildReuseSchema
    native := fun _ => cachedHeapOwnerChildReuseDatum
      (Source.cachedHeapOwnerChildReuse true)
    tags := #["stress", "ownership", "persistent", "cache", "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "string",
      "large-nat", "repeated-call", "cache-miss", "cache-hit", "initialization",
      "copy-on-write", "mutation", "external"]
    requiredLcnfForms :=
      #["cases", "ctor", "extern", "fap", "inc", "join", "jump", "lit", "oproj",
        "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "extern", "fap", "inc", "join", "jump", "lit", "oproj",
        "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 3, maximum := some 3 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 6, maximum := some 6 },
        { form := "inc", minimum := 5, maximum := some 5 },
        { form := "join", minimum := 1, maximum := some 1 },
        { form := "jump", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "oproj", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 6, maximum := some 6 }]
    requiredExecutedLcnfFormTrace := some cachedHeapOwnerChildReuseTakenFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.append]
    requiredExecutedExternalTrace := some #[``String.Internal.append]
    provenance := firProvenance
      "Append through a cached owner's persistent child, then reuse the cached graph" },
  { id := "cached-shared-string-dag-reuse-skipped"
    entry := ``Source.cachedSharedStringDagReuse
    dependencies := #[``Source.cachedSharedStringOwner]
    args := #[.bool false]
    argSchemas := #[.bool]
    resultSchema := cachedSharedStringDagReuseSchema
    native := fun _ => cachedSharedStringDagReuseDatum
      (Source.cachedSharedStringDagReuse false)
    tags := #["stress", "ownership", "persistent", "cache", "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "string",
      "large-nat", "repeated-call", "cache-miss", "cache-hit", "initialization",
      "alias", "shared", "repeated-alias", "repeated-child-alias",
      "outside-alias", "alias-preservation", "shared-dag", "path-exclusion"]
    requiredLcnfForms :=
      #["cases", "ctor", "extern", "fap", "inc", "join", "jump", "lit", "oproj",
        "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "fap", "inc", "join", "jump", "lit", "oproj", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 4, maximum := some 4 },
        { form := "extern", minimum := 0, maximum := some 0 },
        { form := "fap", minimum := 4, maximum := some 4 },
        { form := "inc", minimum := 6, maximum := some 6 },
        { form := "join", minimum := 1, maximum := some 1 },
        { form := "jump", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 2, maximum := some 2 },
        { form := "oproj", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 5, maximum := some 5 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedStringDagReuseSkippedFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      #[{ external := ``String.Internal.append, minimum := 0, maximum := some 0 }]
    requiredExecutedExternalTrace := some #[]
    provenance := firProvenance
      "Retain one alias of a repeated cached String child while skipping mutation and reusing the cache" },
  { id := "cached-shared-string-dag-reuse-taken"
    entry := ``Source.cachedSharedStringDagReuse
    dependencies := #[``Source.cachedSharedStringOwner]
    args := #[.bool true]
    argSchemas := #[.bool]
    resultSchema := cachedSharedStringDagReuseSchema
    native := fun _ => cachedSharedStringDagReuseDatum
      (Source.cachedSharedStringDagReuse true)
    tags := #["stress", "ownership", "persistent", "cache", "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "string",
      "large-nat", "repeated-call", "cache-miss", "cache-hit", "initialization",
      "alias", "shared", "repeated-alias", "repeated-child-alias",
      "outside-alias", "alias-preservation", "shared-dag", "copy-on-write",
      "mutation", "external"]
    requiredLcnfForms :=
      #["cases", "ctor", "extern", "fap", "inc", "join", "jump", "lit", "oproj",
        "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "extern", "fap", "inc", "join", "jump", "lit", "oproj",
        "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 4, maximum := some 4 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 6, maximum := some 6 },
        { form := "inc", minimum := 6, maximum := some 6 },
        { form := "join", minimum := 1, maximum := some 1 },
        { form := "jump", minimum := 1, maximum := some 1 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "oproj", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 6, maximum := some 6 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedStringDagReuseTakenFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.append]
    requiredExecutedExternalTrace := some #[``String.Internal.append]
    provenance := firProvenance
      "Append through one repeated cached String child while retaining its sibling and an outside alias" },
  { id := "cached-shared-string-dag-effect-skipped"
    entry := ``Source.cachedSharedStringDagAcrossEffect
    dependencies :=
      #[``Source.cachedSharedStringOwner,
        ``Source.makeTransientCachedStringAliases, ``Source.record]
    args := #[.bool false]
    argSchemas := #[.bool]
    resultSchema := cachedSharedStringDagAcrossEffectSchema
    native := fun _ => cachedSharedStringDagAcrossEffectDatum
      (Source.cachedSharedStringDagAcrossEffect false)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags := #["stress", "ownership", "persistent", "cache", "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "string",
      "large-nat", "repeated-call", "cache-miss", "cache-hit", "initialization",
      "alias", "shared", "repeated-alias", "repeated-child-alias",
      "outside-alias", "alias-preservation", "shared-dag", "effect",
      "ordered-effect", "call-boundary", "alias-across-effect", "suspension",
      "post-effect-reuse", "cached-effect-release", "transient-owner",
      "alias-multiplicity-three", "release",
      "release-before-effect", "release-fidelity", "allocation",
      "shared-allocation", "path-exclusion"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 3, maximum := some 3 },
        { form := "ctor", minimum := 5, maximum := some 5 },
        { form := "dec", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 9, maximum := some 9 },
        { form := "inc", minimum := 11, maximum := some 11 },
        { form := "isShared", minimum := 1, maximum := some 1 },
        { form := "join", minimum := 3, maximum := some 3 },
        { form := "jump", minimum := 3, maximum := some 3 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "oproj", minimum := 4, maximum := some 4 },
        { form := "oset", minimum := 0, maximum := some 0 },
        { form := "return", minimum := 8, maximum := some 8 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedStringDagEffectSkippedFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals :=
      #[``NativeEffects.recordImpl, ``String.Internal.append]
    requiredExecutedExternals := #[``NativeEffects.recordImpl]
    requiredExecutedExternalCounts :=
      #[{ external := ``NativeEffects.recordImpl, minimum := 1, maximum := some 1 },
        { external := ``String.Internal.append, minimum := 0, maximum := some 0 }]
    requiredExecutedExternalTrace := some #[``NativeEffects.recordImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordImpl
      operation := "validation.record"
      argSchemas := #[.nat]
      resultSchema := some .nat }]
    provenance := firProvenance
      "Release one transient alias of a cached String DAG before an ordered effect, preserve two survivors, skip mutation, and reuse the cache" },
  { id := "cached-shared-string-dag-effect-taken"
    entry := ``Source.cachedSharedStringDagAcrossEffect
    dependencies :=
      #[``Source.cachedSharedStringOwner,
        ``Source.makeTransientCachedStringAliases, ``Source.record]
    args := #[.bool true]
    argSchemas := #[.bool]
    resultSchema := cachedSharedStringDagAcrossEffectSchema
    native := fun _ => cachedSharedStringDagAcrossEffectDatum
      (Source.cachedSharedStringDagAcrossEffect true)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags := #["stress", "ownership", "persistent", "cache", "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "string",
      "large-nat", "repeated-call", "cache-miss", "cache-hit", "initialization",
      "alias", "shared", "repeated-alias", "repeated-child-alias",
      "outside-alias", "alias-preservation", "shared-dag", "effect",
      "ordered-effect", "call-boundary", "alias-across-effect", "suspension",
      "post-effect-reuse", "cached-effect-release", "transient-owner",
      "alias-multiplicity-three", "release",
      "release-before-effect", "release-fidelity", "allocation",
      "shared-allocation", "post-effect-mutation", "copy-on-write",
      "mutation", "external"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 3, maximum := some 3 },
        { form := "ctor", minimum := 5, maximum := some 5 },
        { form := "dec", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 11, maximum := some 11 },
        { form := "inc", minimum := 11, maximum := some 11 },
        { form := "isShared", minimum := 1, maximum := some 1 },
        { form := "join", minimum := 3, maximum := some 3 },
        { form := "jump", minimum := 3, maximum := some 3 },
        { form := "lit", minimum := 4, maximum := some 4 },
        { form := "oproj", minimum := 4, maximum := some 4 },
        { form := "oset", minimum := 0, maximum := some 0 },
        { form := "return", minimum := 9, maximum := some 9 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedStringDagEffectTakenFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals :=
      #[``NativeEffects.recordImpl, ``String.Internal.append]
    requiredExecutedExternals :=
      #[``NativeEffects.recordImpl, ``String.Internal.append]
    requiredExecutedExternalCounts :=
      #[{ external := ``NativeEffects.recordImpl, minimum := 1, maximum := some 1 },
        { external := ``String.Internal.append, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace :=
      some #[``NativeEffects.recordImpl, ``String.Internal.append]
    effectProjections := #[{
      external := ``NativeEffects.recordImpl
      operation := "validation.record"
      argSchemas := #[.nat]
      resultSchema := some .nat }]
    provenance := firProvenance
      "Release one transient alias of a cached String DAG before an ordered effect, append through one survivor, and reuse the cache" },
  { id := "cached-shared-string-dag-catch-success"
    entry := ``Source.cachedSharedStringDagAcrossCatch
    dependencies :=
      #[``Source.cachedSharedStringOwner,
        ``Source.makeTransientCachedStringAliases,
        ``Source.cachedStringAliasAttempt,
        ``Source.recoverCachedStringAlias]
    args := #[.bool false]
    argSchemas := #[.bool]
    resultSchema := cachedSharedStringDagAcrossCatchSchema
    native := fun _ => cachedSharedStringDagAcrossCatchDatum
      (Source.cachedSharedStringDagAcrossCatch false)
    tags := #["stress", "ownership", "persistent", "cache", "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "string",
      "large-nat", "repeated-call", "cache-miss", "cache-hit", "initialization",
      "alias", "shared", "repeated-alias", "repeated-child-alias",
      "outside-alias", "alias-preservation", "shared-dag", "except",
      "try-catch", "success-path", "transient-owner", "cached-catch-release",
      "separate-release", "path-exclusion", "release-fidelity",
      "copy-on-write", "mutation", "external"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 4, maximum := some 4 },
        { form := "ctor", minimum := 5, maximum := some 5 },
        { form := "dec", minimum := 4, maximum := some 4 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 11, maximum := some 11 },
        { form := "inc", minimum := 12, maximum := some 12 },
        { form := "isShared", minimum := 1, maximum := some 1 },
        { form := "join", minimum := 2, maximum := some 2 },
        { form := "jump", minimum := 2, maximum := some 2 },
        { form := "lit", minimum := 3, maximum := some 3 },
        { form := "oproj", minimum := 6, maximum := some 6 },
        { form := "oset", minimum := 0, maximum := some 0 },
        { form := "return", minimum := 10, maximum := some 10 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedStringDagCatchSuccessFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.append]
    requiredExecutedExternalTrace := some #[``String.Internal.append]
    provenance := firProvenance
      "Take the successful cached-alias path, append through the selected survivor, and reuse the cache" },
  { id := "cached-shared-string-dag-catch-error"
    entry := ``Source.cachedSharedStringDagAcrossCatch
    dependencies :=
      #[``Source.cachedSharedStringOwner,
        ``Source.makeTransientCachedStringAliases,
        ``Source.cachedStringAliasAttempt,
        ``Source.recoverCachedStringAlias]
    args := #[.bool true]
    argSchemas := #[.bool]
    resultSchema := cachedSharedStringDagAcrossCatchSchema
    native := fun _ => cachedSharedStringDagAcrossCatchDatum
      (Source.cachedSharedStringDagAcrossCatch true)
    tags := #["stress", "ownership", "persistent", "cache", "nullary-cache",
      "recursive-persistence", "constructor", "object", "heap", "string",
      "large-nat", "repeated-call", "cache-miss", "cache-hit", "initialization",
      "alias", "shared", "repeated-alias", "repeated-child-alias",
      "outside-alias", "alias-preservation", "shared-dag", "except",
      "try-catch", "caught-error", "transient-owner", "recursive-release",
      "aggregate-release", "cached-catch-release", "alias-multiplicity-three",
      "release", "release-fidelity",
      "copy-on-write", "mutation", "external"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 4, maximum := some 4 },
        { form := "ctor", minimum := 6, maximum := some 6 },
        { form := "dec", minimum := 3, maximum := some 3 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 11, maximum := some 11 },
        { form := "inc", minimum := 12, maximum := some 12 },
        { form := "isShared", minimum := 1, maximum := some 1 },
        { form := "join", minimum := 2, maximum := some 2 },
        { form := "jump", minimum := 2, maximum := some 2 },
        { form := "lit", minimum := 4, maximum := some 4 },
        { form := "oproj", minimum := 5, maximum := some 5 },
        { form := "oset", minimum := 0, maximum := some 0 },
        { form := "return", minimum := 10, maximum := some 10 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedStringDagCatchErrorFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals := #[``String.Internal.append]
    requiredExecutedExternals := #[``String.Internal.append]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``String.Internal.append]
    requiredExecutedExternalTrace := some #[``String.Internal.append]
    provenance := firProvenance
      "Catch and discard a two-alias cached String error payload, reuse the retained survivor, append, and reread the cache" },
  { id := "cached-shared-string-dag-tail-zero"
    entry := ``Source.cachedSharedStringDagAcrossTail
    dependencies :=
      #[``Source.cachedSharedStringOwner,
        ``Source.makeTransientCachedStringAliases,
        ``Source.tailTransferCachedString]
    args := #[.nat 0]
    argSchemas := #[.nat]
    resultSchema := cachedSharedStringDagAcrossCatchSchema
    native := fun _ => cachedSharedStringDagAcrossCatchDatum
      (Source.cachedSharedStringDagAcrossTail 0)
    tags := #["stress", "ownership", "persistent", "cache", "string",
      "cached-tail-transfer", "repeated-child-alias", "outside-alias",
      "tail-control", "tail-ownership",
      "zero-use", "release-fidelity", "copy-on-write", "external", "constructor",
      "object", "heap", "alias", "shared", "repeated-alias", "alias-preservation",
      "shared-dag", "cache-miss", "cache-hit", "repeated-call", "initialization",
      "mixed-layout", "scalar-field", "path-exclusion", "tail-state"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return", "sproj", "sset"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "return", "sproj", "sset"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 4, maximum := some 4 },
        { form := "ctor", minimum := 5, maximum := some 5 },
        { form := "dec", minimum := 3, maximum := some 3 },
        { form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 11, maximum := some 11 },
        { form := "inc", minimum := 12, maximum := some 12 },
        { form := "isShared", minimum := 1, maximum := some 1 },
        { form := "join", minimum := 2, maximum := some 2 },
        { form := "jump", minimum := 2, maximum := some 2 },
        { form := "lit", minimum := 5, maximum := some 5 },
        { form := "oproj", minimum := 6, maximum := some 6 },
        { form := "oset", minimum := 0, maximum := some 0 },
        { form := "return", minimum := 9, maximum := some 9 },
        { form := "sproj", minimum := 1, maximum := some 1 },
        { form := "sset", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some cachedSharedStringDagTailZeroFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals :=
      #[``Nat.decEq, ``Nat.sub, ``String.Internal.append]
    requiredExecutedExternals := #[``Nat.decEq, ``String.Internal.append]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.decEq, minimum := 1, maximum := some 1 },
        { external := ``Nat.sub, minimum := 0, maximum := some 0 },
        { external := ``String.Internal.append, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace :=
      some #[``Nat.decEq, ``String.Internal.append]
    provenance := firProvenance
      "Return a cached repeated-child survivor without entering the self-tail loop" },
  { id := "cached-shared-string-dag-tail-three"
    entry := ``Source.cachedSharedStringDagAcrossTail
    dependencies :=
      #[``Source.cachedSharedStringOwner,
        ``Source.makeTransientCachedStringAliases,
        ``Source.tailTransferCachedString]
    args := #[.nat 3]
    argSchemas := #[.nat]
    resultSchema := cachedSharedStringDagAcrossCatchSchema
    native := fun _ => cachedSharedStringDagAcrossCatchDatum
      (Source.cachedSharedStringDagAcrossTail 3)
    tags := #["stress", "ownership", "persistent", "cache", "string",
      "cached-tail-transfer", "cached-recursion-transfer",
      "repeated-child-alias", "outside-alias",
      "tail-control", "tail-ownership",
      "repeated-use", "multiplicity", "release-fidelity", "copy-on-write",
      "external", "constructor", "object", "heap", "alias", "shared",
      "repeated-alias", "alias-preservation", "shared-dag", "cache-miss",
      "cache-hit", "repeated-call", "initialization", "mixed-layout",
      "scalar-field", "tail-state", "loop-carried-owner", "recursive-release",
      "release", "object-update"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return", "sproj", "sset"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return", "sproj", "sset"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 16, maximum := some 16 },
        { form := "ctor", minimum := 5, maximum := some 5 },
        { form := "dec", minimum := 6, maximum := some 6 },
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
    requiredExecutedLcnfFormTrace := some cachedSharedStringDagTailThreeFormTrace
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
      "Swap two cached child aliases through three self-tail owner transfers before append and cache reuse" },
  { id := "cached-shared-string-dag-nontail-three"
    entry := ``Source.cachedSharedStringDagAcrossNonTail
    dependencies :=
      #[``Source.cachedSharedStringOwner,
        ``Source.makeTransientCachedStringAliases,
        ``Source.reconcileNonTailCachedString,
        ``Source.retainCachedStringAcrossRecursion]
    args := #[.nat 3]
    argSchemas := #[.nat]
    resultSchema := cachedSharedStringDagAcrossCatchSchema
    native := fun _ => cachedSharedStringDagAcrossCatchDatum
      (Source.cachedSharedStringDagAcrossNonTail 3)
    tags := #["stress", "ownership", "persistent", "cache", "string",
      "cached-recursion-transfer", "cached-nontail-retain",
      "repeated-child-alias", "outside-alias", "non-tail-control", "recursion",
      "recursive-unwind", "loop-carried-owner", "release-fidelity",
      "multiplicity", "copy-on-write", "external", "constructor", "object",
      "heap", "alias", "shared", "repeated-alias", "alias-preservation",
      "shared-dag", "cache-miss", "cache-hit", "repeated-call",
      "initialization", "mixed-layout", "scalar-field", "tail-state",
      "retained-owner", "allocation", "no-object-update",
      "recursive-release", "release"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return", "sproj", "sset"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "return", "sproj", "sset"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 16, maximum := some 16 },
        { form := "ctor", minimum := 8, maximum := some 8 },
        { form := "dec", minimum := 11, maximum := some 11 },
        { form := "extern", minimum := 11, maximum := some 11 },
        { form := "fap", minimum := 26, maximum := some 26 },
        { form := "inc", minimum := 21, maximum := some 21 },
        { form := "isShared", minimum := 1, maximum := some 1 },
        { form := "join", minimum := 8, maximum := some 8 },
        { form := "jump", minimum := 8, maximum := some 8 },
        { form := "lit", minimum := 12, maximum := some 12 },
        { form := "oproj", minimum := 15, maximum := some 15 },
        { form := "oset", minimum := 0, maximum := some 0 },
        { form := "return", minimum := 15, maximum := some 15 },
        { form := "sproj", minimum := 7, maximum := some 7 },
        { form := "sset", minimum := 4, maximum := some 4 }]
    requiredExecutedLcnfFormTrace :=
      some cachedSharedStringDagNonTailThreeFormTrace
    requiredAdministrativeStepKinds := cachedHeapOwnerAdministrativeKinds
    requiredExternals :=
      #[``Nat.decEq, ``Nat.sub, ``String.decEq,
        ``String.Internal.append]
    requiredExecutedExternals :=
      #[``Nat.decEq, ``Nat.sub, ``String.decEq,
        ``String.Internal.append]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.decEq, minimum := 4, maximum := some 4 },
        { external := ``Nat.sub, minimum := 3, maximum := some 3 },
        { external := ``String.decEq, minimum := 3, maximum := some 3 },
        { external := ``String.Internal.append, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace :=
      some #[``Nat.decEq, ``Nat.sub, ``Nat.decEq, ``Nat.sub,
        ``Nat.decEq, ``Nat.sub, ``Nat.decEq, ``String.decEq,
        ``String.decEq, ``String.decEq, ``String.Internal.append]
    provenance := firProvenance
      "Retain three repeated-child owners across non-tail recursion and reconcile them during unwind" }]

end Fir.Validation.Corpus
