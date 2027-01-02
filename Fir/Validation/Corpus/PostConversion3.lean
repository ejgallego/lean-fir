module

public import Fir.Validation.Corpus.Basic

/-! Validation cases: part 3 of 4 of `postConversionCases`, in corpus order. -/

public section

namespace Fir.Validation.Corpus

def postConversionCases3 : Array Case := #[
  { id := "grow-delete-release-unique-reuse"
    entry := ``Source.growDeleteReleaseUniqueReuse
    dependencies :=
      #[``Source.mkReleaseLeaf, ``Source.growReleaseOwner, ``Source.holdNat,
        ``Source.ReleaseLeaf.bump]
    args := #[.nat Source.largeNat, .nat 43]
    argSchemas := #[.nat, .nat]
    resultSchema := growReleaseUniqueResultSchema
    native := fun _ => growReleaseUniqueResultDatum
      (Source.growDeleteReleaseUniqueReuse Source.largeNat 43)
    tags :=
      #["stress", "ownership", "reference-count", "release-fidelity",
        "grow-delete-release", "grow-delete", "delete", "unique", "release",
        "unique-owner-release", "reuse", "outside-alias", "constructor",
        "variant-switch", "growth", "object", "heap", "string", "large-nat",
        "allocation"]
    requiredLcnfForms :=
      #["fap", "lit", "inc", "ctor", "return", "cases", "oproj", "join",
        "dec", "oset", "jump", "del", "isShared", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "cases", "oproj", "join",
        "isShared", "jump", "dec", "del", "extern", "oset"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 7, maximum := some 7 },
        { form := "lit", minimum := 4, maximum := some 4 },
        { form := "return", minimum := 7, maximum := some 7 },
        { form := "inc", minimum := 5, maximum := some 5 },
        { form := "ctor", minimum := 4, maximum := some 4 },
        { form := "cases", minimum := 5, maximum := some 5 },
        { form := "oproj", minimum := 4, maximum := some 4 },
        { form := "join", minimum := 3, maximum := some 3 },
        { form := "isShared", minimum := 2, maximum := some 2 },
        { form := "jump", minimum := 3, maximum := some 3 },
        { form := "dec", minimum := 3, maximum := some 3 },
        { form := "del", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "oset", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some growDeleteReleaseUniqueFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-cache", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``Nat.add]
    requiredExecutedExternals := #[``Nat.add]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.add, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some #[``Nat.add]
    provenance := firProvenance
      "Delete a unique small owner while growing, then reuse its released outside leaf" },
  { id := "grow-delete-release-shared-owner-stop"
    entry := ``Source.growDeleteReleaseSharedOwnerStop
    dependencies :=
      #[``Source.mkReleaseLeaf, ``Source.growReleaseOwner, ``Source.holdNat,
        ``Source.ReleaseLeaf.bump]
    args := #[.nat Source.largeNat, .nat 43]
    argSchemas := #[.nat, .nat]
    resultSchema := growReleaseSharedResultSchema
    native := fun _ => growReleaseSharedResultDatum
      (Source.growDeleteReleaseSharedOwnerStop Source.largeNat 43)
    tags :=
      #["stress", "ownership", "reference-count", "release-fidelity",
        "grow-delete-release", "grow-delete", "delete", "shared",
        "shared-owner-stop", "stop-recursion", "release", "retain",
        "outside-alias", "copy-on-write", "constructor", "variant-switch",
        "growth", "object", "heap", "string", "large-nat", "allocation",
        "path-exclusion"]
    requiredLcnfForms :=
      #["fap", "lit", "inc", "ctor", "return", "cases", "oproj", "join",
        "dec", "oset", "jump", "del", "isShared", "extern"]
    requiredExecutedLcnfForms :=
      #["fap", "lit", "return", "inc", "ctor", "cases", "oproj", "join",
        "isShared", "dec", "jump", "del", "extern"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "fap", minimum := 7, maximum := some 7 },
        { form := "lit", minimum := 4, maximum := some 4 },
        { form := "return", minimum := 7, maximum := some 7 },
        { form := "inc", minimum := 10, maximum := some 10 },
        { form := "ctor", minimum := 6, maximum := some 6 },
        { form := "cases", minimum := 5, maximum := some 5 },
        { form := "oproj", minimum := 4, maximum := some 4 },
        { form := "join", minimum := 3, maximum := some 3 },
        { form := "isShared", minimum := 2, maximum := some 2 },
        { form := "dec", minimum := 5, maximum := some 5 },
        { form := "jump", minimum := 3, maximum := some 3 },
        { form := "del", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "oset", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace := some growDeleteReleaseSharedFormTrace
    requiredAdministrativeStepKinds :=
      #["admin:invoke-name", "admin:yield-cache", "admin:yield-bind",
        "admin:yield-done"]
    requiredExternals := #[``Nat.add]
    requiredExecutedExternals := #[``Nat.add]
    requiredExecutedExternalCounts :=
      #[{ external := ``Nat.add, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some #[``Nat.add]
    provenance := firProvenance
      "Stop grow/delete release at a shared owner and preserve its original leaf" },
  { id := "big-ctor-70"
    entry := ``Source.bigCtorField
    dependencies := #[``Source.mkBigCtor]
    args := #[.nat 70]
    argSchemas := #[.nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.bigCtorField 70)
    tags := #["stress", "constructor", "large-object", "boundary", "projection"]
    requiredLcnfForms := #["fap", "oproj", "inc", "dec", "lit", "ctor", "return"]
    requiredExecutedLcnfForms := #["fap", "oproj", "inc", "dec", "lit", "ctor", "return"]
    provenance := leanCompileProvenance "tests/compile/bigctor.lean"
      "70-object-field constructor preserving the original stress size" },
  { id := "scalar-enum-cases"
    entry := ``Source.scalarCasesInternal
    dependencies := #[``Source.selectScalarChoice]
    resultSchema := .nat
    native := fun _ => .nat Source.scalarCasesInternal
    tags := #["quick", "scalar", "control-flow", "enum", "regression"]
    requiredLcnfForms := #["fap", "inc", "return", "lit", "cases"]
    requiredExecutedLcnfForms := #["fap", "lit", "cases", "return", "inc"]
    requiredExecutedLcnfFormTrace := some scalarEnumFormTrace
    provenance := firProvenance "Nullary enum lowered to UInt8 and matched internally" },
  { id := "int-positive-roundtrip"
    entry := ``Source.idInt
    args := #[.int 42]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ => .int (Source.idInt 42)
    tags := #["quick", "int", "signed", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance "Positive immediate Int ABI round-trip" },
  { id := "int-negative-roundtrip"
    entry := ``Source.idInt
    args := #[.int (-42)]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ => .int (Source.idInt (-42))
    tags := #["quick", "int", "signed", "negative", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance "Negative immediate Int ABI round-trip" },
  { id := "int-immediate-max"
    entry := ``Source.idInt
    args := #[.int 2147483647]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ => .int (Source.idInt 2147483647)
    tags := #["stress", "int", "signed", "boundary", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance "Largest Lean immediate Int payload" },
  { id := "int-immediate-min"
    entry := ``Source.idInt
    args := #[.int (-2147483648)]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ => .int (Source.idInt (-2147483648))
    tags := #["stress", "int", "signed", "negative", "boundary", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance "Smallest Lean immediate Int payload" },
  { id := "int-heap-positive-boundary"
    entry := ``Source.idInt
    args := #[.int 2147483648]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ => .int (Source.idInt 2147483648)
    tags := #["stress", "int", "signed", "boundary", "heap", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance "First positive Int requiring a heap object" },
  { id := "int-heap-negative-boundary"
    entry := ``Source.idInt
    args := #[.int (-2147483649)]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ => .int (Source.idInt (-2147483649))
    tags := #["stress", "int", "signed", "negative", "boundary", "heap", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance "First negative Int requiring a heap object" },
  { id := "int-multi-limb-positive-roundtrip"
    entry := ``Source.idInt
    args := #[.int 340282366920938463463374607431768211473]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ =>
      .int (Source.idInt 340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "boundary", "heap", "multi-limb",
      "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip positive 2^128 + 17 without an external" },
  { id := "int-multi-limb-negative-roundtrip"
    entry := ``Source.idInt
    args := #[.int (-340282366920938463463374607431768211473)]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ =>
      .int (Source.idInt (-340282366920938463463374607431768211473))
    tags := #["stress", "int", "signed", "negative", "boundary", "heap",
      "multi-limb", "roundtrip"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip negative 2^128 + 17 through negSucc without an external" },
  { id := "int-multi-limb-positive-negate"
    entry := ``Source.negateInt
    args := #[.int 340282366920938463463374607431768211473]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ =>
      .int (Source.negateInt 340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "negative", "heap", "multi-limb",
      "external", "arithmetic"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``Int.neg]
    requiredExecutedExternals := #[``Int.neg]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.neg]
    requiredExecutedExternalTrace := some #[``Int.neg]
    provenance := firProvenance
      "Negate positive 2^128 + 17 through the modeled runtime primitive" },
  { id := "int-multi-limb-negative-negate"
    entry := ``Source.negateInt
    args := #[.int (-340282366920938463463374607431768211473)]
    argSchemas := #[.int]
    resultSchema := .int
    native := fun _ =>
      .int (Source.negateInt (-340282366920938463463374607431768211473))
    tags := #["stress", "int", "signed", "negative", "heap", "multi-limb",
      "external", "arithmetic"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``Int.neg]
    requiredExecutedExternals := #[``Int.neg]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.neg]
    requiredExecutedExternalTrace := some #[``Int.neg]
    provenance := firProvenance
      "Negate negative 2^128 + 17 back to a positive multi-limb Int" },
  { id := "int-of-nat-multi-limb-positive"
    entry := ``Source.intOfNat
    args := #[.nat 340282366920938463463374607431768211473]
    argSchemas := #[.nat]
    resultSchema := .int
    native := fun _ =>
      .int (Source.intOfNat 340282366920938463463374607431768211473)
    tags := #["stress", "int", "nat", "signed", "heap", "multi-limb",
      "external", "conversion"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some intOfNatFormTrace
    requiredExternals := #[``Int.ofNat]
    requiredExecutedExternals := #[``Int.ofNat]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat]
    requiredExecutedExternalTrace := some #[``Int.ofNat]
    provenance := firProvenance
      "Convert positive Nat 2^128 + 17 to an exact multi-limb Int" },
  { id := "int-of-nat-multi-limb-negative"
    entry := ``Source.negIntOfNat
    args := #[.nat 340282366920938463463374607431768211473]
    argSchemas := #[.nat]
    resultSchema := .int
    native := fun _ =>
      .int (Source.negIntOfNat 340282366920938463463374607431768211473)
    tags := #["stress", "int", "nat", "signed", "negative", "heap",
      "multi-limb", "external", "conversion"]
    requiredLcnfForms := #["fap", "extern", "dec", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "dec", "return"]
    requiredExecutedLcnfFormTrace := some negIntOfNatFormTrace
    requiredExternals := #[``Int.ofNat, ``Int.neg]
    requiredExecutedExternals := #[``Int.ofNat, ``Int.neg]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat, ``Int.neg]
    requiredExecutedExternalTrace := some #[``Int.ofNat, ``Int.neg]
    provenance := firProvenance
      "Convert Nat 2^128 + 17 then negate it through exact externals" },
  { id := "int-add-multi-limb-positive-growth"
    entry := ``Source.addInt
    args := #[
      .int 340282366920938463463374607431768211473,
      .int 340282366920938463463374607431768211473]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.addInt
      340282366920938463463374607431768211473
      340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "heap", "multi-limb", "external",
      "arithmetic", "addition", "growth"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.add]
    requiredExecutedExternals := #[``Int.add]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.add]
    requiredExecutedExternalTrace := some #[``Int.add]
    provenance := firProvenance
      "Add two positive multi-limb Int values and retain a heap result" },
  { id := "int-add-multi-limb-negative-growth"
    entry := ``Source.addInt
    args := #[
      .int (-340282366920938463463374607431768211473),
      .int (-340282366920938463463374607431768211473)]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.addInt
      (-340282366920938463463374607431768211473)
      (-340282366920938463463374607431768211473))
    tags := #["stress", "int", "signed", "negative", "heap", "multi-limb",
      "external", "arithmetic", "addition", "growth"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.add]
    requiredExecutedExternals := #[``Int.add]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.add]
    requiredExecutedExternalTrace := some #[``Int.add]
    provenance := firProvenance
      "Add two negative multi-limb Int values and retain negSucc magnitude" },
  { id := "int-add-multi-limb-cancellation"
    entry := ``Source.addInt
    args := #[
      .int 340282366920938463463374607431768211473,
      .int (-340282366920938463463374607431768211473)]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.addInt
      340282366920938463463374607431768211473
      (-340282366920938463463374607431768211473))
    tags := #["stress", "int", "signed", "heap", "multi-limb", "external",
      "arithmetic", "addition", "cancellation", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.add]
    requiredExecutedExternals := #[``Int.add]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.add]
    requiredExecutedExternalTrace := some #[``Int.add]
    provenance := firProvenance
      "Cancel opposite multi-limb heap Int values to immediate zero" },
  { id := "int-sub-multi-limb-positive-growth"
    entry := ``Source.subInt
    args := #[
      .int 340282366920938463463374607431768211473,
      .int (-340282366920938463463374607431768211473)]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.subInt
      340282366920938463463374607431768211473
      (-340282366920938463463374607431768211473))
    tags := #["stress", "int", "signed", "heap", "multi-limb", "external",
      "arithmetic", "subtraction", "growth"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.sub]
    requiredExecutedExternals := #[``Int.sub]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.sub]
    requiredExecutedExternalTrace := some #[``Int.sub]
    provenance := firProvenance
      "Subtract a negative multi-limb Int and retain a positive heap result" },
  { id := "int-sub-multi-limb-negative-growth"
    entry := ``Source.subInt
    args := #[
      .int (-340282366920938463463374607431768211473),
      .int 340282366920938463463374607431768211473]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.subInt
      (-340282366920938463463374607431768211473)
      340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "negative", "heap", "multi-limb",
      "external", "arithmetic", "subtraction", "growth"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.sub]
    requiredExecutedExternals := #[``Int.sub]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.sub]
    requiredExecutedExternalTrace := some #[``Int.sub]
    provenance := firProvenance
      "Subtract a positive multi-limb Int and retain negSucc magnitude" },
  { id := "int-sub-multi-limb-cancellation"
    entry := ``Source.subInt
    args := #[
      .int 340282366920938463463374607431768211473,
      .int 340282366920938463463374607431768211473]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.subInt
      340282366920938463463374607431768211473
      340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "heap", "multi-limb", "external",
      "arithmetic", "subtraction", "cancellation", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.sub]
    requiredExecutedExternals := #[``Int.sub]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.sub]
    requiredExecutedExternalTrace := some #[``Int.sub]
    provenance := firProvenance
      "Subtract equal multi-limb heap Int values to immediate zero" },
  { id := "int-mul-immediate-overflow-positive"
    entry := ``Source.mulInt
    args := #[.int 2147483647, .int 2]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.mulInt 2147483647 2)
    tags := #["stress", "int", "signed", "external", "arithmetic",
      "multiplication", "boundary", "heap", "overflow"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.mul]
    requiredExecutedExternals := #[``Int.mul]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.mul]
    requiredExecutedExternalTrace := some #[``Int.mul]
    provenance := firProvenance
      "Multiply immediate Int operands across the positive heap boundary" },
  { id := "int-mul-immediate-min-sign-flip"
    entry := ``Source.mulInt
    args := #[.int (-2147483648), .int (-1)]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.mulInt (-2147483648) (-1))
    tags := #["stress", "int", "signed", "negative", "external",
      "arithmetic", "multiplication", "boundary", "heap", "sign"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.mul]
    requiredExecutedExternals := #[``Int.mul]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.mul]
    requiredExecutedExternalTrace := some #[``Int.mul]
    provenance := firProvenance
      "Negate the immediate Int minimum through multiplication and return a heap positive" },
  { id := "int-mul-multi-limb-negative"
    entry := ``Source.mulInt
    args := #[
      .int 340282366920938463463374607431768211473,
      .int (-17)]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.mulInt
      340282366920938463463374607431768211473
      (-17))
    tags := #["stress", "int", "signed", "negative", "external",
      "arithmetic", "multiplication", "heap", "multi-limb", "growth"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.mul]
    requiredExecutedExternals := #[``Int.mul]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.mul]
    requiredExecutedExternalTrace := some #[``Int.mul]
    provenance := firProvenance
      "Multiply a positive multi-limb Int by a negative immediate operand" },
  { id := "int-mul-multi-limb-zero"
    entry := ``Source.mulInt
    args := #[
      .int 340282366920938463463374607431768211473,
      .int 0]
    argSchemas := #[.int, .int]
    resultSchema := .int
    native := fun _ => .int (Source.mulInt
      340282366920938463463374607431768211473
      0)
    tags := #["stress", "int", "signed", "external", "arithmetic",
      "multiplication", "heap-input", "multi-limb", "zero", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.mul]
    requiredExecutedExternals := #[``Int.mul]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.mul]
    requiredExecutedExternalTrace := some #[``Int.mul]
    provenance := firProvenance
      "Collapse a heap multi-limb Int times zero to the immediate representation" },
  { id := "int-divmod-positive-positive"
    entry := ``Source.divModInt
    args := #[.int 12, .int 7]
    argSchemas := #[.int, .int]
    resultSchema := .ctor "Prod.mk" 0 #[.int, .int]
    native := fun _ => intPairDatum (Source.divModInt 12 7)
    tags := #["quick", "int", "signed", "external", "arithmetic",
      "division", "remainder", "euclidean", "positive", "sign-matrix"]
    requiredLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfFormTrace := some pairedExternalCallFormTrace
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalTrace := some #[``Int.ediv, ``Int.emod]
    provenance := firProvenance
      "Pin positive/positive Euclidean Int quotient and remainder together" },
  { id := "int-divmod-positive-negative"
    entry := ``Source.divModInt
    args := #[.int 12, .int (-7)]
    argSchemas := #[.int, .int]
    resultSchema := .ctor "Prod.mk" 0 #[.int, .int]
    native := fun _ => intPairDatum (Source.divModInt 12 (-7))
    tags := #["stress", "int", "signed", "external", "arithmetic",
      "division", "remainder", "euclidean", "positive", "negative",
      "sign-matrix"]
    requiredLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfFormTrace := some pairedExternalCallFormTrace
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalTrace := some #[``Int.ediv, ``Int.emod]
    provenance := firProvenance
      "Pin positive/negative Euclidean Int quotient and nonnegative remainder" },
  { id := "int-divmod-negative-positive"
    entry := ``Source.divModInt
    args := #[.int (-12), .int 7]
    argSchemas := #[.int, .int]
    resultSchema := .ctor "Prod.mk" 0 #[.int, .int]
    native := fun _ => intPairDatum (Source.divModInt (-12) 7)
    tags := #["stress", "int", "signed", "external", "arithmetic",
      "division", "remainder", "euclidean", "negative", "positive",
      "sign-matrix", "rounding"]
    requiredLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfFormTrace := some pairedExternalCallFormTrace
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalTrace := some #[``Int.ediv, ``Int.emod]
    provenance := firProvenance
      "Distinguish Euclidean floor division from truncation for a negative dividend" },
  { id := "int-divmod-negative-negative"
    entry := ``Source.divModInt
    args := #[.int (-12), .int (-7)]
    argSchemas := #[.int, .int]
    resultSchema := .ctor "Prod.mk" 0 #[.int, .int]
    native := fun _ => intPairDatum (Source.divModInt (-12) (-7))
    tags := #["stress", "int", "signed", "external", "arithmetic",
      "division", "remainder", "euclidean", "negative", "sign-matrix",
      "rounding"]
    requiredLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfFormTrace := some pairedExternalCallFormTrace
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalTrace := some #[``Int.ediv, ``Int.emod]
    provenance := firProvenance
      "Pin negative/negative Euclidean Int quotient and nonnegative remainder" },
  { id := "int-divmod-multi-limb-negative"
    entry := ``Source.divModInt
    args := #[
      .int (-340282366920938463463374607431768211473),
      .int 17]
    argSchemas := #[.int, .int]
    resultSchema := .ctor "Prod.mk" 0 #[.int, .int]
    native := fun _ => intPairDatum (Source.divModInt
      (-340282366920938463463374607431768211473)
      17)
    tags := #["stress", "int", "signed", "external", "arithmetic",
      "division", "remainder", "euclidean", "negative", "multi-limb",
      "heap", "exact", "rounding"]
    requiredLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfFormTrace := some pairedExternalCallFormTrace
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalTrace := some #[``Int.ediv, ``Int.emod]
    provenance := firProvenance
      "Retain exact multi-limb Euclidean quotient and adjusted remainder" },
  { id := "int-divmod-zero-divisor"
    entry := ``Source.divModInt
    args := #[
      .int (-340282366920938463463374607431768211473),
      .int 0]
    argSchemas := #[.int, .int]
    resultSchema := .ctor "Prod.mk" 0 #[.int, .int]
    native := fun _ => intPairDatum (Source.divModInt
      (-340282366920938463463374607431768211473)
      0)
    tags := #["stress", "int", "signed", "external", "arithmetic",
      "division", "remainder", "euclidean", "negative", "multi-limb",
      "heap", "zero-divisor", "boundary"]
    requiredLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfFormTrace := some pairedExternalCallFormTrace
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternals := #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ediv, ``Int.emod]
    requiredExecutedExternalTrace := some #[``Int.ediv, ``Int.emod]
    provenance := firProvenance
      "Pin Int division by zero to zero and remainder by zero to the dividend" },
  exactIntNatExternalCase
    "int-shift-left-positive-immediate-to-heap"
    ``Source.shiftLeftInt Source.shiftLeftInt ``Int.shiftLeft
    2147483647
    1
    #["stress", "int", "signed", "external", "bitwise", "int-shift", "shift-left",
      "positive", "immediate-input", "heap-result", "boundary"]
    "Shift the positive immediate Int maximum into the heap representation",
  exactIntNatExternalCase
    "int-shift-left-negative-immediate-to-heap"
    ``Source.shiftLeftInt Source.shiftLeftInt ``Int.shiftLeft
    (-2147483648)
    1
    #["stress", "int", "signed", "external", "bitwise", "int-shift", "shift-left",
      "negative", "immediate-input", "heap-result", "boundary"]
    "Shift the negative immediate Int minimum into the heap representation",
  exactIntNatExternalCase
    "int-shift-left-multi-limb-positive"
    ``Source.shiftLeftInt Source.shiftLeftInt ``Int.shiftLeft
    340282366920938463463374607431768211473
    65
    #["stress", "int", "signed", "external", "bitwise", "int-shift", "shift-left",
      "positive", "heap", "multi-limb", "growth", "cross-limb"]
    "Shift a positive multi-limb Int left across a limb boundary",
  exactIntNatExternalCase
    "int-shift-left-multi-limb-negative"
    ``Source.shiftLeftInt Source.shiftLeftInt ``Int.shiftLeft
    (-340282366920938463463374607431768211473)
    65
    #["stress", "int", "signed", "external", "bitwise", "int-shift", "shift-left",
      "negative", "heap", "multi-limb", "growth", "cross-limb"]
    "Shift a negative multi-limb Int left while preserving its sign",
  exactIntNatExternalCase
    "int-shift-right-multi-limb-positive"
    ``Source.shiftRightInt Source.shiftRightInt ``Int.shiftRight
    340282366920938463463374607431768211473
    65
    #["stress", "int", "signed", "external", "bitwise", "int-shift", "shift-right",
      "positive", "heap", "multi-limb", "cross-limb"]
    "Shift a positive multi-limb Int right across a limb boundary",
  exactIntNatExternalCase
    "int-shift-right-multi-limb-negative"
    ``Source.shiftRightInt Source.shiftRightInt ``Int.shiftRight
    (-340282366920938463463374607431768211473)
    65
    #["stress", "int", "signed", "external", "bitwise", "int-shift", "shift-right",
      "negative", "heap", "multi-limb", "cross-limb", "sign-extension"]
    "Arithmetic-shift a negative multi-limb Int across a limb boundary",
  exactIntNatExternalCase
    "int-shift-right-positive-heap-to-immediate"
    ``Source.shiftRightInt Source.shiftRightInt ``Int.shiftRight
    340282366920938463463374607431768211473
    128
    #["stress", "int", "signed", "external", "bitwise", "int-shift", "shift-right",
      "positive", "heap-input", "multi-limb", "immediate-result",
      "normalization"]
    "Shift a positive multi-limb Int down to immediate one",
  exactIntNatExternalCase
    "int-shift-right-negative-sign-extension"
    ``Source.shiftRightInt Source.shiftRightInt ``Int.shiftRight
    (-340282366920938463463374607431768211473)
    129
    #["stress", "int", "signed", "external", "bitwise", "int-shift", "shift-right",
      "negative", "heap-input", "multi-limb", "immediate-result",
      "sign-extension", "boundary"]
    "Shift past a negative multi-limb Int and retain arithmetic sign extension",
  exactIntNatExternalCase
    "int-shift-right-negative-multi-limb-count"
    ``Source.shiftRightInt Source.shiftRightInt ``Int.shiftRight
    (-340282366920938463463374607431768211473)
    340282366920938463463374607431768211473
    #["stress", "int", "signed", "external", "bitwise", "int-shift", "shift-right",
      "negative", "heap-input", "multi-limb", "multi-limb-count",
      "oversized-count", "immediate-result", "sign-extension"]
    "Use a multi-limb count while arithmetic-shifting a negative Int to minus one",
  { id := "int-dec-eq-multi-limb-true"
    entry := ``Source.decideIntEq
    args := #[
      .int 340282366920938463463374607431768211473,
      .int 340282366920938463463374607431768211473]
    argSchemas := #[.int, .int]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideIntEq
      340282366920938463463374607431768211473
      340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "external", "decision",
      "equality", "true", "multi-limb", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.decEq]
    requiredExecutedExternals := #[``Int.decEq]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.decEq]
    requiredExecutedExternalTrace := some #[``Int.decEq]
    provenance := firProvenance
      "Accept equality of two identical positive multi-limb Int values" },
  { id := "int-dec-eq-opposite-sign-false"
    entry := ``Source.decideIntEq
    args := #[
      .int (-340282366920938463463374607431768211473),
      .int 340282366920938463463374607431768211473]
    argSchemas := #[.int, .int]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideIntEq
      (-340282366920938463463374607431768211473)
      340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "external", "decision",
      "equality", "false", "negative", "positive", "multi-limb", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.decEq]
    requiredExecutedExternals := #[``Int.decEq]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.decEq]
    requiredExecutedExternalTrace := some #[``Int.decEq]
    provenance := firProvenance
      "Reject equality of opposite-sign multi-limb Int values" },
  { id := "int-dec-lt-opposite-sign-true"
    entry := ``Source.decideIntLt
    args := #[
      .int (-340282366920938463463374607431768211473),
      .int 340282366920938463463374607431768211473]
    argSchemas := #[.int, .int]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideIntLt
      (-340282366920938463463374607431768211473)
      340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "external", "decision",
      "ordering", "less-than", "true", "negative", "positive",
      "multi-limb", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.decLt]
    requiredExecutedExternals := #[``Int.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.decLt]
    requiredExecutedExternalTrace := some #[``Int.decLt]
    provenance := firProvenance
      "Order a negative multi-limb Int below its positive magnitude" },
  { id := "int-dec-lt-multi-limb-equality-false"
    entry := ``Source.decideIntLt
    args := #[
      .int 340282366920938463463374607431768211473,
      .int 340282366920938463463374607431768211473]
    argSchemas := #[.int, .int]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideIntLt
      340282366920938463463374607431768211473
      340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "external", "decision",
      "ordering", "less-than", "false", "equality", "multi-limb", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.decLt]
    requiredExecutedExternals := #[``Int.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.decLt]
    requiredExecutedExternalTrace := some #[``Int.decLt]
    provenance := firProvenance
      "Reject strict ordering of equal positive multi-limb Int values" },
  { id := "int-dec-le-multi-limb-equality-true"
    entry := ``Source.decideIntLe
    args := #[
      .int (-340282366920938463463374607431768211473),
      .int (-340282366920938463463374607431768211473)]
    argSchemas := #[.int, .int]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideIntLe
      (-340282366920938463463374607431768211473)
      (-340282366920938463463374607431768211473))
    tags := #["stress", "int", "signed", "external", "decision",
      "ordering", "less-or-equal", "true", "equality", "negative",
      "multi-limb", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.decLe]
    requiredExecutedExternals := #[``Int.decLe]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.decLe]
    requiredExecutedExternalTrace := some #[``Int.decLe]
    provenance := firProvenance
      "Accept non-strict ordering of equal negative multi-limb Int values" },
  { id := "int-dec-le-opposite-sign-false"
    entry := ``Source.decideIntLe
    args := #[
      .int 340282366920938463463374607431768211473,
      .int (-340282366920938463463374607431768211473)]
    argSchemas := #[.int, .int]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideIntLe
      340282366920938463463374607431768211473
      (-340282366920938463463374607431768211473))
    tags := #["stress", "int", "signed", "external", "decision",
      "ordering", "less-or-equal", "false", "positive", "negative",
      "multi-limb", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.decLe]
    requiredExecutedExternals := #[``Int.decLe]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.decLe]
    requiredExecutedExternalTrace := some #[``Int.decLe]
    provenance := firProvenance
      "Reject non-strict ordering of a positive multi-limb Int below a negative one" },
  { id := "int-nat-abs-multi-limb-positive"
    entry := ``Source.natAbsInt
    args := #[.int 340282366920938463463374607431768211473]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ =>
      .nat (Source.natAbsInt 340282366920938463463374607431768211473)
    tags := #["stress", "int", "nat", "signed", "heap", "multi-limb",
      "external", "conversion", "magnitude"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.natAbs]
    requiredExecutedExternals := #[``Int.natAbs]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.natAbs]
    requiredExecutedExternalTrace := some #[``Int.natAbs]
    provenance := firProvenance
      "Take the natural magnitude of a positive multi-limb heap Int" },
  { id := "int-nat-abs-multi-limb-negative"
    entry := ``Source.natAbsInt
    args := #[.int (-340282366920938463463374607431768211473)]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ =>
      .nat (Source.natAbsInt (-340282366920938463463374607431768211473))
    tags := #["stress", "int", "nat", "signed", "negative", "heap",
      "multi-limb", "external", "conversion", "magnitude"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.natAbs]
    requiredExecutedExternals := #[``Int.natAbs]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.natAbs]
    requiredExecutedExternalTrace := some #[``Int.natAbs]
    provenance := firProvenance
      "Take the natural magnitude of a negative multi-limb heap Int" },
  { id := "int-nat-abs-immediate-negative-boundary"
    entry := ``Source.natAbsInt
    args := #[.int (-2147483648)]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ => .nat (Source.natAbsInt (-2147483648))
    tags := #["stress", "int", "nat", "signed", "negative", "boundary",
      "external", "conversion", "magnitude"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.natAbs]
    requiredExecutedExternals := #[``Int.natAbs]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.natAbs]
    requiredExecutedExternalTrace := some #[``Int.natAbs]
    provenance := firProvenance
      "Take the natural magnitude at the negative immediate Int boundary" },
  { id := "int-nat-abs-heap-negative-boundary"
    entry := ``Source.natAbsInt
    args := #[.int (-2147483649)]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ => .nat (Source.natAbsInt (-2147483649))
    tags := #["stress", "int", "nat", "signed", "negative", "boundary",
      "heap", "external", "conversion", "magnitude"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Int.natAbs]
    requiredExecutedExternals := #[``Int.natAbs]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.natAbs]
    requiredExecutedExternalTrace := some #[``Int.natAbs]
    provenance := firProvenance
      "Take the natural magnitude of the first negative heap Int" },
  { id := "int-literal-immediate-positive"
    entry := ``Source.intPosImmediate
    resultSchema := .int
    native := fun _ => .int Source.intPosImmediate
    tags := #["stress", "int", "signed", "literal", "external", "boundary"]
    requiredLcnfForms := #["fap", "inc", "return", "lit", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "inc"]
    requiredExternals := #[``Int.ofNat]
    requiredExecutedExternals := #[``Int.ofNat]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat]
    requiredExecutedExternalTrace := some #[``Int.ofNat]
    provenance := firProvenance "Compiler-built largest positive immediate Int" },
  { id := "int-literal-heap-positive"
    entry := ``Source.intPosHeap
    resultSchema := .int
    native := fun _ => .int Source.intPosHeap
    tags := #["stress", "int", "signed", "literal", "external", "boundary", "heap"]
    requiredLcnfForms := #["fap", "inc", "return", "lit", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "inc"]
    requiredExternals := #[``Int.ofNat]
    requiredExecutedExternals := #[``Int.ofNat]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat]
    requiredExecutedExternalTrace := some #[``Int.ofNat]
    provenance := firProvenance "Compiler-built first positive heap Int" },
  { id := "int-literal-immediate-negative"
    entry := ``Source.intNegImmediate
    resultSchema := .int
    native := fun _ => .int Source.intNegImmediate
    tags := #["stress", "int", "signed", "negative", "literal", "external", "boundary"]
    requiredLcnfForms := #["fap", "inc", "return", "lit", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "inc"]
    requiredExternals := #[``Int.ofNat, ``Int.neg]
    requiredExecutedExternals := #[``Int.ofNat, ``Int.neg]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat, ``Int.neg]
    requiredExecutedExternalTrace := some #[``Int.ofNat, ``Int.neg]
    provenance := firProvenance "Compiler-built smallest negative immediate Int" },
  { id := "int-literal-heap-negative"
    entry := ``Source.intNegHeap
    resultSchema := .int
    native := fun _ => .int Source.intNegHeap
    tags := #["stress", "int", "signed", "negative", "literal", "external", "boundary", "heap"]
    requiredLcnfForms := #["fap", "inc", "return", "lit", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "inc"]
    requiredExternals := #[``Int.ofNat, ``Int.neg]
    requiredExecutedExternals := #[``Int.ofNat, ``Int.neg]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat, ``Int.neg]
    requiredExecutedExternalTrace := some #[``Int.ofNat, ``Int.neg]
    provenance := firProvenance "Compiler-built first negative heap Int" },
  { id := "int-classify-immediate-positive"
    entry := ``Source.classifyInt
    args := #[.int 2147483647]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ => .nat (Source.classifyInt 2147483647)
    tags := #["stress", "int", "signed", "cases", "external", "boundary"]
    requiredLcnfForms := #["fap", "cases", "lit", "return", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "cases"]
    requiredExecutedLcnfFormTrace := some intClassifyFormTrace
    requiredExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalTrace := some #[``Int.ofNat, ``Int.decLt]
    provenance := firProvenance "Classify the largest positive immediate Int" },
  { id := "int-classify-heap-positive"
    entry := ``Source.classifyInt
    args := #[.int 2147483648]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ => .nat (Source.classifyInt 2147483648)
    tags := #["stress", "int", "signed", "cases", "external", "boundary", "heap"]
    requiredLcnfForms := #["fap", "cases", "lit", "return", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "cases"]
    requiredExecutedLcnfFormTrace := some intClassifyFormTrace
    requiredExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalTrace := some #[``Int.ofNat, ``Int.decLt]
    provenance := firProvenance "Classify the first positive heap Int" },
  { id := "int-classify-immediate-negative"
    entry := ``Source.classifyInt
    args := #[.int (-2147483648)]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ => .nat (Source.classifyInt (-2147483648))
    tags := #["stress", "int", "signed", "negative", "cases", "external", "boundary"]
    requiredLcnfForms := #["fap", "cases", "lit", "return", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "cases"]
    requiredExecutedLcnfFormTrace := some intClassifyFormTrace
    requiredExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalTrace := some #[``Int.ofNat, ``Int.decLt]
    provenance := firProvenance "Classify the smallest negative immediate Int" },
  { id := "int-classify-heap-negative"
    entry := ``Source.classifyInt
    args := #[.int (-2147483649)]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ => .nat (Source.classifyInt (-2147483649))
    tags := #["stress", "int", "signed", "negative", "cases", "external", "boundary", "heap"]
    requiredLcnfForms := #["fap", "cases", "lit", "return", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "cases"]
    requiredExecutedLcnfFormTrace := some intClassifyFormTrace
    requiredExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalTrace := some #[``Int.ofNat, ``Int.decLt]
    provenance := firProvenance "Classify the first negative heap Int" },
  { id := "int-classify-multi-limb-positive"
    entry := ``Source.classifyInt
    args := #[.int 340282366920938463463374607431768211473]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ =>
      .nat (Source.classifyInt 340282366920938463463374607431768211473)
    tags := #["stress", "int", "signed", "cases", "external", "heap",
      "multi-limb"]
    requiredLcnfForms := #["fap", "cases", "lit", "return", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "cases"]
    requiredExecutedLcnfFormTrace := some intClassifyFormTrace
    requiredExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalTrace := some #[``Int.ofNat, ``Int.decLt]
    provenance := firProvenance "Classify a positive multi-limb heap Int" }]

end Fir.Validation.Corpus
