module

public import Fir.Validation.Corpus.Basic

/-! Validation cases: part 4 of 4 of `postConversionCases`, in corpus order. -/

public section

namespace Fir.Validation.Corpus

def postConversionCases4 : Array Case := #[
  { id := "int-classify-multi-limb-negative"
    entry := ``Source.classifyInt
    args := #[.int (-340282366920938463463374607431768211473)]
    argSchemas := #[.int]
    resultSchema := .nat
    native := fun _ =>
      .nat (Source.classifyInt (-340282366920938463463374607431768211473))
    tags := #["stress", "int", "signed", "negative", "cases", "external",
      "heap", "multi-limb"]
    requiredLcnfForms := #["fap", "cases", "lit", "return", "extern"]
    requiredExecutedLcnfForms := #["fap", "lit", "extern", "return", "cases"]
    requiredExecutedLcnfFormTrace := some intClassifyFormTrace
    requiredExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternals := #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Int.ofNat, ``Int.decLt]
    requiredExecutedExternalTrace := some #[``Int.ofNat, ``Int.decLt]
    provenance := firProvenance "Classify a negative multi-limb heap Int" },
  { id := "nat-add-small"
    entry := ``Source.addNat
    args := #[.nat 20, .nat 22]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.addNat 20 22)
    tags := #["quick", "external", "pure", "nat", "arithmetic"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``Nat.add]
    requiredExecutedExternals := #[``Nat.add]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.add]
    requiredExecutedExternalTrace := some #[``Nat.add]
    provenance := firProvenance "Controlled Nat.add external on tagged operands" },
  { id := "nat-add-tagged-to-heap"
    entry := ``Source.addNat
    args := #[.nat 9223372036854775807, .nat 1]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.addNat 9223372036854775807 1)
    tags := #["stress", "external", "pure", "nat", "arithmetic", "boundary", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``Nat.add]
    requiredExecutedExternals := #[``Nat.add]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.add]
    requiredExecutedExternalTrace := some #[``Nat.add]
    provenance := firProvenance "Nat.add crossing the tagged-to-heap result boundary" },
  { id := "nat-add-heap-input"
    entry := ``Source.addNat
    args := #[.nat Source.largeNat, .nat 7]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.addNat Source.largeNat 7)
    tags := #["stress", "external", "pure", "nat", "arithmetic", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``Nat.add]
    requiredExecutedExternals := #[``Nat.add]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.add]
    requiredExecutedExternalTrace := some #[``Nat.add]
    provenance := firProvenance "Nat.add decoding and returning heap natural values" },
  { id := "nat-mul-small"
    entry := ``Source.mulNat
    args := #[.nat 6, .nat 7]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.mulNat 6 7)
    tags := #["quick", "external", "pure", "nat", "arithmetic",
      "multiplication", "tagged"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.mul]
    requiredExecutedExternals := #[``Nat.mul]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.mul]
    requiredExecutedExternalTrace := some #[``Nat.mul]
    provenance := firProvenance
      "Multiply two tagged naturals and retain an immediate result" },
  { id := "nat-mul-tagged-to-heap"
    entry := ``Source.mulNat
    args := #[.nat 9223372036854775807, .nat 2]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.mulNat 9223372036854775807 2)
    tags := #["stress", "external", "pure", "nat", "arithmetic",
      "multiplication", "boundary", "heap", "overflow"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.mul]
    requiredExecutedExternals := #[``Nat.mul]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.mul]
    requiredExecutedExternalTrace := some #[``Nat.mul]
    provenance := firProvenance
      "Multiply tagged naturals across the tagged-to-heap result boundary" },
  { id := "nat-mul-multi-limb-growth"
    entry := ``Source.mulNat
    args := #[
      .nat 340282366920938463463374607431768211473,
      .nat 18446744073709551619]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.mulNat
      340282366920938463463374607431768211473
      18446744073709551619)
    tags := #["stress", "external", "pure", "nat", "arithmetic",
      "multiplication", "heap", "multi-limb", "growth"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.mul]
    requiredExecutedExternals := #[``Nat.mul]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.mul]
    requiredExecutedExternalTrace := some #[``Nat.mul]
    provenance := firProvenance
      "Multiply two heap naturals into an exact larger multi-limb result" },
  { id := "nat-mul-multi-limb-zero"
    entry := ``Source.mulNat
    args := #[
      .nat 340282366920938463463374607431768211473,
      .nat 0]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.mulNat
      340282366920938463463374607431768211473
      0)
    tags := #["stress", "external", "pure", "nat", "arithmetic",
      "multiplication", "heap-input", "multi-limb", "zero", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.mul]
    requiredExecutedExternals := #[``Nat.mul]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.mul]
    requiredExecutedExternalTrace := some #[``Nat.mul]
    provenance := firProvenance
      "Collapse a heap multi-limb natural times zero to a tagged result" },
  { id := "nat-divmod-small"
    entry := ``Source.divModNat
    args := #[.nat 43, .nat 7]
    argSchemas := #[.nat, .nat]
    resultSchema := .ctor "Prod.mk" 0 #[.nat, .nat]
    native := fun _ => natPairDatum (Source.divModNat 43 7)
    tags := #["quick", "external", "pure", "nat", "arithmetic",
      "division", "remainder", "euclidean", "tagged"]
    requiredLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfFormTrace := some pairedExternalCallFormTrace
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``Nat.div, ``Nat.mod]
    requiredExecutedExternals := #[``Nat.div, ``Nat.mod]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.div, ``Nat.mod]
    requiredExecutedExternalTrace := some #[``Nat.div, ``Nat.mod]
    provenance := firProvenance
      "Return tagged natural quotient and remainder from one input pair" },
  { id := "nat-divmod-multi-limb"
    entry := ``Source.divModNat
    args := #[
      .nat 340282366920938463463374607431768211473,
      .nat 18446744073709551619]
    argSchemas := #[.nat, .nat]
    resultSchema := .ctor "Prod.mk" 0 #[.nat, .nat]
    native := fun _ => natPairDatum (Source.divModNat
      340282366920938463463374607431768211473
      18446744073709551619)
    tags := #["stress", "external", "pure", "nat", "arithmetic",
      "division", "remainder", "euclidean", "heap", "multi-limb", "exact"]
    requiredLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfFormTrace := some pairedExternalCallFormTrace
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``Nat.div, ``Nat.mod]
    requiredExecutedExternals := #[``Nat.div, ``Nat.mod]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.div, ``Nat.mod]
    requiredExecutedExternalTrace := some #[``Nat.div, ``Nat.mod]
    provenance := firProvenance
      "Retain exact multi-limb natural quotient and tagged remainder together" },
  { id := "nat-divmod-zero-divisor"
    entry := ``Source.divModNat
    args := #[
      .nat 340282366920938463463374607431768211473,
      .nat 0]
    argSchemas := #[.nat, .nat]
    resultSchema := .ctor "Prod.mk" 0 #[.nat, .nat]
    native := fun _ => natPairDatum (Source.divModNat
      340282366920938463463374607431768211473
      0)
    tags := #["stress", "external", "pure", "nat", "arithmetic",
      "division", "remainder", "euclidean", "heap", "multi-limb",
      "zero-divisor", "boundary"]
    requiredLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfForms := #["ctor", "extern", "fap", "return"]
    requiredExecutedLcnfFormTrace := some pairedExternalCallFormTrace
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``Nat.div, ``Nat.mod]
    requiredExecutedExternals := #[``Nat.div, ``Nat.mod]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.div, ``Nat.mod]
    requiredExecutedExternalTrace := some #[``Nat.div, ``Nat.mod]
    provenance := firProvenance
      "Pin Nat division by zero to zero and remainder by zero to the dividend" },
  exactNatBinaryExternalCase
    "nat-land-multi-limb-to-tagged" ``Source.landNat Source.landNat ``Nat.land
    340282366920938463463374607431768211473
    18446744073709551619
    #["stress", "external", "pure", "nat", "bitwise", "and", "heap-input",
      "multi-limb", "tagged-result", "normalization"]
    "Intersect multi-limb heap naturals into the tagged value one",
  exactNatBinaryExternalCase
    "nat-lor-multi-limb-growth" ``Source.lorNat Source.lorNat ``Nat.lor
    340282366920938463463374607431768211473
    18446744073709551619
    #["stress", "external", "pure", "nat", "bitwise", "or", "heap",
      "multi-limb", "growth"]
    "Union disjoint high limbs and overlapping low bits exactly",
  exactNatBinaryExternalCase
    "nat-xor-multi-limb-mixed" ``Source.xorNat Source.xorNat ``Nat.xor
    340282366920938463463374607431768211473
    18446744073709551619
    #["stress", "external", "pure", "nat", "bitwise", "xor", "heap",
      "multi-limb", "mixed-bits"]
    "Exclusive-or heap naturals with high disjoint and low overlapping bits",
  exactNatBinaryExternalCase
    "nat-xor-multi-limb-cancellation" ``Source.xorNat Source.xorNat ``Nat.xor
    340282366920938463463374607431768211473
    340282366920938463463374607431768211473
    #["stress", "external", "pure", "nat", "bitwise", "xor", "heap-input",
      "multi-limb", "zero", "tagged-result", "normalization"]
    "Cancel equal multi-limb heap naturals to tagged zero",
  exactNatBinaryExternalCase
    "nat-shift-left-tagged-to-heap" ``Source.shiftLeftNat Source.shiftLeftNat
    ``Nat.shiftLeft
    9223372036854775807
    1
    #["stress", "external", "pure", "nat", "bitwise", "shift-left",
      "boundary", "tagged-input", "heap-result", "growth"]
    "Shift the tagged maximum across the heap representation boundary",
  exactNatBinaryExternalCase
    "nat-shift-left-multi-limb-growth" ``Source.shiftLeftNat Source.shiftLeftNat
    ``Nat.shiftLeft
    340282366920938463463374607431768211473
    65
    #["stress", "external", "pure", "nat", "bitwise", "shift-left", "heap",
      "multi-limb", "growth", "cross-limb"]
    "Shift a multi-limb heap natural left across a limb boundary",
  exactNatBinaryExternalCase
    "nat-shift-right-first-heap" ``Source.shiftRightNat Source.shiftRightNat
    ``Nat.shiftRight
    340282366920938463463374607431768211473
    65
    #["stress", "external", "pure", "nat", "bitwise", "shift-right",
      "heap", "multi-limb", "boundary", "heap-result", "cross-limb"]
    "Shift a multi-limb natural down to the first heap value",
  exactNatBinaryExternalCase
    "nat-shift-right-heap-to-tagged" ``Source.shiftRightNat Source.shiftRightNat
    ``Nat.shiftRight
    340282366920938463463374607431768211473
    128
    #["stress", "external", "pure", "nat", "bitwise", "shift-right",
      "heap-input", "multi-limb", "tagged-result", "normalization"]
    "Shift a multi-limb heap natural down to tagged one",
  exactNatBinaryExternalCase
    "nat-shift-right-exhausted" ``Source.shiftRightNat Source.shiftRightNat
    ``Nat.shiftRight
    340282366920938463463374607431768211473
    129
    #["stress", "external", "pure", "nat", "bitwise", "shift-right",
      "heap-input", "multi-limb", "zero", "tagged-result", "boundary"]
    "Shift one bit past a multi-limb natural into tagged zero",
  exactNatBinaryExternalCase
    "nat-shift-right-multi-limb-count" ``Source.shiftRightNat Source.shiftRightNat
    ``Nat.shiftRight
    340282366920938463463374607431768211473
    340282366920938463463374607431768211473
    #["stress", "external", "pure", "nat", "bitwise", "shift-right",
      "heap-input", "multi-limb", "multi-limb-count", "oversized-count",
      "zero", "tagged-result"]
    "Use a multi-limb shift count larger than the value bit width",
  { id := "nat-sub-multi-limb-preserves-heap"
    entry := ``Source.subNat
    args := #[
      .nat 340282366920938463463374607431768211473,
      .nat 17]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.subNat
      340282366920938463463374607431768211473
      17)
    tags := #["stress", "external", "pure", "nat", "arithmetic",
      "subtraction", "heap", "multi-limb"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.sub]
    requiredExecutedExternals := #[``Nat.sub]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.sub]
    requiredExecutedExternalTrace := some #[``Nat.sub]
    provenance := firProvenance
      "Subtract 17 from 2^128 + 17 and retain a multi-limb heap result" },
  { id := "nat-sub-multi-limb-equality"
    entry := ``Source.subNat
    args := #[
      .nat 340282366920938463463374607431768211473,
      .nat 340282366920938463463374607431768211473]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.subNat
      340282366920938463463374607431768211473
      340282366920938463463374607431768211473)
    tags := #["stress", "external", "pure", "nat", "arithmetic",
      "subtraction", "heap", "multi-limb", "equality", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.sub]
    requiredExecutedExternals := #[``Nat.sub]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.sub]
    requiredExecutedExternalTrace := some #[``Nat.sub]
    provenance := firProvenance
      "Subtract equal multi-limb heap naturals to immediate zero" },
  { id := "nat-sub-multi-limb-underflow"
    entry := ``Source.subNat
    args := #[
      .nat 17,
      .nat 340282366920938463463374607431768211473]
    argSchemas := #[.nat, .nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.subNat
      17
      340282366920938463463374607431768211473)
    tags := #["stress", "external", "pure", "nat", "arithmetic",
      "subtraction", "heap", "multi-limb", "saturation", "underflow",
      "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.sub]
    requiredExecutedExternals := #[``Nat.sub]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.sub]
    requiredExecutedExternalTrace := some #[``Nat.sub]
    provenance := firProvenance
      "Saturate tagged-minus-multi-limb Nat subtraction at immediate zero" },
  { id := "nat-dec-eq-multi-limb-true"
    entry := ``Source.decideNatEq
    args := #[
      .nat 340282366920938463463374607431768211473,
      .nat 340282366920938463463374607431768211473]
    argSchemas := #[.nat, .nat]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideNatEq
      340282366920938463463374607431768211473
      340282366920938463463374607431768211473)
    tags := #["stress", "external", "pure", "nat", "decision", "equality",
      "true", "heap", "multi-limb"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.decEq]
    requiredExecutedExternals := #[``Nat.decEq]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.decEq]
    requiredExecutedExternalTrace := some #[``Nat.decEq]
    provenance := firProvenance
      "Decide equality of identical multi-limb heap naturals" },
  { id := "nat-dec-eq-tagged-heap-false"
    entry := ``Source.decideNatEq
    args := #[.nat 9223372036854775807, .nat 9223372036854775808]
    argSchemas := #[.nat, .nat]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideNatEq
      9223372036854775807 9223372036854775808)
    tags := #["stress", "external", "pure", "nat", "decision", "equality",
      "false", "boundary", "immediate", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.decEq]
    requiredExecutedExternals := #[``Nat.decEq]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.decEq]
    requiredExecutedExternalTrace := some #[``Nat.decEq]
    provenance := firProvenance
      "Reject equality across the tagged-to-heap Nat boundary" },
  { id := "nat-dec-lt-tagged-heap-true"
    entry := ``Source.decideNatLt
    args := #[.nat 9223372036854775807, .nat 9223372036854775808]
    argSchemas := #[.nat, .nat]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideNatLt
      9223372036854775807 9223372036854775808)
    tags := #["stress", "external", "pure", "nat", "decision", "ordering",
      "less-than", "true", "boundary", "immediate", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.decLt]
    requiredExecutedExternals := #[``Nat.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.decLt]
    requiredExecutedExternalTrace := some #[``Nat.decLt]
    provenance := firProvenance
      "Decide strict ordering across the tagged-to-heap Nat boundary" },
  { id := "nat-dec-lt-multi-limb-equality-false"
    entry := ``Source.decideNatLt
    args := #[
      .nat 340282366920938463463374607431768211473,
      .nat 340282366920938463463374607431768211473]
    argSchemas := #[.nat, .nat]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideNatLt
      340282366920938463463374607431768211473
      340282366920938463463374607431768211473)
    tags := #["stress", "external", "pure", "nat", "decision", "ordering",
      "less-than", "false", "equality", "heap", "multi-limb"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.decLt]
    requiredExecutedExternals := #[``Nat.decLt]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.decLt]
    requiredExecutedExternalTrace := some #[``Nat.decLt]
    provenance := firProvenance
      "Reject strict ordering for equal multi-limb heap naturals" },
  { id := "nat-dec-le-multi-limb-equality-true"
    entry := ``Source.decideNatLe
    args := #[
      .nat 340282366920938463463374607431768211473,
      .nat 340282366920938463463374607431768211473]
    argSchemas := #[.nat, .nat]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideNatLe
      340282366920938463463374607431768211473
      340282366920938463463374607431768211473)
    tags := #["stress", "external", "pure", "nat", "decision", "ordering",
      "less-or-equal", "true", "equality", "heap", "multi-limb"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.decLe]
    requiredExecutedExternals := #[``Nat.decLe]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.decLe]
    requiredExecutedExternalTrace := some #[``Nat.decLe]
    provenance := firProvenance
      "Accept non-strict ordering for equal multi-limb heap naturals" },
  { id := "nat-dec-le-heap-tagged-false"
    entry := ``Source.decideNatLe
    args := #[.nat 9223372036854775808, .nat 9223372036854775807]
    argSchemas := #[.nat, .nat]
    resultSchema := .bool
    native := fun _ => .bool (Source.decideNatLe
      9223372036854775808 9223372036854775807)
    tags := #["stress", "external", "pure", "nat", "decision", "ordering",
      "less-or-equal", "false", "boundary", "immediate", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormTrace := some externalCallFormTrace
    requiredExternals := #[``Nat.decLe]
    requiredExecutedExternals := #[``Nat.decLe]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``Nat.decLe]
    requiredExecutedExternalTrace := some #[``Nat.decLe]
    provenance := firProvenance
      "Reject non-strict ordering from the first heap Nat to tagged maximum" },
  { id := "effect-record-nat"
    entry := ``Source.recordOnce
    args := #[.nat 7]
    argSchemas := #[.nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.recordOnce 7)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags := #["quick", "effect", "external", "nat"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``NativeEffects.recordImpl]
    requiredExecutedExternals := #[``NativeEffects.recordImpl]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``NativeEffects.recordImpl]
    requiredExecutedExternalTrace := some #[``NativeEffects.recordImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordImpl
      operation := "validation.record"
      argSchemas := #[.nat]
      resultSchema := some .nat }]
    provenance := firProvenance
      "Native-recorded effect projected from the matching final-impure external" },
  { id := "effect-record-twice"
    entry := ``Source.recordTwice
    args := #[.nat 7]
    argSchemas := #[.nat]
    resultSchema := .nat
    native := fun _ => .nat (Source.recordTwice 7)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags := #["quick", "effect", "external", "nat", "sequence", "multiplicity"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``NativeEffects.recordImpl]
    requiredExecutedExternals := #[``NativeEffects.recordImpl]
    requiredExecutedExternalCounts :=
      #[{ external := ``NativeEffects.recordImpl, minimum := 2, maximum := some 2 }]
    requiredExecutedExternalTrace :=
      some #[``NativeEffects.recordImpl, ``NativeEffects.recordImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordImpl
      operation := "validation.record"
      argSchemas := #[.nat]
      resultSchema := some .nat }]
    provenance := firProvenance
      "Preserve the count and order of two native-recorded external effects" },
  { id := "effect-record-byte-array-twice"
    entry := ``Source.recordByteArrayTwice
    args := #[.bytes #[0, 127, 128, 255]]
    argSchemas := #[.bytes]
    resultSchema := .bytes
    native := fun _ => byteArrayDatum
      (Source.recordByteArrayTwice ⟨#[0, 127, 128, 255]⟩)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags :=
      #["stress", "effect", "external", "bytes", "heap", "mutation", "snapshot",
        "sequence", "multiplicity"]
    requiredLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "extern", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 }]
    requiredExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalCounts :=
      #[{ external := ``NativeEffects.recordByteArrayImpl, minimum := 2,
          maximum := some 2 }]
    requiredExecutedExternalTrace :=
      some #[``NativeEffects.recordByteArrayImpl, ``NativeEffects.recordByteArrayImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordByteArrayImpl
      operation := "validation.recordByteArray"
      argSchemas := #[.bytes, .bits 8]
      resultSchema := some .bytes }]
    provenance := firProvenance
      "Preserve two mutable heap arguments and results at their external event-time states" },
  { id := "effect-record-aliased-byte-array-arguments"
    entry := ``Source.recordAliasedByteArrays
    args := #[.bytes #[0, 127, 128, 255], .bytes #[0, 127, 128, 255]]
    argSchemas := #[.bytes, .bytes]
    argumentAliases := #[{ source := 0, target := 1 }]
    resultSchema := byteArrayPairSchema
    native := fun _ =>
      let shared : ByteArray := ⟨#[0, 127, 128, 255]⟩
      byteArrayPairDatum (Source.recordAliasedByteArrays shared shared)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags :=
      #["stress", "effect", "external", "bytes", "heap", "mutation", "ownership",
        "shared", "copy-on-write", "alias", "argument-alias"]
    requiredLcnfForms := #["lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "lit", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some #["lit", "fap", "extern", "ctor", "return"]
    requiredAdministrativeStepKinds := #["admin:yield-bind", "admin:yield-done"]
    requiredExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalTrace := some #[``NativeEffects.recordByteArrayImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordByteArrayImpl
      operation := "validation.recordByteArray"
      argSchemas := #[.bytes, .bits 8]
      resultSchema := some .bytes }]
    provenance := firProvenance
      "Materialize one runner-supplied ByteArray as two owned arguments and preserve its original alias" },
  { id := "effect-record-nested-aliased-byte-array-layout"
    entry := ``Source.recordNestedAliasedByteArrayLayout
    args := #[.ctor "NestedAliasedByteArrays.mk" 0 #[
      .bytes #[0, 127, 128, 255],
      .bytes #[0, 127, 128, 255]]]
    argSchemas := #[aliasedByteArrayLayoutSchema]
    nestedArgumentAliases := #[{
      source := { argument := 0, children := #[0] }
      target := { argument := 0, children := #[1] } }]
    resultSchema := byteArrayPairSchema
    native := fun _ =>
      let shared : ByteArray := ⟨#[0, 127, 128, 255]⟩
      let input : Source.NestedAliasedByteArrays := {
        first := shared
        second := shared }
      byteArrayPairDatum (Source.recordNestedAliasedByteArrayLayout input)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags :=
      #["stress", "effect", "external", "bytes", "heap", "constructor",
        "mutation", "ownership", "shared", "copy-on-write", "alias",
        "nested-argument-alias"]
    requiredLcnfForms :=
      #["oproj", "join", "isShared", "cases", "jump", "lit", "fap",
        "extern", "oset", "return"]
    requiredExecutedLcnfForms :=
      #["oproj", "join", "isShared", "cases", "jump", "lit", "fap",
        "extern", "oset", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "oproj", minimum := 2, maximum := some 2 },
        { form := "join", minimum := 2, maximum := some 2 },
        { form := "isShared", minimum := 1, maximum := some 1 },
        { form := "cases", minimum := 2, maximum := some 2 },
        { form := "jump", minimum := 2, maximum := some 2 },
        { form := "lit", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "oset", minimum := 1, maximum := some 1 },
        { form := "return", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some
      #["oproj", "oproj", "join", "isShared", "cases", "jump", "lit",
        "fap", "extern", "join", "cases", "oset", "jump", "return"]
    requiredAdministrativeStepKinds := #["admin:yield-bind", "admin:yield-done"]
    requiredExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalTrace := some #[``NativeEffects.recordByteArrayImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordByteArrayImpl
      operation := "validation.recordByteArray"
      argSchemas := #[.bytes, .bits 8]
      resultSchema := some .bytes }]
    provenance := firProvenance
      "Preserve one nested ByteArray across two owning constructor fields before copy-on-write" },
  { id := "effect-record-nested-aliased-byte-array-list"
    entry := ``Source.recordNestedAliasedByteArrayList
    args := #[.seq #[
      .bytes #[0, 127, 128, 255],
      .bytes #[0, 127, 128, 255]]]
    argSchemas := #[.seq .bytes]
    nestedArgumentAliases := #[{
      source := { argument := 0, children := #[0] }
      target := { argument := 0, children := #[1] } }]
    resultSchema := byteArrayPairSchema
    native := fun _ =>
      let shared : ByteArray := ⟨#[0, 127, 128, 255]⟩
      byteArrayPairDatum
        (Source.recordNestedAliasedByteArrayList [shared, shared])
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags :=
      #["stress", "effect", "external", "bytes", "heap", "list",
        "mutation", "ownership", "shared", "copy-on-write", "alias",
        "nested-argument-alias"]
    requiredLcnfForms := #["cases", "oproj", "lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "oproj", "lit", "fap", "extern", "return"]
    requiredExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalTrace := some #[``NativeEffects.recordByteArrayImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordByteArrayImpl
      operation := "validation.recordByteArray"
      argSchemas := #[.bytes, .bits 8]
      resultSchema := some .bytes }]
    provenance := firProvenance
      "Preserve one ByteArray across two owning List elements before copy-on-write" },
  { id := "effect-record-nested-aliased-byte-array-mixed-layout"
    entry := ``Source.recordNestedAliasedByteArrayMixedLayout
    args := #[.ctor "MixedLayoutAliasedByteArrays.mk" 0 #[
      .bytes #[0, 127, 128, 255],
      .bytes #[0, 127, 128, 255],
      .usize 17,
      .bits 32 0xdecafbad]]
    argSchemas := #[mixedLayoutAliasedByteArraySchema]
    nestedArgumentAliases := #[{
      source := { argument := 0, children := #[0] }
      target := { argument := 0, children := #[1] } }]
    resultSchema := mixedLayoutAliasedByteArraySchema
    native := fun _ =>
      let shared : ByteArray := ⟨#[0, 127, 128, 255]⟩
      let input : Source.MixedLayoutAliasedByteArrays := {
        first := shared
        second := shared
        cursor := 17
        marker := 0xdecafbad }
      mixedLayoutAliasedByteArrayDatum
        (Source.recordNestedAliasedByteArrayMixedLayout input)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags :=
      #["stress", "effect", "external", "bytes", "heap", "constructor",
        "mixed-layout", "packed-scalar", "usize", "uint32", "mutation",
        "ownership", "shared", "copy-on-write", "alias",
        "nested-argument-alias"]
    requiredLcnfForms := #["oproj", "lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["oproj", "lit", "fap", "extern", "return"]
    requiredExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalTrace := some #[``NativeEffects.recordByteArrayImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordByteArrayImpl
      operation := "validation.recordByteArray"
      argSchemas := #[.bytes, .bits 8]
      resultSchema := some .bytes }]
    provenance := firProvenance
      "Preserve a nested ByteArray alias while materializing and returning the surrounding USize/UInt32 constructor lanes" },
  { id := "effect-record-triply-aliased-byte-array-arguments"
    entry := ``Source.recordTriplyAliasedByteArrays
    args :=
      #[.bytes #[0, 127, 128, 255], .bytes #[0, 127, 128, 255],
        .bytes #[0, 127, 128, 255]]
    argSchemas := #[.bytes, .bytes, .bytes]
    argumentAliases :=
      #[{ source := 0, target := 1 }, { source := 0, target := 2 }]
    resultSchema := byteArrayTripleSchema
    native := fun _ =>
      let shared : ByteArray := ⟨#[0, 127, 128, 255]⟩
      byteArrayTripleDatum
        (Source.recordTriplyAliasedByteArrays shared shared shared)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags :=
      #["stress", "effect", "external", "bytes", "heap", "mutation", "ownership",
        "shared", "copy-on-write", "alias", "argument-alias", "multiplicity"]
    requiredLcnfForms := #["lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "lit", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 },
        { form := "ctor", minimum := 2, maximum := some 2 },
        { form := "return", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace :=
      some #["lit", "fap", "extern", "ctor", "ctor", "return"]
    requiredAdministrativeStepKinds := #["admin:yield-bind", "admin:yield-done"]
    requiredExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalTrace := some #[``NativeEffects.recordByteArrayImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordByteArrayImpl
      operation := "validation.recordByteArray"
      argSchemas := #[.bytes, .bits 8]
      resultSchema := some .bytes }]
    provenance := firProvenance
      "Retain one runner-supplied ByteArray three times and preserve both original aliases after copy-on-write" },
  { id := "effect-record-two-aliased-byte-array-groups"
    entry := ``Source.recordTwoAliasedByteArrayGroups
    args :=
      #[.bytes #[0, 127, 128, 255], .bytes #[0, 127, 128, 255],
        .bytes #[1, 2, 3], .bytes #[1, 2, 3]]
    argSchemas := #[.bytes, .bytes, .bytes, .bytes]
    argumentAliases :=
      #[{ source := 0, target := 1 }, { source := 2, target := 3 }]
    resultSchema := byteArrayPairPairSchema
    native := fun _ =>
      let first : ByteArray := ⟨#[0, 127, 128, 255]⟩
      let second : ByteArray := ⟨#[1, 2, 3]⟩
      byteArrayPairPairDatum
        (Source.recordTwoAliasedByteArrayGroups first first second second)
    nativeBefore := NativeEffects.reset
    nativeEffects := fun _ => NativeEffects.take
    tags :=
      #["stress", "effect", "external", "bytes", "heap", "mutation", "ownership",
        "shared", "copy-on-write", "alias", "argument-alias", "multiplicity",
        "sequence"]
    requiredLcnfForms := #["lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["lit", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "lit", minimum := 2, maximum := some 2 },
        { form := "fap", minimum := 2, maximum := some 2 },
        { form := "extern", minimum := 2, maximum := some 2 },
        { form := "ctor", minimum := 3, maximum := some 3 },
        { form := "return", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace :=
      some #["lit", "fap", "extern", "lit", "fap", "extern",
        "ctor", "ctor", "ctor", "return"]
    requiredAdministrativeStepKinds := #["admin:yield-bind", "admin:yield-done"]
    requiredExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternals := #[``NativeEffects.recordByteArrayImpl]
    requiredExecutedExternalCounts :=
      #[{ external := ``NativeEffects.recordByteArrayImpl, minimum := 2,
          maximum := some 2 }]
    requiredExecutedExternalTrace :=
      some #[``NativeEffects.recordByteArrayImpl, ``NativeEffects.recordByteArrayImpl]
    effectProjections := #[{
      external := ``NativeEffects.recordByteArrayImpl
      operation := "validation.recordByteArray"
      argSchemas := #[.bytes, .bits 8]
      resultSchema := some .bytes }]
    provenance := firProvenance
      "Materialize two independent aliased roots and preserve each original after ordered copy-on-write effects" },
  { id := "byte-array-roundtrip"
    entry := ``Source.idByteArray
    args := #[.bytes #[0, 127, 128, 255]]
    argSchemas := #[.bytes]
    resultSchema := .bytes
    native := fun _ => byteArrayDatum
      (Source.idByteArray ⟨#[0, 127, 128, 255]⟩)
    tags := #["quick", "bytes", "packed-layout", "roundtrip", "boundary"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance "Runner-supplied packed ByteArray ABI round-trip" },
  { id := "empty-byte-array-roundtrip"
    entry := ``Source.idByteArray
    args := #[.bytes #[]]
    argSchemas := #[.bytes]
    resultSchema := .bytes
    native := fun _ => byteArrayDatum (Source.idByteArray ⟨#[]⟩)
    tags := #["stress", "bytes", "packed-layout", "empty", "roundtrip", "boundary"]
    requiredLcnfForms := #["inc", "return"]
    requiredExecutedLcnfForms := #["inc", "return"]
    provenance := firProvenance
      "Round-trip the empty packed ByteArray representation without an external" },
  { id := "byte-array-size"
    entry := ``Source.byteArraySize
    args := #[.bytes #[0, 127, 128, 255]]
    argSchemas := #[.bytes]
    resultSchema := .nat
    native := fun _ => .nat (Source.byteArraySize ⟨#[0, 127, 128, 255]⟩)
    tags := #["quick", "bytes", "packed-layout", "external", "pure", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``ByteArray.size]
    requiredExecutedExternals := #[``ByteArray.size]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.size]
    requiredExecutedExternalTrace := some #[``ByteArray.size]
    provenance := firProvenance "Controlled ByteArray.size external on packed boundary bytes" },
  { id := "conditional-byte-array-get-taken"
    entry := ``Source.conditionalByteArrayGet
    args := #[.bool true, .bytes #[0, 127, 128, 255]]
    argSchemas := #[.bool, .bytes]
    resultSchema := .bits 8
    native := fun _ =>
      .bits 8 (UInt64.ofNat
        (Source.conditionalByteArrayGet true ⟨#[0, 127, 128, 255]⟩).toNat)
    tags :=
      #["quick", "bytes", "packed-layout", "external", "pure", "control-flow",
        "scalar", "multiplicity"]
    requiredLcnfForms := #["cases", "lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["cases", "lit", "fap", "extern", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 1, maximum := some 1 },
        { form := "extern", minimum := 1, maximum := some 1 }]
    requiredExecutedLcnfFormTrace := some conditionalExternalTakenFormTrace
    requiredExternals := #[``ByteArray.get!]
    requiredExecutedExternals := #[``ByteArray.get!]
    requiredExecutedExternalCounts :=
      #[{ external := ``ByteArray.get!, minimum := 1, maximum := some 1 }]
    requiredExecutedExternalTrace := some #[``ByteArray.get!]
    provenance := firProvenance
      "Take a runtime Boolean branch and dispatch ByteArray.get! exactly once" },
  { id := "conditional-byte-array-get-skipped"
    entry := ``Source.conditionalByteArrayGet
    args := #[.bool false, .bytes #[0, 127, 128, 255]]
    argSchemas := #[.bool, .bytes]
    resultSchema := .bits 8
    native := fun _ =>
      .bits 8 (UInt64.ofNat
        (Source.conditionalByteArrayGet false ⟨#[0, 127, 128, 255]⟩).toNat)
    tags :=
      #["quick", "bytes", "packed-layout", "external", "pure", "control-flow",
        "scalar", "boundary", "path-exclusion", "multiplicity"]
    requiredLcnfForms := #["cases", "lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["cases", "lit", "return"]
    requiredExecutedLcnfFormCounts :=
      #[{ form := "cases", minimum := 1, maximum := some 1 },
        { form := "fap", minimum := 0, maximum := some 0 },
        { form := "extern", minimum := 0, maximum := some 0 }]
    requiredExecutedLcnfFormTrace := some branchFormTrace
    requiredExternals := #[``ByteArray.get!]
    requiredExecutedExternalCounts :=
      #[{ external := ``ByteArray.get!, minimum := 0, maximum := some 0 }]
    requiredExecutedExternalTrace := some #[]
    provenance := firProvenance
      "Skip a retained ByteArray.get! branch and require zero external dispatches" },
  { id := "byte-array-get-zero"
    entry := ``Source.byteArrayGet
    args := #[.bytes #[0, 127, 128, 255], .nat 0]
    argSchemas := #[.bytes, .nat]
    resultSchema := .bits 8
    native := fun _ =>
      .bits 8 (UInt64.ofNat (Source.byteArrayGet ⟨#[0, 127, 128, 255]⟩ 0).toNat)
    tags := #["quick", "bytes", "packed-layout", "external", "pure", "index", "scalar"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``ByteArray.get!]
    requiredExecutedExternals := #[``ByteArray.get!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.get!]
    requiredExecutedExternalTrace := some #[``ByteArray.get!]
    provenance := firProvenance "Read a zero byte through ByteArray.get!" },
  { id := "byte-array-get-high-bit"
    entry := ``Source.byteArrayGet
    args := #[.bytes #[0, 127, 128, 255], .nat 2]
    argSchemas := #[.bytes, .nat]
    resultSchema := .bits 8
    native := fun _ =>
      .bits 8 (UInt64.ofNat (Source.byteArrayGet ⟨#[0, 127, 128, 255]⟩ 2).toNat)
    tags :=
      #["stress", "bytes", "packed-layout", "external", "pure", "index", "scalar", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``ByteArray.get!]
    requiredExecutedExternals := #[``ByteArray.get!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.get!]
    requiredExecutedExternalTrace := some #[``ByteArray.get!]
    provenance := firProvenance "Read the first high-bit byte through ByteArray.get!" },
  { id := "byte-array-get-max"
    entry := ``Source.byteArrayGet
    args := #[.bytes #[0, 127, 128, 255], .nat 3]
    argSchemas := #[.bytes, .nat]
    resultSchema := .bits 8
    native := fun _ =>
      .bits 8 (UInt64.ofNat (Source.byteArrayGet ⟨#[0, 127, 128, 255]⟩ 3).toNat)
    tags :=
      #["stress", "bytes", "packed-layout", "external", "pure", "index", "scalar", "boundary"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``ByteArray.get!]
    requiredExecutedExternals := #[``ByteArray.get!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.get!]
    requiredExecutedExternalTrace := some #[``ByteArray.get!]
    provenance := firProvenance "Read the maximum byte through ByteArray.get!" },
  { id := "byte-array-get-empty"
    entry := ``Source.byteArrayGet
    args := #[.bytes #[], .nat 0]
    argSchemas := #[.bytes, .nat]
    resultSchema := .bits 8
    native := fun _ =>
      .bits 8 (UInt64.ofNat (Source.byteArrayGet (⟨#[]⟩ : ByteArray) 0).toNat)
    tags :=
      #["stress", "bytes", "packed-layout", "external", "pure", "index", "scalar",
        "boundary", "out-of-bounds", "default"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``ByteArray.get!]
    requiredExecutedExternals := #[``ByteArray.get!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.get!]
    requiredExecutedExternalTrace := some #[``ByteArray.get!]
    provenance := firProvenance
      "Read the default byte at index zero from an empty ByteArray through ByteArray.get!" },
  { id := "byte-array-get-end"
    entry := ``Source.byteArrayGet
    args := #[.bytes #[0, 127, 128, 255], .nat 4]
    argSchemas := #[.bytes, .nat]
    resultSchema := .bits 8
    native := fun _ =>
      .bits 8 (UInt64.ofNat (Source.byteArrayGet ⟨#[0, 127, 128, 255]⟩ 4).toNat)
    tags :=
      #["stress", "bytes", "packed-layout", "external", "pure", "index", "scalar",
        "boundary", "out-of-bounds", "default"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``ByteArray.get!]
    requiredExecutedExternals := #[``ByteArray.get!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.get!]
    requiredExecutedExternalTrace := some #[``ByteArray.get!]
    provenance := firProvenance
      "Read the default byte at the exact end boundary through ByteArray.get!" },
  { id := "byte-array-get-heap-oob"
    entry := ``Source.byteArrayGet
    args := #[.bytes #[0, 127, 128, 255], .nat Source.largeNat]
    argSchemas := #[.bytes, .nat]
    resultSchema := .bits 8
    native := fun _ =>
      .bits 8
        (UInt64.ofNat
          (Source.byteArrayGet ⟨#[0, 127, 128, 255]⟩ Source.largeNat).toNat)
    tags :=
      #["stress", "bytes", "packed-layout", "external", "pure", "index", "scalar",
        "boundary", "out-of-bounds", "default", "heap"]
    requiredLcnfForms := #["fap", "extern", "return"]
    requiredExecutedLcnfForms := #["fap", "extern", "return"]
    requiredExternals := #[``ByteArray.get!]
    requiredExecutedExternals := #[``ByteArray.get!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.get!]
    requiredExecutedExternalTrace := some #[``ByteArray.get!]
    provenance := firProvenance
      "Read the default byte at a heap-natural index through ByteArray.get!" },
  { id := "byte-array-set-unique"
    entry := ``Source.byteArraySetUnique
    args := #[.bytes #[0, 127, 128, 255]]
    argSchemas := #[.bytes]
    resultSchema := .bytes
    native := fun _ => byteArrayDatum
      (Source.byteArraySetUnique ⟨#[0, 127, 128, 255]⟩)
    tags :=
      #["stress", "bytes", "packed-layout", "external", "mutation", "ownership", "unique"]
    requiredLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExecutedLcnfForms := #["lit", "fap", "extern", "return"]
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    provenance := firProvenance
      "Mutate a uniquely owned byte array in place through ByteArray.set!" },
  { id := "byte-array-set-shared"
    entry := ``Source.byteArraySetShared
    args := #[.bytes #[0, 127, 128, 255]]
    argSchemas := #[.bytes]
    resultSchema := .ctor "Prod.mk" 0 #[.bytes, .bytes]
    native := fun _ => byteArrayPairDatum
      (Source.byteArraySetShared ⟨#[0, 127, 128, 255]⟩)
    tags :=
      #["stress", "bytes", "packed-layout", "external", "mutation", "ownership", "shared",
        "copy-on-write"]
    requiredLcnfForms := #["lit", "inc", "fap", "extern", "ctor", "return"]
    requiredExecutedLcnfForms := #["lit", "inc", "fap", "extern", "ctor", "return"]
    requiredExternals := #[``ByteArray.set!]
    requiredExecutedExternals := #[``ByteArray.set!]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``ByteArray.set!]
    requiredExecutedExternalTrace := some #[``ByteArray.set!]
    provenance := firProvenance
      "Copy a shared byte array while preserving its original alias through ByteArray.set!" }]

end Fir.Validation.Corpus
