module

public import Fir.Validation.Corpus.Basic

/-! Validation cases for reset and reuse. -/

public section

namespace Fir.Validation.Corpus

private def stringNatListPairDatum (value : String × List Nat) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[.string value.1, .seq (value.2.toArray.map .nat)]

private def expandResetReuseMixedTupleSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[
    .string,
    .ctor "Prod.mk" 0 #[
      .seq .nat,
      .ctor "Prod.mk" 0 #[
        .boxed .usize,
        .ctor "Prod.mk" 0 #[
          .boxed .usize,
          .ctor "Prod.mk" 0 #[.boxed (.bits 32), .boxed (.bits 32)]]]]]

private def expandResetReuseMixedTupleDatum
    (value : String × List Nat × USize × USize × UInt32 × UInt32) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[
    .string value.1,
    .ctor "Prod.mk" 0 #[
      .seq (value.2.1.toArray.map .nat),
      .ctor "Prod.mk" 0 #[
        .usize (UInt64.ofNat value.2.2.1.toNat),
        .ctor "Prod.mk" 0 #[
          .usize (UInt64.ofNat value.2.2.2.1.toNat),
          .ctor "Prod.mk" 0 #[
            .bits 32 (UInt64.ofNat value.2.2.2.2.1.toNat),
            .bits 32 (UInt64.ofNat value.2.2.2.2.2.toNat)]]]]]

def expandResetReuseCases : Array Case := #[
  { id := "expand-reset-reuse-obj-exclusive"
    entry := ``Source.expandResetReuseObjExclusive
    dependencies :=
      #[``Source.mkExpandResetReuseObjPair,
        ``Source.bumpExpandResetReuseList,
        ``Source.updateExpandResetReuseObjPair]
    args := #[.string "kept:42", .seq #[.nat 10, .nat 20]]
    argSchemas := #[.string, .seq .nat]
    resultSchema := .ctor "Prod.mk" 0 #[.string, .seq .nat]
    native := fun _ => stringNatListPairDatum
      (Source.expandResetReuseObjExclusive "kept:42" [10, 20])
    tags :=
      #["stress", "ownership", "reuse", "expand-reset-reuse", "omit-self-oset",
        "unique", "object", "string", "mutation"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "fap", "isShared", "join", "jump", "lit",
        "oproj", "oset", "return"]
    provenance := firProvenance
      "ExpandResetReuse exclusive object pair omitting self-oset on unchanged slot 0" },
  { id := "expand-reset-reuse-obj-shared"
    entry := ``Source.expandResetReuseObjShared
    dependencies :=
      #[``Source.mkExpandResetReuseObjPair,
        ``Source.bumpExpandResetReuseList,
        ``Source.updateExpandResetReuseObjPair]
    args := #[.string "kept:42", .seq #[.nat 10, .nat 20]]
    argSchemas := #[.string, .seq .nat]
    resultSchema := .ctor "Prod.mk" 0
      #[.ctor "Prod.mk" 0 #[.string, .seq .nat],
        .ctor "Prod.mk" 0 #[.string, .seq .nat]]
    native := fun _ =>
      let res := Source.expandResetReuseObjShared "kept:42" [10, 20]
      .ctor "Prod.mk" 0 #[stringNatListPairDatum res.1, stringNatListPairDatum res.2]
    tags :=
      #["stress", "ownership", "reuse", "expand-reset-reuse", "omit-self-oset",
        "shared", "copy-on-write", "object", "string", "mutation"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "oset", "return"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "fap", "inc", "isShared", "join",
        "jump", "lit", "oproj", "return"]
    provenance := firProvenance
      "ExpandResetReuse shared object pair preserving original while allocating updated copy" },
  { id := "expand-reset-reuse-mixed-exclusive"
    entry := ``Source.expandResetReuseMixedExclusive
    dependencies :=
      #[``Source.mkExpandResetReuseMixed,
        ``Source.updateExpandResetReuseMixed]
    args :=
      #[.string "objA:2147483649", .seq #[.nat 7, .nat 8], .nat 99,
        .usize 0x80000001, .usize 0x70000000, .usize 0x0fffffff,
        .bits 32 0xdeadbeef, .bits 32 0xfffffffe, .bits 32 5]
    argSchemas :=
      #[.string, .seq .nat, .nat, .usize, .usize, .usize,
        .bits 32, .bits 32, .bits 32]
    resultSchema := expandResetReuseMixedTupleSchema
    native := fun _ => expandResetReuseMixedTupleDatum
      (Source.expandResetReuseMixedExclusive "objA:2147483649" [7, 8] 99
        0x80000001 0x70000000 0x0fffffff 0xdeadbeef 0xfffffffe 5)
    tags :=
      #["stress", "ownership", "reuse", "expand-reset-reuse", "omit-self-oset",
        "unique", "mixed-layout", "object", "usize", "scalar", "uint32",
        "string", "mutation"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "oproj", "oset", "return", "sproj", "sset", "uproj", "uset"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "extern", "fap", "isShared", "join", "jump",
        "oproj", "oset", "return", "sproj", "sset", "uproj", "uset"]
    requiredExternals := #[``USize.add, ``UInt32.add]
    requiredExecutedExternals := #[``USize.add, ``UInt32.add]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``USize.add, ``UInt32.add]
    requiredExecutedExternalTrace := some #[``USize.add, ``UInt32.add]
    provenance := firProvenance
      "ExpandResetReuse exclusive mixed update omitting self-oset and preserving unchanged USize/UInt32 lanes" },
  { id := "expand-reset-reuse-mixed-shared"
    entry := ``Source.expandResetReuseMixedShared
    dependencies :=
      #[``Source.mkExpandResetReuseMixed,
        ``Source.updateExpandResetReuseMixed]
    args :=
      #[.string "objA:2147483649", .seq #[.nat 7, .nat 8], .nat 99,
        .usize 0x80000001, .usize 0x70000000, .usize 0x0fffffff,
        .bits 32 0xdeadbeef, .bits 32 0xfffffffe, .bits 32 5]
    argSchemas :=
      #[.string, .seq .nat, .nat, .usize, .usize, .usize,
        .bits 32, .bits 32, .bits 32]
    resultSchema := .ctor "Prod.mk" 0
      #[expandResetReuseMixedTupleSchema, expandResetReuseMixedTupleSchema]
    native := fun _ =>
      let res := Source.expandResetReuseMixedShared
        "objA:2147483649" [7, 8] 99
        0x80000001 0x70000000 0x0fffffff 0xdeadbeef 0xfffffffe 5
      .ctor "Prod.mk" 0
        #[expandResetReuseMixedTupleDatum res.1, expandResetReuseMixedTupleDatum res.2]
    tags :=
      #["stress", "ownership", "reuse", "expand-reset-reuse", "omit-self-oset",
        "shared", "copy-on-write", "mixed-layout", "object", "usize", "scalar",
        "uint32", "string", "mutation"]
    requiredLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "oproj", "oset", "return", "sproj", "sset", "uproj", "uset"]
    requiredExecutedLcnfForms :=
      #["cases", "ctor", "dec", "extern", "fap", "inc", "isShared", "join",
        "jump", "oproj", "return", "sproj", "sset", "uproj", "uset"]
    requiredExternals := #[``USize.add, ``UInt32.add]
    requiredExecutedExternals := #[``USize.add, ``UInt32.add]
    requiredExecutedExternalCounts :=
      exactlyOnceExternalCounts #[``USize.add, ``UInt32.add]
    requiredExecutedExternalTrace := some #[``USize.add, ``UInt32.add]
    provenance := firProvenance
      "ExpandResetReuse shared mixed update preserving original object, USize, and UInt32 lanes" }
]

end Fir.Validation.Corpus
