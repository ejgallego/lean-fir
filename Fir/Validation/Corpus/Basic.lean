module

public import Fir.Validation.Corpus.Source
meta import Fir.Validation.Corpus.Source

/-! Shared case descriptions, codecs and expected traces of the validation corpus. -/

public section

namespace Fir.Validation.Corpus

/-- The generic `Array.get!` external trace changed in Lean 4.34. Authenticate
both the release name and compiler commit before selecting its exact audit
obligation; an unreviewed toolchain must fail the corpus build. -/
private def uint8ArrayGetExternalTrace?
    (toolchain githash : String) : Option (Array Lean.Name) :=
  if toolchain == "leanprover/lean4:4.33.0" &&
      githash == "d8b18978322de05a8f3dba51ef03cf5461676c17" then
    some #[``instInhabitedUInt8, ``Array.get!Internal]
  else if toolchain == "leanprover/lean4:4.34.0-rc2" &&
      githash == "6a10ac8c22beadecabdbb0919c2b50214762f91d" then
    some #[``Array.get!Internal]
  else if toolchain == "leanprover/lean4:4.34.1" &&
      githash == "5045d0056413266e57c625dcd7c365b10e377c52" then
    some #[``Array.get!Internal]
  else if toolchain == "leanprover/lean4:4.35.0" &&
      githash == "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" then
    some #[``Array.get!Internal]
  else if toolchain == "leanprover/lean4:v4.37.0-rc1" &&
      githash == "0b77e12952ad39077d80d8bd6b66d601f225c321" then
    some #[``Array.get!Internal]
  else if toolchain == "leanprover/lean4:v4.37.0-rc2" &&
      githash == "97c12b4b3a30da846df0acb6ea9bedffa21428ea" then
    some #[``Array.get!Internal]
  else if toolchain == "leanprover/lean4:v4.37.0" &&
      githash == "8ace68f13a4e75a6379035dc8cb6366221ca8c1d" then
    some #[``Array.get!Internal]
  else if toolchain == "leanprover/lean4:v4.37.1" &&
      githash == "6be762c4573d467cf3159beda61a8e74cc269a36" then
    some #[``Array.get!Internal]
  else
    none

#guard (uint8ArrayGetExternalTrace? Lean.toolchain Lean.githash).isSome

#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:v4.37.0-rc1" "0b77e12952ad39077d80d8bd6b66d601f225c321" ==
    some #[``Array.get!Internal]
#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:v4.37.0-rc2" "97c12b4b3a30da846df0acb6ea9bedffa21428ea" ==
    some #[``Array.get!Internal]
#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:v4.37.0" "8ace68f13a4e75a6379035dc8cb6366221ca8c1d" ==
    some #[``Array.get!Internal]
#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:v4.37.1" "6be762c4573d467cf3159beda61a8e74cc269a36" ==
    some #[``Array.get!Internal]
#guard (uint8ArrayGetExternalTrace?
  "leanprover/lean4:v4.37.1" "97c12b4b3a30da846df0acb6ea9bedffa21428ea").isNone
#guard (uint8ArrayGetExternalTrace?
  "leanprover/lean4:v4.37.0-rc2" "0b77e12952ad39077d80d8bd6b66d601f225c321").isNone
#guard (uint8ArrayGetExternalTrace?
  "leanprover/lean4:v4.37.0-rc1" "eb6cafb7290e8bd5f2937522d8d804f58f02bafc").isNone

-- Final-release capture measured Array.get!Internal; execution trace is
-- independently enforced by the complete corpus expectations below.
#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.35.0" "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" == some #[``Array.get!Internal]
#guard (uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.35.0" "5045d0056413266e57c625dcd7c365b10e377c52").isNone
#guard (uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.34.1" "eb6cafb7290e8bd5f2937522d8d804f58f02bafc").isNone

def uint8ArrayGetExternalTrace : Array Lean.Name :=
  (uint8ArrayGetExternalTrace? Lean.toolchain Lean.githash).getD #[]

#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.33.0" "d8b18978322de05a8f3dba51ef03cf5461676c17" ==
    some #[``instInhabitedUInt8, ``Array.get!Internal]
#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.34.0-rc2" "6a10ac8c22beadecabdbb0919c2b50214762f91d" ==
    some #[``Array.get!Internal]
#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.34.1" "5045d0056413266e57c625dcd7c365b10e377c52" ==
    some #[``Array.get!Internal]
#guard (uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.35.0" "unreviewed").isNone
#guard (uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.33.0" "6a10ac8c22beadecabdbb0919c2b50214762f91d").isNone
#guard (uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.34.0-rc2" "d8b18978322de05a8f3dba51ef03cf5461676c17").isNone
#guard (uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.34.1" "6a10ac8c22beadecabdbb0919c2b50214762f91d").isNone
#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.34.0-rc2" "6a10ac8c22beadecabdbb0919c2b50214762f91d" !=
    some #[``instInhabitedUInt8, ``Array.get!Internal]
#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.34.1" "5045d0056413266e57c625dcd7c365b10e377c52" !=
    some #[``instInhabitedUInt8, ``Array.get!Internal]
#guard uint8ArrayGetExternalTrace?
  "leanprover/lean4:4.34.0-rc2" "6a10ac8c22beadecabdbb0919c2b50214762f91d" !=
    some #[``Array.get!Internal, ``Array.get!Internal]

/-- Stable provenance for a fixture, suitable for carrying into backend reports. -/
structure Provenance where
  suite : String
  path : String
  revision : String := ""
  note : String := ""
  deriving Inhabited, BEq, Repr, Lean.ToJson, Lean.FromJson

def firProvenance (note : String) : Provenance := {
  suite := "fir"
  path := "Fir/Validation/Corpus.lean"
  note }

def leanCompileProvenance (path note : String) : Provenance := {
  suite := "lean-tests-compile"
  path
  revision := "b4812ae53eea93439ad5dce5a5c26591c31cb697"
  note }

/-- Select and decode one runtime external as a backend-neutral semantic effect. -/
structure EffectProjection where
  external : Lean.Name
  operation : String
  argSchemas : Array ValidationSchema := #[]
  resultSchema : Option ValidationSchema := none
  deriving Inhabited, BEq, Repr

/-- Closure-free form of `EffectProjection` carried by the corpus manifest. -/
structure EffectProjectionDescriptor where
  external : String
  operation : String
  argSchemas : Array ValidationSchema
  resultSchema : Option ValidationSchema
  deriving Inhabited, BEq, Repr, Lean.ToJson, Lean.FromJson

def EffectProjection.descriptor (projection : EffectProjection) : EffectProjectionDescriptor := {
  external := toString projection.external
  operation := projection.operation
  argSchemas := projection.argSchemas
  resultSchema := projection.resultSchema }

/-- Minimum dynamic multiplicity required for one final-impure instruction form. -/
structure ExecutedFormCountRequirement where
  form : String
  minimum : Nat
  maximum : Option Nat := none
  deriving Inhabited, BEq, Repr, Lean.ToJson, Lean.FromJson

/-- Minimum dynamic dispatch count required for one imported external. -/
structure ExecutedExternalCountRequirement where
  external : Lean.Name
  minimum : Nat
  maximum : Option Nat := none
  deriving Inhabited, BEq, Repr

/-- Closure-free external-count obligation retained in the corpus manifest. -/
structure ExecutedExternalCountRequirementDescriptor where
  external : String
  minimum : Nat
  maximum : Option Nat
  deriving Inhabited, BEq, Repr, Lean.ToJson, Lean.FromJson

def ExecutedExternalCountRequirement.descriptor
    (requirement : ExecutedExternalCountRequirement) :
    ExecutedExternalCountRequirementDescriptor := {
  external := toString requirement.external
  minimum := requirement.minimum
  maximum := requirement.maximum }

def exactlyOnceExternalCounts
    (externals : Array Lean.Name) : Array ExecutedExternalCountRequirement :=
  externals.map fun external => { external, minimum := 1, maximum := some 1 }

/-- A source case and the backend-neutral metadata needed to run it. -/
structure Case where
  id : String
  entry : Lean.Name
  /-- Source helpers that must be compiled with the entry instead of treated as imported externs. -/
  dependencies : Array Lean.Name := #[]
  args : Array ValidationDatum := #[]
  argSchemas : Array ValidationSchema := #[]
  /-- Runner-supplied argument identities, before the source entry consumes them. -/
  argumentAliases : Array ArgumentAlias := #[]
  /-- Runner-supplied identities between nested constructor or sequence children. -/
  nestedArgumentAliases : Array NestedArgumentAlias := #[]
  resultSchema : ValidationSchema
  native : Unit → ValidationDatum
  /-- Reset native observation state immediately before running the source case. -/
  nativeBefore : IO Unit := pure ()
  /-- Drain semantic effects after, and data-dependent on, the native execution. -/
  nativeEffects : ValidationDatum → IO (Array EffectEvent) := fun _ => pure #[]
  tags : Array String := #[]
  fuel : Nat := 10000
  requiredLcnfForms : Array String := #[]
  /-- Forms that this fixture must actually step through, not merely retain in the artifact. -/
  requiredExecutedLcnfForms : Array String
  /-- Minimum dynamic counts for forms whose multiplicity is semantically significant. -/
  requiredExecutedLcnfFormCounts : Array ExecutedFormCountRequirement := #[]
  /-- Exact ordered final-impure form sequence, when this fixture pins one. -/
  requiredExecutedLcnfFormTrace : Option (Array String) := none
  /-- Source-generated administrative interpreter transitions this fixture must execute. -/
  requiredAdministrativeStepKinds : Array String := #[]
  /-- Imported declarations that must remain in the compiled dependency closure. -/
  requiredExternals : Array Lean.Name := #[]
  /-- Imported declarations that this fixture must actually call. -/
  requiredExecutedExternals : Array Lean.Name := #[]
  /-- Minimum dynamic dispatch counts for externals whose multiplicity is significant. -/
  requiredExecutedExternalCounts : Array ExecutedExternalCountRequirement := #[]
  /-- Exact ordered external dispatch sequence, when this fixture pins one. -/
  requiredExecutedExternalTrace : Option (Array Lean.Name) := none
  /-- External events promoted from backend telemetry into the semantic observation. -/
  effectProjections : Array EffectProjection := #[]
  provenance : Provenance := firProvenance "FIR validation fixture"

/-- Closure-free case metadata consumed by runners and future backend adapters. -/
structure CaseDescriptor where
  version : Nat := protocolVersion
  id : String
  entry : String
  dependencies : Array String
  args : Array ValidationDatum
  argSchemas : Array ValidationSchema
  argumentAliases : Array ArgumentAlias
  nestedArgumentAliases : Array NestedArgumentAlias
  resultSchema : ValidationSchema
  tags : Array String
  fuel : Nat
  requiredLcnfForms : Array String
  requiredExecutedLcnfForms : Array String
  requiredExecutedLcnfFormCounts : Array ExecutedFormCountRequirement
  requiredExecutedLcnfFormTrace : Option (Array String)
  requiredAdministrativeStepKinds : Array String
  requiredExternals : Array String
  requiredExecutedExternals : Array String
  requiredExecutedExternalCounts : Array ExecutedExternalCountRequirementDescriptor
  requiredExecutedExternalTrace : Option (Array String)
  effectProjections : Array EffectProjectionDescriptor
  provenance : Provenance
  deriving Inhabited, BEq, Repr, Lean.ToJson, Lean.FromJson

def Case.descriptor (validationCase : Case) : CaseDescriptor := {
  id := validationCase.id
  entry := toString validationCase.entry
  dependencies := validationCase.dependencies.map toString
  args := validationCase.args
  argSchemas := validationCase.argSchemas
  argumentAliases := validationCase.argumentAliases
  nestedArgumentAliases := validationCase.nestedArgumentAliases
  resultSchema := validationCase.resultSchema
  tags := validationCase.tags
  fuel := validationCase.fuel
  requiredLcnfForms := validationCase.requiredLcnfForms
  requiredExecutedLcnfForms := validationCase.requiredExecutedLcnfForms
  requiredExecutedLcnfFormCounts := validationCase.requiredExecutedLcnfFormCounts
  requiredExecutedLcnfFormTrace := validationCase.requiredExecutedLcnfFormTrace
  requiredAdministrativeStepKinds :=
    validationCase.requiredAdministrativeStepKinds
  requiredExternals := validationCase.requiredExternals.map toString
  requiredExecutedExternals := validationCase.requiredExecutedExternals.map toString
  requiredExecutedExternalCounts :=
    validationCase.requiredExecutedExternalCounts.map
      ExecutedExternalCountRequirement.descriptor
  requiredExecutedExternalTrace :=
    validationCase.requiredExecutedExternalTrace.map fun trace =>
      trace.map toString
  effectProjections := validationCase.effectProjections.map EffectProjection.descriptor
  provenance := validationCase.provenance }

def natListDatum (xs : List Nat) : ValidationDatum :=
  .seq (xs.toArray.map .nat)

def uint8ListDatum (xs : List UInt8) : ValidationDatum :=
  .seq (xs.toArray.map fun value => .bits 8 (UInt64.ofNat value.toNat))

def boolListDatum (xs : List Bool) : ValidationDatum :=
  .seq (xs.toArray.map .bool)

def floatListDatum (xs : List Float) : ValidationDatum :=
  .seq (xs.toArray.map fun value => .bits 64 value.toBits)

def uint8ArrayDatum (xs : Array UInt8) : ValidationDatum :=
  .seq (xs.map fun value => .bits 8 (UInt64.ofNat value.toNat))

def boolArrayDatum (xs : Array Bool) : ValidationDatum :=
  .seq (xs.map .bool)

def floatArrayDatum (xs : Array Float) : ValidationDatum :=
  .seq (xs.map fun value => .bits 64 value.toBits)

def uint8ArrayPairDatum
    (value : Array UInt8 × Array UInt8) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[uint8ArrayDatum value.1, uint8ArrayDatum value.2]

def floatArrayPairDatum
    (value : Array Float × Array Float) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[floatArrayDatum value.1, floatArrayDatum value.2]

def floatListArrayPairDatum
    (value : List Float × Array Float) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[floatListDatum value.1, floatArrayDatum value.2]

def floatArrayListPairDatum
    (value : Array Float × List Float) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[floatArrayDatum value.1, floatListDatum value.2]

def genericContainerFloat : Float :=
  Float.ofBits 0x7ff8123456789abc

def genericArrayReplacementFloat : Float :=
  Float.ofBits 0x8000000000000000

def byteArrayDatum (value : ByteArray) : ValidationDatum :=
  .bytes (value.data.map (UInt8.toNat ·))

private def byteArrayArrayDatum (values : Array ByteArray) : ValidationDatum :=
  .seq (values.map byteArrayDatum)

def byteArrayArrayArrayByteArrayDatum
    (value : Array ByteArray × Array ByteArray × ByteArray) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[byteArrayArrayDatum value.1,
    .ctor "Prod.mk" 0 #[byteArrayArrayDatum value.2.1,
      byteArrayDatum value.2.2]]

def byteArrayPairDatum (value : ByteArray × ByteArray) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[byteArrayDatum value.1, byteArrayDatum value.2]

def byteArrayTripleDatum
    (value : ByteArray × ByteArray × ByteArray) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[byteArrayDatum value.1, byteArrayPairDatum value.2]

def byteArrayNatPairDatum
    (value : ByteArray × Nat) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[byteArrayDatum value.1, .nat value.2]

def byteArrayUInt8PairDatum
    (value : ByteArray × UInt8) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[byteArrayDatum value.1,
    .bits 8 (UInt64.ofNat value.2.toNat)]

def byteArrayByteArrayNatDatum
    (value : ByteArray × ByteArray × Nat) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[byteArrayDatum value.1, byteArrayNatPairDatum value.2]

def byteArrayNatNatDatum
    (value : ByteArray × Nat × Nat) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[byteArrayDatum value.1,
    .ctor "Prod.mk" 0 #[.nat value.2.1, .nat value.2.2]]

private def repeatedCaptureBoxDatum
    (value : Source.RepeatedCaptureBox) : ValidationDatum :=
  .ctor "RepeatedCaptureBox.mk" 0 #[.nat value.value, .string value.marker]

private def repeatedCaptureBoxNatPairDatum
    (value : Source.RepeatedCaptureBox × Nat) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[repeatedCaptureBoxDatum value.1, .nat value.2]

def repeatedCaptureBoxTripleDatum
    (value : Source.RepeatedCaptureBox × Source.RepeatedCaptureBox × Nat) :
    ValidationDatum :=
  .ctor "Prod.mk" 0 #[repeatedCaptureBoxDatum value.1,
    repeatedCaptureBoxNatPairDatum value.2]

def tailByteOwnerDatum (value : Source.TailByteOwner) : ValidationDatum :=
  .ctor "TailByteOwner.mk" 0 #[byteArrayDatum value.bytes, .string value.marker]

def tailByteOwnerPairDatum
    (value : Source.TailByteOwner × Source.TailByteOwner) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[tailByteOwnerDatum value.1, tailByteOwnerDatum value.2]

private def releaseLeafDatum (value : Source.ReleaseLeaf) : ValidationDatum :=
  .ctor "ReleaseLeaf.mk" 0 #[.nat value.payload, .string value.marker]

private def releaseChildDatum (value : Source.ReleaseChild) : ValidationDatum :=
  .ctor "ReleaseChild.mk" 0 #[releaseLeafDatum value.leaf, .nat value.marker]

private def releaseReplacementDatum
    (value : Source.ReleaseReplacement) : ValidationDatum :=
  .ctor "ReleaseReplacement.mk" 0 #[.nat value.payload, .nat value.marker]

def releaseUniqueResultDatum
    (value : Source.ReleaseReplacement × Source.ReleaseLeaf) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[releaseReplacementDatum value.1, releaseLeafDatum value.2]

def releaseSharedResultDatum
    (value : Source.ReleaseReplacement × Source.ReleaseChild ×
      Source.ReleaseLeaf) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[releaseReplacementDatum value.1,
    .ctor "Prod.mk" 0 #[releaseChildDatum value.2.1, releaseLeafDatum value.2.2]]

private def repeatedReleaseOwnerDatum
    (value : Source.RepeatedReleaseOwner) : ValidationDatum :=
  .ctor "RepeatedReleaseOwner.mk" 0
    #[releaseLeafDatum value.first, releaseLeafDatum value.second, .nat value.marker]

private def repeatedReleaseReplacementDatum
    (value : Source.RepeatedReleaseReplacement) : ValidationDatum :=
  .ctor "RepeatedReleaseReplacement.mk" 0
    #[.nat value.firstPayload, .nat value.secondPayload, .nat value.marker]

def repeatedReleaseUniqueResultDatum
    (value : Source.RepeatedReleaseReplacement × Source.ReleaseLeaf) :
    ValidationDatum :=
  .ctor "Prod.mk" 0
    #[repeatedReleaseReplacementDatum value.1, releaseLeafDatum value.2]

def repeatedReleaseSharedResultDatum
    (value : Source.RepeatedReleaseReplacement × Source.RepeatedReleaseOwner ×
      Source.ReleaseLeaf) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[repeatedReleaseReplacementDatum value.1,
    .ctor "Prod.mk" 0
      #[repeatedReleaseOwnerDatum value.2.1, releaseLeafDatum value.2.2]]

private def growReleaseOwnerDatum
    (value : Source.GrowReleaseOwner) : ValidationDatum :=
  match value with
  | .small seed leaf =>
      .ctor "GrowReleaseOwner.small" 0 #[.nat seed, releaseLeafDatum leaf]
  | .big firstPayload secondPayload thirdPayload =>
      .ctor "GrowReleaseOwner.big" 1
        #[.nat firstPayload, .nat secondPayload, .nat thirdPayload]

def growReleaseUniqueResultDatum
    (value : Source.GrowReleaseOwner × Source.ReleaseLeaf) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[growReleaseOwnerDatum value.1, releaseLeafDatum value.2]

def growReleaseSharedResultDatum
    (value : Source.GrowReleaseOwner × Source.GrowReleaseOwner ×
      Source.ReleaseLeaf) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[growReleaseOwnerDatum value.1,
    .ctor "Prod.mk" 0 #[growReleaseOwnerDatum value.2.1, releaseLeafDatum value.2.2]]

def stringPairDatum (value : String × String) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[.string value.1, .string value.2]

private def cachedHeapOwnerDatum
    (value : Source.CachedHeapOwner) : ValidationDatum :=
  .ctor "CachedHeapOwner.mk" 0 #[.string value.text, .nat value.payload]

def cachedHeapOwnerChildReuseDatum
    (value : Source.CachedHeapOwner × String × Source.CachedHeapOwner) :
    ValidationDatum :=
  .ctor "Prod.mk" 0 #[cachedHeapOwnerDatum value.1,
    .ctor "Prod.mk" 0 #[.string value.2.1, cachedHeapOwnerDatum value.2.2]]

private def cachedSharedStringOwnerDatum
    (value : Source.CachedSharedStringOwner) : ValidationDatum :=
  .ctor "CachedSharedStringOwner.mk" 0
    #[.string value.left, .string value.right, .nat value.payload]

def cachedSharedStringDagReuseDatum
    (value : Source.CachedSharedStringOwner × String × String ×
      Source.CachedSharedStringOwner) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[cachedSharedStringOwnerDatum value.1,
    .ctor "Prod.mk" 0 #[.string value.2.1,
      .ctor "Prod.mk" 0 #[.string value.2.2.1,
        cachedSharedStringOwnerDatum value.2.2.2]]]

def cachedSharedStringDagAcrossEffectDatum
    (value : String × Nat × String × Source.CachedSharedStringOwner) :
    ValidationDatum :=
  .ctor "Prod.mk" 0 #[.string value.1,
    .ctor "Prod.mk" 0 #[.nat value.2.1,
      .ctor "Prod.mk" 0 #[.string value.2.2.1,
        cachedSharedStringOwnerDatum value.2.2.2]]]

def cachedSharedStringDagAcrossCatchDatum
    (value : String × String × Source.CachedSharedStringOwner) :
    ValidationDatum :=
  .ctor "Prod.mk" 0 #[.string value.1,
    .ctor "Prod.mk" 0 #[.string value.2.1,
      cachedSharedStringOwnerDatum value.2.2]]

private def cachedSharedUInt8ArrayOwnerDatum
    (value : Source.CachedSharedUInt8ArrayOwner) : ValidationDatum :=
  .ctor "CachedSharedUInt8ArrayOwner.mk" 0
    #[uint8ArrayDatum value.left, uint8ArrayDatum value.right, .nat value.payload]

def cachedSharedUInt8ArrayDagReuseDatum
    (value : Source.CachedSharedUInt8ArrayOwner × Array UInt8 × Array UInt8 ×
      Source.CachedSharedUInt8ArrayOwner) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[cachedSharedUInt8ArrayOwnerDatum value.1,
    .ctor "Prod.mk" 0 #[uint8ArrayDatum value.2.1,
      .ctor "Prod.mk" 0 #[uint8ArrayDatum value.2.2.1,
        cachedSharedUInt8ArrayOwnerDatum value.2.2.2]]]

def natPairDatum (value : Nat × Nat) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[.nat value.1, .nat value.2]

def natTripleDatum (value : Nat × Nat × Nat) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[.nat value.1, natPairDatum value.2]

private def float32Datum (value : Float32) : ValidationDatum :=
  .bits 32 (UInt64.ofNat value.toBits.toNat)

def float64Datum (value : Float) : ValidationDatum :=
  .bits 64 value.toBits

def intPairDatum (value : Int × Int) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[.int value.1, .int value.2]

def bmpPrivateUseString : String :=
  String.ofList [Char.ofNat 0xe000]

def supplementaryPlaneString : String :=
  String.ofList [Char.ofNat 0x10000]

def byteArrayPairPairDatum
    (value : (ByteArray × ByteArray) × (ByteArray × ByteArray)) : ValidationDatum :=
  .ctor "Prod.mk" 0 #[byteArrayPairDatum value.1, byteArrayPairDatum value.2]

def mixedLayoutText : String :=
  "FIR\nα🙂"

def mixedLayoutBytes : ByteArray :=
  ⟨#[0, 127, 128, 255]⟩

def mixedClosureSingle : Float32 :=
  Float32.ofBits 0x7fc12345

def mixedClosureDouble : Float :=
  Float.ofBits 0x8000000000000000

def mixedClosureBaseArgs : Array ValidationDatum :=
  #[.nat Source.largeNat, .string mixedLayoutText, byteArrayDatum mixedLayoutBytes,
    .usize (UInt64.ofNat Source.maxUSize.toNat), .bits 32 0xdeadbeef,
    float32Datum mixedClosureSingle, float64Datum mixedClosureDouble]

def mixedClosureBaseArgSchemas : Array ValidationSchema :=
  #[.nat, .string, .bytes, .usize, .bits 32, .float32, .float64]

def mixedClosureOnceArgs : Array ValidationDatum :=
  mixedClosureBaseArgs.push (.nat 99)

def mixedClosureOnceArgSchemas : Array ValidationSchema :=
  mixedClosureBaseArgSchemas.push .nat

def mixedClosureTwiceArgs : Array ValidationDatum :=
  mixedClosureBaseArgs
    |>.push (.nat 17)
    |>.push (.nat 340282366920938463463374607431768211473)

def mixedClosureTwiceArgSchemas : Array ValidationSchema :=
  mixedClosureBaseArgSchemas.push .nat |>.push .nat

def mixedClosureThriceArgs : Array ValidationDatum :=
  mixedClosureBaseArgs
    |>.push (.nat 17)
    |>.push (.nat 340282366920938463463374607431768211473)
    |>.push (.nat 99)

def mixedClosureThriceArgSchemas : Array ValidationSchema :=
  mixedClosureBaseArgSchemas.push .nat |>.push .nat |>.push .nat

def mixedLayoutArgs : Array ValidationDatum :=
  #[.nat Source.largeNat, .string mixedLayoutText, byteArrayDatum mixedLayoutBytes,
    .usize (UInt64.ofNat Source.maxUSize.toNat),
    .bits 32 (UInt64.ofNat Source.maxUInt32.toNat)]

def mixedLayoutArgSchemas : Array ValidationSchema :=
  #[.nat, .string, .bytes, .usize, .bits 32]

def multiUSizeArgs : Array ValidationDatum :=
  #[.nat Source.largeNat, .string mixedLayoutText, .usize 17,
    .usize (UInt64.ofNat Source.maxUSize.toNat),
    .bits 32 (UInt64.ofNat Source.maxUInt32.toNat), .usize 42]

def multiUSizeArgSchemas : Array ValidationSchema :=
  #[.nat, .string, .usize, .usize, .bits 32, .usize]

def multiUSizeSharedArgs (selectUpdated : Bool) : Array ValidationDatum :=
  multiUSizeArgs.push (.bool selectUpdated)

def multiUSizeSharedArgSchemas : Array ValidationSchema :=
  multiUSizeArgSchemas.push .bool

def mixedUpdateForms : Array String :=
  #["cases", "ctor", "dec", "fap", "inc", "isShared", "join", "jump", "oproj",
    "return", "sproj", "sset", "uproj", "uset"]

def mixedUniqueUpdateExecutedForms : Array String :=
  #["cases", "ctor", "dec", "fap", "isShared", "join", "jump", "oproj", "return",
    "sproj", "sset", "uproj", "uset"]

private def multiScalarBaseArgs : Array ValidationDatum :=
  #[.nat Source.largeNat, .usize (UInt64.ofNat Source.maxUSize.toNat),
    .bits 8 17, .bits 16 4660, .bits 32 (UInt64.ofNat Source.maxUInt32.toNat),
    .bits 64 Source.maxUInt64]

private def multiScalarBaseArgSchemas : Array ValidationSchema :=
  #[.nat, .usize, .bits 8, .bits 16, .bits 32, .bits 64]

def multiScalarByteArgs : Array ValidationDatum :=
  multiScalarBaseArgs.push (.bits 8 255)

def multiScalarByteArgSchemas : Array ValidationSchema :=
  multiScalarBaseArgSchemas.push (.bits 8)

def multiScalarHalfArgs : Array ValidationDatum :=
  multiScalarBaseArgs.push (.bits 16 65535)

def multiScalarHalfArgSchemas : Array ValidationSchema :=
  multiScalarBaseArgSchemas.push (.bits 16)

def multiScalarWideArgs : Array ValidationDatum :=
  multiScalarBaseArgs.push (.bits 64 42)

def multiScalarWideArgSchemas : Array ValidationSchema :=
  multiScalarBaseArgSchemas.push (.bits 64)

def multiScalarSharedArgs (selectUpdated : Bool) : Array ValidationDatum :=
  multiScalarBaseArgs |>.push (.bits 32 42) |>.push (.bool selectUpdated)

def multiScalarSharedArgSchemas : Array ValidationSchema :=
  multiScalarBaseArgSchemas |>.push (.bits 32) |>.push .bool

def multiObjectReplacementNat : Nat :=
  18446744073709551617

def multiObjectReplacementText : String :=
  "replacement\nβ🚀"

def multiObjectReplacementBytes : ByteArray :=
  ⟨#[255, 128, 1, 0, 127]⟩

private def multiObjectBaseArgs : Array ValidationDatum :=
  mixedLayoutArgs

private def multiObjectBaseArgSchemas : Array ValidationSchema :=
  mixedLayoutArgSchemas

def multiObjectFirstArgs : Array ValidationDatum :=
  multiObjectBaseArgs.push (.nat multiObjectReplacementNat)

def multiObjectFirstArgSchemas : Array ValidationSchema :=
  multiObjectBaseArgSchemas.push .nat

def multiObjectMiddleArgs : Array ValidationDatum :=
  multiObjectBaseArgs.push (.string multiObjectReplacementText)

def multiObjectMiddleArgSchemas : Array ValidationSchema :=
  multiObjectBaseArgSchemas.push .string

def multiObjectLastArgs : Array ValidationDatum :=
  multiObjectBaseArgs.push (byteArrayDatum multiObjectReplacementBytes)

def multiObjectLastArgSchemas : Array ValidationSchema :=
  multiObjectBaseArgSchemas.push .bytes

def multiObjectSharedArgs (selectUpdated : Bool) : Array ValidationDatum :=
  multiObjectFirstArgs.push (.bool selectUpdated)

def multiObjectSharedArgSchemas : Array ValidationSchema :=
  multiObjectFirstArgSchemas.push .bool

def objectUpdateForms : Array String :=
  mixedUpdateForms.push "oset"

def objectUniqueUpdateExecutedForms : Array String :=
  mixedUniqueUpdateExecutedForms.push "oset"

def aliasedByteArrayArgs : Array ValidationDatum :=
  #[byteArrayDatum mixedLayoutBytes, .usize (UInt64.ofNat Source.maxUSize.toNat),
    .bits 32 (UInt64.ofNat Source.maxUInt32.toNat),
    byteArrayDatum multiObjectReplacementBytes]

def aliasedByteArrayArgSchemas : Array ValidationSchema :=
  #[.bytes, .usize, .bits 32, .bytes]

def aliasedByteArraySelfArgs : Array ValidationDatum :=
  #[byteArrayDatum mixedLayoutBytes, .usize (UInt64.ofNat Source.maxUSize.toNat),
    .bits 32 (UInt64.ofNat Source.maxUInt32.toNat)]

def aliasedByteArraySelfArgSchemas : Array ValidationSchema :=
  #[.bytes, .usize, .bits 32]

def byteArrayObjectSwapArgs : Array ValidationDatum :=
  #[byteArrayDatum mixedLayoutBytes, byteArrayDatum multiObjectReplacementBytes,
    .usize (UInt64.ofNat Source.maxUSize.toNat),
    .bits 32 (UInt64.ofNat Source.maxUInt32.toNat)]

def byteArrayObjectSwapArgSchemas : Array ValidationSchema :=
  #[.bytes, .bytes, .usize, .bits 32]

def byteArrayPairSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[.bytes, .bytes]

def byteArrayUInt8PairSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[.bytes, .boxed (.bits 8)]

def aliasedByteArrayLayoutSchema : ValidationSchema :=
  .ctor "NestedAliasedByteArrays.mk" 0 #[.bytes, .bytes]

def mixedLayoutAliasedByteArraySchema : ValidationSchema :=
  .ctor "MixedLayoutAliasedByteArrays.mk" 0
    #[.bytes, .bytes, .usize, .bits 32]

def mixedLayoutAliasedByteArrayDatum
    (value : Source.MixedLayoutAliasedByteArrays) : ValidationDatum :=
  .ctor "MixedLayoutAliasedByteArrays.mk" 0 #[
    byteArrayDatum value.first,
    byteArrayDatum value.second,
    .usize (UInt64.ofNat value.cursor.toNat),
    .bits 32 (UInt64.ofNat value.marker.toNat)]

def byteArrayTripleSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[.bytes, byteArrayPairSchema]

def byteArrayByteArrayNatSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[.bytes, .ctor "Prod.mk" 0 #[.bytes, .nat]]

def byteArrayNatNatSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[.bytes, .ctor "Prod.mk" 0 #[.nat, .nat]]

private def repeatedCaptureBoxSchema : ValidationSchema :=
  .ctor "RepeatedCaptureBox.mk" 0 #[.nat, .string]

def repeatedCaptureBoxTripleSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[repeatedCaptureBoxSchema,
    .ctor "Prod.mk" 0 #[repeatedCaptureBoxSchema, .nat]]

private def cachedHeapOwnerSchema : ValidationSchema :=
  .ctor "CachedHeapOwner.mk" 0 #[.string, .nat]

def cachedHeapOwnerChildReuseSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[cachedHeapOwnerSchema,
    .ctor "Prod.mk" 0 #[.string, cachedHeapOwnerSchema]]

private def cachedSharedStringOwnerSchema : ValidationSchema :=
  .ctor "CachedSharedStringOwner.mk" 0 #[.string, .string, .nat]

def cachedSharedStringDagReuseSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[cachedSharedStringOwnerSchema,
    .ctor "Prod.mk" 0 #[.string,
      .ctor "Prod.mk" 0 #[.string, cachedSharedStringOwnerSchema]]]

def cachedSharedStringDagAcrossEffectSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[.string,
    .ctor "Prod.mk" 0 #[.nat,
      .ctor "Prod.mk" 0 #[.string, cachedSharedStringOwnerSchema]]]

def cachedSharedStringDagAcrossCatchSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[.string,
    .ctor "Prod.mk" 0 #[.string, cachedSharedStringOwnerSchema]]

private def cachedSharedUInt8ArrayOwnerSchema : ValidationSchema :=
  .ctor "CachedSharedUInt8ArrayOwner.mk" 0
    #[.array (.boxed (.bits 8)), .array (.boxed (.bits 8)), .nat]

def cachedSharedUInt8ArrayDagReuseSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[cachedSharedUInt8ArrayOwnerSchema,
    .ctor "Prod.mk" 0 #[.array (.boxed (.bits 8)),
      .ctor "Prod.mk" 0
        #[.array (.boxed (.bits 8)), cachedSharedUInt8ArrayOwnerSchema]]]

def tailByteOwnerSchema : ValidationSchema :=
  .ctor "TailByteOwner.mk" 0 #[.bytes, .string]

def tailByteOwnerPairSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[tailByteOwnerSchema, tailByteOwnerSchema]

private def releaseLeafSchema : ValidationSchema :=
  .ctor "ReleaseLeaf.mk" 0 #[.nat, .string]

private def releaseChildSchema : ValidationSchema :=
  .ctor "ReleaseChild.mk" 0 #[releaseLeafSchema, .nat]

private def releaseReplacementSchema : ValidationSchema :=
  .ctor "ReleaseReplacement.mk" 0 #[.nat, .nat]

def releaseUniqueResultSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[releaseReplacementSchema, releaseLeafSchema]

def releaseSharedResultSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[releaseReplacementSchema,
    .ctor "Prod.mk" 0 #[releaseChildSchema, releaseLeafSchema]]

private def repeatedReleaseOwnerSchema : ValidationSchema :=
  .ctor "RepeatedReleaseOwner.mk" 0
    #[releaseLeafSchema, releaseLeafSchema, .nat]

private def repeatedReleaseReplacementSchema : ValidationSchema :=
  .ctor "RepeatedReleaseReplacement.mk" 0 #[.nat, .nat, .nat]

def repeatedReleaseUniqueResultSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[repeatedReleaseReplacementSchema, releaseLeafSchema]

def repeatedReleaseSharedResultSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[repeatedReleaseReplacementSchema,
    .ctor "Prod.mk" 0 #[repeatedReleaseOwnerSchema, releaseLeafSchema]]

private def growReleaseSmallSchema : ValidationSchema :=
  .ctor "GrowReleaseOwner.small" 0 #[.nat, releaseLeafSchema]

private def growReleaseBigSchema : ValidationSchema :=
  .ctor "GrowReleaseOwner.big" 1 #[.nat, .nat, .nat]

def growReleaseUniqueResultSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[growReleaseBigSchema, releaseLeafSchema]

def growReleaseSharedResultSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[growReleaseBigSchema,
    .ctor "Prod.mk" 0 #[growReleaseSmallSchema, releaseLeafSchema]]

def byteArrayPairPairSchema : ValidationSchema :=
  .ctor "Prod.mk" 0 #[byteArrayPairSchema, byteArrayPairSchema]

def aliasedChildCopyOnWriteForms : Array String :=
  objectUpdateForms ++ #["extern", "lit"]

partial def assocDatum : Source.Assoc → ValidationDatum
  | .atom value => .ctor "Assoc.atom" 0 #[.nat value]
  | .node left right => .ctor "Assoc.node" 1 #[assocDatum left, assocDatum right]

partial def assocSchema : Source.Assoc → ValidationSchema
  | .atom _ => .ctor "Assoc.atom" 0 #[.nat]
  | .node left right => .ctor "Assoc.node" 1 #[assocSchema left, assocSchema right]

def growSwitchDatum : Source.GrowSwitch → ValidationDatum
  | .left value => .ctor "GrowSwitch.left" 0 #[.nat value]
  | .right value => .ctor "GrowSwitch.right" 1 #[.nat value]
  | .big first second => .ctor "GrowSwitch.big" 2 #[.nat first, .nat second]

def growSwitchPairDatum (value : Source.GrowSwitch × Source.GrowSwitch) :
    ValidationDatum :=
  .ctor "Prod.mk" 0 #[growSwitchDatum value.1, growSwitchDatum value.2]

def assocInput : Source.Assoc :=
  .node (.node (.atom 1) (.atom 2)) (.node (.atom 3) (.atom 4))

def assocExpected : Source.Assoc :=
  .node (.atom 1) (.node (.atom 2) (.node (.atom 3) (.atom 4)))

def branchFormTrace : Array String :=
  #["cases", "lit", "return"]

def capturedBoolPartialFormTrace : Array String :=
  #["box", "pap", "fap", "fvar", "unbox", "fap", "fap", "cases", "lit",
    "return", "return", "dec", "return", "return", "return"]

def capturedBoolPartialFormCounts : Array ExecutedFormCountRequirement :=
  #[{ form := "box", minimum := 1, maximum := some 1 },
    { form := "cases", minimum := 1, maximum := some 1 },
    { form := "dec", minimum := 1, maximum := some 1 },
    { form := "fap", minimum := 3, maximum := some 3 },
    { form := "fvar", minimum := 1, maximum := some 1 },
    { form := "lit", minimum := 1, maximum := some 1 },
    { form := "pap", minimum := 1, maximum := some 1 },
    { form := "return", minimum := 5, maximum := some 5 },
    { form := "unbox", minimum := 1, maximum := some 1 }]

def capturedBoolPartialAdministrativeKinds : Array String :=
  #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
    "admin:yield-done"]

private def capturedGenericScalarPartialFormTrace : Array String :=
  #["box", "pap", "box", "fap", "fvar", "fap", "fap", "inc", "return",
    "return", "dec", "dec", "return", "return", "unbox", "dec", "return"]

private def capturedGenericScalarPartialFormCounts :
    Array ExecutedFormCountRequirement :=
  #[{ form := "box", minimum := 2, maximum := some 2 },
    { form := "dec", minimum := 3, maximum := some 3 },
    { form := "fap", minimum := 3, maximum := some 3 },
    { form := "fvar", minimum := 1, maximum := some 1 },
    { form := "inc", minimum := 1, maximum := some 1 },
    { form := "pap", minimum := 1, maximum := some 1 },
    { form := "return", minimum := 5, maximum := some 5 },
    { form := "unbox", minimum := 1, maximum := some 1 }]

private def capturedGenericScalarPartialAdministrativeKinds : Array String :=
  #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
    "admin:yield-done"]

def recursiveListFormTrace : Array String :=
  #["lit", "fap", "cases", "oproj", "oproj",
    "fap", "cases", "oproj", "oproj",
    "fap", "cases", "oproj", "oproj",
    "fap", "cases", "inc", "return",
    "return", "return", "return", "return"]

def recursiveEmptyFormTrace : Array String :=
  #["lit", "fap", "cases", "inc", "return", "return"]

def scalarEnumFormTrace : Array String :=
  #["fap", "lit", "fap", "cases", "lit", "return", "return", "inc", "return"]

def mixedClosureZeroFormTrace : Array String :=
  #["box", "box", "box", "box", "pap", "fap", "ctor", "return",
    "dec", "lit", "return"]

def mixedClosureOnceFormTrace : Array String :=
  #["box", "box", "box", "box", "pap", "fap", "fvar",
    "unbox", "dec", "unbox", "dec", "unbox", "dec", "unbox", "dec",
    "fap", "ctor", "uset", "sset", "sset", "sset", "return", "return",
    "oproj", "inc", "dec", "return", "return"]

def mixedClosureTwiceFormTrace : Array String :=
  #["box", "box", "box", "box", "pap", "fap", "inc", "fvar",
    "unbox", "dec", "unbox", "dec", "unbox", "dec", "unbox", "dec",
    "fap", "ctor", "uset", "sset", "sset", "sset", "return", "return",
    "oproj", "inc", "dec", "fvar",
    "unbox", "dec", "unbox", "dec", "unbox", "dec", "unbox", "dec",
    "fap", "ctor", "uset", "sset", "sset", "sset", "return", "return",
    "oproj", "inc", "dec", "ctor", "return", "return"]

def mixedClosureThriceFormTrace : Array String :=
  #["box", "box", "box", "box", "pap", "fap", "inc", "fvar",
    "unbox", "dec", "unbox", "dec", "unbox", "dec", "unbox", "dec",
    "fap", "ctor", "uset", "sset", "sset", "sset", "return", "return",
    "oproj", "inc", "dec", "fvar",
    "unbox", "dec", "unbox", "dec", "unbox", "dec", "unbox", "dec",
    "fap", "ctor", "uset", "sset", "sset", "sset", "return", "return",
    "oproj", "inc", "dec", "fvar",
    "unbox", "dec", "unbox", "dec", "unbox", "dec", "unbox", "dec",
    "fap", "ctor", "uset", "sset", "sset", "sset", "return", "return",
    "oproj", "inc", "dec", "ctor", "ctor", "return", "return"]

def returnedByteArrayClosureUniqueMutationFormTrace : Array String :=
  #["fap", "pap", "return", "lit", "fap", "box", "fvar", "unbox", "fap",
    "lit", "fap", "extern", "return", "return", "return", "return"]

def returnedByteArrayClosureSharedMutationFormTrace : Array String :=
  #["inc", "fap", "pap", "return", "lit", "fap", "box", "fvar", "unbox",
    "fap", "lit", "fap", "extern", "return", "return", "return", "ctor",
    "return"]

def aggregateErasedBeforeClosureApplicationFormTrace : Array String :=
  #["fap", "ctor", "lit", "ctor", "return", "pap", "lit", "fap", "box",
    "fvar", "unbox", "fap", "oproj", "inc", "dec", "cases", "oproj",
    "inc", "dec", "lit", "fap", "extern", "return", "return", "return",
    "return"]

def aggregateRetainedAcrossClosureApplicationFormTrace : Array String :=
  #["fap", "ctor", "lit", "ctor", "return", "inc", "pap", "lit", "fap",
    "box", "fvar", "unbox", "fap", "oproj", "inc", "dec", "cases",
    "oproj", "inc", "dec", "lit", "fap", "extern", "return", "return",
    "return", "fap", "oproj", "cases", "oproj", "inc", "return", "dec",
    "ctor", "return"]

def capturedDictionaryUniqueFinalMutationFormTrace : Array String :=
  #["fap", "fap", "inc", "pap", "pap", "ctor", "return", "lit", "ctor",
    "return", "lit", "fap", "oproj", "inc", "dec", "oproj", "inc", "dec",
    "box", "fvar", "unbox", "fap", "lit", "fap", "extern", "return",
    "return", "return", "return"]

def capturedDictionaryRetainedObserverFormTrace : Array String :=
  #["fap", "fap", "inc", "pap", "pap", "ctor", "return", "lit", "ctor",
    "return", "lit", "inc", "fap", "oproj", "inc", "dec", "oproj", "inc",
    "dec", "box", "fvar", "unbox", "fap", "lit", "fap", "extern", "return",
    "return", "return", "fap", "oproj", "inc", "dec", "oproj", "inc", "dec",
    "ctor", "fvar", "fap", "lit", "fap", "extern", "fap", "extern",
    "return", "dec", "return", "return", "ctor", "return"]

def capturedByteArrayOutsideAliasReadFormTrace : Array String :=
  #["inc", "pap", "lit", "fap", "fvar", "fap", "fap", "extern", "fap",
    "extern", "return", "dec", "dec", "return", "return", "ctor", "return"]

def capturedByteArrayOutsideAliasMutationFormTrace : Array String :=
  #["inc", "pap", "lit", "fap", "box", "fvar", "unbox", "fap", "lit",
    "fap", "extern", "return", "return", "return", "ctor", "return"]

def effectCapturedByteArrayFinalUseFormTrace : Array String :=
  #["inc", "pap", "lit", "fap", "fvar", "fap", "fap", "extern", "fap",
    "extern", "return", "dec", "dec", "return", "return", "lit", "fap",
    "extern", "lit", "fap", "extern", "fap", "extern", "ctor", "ctor",
    "return"]

def effectCapturedByteArrayRetainedUseFormTrace : Array String :=
  #["inc", "pap", "lit", "inc", "fap", "fvar", "fap", "fap", "extern",
    "fap", "extern", "return", "dec", "dec", "return", "return", "lit",
    "fap", "extern", "lit", "fap", "fvar", "fap", "fap", "extern", "fap",
    "extern", "return", "dec", "dec", "return", "return", "ctor", "ctor",
    "return"]

def repeatedCapturedByteArrayReturnedFormTrace : Array String :=
  #["inc", "pap", "fap", "box", "fvar", "unbox", "fap", "cases", "ctor",
    "return", "return", "return", "ctor", "return"]

def repeatedCapturedByteArrayConsumedFormTrace : Array String :=
  #["inc", "pap", "fap", "box", "fvar", "unbox", "fap", "cases", "lit",
    "lit", "fap", "extern", "ctor", "return", "return", "return", "ctor",
    "return"]

def repeatedCapturedByteArrayIgnoredFormTrace : Array String :=
  #["inc", "pap", "fap", "box", "fvar", "unbox", "fap", "cases", "lit",
    "ctor", "return", "dec", "return", "return", "ctor", "return"]

def repeatedCapturedByteArrayReadFormTrace : Array String :=
  #["inc", "pap", "fap", "box", "fvar", "unbox", "fap", "cases", "lit",
    "fap", "extern", "fap", "extern", "ctor", "return", "dec", "return",
    "return", "ctor", "return"]

def repeatedCapturedBoxIgnoredFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return", "inc", "pap",
    "fap", "box", "fvar", "unbox", "fap", "cases", "dec", "lit", "ctor",
    "return", "return", "return", "ctor", "return"]

def repeatedCapturedBoxReadFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return", "inc", "pap",
    "fap", "box", "fvar", "unbox", "fap", "cases", "oproj", "join",
    "isShared", "cases", "inc", "dec", "jump", "join", "cases", "ctor",
    "jump", "return", "return", "return", "ctor", "return"]

def tailByteOwnerUniqueFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return",
    "fap", "lit", "fap", "extern", "cases", "lit", "fap", "extern", "dec",
    "fap", "oproj", "oproj", "join", "isShared", "cases", "jump", "lit",
    "fap", "extern", "join", "cases", "oset", "jump", "return",
    "fap", "lit", "fap", "extern", "cases", "lit", "fap", "extern", "dec",
    "fap", "oproj", "oproj", "join", "isShared", "cases", "jump", "lit",
    "fap", "extern", "join", "cases", "oset", "jump", "return",
    "fap", "lit", "fap", "extern", "cases", "lit", "fap", "extern", "dec",
    "fap", "oproj", "oproj", "join", "isShared", "cases", "jump", "lit",
    "fap", "extern", "join", "cases", "oset", "jump", "return",
    "fap", "lit", "fap", "extern", "cases", "dec", "return", "return",
    "return", "return", "return"]

def tailByteOwnerSharedFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return", "inc",
    "fap", "lit", "fap", "extern", "cases", "lit", "fap", "extern", "dec",
    "fap", "oproj", "oproj", "join", "isShared", "cases", "inc", "inc",
    "dec", "jump", "lit", "fap", "extern", "join", "cases", "ctor", "jump",
    "return",
    "fap", "lit", "fap", "extern", "cases", "lit", "fap", "extern", "dec",
    "fap", "oproj", "oproj", "join", "isShared", "cases", "jump", "lit",
    "fap", "extern", "join", "cases", "oset", "jump", "return",
    "fap", "lit", "fap", "extern", "cases", "lit", "fap", "extern", "dec",
    "fap", "oproj", "oproj", "join", "isShared", "cases", "jump", "lit",
    "fap", "extern", "join", "cases", "oset", "jump", "return",
    "fap", "lit", "fap", "extern", "cases", "dec", "return", "return",
    "return", "return", "ctor", "return"]

def recursiveReleaseUniqueFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return", "inc", "fap",
    "lit", "ctor", "return", "fap", "lit", "ctor", "return", "fap", "oproj",
    "join", "isShared", "cases", "oproj", "dec", "jump", "join", "cases",
    "oset", "jump", "return", "fap", "oproj", "oproj", "join", "isShared",
    "cases", "jump", "lit", "fap", "extern", "dec", "join", "cases", "oset",
    "jump", "return", "ctor", "return"]

def recursiveReleaseSharedFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return", "fap", "lit",
    "ctor", "return", "oproj", "inc", "fap", "lit", "ctor", "return",
    "fap", "oproj", "join", "isShared", "cases", "oproj", "dec", "jump",
    "join", "cases", "oset", "jump", "return", "inc", "fap", "oproj", "oproj",
    "join", "isShared", "cases", "inc", "inc", "dec", "jump", "lit", "fap",
    "extern", "dec", "join", "cases", "ctor", "jump", "return", "ctor", "ctor",
    "return"]

def repeatedChildReleaseUniqueFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return", "inc", "fap",
    "lit", "inc", "ctor", "return", "fap", "oproj", "join", "isShared",
    "cases", "oproj", "dec", "oproj", "dec", "jump", "inc", "join", "cases",
    "oset", "oset", "jump", "return", "fap", "oproj", "oproj", "join",
    "isShared", "cases", "jump", "lit", "fap", "extern", "dec", "join",
    "cases", "oset", "jump", "return", "ctor", "return"]

def repeatedChildReleaseSharedFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return", "inc", "fap",
    "lit", "inc", "ctor", "return", "inc", "fap", "oproj", "join", "isShared",
    "cases", "inc", "dec", "jump", "inc", "join", "cases", "ctor", "jump",
    "return", "fap", "oproj", "oproj", "join", "isShared", "cases", "inc",
    "inc", "dec", "jump", "lit", "fap", "extern", "dec", "join", "cases",
    "ctor", "jump", "return", "ctor", "ctor", "return"]

def growDeleteReleaseUniqueFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return", "lit", "inc",
    "ctor", "lit", "fap", "cases", "oproj", "oproj", "join", "isShared",
    "cases", "jump", "fap", "inc", "return", "dec", "cases", "del", "dec",
    "fap", "inc", "return", "inc", "ctor", "return", "fap", "oproj",
    "oproj", "join", "isShared", "cases", "jump", "lit", "fap", "extern",
    "dec", "join", "cases", "oset", "jump", "return", "ctor", "return"]

def growDeleteReleaseSharedFormTrace : Array String :=
  #["fap", "fap", "lit", "return", "inc", "ctor", "return", "lit", "inc",
    "ctor", "lit", "inc", "fap", "cases", "oproj", "oproj", "join",
    "isShared", "cases", "inc", "inc", "dec", "jump", "fap", "inc",
    "return", "dec", "cases", "del", "dec", "fap", "inc", "return", "inc",
    "ctor", "return", "fap", "oproj", "oproj", "join", "isShared", "cases",
    "inc", "inc", "dec", "jump", "lit", "fap", "extern", "dec", "join",
    "cases", "ctor", "jump", "return", "ctor", "ctor", "return"]

def intClassifyFormTrace : Array String :=
  #["fap", "lit", "fap", "extern", "return",
    "fap", "extern", "cases", "lit", "return"]

def intOfNatFormTrace : Array String :=
  #["fap", "extern", "return"]

def externalCallFormTrace : Array String :=
  #["fap", "extern", "return"]

def boxedOwnedScalarReleaseFormCounts : Array ExecutedFormCountRequirement :=
  #[{ form := "box", minimum := 1, maximum := some 1 },
    { form := "fap", minimum := 1, maximum := some 1 },
    { form := "inc", minimum := 1, maximum := some 1 },
    { form := "unbox", minimum := 1, maximum := some 1 },
    { form := "return", minimum := 2, maximum := some 2 },
    { form := "dec", minimum := 2, maximum := some 2 }]

def boxedOwnedScalarReleaseFormTrace : Array String :=
  #["box", "fap", "inc", "return", "dec", "unbox", "dec", "return"]

def exactNatBinaryExternalCase
    (id : String) (entry : Lean.Name) (operation : Nat → Nat → Nat)
    (external : Lean.Name) (left right : Nat) (tags : Array String)
    (note : String) : Case := {
  id
  entry
  args := #[.nat left, .nat right]
  argSchemas := #[.nat, .nat]
  resultSchema := .nat
  native := fun _ => .nat (operation left right)
  tags
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

def exactIntNatExternalCase
    (id : String) (entry : Lean.Name) (operation : Int → Nat → Int)
    (external : Lean.Name) (value : Int) (count : Nat) (tags : Array String)
    (note : String) : Case := {
  id
  entry
  args := #[.int value, .nat count]
  argSchemas := #[.int, .nat]
  resultSchema := .int
  native := fun _ => .int (operation value count)
  tags
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

structure FixedWidthCaseCodec (α : Type) where
  schema : ValidationSchema
  datum : α → ValidationDatum
  externalTag : String
  conversionTag : String

def int8CaseCodec : FixedWidthCaseCodec Int8 where
  schema := .bits 8
  datum value := .bits 8 (UInt64.ofNat value.toUInt8.toNat)
  externalTag := "fixed-width-signed-external"
  conversionTag := "fixed-width-signed-conversion"

def int16CaseCodec : FixedWidthCaseCodec Int16 where
  schema := .bits 16
  datum value := .bits 16 (UInt64.ofNat value.toUInt16.toNat)
  externalTag := "fixed-width-signed-external"
  conversionTag := "fixed-width-signed-conversion"

def int32CaseCodec : FixedWidthCaseCodec Int32 where
  schema := .bits 32
  datum value := .bits 32 (UInt64.ofNat value.toUInt32.toNat)
  externalTag := "fixed-width-signed-external"
  conversionTag := "fixed-width-signed-conversion"

def int64CaseCodec : FixedWidthCaseCodec Int64 where
  schema := .bits 64
  datum value := .bits 64 value.toUInt64
  externalTag := "fixed-width-signed-external"
  conversionTag := "fixed-width-signed-conversion"

def isizeCaseCodec : FixedWidthCaseCodec ISize where
  schema := .usize
  datum value := .usize value.toUSize.toUInt64
  externalTag := "fixed-width-signed-external"
  conversionTag := "fixed-width-signed-conversion"

def uint8CaseCodec : FixedWidthCaseCodec UInt8 where
  schema := .bits 8
  datum value := .bits 8 (UInt64.ofNat value.toNat)
  externalTag := "fixed-width-unsigned-external"
  conversionTag := "fixed-width-unsigned-conversion"

def uint16CaseCodec : FixedWidthCaseCodec UInt16 where
  schema := .bits 16
  datum value := .bits 16 (UInt64.ofNat value.toNat)
  externalTag := "fixed-width-unsigned-external"
  conversionTag := "fixed-width-unsigned-conversion"

def uint32CaseCodec : FixedWidthCaseCodec UInt32 where
  schema := .bits 32
  datum value := .bits 32 (UInt64.ofNat value.toNat)
  externalTag := "fixed-width-unsigned-external"
  conversionTag := "fixed-width-unsigned-conversion"

def uint64CaseCodec : FixedWidthCaseCodec UInt64 where
  schema := .bits 64
  datum := .bits 64
  externalTag := "fixed-width-unsigned-external"
  conversionTag := "fixed-width-unsigned-conversion"

def usizeCaseCodec : FixedWidthCaseCodec USize where
  schema := .usize
  datum value := .usize value.toUInt64
  externalTag := "fixed-width-unsigned-external"
  conversionTag := "fixed-width-unsigned-conversion"

def exactCapturedFixedWidthEntryCase (codec : FixedWidthCaseCodec α)
    (id : String) (entry : Lean.Name) (operation : α → α → α)
    (captured applied : α) (tags : Array String) (note : String) : Case := {
  id
  entry
  dependencies := #[``Source.firstGeneric, ``Source.applyGeneric]
  args := #[codec.datum captured, codec.datum applied]
  argSchemas := #[codec.schema, codec.schema]
  resultSchema := codec.schema
  native := fun _ => codec.datum (operation captured applied)
  tags := #[
    "quick", "scalar", "closure", "partial-application", "entry-abi",
    "generic-application", "boundary"] ++ tags
  requiredLcnfForms := #["box", "dec", "fap", "fvar", "inc", "pap", "return", "unbox"]
  requiredExecutedLcnfForms :=
    #["box", "dec", "fap", "fvar", "inc", "pap", "return", "unbox"]
  requiredExecutedLcnfFormCounts := capturedGenericScalarPartialFormCounts
  requiredExecutedLcnfFormTrace := some capturedGenericScalarPartialFormTrace
  requiredAdministrativeStepKinds := capturedGenericScalarPartialAdministrativeKinds
  provenance := firProvenance note }

private def exactFixedWidthResultCase (codec : FixedWidthCaseCodec α)
    (id : String) (entry : Lean.Name) (value : α) (tags : Array String)
    (note : String) : Case := {
  id
  entry
  resultSchema := codec.schema
  native := fun _ => codec.datum value
  tags := #["quick", "scalar", "result-abi", "literal", "boundary"] ++ tags
  requiredLcnfForms := #["lit", "return"]
  requiredExecutedLcnfForms := #["lit", "return"]
  requiredExecutedLcnfFormCounts :=
    #[{ form := "lit", minimum := 1, maximum := some 1 },
      { form := "return", minimum := 1, maximum := some 1 }]
  requiredExecutedLcnfFormTrace := some #["lit", "return"]
  requiredAdministrativeStepKinds :=
    #["admin:invoke-name", "admin:yield-cache", "admin:yield-done"]
  provenance := firProvenance note }

def signedFixedWidthEntryCases (codec : FixedWidthCaseCodec α)
    (typeId wasmLane : String) (entry : Lean.Name) (operation : α → α → α)
    (ofInt : Int → α) (minimum maximum : Int) (platformTags : Array String) :
    Array Case :=
  let value := ofInt
  let tags (boundaryTags : Array String) :=
    #[typeId, "signed", wasmLane] ++ platformTags ++ boundaryTags
  #[
    exactCapturedFixedWidthEntryCase codec
      s!"captured-{typeId}-partial-min" entry operation
      (value minimum) (value maximum)
      (tags #["minimum", "negative", "sign-bit", "twos-complement"])
      s!"Capture runner-supplied {typeId} minimum through generic application and return it",
    exactCapturedFixedWidthEntryCase codec
      s!"captured-{typeId}-partial-negative-one" entry operation
      (value (-1)) (value 0)
      (tags #["negative-one", "negative", "sign-bit", "twos-complement"])
      s!"Capture runner-supplied {typeId} negative one through generic application and return it",
    exactCapturedFixedWidthEntryCase codec
      s!"captured-{typeId}-partial-zero" entry operation
      (value 0) (value (-1))
      (tags #["zero"])
      s!"Capture runner-supplied {typeId} zero through generic application and return it",
    exactCapturedFixedWidthEntryCase codec
      s!"captured-{typeId}-partial-max" entry operation
      (value maximum) (value minimum)
      (tags #["maximum"])
      s!"Capture runner-supplied {typeId} maximum through generic application and return it"
  ]

def signedFixedWidthResultCases (codec : FixedWidthCaseCodec α)
    (typeId wasmLane : String)
    (minimumEntry negativeOneEntry zeroEntry maximumEntry : Lean.Name)
    (ofInt : Int → α) (minimum maximum : Int) (platformTags : Array String) :
    Array Case :=
  let value := ofInt
  let tags (boundaryTags : Array String) :=
    #[typeId, "signed", wasmLane] ++ platformTags ++ boundaryTags
  #[
    exactFixedWidthResultCase codec s!"{typeId}-result-min" minimumEntry
      (value minimum)
      (tags #["minimum", "negative", "sign-bit", "twos-complement"])
      s!"Return the argument-free {typeId} minimum through the signed scalar result ABI",
    exactFixedWidthResultCase codec s!"{typeId}-result-negative-one" negativeOneEntry
      (value (-1))
      (tags #["negative-one", "negative", "sign-bit", "twos-complement"])
      s!"Return argument-free {typeId} negative one through the signed scalar result ABI",
    exactFixedWidthResultCase codec s!"{typeId}-result-zero" zeroEntry
      (value 0) (tags #["zero"])
      s!"Return argument-free {typeId} zero through the signed scalar result ABI",
    exactFixedWidthResultCase codec s!"{typeId}-result-max" maximumEntry
      (value maximum) (tags #["maximum"])
      s!"Return the argument-free {typeId} maximum through the signed scalar result ABI"
  ]

def exactFixedWidthBinaryExternalCase (codec : FixedWidthCaseCodec α)
    (id : String) (entry : Lean.Name) (operation : α → α → α)
    (external : Lean.Name) (left right : α) (tags : Array String)
    (note : String) : Case := {
  id
  entry
  args := #[codec.datum left, codec.datum right]
  argSchemas := #[codec.schema, codec.schema]
  resultSchema := codec.schema
  native := fun _ => codec.datum (operation left right)
  tags := tags.push codec.externalTag
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

def exactFixedWidthUnaryExternalCase (codec : FixedWidthCaseCodec α)
    (id : String) (entry : Lean.Name) (operation : α → α)
    (external : Lean.Name) (input : α) (tags : Array String) (note : String) :
    Case := {
  id
  entry
  args := #[codec.datum input]
  argSchemas := #[codec.schema]
  resultSchema := codec.schema
  native := fun _ => codec.datum (operation input)
  tags := tags.push codec.externalTag
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

def exactFixedWidthDecisionExternalCase (codec : FixedWidthCaseCodec α)
    (id : String) (entry : Lean.Name) (operation : α → α → Bool)
    (external : Lean.Name) (left right : α) (tags : Array String)
    (note : String) : Case := {
  id
  entry
  args := #[codec.datum left, codec.datum right]
  argSchemas := #[codec.schema, codec.schema]
  resultSchema := .bool
  native := fun _ => .bool (operation left right)
  tags := tags.push codec.externalTag
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

def exactNatToFixedWidthExternalCase (codec : FixedWidthCaseCodec α)
    (id : String) (entry : Lean.Name) (operation : Nat → α)
    (external : Lean.Name) (input : Nat) (tags : Array String) (note : String) :
    Case := {
  id
  entry
  args := #[.nat input]
  argSchemas := #[.nat]
  resultSchema := codec.schema
  native := fun _ => codec.datum (operation input)
  tags := (tags.push codec.conversionTag).push "nat-word-conversion"
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

def exactIntToFixedWidthExternalCase (codec : FixedWidthCaseCodec α)
    (id : String) (entry : Lean.Name) (operation : Int → α)
    (external : Lean.Name) (input : Int) (tags : Array String) (note : String) :
    Case := {
  id
  entry
  args := #[.int input]
  argSchemas := #[.int]
  resultSchema := codec.schema
  native := fun _ => codec.datum (operation input)
  tags := (tags.push codec.conversionTag).push "int-word-conversion"
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

private def exactFixedWidthToNatExternalCase (codec : FixedWidthCaseCodec α)
    (id : String) (entry : Lean.Name) (operation : α → Nat)
    (external : Lean.Name) (input : α) (tags : Array String) (note : String) :
    Case := {
  id
  entry
  args := #[codec.datum input]
  argSchemas := #[codec.schema]
  resultSchema := .nat
  native := fun _ => .nat (operation input)
  tags := (tags.push codec.conversionTag).push "nat-word-conversion"
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

def exactFixedWidthToIntExternalCase (codec : FixedWidthCaseCodec α)
    (id : String) (entry : Lean.Name) (operation : α → Int)
    (external : Lean.Name) (input : α) (tags : Array String) (note : String) :
    Case := {
  id
  entry
  args := #[codec.datum input]
  argSchemas := #[codec.schema]
  resultSchema := .int
  native := fun _ => .int (operation input)
  tags := (tags.push codec.conversionTag).push "int-word-conversion"
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

def exactFixedWidthConversionExternalCase
    (sourceCodec : FixedWidthCaseCodec α) (targetCodec : FixedWidthCaseCodec β)
    (id : String) (entry : Lean.Name) (operation : α → β)
    (external : Lean.Name) (input : α) (tags : Array String) (note : String) :
    Case := {
  id
  entry
  args := #[sourceCodec.datum input]
  argSchemas := #[sourceCodec.schema]
  resultSchema := targetCodec.schema
  native := fun _ => targetCodec.datum (operation input)
  tags :=
    (tags.push sourceCodec.conversionTag).push "fixed-width-cross-conversion"
  requiredLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfForms := #["fap", "extern", "return"]
  requiredExecutedLcnfFormTrace := some externalCallFormTrace
  requiredExternals := #[external]
  requiredExecutedExternals := #[external]
  requiredExecutedExternalCounts := exactlyOnceExternalCounts #[external]
  requiredExecutedExternalTrace := some #[external]
  provenance := firProvenance note }

def exactInt8BinaryExternalCase :=
  exactFixedWidthBinaryExternalCase int8CaseCodec

def exactInt8UnaryExternalCase :=
  exactFixedWidthUnaryExternalCase int8CaseCodec

def exactInt8DecisionExternalCase :=
  exactFixedWidthDecisionExternalCase int8CaseCodec

def exactNatToInt8ExternalCase :=
  exactNatToFixedWidthExternalCase int8CaseCodec

def exactIntToInt8ExternalCase :=
  exactIntToFixedWidthExternalCase int8CaseCodec

def exactInt8ToIntExternalCase :=
  exactFixedWidthToIntExternalCase int8CaseCodec

def exactUInt8BinaryExternalCase :=
  exactFixedWidthBinaryExternalCase uint8CaseCodec

def exactUInt8UnaryExternalCase :=
  exactFixedWidthUnaryExternalCase uint8CaseCodec

def exactUInt8DecisionExternalCase :=
  exactFixedWidthDecisionExternalCase uint8CaseCodec

def exactNatToUInt8ExternalCase :=
  exactNatToFixedWidthExternalCase uint8CaseCodec

def exactUInt8ToNatExternalCase :=
  exactFixedWidthToNatExternalCase uint8CaseCodec

def exactUInt16BinaryExternalCase :=
  exactFixedWidthBinaryExternalCase uint16CaseCodec

def exactUInt16UnaryExternalCase :=
  exactFixedWidthUnaryExternalCase uint16CaseCodec

def exactUInt16DecisionExternalCase :=
  exactFixedWidthDecisionExternalCase uint16CaseCodec

def exactNatToUInt16ExternalCase :=
  exactNatToFixedWidthExternalCase uint16CaseCodec

def exactUInt16ToNatExternalCase :=
  exactFixedWidthToNatExternalCase uint16CaseCodec

def exactUInt32BinaryExternalCase :=
  exactFixedWidthBinaryExternalCase uint32CaseCodec

def exactUInt32UnaryExternalCase :=
  exactFixedWidthUnaryExternalCase uint32CaseCodec

def exactUInt32DecisionExternalCase :=
  exactFixedWidthDecisionExternalCase uint32CaseCodec

def exactNatToUInt32ExternalCase :=
  exactNatToFixedWidthExternalCase uint32CaseCodec

def exactUInt32ToNatExternalCase :=
  exactFixedWidthToNatExternalCase uint32CaseCodec

def exactUInt64BinaryExternalCase :=
  exactFixedWidthBinaryExternalCase uint64CaseCodec

def exactUInt64UnaryExternalCase :=
  exactFixedWidthUnaryExternalCase uint64CaseCodec

def exactUInt64DecisionExternalCase :=
  exactFixedWidthDecisionExternalCase uint64CaseCodec

def exactNatToUInt64ExternalCase :=
  exactNatToFixedWidthExternalCase uint64CaseCodec

def exactUInt64ToNatExternalCase :=
  exactFixedWidthToNatExternalCase uint64CaseCodec

def exactUSizeBinaryExternalCase :=
  exactFixedWidthBinaryExternalCase usizeCaseCodec

def exactUSizeUnaryExternalCase :=
  exactFixedWidthUnaryExternalCase usizeCaseCodec

def exactUSizeDecisionExternalCase :=
  exactFixedWidthDecisionExternalCase usizeCaseCodec

def exactNatToUSizeExternalCase :=
  exactNatToFixedWidthExternalCase usizeCaseCodec

def exactUSizeToNatExternalCase :=
  exactFixedWidthToNatExternalCase usizeCaseCodec

def pairedExternalCallFormTrace : Array String :=
  #["fap", "extern", "fap", "extern", "ctor", "return"]

def sharedStringAppendFormTrace : Array String :=
  #["inc", "fap", "extern", "ctor", "return"]

def cachedHeapOwnerChildReuseSkippedFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "join", "cases", "oproj", "inc", "jump",
    "inc", "ctor", "ctor", "return"]

def cachedHeapOwnerChildReuseTakenFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "join", "cases", "oproj", "fap", "lit",
    "return", "inc", "fap", "extern", "jump", "inc", "ctor", "ctor", "return"]

def cachedSharedStringDagReuseSkippedFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "oproj", "oproj", "join", "cases", "inc",
    "jump", "inc", "ctor", "inc", "ctor", "ctor", "return"]

def cachedSharedStringDagReuseTakenFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "oproj", "oproj", "join", "cases", "fap",
    "lit", "return", "inc", "fap", "extern", "jump", "inc", "ctor", "inc", "ctor",
    "ctor", "return"]

def cachedSharedStringDagEffectSkippedFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "fap", "fap", "inc", "fap", "oproj",
    "oproj", "join", "isShared", "cases", "inc", "inc", "dec", "jump", "inc",
    "join", "cases", "ctor", "jump", "return", "return", "oproj", "oproj",
    "fap", "lit", "fap", "extern", "return", "join", "cases", "inc", "jump",
    "inc", "ctor", "inc", "ctor", "inc", "ctor", "return"]

def cachedSharedStringDagEffectTakenFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "fap", "fap", "inc", "fap", "oproj",
    "oproj", "join", "isShared", "cases", "inc", "inc", "dec", "jump", "inc",
    "join", "cases", "ctor", "jump", "return", "return", "oproj", "oproj",
    "fap", "lit", "fap", "extern", "return", "join", "cases", "fap", "lit",
    "return", "inc", "fap", "extern", "jump", "inc", "ctor", "inc", "ctor",
    "inc", "ctor", "return"]

def cachedSharedStringDagCatchSuccessFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "fap", "fap", "inc", "fap", "oproj",
    "oproj", "join", "isShared", "cases", "inc", "inc", "dec", "jump", "inc",
    "join", "cases", "ctor", "jump", "return", "return", "oproj", "oproj",
    "oproj", "inc", "inc", "fap", "cases", "dec", "dec", "ctor", "return",
    "fap", "cases", "oproj", "inc", "return", "dec", "fap", "lit", "return",
    "fap", "extern", "inc", "ctor", "inc", "ctor", "return"]

def cachedSharedStringDagCatchErrorFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "fap", "fap", "inc", "fap", "oproj",
    "oproj", "join", "isShared", "cases", "inc", "inc", "dec", "jump", "inc",
    "join", "cases", "ctor", "jump", "return", "return", "oproj", "oproj",
    "oproj", "inc", "inc", "fap", "cases", "dec", "lit", "ctor", "ctor",
    "return", "fap", "cases", "inc", "return", "dec", "fap", "lit", "return",
    "fap", "extern", "inc", "ctor", "inc", "ctor", "return"]

def cachedSharedStringDagTailZeroFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "fap", "fap", "inc", "fap", "oproj",
    "oproj", "join", "isShared", "cases", "inc", "inc", "dec", "jump", "inc",
    "join", "cases", "ctor", "jump", "return", "return", "oproj", "oproj",
    "oproj", "lit", "inc", "inc", "ctor", "sset", "fap", "lit", "fap",
    "extern", "cases", "dec", "sproj", "cases", "oproj", "inc", "dec", "return",
    "fap", "lit", "return", "fap", "extern", "inc", "ctor", "inc", "ctor",
    "return"]

def cachedSharedStringDagTailThreeFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "fap", "fap", "inc", "fap", "oproj",
    "oproj", "join", "isShared", "cases", "inc", "inc", "dec", "jump", "inc",
    "join", "cases", "ctor", "jump", "return", "return", "oproj", "oproj",
    "oproj", "lit", "inc", "inc", "ctor", "sset", "fap", "lit", "fap",
    "extern", "cases", "oproj", "oproj", "sproj", "join", "isShared", "cases",
    "jump", "lit", "fap", "extern", "dec", "join", "cases", "jump", "join",
    "cases", "oset", "oset", "jump", "sset", "fap", "lit", "fap", "extern",
    "cases", "oproj", "oproj", "sproj", "join", "isShared", "cases", "jump",
    "lit", "fap", "extern", "dec", "join", "cases", "lit", "jump", "join",
    "cases", "oset", "oset", "jump", "sset", "fap", "lit", "fap", "extern",
    "cases", "oproj", "oproj", "sproj", "join", "isShared", "cases", "jump",
    "lit", "fap", "extern", "dec", "join", "cases", "jump", "join", "cases",
    "oset", "oset", "jump", "sset", "fap", "lit", "fap", "extern", "cases",
    "dec", "sproj", "cases", "oproj", "inc", "dec", "return", "return",
    "return", "return", "fap", "lit", "return", "fap", "extern", "inc", "ctor",
    "inc", "ctor", "return"]

def cachedSharedStringDagNonTailThreeFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "fap", "fap", "inc", "fap", "oproj",
    "oproj", "join", "isShared", "cases", "inc", "inc", "dec", "jump", "inc",
    "join", "cases", "ctor", "jump", "return", "return", "oproj", "oproj",
    "oproj", "lit", "inc", "inc", "ctor", "sset", "fap", "lit", "fap",
    "extern", "cases", "oproj", "oproj", "sproj", "lit", "fap", "extern",
    "join", "cases", "jump", "inc", "inc", "ctor", "sset", "fap", "lit",
    "fap", "extern", "cases", "oproj", "oproj", "sproj", "lit", "fap",
    "extern", "join", "cases", "lit", "jump", "inc", "inc", "ctor", "sset",
    "fap", "lit", "fap", "extern", "cases", "oproj", "oproj", "sproj", "lit",
    "fap", "extern", "join", "cases", "jump", "inc", "inc", "ctor", "sset",
    "fap", "lit", "fap", "extern", "cases", "sproj", "cases", "oproj", "inc",
    "return", "dec", "dec", "fap", "join", "sproj", "cases", "oproj", "jump",
    "fap", "extern", "cases", "inc", "return", "dec", "return", "dec", "dec",
    "fap", "join", "sproj", "cases", "oproj", "jump", "fap", "extern", "cases",
    "inc", "return", "dec", "return", "dec", "dec", "fap", "join", "sproj",
    "cases", "oproj", "jump", "fap", "extern", "cases", "inc", "return", "dec",
    "return", "dec", "fap", "lit", "return", "fap", "extern", "inc", "ctor",
    "inc", "ctor", "return"]

def cachedSharedStringDagMutualTailThreeFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "fap", "fap", "inc", "fap", "oproj", "oproj",
    "join", "isShared", "cases", "inc", "inc", "dec", "jump", "inc", "join", "cases",
    "ctor", "jump", "return", "return", "oproj", "oproj", "oproj", "lit", "inc", "inc",
    "ctor", "sset", "fap", "lit", "fap", "extern", "cases", "oproj", "oproj", "sproj",
    "join", "isShared", "cases", "jump", "lit", "fap", "extern", "join", "cases", "jump",
    "join", "cases", "oset", "oset", "jump", "sset", "fap", "lit", "fap", "extern",
    "cases", "oproj", "oproj", "sproj", "join", "isShared", "cases", "jump", "lit", "fap",
    "extern", "join", "cases", "lit", "jump", "join", "cases", "oset", "oset", "jump",
    "sset", "fap", "lit", "fap", "extern", "cases", "oproj", "oproj", "sproj", "join",
    "isShared", "cases", "jump", "lit", "fap", "extern", "join", "cases", "jump", "join",
    "cases", "oset", "oset", "jump", "sset", "fap", "lit", "fap", "extern", "cases",
    "sproj", "cases", "oproj", "inc", "dec", "return", "dec", "return", "dec", "return",
    "dec", "return", "fap", "lit", "return", "fap", "extern", "inc", "ctor", "inc",
    "ctor", "return"]

def sharedByteArrayMutualTailThreeFormTrace : Array String :=
  #["lit", "inc", "ctor", "sset", "fap", "lit", "fap", "extern", "cases",
    "oproj", "oproj", "sproj", "join", "isShared", "cases", "jump", "lit",
    "fap", "extern", "join", "cases", "jump", "join", "cases", "oset", "oset",
    "jump", "sset", "fap", "lit", "fap", "extern", "cases", "oproj", "oproj",
    "sproj", "join", "isShared", "cases", "jump", "lit", "fap", "extern",
    "join", "cases", "lit", "jump", "join", "cases", "oset", "oset", "jump",
    "sset", "fap", "lit", "fap", "extern", "cases", "oproj", "oproj", "sproj",
    "join", "isShared", "cases", "jump", "lit", "fap", "extern", "join",
    "cases", "jump", "join", "cases", "oset", "oset", "jump", "sset", "fap",
    "lit", "fap", "extern", "cases", "sproj", "cases", "oproj", "inc", "dec",
    "return", "dec", "return", "dec", "return", "dec", "return", "lit", "lit",
    "fap", "extern", "ctor", "return"]

def cachedSharedUInt8ArrayDagReuseSkippedFormTrace : Array String :=
  #["fap", "fap", "fap", "lit", "return", "fap", "lit", "fap", "lit", "fap",
    "lit", "fap", "lit", "lit", "fap", "extern", "box", "fap", "extern", "return",
    "box", "inc", "fap", "extern", "return", "box", "inc", "fap", "extern", "return",
    "box", "inc", "fap", "extern", "return", "inc", "inc", "ctor", "return", "inc",
    "return", "oproj", "oproj", "join", "cases", "inc", "jump", "inc", "ctor", "inc",
    "ctor", "ctor", "return"]

def cachedSharedUInt8ArrayDagReuseTakenFormTrace : Array String :=
  #["fap", "lit", "fap", "extern", "dec", "fap", "fap", "lit", "return", "fap",
    "lit", "fap", "lit", "fap", "lit", "fap", "lit", "lit", "fap", "extern", "box",
    "fap", "extern", "return", "box", "inc", "fap", "extern", "return", "box", "inc",
    "fap", "extern", "return", "box", "inc", "fap", "extern", "return", "inc", "inc",
    "ctor", "return", "inc", "return", "oproj", "oproj", "join", "cases", "lit", "lit",
    "box", "inc", "fap", "extern", "jump", "inc", "ctor", "inc", "ctor", "ctor",
    "return"]

def cachedHeapOwnerAdministrativeKinds : Array String :=
  #["admin:invoke-name", "admin:yield-bind", "admin:yield-cache", "admin:yield-done"]

def stringPushnFormTrace : Array String :=
  #["lit", "fap", "extern", "return"]

def sharedStringPushnFormTrace : Array String :=
  #["lit", "inc", "fap", "extern", "ctor", "return"]

def stringCompareClassifyFormTrace : Array String :=
  #["fap", "extern", "cases", "lit", "return"]

def negIntOfNatFormTrace : Array String :=
  #["fap", "extern", "fap", "extern", "dec", "return"]

def conditionalExternalTakenFormTrace : Array String :=
  #["cases", "lit", "fap", "extern", "return"]

def reuseChangeTagFormTrace : Array String :=
  #["cases", "oproj", "join", "isShared", "cases", "jump", "fap", "inc", "return",
    "dec", "cases", "join", "cases", "setTag", "oset", "jump", "return"]

def reuseGrowDeleteFormTrace : Array String :=
  #["cases", "oproj", "join", "isShared", "cases", "jump", "fap", "inc", "return",
    "dec", "cases", "del", "inc", "ctor", "return"]

def reuseGrowDeleteSharedFormTrace : Array String :=
  #["inc", "fap", "cases", "oproj", "join", "isShared", "cases", "inc", "dec",
    "jump", "fap", "inc", "return", "dec", "cases", "del", "inc", "ctor",
    "return", "ctor", "return"]

end Fir.Validation.Corpus
