module

public import Fir.LeanIR.Runtime.Tests
meta import Fir.LeanIR.Runtime.Tests

@[expose] public section

namespace Fir.LeanIR.RuntimeCanonicalTests

open Lean
open Lean.Compiler
open Fir.LeanIR.Impure

-- Call the original comparator directly inside the runtime's comparison scope.
private def legacyScalarFromType (type : Expr) (payload : UInt64) : Except RuntimeFault Value :=
  if type.eqv LCNF.ImpureType.uint8 then
    .ok (.scalar (.uint8 payload.toUInt8))
  else if type.eqv LCNF.ImpureType.uint16 then
    .ok (.scalar (.uint16 payload.toUInt16))
  else if type.eqv LCNF.ImpureType.uint32 then
    .ok (.scalar (.uint32 payload.toUInt32))
  else if type.eqv LCNF.ImpureType.uint64 then
    .ok (.scalar (.uint64 payload))
  else if type.eqv LCNF.ImpureType.usize then
    .ok (.usize payload)
  else
    .error (.malformed "unbox has an unknown scalar result type")

private def legacyBoxUsesTaggedRepresentation (type : Expr) (payload : UInt64) : Bool :=
  !(type.eqv LCNF.ImpureType.float32 || type.eqv LCNF.ImpureType.float ||
      type.eqv LCNF.ImpureType.uint32 || type.eqv LCNF.ImpureType.uint64 ||
      type.eqv LCNF.ImpureType.usize) &&
    decide (payload.toNat ≤ maxTaggedPayload)

private def legacyUnboxTagged (type : Expr) (payload : UInt64) : Except RuntimeFault Value :=
  if type.eqv LCNF.ImpureType.uint32 || type.eqv LCNF.ImpureType.uint64 ||
      type.eqv LCNF.ImpureType.usize then
    .error .expectedScalar
  else
    legacyScalarFromType type payload

private def canonicalTypes : List Expr := [
  LCNF.ImpureType.uint8, LCNF.ImpureType.uint16, LCNF.ImpureType.uint32,
  LCNF.ImpureType.uint64, LCNF.ImpureType.usize, LCNF.ImpureType.float32,
  LCNF.ImpureType.float, LCNF.ImpureType.object, LCNF.ImpureType.tobject,
  LCNF.ImpureType.tagged, LCNF.ImpureType.erased, LCNF.ImpureType.void]

private def testTypes : List Expr :=
  canonicalTypes ++ canonicalTypes.flatMap (fun type =>
    [.const type.constName [.zero], .mdata {} type, .app type (.sort .zero)]) ++
    [.const ``Nat [], .const `Example.UInt8 [], .sort .zero, .bvar 0,
      .fvar ⟨`x⟩, .mvar ⟨`x⟩, .lit (.natVal 8),
      .lam `x (.sort .zero) (.bvar 0) .default,
      .lam `y (.sort .zero) (.bvar 0) .implicit]

private def payloads : List UInt64 :=
  [0, 0x123456789abcdef0, UInt64.ofNat maxTaggedPayload,
    UInt64.ofNat (maxTaggedPayload + 1), 0xffffffffffffffff]

private def sameResult : Except RuntimeFault Value → Except RuntimeFault Value → Bool
  | .ok left, .ok right => left == right
  | .error left, .error right => left == right
  | _, _ => false

#guard testTypes.all fun left => testTypes.all fun right =>
  beqScalarType left right == left.eqv right

#guard testTypes.all fun type => payloads.all fun payload =>
  sameResult (scalarFromType type payload) (legacyScalarFromType type payload)

#guard testTypes.all fun type => payloads.all fun payload =>
  boxUsesTaggedRepresentation type payload == legacyBoxUsesTaggedRepresentation type payload

#guard testTypes.all fun type => payloads.all fun payload =>
  sameResult (unbox {} type (.object (.tagged payload))) (legacyUnboxTagged type payload)

#guard_msgs (drop info) in
#check fun (type : Expr) =>
  (rfl : (type == LCNF.ImpureType.uint8) = beqScalarType type LCNF.ImpureType.uint8)

#guard_msgs (drop info) in
#check (rfl : (LCNF.ImpureType.float == LCNF.ImpureType.uint8) =
  LCNF.ImpureType.float.eqv LCNF.ImpureType.uint8)

/-- info: 'Fir.LeanIR.Impure.scalarFromType_uint8' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_uint8

/-- info: 'Fir.LeanIR.Impure.scalarFromType_uint16' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_uint16

/-- info: 'Fir.LeanIR.Impure.scalarFromType_uint32' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_uint32

/-- info: 'Fir.LeanIR.Impure.scalarFromType_uint64' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_uint64

/-- info: 'Fir.LeanIR.Impure.scalarFromType_usize' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_usize

/-- info: 'Fir.LeanIR.Impure.scalarFromType_float32' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_float32

/-- info: 'Fir.LeanIR.Impure.scalarFromType_float' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_float

/-- info: 'Fir.LeanIR.Impure.scalarFromType_object' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_object

/-- info: 'Fir.LeanIR.Impure.scalarFromType_tobject' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_tobject

/-- info: 'Fir.LeanIR.Impure.scalarFromType_tagged' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_tagged

/-- info: 'Fir.LeanIR.Impure.scalarFromType_erased' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_erased

/-- info: 'Fir.LeanIR.Impure.scalarFromType_void' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms scalarFromType_void

/-- info: 'Fir.LeanIR.Impure.boxUsesTaggedRepresentation_uint8' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms boxUsesTaggedRepresentation_uint8

/-- info: 'Fir.LeanIR.Impure.boxUsesTaggedRepresentation_uint16' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms boxUsesTaggedRepresentation_uint16

/-- info: 'Fir.LeanIR.Impure.boxUsesTaggedRepresentation_uint32' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms boxUsesTaggedRepresentation_uint32

/-- info: 'Fir.LeanIR.Impure.boxUsesTaggedRepresentation_uint64' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms boxUsesTaggedRepresentation_uint64

/-- info: 'Fir.LeanIR.Impure.boxUsesTaggedRepresentation_usize' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms boxUsesTaggedRepresentation_usize

/-- info: 'Fir.LeanIR.Impure.boxUsesTaggedRepresentation_float32' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms boxUsesTaggedRepresentation_float32

/-- info: 'Fir.LeanIR.Impure.boxUsesTaggedRepresentation_float' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms boxUsesTaggedRepresentation_float

/-- info: 'Fir.LeanIR.Impure.unbox_tagged_uint8' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms unbox_tagged_uint8

/-- info: 'Fir.LeanIR.Impure.unbox_tagged_uint16' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms unbox_tagged_uint16

/-- info: 'Fir.LeanIR.Impure.unbox_tagged_uint32' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms unbox_tagged_uint32

/-- info: 'Fir.LeanIR.Impure.unbox_tagged_uint64' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms unbox_tagged_uint64

/-- info: 'Fir.LeanIR.Impure.unbox_tagged_usize' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms unbox_tagged_usize

/-- info: 'Fir.LeanIR.Impure.unbox_tagged_float32' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms unbox_tagged_float32

/-- info: 'Fir.LeanIR.Impure.unbox_tagged_float' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms unbox_tagged_float

end Fir.LeanIR.RuntimeCanonicalTests
