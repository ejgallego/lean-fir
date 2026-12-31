module

public import Fir.Wasm.ABI
meta import Fir.Wasm.ABI
import all Fir.Wasm.ABI

@[expose] public section

namespace Fir.Wasm.CanonicalAbiTests

open Lean Lean.Compiler

private def canonicalCases : List (Expr × Option AbiKind) := [
  (LCNF.ImpureType.object, some .object),
  (LCNF.ImpureType.tagged, some .tagged),
  (LCNF.ImpureType.tobject, some .tobject),
  (LCNF.ImpureType.erased, some .erased),
  (LCNF.ImpureType.uint8, some .uint8),
  (LCNF.ImpureType.uint16, some .uint16),
  (LCNF.ImpureType.uint32, some .uint32),
  (LCNF.ImpureType.uint64, some .uint64),
  (LCNF.ImpureType.usize, some .usize),
  (LCNF.ImpureType.float32, some .float32),
  (LCNF.ImpureType.float, some .float),
  (LCNF.ImpureType.void, none)]

-- The original comparison order, using Expr.eqv for every candidate.
private def oldAbiKind? (type : Expr) : Except AbiError (Option AbiKind) :=
  match canonicalCases.find? (fun (canonical, _) => type.eqv canonical) with
  | some (_, kind) => .ok kind
  | none => .error (.unsupportedType type)

private def agreesWithExprEqv (type : Expr) : Bool :=
  match abiKind? type, oldAbiKind? type with
  | .ok actual, .ok expected => actual == expected
  | .error (.unsupportedType actual), .error (.unsupportedType expected) =>
      actual.equal expected
  | _, _ => false

#guard canonicalCases.all fun (type, _) => agreesWithExprEqv type

example : abiKind? (.const ``UInt64 []) = .ok (some .uint64) := rfl

-- Compare the exact error payload as well as success or failure.
private def noncanonicalCases : List Expr := [
  .const ``Nat [],
  .const `ABI.UInt64 [],
  .const (.num ``UInt64 0) [],
  .const ``UInt64 [.zero],
  .const `tobj [.param `u],
  .app LCNF.ImpureType.uint64 (.bvar 0),
  .mdata .empty LCNF.ImpureType.object,
  .lam `x LCNF.ImpureType.tobject (.bvar 0) .implicit,
  .forallE `x LCNF.ImpureType.tobject (.bvar 0) .default,
  .letE `x LCNF.ImpureType.uint64 (.lit (.natVal 0)) (.bvar 0) false,
  .bvar 0,
  .fvar ⟨`x⟩,
  .mvar ⟨`m⟩,
  .sort .zero,
  .lit (.natVal 0),
  .proj ``Prod 0 LCNF.ImpureType.tobject]

#guard noncanonicalCases.all agreesWithExprEqv

/-- info: 'Fir.Wasm.abiKind?_object' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_object

/-- info: 'Fir.Wasm.abiKind?_tagged' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_tagged

/-- info: 'Fir.Wasm.abiKind?_tobject' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_tobject

/-- info: 'Fir.Wasm.abiKind?_erased' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_erased

/-- info: 'Fir.Wasm.abiKind?_uint8' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_uint8

/-- info: 'Fir.Wasm.abiKind?_uint16' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_uint16

/-- info: 'Fir.Wasm.abiKind?_uint32' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_uint32

/-- info: 'Fir.Wasm.abiKind?_uint64' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_uint64

/-- info: 'Fir.Wasm.abiKind?_usize' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_usize

/-- info: 'Fir.Wasm.abiKind?_float32' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_float32

/-- info: 'Fir.Wasm.abiKind?_float' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_float

/-- info: 'Fir.Wasm.abiKind?_void' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms abiKind?_void

end Fir.Wasm.CanonicalAbiTests
