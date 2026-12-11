import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.UnifiedExternalInputs
import FirBlueprint.Targets.NatAdd

/-! Executable source-side metering for supported unified external calls.
The meter inspects only the pre-call runtime and argument values. -/

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm.Concrete
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets (NatArgument)
open private externalNat from Fir.Validation.LCNF
open private FirBlueprint.Targets.NatArgument.decode FirBlueprint.Targets.NatArgument.of_decode from FirBlueprint.Targets.NatAdd

namespace FirBlueprint.Targets.UnifiedFragment

private def meterRequest (name : Name) (args : Array Value) : ExternalRequest :=
  { name, paramTypes := #[], resultType := .sort .zero, args }

private def naturalValue? (runtime : RuntimeState) (name : Name) (value : Value) : Option Nat :=
  (externalNat (meterRequest name #[value]) runtime value).toOption

private theorem naturalValue?_iff {runtime : RuntimeState} {name : Name}
    {value : Value} {natural : Nat} :
    naturalValue? runtime name value = some natural ↔ NatArgument runtime value natural := by
  let request := meterRequest name #[value]
  constructor
  · intro measured
    apply FirBlueprint.Targets.NatArgument.of_decode request
    change (externalNat request runtime value).toOption = some natural at measured
    cases h : externalNat request runtime value <;> simp_all [Except.toOption]
  · intro input
    change (externalNat request runtime value).toOption = some natural
    rw [FirBlueprint.Targets.NatArgument.decode request input]
    rfl

private def liveArrayData? (runtime : RuntimeState) (location : Location) :
    Option (HeapCell × Array Value × Nat) :=
  match findCell? runtime.heap location with
  | none => none
  | some cell =>
    match cell.object with
    | .array elements capacity =>
      if cell.live && decide (elements.size ≤ capacity) then some (cell, elements, capacity)
      else none
    | _ => none

private theorem liveArrayData?_iff {runtime : RuntimeState} {location : Location}
    {cell : HeapCell} {elements : Array Value} {capacity : Nat} :
    liveArrayData? runtime location = some (cell, elements, capacity) ↔
      LiveArray runtime location cell elements capacity := by
  constructor
  · intro measured
    unfold liveArrayData? at measured
    split at measured
    · contradiction
    · rename_i actual found
      split at measured
      · rename_i fields cap object
        split at measured
        · rename_i ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
          cases measured
          exact ⟨found, ok.1, object, ok.2⟩
        · contradiction
      · contradiction
  · rintro ⟨found, live, object, size⟩
    simp [liveArrayData?, found, object, live, size]

private def objectRetainFits? (runtime : RuntimeState) (value : Value) : Bool :=
  match value with
  | .object (.tagged _) => true
  | .object (.heap location) =>
    match findCell? runtime.heap location with
    | none => false
    | some cell => cell.live && decide (cell.rc + 1 < UInt32.size)
  | _ => false

private theorem objectRetainFits?_iff {runtime : RuntimeState} {value : Value} :
    objectRetainFits? runtime value = true ↔
      (∃ reference : ObjectRef, value = .object reference) ∧ RetainFits runtime value := by
  cases value <;> simp [objectRetainFits?, RetainFits]
  case object ref =>
    cases ref with
    | tagged => simp
    | heap loc =>
      cases found : findCell? runtime.heap loc <;> simp [found]

/-- Return the allocation charge for a supported external call exactly when
its source operands and current runtime satisfy the independent input rules. -/
def externalCharge? (runtime : RuntimeState) (name : Name) (values : Array Value) : Option Nat :=
  match NatOperation.ofName name with
  | some operation =>
    match values.toList with
    | [left, right] =>
      match naturalValue? runtime name left, naturalValue? runtime name right with
      | some leftNat, some rightNat =>
        some (naturalBytes (NatOperation.evaluate operation leftNat rightNat))
      | _, _ => none
    | _ => none
  | none =>
    match name, values.toList with
    | ``Array.emptyWithCapacity, [.erased, capacityValue] =>
      (naturalValue? runtime name capacityValue).map residentArrayAllocationBytes
    | ``Array.push, [.erased, .object (.heap location), _] =>
      match liveArrayData? runtime location with
      | some (cell, elements, capacity) =>
        if !cell.persistent && cell.rc == 1 && decide (elements.size < capacity) then some 0
        else none
      | none => none
    | ``Array.size, [.erased, .object (.heap location)] =>
      match liveArrayData? runtime location with
      | some (_, elements, _) => some (naturalAllocationBytes elements.size)
      | none => none
    | ``Array.get!Internal, [.erased, fallback, .object (.heap location), indexValue] =>
      match liveArrayData? runtime location, naturalValue? runtime name indexValue with
      | some (_, elements, _), some index =>
        if objectRetainFits? runtime (elements[index]?.getD fallback) then some 0 else none
      | _, _ => none
    | _, _ => none

/-- Executable metering is equivalent to the declarative external-input
relation, including the full Array shape, mutation, and retain conditions. -/
theorem externalCharge?_iff {runtime : RuntimeState} {name : Name}
    {values : Array Value} {cost : Nat} :
    externalCharge? runtime name values = some cost ↔ ExternalInputs runtime name values cost := by
  constructor
  · intro measured
    obtain ⟨xs⟩ := values
    simp only [externalCharge?] at measured
    split at measured
    · rename_i op recognized
      split at measured
      · split at measured
        · rename_i l r lhs rhs
          cases measured
          exact .nat recognized (naturalValue?_iff.mp lhs) (naturalValue?_iff.mp rhs)
        · contradiction
      · contradiction
    · split at measured
      · obtain ⟨_, cap, rfl⟩ := Option.map_eq_some_iff.mp measured
        exact .empty (naturalValue?_iff.mp cap)
      · split at measured
        · rename_i cell elements capacity live
          split at measured
          · rename_i ok
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
            cases measured
            exact .push (liveArrayData?_iff.mp live) ok.1.1 ok.1.2 ok.2
          · contradiction
        · contradiction
      · split at measured
        · rename_i cell elements capacity live
          cases measured
          exact .size (liveArrayData?_iff.mp live)
        · contradiction
      · split at measured
        · rename_i cell elements capacity index live idx
          split at measured
          · rename_i ok
            cases measured
            obtain ⟨obj, fits⟩ := objectRetainFits?_iff.mp ok
            exact .get (liveArrayData?_iff.mp live) (naturalValue?_iff.mp idx) fits obj
          · contradiction
        · contradiction
      · contradiction
  · intro input
    cases input with
    | nat operation leftInput rightInput =>
      simp [externalCharge?, operation,
        naturalValue?_iff.mpr leftInput, naturalValue?_iff.mpr rightInput]
    | empty capacityInput =>
      simp [externalCharge?, NatOperation.ofName, naturalValue?_iff.mpr capacityInput]
    | push array ordinary unique spare =>
      simp [externalCharge?, NatOperation.ofName, liveArrayData?_iff.mpr array, ordinary, unique, spare]
    | size array =>
      simp [externalCharge?, NatOperation.ofName, liveArrayData?_iff.mpr array]
    | get array indexInput fits objectLike =>
      simp [externalCharge?, NatOperation.ofName, liveArrayData?_iff.mpr array,
        naturalValue?_iff.mpr indexInput, objectRetainFits?_iff.mpr ⟨objectLike, fits⟩]

end FirBlueprint.Targets.UnifiedFragment
