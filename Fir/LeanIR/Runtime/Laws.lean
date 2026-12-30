module

public import Fir.LeanIR.Runtime.Execution
import Fir.LeanIR.CoreBodies

/-!
# Environment, scalar boxing and release laws
-/

@[expose] public section

namespace Fir.LeanIR.Impure

open Lean
open Lean.Compiler

@[simp] theorem lookup_bind_self (env : Env) (fvarId : FVarId) (value : Value) :
    lookup (bind env fvarId value) fvarId = some value := by
  cases fvarId
  simp [bind, lookup]

open CoreBodies in
/-- Evaluate a function that selects a case by comparing named impure types. -/
local macro "eval_impure_type" "[" functions:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [$functions,*, beqScalarType, isScalar_uint8, isScalar_uint16, isScalar_uint32,
      isScalar_uint64, isScalar_usize, isScalar_float32, isScalar_float,
      isScalar_object, isScalar_tobject, isScalar_tagged, isScalar_erased, isScalar_void,
      isObj_object, isObj_tobject, isObj_tagged, isObj_void, isObj_erased]
    simp only [LCNF.ImpureType.uint8, LCNF.ImpureType.uint16, LCNF.ImpureType.uint32,
      LCNF.ImpureType.uint64, LCNF.ImpureType.usize, LCNF.ImpureType.float32,
      LCNF.ImpureType.float, LCNF.ImpureType.object, LCNF.ImpureType.tobject,
      LCNF.ImpureType.tagged, LCNF.ImpureType.erased, LCNF.ImpureType.void,
      constName_const, name_beq_str, name_beq_anonymous]
    rfl))

theorem scalarFromType_uint8 (payload : UInt64) :
    scalarFromType LCNF.ImpureType.uint8 payload = .ok (.scalar (.uint8 payload.toUInt8)) := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_uint16 (payload : UInt64) :
    scalarFromType LCNF.ImpureType.uint16 payload = .ok (.scalar (.uint16 payload.toUInt16)) := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_uint32 (payload : UInt64) :
    scalarFromType LCNF.ImpureType.uint32 payload = .ok (.scalar (.uint32 payload.toUInt32)) := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_uint64 (payload : UInt64) :
    scalarFromType LCNF.ImpureType.uint64 payload = .ok (.scalar (.uint64 payload)) := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_usize (payload : UInt64) :
    scalarFromType LCNF.ImpureType.usize payload = .ok (.usize payload) := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_float32 (payload : UInt64) :
    scalarFromType LCNF.ImpureType.float32 payload =
      .error (.malformed "unbox has an unknown scalar result type") := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_float (payload : UInt64) :
    scalarFromType LCNF.ImpureType.float payload =
      .error (.malformed "unbox has an unknown scalar result type") := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_object (payload : UInt64) :
    scalarFromType LCNF.ImpureType.object payload =
      .error (.malformed "unbox has an unknown scalar result type") := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_tobject (payload : UInt64) :
    scalarFromType LCNF.ImpureType.tobject payload =
      .error (.malformed "unbox has an unknown scalar result type") := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_tagged (payload : UInt64) :
    scalarFromType LCNF.ImpureType.tagged payload =
      .error (.malformed "unbox has an unknown scalar result type") := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_erased (payload : UInt64) :
    scalarFromType LCNF.ImpureType.erased payload =
      .error (.malformed "unbox has an unknown scalar result type") := by
  eval_impure_type [scalarFromType]

theorem scalarFromType_void (payload : UInt64) :
    scalarFromType LCNF.ImpureType.void payload =
      .error (.malformed "unbox has an unknown scalar result type") := by
  eval_impure_type [scalarFromType]

theorem boxUsesTaggedRepresentation_uint8 (payload : UInt64) :
    boxUsesTaggedRepresentation LCNF.ImpureType.uint8 payload =
      decide (payload.toNat ≤ maxTaggedPayload) := by
  eval_impure_type [boxUsesTaggedRepresentation]

theorem boxUsesTaggedRepresentation_uint16 (payload : UInt64) :
    boxUsesTaggedRepresentation LCNF.ImpureType.uint16 payload =
      decide (payload.toNat ≤ maxTaggedPayload) := by
  eval_impure_type [boxUsesTaggedRepresentation]

theorem boxUsesTaggedRepresentation_uint32 (payload : UInt64) :
    boxUsesTaggedRepresentation LCNF.ImpureType.uint32 payload = false := by
  eval_impure_type [boxUsesTaggedRepresentation]

theorem boxUsesTaggedRepresentation_uint64 (payload : UInt64) :
    boxUsesTaggedRepresentation LCNF.ImpureType.uint64 payload = false := by
  eval_impure_type [boxUsesTaggedRepresentation]

theorem boxUsesTaggedRepresentation_usize (payload : UInt64) :
    boxUsesTaggedRepresentation LCNF.ImpureType.usize payload = false := by
  eval_impure_type [boxUsesTaggedRepresentation]

theorem boxUsesTaggedRepresentation_float32 (payload : UInt64) :
    boxUsesTaggedRepresentation LCNF.ImpureType.float32 payload = false := by
  eval_impure_type [boxUsesTaggedRepresentation]

theorem boxUsesTaggedRepresentation_float (payload : UInt64) :
    boxUsesTaggedRepresentation LCNF.ImpureType.float payload = false := by
  eval_impure_type [boxUsesTaggedRepresentation]

theorem unbox_tagged_uint8 (runtime : RuntimeState) (payload : UInt64) :
    unbox runtime LCNF.ImpureType.uint8 (.object (.tagged payload)) =
      .ok (.scalar (.uint8 payload.toUInt8)) := by
  eval_impure_type [unbox, scalarFromType]

theorem unbox_tagged_uint16 (runtime : RuntimeState) (payload : UInt64) :
    unbox runtime LCNF.ImpureType.uint16 (.object (.tagged payload)) =
      .ok (.scalar (.uint16 payload.toUInt16)) := by
  eval_impure_type [unbox, scalarFromType]

theorem unbox_tagged_uint32 (runtime : RuntimeState) (payload : UInt64) :
    unbox runtime LCNF.ImpureType.uint32 (.object (.tagged payload)) = .error .expectedScalar := by
  eval_impure_type [unbox, scalarFromType]

theorem unbox_tagged_uint64 (runtime : RuntimeState) (payload : UInt64) :
    unbox runtime LCNF.ImpureType.uint64 (.object (.tagged payload)) = .error .expectedScalar := by
  eval_impure_type [unbox, scalarFromType]

theorem unbox_tagged_usize (runtime : RuntimeState) (payload : UInt64) :
    unbox runtime LCNF.ImpureType.usize (.object (.tagged payload)) = .error .expectedScalar := by
  eval_impure_type [unbox, scalarFromType]

theorem unbox_tagged_float32 (runtime : RuntimeState) (payload : UInt64) :
    unbox runtime LCNF.ImpureType.float32 (.object (.tagged payload)) =
      .error (.malformed "unbox has an unknown scalar result type") := by
  eval_impure_type [unbox, scalarFromType]

theorem unbox_tagged_float (runtime : RuntimeState) (payload : UInt64) :
    unbox runtime LCNF.ImpureType.float (.object (.tagged payload)) =
      .error (.malformed "unbox has an unknown scalar result type") := by
  eval_impure_type [unbox, scalarFromType]

@[simp] theorem releaseResetField_erased (runtime : RuntimeState) :
    releaseResetField runtime .erased = .ok runtime := rfl

/-- A successful constructor lookup through a heap reference exposes the
exact live semantic cell used by the mutation operations. -/
theorem getConstructor_heap_spec
    (effect : getConstructor runtime (.object (.heap location)) =
      .ok (resultLocation, cell, object)) :
    resultLocation = location ∧
      findCell? runtime.heap location = some cell ∧
      cell.live = true ∧
      cell.object = .ctor object := by
  unfold getConstructor at effect
  simp only [Bind.bind, Except.bind] at effect
  generalize foundEq : findCell? runtime.heap location = found at effect
  cases found with
  | none => simp [getLiveCell, foundEq] at effect
  | some foundCell =>
      cases liveEq : foundCell.live with
      | false => simp [getLiveCell, foundEq, liveEq] at effect
      | true =>
          cases objectEq : foundCell.object <;>
            simp [getLiveCell, foundEq, liveEq, objectEq] at effect
          case ctor =>
            cases effect
            exact ⟨rfl, rfl, liveEq, objectEq⟩

end Fir.LeanIR.Impure
