module

public import FirTalos.ConcreteRuntime
public import Fir.Wasm.Concrete.SpecHeapRC

/-!
# Cursor preservation during mutation

The supported write operations and reference-count updates can change
the bytes and released lists. They do not move the heap frontier.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

private theorem writeObjectField_cursor_eq
    {state result : MemoryState} {object field : Word32} {index : Nat}
    (operation : writeObjectField state object index field = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold writeObjectField at operation
  simp only [Bind.bind, Except.bind, pure, Except.pure] at operation
  repeat' split at operation
  all_goals cases operation
  rfl

private theorem writeUSizeField_cursor_eq
    {state result : MemoryState} {object : Word32} {index : Nat} {field : UInt32}
    (operation : writeUSizeField state object index field = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold writeUSizeField at operation
  simp only [Bind.bind, Except.bind, pure, Except.pure] at operation
  repeat' split at operation
  all_goals cases operation
  all_goals rfl

private theorem writeUSizeSlot_cursor_eq
    {state result : MemoryState} {object : Word32} {index : Nat} {field : UInt32}
    (operation : writeUSizeSlot state object index field = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold writeUSizeSlot at operation
  simp only [Bind.bind, Except.bind] at operation
  repeat' split at operation
  all_goals first | exact writeUSizeField_cursor_eq operation | cases operation

private theorem writeScalarUInt8Field_cursor_eq
    {state result : MemoryState} {object : Word32} {index offset : Nat} {field : UInt8}
    (operation : writeScalarUInt8Field state object index offset field = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold writeScalarUInt8Field at operation
  simp only [Bind.bind, Except.bind, pure, Except.pure] at operation
  repeat' split at operation
  all_goals cases operation
  rfl

private theorem writeScalarUInt16Field_cursor_eq
    {state result : MemoryState} {object : Word32} {index offset : Nat} {field : UInt16}
    (operation : writeScalarUInt16Field state object index offset field = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold writeScalarUInt16Field at operation
  simp only [Bind.bind, Except.bind, pure, Except.pure] at operation
  repeat' split at operation
  all_goals cases operation
  rfl

private theorem writeScalarUInt32Field_cursor_eq
    {state result : MemoryState} {object : Word32} {index offset : Nat} {field : UInt32}
    (operation : writeScalarUInt32Field state object index offset field = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold writeScalarUInt32Field at operation
  simp only [Bind.bind, Except.bind, pure, Except.pure] at operation
  repeat' split at operation
  all_goals cases operation
  rfl

private theorem writeScalarUInt64Field_cursor_eq
    {state result : MemoryState} {object : Word32} {index offset : Nat} {field : UInt64}
    (operation : writeScalarUInt64Field state object index offset field = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold writeScalarUInt64Field at operation
  simp only [Bind.bind, Except.bind, pure, Except.pure] at operation
  repeat' split at operation
  all_goals cases operation
  rfl

private theorem writeTag_cursor_eq
    {state result : MemoryState} {object : Word32} {tag : Nat}
    (operation : writeTag state object tag = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold writeTag at operation
  simp only [Bind.bind, Except.bind, pure, Except.pure] at operation
  repeat' split at operation
  all_goals cases operation
  rfl

theorem incrementReference_cursor_eq
    {state result : MemoryState} {object : Word32} {amount : Nat} {check : Bool}
    (operation : incrementReference state object amount check = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold incrementReference at operation
  simp only [Bind.bind, Except.bind, pure, Except.pure] at operation
  repeat' split at operation
  all_goals first | exact SpecHeap.writeLiveHeader_cursor operation | cases operation
  all_goals rfl

theorem objectSetFn_cursor_mono
    (index : Nat) (fieldKind : AbiKind)
    {a a' : Wasm.Store Host} {args vs : List Wasm.Value}
    (returned : (objectSetFn index fieldKind).invoke a args = .Return vs a') :
    a.host.runtime.heap.heapCursor ≤ a'.host.runtime.heap.heapCursor := by
  unfold objectSetFn objectSetStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  rename_i write
  exact (writeObjectField_cursor_eq write).symm.le

theorem usizeSetFn_cursor_mono
    (index : Nat)
    {a a' : Wasm.Store Host} {args vs : List Wasm.Value}
    (returned : (usizeSetFn index).invoke a args = .Return vs a') :
    a.host.runtime.heap.heapCursor ≤ a'.host.runtime.heap.heapCursor := by
  unfold usizeSetFn usizeSetStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  rename_i write
  exact (writeUSizeSlot_cursor_eq write).symm.le

theorem scalarSetFn_cursor_mono
    (slotIndex byteOffset : Nat) (kind : AbiKind)
    {a a' : Wasm.Store Host} {args vs : List Wasm.Value}
    (returned : (scalarSetFn slotIndex byteOffset kind).invoke a args = .Return vs a') :
    a.host.runtime.heap.heapCursor ≤ a'.host.runtime.heap.heapCursor := by
  unfold scalarSetFn scalarSetStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  all_goals
    rename_i write
    first
    | exact (writeScalarUInt8Field_cursor_eq write).symm.le
    | exact (writeScalarUInt16Field_cursor_eq write).symm.le
    | exact (writeScalarUInt32Field_cursor_eq write).symm.le
    | exact (writeScalarUInt64Field_cursor_eq write).symm.le

theorem setTagFn_cursor_mono
    (tag : Nat)
    {a a' : Wasm.Store Host} {args vs : List Wasm.Value}
    (returned : (setTagFn tag).invoke a args = .Return vs a') :
    a.host.runtime.heap.heapCursor ≤ a'.host.runtime.heap.heapCursor := by
  unfold setTagFn setTagStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  rename_i write
  exact (writeTag_cursor_eq write).symm.le

theorem incrementFn_cursor_mono
    (amount : Nat) (check : Bool)
    {a a' : Wasm.Store Host} {args vs : List Wasm.Value}
    (returned : (incrementFn amount check).invoke a args = .Return vs a') :
    a.host.runtime.heap.heapCursor ≤ a'.host.runtime.heap.heapCursor := by
  unfold incrementFn incrementStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  rename_i write
  exact (incrementReference_cursor_eq write).symm.le

end FirTalos.Linking.Headroom
