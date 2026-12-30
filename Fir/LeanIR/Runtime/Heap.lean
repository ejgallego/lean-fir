module

public import Fir.LeanIR.Runtime.Model

/-!
# Executable heap operations, reference counts and closure application
-/

@[expose] public section

namespace Fir.LeanIR.Impure

open Lean

def replaceCell : Heap → Location → HeapCell → Option Heap
  | [], _, _ => none
  | (candidate, current) :: rest, location, replacement =>
      if candidate == location then
        some ((candidate, replacement) :: rest)
      else
        ((candidate, current) :: ·) <$> replaceCell rest location replacement

def getLiveCell (runtime : RuntimeState) (location : Location) :
    Except RuntimeFault HeapCell :=
  match findCell? runtime.heap location with
  | some cell => if cell.live then .ok cell else .error (.deadObject location)
  | none => .error (.deadObject location)

def setCell (runtime : RuntimeState) (location : Location) (cell : HeapCell) :
    Except RuntimeFault RuntimeState :=
  match replaceCell runtime.heap location cell with
  | some heap => .ok { runtime with heap }
  | none => .error (.deadObject location)

def alloc (runtime : RuntimeState) (object : HeapObject) (persistent := false) :
    RuntimeState × ObjectRef :=
  let location := runtime.nextLocation
  let cell : HeapCell := { object, persistent, rc := if persistent then 0 else 1 }
  ({ runtime with
      heap := (location, cell) :: runtime.heap
      nextLocation := location + 1 },
    .heap location)

def HeapObject.ownedValues : HeapObject → Array Value
  | .ctor object => object.objectFields
  | .closure _ _ fixed => fixed
  | .boxed _ value => #[value]
  | .array elements _ => elements
  | .string _ | .natural _ | .integer _ | .byteArray _ | .opaque _ => #[]

/-- Mark one live heap object and its reachable object graph persistent.

The cell is marked before its owned fields are traversed, so revisiting a
cycle is a no-op. The heap length bounds every simple path through live cells;
the explicit fuel makes that bound proof-visible without changing the total
runtime operation into a possible fault. -/
def markPersistentLocationFuel : Nat → Heap → Location → Heap
  | 0, heap, _ => heap
  | fuel + 1, heap, location =>
      match findCell? heap location with
      | some cell =>
          if !cell.live || cell.persistent then
            heap
          else
            match replaceCell heap location
                { cell with rc := 0, persistent := true } with
            | none => heap
            | some heap =>
                cell.object.ownedValues.foldl (init := heap)
                  fun heap value =>
                    match value with
                    | .object (.heap child) =>
                        markPersistentLocationFuel fuel heap child
                    | _ => heap
      | none => heap

/-- Mirror Lean's `lean_mark_persistent`: heap objects reachable from the
value become live process-lifetime roots with reference count zero. Immediate
and non-object values require no heap transition. -/
def RuntimeState.markPersistent (runtime : RuntimeState) : Value → RuntimeState
  | .object (.heap location) =>
      { runtime with heap :=
          markPersistentLocationFuel (runtime.heap.length + 1) runtime.heap location }
  | _ => runtime

def insertGlobal (globals : Globals) (name : Name) (value : Value) : Globals :=
  (name, value) :: globals.filter fun entry => entry.fst != name

def RuntimeState.setGlobal (runtime : RuntimeState) (name : Name) (value : Value) : RuntimeState :=
  let runtime := runtime.markPersistent value
  { runtime with globals := insertGlobal runtime.globals name value }

def Value.objectReference? : Value → Option ObjectRef
  | .object reference => some reference
  | _ => none

def incLocation (runtime : RuntimeState) (location amount : Nat) :
    Except RuntimeFault RuntimeState := do
  let cell ← getLiveCell runtime location
  if cell.persistent then
    return runtime
  setCell runtime location { cell with rc := cell.rc + amount }

/-- Proof-visible recursive decrement. Every nested release consumes one unit
of depth; siblings reuse the remaining depth while threading heap updates. -/
def decLocationFuel : Nat → RuntimeState → Location → Except RuntimeFault RuntimeState
  | 0, _, _ => .error (.malformed "reference-count release fuel exhausted")
  | fuel + 1, runtime, location => do
      let cell ← getLiveCell runtime location
      if cell.persistent then
        return runtime
      if cell.rc = 0 then
        throw (.referenceCountUnderflow location)
      if cell.rc > 1 then
        setCell runtime location { cell with rc := cell.rc - 1 }
      else
        let runtime ← setCell runtime location { cell with rc := 0, live := false }
        cell.object.ownedValues.foldlM (init := runtime) fun runtime value =>
          match value with
          | .object (.heap child) => decLocationFuel fuel runtime child
          | _ => .ok runtime

/-- The heap length bounds the depth of any successful release chain: a
visited cell is marked dead before its children, so a cycle faults rather than
revisiting a live node. -/
def decLocation (runtime : RuntimeState) (location : Location) :
    Except RuntimeFault RuntimeState :=
  decLocationFuel (runtime.heap.length + 1) runtime location

def incValue (runtime : RuntimeState) (value : Value) (amount : Nat) (check : Bool) :
    Except RuntimeFault RuntimeState :=
  match value with
  | .object (.heap location) => incLocation runtime location amount
  | .object (.tagged _) => if check then .ok runtime else .error .expectedHeapReference
  | _ => .error .expectedObject

/-- Retain one ownership unit when a runtime object transfers an owned field.
Unlike the final-LCNF `inc` instruction, Lean's internal object operation is a
no-op for non-heap values. -/
def retainOwnedValue (runtime : RuntimeState) : Value → Except RuntimeFault RuntimeState
  | .object (.heap location) => incLocation runtime location 1
  | _ => .ok runtime

/--
Consume one reference to a closure and expose its fixed arguments with one
owned reference each, matching Lean's `lean_apply_*` ownership boundary.

An exclusive closure transfers its fixed arguments and is freed without
recursively releasing them. A shared closure keeps its remaining owned fixed
arguments, so the application retains each fixed argument before it runs.
Persistent closures and their recursively persistent captures need no update.
-/
def takeClosureApplication (runtime : RuntimeState) (location : Location) :
    Except RuntimeFault (RuntimeState × Name × Nat × Array Value) := do
  let cell ← getLiveCell runtime location
  let .closure function arity fixed := cell.object | throw .expectedClosure
  if cell.persistent then
    return (runtime, function, arity, fixed)
  if cell.rc = 0 then
    throw (.referenceCountUnderflow location)
  if cell.rc = 1 then
    let runtime ← setCell runtime location { cell with rc := 0, live := false }
    return (runtime, function, arity, fixed)
  let runtime ← setCell runtime location { cell with rc := cell.rc - 1 }
  let runtime ← fixed.foldlM (init := runtime) retainOwnedValue
  return (runtime, function, arity, fixed)

def decValueOnce (runtime : RuntimeState) (value : Value) (check : Bool) :
    Except RuntimeFault RuntimeState :=
  match value with
  | .object (.heap location) => decLocation runtime location
  | .object (.tagged _) => if check then .ok runtime else .error .expectedHeapReference
  | _ => .error .expectedObject

def decValue (runtime : RuntimeState) (value : Value) (amount : Nat) (check : Bool) :
    Except RuntimeFault RuntimeState :=
  List.replicate amount value |>.foldlM (init := runtime) fun runtime value =>
    decValueOnce runtime value check

/--
Delete one compiler-owned heap object without recursively releasing its fields.

`ExpandResetReuse` passes `.erased` as the failed-reset token and may retain a
rewritten `del` on that path. Lean's native `lean_del_object` treats that zero
sentinel as a no-op. This is an operation-specific exception: tagged objects,
scalars, and reuse tokens remain invalid delete operands.
 -/
def deleteValue (runtime : RuntimeState) (value : Value) : Except RuntimeFault RuntimeState :=
  match value with
  | .erased => .ok runtime
  | .object (.heap location) => do
      let cell ← getLiveCell runtime location
      setCell runtime location { cell with rc := 0, live := false }
  | _ => .error .expectedHeapReference

end Fir.LeanIR.Impure
