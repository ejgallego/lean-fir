module

public import FirTalos.ConcreteRuntime
public import Fir.Wasm.Concrete.ClosureReuse

/-!
# Host functions that reuse released blocks

These functions differ from those in `ConcreteRuntime` in two ways. An
allocation takes the first released block of its exact size, and a release adds
its blocks to the list. The emitted allocator does the same, so both runs give
the same addresses.

The two operations of a closure application follow the emitted helpers call by
call. A match on an exclusive closure keeps the block until the last projection.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Concrete
open Fir.Wasm Fir.Wasm.Concrete

/-- Replace the heap and the released blocks. -/
def setHeap (store : Wasm.Store Host) (heap : MemoryState) (blocks : ReleasedBlockIndex) : Wasm.Store Host :=
  replaceHeap store { heap with released := blocks }

def allocStep (op : MemoryState → Except ConcreteError (MemoryState × Word32)) (store : Wasm.Store Host) :
    Wasm.HostResult Host :=
  match allocateIn op store.host.runtime.heap.released store.host.runtime.heap with
  | .ok (heap, blocks, word) => .Return [.i32 (UInt32.ofNat word.value)] (setHeap store heap blocks)
  | .error failure => trap store (.runtime failure.toTrap)

def releaseStep (op : MemoryState × ReleasedBlockIndex → Except ConcreteError (MemoryState × ReleasedBlockIndex))
    (store : Wasm.Store Host) : Wasm.HostResult Host :=
  match op (store.host.runtime.heap, store.host.runtime.heap.released) with
  | .ok (heap, blocks) => .Return [] (setHeap store heap blocks)
  | .error failure => trap store (.runtime failure.toTrap)

def naturalLiteralReuse (value : Nat) (store : Wasm.Store Host) (args : List Wasm.Value) : Wasm.HostResult Host :=
  let store := clearFailure store
  match args with
  | [] => allocStep (allocateNatural · value) store
  | args => trap store (.arityMismatch 0 args.length)

def stringLiteralReuse (value : String) (store : Wasm.Store Host) (args : List Wasm.Value) : Wasm.HostResult Host :=
  let store := clearFailure store
  match args with
  | [] => allocStep (allocateString · value) store
  | args => trap store (.arityMismatch 0 args.length)

def allocCtorReuse (info : Lean.Compiler.LCNF.CtorInfo) (fieldKinds : Array AbiKind)
    (store : Wasm.Store Host) (args : List Wasm.Value) : Wasm.HostResult Host :=
  let store := clearFailure store
  if args.length = fieldKinds.size then
    match decodeConstructorWords 0 args with
    | .ok fields => allocStep (allocateConstructor · info fields.toArray) store
    | .error failure => trap store failure
  else
    trap store (.arityMismatch fieldKinds.size args.length)

def partialApplyReuse (function : Lean.Name) (arity fixed : Nat) (fieldKinds : Array AbiKind)
    (store : Wasm.Store Host) (args : List Wasm.Value) : Wasm.HostResult Host :=
  let store := clearFailure store
  if args.length = fixed then
    match decodePhysicalLanes 0 fieldKinds.toList args with
    | .ok captures =>
        allocStep (allocateClosure · store.host.closureDispatch store.host.closureDescriptors function arity
          fieldKinds captures.toArray) store
    | .error failure => trap store failure
  else
    trap store (.arityMismatch fixed args.length)

def boxReuse (kind : BoxedScalarKind) (store : Wasm.Store Host) (args : List Wasm.Value) : Wasm.HostResult Host :=
  let store := clearFailure store
  match args with
  | [physical] =>
      match decodeBoxedScalar kind physical with
      | .ok scalar => allocStep (boxScalar · scalar) store
      | .error failure => trap store failure
  | args => trap store (.arityMismatch 1 args.length)

def decrementReuse (amount : Nat) (check : Bool) (store : Wasm.Store Host) (args : List Wasm.Value) :
    Wasm.HostResult Host :=
  let store := clearFailure store
  match args with
  | [.i32 bits] => releaseStep (releaseMany · (Word32.ofUInt32 bits) amount check store.host.closureDescriptors) store
  | [_] => trap store (.laneMismatch 0 .i32)
  | args => trap store (.arityMismatch 1 args.length)

def deleteReuse (store : Wasm.Store Host) (args : List Wasm.Value) : Wasm.HostResult Host :=
  let store := clearFailure store
  match args with
  | [.i32 bits] => releaseStep (deleteIn · (Word32.ofUInt32 bits)) store
  | [_] => trap store (.laneMismatch 0 .i32)
  | args => trap store (.arityMismatch 1 args.length)

/-- A test of a closure. A match takes the captures and starts the application. It traps if the
projections of an earlier match are still to come, because the emitted code has room for one application. -/
def closureMatchesReuse (function : Lean.Name) (arity fixed : Nat) (store : Wasm.Store Host) (args : List Wasm.Value) :
    Wasm.HostResult Host :=
  let store := clearFailure store
  match args with
  | [.i32 bits] =>
      match closureMatches store.host.runtime.heap store.host.closureDispatch store.host.closureDescriptors
          (Word32.ofUInt32 bits) function arity fixed with
      | .ok matched =>
          if matched == 0 then .Return [.i32 matched] store
          else if store.host.closureRemaining ≠ 0 then
            trap store (.runtime (ConcreteError.target .closureMetadataMismatch).toTrap)
          else
            match beginApplicationIn (store.host.runtime.heap, store.host.runtime.heap.released)
                store.host.closureDispatch store.host.closureDescriptors (Word32.ofUInt32 bits) with
            | .ok ((heap, blocks), application, remaining) =>
                let store := setHeap store heap blocks
                .Return [.i32 matched] { store with host := { store.host with
                  closureApplication? := some application, closureRemaining := remaining } }
            | .error failure => trap store (.runtime failure.toTrap)
      | .error failure => trap store (.runtime failure.toTrap)
  | [_] => trap store (.laneMismatch 0 .i32)
  | args => trap store (.arityMismatch 1 args.length)

/-- One projection of the application in progress. The last one finishes the application. -/
def closureProjReuse (function : Lean.Name) (arity fixed index : Nat) (kind : AbiKind) (store : Wasm.Store Host)
    (args : List Wasm.Value) : Wasm.HostResult Host :=
  let store := clearFailure store
  match args with
  | [.i32 bits] =>
      match store.host.closureApplication?, store.host.closureRemaining with
      | some application, remaining + 1 =>
          match application.project (Word32.ofUInt32 bits) function arity fixed index kind with
          | .ok lane =>
              let store := { store with host := { store.host with closureRemaining := remaining } }
              if remaining = 0 then
                match finishApplicationIn (store.host.runtime.heap, store.host.runtime.heap.released)
                    (Word32.ofUInt32 bits) with
                | .ok (heap, blocks) => .Return [physicalOfLane lane] (setHeap store heap blocks)
                | .error failure => trap store (.runtime failure.toTrap)
              else .Return [physicalOfLane lane] store
          | .error failure => trap store (.runtime failure.toTrap)
      | _, _ => trap store (.runtime (ConcreteError.target .closureMetadataMismatch).toTrap)
  | [_] => trap store (.laneMismatch 0 .i32)
  | args => trap store (.arityMismatch 1 args.length)

end FirTalos.Concrete
