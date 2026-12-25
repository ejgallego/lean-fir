import FirTalos.ConcreteRuntime
import Fir.Wasm.Concrete.SpecHeapReuse

/-!
# Host functions that reuse released blocks

These functions differ from those in `ConcreteRuntime` in two ways. An
allocation takes the first released block of its exact size, and a release adds
its blocks to the list. The emitted allocator does the same, so both runs give
the same addresses.
-/

set_option autoImplicit false
namespace FirTalos.Concrete
open Fir.Wasm Fir.Wasm.Concrete

/-- Replace the heap and the released blocks. -/
def setHeap (store : Wasm.Store Host) (heap : MemoryState) (blocks : ReleasedBlockIndex) : Wasm.Store Host :=
  { replaceHeap store heap with host := { (replaceHeap store heap).host with blocks } }

def allocStep (op : MemoryState → Except ConcreteError (MemoryState × Word32)) (store : Wasm.Store Host) :
    Wasm.HostResult Host :=
  match allocateIn op store.host.blocks store.host.runtime.heap with
  | .ok (heap, blocks, word) => .Return [.i32 (UInt32.ofNat word.value)] (setHeap store heap blocks)
  | .error failure => trap store (.runtime failure.toTrap)

def releaseStep (op : MemoryState × ReleasedBlockIndex → Except ConcreteError (MemoryState × ReleasedBlockIndex))
    (store : Wasm.Store Host) : Wasm.HostResult Host :=
  match op (store.host.runtime.heap, store.host.blocks) with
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

/-- An external host may put new objects anywhere outside the live ones, also
in released blocks. With reuse, such a call therefore forgets the blocks. -/
def forgetting : Bool → Wasm.HostFn Host → Wasm.HostFn Host
  | false, f => f
  | true, f => { f with invoke := fun store args => f.invoke { store with host := { store.host with blocks := [] } } args }

@[simp] theorem forgetting_false (f : Wasm.HostFn Host) : forgetting false f = f := rfl

end FirTalos.Concrete
