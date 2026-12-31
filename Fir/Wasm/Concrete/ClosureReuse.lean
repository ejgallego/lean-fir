module

public import Fir.Wasm.Concrete.ClosureRuntime
public import Fir.Wasm.Concrete.SpecHeapReuse

/-!
# Closure application with released blocks

The emitted helpers release the block of an exclusive closure at the last projection, and the allocator
then gives it to the next object of its size. Until then the projections read the captures from the block.
Here the hosted model takes the same steps call by call, so that both can have the same bytes and the
same list of released blocks after each of them.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Wasm.Concrete

/-- The number of projections that follow a successful match: the captures that are not erased. -/
def projectedCaptures (kinds : Array AbiKind) : Nat :=
  kinds.foldl (init := 0) fun count kind => if kind == .erased then count else count + 1

/-- `takeClosureApplication` with the list of released blocks, and the number of projections to come.
An exclusive closure is released at once only if no projection follows. Otherwise its count becomes
zero and its header stays live, because the projections still read the block. -/
def beginApplicationIn (r : MemoryState × ReleasedBlockIndex) (dispatch : ClosureDispatchTable)
    (descriptors : ClosureDescriptorTable) (object : Word32) :
    Except ConcreteError ((MemoryState × ReleasedBlockIndex) × ClosureApplication × Nat) := do
  let metadata ← readClosureMetadata r.1 dispatch descriptors object
  let (state, application) ← takeClosureApplication r.1 dispatch descriptors object
  let remaining := projectedCaptures metadata.captureKinds
  if metadata.header.persistent || metadata.header.refCount != 1 then
    return ((state, r.2), application, remaining)
  if remaining = 0 then
    return ((state, r.2.free object metadata.header), application, 0)
  let state ← writeLiveHeader r.1 object { metadata.header with refCount := 0 }
  return ((state, r.2), application, remaining)

/-- The end of the last projection. A closure whose count is zero was exclusive at the match, so its
block is released now. A persistent closure also has the count zero, but it stays. -/
def finishApplicationIn (r : MemoryState × ReleasedBlockIndex) (object : Word32) :
    Except ConcreteError (MemoryState × ReleasedBlockIndex) := do
  let header ← liftMemory <| r.1.readLiveHeader object
  if header.persistent || header.refCount != 0 then
    return r
  deleteIn r object

/-- What a projection of the emitted code finds: a live closure header, a block apart from the released
ones, and the captures of the snapshot in its slots. -/
def ClosureApplication.Ready (application : ClosureApplication) (state : MemoryState) (blocks : ReleasedBlockIndex) : Prop :=
  ∃ header, readClosureHeader state application.object = .ok header ∧
    (∀ b ∈ blocks, SpecHeap.Apart b ⟨application.object, header.allocationBytes.toNat⟩) ∧
    readClosureCaptures state application.object 0 application.captureKinds.toList = .ok application.captures.toList

end Fir.Wasm.Concrete
