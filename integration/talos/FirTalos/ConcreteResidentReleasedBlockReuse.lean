import Fir.Wasm.Emit.ResidentArray
import Fir.Wasm.Emit.ResidentByteArray
import Fir.Wasm.Concrete.ReleasedBlockReuseCorrectness
import FirTalos.ConcreteResidentAllocator

namespace FirTalos.Concrete.ResidentReleasedBlockReuse

open Fir.Wasm
open Fir.Wasm.Concrete

/-!
# Production released-block reuse attachment

This module attaches W7's reduction-visible payload-link recycler to the
representation-independent W6 contract in
`ReleasedBlockReuseCorrectness`.  It records exact source equations and the
semantic extent facts needed by a future instruction-execution theorem.

It deliberately does not claim that `ResidentAllocatorRel` observes a
nonempty reuse index.  That legacy relation equates every physical byte and
therefore describes the empty-index bump subrelation.  Whole-machine reuse
still needs an indexed/masked memory relation and retirement of the old dead
location from `RefinementWitness` before the address is rebound.
-/

def addressId : Lean.FVarId := ⟨`address⟩

/-- Exact source body of the private recycler.  The payload link is written
before the reserved-prefix head, so a published head always names a linked
candidate.  The early return excludes allocations without a link word. -/
def recyclerSource (frontierIndex : Nat) : List Fir.Wasm.Instruction :=
  [.globalGet frontierIndex .uint32,
    .localSet ResidentAllocator.currentId,
    .localGet addressId,
    .localSet ResidentAllocator.candidateId] ++
  ResidentAllocator.validateCandidateSource ++ [
    .localGet ResidentAllocator.allocationBytesId,
    .i32Const .uint32 (UInt32.ofNat
      Fir.Wasm.Emit.ResidentAllocator.minimumReusableAllocationBytes),
    .i32LtU,
    .ifElse [.ret] []] ++
  Fir.Wasm.Emit.ResidentAllocator.bucketAddressBody
    ResidentAllocator.allocationBytesId ResidentAllocator.bucketAddressId ++ [
    .localGet ResidentAllocator.bucketAddressId,
    .i32Load .uint32 0,
    .localSet ResidentAllocator.nextId,
    .localGet addressId,
    .localGet ResidentAllocator.nextId,
    .i32Store .uint32 (UInt32.ofNat
      Fir.Wasm.Emit.ResidentAllocator.freeListLinkOffset),
    .localGet ResidentAllocator.bucketAddressId,
    .localGet addressId,
    .i32Store .uint32 0,
    .ret]

theorem recycleFunction_shape (frontierIndex : Nat) :
    (Fir.Wasm.Emit.ResidentAllocator.recycleFunction frontierIndex).body =
      recyclerSource frontierIndex := rfl

end FirTalos.Concrete.ResidentReleasedBlockReuse
