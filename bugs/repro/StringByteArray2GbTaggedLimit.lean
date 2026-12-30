import Fir.Wasm.Emit.ResidentString
import Fir.Wasm.Emit.ResidentByteArray

/-!
Regression for FIR-BUG-wasm-none-string-bytearray-2gb-tagged-limit.
Check the actual unsigned comparison and marked out-of-memory call. Searching
for the constant 0x80000000 cannot distinguish the two allocator versions.
The execution proofs are in FirTalos.Binary.LinkerStringPosRaw.
-/

open Fir.Wasm Fir.Wasm.Emit

namespace StringByteArray2GbTaggedLimit

private def checksCapacity (fn : Fir.Wasm.Function) : Bool :=
  match fn.params[1]?, fn.body.drop 4 with
  | some (capacity, AbiKind.uint32), .i32Const .uint32 limit :: .localGet arg :: .i32LtU ::
      .ifElse [.call (.declaration trap)] [] :: _ =>
    limit.toNat == Bits32.maxImmediatePayload && arg == capacity && trap == ResidentAllocator.oomTrapName
  | _, _ => false

#guard ResidentContainerLayout.maxContainerBytes == Bits32.maxImmediatePayload
#guard ResidentString.utf8ByteSizeFunction.results == #[.tagged]
#guard ResidentByteArray.sizeFunction.results == #[.tagged]
#guard checksCapacity ResidentString.allocateCapacityFunction
#guard checksCapacity ResidentByteArray.allocateFunction
#guard ResidentByteArray.sharedGrowthCapacity (2 ^ 30 - 1) == 2 ^ 31 - 2
#guard ResidentByteArray.sharedGrowthCapacity (2 ^ 30) == Bits32.maxImmediatePayload

end StringByteArray2GbTaggedLimit
