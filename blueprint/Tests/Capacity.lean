import FirBlueprint.Targets.UnifiedCapacityRejection

/-! Run the one-push export on the two failing branches and on small
successful capacities. The oversized requests fail before allocation. -/

open Lean Elab Command Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.Capacity

run_cmd do
  let .ok c := checkUnifiedCompilation program
    | throwError "could not compile the one-push export"
  let some idx := c.target.wasmModule.findExport entry.toString
    | throwError "missing one-push export"
  let start := initialStore c.symbolic c.target.wasmModule unifiedProvider
  for cap in [0, 1, 2, 8, 64, firstTooLargeCapacity, maxImmediatePayload] do
    let args := [Wasm.Value.i32 (UInt32.ofNat (2 * cap + 1))]
    match Wasm.run 64 c.target.wasmModule idx start args c.hosts.env with
    | .Success [.i32 3] last =>
      unless (0 < cap && cap < firstTooLargeCapacity) && last.host.failure?.isNone &&
          last.host.runtime.heap.heapCursor == heapBase + residentArrayAllocationBytes cap do
        throwError "wrong successful run with {cap} slots"
    | .Trap last msg =>
      let endAddr := heapBase + residentArrayAllocationBytes cap
      if cap == 0 then
        unless last.host.failure? == some zeroCapacityPushFailure &&
            last.host.runtime.heap.heapCursor == endAddr && last.host.runtime.trace.size == 1 do
          throwError "unexpected zero-capacity failure"
      else
        unless firstTooLargeCapacity ≤ cap &&
            last.host.failure? == some (allocationHostFailure endAddr) &&
            msg == allocationFailureMessage endAddr &&
            last.host.runtime.heap.heapCursor == heapBase && last.host.runtime.trace.isEmpty do
          throwError "wrong allocation failure at {cap} slots"
    | _ => throwError "unexpected one-push result at {cap} slots"
