import FirBlueprint.Targets.UnifiedArrayBoundary

/-! Run the one-push export on the two failing branches and on small
successful capacities. The oversized requests fail before allocation. -/

open Lean Elab Command Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.Capacity

run_cmd do
  for cap in [0, 1, 2, 8, 64, firstTooLargeCapacity, maxImmediatePayload] do
    if fit : cap ≤ maxImmediatePayload then
      let some .OutOfFuel := runImmediate 0 cap fit
        | throwError "expected fuel exhaustion at {cap} slots"
      for gas in [1, 64] do
        let some result := runImmediate gas cap fit
          | throwError "could not run the one-push export"
        match result with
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
    else throwError "unexpected non-immediate input"
