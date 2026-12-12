import FirBlueprint.Targets.UnifiedGetComparison

/-! Run the generated Array reader at both sides of the capacity
and reference-count boundaries. The fallback aliases the receiver. -/

open Lean Elab Command Fir.Wasm.Concrete
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.RetainedRead

run_cmd do
  let xs : Array Small := #[0, 7, 2147483647]
  let full := UInt32.size - 2
  for (index, extra, n, expected) in
      ([(0, full, 2, 1), (1, full, 3, 15), (2, full, 1, 4294967295),
        (3, full, 0, 1024), (7, full - 2, 2, 1024)] : List (Small × Nat × Nat × UInt32)) do
    let some (.Success vs last) := readMany? xs index 8 extra n
      | throwError "expected success at {index.val} with {extra} extra references"
    unless vs.length == n && vs.all (fun v => match v with
        | .i32 x => x == expected
        | _ => false) do
      throwError "wrong retained values at index {index.val}"
    unless last.host.failure?.isNone && last.host.runtime.trace.size == n &&
        last.host.runtime.heap.heapCursor == heapBase + residentArrayAllocationBytes 8 do
      throwError "wrong successful state at index {index.val}"
  for paid in [0, 1, 3] do
    let some (.Trap last _) := readMany? xs 3 8 (full - paid) (paid + 2)
      | throwError "expected first unaffordable retain after {paid} calls"
    unless last.host.failure? == some IncrementFirstOverflow.overflowFailure &&
        last.host.runtime.trace.size == paid &&
        last.host.runtime.heap.heapCursor == heapBase + residentArrayAllocationBytes 8 do
      throwError "incorrect failing state after {paid} calls"
  for (capacity, extra) in [(2, 0), (3, full + 1), (536870781, 0), (UInt32.size, 0)] do
    unless (readMany? xs 1 capacity extra 0).isNone do
      throwError "invalid setup accepted at capacity {capacity}, extra {extra}"
  -- One available retain, followed by three immediate results at a full header.
  let mixed : List Small := [3, 1, 2, 0]
  let some (.Success [.i32 1024, .i32 15, .i32 4294967295, .i32 1] done) :=
      batch? xs mixed 8 (full - 1)
    | throwError "expected the fallback and all three tagged elements"
  unless done.host.runtime.trace.size == 4 && done.host.failure?.isNone do
    throwError "wrong successful mixed trace"
  for (indices, paid) in
      ([(mixed ++ [3, 1, 2], 4), ([1, 2, 3, 3], 3), ([9, 8, 0, 7], 1)] :
        List (List Small × Nat)) do
    let some (.Trap last _) := batch? xs indices 8 (full - 1)
      | throwError "the second fallback must trap"
    unless last.host.failure? == some IncrementFirstOverflow.overflowFailure &&
        last.host.runtime.trace.size == paid &&
        last.host.runtime.heap.heapCursor == heapBase + residentArrayAllocationBytes 8 do
      throwError "wrong state at the second fallback, expected {paid} paid calls"
    let some (vs, after) := sourceReads? indices (source xs 8 (full - 1))
      | throwError "the source interpreter should return through saturation"
    let some cell := Fir.LeanIR.Impure.findCell? after.heap 0
      | throwError "source receiver disappeared"
    unless vs == indices.map (selectedValue xs) && after.trace == (indices.map (event xs)).toArray &&
        cell.rc == full + misses xs indices && UInt32.size ≤ cell.rc do
      throwError "wrong source count or trace after physical saturation"
