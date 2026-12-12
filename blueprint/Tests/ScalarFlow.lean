import FirBlueprint.Targets.UnifiedScalarFlowBatch

/-! Compare the source interpreter and the actual generated scalar exports
at both sides of the physical immediate limit and on the saturated box. -/

open Lean Elab Command Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox
open private validationExternals from Fir.Validation.LCNF

run_cmd do
  for x in ([.uint8 0, .uint8 255, .uint32 0, .uint32 2147483647, .uint32 2147483648,
      .uint32 4294967295, .uint64 0, .uint64 (2^63), .uint64 (2^64 - 1)] : List BoxedScalar) do
    let p := program x.kind
    let .done obs := runProgram 9 validationExternals p entry #[x.semanticValue] {}
      | throwError "source fuel 9 did not finish on {repr x}"
    unless obs.outcome == .returned x.semanticValue do
      throwError "source lost the scalar payload on {repr x}"
    let .outOfFuel _ := runProgram 8 validationExternals p entry #[x.semanticValue] {}
      | throwError "source fuel 8 unexpectedly finished on {repr x}"
    let .ok c := checkUnifiedCompilation p
      | throwError "failed to compile the scalar chain for {repr x}"
    let some idx := c.target.wasmModule.findExport entry.toString
      | throwError "missing scalar chain export"
    let st := initialStore c.symbolic c.target.wasmModule unifiedProvider
    let args := [physicalOfLane x.lane]
    let .Success vs last := Wasm.run 1 c.target.wasmModule idx st args c.hosts.env
      | throwError "Wasm scalar chain did not return on {repr x}"
    unless vs == args && last.host.failure?.isNone do
      throwError "Wasm scalar chain lost the payload on {repr x}"
    let extra := if x.kind.allowsTaggedRepresentation && x.payload.toNat ≤ maxImmediatePayload
      then 0 else 80
    unless last.host.runtime.heap.heapCursor == heapBase + extra do
      throwError "unexpected physical allocation for {repr x}"

open FirBlueprint.Targets.UnifiedFragment.ScalarFlow

run_cmd do
  let full := UInt32.size - 2
  for x in ([.uint8 255, .uint32 2147483647, .uint32 2147483648, .uint32 4294967295,
      .uint64 0, .uint64 (2^64 - 1)] : List BoxedScalar) do
    for rounds in ([[], [[]], [[full], [full]], [[2, 0, 7], [], [4], [3, 5]],
        [[full, 1], []], [[], [full - 1, 1, 1], [4]], [[UInt32.size + 3]]] :
        List (List (List Nat))) do
      let p := Family.program x.kind rounds
      let fuel := Family.steps rounds + 3
      let .done obs := runProgram fuel validationExternals p Family.entry #[x.semanticValue] {}
        | throwError "expected source return on {repr x} with rounds {rounds}"
      unless obs.outcome == .returned x.semanticValue &&
          obs.heap == (Family.after x {} rounds).heap do
        throwError "wrong source observation on {repr x} with rounds {rounds}"
      let .outOfFuel _ := runProgram (fuel - 1) validationExternals p Family.entry #[x.semanticValue] {}
        | throwError "source returned too early"
      let args := [physicalOfLane x.lane]
      let some .OutOfFuel := invoke? p Family.entry 0 x
        | throwError "expected no entry at depth zero"
      let some execution := invoke? p Family.entry 1 x
        | throwError "missing compiled export"
      let prediction := Family.forecast x 0 rounds
      let measure := measuredProgram fuel p Family.entry #[x.semanticValue] {}
      let bounded := rounds.all fun ns => 1 + ns.sum < UInt32.size
      if x.kind == .uint64 && !bounded then
        let .Trap last msg := execution
          | throwError "expected a real reference count trap on {rounds}"
        let attempted := if rounds == [[UInt32.size + 3]] then UInt32.size + 4 else UInt32.size
        let cells := if rounds.head? == some [] then 2 else 1
        let step := if cells == 2 then 2 else if attempted == UInt32.size then 1 else 0
        let prior := if step == 0 then 1 else UInt32.size - 1
        unless prediction == .overflow (cells-1) step prior attempted do
          throwError "incorrect crossing {repr prediction} for {rounds}"
        unless last.host.failure? == some (IncrementOverflowTrace.overflowTrap attempted) &&
            msg == IncrementOverflowTrace.failureMessage attempted && measure.isNone &&
            last.host.runtime.heap.heapCursor == heapBase + cells * 40 do
          throwError "missing failure at the count limit"
      else
        let .Success vs last := execution
          | throwError "unexpected Wasm failure on {repr x} with rounds {rounds}"
        let some (.done _, charge) := measure
          | throwError "missing successful measurement"
        let cost := rounds.length * UnboxFrame.Entry.bytes x
        unless prediction == .returned && vs == args && charge == cost && last.host.failure?.isNone &&
            last.host.runtime.heap.heapCursor == heapBase + cost do
          throwError "incorrect result or allocation charge on {repr x} with rounds {rounds}"

run_cmd do
  for a in ([0, 2^64 - 1] : List UInt64) do
    for paid in ([[], [UInt32.size - 2], [4, 0, 17, 1]] : List (List Nat)) do
      for extra in [0, 2^40] do
        let n := UInt32.size - 1 - paid.sum + extra
        let ns := paid ++ [n, 12345]
        let .ok c := checkUnifiedCompilation (IncrementSequence.program ns)
          | throwError "could not compile boxed result"
        let some idx := c.target.wasmModule.findExport IncrementSequence.entry.toString
          | throwError "missing boxed result export"
        let st := initialStore c.symbolic c.target.wasmModule unifiedProvider
        let .Trap last msg := Wasm.run 1 c.target.wasmModule idx st [.i64 a] c.hosts.env
          | throwError "missing first overflow on {ns}"
        let attempted := UInt32.size + extra
        unless last.host.failure? == some (IncrementOverflowTrace.overflowTrap attempted) &&
            msg == IncrementOverflowTrace.failureMessage attempted &&
            last.host.runtime.heap.heapCursor == heapBase + 40 do
          throwError "wrong boxed result failure on {ns}"

-- Start the arithmetic scan at the last available 40-byte slot. No
-- test allocates a four-gigabyte heap or constructs the full prefix.
run_cmd do
  let full := UInt32.size - 2
  let paid := 107374155
  let trouble := [full, 1]
  let cases : List (BoxedScalar × List (List Nat) × Family.Prediction) :=
    [(.uint64 7, [[full]], .returned),
     (.uint64 7, [trouble, []], .overflow paid 1 (UInt32.size-1) UInt32.size),
     (.uint64 7, [[], trouble], .space (paid+1)),
     (.uint32 2147483648, [trouble, trouble], .space (paid+1)),
     (.uint32 2147483647, [trouble, trouble], .returned),
     (.uint8 255, [trouble, trouble], .returned)]
  for (x, rounds, expected) in cases do
    unless Family.forecast x paid rounds == expected do
      throwError "wrong allocation or reference-count priority on {repr x}, {rounds}"

-- Vary the payload between invocations of a single compiled export.
run_cmd do
  let full := UInt32.size - 2
  let rows : List (BoxedScalarKind × List BoxedScalar × Nat) :=
    [(.uint8, [.uint8 0, .uint8 255], 0),
     (.uint32, [.uint32 2147483648, .uint32 1, .uint32 4294967295, .uint32 2147483647], 2),
     (.uint64, [.uint64 0, .uint64 (2^64-1), .uint64 7], 3),
     (.uint64, [], 0)]
  for (k, xs, count) in rows do
    for rounds in ([[], [[full], [], [full]], [[2, 0, 7], [4]], [[full, 1]]] :
        List (List (List Nat))) do
      let run := Family.batchRun? k rounds xs
      if k == .uint64 && !xs.isEmpty && rounds == [[full, 1]] then
        unless run.isNone do throwError "expected the batch to stop at the crossing"
      else
        let some (out, last) := run | throwError "missing batch result for {repr xs}"
        unless out == xs.map (fun x => [physicalOfLane x.lane]) &&
            last.host.runtime.heap.heapCursor == heapBase + rounds.length * count * 40 &&
            last.host.failure?.isNone do
          throwError "wrong cumulative cursor or returned payloads for {repr xs}"
