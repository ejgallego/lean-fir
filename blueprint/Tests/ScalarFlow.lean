import FirBlueprint.Targets.UnifiedScalarFlowLimits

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
      let .ok c := checkUnifiedCompilation p
        | throwError "failed to compile the generated rounds"
      let some idx := c.target.wasmModule.findExport Family.entry.toString
        | throwError "missing family export"
      let args := [physicalOfLane x.lane]
      let st := initialStore c.symbolic c.target.wasmModule unifiedProvider
      let execution := Wasm.run 1 c.target.wasmModule idx st args c.hosts.env
      let measure := measuredProgram fuel p Family.entry #[x.semanticValue] {}
      let bounded := rounds.all fun ns => 1 + ns.sum < UInt32.size
      if x.kind == .uint64 && !bounded then
        let .Trap last _ := execution
          | throwError "expected a real reference count trap on {rounds}"
        unless last.host.failure?.isSome && measure.isNone do
          throwError "missing failure at the count limit"
      else
        let .Success vs last := execution
          | throwError "unexpected Wasm failure on {repr x} with rounds {rounds}"
        let some (.done _, charge) := measure
          | throwError "missing successful measurement"
        let cost := rounds.length * UnboxFrame.Entry.bytes x
        unless vs == args && charge == cost && last.host.failure?.isNone &&
            last.host.runtime.heap.heapCursor == heapBase + cost do
          throwError "incorrect result or allocation charge on {repr x} with rounds {rounds}"
