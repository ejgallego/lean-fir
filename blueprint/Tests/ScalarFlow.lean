import FirBlueprint.Targets.UnifiedScalarFlowRebox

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
