import FirBlueprint.Targets.SharedBoxContinuation
import FirBlueprint.Targets.UnifiedFragmentAcceptance

/-! Executable control for `SharedBox.Continuation.program`:
1. Runs both the source interpreter and the lowered/adapted Talos Wasm export on
   multiple `UInt64` payloads (including large values beyond 63-bit tagged range)
   and verifies the exact post-release heap state:
   - location `0` (box `cap`) is live with `rc = 1` and decodes back to `v`;
   - location `1` (closure `addr`) is dead (`readLiveHeader` returns `.deadObject`),
     and `closureMatches` traps with `.deadObject`.
2. Checks the live-matcher control: changing the unused second parameter of
   `project` from `.tobject` to `UInt64` keeps source execution returning `v`
   while the compiled Wasm traps on the missing matcher branch. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete
open FirBlueprint.Targets.SharedBox.Continuation
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Tests.SharedBoxContinuation

run_cmd do
  let .ok sm := lowerSupported program | throwError "lowering failed for SharedBox.Continuation.program"
  let .ok () := validateModule sm | throwError "validation failed"
  let .ok target := FirTalos.adapt sm | throwError "adaptation failed"
  let .ok hosts := FirTalos.Concrete.resolveHosts sm | throwError "host resolution failed"
  let m := target.wasmModule
  let some mainIdx := m.findExport "main" | throwError "missing main export"
  let capAddr : Word32 := Word32.ofUInt32 (UInt32.ofNat heapBase)
  let closureAddr : Word32 :=
    Word32.ofUInt32 (UInt32.ofNat (heapBase + boxScalarAllocationBytes))
  for (v, tagArg) in ([(0, 0), (42, 7), (2147483647, 11), (18446744073709551615, 19)] :
      List (UInt64 × UInt64)) do
    let args : Array Value := #[.scalar (.uint64 v), .object (.tagged tagArg)]
    let .outOfFuel _ := runProgram 11 rejectExternals program `main args
      | throwError "source finished too early for {v}"
    let .done obs := runProgram 12 rejectExternals program `main args
      | throwError "source did not finish at fuel 12 for {v}"
    unless obs.outcome == .returned (.scalar (.uint64 v)) do
      throwError "unexpected source outcome for {v}"
    let some deadCell := findCell? obs.heap 1 | throwError "missing source closure cell"
    let some liveBox := findCell? obs.heap 0 | throwError "missing source box cell"
    unless !deadCell.live && deadCell.rc == 0 && liveBox.live && liveBox.rc == 1 do
      throwError "unexpected source post-release ownership for {v}"
    -- Wasm arguments are reversed on stack: [p (tagged i32), u (i64), caller-sentinel (i64)]
    let init := initialStore sm m
    let .ok (heap0, tagWord) := encodeTagged init.host.runtime.heap tagArg
      | throwError "failed to encode tag {tagArg}"
    let stack : List Wasm.Value :=
      [.i32 (UInt32.ofNat tagWord.value), .i64 v, .i64 99]
    let .Success [.i64 got, .i64 99] st :=
        Wasm.run 128 m mainIdx (replaceHeap init heap0) stack hosts.env
      | throwError "target execution failed or disturbed caller stack for {v}"
    unless got == v && st.host.failure?.isNone do
      throwError "wrong target return {got} vs {v}"
    let heap := st.host.runtime.heap
    let .ok boxHdr := heap.readLiveHeader capAddr
      | throwError "captured box header not live after release for {v}"
    unless boxHdr.kind == .boxed && boxHdr.live && !boxHdr.persistent && boxHdr.refCount == 1 do
      throwError "unexpected post-release box header for {v}"
    let .ok (.uint64 decoded) := readBoxedScalar heap .uint64 capAddr
      | throwError "could not read captured box after release for {v}"
    unless decoded == v do
      throwError "decoded box mismatch {decoded} vs {v}"
    let .error (.deadObject deadAddr) := heap.readLiveHeader closureAddr
      | throwError "released closure header unexpectedly live for {v}"
    unless deadAddr == closureAddr do
      throwError "unexpected dead address for {v}"
    let .error (.sourceAddress (.deadObject matchAddr)) :=
        closureMatches heap st.host.closureDispatch st.host.closureDescriptors
          closureAddr `project 2 1
      | throwError "post-release closureMatches did not reject dead closure for {v}"
    unless matchAddr == closureAddr do
      throwError "unexpected dead match address for {v}"
  -- Live-matcher mismatch control: changing project's unused 2nd param to UInt64
  -- keeps source returning `v`, while compiled Wasm traps on missing matcher.
  let v0 : UInt64 := 42
  let .done badObs := runProgram 12 rejectExternals mismatchedProgram `main
      #[.scalar (.uint64 v0), .object (.tagged 7)]
    | throwError "mismatched source did not terminate"
  unless badObs.outcome == .returned (.scalar (.uint64 v0)) do
    throwError "mismatched source did not return {v0}"
  let .ok badSm := lowerSupported mismatchedProgram | throwError "lowering failed for mismatched control"
  let .ok badTarget := FirTalos.adapt badSm | throwError "adaptation failed for mismatched control"
  let .ok badHosts := FirTalos.Concrete.resolveHosts badSm | throwError "host resolution failed for mismatched control"
  let badM := badTarget.wasmModule
  let some badMainIdx := badM.findExport "main" | throwError "missing main export in mismatched control"
  let badInit := initialStore badSm badM
  let .ok (badHeap0, tagWord) := encodeTagged badInit.host.runtime.heap 7
    | throwError "failed to encode tag for mismatched control"
  match Wasm.run 128 badM badMainIdx (replaceHeap badInit badHeap0)
      [.i32 (UInt32.ofNat tagWord.value), .i64 v0] badHosts.env with
  | .Trap _ _ => pure ()
  | _ => throwError "mismatched live-matcher control unexpectedly succeeded in Wasm"

end FirBlueprint.Tests.SharedBoxContinuation
