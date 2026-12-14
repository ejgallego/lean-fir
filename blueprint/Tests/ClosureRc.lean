import FirBlueprint.Targets.CompiledPapRcReturn
import Fir.LeanIR.InterpreterExamples

/-! Run the same closure block through the source interpreter and the named
Wasm export. The first fixed argument is a variable in a void position. -/

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples
open Fir.Wasm.Concrete FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Tests.ClosureRc

private def program (steps : List (Bool × Nat)) : Fir.LeanIR.ImpureProgram :=
  let ty := LCNF.ImpureType.tobject
  let target := decl `triple #[param x LCNF.ImpureType.void, param y ty, param z ty] ty
    (.code (.return z))
  let entry := decl `main #[param u LCNF.ImpureType.erased, param p ty] ty (.code <|
    .let (letDecl c ty (.pap target.name #[.fvar u])) <|
    rcPrefix c steps <|
      .let (letDecl r ty (.fvar c #[.fvar p])) <|
      .return r)
  { decls := #[target, entry] }

#guard rcBalance 1 [(false, 1), (true, 1)] = none
#guard rcBalance 1 [(true, UInt32.size - 1), (false, 1)] = none
#guard rcBalance 1 [(true, UInt32.size - 2)] = some (UInt32.size - 1)

run_cmd do
  for (steps, owners) in [
      ([], 1), ([(true, 2), (false, 1)], 2), ([(true, 2), (false, 2)], 1),
      ([(true, 1), (false, 1), (true, 2)], 3)] do
    let prog := program steps
    unless rcBalance 1 steps == some owners do
      throwError "wrong count for {repr steps}"
    let actuals : Array Value := #[.erased, .object (.tagged 42)]
    let .outOfFuel _ := runProgram (steps.length + 6) rejectExternals prog `main actuals
      | throwError "source finished too early for {repr steps}"
    let .done obs := runProgram (steps.length + 7) rejectExternals prog `main actuals
      | throwError "source exhausted its predicted fuel for {repr steps}"
    let some old := findCell? obs.heap 0 | throwError "missing source parent"
    let some combined := findCell? obs.heap 1 | throwError "missing combined closure"
    unless obs.outcome == .returned (.object (.heap 1)) &&
        combined.object == .closure `triple 3 actuals && combined.live && combined.rc == 1 &&
        old.live == (owners > 1) && old.rc == owners - 1 do
      throwError "wrong source closure or ownership for {repr steps}"
    let .ok sm := Fir.Wasm.lowerSupported prog | throwError "lowering failed for {repr steps}"
    let .ok target := FirTalos.adapt sm | throwError "could not adapt module"
    let m := target.wasmModule
    let .ok hosts := resolveHosts sm | throwError "could not resolve hosts"
    let some i := m.findExport "main" | throwError "missing main export"
    -- Arguments are reversed on the stack. The last operand belongs to the caller.
    let .Success [.i32 bits, .i64 77] store := Wasm.run 64 m i (initialStore sm m)
        [.i32 85, .i32 0, .i64 77] hosts.env
      | throwError "target failed or changed the caller stack for {repr steps}"
    let heap := store.host.runtime.heap
    let .ok header := Header.read heap.memory (Word32.ofUInt32 (UInt32.ofNat heapBase))
      | throwError "cannot read parent header"
    let object := Word32.ofUInt32 bits
    let .ok result := Header.read heap.memory object | throwError "cannot read result header"
    unless header.live == old.live && header.refCount.toNat == old.rc &&
        result.live && result.refCount == 1 && store.host.failure?.isNone do
      throwError "wrong target ownership for {repr steps}"
    let read := projectClosureCapture heap store.host.closureDispatch store.host.closureDescriptors
      object `triple 3 2
    let .ok (.word32 a) := read 0 .erased | throwError "missing erased capture"
    let .ok (.word32 b) := read 1 .tobject | throwError "missing tagged capture"
    unless a.value == 0 && b.value == 85 do
      throwError "wrong capture payload for {repr steps}"

end FirBlueprint.Tests.ClosureRc
