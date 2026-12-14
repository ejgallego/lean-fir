import FirBlueprint.Targets.CompiledPapRcReturn
import Fir.LeanIR.InterpreterExamples

/-! Distinguish the two sides of the argument split by their data. Check
both the released and shared closure paths, with a caller stack suffix. -/

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples
open Fir.Wasm.Concrete FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Tests.ClosureProjection

private def program (first : Bool) (steps : List (Bool × Nat)) : Fir.LeanIR.ImpureProgram :=
  let ty := LCNF.ImpureType.tobject
  let target := decl `project #[param x ty, param y ty] ty
    (.code (.return (if first then x else y)))
  let entry := decl `main #[param u ty, param p ty] ty (.code <|
    .let (letDecl c ty (.pap target.name #[.fvar u])) <|
    rcPrefix c steps <|
      .let (letDecl r ty (.fvar c #[.fvar p])) <|
      .return r)
  ⟨#[target, entry]⟩

run_cmd do
  for first in [true, false] do
    for (steps, owners) in [
        ([], 1), ([(true, 2), (false, 1)], 2), ([(true, 2), (false, 2)], 1)] do
      let prog := program first steps
      let a := Value.object (.tagged 2)
      let b := Value.object (.tagged 3)
      let .outOfFuel _ := runProgram (steps.length + 7) rejectExternals prog `main #[a, b]
        | throwError "projection finished below the proved fuel threshold"
      let .done obs := runProgram (steps.length + 8) rejectExternals prog `main #[a, b]
        | throwError "source exhausted fuel"
      let some old := findCell? obs.heap 0 | throwError "missing closure"
      unless obs.outcome == .returned (if first then a else b) &&
          old.live == (owners > 1) && old.rc == owners - 1 && obs.heap.length == 1 do
        throwError "wrong source projection or ownership"
      let .ok sm := Fir.Wasm.lowerSupported prog | throwError "lowering failed"
      let .ok target := FirTalos.adapt sm | throwError "adaptation failed"
      let m := target.wasmModule
      let .ok hosts := resolveHosts sm | throwError "host resolution failed"
      let some i := m.findExport "main" | throwError "missing main"
      let .Success [.i32 bits, .i64 77] store := Wasm.run 64 m i (initialStore sm m)
          [.i32 7, .i32 5, .i64 77] hosts.env
        | throwError "target failed or changed the caller stack"
      let heap := store.host.runtime.heap
      let .ok header := Header.read heap.memory (Word32.ofUInt32 (UInt32.ofNat heapBase))
        | throwError "cannot read closure header"
      unless bits == (if first then 5 else 7) && header.live == old.live &&
          header.refCount.toNat == old.rc && store.host.failure?.isNone do
        throwError "wrong target projection or ownership"

end FirBlueprint.Tests.ClosureProjection
