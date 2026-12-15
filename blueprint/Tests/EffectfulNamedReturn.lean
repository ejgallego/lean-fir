import FirBlueprint.Targets.EffectfulNamedReturn

/-! Executable control for `EffectfulNamedReturn`:
1. Compiles `effectProgram` (`r := tick x; s := tick r; return s`) through
   `lowerSupported`, `validateModule`, `FirTalos.adapt`, and
   `FirTalos.Concrete.resolveHosts`.
2. Runs both source (`counterSourceImpl`) and compiled Talos Wasm
   (`counterConcreteImpl`) across multiple `(a, initialWorld)` pairs — including
   `UInt64.max` wrap-around, non-zero initial worlds, and a non-empty caller
   stack sentinel `[.i64 77]` — verifying:
   - exact source fuel cutoff (`8 → .outOfFuel`, `9 → .done`),
   - exact return value `(a + w0) + (w0 + 1)`,
   - exact final `world = w0 + 2` on both sides,
   - exact ordered 2-event source and concrete traces,
   - clear failure channel (`failure?.isNone`) and preserved caller stack.
3. Checks negative controls:
   - default `rejectExternalImpl` traps with `.externalFailure`,
   - installing `shiftedConcreteImpl` (which satisfies the same nondeterministic
     specification `tickNondetSpec`) returns `3` at `(0, 0)` while source
     `counterSourceImpl` returns `1`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete
open FirBlueprint.Targets.EffectfulNamedReturn

namespace FirBlueprint.Tests.EffectfulNamedReturn

run_cmd do
  let .ok sm := lowerSupported effectProgram
    | throwError "lowering failed for effectProgram"
  let .ok () := validateModule sm
    | throwError "validation failed for effectProgram"
  let .ok target := FirTalos.adapt sm
    | throwError "adaptation failed for effectProgram"
  let .ok hosts := FirTalos.Concrete.resolveHosts sm
    | throwError "host resolution failed for effectProgram"
  let m := target.wasmModule
  let some mainIdx := m.findExport "main"
    | throwError "missing main export"
  unless mainIdx == 1 do
    throwError "expected main export index 1, got {mainIdx}"
  for (a, w0) in ([(0, 0), (5, 3), (42, 100), (18446744073709551615, 0),
      (18446744073709551615, 7)] : List (UInt64 × Nat)) do
    let rt0 : RuntimeState := { ({} : RuntimeState) with world := w0 }
    let v1 : UInt64 := a + UInt64.ofNat w0
    let v2 : UInt64 := v1 + UInt64.ofNat (w0 + 1)
    let .outOfFuel _ := runProgram 8 counterSourceImpl effectProgram `main
        #[.scalar (.uint64 a)] rt0
      | throwError "source finished too early for ({a}, {w0})"
    let .done obs := runProgram 9 counterSourceImpl effectProgram `main
        #[.scalar (.uint64 a)] rt0
      | throwError "source did not finish at fuel 9 for ({a}, {w0})"
    unless obs.outcome == .returned (.scalar (.uint64 v2)) do
      throwError "unexpected source outcome for ({a}, {w0})"
    unless obs.world == w0 + 2 do
      throwError "unexpected source world {obs.world} vs {w0 + 2}"
    let expectedSrcTrace : Array ExternalEvent :=
      #[semanticExternalEvent (tickRequest a) (.scalar (.uint64 v1)),
        semanticExternalEvent (tickRequest v1) (.scalar (.uint64 v2))]
    unless obs.trace.size == 2 do
      throwError "expected 2 source trace events, got {obs.trace.size}"
    unless obs.trace == expectedSrcTrace do
      throwError "source trace mismatch for ({a}, {w0})"
    let baseStore := initialStore sm m counterConcreteImpl
    let initStore : _root_.Wasm.Store Host :=
      { baseStore with
        host := { baseStore.host with
          runtime := { baseStore.host.runtime with world := w0 } } }
    let .Success [.i64 got, .i64 77] finalStore :=
        _root_.Wasm.run 64 m mainIdx initStore [.i64 a, .i64 77] hosts.env
      | throwError "target execution failed or disturbed caller stack for ({a}, {w0})"
    unless got == v2 && finalStore.host.failure?.isNone do
      throwError "target return mismatch {got} vs {v2}"
    unless finalStore.host.runtime.world == w0 + 2 do
      throwError "target world mismatch {finalStore.host.runtime.world} vs {w0 + 2}"
    let checkEvent (ev : ConcreteExternalEvent) (argVal resVal : UInt64) :
        Elab.Command.CommandElabM Unit := do
      unless ev.name == `tick && ev.paramKinds == #[.uint64] && ev.resultKind == .uint64 do
        throwError "unexpected concrete event metadata for ({a}, {w0})"
      match ev.args.toList, ev.result with
      | [.word64 gotArg], .word64 gotRes =>
          unless gotArg == argVal && gotRes == resVal do
            throwError "concrete event payload mismatch ({gotArg}, {gotRes}) vs ({argVal}, {resVal})"
      | _, _ => throwError "unexpected concrete event lane shape for ({a}, {w0})"
    match finalStore.host.runtime.trace.toList with
    | [ev1, ev2] =>
        checkEvent ev1 a v1
        checkEvent ev2 v1 v2
    | other => throwError "expected 2 concrete trace events, got {other.length}"
  -- Negative control 1: default rejecting external implementation traps with `.externalFailure`.
  let rejectStore := initialStore sm m
  match _root_.Wasm.run 64 m mainIdx rejectStore [.i64 0] hosts.env with
  | .Trap trapStore _ =>
      match trapStore.host.failure? with
      | some (.runtime (.source (.runtime (.externalFailure name _)))) =>
          unless name == `tick do
            throwError "expected externalFailure on `tick, got {name}"
      | _ => throwError "default rejectExternalImpl trapped without expected externalFailure"
  | _ => throwError "default rejectExternalImpl unexpectedly succeeded"
  -- Negative control 2: shifted handler satisfies tickNondetSpec but disagrees with counterSourceImpl.
  let shiftedStore := initialStore sm m shiftedConcreteImpl
  let .Success [.i64 shiftedGot] shiftedFinal :=
      _root_.Wasm.run 64 m mainIdx shiftedStore [.i64 0] hosts.env
    | throwError "shifted concrete handler failed unexpectedly"
  unless shiftedGot == 3 && shiftedFinal.host.runtime.world == 2 do
    throwError "expected shifted concrete result (3, world=2), got ({shiftedGot}, {shiftedFinal.host.runtime.world})"

end FirBlueprint.Tests.EffectfulNamedReturn
