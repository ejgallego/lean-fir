import Fir.Compiler.LCNF
import FirBlueprint.Targets.PapTargets
import Fir.Wasm.Emit.ClosureDispatch
import FirTalos.ConcreteResolver

/-! Capture the unused-argument example through the pinned Lean compiler.
An indirect UInt64 application goes through a boxed function even when
the second argument is ignored. The closure arrives as a parameter. -/

open Lean Lean.Compiler Lean.Elab Command Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

namespace FirBlueprint.Tests.CapturedClosureEntry

@[noinline] def project (x _ : UInt64) := x
@[noinline, nospecialize] def applyU (f : UInt64 → UInt64) (y : UInt64) := f y
@[noinline] def entry (x y : UInt64) := applyU (project x) y

run_cmd do
  let a ← liftCoreM <| Fir.Compiler.Lcnf.compileEntry ``entry #[``project, ``applyU]
  let prog := a.program
  let names := targets prog
  unless names == Emit.ClosureDispatch.partialApplicationTargets prog && names.size == 1 do
    throwError "expected one captured target"
  let some d := prog.findDecl? names[0]! | throwError "missing captured target"
  let some ks := declarationParameterKinds? prog d | throwError "missing parameter row"
  let some res := effectiveDeclarationResultKind? d | throwError "no result"
  unless ks.size == 2 && ks.all AbiKind.isObjectLike && res.isObjectLike do
    throwError "expected the two boxed parameters and boxed return of {d.name}"
  let .ok full := lowerSupported prog | throwError "ordinary lowering failed"
  let .ok early := lowerSupportedWithClosureTargets prog names | throwError "early lowering failed"
  let .ok (late, _) := Emit.ClosureDispatch.pruneClosedProgram prog full
    | throwError "late pruning failed"
  for (label, sm) in [("ordinary", full), ("early", early), ("late", late)] do
    let .ok () := validateModule sm | throwError "{label} validation failed"
    let .ok target := FirTalos.adapt sm | throwError "{label} adaptation failed"
    let .ok hosts := resolveHosts sm | throwError "{label} host resolution failed"
    let m := target.wasmModule
    let some idx := m.findExport a.entry.toString | throwError "{label} missing entry"
    for (x, y) in ([(11, 23), (0, 42), (18446744073709551615, 7)] : List (UInt64 × UInt64)) do
      let args := #[Value.scalar (.uint64 x), .scalar (.uint64 y)]
      let .done obs := runProgram 96 rejectExternals prog a.entry args
        | throwError "{label} source ran out of fuel"
      unless obs.outcome == .returned (.scalar (.uint64 (entry x y))) do
        throwError "{label} interpreted result differs from Lean"
      let .Success [.i64 got, .i64 99] st := Wasm.run 128 m idx (initialStore sm m)
          [.i64 y, .i64 x, .i64 99] hosts.env
        | throwError "{label} execution failed or lost the caller suffix"
      let some snapshot := st.host.closureApplication? | throwError "{label} no indirect call"
      unless got == entry x y && st.host.failure?.isNone && snapshot.function == d.name &&
          snapshot.captures.size == 1 do throwError "{label} projection or callee mismatch"

end FirBlueprint.Tests.CapturedClosureEntry
