import Fir.Compiler.LCNF
import FirBlueprint.Targets.PapTargets
import Fir.Wasm.Emit.ClosureDispatch
import FirTalos.ConcreteResolver

/-! Capture named PAPs through the pinned Lean compiler. Check raw and
effective parameter kinds, operand forms, source evaluation and all three
target paths. The repeated projection returns the same number after one
call or two, so also observe the matches on the live closure. -/

open Lean Lean.Compiler Lean.Elab Command Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

namespace FirBlueprint.Tests.CapturedClosureEntry

@[noinline] def project (x _ : UInt64) := x
@[noinline, nospecialize] def applyU (f : UInt64 → UInt64) (y : UInt64) := f y
@[noinline] def entry (x y : UInt64) := applyU (project x) y

@[noinline] def ignore (_ y : UInt64) := y
@[noinline] def unused (x y : UInt64) := applyU (ignore x) y

@[noinline] def mix (_ : True) (x : UInt64) (_ : True) (_ : UInt64) := x
@[noinline] def mixed (x y : UInt64) := applyU (mix True.intro x True.intro) y
@[noinline] def forwarded (h : True) (x y : UInt64) := applyU (mix h x h) y

@[noinline] def unit (x : UInt64) (_ : Unit) (_ : UInt64) := x
@[noinline] def tagged (x y : UInt64) := applyU (unit x ()) y

@[noinline, nospecialize] def twice (f : UInt64 → UInt64) (y : UInt64) := f (f y)
@[noinline] def repeated (x y : UInt64) := twice (mix True.intro x True.intro) y

open Fir.Wasm.Concrete

private abbrev Trace := List (Word32 × Nat × Option Nat)
private abbrev Traced := Host × Trace

private def count? (h : Host) (p : Word32) : Option Nat := do
  let header ← (readClosureHeader h.runtime.heap p).toOption
  pure header.refCount.toNat

/-- Delegate every import to the resolved host. Only record successful
matches at the selected import, with counts immediately before and after. -/
private def observe (watch : Bool) (f : Wasm.HostFn Host) : Wasm.HostFn Traced where
  params := f.params
  results := f.results
  invoke := fun st args =>
    let (host, log) := st.host
    match f.invoke {st with host} args with
    | .Return values next =>
      let events := match watch, args, values with
        | true, [.i32 p], [.i32 1] =>
          let ptr := Word32.ofUInt32 p
          (ptr, (count? host ptr).getD 0, count? next.host ptr) :: log
        | _, _, _ => log
      .Return values {next with host := (next.host, events)}
    | .Trap next msg => .Trap {next with host := (next.host, log)} msg
    | .Throw next tag vs => .Throw {next with host := (next.host, log)} tag vs

private def checkCase (fn op use : Name) (oracle : UInt64 → UInt64 → UInt64)
    (raw fields : Array AbiKind) (proofInput := false) : CommandElabM Unit := do
  let a ← liftCoreM <| Fir.Compiler.Lcnf.compileEntry fn #[op, use]
  let prog := a.program
  let names := targets prog
  unless names == Emit.ClosureDispatch.partialApplicationTargets prog && names.size == 1 do
    throwError "{fn}: expected one captured target"
  let some d := prog.findDecl? names[0]! | throwError "missing captured target"
  let some ks := declarationParameterKinds? prog d | throwError "missing parameter row"
  let some res := effectiveDeclarationResultKind? d | throwError "no result"
  let expected := fields.map (fun k => if k == .tobject then AbiKind.object else k)
  unless d.params.map (fun p => (checkedAbiKind? p.type).toOption) == (raw.push .object).map
      (fun k => some (some k)) && ks == expected.push .object && res.isObjectLike do
    throwError "{fn}: unexpected raw or effective parameter kinds"
  -- Inspect source operands before either lowering can canonicalize them.
  for decl in prog.decls do
    let .code code := decl.value | continue
    code.forM fun c => do
      let .let b _ := c | return
      let .pap target args := b.value | return
      unless target == d.name && args.size == fields.size do
        throwError "{fn}: unexpected PAP site"
      for arg in args, k in fields do
        match arg, k with
        | .erased, .erased => pure ()
        | .fvar _, .tobject | .fvar _, .tagged => pure ()
        | _, _ => throwError "{fn}: actual argument form does not match capture kind {repr k}"
  let .ok full := lowerSupported prog | throwError "{fn}: ordinary lowering failed"
  let .ok early := lowerSupportedWithClosureTargets prog names | throwError "{fn}: early lowering failed"
  let .ok (late, _) := Emit.ClosureDispatch.pruneClosedProgram prog full
    | throwError "{fn}: late pruning failed"
  for (label, sm) in [("ordinary", full), ("early", early), ("late", late)] do
    let .ok () := validateModule sm | throwError "{fn}: {label} validation failed"
    let .ok target := FirTalos.adapt sm | throwError "{fn}: {label} adaptation failed"
    let .ok hosts := resolveHosts sm | throwError "{fn}: {label} host resolution failed"
    let m := target.wasmModule
    let some idx := m.findExport a.entry.toString | throwError "{fn}: {label} missing entry"
    let some matcher := FirTalos.callIndex? sm (.runtime (.closureMatches d.name ks.size fields.size))
      | throwError "{fn}: {label} missing matcher"
    let traced : Wasm.HostEnv Traced := {
      funcs := hosts.env.funcs.mapIdx fun i f => observe (i == matcher) f
      foreignFuncs := hosts.env.foreignFuncs.map (observe false) }
    for (x, y) in ([(11, 23), (0, 42), (18446744073709551615, 7)] : List (UInt64 × UInt64)) do
      let args := #[Value.scalar (.uint64 x), .scalar (.uint64 y)]
      let inputs := if proofInput then #[Value.erased] ++ args else args
      let .done obs := runProgram 96 rejectExternals prog a.entry inputs
        | throwError "{fn}: source ran out of fuel"
      unless obs.outcome == .returned (.scalar (.uint64 (oracle x y))) do
        throwError "{fn}: interpreted result differs from Lean: {repr obs.outcome}"
      let stack := [Wasm.Value.i64 y, .i64 x] ++ (if proofInput then [.i32 0] else []) ++ [.i64 99]
      let init := initialStore sm m
      let .Success [.i64 got, .i64 99] st := Wasm.run 128 m idx init stack hosts.env
        | throwError "{fn}: {label} execution failed or lost the caller suffix"
      let some snap := st.host.closureApplication? | throwError "{fn}: {label} no indirect call"
      unless got == oracle x y && st.host.failure?.isNone && snap.function == d.name &&
          snap.arity == ks.size && snap.captureKinds == fields && snap.captures.size == fields.size do
        throwError "{fn}: {label} result, callee or capture mismatch"
      let .Success [.i64 got', .i64 99] seen :=
          Wasm.run 128 m idx {init with host := (init.host, [])} stack traced
        | throwError "{fn}: {label} traced run failed"
      let final := (snap.object, 1, none)
      let events := if use == ``twice then [(snap.object, 2, some 1), final] else [final]
      unless got' == got && seen.host.2.reverse == events do
        throwError "{fn}: {label} unexpected matches {repr seen.host.2.reverse}"
      let heap := st.host.runtime.heap
      if (heap.readLiveHeader snap.object).isOk then throwError "{fn}: live closure after final call"
      for lane in snap.captures, k in fields do
        let .word32 word := lane | throwError "{fn}: expected word capture"
        match k with
        | .erased => unless word == Word32.zero do throwError "{fn}: nonzero erased capture"
        | .tagged => unless word == Word32.ofUInt32 1 do throwError "{fn}: wrong Unit tag"
        | .tobject =>
          if word == Word32.zero || (heap.readLiveHeader word).isOk then
            throwError "{fn}: missing or still live boxed capture"
        | _ => throwError "{fn}: unexpected capture ABI"

run_cmd do
  checkCase ``entry ``project ``applyU entry #[.object] #[.tobject]
  checkCase ``unused ``ignore ``applyU unused #[.object] #[.tobject]
  checkCase ``tagged ``unit ``applyU tagged #[.object, .tagged] #[.tobject, .tagged]
  let raw := #[AbiKind.tobject, .object, .tobject]
  let fields := #[AbiKind.erased, .tobject, .erased]
  checkCase ``mixed ``mix ``applyU mixed raw fields
  checkCase ``forwarded ``mix ``applyU (forwarded True.intro) raw fields true
  checkCase ``repeated ``mix ``twice repeated raw fields

end FirBlueprint.Tests.CapturedClosureEntry
