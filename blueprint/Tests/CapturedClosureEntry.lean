import Fir.Compiler.LCNF
import FirBlueprint.Targets.PapTargets
import FirBlueprint.Targets.UnifiedFragmentAcceptance
import Fir.Wasm.Emit.ClosureDispatch
import FirTalos.ConcreteResolver

/-! Capture named PAPs through the pinned Lean compiler. Check raw and
effective parameter kinds, operand forms, source evaluation and all three
target paths. The repeated projection returns the same number after one
call or two, so also observe the matches on the live closure. -/

open Lean Lean.Compiler Lean.Elab Command Fir.Wasm Fir.LeanIR.Impure
open FirBlueprint.Targets.UnifiedFragment (UnifiedCompilation checkUnifiedCompilation)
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

-- Keep two indirect calls across real function boundaries. The
-- first helper receives a PAP and supplies just the middle argument.
@[noinline] def left (a _ _ : UInt64) := a
@[noinline] def middle (_ b _ : UInt64) := b
@[noinline] def right (_ _ c : UInt64) := c
@[noinline] def skip (_ : True) (a : UInt64) (_ : True) (_ _ : UInt64) := a
@[noinline, nospecialize] def grow (f : UInt64 → UInt64 → UInt64) (b c : UInt64) :=
  applyU (f b) c
@[noinline, nospecialize] def share (f : UInt64 → UInt64 → UInt64) (b c : UInt64) :=
  twice (f b) c
@[noinline] def left3 (a b c : UInt64) := grow (left a) b c
@[noinline] def mid3 (a b c : UInt64) := grow (middle a) b c
@[noinline] def right3 (a b c : UInt64) := grow (right a) b c
@[noinline] def erased3 (a b c : UInt64) := grow (skip True.intro a True.intro) b c
@[noinline] def shared3 (a b c : UInt64) := share (skip True.intro a True.intro) b c

private inductive Call where
  | direct (oracle : UInt64 → UInt64 → UInt64) (proofInput : Bool := false)
  | staged (helper : Name) (oracle : UInt64 → UInt64 → UInt64 → UInt64)

private def Call.helper? : Call → Option Name
  | .direct .. => none
  | .staged name _ => some name

-- The two sending functions here have straight-line let prefixes.
-- Follow the actual operand at the first named call using the compiler's
-- shape operations. No assumptions about numeric local identifiers.
private def sent? (prog : Fir.LeanIR.ImpureProgram) (callee : Name)
    (shapes : ClosureShapes) : LCNF.Code .impure → Option ClosureShape
  | .let d k =>
    match d.value with
    | .fap fn args => do
      guard (fn == callee)
      let .fvar id ← args[0]? | none
      findClosureShape? shapes id
    | _ => sent? prog callee (insertClosureShape shapes d.fvarId
        (closureResultShape? prog shapes d.value)) k
  | _ => none

-- Check each body with the row actually passed at the preceding call.
-- This is a local experiment. The program-level check starts each
-- declaration with an empty table.
private def checkFlow (prog : Fir.LeanIR.ImpureProgram) (entry helper use : Name)
    (shape : ClosureShape) : CommandElabM Unit := do
  let mut seed := none
  for (name, send) in [(entry, some helper), (helper, some use), (use, none)] do
    let some d := prog.findDecl? name | throwError "missing {name}"
    let .code code := d.value | throwError "no body for {name}"
    let some param := d.params[0]? | throwError "no receiver slot in {name}"
    let table := insertClosureShape [] param.fvarId seed
    unless closureFlowSafeCode prog table code do throwError "closure flow in {name}"
    if let some callee := send then
      seed := sent? prog callee table code
      let fixed := if name == entry then shape.fixed else shape.fixed + 1
      unless seed == some {shape with fixed} do throwError "wrong shape passed to {callee}"

open Fir.Wasm.Concrete

private abbrev Trace := List (Word32 × Nat × Option Nat × Array AbiKind)
private abbrev Traced := Host × Trace

private def count? (h : Host) (p : Word32) : Option Nat := do
  let header ← (readClosureHeader h.runtime.heap p).toOption
  pure header.refCount.toNat

/-- Delegate every import to the resolved host. Only record successful
matches at the selected imports, with counts immediately before and after. -/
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
          let row := (next.host.closureApplication?.map (·.captureKinds)).getD #[]
          (ptr, (count? host ptr).getD 0, count? next.host ptr, row) :: log
        | _, _, _ => log
      .Return values {next with host := (next.host, events)}
    | .Trap next msg => .Trap {next with host := (next.host, log)} msg
    | .Throw next tag vs => .Throw {next with host := (next.host, log)} tag vs

/-- Build each variant once, so both roots run against the same dispatch table. -/
private def compileVariants (prog : Fir.LeanIR.ImpureProgram) :
    CommandElabM (List (String × UnifiedCompilation)) := do
  let names := targets prog
  unless names == Emit.ClosureDispatch.partialApplicationTargets prog do
    throwError "capture targets disagree with the emitter"
  let .ok full := checkUnifiedCompilation prog | throwError "ordinary compilation failed"
  let .ok early := lowerSupportedWithClosureTargets prog names | throwError "early lowering failed"
  let .ok (late, _) := Emit.ClosureDispatch.pruneClosedProgram prog full.symbolic
    | throwError "late pruning failed"
  let finish (label : String) (sm : Fir.Wasm.Module) : CommandElabM UnifiedCompilation := do
    let .ok target := FirTalos.adapt sm | throwError "{label} adaptation failed"
    let .ok hosts := resolveHosts sm | throwError "{label} host resolution failed"
    return ⟨sm, target, hosts⟩
  return [("ordinary", full), ("early", ← finish "early" early), ("late", ← finish "late" late)]

private def checkTarget (prog : Fir.LeanIR.ImpureProgram)
    (variants : List (String × UnifiedCompilation)) (fn targetName use : Name) (call : Call)
    (raw fields : Array AbiKind) : CommandElabM Unit := do
  let helper := call.helper?
  let names := targets prog
  unless names.contains targetName do throwError "{fn}: missing dispatch target {targetName}"
  let some d := prog.findDecl? targetName | throwError "missing captured target"
  let some ks := declarationParameterKinds? prog d | throwError "missing parameter row"
  let some res := effectiveDeclarationResultKind? d | throwError "no result"
  let expected := fields.map (fun k => if k == .tobject then AbiKind.object else k)
  let extra := if helper.isSome then #[AbiKind.object, .object] else #[AbiKind.object]
  let finalFields := if helper.isSome then expected.push .object else fields
  unless d.params.map (fun p => (checkedAbiKind? p.type).toOption) == (raw ++ extra).map
      (fun k => some (some k)) && ks == expected ++ extra && res.isObjectLike do
    throwError "{fn}: unexpected raw or effective parameter kinds"
  if let some growFn := helper then
    checkFlow prog fn growFn use ⟨d.name, ks.size, fields.size⟩
  -- Inspect the original operands, including positions normalized by lowering.
  for decl in prog.decls do
    let .code code := decl.value | continue
    code.forM fun c => do
      let .let b _ := c | return
      let .pap target args := b.value | return
      unless names.contains target do throwError "{fn}: unlisted PAP target {target}"
      if target != d.name then return
      unless args.size == fields.size do
        throwError "{fn}: unexpected PAP site"
      for arg in args, k in fields do
        match arg, k with
        | .erased, .erased => pure ()
        | .fvar _, .tobject | .fvar _, .tagged => pure ()
        | _, _ => throwError "{fn}: actual argument form does not match capture kind {repr k}"
  for (label, ⟨sm, target, hosts⟩) in variants do
    let .ok () := validateModule sm | throwError "{fn}: {label} validation failed"
    let m := target.wasmModule
    let some idx := m.findExport fn.toString | throwError "{fn}: {label} missing entry"
    let some matcher := FirTalos.callIndex? sm (.runtime (.closureMatches d.name ks.size fields.size))
      | throwError "{fn}: {label} missing matcher"
    let some last := FirTalos.callIndex? sm (.runtime (.closureMatches d.name ks.size finalFields.size))
      | throwError "{fn}: {label} missing final matcher"
    let traced : Wasm.HostEnv Traced := {
      funcs := hosts.env.funcs.mapIdx fun i f => observe (i == matcher || i == last) f
      foreignFuncs := hosts.env.foreignFuncs.map (observe false) }
    for (x, y) in ([(11, 23), (0, 42), (18446744073709551615, 7)] : List (UInt64 × UInt64)) do
      let args := #[Value.scalar (.uint64 x), .scalar (.uint64 y)]
      let (answer, inputs, stack) : UInt64 × Array Value × List Wasm.Value := match call with
        | .direct oracle proofInput =>
          (oracle x y, if proofInput then #[Value.erased] ++ args else args,
            [Wasm.Value.i64 y, .i64 x] ++ (if proofInput then [.i32 0] else []) ++ [.i64 99])
        | .staged _ oracle =>
          let z : UInt64 := 0x8123456789abcdef
          (oracle x y z, args.push (.scalar (.uint64 z)),
            [Wasm.Value.i64 z, .i64 y, .i64 x, .i64 99])
      let .done obs := runProgram 96 rejectExternals prog fn inputs
        | throwError "{fn}: source ran out of fuel"
      unless obs.outcome == .returned (.scalar (.uint64 answer)) do
        throwError "{fn}: interpreted result differs from Lean: {repr obs.outcome}"
      let init := initialStore sm m
      let .Success [.i64 got, .i64 99] st := Wasm.run 128 m idx init stack hosts.env
        | throwError "{fn}: {label} execution failed or lost the caller suffix"
      let some snap := st.host.closureApplication? | throwError "{fn}: {label} no indirect call"
      unless got == answer && st.host.failure?.isNone && snap.function == d.name &&
          snap.arity == ks.size && snap.captureKinds == finalFields && snap.captures.size == finalFields.size do
        throwError "{fn}: {label} result, callee or capture mismatch"
      let .Success [.i64 got', .i64 99] seen :=
          Wasm.run 128 m idx {init with host := (init.host, [])} stack traced
        | throwError "{fn}: {label} traced run failed"
      let final := (snap.object, 1, none, finalFields)
      let events := if use == ``twice then [(snap.object, 2, some 1, finalFields), final] else [final]
      let mut observed := seen.host.2.reverse
      if helper.isSome then
        let (ptr, 1, none, firstFields) :: rest := observed | throwError "{fn}: first take"
        unless ptr != snap.object && firstFields == fields do throwError "{fn}: first row"
        observed := rest
      unless got' == got && observed == events do
        throwError "{fn}: {label} unexpected matches {repr seen.host.2.reverse}"
      let heap := st.host.runtime.heap
      if (heap.readLiveHeader snap.object).isOk then throwError "{fn}: live closure after final call"
      for lane in snap.captures, k in finalFields do
        let .word32 word := lane | throwError "{fn}: expected word capture"
        match k with
        | .erased => unless word == Word32.zero do throwError "{fn}: nonzero erased capture"
        | .tagged => unless word == Word32.ofUInt32 1 do throwError "{fn}: wrong Unit tag"
        | .tobject | .object =>
          if word == Word32.zero || (heap.readLiveHeader word).isOk then
            throwError "{fn}: missing or still live boxed capture"
        | _ => throwError "{fn}: unexpected capture ABI"

private def checkCase (fn op use : Name) (call : Call)
    (raw fields : Array AbiKind) : CommandElabM Unit := do
  let a ← liftCoreM <| Fir.Compiler.Lcnf.compileEntry fn (#[op, use] ++ call.helper?.toArray)
  let #[target] := targets a.program | throwError "{fn}: expected one captured target"
  checkTarget a.program (← compileVariants a.program) a.entry target use call raw fields

-- Pick each target from its actual operand. The two wrappers have the
-- same remaining arity at both helpers, but return different inputs.
private def checkTwoCallers (raw fields : Array AbiKind) : CommandElabM Unit := do
  let a ← liftCoreM <| Fir.Compiler.Lcnf.compileEntry ``right3
    #[``erased3, ``right, ``skip, ``grow, ``applyU]
  let prog := a.program
  for helper in [``grow, ``applyU] do
    unless (prog.decls.filter (·.name == helper)).size == 1 do
      throwError "expected one shared {helper}"
  let incoming (entry : Name) : CommandElabM ClosureShape := do
    let some d := prog.findDecl? entry | throwError "missing {entry}"
    let .code code := d.value | throwError "no body for {entry}"
    let some shape := sent? prog ``grow [] code | throwError "missing edge from {entry} to grow"
    return shape
  let plain ← incoming ``right3
  let erased ← incoming ``erased3
  unless (targets prog).size == 2 && plain.function != erased.function &&
      plain.fixed == 1 && plain.arity == 3 && erased.fixed == 3 && erased.arity == 5 do
    throwError "expected two distinct closures each awaiting two arguments"
  -- Keep a real witness to the gap between lowering and the stronger
  -- export hypothesis. Both caller-specific checks and executions follow.
  if closureFlowSafeProgram prog then
    throwError "shared callers no longer separate lowering from whole-program closure flow"
  let variants ← compileVariants prog
  checkTarget prog variants ``right3 plain.function ``applyU (.staged ``grow right3) #[.object] #[.tobject]
  checkTarget prog variants ``erased3 erased.function ``applyU (.staged ``grow erased3) raw fields

run_cmd do
  checkCase ``entry ``project ``applyU (.direct entry) #[.object] #[.tobject]
  checkCase ``unused ``ignore ``applyU (.direct unused) #[.object] #[.tobject]
  checkCase ``tagged ``unit ``applyU (.direct tagged) #[.object, .tagged] #[.tobject, .tagged]
  let raw := #[AbiKind.tobject, .object, .tobject]
  let fields := #[AbiKind.erased, .tobject, .erased]
  checkCase ``mixed ``mix ``applyU (.direct mixed) raw fields
  checkCase ``forwarded ``mix ``applyU (.direct (forwarded True.intro) true) raw fields
  checkCase ``repeated ``mix ``twice (.direct repeated) raw fields

  checkCase ``left3 ``left ``applyU (.staged ``grow left3) #[.object] #[.tobject]
  checkCase ``mid3 ``middle ``applyU (.staged ``grow mid3) #[.object] #[.tobject]
  checkCase ``right3 ``right ``applyU (.staged ``grow right3) #[.object] #[.tobject]
  checkCase ``erased3 ``skip ``applyU (.staged ``grow erased3) raw fields
  checkCase ``shared3 ``skip ``twice (.staged ``share shared3) raw fields
  checkTwoCallers raw fields

end FirBlueprint.Tests.CapturedClosureEntry
