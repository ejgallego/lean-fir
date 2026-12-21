import Fir.Compiler.LCNF
import FirBlueprint.Targets.PapTargets
import FirBlueprint.Targets.PapNamedTransfer
import FirBlueprint.Targets.SemanticRows
import FirBlueprint.Targets.PapSharing
import FirBlueprint.Targets.UnifiedFragmentAcceptance
import Fir.Wasm.Emit.ClosureDispatch
import FirTalos.ConcreteResolver

/-! Capture named PAPs through the pinned Lean compiler. Check raw and
effective parameter kinds and construct transfer evidence. Run the source
and all three target paths. The repeated projection returns the same number
after one call or two, so also observe the matches on the live closure. -/

/-!
# Recognize a named closure transfer on the compiler's own program

This bounded reader belongs to the controls. It records the interpreter's
equations as inputs to the same `NamedHop.invokeSaturated` used in the proof.
Failure to find this prefix says nothing about other calls or the rest of
the body.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private def success? {ε α : Type} (r : Except ε α) : Option {v // r = .ok v} :=
  match r with
  | .ok v => some ⟨v, rfl⟩
  | .error _ => none

/-- Classify the actual result. A scalar box can be a heap pointer or an
immediate even for the same type. Its interpreter step fixes that choice. -/
def operandKind? (heap : OperandHeap) (op : LCNF.LetValue .impure) (result : Value) :
    Option {kind // OperandProducer op result kind heap} :=
  match op with
  | .lit (.nat n) =>
    if h : n ≤ maxTaggedPayload then some ⟨_, .smallNat h⟩ else none
  | .lit (.uint8 n) => some ⟨_, .scalar (.uint8 n)⟩
  | .lit (.uint16 n) => some ⟨_, .scalar (.uint16 n)⟩
  | .lit (.uint32 n) => some ⟨_, .scalar (.uint32 n)⟩
  | .lit (.uint64 n) => some ⟨_, .scalar (.uint64 n)⟩
  | .lit (.usize n) => some ⟨_, .scalar (.usize n)⟩
  | .box .. =>
    match result with
    | .object (.tagged _) => some ⟨_, .taggedBox⟩
    | .object (.heap _) => some ⟨_, .heapBox⟩
    | _ => none
  | .ctor info _ =>
    if h : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 then
      some ⟨_, .immediate h⟩
    else
      match heap with
      | .boxes => none
      | .data => some ⟨_, .constructor (by simpa [constructorKind, and_assoc] using h)⟩
  | _ => none

/-- Execute up to `limit` supported lets. Stop at the first other operation
or failed read. The stopping state and row describe just the successful steps. -/
def OperandSteps.read (heap : OperandHeap) (start : MachineState) (limit : Nat) :
    (s : MachineState) × {row // OperandSteps start s row heap} :=
  go limit start [] .nil
where
  go : Nat → (s : MachineState) → (row : LocalKinds) → OperandSteps start s row heap →
      (t : MachineState) × {kinds // OperandSteps start t kinds heap}
    | 0, s, row, steps => ⟨s, row, steps⟩
    | n+1, s, row, steps =>
      match pc : s.control with
      | .code (.let d _k) =>
        match eval : evalLetValue s d with
        | .ok (_rt, .value v) =>
          match operandKind? heap d.value v with
          | some ⟨kind, rule⟩ => go n _ ((d.fvarId, kind) :: row) (.step steps pc rule eval)
          | none => ⟨s, row, steps⟩
        | _ => ⟨s, row, steps⟩
      | _ => ⟨s, row, steps⟩

private def require? (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {caps : Array Value}

private def retain? (first : MachineState) (id : FVarId) (loc : Location) :
    Option {last // Retention first id loc last} := do
  match pc : first.control with
  | .code (.inc x count _check false _k) =>
    let ⟨same⟩ ← require? (x.name = id.name)
    let ⟨_rt, inc⟩ ← success? (incLocation first.runtime loc count)
    have h : x = id := congrArg FVarId.mk same
    return ⟨_, .retain (h ▸ pc) inc⟩
  | _ => return ⟨_, .direct⟩

/-- Read the selected forwarding argument from a named call, including
an optional retain in the caller. Track its position even if two
operands happen to evaluate to the same value. -/
def Capture.forward? (a : Capture s fn d ks caps) (i : Nat) :
    Option {h : NamedHop a // h.index = i} := do
  let ⟨before, pass⟩ ← retain? a.bound a.decl.fvarId s.runtime.nextLocation
  match control : before.control with
  | .code (.let decl cont) =>
    match call : decl.value with
    | .fap name args =>
      let ⟨receiver, found⟩ ← (s.program.findDecl? name).attach
      match internal : receiver.value with
      | .code body =>
        let ⟨values, read⟩ ← success? (evalArgs before.env args)
        let ⟨env, bound⟩ ← success? (bindParams receiver.params values)
        let ⟨kinds, params⟩ ← (declarationParameterKinds? s.program receiver).attach
        let locals := insertLocal (a.extra ++ a.entry.locals) a.decl.fvarId .object
        let ⟨actual, classified⟩ ← (args.mapM (supportedArgKind? locals)).attach
        let ⟨fits⟩ ← require? (kindsRefine actual kinds = true)
        let ⟨valid⟩ ← require? (i < receiver.params.size)
        let ⟨fresh⟩ ← require? ((receiver.params.map (·.fvarId)).toList.map (·.name)).Nodup
        match pos : args[i]? with
        | some (.fvar x) =>
          let ⟨same⟩ ← require? (x.name = a.decl.fvarId.name)
          have h : x = a.decl.fvarId := congrArg FVarId.mk same
          return ⟨{
            before, pass, decl, cont, name, args, values, receiver, body, env,
            actual, kinds, index := i, control, call, read, found, internal,
            distinct := fresh.of_map _, bound, params, classified, fits, valid, position := h ▸ pos }, rfl⟩
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- Enter a resolved ordinary call with the actual saved stack. Require
a nonempty row because an empty invocation can also read a cached global. -/
private def enter? (s : MachineState) (name : Name)
    (inputs : Array Value) (row : Array AbiKind)
    (typed : SemanticValuesAtAbi row.toList inputs.toList)
    (invoke : s.control = .invokeName name inputs) :
    Option ((start : MachineState) × { _e : SourceEntry start // coreStep s = .next start }) := do
  let ⟨nonempty⟩ ← require? (inputs.isEmpty = false)
  let ⟨owner, found⟩ ← (s.program.findDecl? name).attach
  match internal : owner.value with
  | .code body =>
    let ⟨kinds, params⟩ ← (declarationParameterKinds? s.program owner).attach
    let ⟨fits⟩ ← require? (kindsRefine row kinds = true)
    let ⟨env, bound⟩ ← success? (bindParams owner.params inputs)
    let start : MachineState := { s with control := .code body, env, joins := [] }
    let e : SourceEntry start := {
      name, owner, body, kinds, inputs, found, internal, control := rfl,
      params, bind := bound, typed := refineSemanticRow typed fits }
    have entered : coreStep s = .next start := by
      simp only [coreStep, invoke, nonempty, Bool.false_eq_true, ↓reduceIte]
      exact invokeDecl_exact_of_bindParams found internal bound nonempty
    return ⟨start, e, entered⟩
  | _ => none

/-- A closure argument at position `i`, starting at a particular machine
state. The capture and the named call share their program and environment
through the allocation step. -/
structure NamedTransfer (initial : MachineState) (i : Nat) where
  /-- State immediately before the PAP. -/
  atPap : MachineState
  /-- Callback name stored at the PAP. -/
  callback : Name
  /-- Resolved callback. -/
  target : LCNF.Decl .impure
  /-- Effective parameter row of the callback. -/
  kinds : Array AbiKind
  /-- Actual captured values in argument order. -/
  captured : Array Value
  /-- Evidence from entering the caller up to the allocation. -/
  capture : Capture atPap callback target kinds captured
  /-- Forwarding evidence for the same allocation. -/
  hop : NamedHop capture
  /-- Link to the specified invocation. -/
  enter : ∃ n, NamedEntry.CoreSteps n initial capture.start
  /-- Avoid guessing which argument the receiver uses. -/
  position : hop.index = i

private def reachPap? (initial : MachineState) (i limit : Nat)
    {start : MachineState} (e : SourceEntry start)
    (enter : ∃ n, NamedEntry.CoreSteps n initial start) :
    Option (NamedTransfer initial i) := do
  match limit with
  | 0 => none
  | remaining + 1 =>
    let ⟨s, extra, preparation⟩ := OperandSteps.read .data start remaining
    match control : s.control with
    | .code (.let decl cont) =>
      match value : decl.value with
      | .pap fn args =>
        let ⟨d, target⟩ ← (s.program.findDecl? fn).attach
        let ⟨ks, params⟩ ← (declarationParameterKinds? s.program d).attach
        let ⟨actual, classified⟩ ← (args.mapM (supportedArgKind? (extra ++ e.locals))).attach
        let ⟨fits⟩ ← require? (kindsRefine actual (ks.extract 0 args.size) = true)
        let ⟨short⟩ ← require? (args.size < d.params.size)
        let ⟨caps, read⟩ ← success? (evalArgs s.env args)
        let a : Capture s fn d ks caps := {
          start, extra, entry := e, actual, decl, args, cont, preparation,
          control, pap := value, found := target, params, classified, fits, read, short }
        let ⟨hop, position⟩ ← a.forward? i
        return ⟨s, fn, d, ks, caps, a, hop, enter, position⟩
      | .fap name args =>
        let ⟨actual, classified⟩ ← (args.mapM (supportedArgKind? (extra ++ e.locals))).attach
        let ⟨values, read⟩ ← success? (evalArgs s.env args)
        have typed := preparation.values e.caller classified (kindsRefine_refl _) read
        let waiting := {pushBindFrame s decl cont with control := .invokeName name values}
        let ⟨callee, next, invoke⟩ ← enter? waiting name values actual typed rfl
        have path : ∃ n, NamedEntry.CoreSteps n initial callee := by
          have push : coreStep s = .next waiting := by
            simp [coreStep, control, evalLetValue, value, read, Bind.bind, Except.bind,
              Pure.pure, Except.pure, waiting, pushBindFrame]
          obtain ⟨_, earlier⟩ := enter
          exact ⟨_, (earlier.append preparation.trace).append (.step push (.step invoke (.refl _)))⟩
        reachPap? initial i (remaining - extra.length) next path
      | _ => none
    | _ => none
termination_by limit
decreasing_by omega

/-- Look for a short partial application in the first `limit` lets,
followed by a direct or retained transfer at position `i`. Follow named
internal calls on the way, including compiler-generated wrappers. -/
def namedTransfer? (program : Fir.LeanIR.ImpureProgram) (caller : Name)
    (inputs : Array Value) (row : Array AbiKind)
    (typed : SemanticValuesAtAbi row.toList inputs.toList)
    (i limit : Nat) (rt : RuntimeState := {}) :
    Option (NamedTransfer (initialState program caller inputs rt) i) := do
  let initial := initialState program caller inputs rt
  let ⟨_, e, step⟩ ← enter? initial caller inputs row typed rfl
  reachPap? initial i limit e ⟨1, .step step (.refl _)⟩

variable {initial : MachineState} {i : Nat}

/-- Two steps from the indirect let enter the identified body. The receiver
has kept the caller's saved frames, and the callback has its own bind frame. -/
def NamedTransfer.Saturates (t : NamedTransfer initial i) (ready : MachineState)
    (afterTake : RuntimeState) : Prop :=
  takeClosureApplication ready.runtime t.atPap.runtime.nextLocation =
    .ok (afterTake, t.callback, t.target.params.size, t.captured) ∧
  (∃ n, NamedEntry.CoreSteps n initial ready) ∧
  ready.frames = t.hop.entry.frames ∧
  ∃ decl k args vs body next,
    ready.control = .code (.let decl k) ∧ decl.value = .fvar t.hop.parameter args ∧
    lookup ready.env t.hop.parameter = some (.object (.heap t.atPap.runtime.nextLocation)) ∧
    evalArgs ready.env args = .ok vs ∧
    next.runtime = afterTake ∧
    NamedEntry.CoreSteps 2 ready next ∧
    CallbackSource ready next decl k t.target (t.captured ++ vs) body ∧
    SemanticValuesAtAbi t.kinds.toList (t.captured ++ vs).toList

/-- Try the receiver's first indirect call after at most `limit` producer
lets and an optional retain. Use the interpreter's own partial take. A
successful result gives the point before the call, the runtime at callback
entry and the proof that the invocation reaches that typed callback. -/
def NamedTransfer.firstCall? (t : NamedTransfer initial i) (limit : Nat) :
    Option ((ready : MachineState) × {after // t.Saturates ready after}) := do
  let ⟨prepared, extra, steps⟩ := OperandSteps.read .boxes t.hop.entry limit
  match clear : findLocalKind? extra t.hop.parameter with
  | some _ => none
  | none =>
    let loc := t.atPap.runtime.nextLocation
    let ⟨ready, retain⟩ ← retain? prepared t.hop.parameter loc
    match control : ready.control with
    | .code (.let decl _k) =>
      match call : decl.value, internal : t.target.value with
      | .fvar id args, .code _body =>
        let ⟨same⟩ ← require? (id.name = t.hop.parameter.name)
        let ⟨nonempty⟩ ← require? (args.isEmpty = false)
        let locals := extra ++
          semanticParameterLocalKinds t.hop.receiver.params.toList t.hop.kinds.toList
        let ⟨actual, classified⟩ ← (args.mapM (supportedArgKind? locals)).attach
        let ⟨fits⟩ ← require? (kindsRefine actual (t.kinds.extract t.captured.size t.kinds.size) = true)
        let ⟨vs, read⟩ ← success? (evalArgs ready.env args)
        let ⟨⟨after, _, _, _⟩, take⟩ ← success? (takeClosureApplication ready.runtime loc)
        have h : id = t.hop.parameter := congrArg FVarId.mk same
        return ⟨ready, after, by
          subst id
          obtain ⟨⟨_, path⟩, frames, hit, took, _, push, next, invoke, bound, rt, typed⟩ :=
            t.hop.invokeSaturated steps clear retain control call read nonempty classified
              fits internal ⟨_, _, _, take⟩
          obtain ⟨_, head⟩ := t.enter
          exact ⟨took, ⟨_, head.append path⟩, frames, decl, _k, args, vs, _body, next,
            control, call, hit, read, rt, .step push (.step invoke (.refl _)), bound, typed⟩⟩
      | _, _ => none
    | _ => none

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Lean.Elab Command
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

private structure Sample where
  answer : UInt64
  inputs : Array Value
  row : Array AbiKind
  typed : SemanticValuesAtAbi row.toList inputs.toList
  stack : List Wasm.Value

private def Call.sample (c : Call) (x y : UInt64) : Sample :=
  let args := #[Value.scalar (.uint64 x), .scalar (.uint64 y)]
  match c with
  | .direct oracle false =>
    ⟨oracle x y, args, #[.uint64, .uint64], .cons .uint64 (.cons .uint64 .nil),
      [.i64 y, .i64 x, .i64 99]⟩
  | .direct oracle true =>
    ⟨oracle x y, #[Value.erased] ++ args, #[.erased, .uint64, .uint64],
      .cons .erased (.cons .uint64 (.cons .uint64 .nil)), [.i64 y, .i64 x, .i32 0, .i64 99]⟩
  | .staged _ oracle =>
    let z : UInt64 := 0x8123456789abcdef
    ⟨oracle x y z, args.push (.scalar (.uint64 z)), #[.uint64, .uint64, .uint64],
      .cons .uint64 (.cons .uint64 (.cons .uint64 .nil)), [.i64 z, .i64 y, .i64 x, .i64 99]⟩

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

private abbrev Traced (α : Type) := Host × List α

-- A malformed or out-of-range header must not count as successful release.
private def released (heap : MemoryState) (p : Word32) : Bool :=
  match heap.readLiveHeader p with
  | .error (.deadObject q) => p == q
  | _ => false

private def count? (h : Host) (p : Word32) : Option Nat := do
  let header ← (readClosureHeader h.runtime.heap p).toOption
  pure header.refCount.toNat

/-- Delegate every import to the resolved host. Only record successful
matches at the selected imports, with counts immediately before and after. -/
private def observe {α : Type} (record : Word32 → Host → Host → α)
    (watch : Bool) (f : Wasm.HostFn Host) : Wasm.HostFn (Traced α) where
  params := f.params
  results := f.results
  invoke := fun st args =>
    let (host, log) := st.host
    match f.invoke {st with host} args with
    | .Return values next =>
      let events := match watch, args, values with
        | true, [.i32 p], [.i32 1] => record (Word32.ofUInt32 p) host next.host :: log
        | _, _, _ => log
      .Return values {next with host := (next.host, events)}
    | .Trap next msg => .Trap {next with host := (next.host, log)} msg
    | .Throw next tag vs => .Throw {next with host := (next.host, log)} tag vs

private def watchMatches {α : Type} (env : Wasm.HostEnv Host) (watch : Nat → Bool)
    (record : Word32 → Host → Host → α) : Wasm.HostEnv (Traced α) :=
  { funcs := env.funcs.mapIdx fun i f => observe record (watch i) f
    foreignFuncs := env.foreignFuncs.map (observe record false) }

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
  let pairs : List (UInt64 × UInt64) := [(11, 23), (0, 42), (7, 0), (18446744073709551615, 7)]
  let samples := pairs.map fun (x, y) => call.sample x y
  for sample in samples do
    -- Use the same invocation as the interpreter. In particular, forwarded
    -- reaches the PAP through a generated wrapper with a pending bind.
    let find := namedTransfer? prog fn sample.inputs sample.row sample.typed
    let some t := find 0 8 | throwError "{fn}: no named transfer"
    unless t.callback == d.name && t.hop.name == helper.getD use && t.capture.actual == expected do
      throwError "{fn}: wrong transfer or argument kinds"
    -- A first call through grow or share is a strict underapplication.
    unless (t.firstCall? 2).isSome == helper.isNone do
      throwError "{fn}: wrong first-call saturation"
    if (find 1 8).isSome then throwError "{fn}: a scalar argument was treated as the PAP"
    let .done obs := runProgram 96 rejectExternals prog fn sample.inputs
      | throwError "{fn}: source ran out of fuel"
    unless obs.outcome == .returned (.scalar (.uint64 sample.answer)) do
      throwError "{fn}: interpreted result differs from Lean: {repr obs.outcome}"
  for (label, ⟨sm, target, hosts⟩) in variants do
    let .ok () := validateModule sm | throwError "{fn}: {label} validation failed"
    let m := target.wasmModule
    let some idx := m.findExport fn.toString | throwError "{fn}: {label} missing entry"
    let some matcher := FirTalos.callIndex? sm (.runtime (.closureMatches d.name ks.size fields.size))
      | throwError "{fn}: {label} missing matcher"
    let some last := FirTalos.callIndex? sm (.runtime (.closureMatches d.name ks.size finalFields.size))
      | throwError "{fn}: {label} missing final matcher"
    let traced := watchMatches hosts.env (fun i => i == matcher || i == last) fun ptr before after =>
      let row := (after.closureApplication?.map (·.captureKinds)).getD #[]
      (ptr, (count? before ptr).getD 0, count? after ptr, row)
    for sample in samples do
      let init := initialStore sm m
      let .Success [.i64 got, .i64 99] st := Wasm.run 128 m idx init sample.stack hosts.env
        | throwError "{fn}: {label} execution failed or lost the caller suffix"
      let some snap := st.host.closureApplication? | throwError "{fn}: {label} no indirect call"
      unless got == sample.answer && st.host.failure?.isNone && snap.function == d.name &&
          snap.arity == ks.size && snap.captureKinds == finalFields && snap.captures.size == finalFields.size do
        throwError "{fn}: {label} result, callee or capture mismatch"
      let .Success [.i64 got', .i64 99] seen :=
          Wasm.run 128 m idx {init with host := (init.host, [])} sample.stack traced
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
      unless released heap snap.object do throwError "{fn}: closure release after final call"
      for lane in snap.captures, k in finalFields do
        let .word32 word := lane | throwError "{fn}: expected word capture"
        match k with
        | .erased => unless word == Word32.zero do throwError "{fn}: nonzero erased capture"
        | .tagged => unless word == Word32.ofUInt32 1 do throwError "{fn}: wrong Unit tag"
        | .tobject | .object =>
          unless released heap word do throwError "{fn}: boxed capture release"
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

namespace Owned

structure Pair where
  a : Nat
  b : Nat

@[noinline] def setA (p : Pair) (k : Nat) : Pair := { p with a := k }
@[noinline, nospecialize] def once (f : Nat → Pair) : Pair := f 1
@[noinline, nospecialize] def twice (f : Nat → Pair) : Pair × Pair := (f 1, f 2)

-- Runtime parameter `x` blocks ExtractClosed persistence of `⟨0, x⟩`.
@[noinline] def directCapture (x : Nat) : Pair := once (setA ⟨0, x⟩)
@[noinline] def retainedCapture (x : Nat) : Pair × Pair := twice (setA ⟨0, x⟩)

@[noinline] def getDirect (x : Nat) : Nat := (directCapture x).a
@[noinline] def getFirst (x : Nat) : Nat := (retainedCapture x).1.a
@[noinline] def getSecond (x : Nat) : Nat := (retainedCapture x).2.a

-- In the aliasing control the first call returns the captured pair,
-- leaving it shared when the last closure reference is consumed.
@[noinline] def keepOrSet (p : Pair) (keep : Bool) : Pair :=
  if keep then p else { p with a := 2 }
@[noinline, nospecialize] def keepThenSet (f : Bool → Pair) : Pair × Pair := (f true, f false)
@[noinline] def aliasCapture (x : Nat) : Pair × Pair := keepThenSet (keepOrSet ⟨0, x⟩)
@[noinline] def getKept (x : Nat) : Nat := (aliasCapture x).1.a
@[noinline] def getChanged (x : Nat) : Nat := (aliasCapture x).2.a

private def counts (closure : Word32) (before after : Host) :
    Option (Word32 × Word32 × Nat × Nat × Nat) := do
  let app ← after.closureApplication?
  let #[.word32 p] := app.captures | none
  let cell ← (before.runtime.heap.readLiveHeader p).toOption
  let next ← (after.runtime.heap.readLiveHeader p).toOption
  return (closure, p, ← count? before closure, cell.refCount.toNat, next.refCount.toNat)

-- Predict the first capture's sharing decision using only the pre-take
-- heap. The successful first call supplies the transition and typed row.
private def predict? {entry ready : MachineState} {after : RuntimeState}
    {t : NamedTransfer entry 0} (sat : t.Saturates ready after) (pair : Location) :
    Option (Nat × {v // SharingAt after pair v}) := do
  match closure : findCell? ready.runtime.heap t.atPap.runtime.nextLocation,
        found : findCell? ready.runtime.heap pair, cap : t.captured[0]? with
  | some f, some c, some (Value.object (.heap p)) =>
    if h : p = pair ∧ pair ≠ t.atPap.runtime.nextLocation ∧ c.live = true ∧
        c.persistent = false ∧ c.rc = 1 then
      return (f.rc, ⟨sharingBit f c, by
        obtain ⟨same, ne, live, _, one⟩ := h
        have member : t.captured[0]? = some (Value.object (.heap pair)) := by rw [cap, same]
        exact isShared_after_take sat.1 closure (Array.mem_toList_iff.mpr
          (Array.mem_of_getElem? member)) ne found live (by simp [one])⟩)
    else none
  | _, _, _ => none

-- A pair captured in a closure is shared on the first of two calls.
-- Reading the first field in each result detects sharing mutable storage.
private def check (entry caller receiver op : Name) (expected : UInt64) (second : Option Nat) :
    CommandElabM Unit := do
  let a ← liftCoreM <| Fir.Compiler.Lcnf.compileEntry entry #[caller, receiver, op]
  let prog := a.program
  let #[callback] := targets prog | throwError "{entry}: expected a single capture"
  let variants ← compileVariants prog
  for n in ([0, 41, 65535] : List UInt64) do
    let inputs := #[Value.object (.tagged n)]
    let some t := namedTransfer? prog entry inputs #[.tagged] (.cons .tagged .nil) 0 4
      | throwError "{entry}: no transfer through {caller}"
    let supplied := if op == ``keepOrSet then AbiKind.tagged else .tobject
    unless t.callback == callback && t.hop.name == receiver &&
        t.capture.actual == #[.object] && t.kinds == #[.object, supplied] do
      throwError "{entry}: wrong receiver or callback row {repr t.kinds}"
    let some ⟨_ready, afterTake, sat⟩ := t.firstCall? 2 | throwError "{entry}: no typed callback"
    let #[.object (.heap pair)] := t.captured | throwError "{entry}: missing captured pair"
    let some (before, decision) := predict? sat pair
      | throwError "{entry}: expected an exclusive capture"
    -- Incrementing the closure leaves the pair exclusive. A shared take
    -- retains the pair before the callback runs.
    let count : Nat := if second.isSome then 2 else 1
    unless before == count do
      throwError "{entry}: unexpected ownership before take"
    let some next := findCell? afterTake.heap pair | throwError "{entry}: lost the captured pair"
    let .ok (.scalar (.uint8 shared)) := isShared afterTake (.object (.heap pair))
      | throwError "{entry}: failed sharing test"
    unless next.rc == count && shared == decision.val && shared == (if second.isSome then 1 else 0) do
      throwError "{entry}: wrong sharing decision at callback entry"
    let .done obs := runProgram 160 rejectExternals prog entry inputs
      | throwError "{entry}: source ran out of fuel"
    unless obs.outcome == .returned (.object (.tagged expected)) do
      throwError "{entry}: {repr obs.outcome}"
    for (label, ⟨sm, target, hosts⟩) in variants do
      let m := target.wasmModule
      let some idx := m.findExport entry.toString | throwError "{entry}: {label} missing export"
      let stack := [Wasm.Value.i32 (2 * n.toUInt32 + 1), .i64 99]
      let .Success [.i32 got, .i64 99] st := Wasm.run 300 m idx (initialStore sm m) stack hosts.env
        | throwError "{entry}: {label} execution failed or lost the caller suffix"
      let some snap := st.host.closureApplication? | throwError "{entry}: {label} missing call"
      let #[.word32 p] := snap.captures | throwError "{entry}: {label} missing pair"
      let heap := st.host.runtime.heap
      unless got == 2 * expected.toUInt32 + 1 && st.host.failure?.isNone &&
          snap.function == callback && snap.arity == 2 && snap.captureKinds == #[.object] &&
          p != snap.object && released heap snap.object && released heap p do
        throwError "{entry}: {label} result, captured pair or release mismatch"
      let some matchId := FirTalos.callIndex? sm (.runtime (.closureMatches callback 2 1))
        | throwError "{entry}: {label} missing matcher"
      let traced := watchMatches hosts.env (· == matchId) counts
      let init := initialStore sm m
      let .Success [.i32 seen, .i64 99] last :=
          Wasm.run 300 m idx {init with host := (init.host, [])} stack traced
        | throwError "{entry}: {label} traced execution failed"
      let events := some (snap.object, p, count, 1, count) ::
        second.toList.map fun rc => some (snap.object, p, 1, rc, rc)
      unless seen == got && last.host.2.reverse == events do
        throwError "{entry}: {label} unexpected ownership changes {repr last.host.2.reverse}"

run_cmd do
  check ``getDirect ``directCapture ``once ``setA 1 none
  check ``getFirst ``retainedCapture ``twice ``setA 1 (some 1)
  check ``getSecond ``retainedCapture ``twice ``setA 2 (some 1)
  check ``getKept ``aliasCapture ``keepThenSet ``keepOrSet 0 (some 2)
  check ``getChanged ``aliasCapture ``keepThenSet ``keepOrSet 2 (some 2)

end Owned

end FirBlueprint.Tests.CapturedClosureEntry
