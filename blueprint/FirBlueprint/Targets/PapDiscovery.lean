import FirBlueprint.Targets.PapNamedTransfer
import FirBlueprint.Targets.SemanticRows

/-!
# Recognize a named closure transfer on the compiler's own program

Run the interpreter's let evaluator and keep its equations. The result
supplies the inputs to `NamedHop.transfer`. Failure to find this prefix
says nothing about the validity of another call or the rest of the body.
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

/-- A successful read reaches the receiver from the actual invocation.
Its parameter names the live allocation, and the captured values have
the required kinds. This stops before the receiver runs its first instruction. -/
theorem NamedTransfer.arrives {initial : MachineState} {i : Nat} (t : NamedTransfer initial i) :
    (∃ n, NamedEntry.CoreSteps n initial t.hop.entry) ∧
    t.hop.entry.program = t.atPap.program ∧
    lookup t.hop.entry.env t.hop.parameter = some (.object (.heap t.atPap.runtime.nextLocation)) ∧
    LivePap t.hop.entry.runtime t.atPap.runtime.nextLocation t.callback t.target.params.size
      t.captured ∧
    SemanticValuesAtAbi (t.kinds.extract 0 t.captured.size).toList t.captured.toList := by
  obtain ⟨⟨n, path⟩, rest⟩ := t.hop.transfer .nil rfl
  obtain ⟨_, head⟩ := t.enter
  exact ⟨⟨_, head.append path⟩, rest⟩

variable {initial : MachineState} {i : Nat}

/-- Two steps from the indirect let enter the identified body. The receiver
has kept the caller's saved frames, and the callback has its own bind frame. -/
def NamedTransfer.Saturates (t : NamedTransfer initial i) (ready : MachineState)
    (afterTake : RuntimeState) : Prop :=
  (∃ n, NamedEntry.CoreSteps n initial ready) ∧
  ready.frames = t.hop.entry.frames ∧
  ∃ decl k args vs body next,
    ready.control = .code (.let decl k) ∧ decl.value = .fvar t.hop.parameter args ∧
    lookup ready.env t.hop.parameter = some (.object (.heap t.atPap.runtime.nextLocation)) ∧
    evalArgs ready.env args = .ok vs ∧
    takeClosureApplication ready.runtime t.atPap.runtime.nextLocation =
      .ok (afterTake, t.callback, t.target.params.size, t.captured) ∧ next.runtime = afterTake ∧
    NamedEntry.CoreSteps 2 ready next ∧
    CallbackSource ready next decl k t.target (t.captured ++ vs) body ∧
    SemanticValuesAtAbi t.kinds.toList (t.captured ++ vs).toList

/-- Interpret a successful take using the transported closure. The returned
name, arity and captures need not be supplied as hypotheses. In particular
an increment in the receiver changes none of them. -/
theorem NamedTransfer.saturates (t : NamedTransfer initial i)
    {prepared ready : MachineState} {extra : LocalKinds}
    {decl : LCNF.LetDecl .impure} {k body : LCNF.Code .impure}
    {args : Array (LCNF.Arg .impure)} {vs : Array Value} {actual : Array AbiKind}
    (steps : OperandSteps t.hop.entry prepared extra)
    (clear : findLocalKind? extra t.hop.parameter = none)
    (retain : Retention prepared t.hop.parameter t.atPap.runtime.nextLocation ready)
    (control : ready.control = .code (.let decl k))
    (call : decl.value = .fvar t.hop.parameter args)
    (read : evalArgs ready.env args = .ok vs)
    (nonempty : args.isEmpty = false)
    (classified : args.mapM (supportedArgKind? (extra ++
      semanticParameterLocalKinds t.hop.receiver.params.toList t.hop.kinds.toList)) = some actual)
    (fits : kindsRefine actual (t.kinds.extract t.captured.size t.kinds.size) = true)
    (internal : t.target.value = .code body)
    {afterTake : RuntimeState}
    (success : ∃ name arity fixed, takeClosureApplication ready.runtime t.atPap.runtime.nextLocation =
      .ok (afterTake, name, arity, fixed)) : t.Saturates ready afterTake := by
  obtain ⟨⟨_, entered⟩, prog, hit, live, _⟩ := t.arrives
  have before := (steps.frame clear).trans hit
  obtain ⟨⟨_, kept⟩, program, env, frames, here⟩ :=
    retain.transfer before (live.prepare steps)
  have lookup := (congrArg (fun e => lookup e t.hop.parameter) env).trans before
  have push := pushIndirect control call lookup read nonempty
  obtain ⟨name, arity, fixed, take⟩ := success
  obtain ⟨rfl, rfl, rfl⟩ := here.take take
  have typed := steps.values t.hop.caller classified fits (vs := vs) (by rw [← env]; exact read)
  have same := program.trans (steps.preserved.1.trans prog)
  obtain ⟨_, next, invoke, bound, runtime, full⟩ :=
    t.capture.invokeTyped decl k same typed internal take
  exact ⟨⟨_, (entered.append steps.trace).append kept⟩, frames.trans steps.preserved.2,
    decl, k, args, vs, body, next, control, call, lookup, read, take, runtime,
    .step push (.step invoke (.refl _)), bound, full⟩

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
        let ⟨_vs, read⟩ ← success? (evalArgs ready.env args)
        let ⟨⟨_after, _, _, _⟩, take⟩ ← success? (takeClosureApplication ready.runtime loc)
        have h : id = t.hop.parameter := congrArg FVarId.mk same
        return ⟨_, _, t.saturates steps clear retain control (h ▸ call) read nonempty
          classified fits internal ⟨_, _, _, take⟩⟩
      | _, _ => none
    | _ => none

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
