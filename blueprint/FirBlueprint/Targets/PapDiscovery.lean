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

/-- Choose a kind together with the rule that justifies it. A box which
cannot tag zero cannot tag any other payload. -/
def operandKind? (heap : OperandHeap) (v : LCNF.LetValue .impure) :
    Option {kind // OperandProducer v kind heap} :=
  match v with
  | .lit (.nat n) =>
    if h : n ≤ maxTaggedPayload then some ⟨_, .smallNat h⟩ else none
  | .box ty _ =>
    if h : boxUsesTaggedRepresentation ty 0 = false then
      some ⟨_, .heapBox (by
        have low : (0 : UInt64).toNat ≤ maxTaggedPayload := by decide
        simp only [boxUsesTaggedRepresentation, low, decide_true, Bool.and_true] at h
        intro n
        simp only [boxUsesTaggedRepresentation, h, Bool.false_and])⟩
    else none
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
        match operandKind? heap d.value, eval : evalLetValue s d with
        | some ⟨kind, rule⟩, .ok (_rt, .value _v) =>
          go n _ ((d.fvarId, kind) :: row) (.step steps pc rule eval)
        | _, _ => ⟨s, row, steps⟩
      | _ => ⟨s, row, steps⟩

private def require? (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {caps : Array Value}

private def Capture.pass? (a : Capture s fn d ks caps) :
    Option {before // Pass a before} := do
  match pc : a.bound.control with
  | .code (.inc x count _check false _k) =>
    let ⟨same⟩ ← require? (x.name = a.decl.fvarId.name)
    let ⟨_rt, inc⟩ ← success? (incLocation a.bound.runtime s.runtime.nextLocation count)
    have h : x = a.decl.fvarId := congrArg FVarId.mk same
    return ⟨_, .retain (h ▸ pc) inc⟩
  | _ => return ⟨_, .direct⟩

/-- Read the selected forwarding argument from a named call, including
an optional retain in the caller. Track its position even if two
operands happen to evaluate to the same value. -/
def Capture.forward? (a : Capture s fn d ks caps) (i : Nat) :
    Option {h : NamedHop a // h.index = i} := do
  let ⟨before, pass⟩ ← a.pass?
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
    lookup t.hop.entry.env t.hop.parameter = some (.object (.heap t.atPap.runtime.nextLocation)) ∧
    LivePap t.hop.entry.runtime t.atPap.runtime.nextLocation t.callback t.target.params.size
      t.captured ∧
    SemanticValuesAtAbi (t.kinds.extract 0 t.captured.size).toList t.captured.toList := by
  obtain ⟨⟨n, path⟩, _, rest⟩ := t.hop.transfer .nil rfl
  obtain ⟨_, head⟩ := t.enter
  exact ⟨⟨_, head.append path⟩, rest⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
