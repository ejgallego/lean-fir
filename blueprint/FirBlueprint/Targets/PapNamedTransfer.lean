import FirBlueprint.Targets.ClosurePrefixAlignment
import FirBlueprint.Targets.ClosurePapShape
import FirBlueprint.Targets.ClosureFlowStep
import FirBlueprint.Targets.EvaluatedArguments
import FirBlueprint.Targets.PapCaptureTyping
import FirBlueprint.Targets.CallSaturation
import FirBlueprint.Targets.CallEnterExact
import FirBlueprint.Targets.InputEffect
import FirBlueprint.Targets.NamedAlias

/-!
# Passing the allocated closure through a named parameter

Follow the raw argument at an arbitrary position. Reference counts may
change before entry. Producer lets in the receiver may allocate new
objects but may not shadow the parameter used for the indirect call.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open NamedEntry

private theorem evalArgs_at {env : Env} {xs : Array (LCNF.Arg .impure)}
    {vs : Array Value} {i : Nat} {x : FVarId} {v : Value}
    (read : evalArgs env xs = .ok vs) (arg : xs[i]? = some (.fvar x))
    (hit : lookup env x = some v) : vs[i]? = some v := by
  have row := evaluatedArguments read
  rw [← Array.getElem?_toList] at arg ⊢
  generalize xs.toList = as, vs.toList = bs at row arg ⊢
  induction row generalizing i with
  | nil => cases arg
  | cons head _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj arg
      simp [evalArg, hit] at head
      simp [head]
    | succ i => exact ih (i := i) arg

/-- Each recorded binding is one real interpreter step. -/
theorem OperandSteps.trace {heap : OperandHeap} {start s : MachineState} {extra : LocalKinds}
    (steps : OperandSteps start s extra heap) :
    CoreSteps extra.length start s := by
  induction steps with
  | nil => exact .refl _
  | step _ control _ ok ih =>
    exact ih.append (.step (by simp [coreStep, control, ok, MachineState.continueWith]) (.refl _))

/-- Producer lets preserve both the source program and the caller stack. -/
theorem OperandSteps.preserved {heap : OperandHeap} {first last : MachineState} {extra : LocalKinds}
    (steps : OperandSteps first last extra heap) :
    last.program = first.program ∧ last.frames = first.frames := by
  induction steps with
  | nil => exact ⟨rfl, rfl⟩
  | step _ _ _ _ ih => exact ih

/-- A name absent from the newly bound row keeps its entry value. -/
theorem OperandSteps.frame {start s : MachineState} {extra : LocalKinds} {x : FVarId}
    {heap : OperandHeap} (steps : OperandSteps start s extra heap) (clear : findLocalKind? extra x = none) :
    lookup s.env x = lookup start.env x := by
  induction steps with
  | nil => rfl
  | step _ _ _ _ ih =>
    simp only [findLocalKind?, beq_iff_eq] at clear
    split at clear
    · contradiction
    · rename_i ne
      simp [MachineState.continueWith, Fir.LeanIR.Impure.bind, lookup, ne, ih clear]

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}

/-- A reference may be passed on as-is or retained once, at the caller
or inside the receiver. The corresponding variable lookup is required
by `Retention.transfer`. -/
inductive Retention (first : MachineState) (id : FVarId) (loc : Location) :
    MachineState → Prop where
  /-- Leave the reference count alone. -/
  | direct : Retention first id loc first
  /-- Execute the specified increment on the live closure. -/
  | retain {n : Nat} {check : Bool} {k : LCNF.Code .impure} {rt : RuntimeState}
      (control : first.control = .code (.inc id n check false k))
      (inc : incLocation first.runtime loc n = .ok rt) :
      Retention first id loc (first.continueWith rt first.env k)

/-- The caller passes the reference just bound by the PAP. -/
abbrev Pass (a : Capture s fn d ks caps) :=
  Retention a.bound a.decl.fvarId s.runtime.nextLocation

/-- The only heap change between allocation and the named call is the
increment of the new cell. Recover the increment instruction when its
amount is positive. -/
theorem Pass.heap {before : MachineState} (pass : Pass a before) :
    ∃ count,
      before.runtime.nextLocation = s.runtime.nextLocation + 1 ∧
      before.runtime.heap =
        (s.runtime.nextLocation, { object := .closure fn d.params.size caps, rc := 1 + count }) ::
          s.runtime.heap ∧
      (0 < count → ∃ check k, a.bound.control = .code (.inc a.decl.fvarId count check false k)) := by
  cases pass with
  | direct => exact ⟨0, rfl, rfl, by simp⟩
  | @retain n check k rt pc inc =>
    simp [incLocation, getLiveCell, setCell, Capture.bound, alloc, MachineState.continueWith,
      findCell?, replaceCell, Bind.bind, Except.bind] at inc
    subst rt
    exact ⟨n, rfl, rfl, fun _ => ⟨_, _, pc⟩⟩

/-- Follow the same closure through the actual increment, preserving
its payload, environment, saved stack and program. -/
theorem Retention.transfer {first last : MachineState} {id : FVarId}
    {loc : Location} {arity : Nat}
    (pass : Retention first id loc last)
    (hit : lookup first.env id = some (.object (.heap loc)))
    (live : LivePap first.runtime loc fn arity caps) :
    (∃ n, CoreSteps n first last) ∧ last.program = first.program ∧ last.env = first.env ∧
    last.frames = first.frames ∧ LivePap last.runtime loc fn arity caps := by
  cases pass with
  | direct => exact ⟨⟨_, .refl _⟩, rfl, rfl, rfl, live⟩
  | retain control inc =>
    refine ⟨⟨1, .step ?_ (.refl _)⟩, rfl, rfl, rfl, live.retain inc⟩
    simp [coreStep, control, lookupValue, hit, incValue, inc, MachineState.continueWith]

/-- A saturated named call. The bind here is that of the intermediary,
before the callback is invoked. Its parameter can occur at any index. -/
structure NamedHop (a : Capture s fn d ks caps) where
  /-- Caller state immediately before the named call. -/
  before : MachineState
  /-- Keep the allocated reference through any permitted retain. -/
  pass : Pass a before
  /-- Let binding the result of the named call. -/
  decl : LCNF.LetDecl .impure
  /-- Continuation saved in the caller’s bind frame. -/
  cont : LCNF.Code .impure
  /-- Name called directly with the closure as an argument. -/
  name : Name
  /-- Source argument syntax in call order. -/
  args : Array (LCNF.Arg .impure)
  /-- Evaluated arguments to the intermediary. -/
  values : Array Value
  /-- Declaration whose parameter will hold the reference. -/
  receiver : LCNF.Decl .impure
  /-- Code in which the indirect application occurs. -/
  body : LCNF.Code .impure
  /-- Environment at the start of the receiver body. -/
  env : Env
  /-- Kinds inferred at the named call. -/
  actual : Array AbiKind
  /-- Effective parameter row of the receiver. -/
  kinds : Array AbiKind
  /-- Position used to track the closure, even among duplicate values. -/
  index : Nat
  /-- The named call follows the allocation and optional retain. -/
  control : before.control = .code (.let decl cont)
  /-- Tie the argument list to the actual named call. -/
  call : decl.value = .fap name args
  /-- Read all arguments in the forwarding environment. -/
  read : evalArgs before.env args = .ok values
  /-- Resolve the intermediary in the allocating program. -/
  found : s.program.findDecl? name = some receiver
  /-- The intermediary has a source body. -/
  internal : receiver.value = .code body
  /-- Parameter binding cannot shadow the selected position. -/
  distinct : (receiver.params.map (·.fvarId)).toList.Nodup
  /-- Bind the complete named row at entry to the intermediary. -/
  bound : bindParams receiver.params values = .ok env
  /-- Select kinds from the resolved receiver. -/
  params : declarationParameterKinds? s.program receiver = some kinds
  /-- Include the newly allocated heap reference when classifying the call. -/
  classified : args.mapM (supportedArgKind?
    (insertLocal (a.extra ++ a.entry.locals) a.decl.fvarId .object)) = some actual
  /-- Each named argument refines its receiving formal. -/
  fits : kindsRefine actual kinds = true
  /-- The selected parameter exists. -/
  valid : index < receiver.params.size
  /-- That argument reads the variable bound by the partial application. -/
  position : args[index]? = some (.fvar a.decl.fvarId)

/-- The receiver variable at the forwarding position. -/
def NamedHop.parameter (h : NamedHop a) : FVarId :=
  (h.receiver.params[h.index]'h.valid).fvarId

private def NamedHop.pending (h : NamedHop a) : MachineState :=
  { pushBindFrame h.before h.decl h.cont with control := .invokeName h.name h.values }

/-- The receiver state with the caller’s bind frame saved. -/
def NamedHop.entry (h : NamedHop a) : MachineState :=
  { h.pending with control := .code h.body, env := h.env, joins := [] }

theorem Pass.envEq {b : MachineState} (pass : Pass a b) : b.env = a.bound.env := by
  cases pass <;> rfl

theorem NamedHop.valuesTyped (h : NamedHop a) :
    SemanticValuesAtAbi h.kinds.toList h.values.toList := by
  have typed : SemanticEnvAtLocalKinds
      (insertLocal (a.extra ++ a.entry.locals) a.decl.fvarId .object) h.before.env := by
    rw [h.pass.envEq]
    exact (a.preparation.extend a.entry.caller).bind_insertLocal .object
  exact (SemanticArgumentsAtAbi.ofKindsRefine typed h.classified h.fits).of_evalArgs h.read

/-- The named receiver starts with the effective kinds of its parameters.
Derive their interpretation from the raw call, including the new heap reference. -/
theorem NamedHop.caller (h : NamedHop a) :
    SemanticEnvAtLocalKinds (semanticParameterLocalKinds h.receiver.params.toList
      h.kinds.toList) h.entry.env := by
  exact h.valuesTyped.semanticEnv_of_bindParams
    (by rw [Array.length_toList, declarationParameterKinds?_size_of_some h.params]) h.bound

/-- Follow the actual program and live address through allocation, an
optional retain, the named call, parameter binding and producer lets.
No lookup of the final callback is an input. -/
theorem NamedHop.transfer (h : NamedHop a) {ready : MachineState} {extra : LocalKinds}
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none) :
    (∃ n, CoreSteps n a.start ready) ∧ ready.program = s.program ∧
    lookup ready.env h.parameter = some (.object (.heap s.runtime.nextLocation)) ∧
    LivePap ready.runtime s.runtime.nextLocation fn d.params.size caps ∧
    SemanticValuesAtAbi (ks.extract 0 caps.size).toList caps.toList := by
  obtain ⟨allocStep, live, typed⟩ := a.allocate
  have ref : lookup a.bound.env a.decl.fvarId = some (.object (.heap s.runtime.nextLocation)) :=
    lookup_bind_self _ _ _
  obtain ⟨⟨_, retained⟩, program, envEq, _, carried⟩ := h.pass.transfer ref live
  change h.before.program = s.program at program
  have hit := envEq.symm ▸ ref
  have selected := evalArgs_at h.read h.position hit
  have lookupAt := lookup_bindParams_getElem h.distinct h.bound h.index h.valid
  rw [Array.getElem?_eq_getElem ((bindParams_size_eq h.bound).symm ▸ h.valid)] at selected
  rw [Option.some.inj selected] at lookupAt
  have programEq := steps.preserved.1
  have frame := steps.frame clear
  refine ⟨?_, programEq.trans program, frame.trans lookupAt, LivePap.prepare
    (start := h.entry) carried steps, typed⟩
  have nonempty : h.values.isEmpty = false := by
    have lt : h.index < h.values.size := (bindParams_size_eq h.bound).symm ▸ h.valid
    have ne : h.values ≠ #[] := by intro e; simp [e] at lt
    simp [Array.isEmpty, ne]
  have call : coreStep h.before = .next h.pending := by
    simp [coreStep, h.control, evalLetValue, h.call, h.read, Bind.bind, Except.bind,
      Pure.pure, Except.pure, pending, pushBindFrame]
  have invoke : coreStep h.pending = .next h.entry := by
    have found : h.pending.program.findDecl? h.name = some h.receiver := by
      change h.before.program.findDecl? _ = _
      rw [program, h.found]
    have invoke := invokeDecl_exact_of_bindParams found h.internal h.bound nonempty
    unfold coreStep
    rw [show h.pending.control = .invokeName h.name h.values from rfl]
    simpa only [entry, nonempty, Bool.false_eq_true, ↓reduceIte] using invoke
  have made := a.preparation.trace.append (.step allocStep retained)
  exact ⟨_, made.append (.step call (.step invoke steps.trace))⟩

private theorem append_typed {ks₁ ks₂ : List AbiKind} {xs ys : List Value}
    (a : SemanticValuesAtAbi ks₁ xs) (b : SemanticValuesAtAbi ks₂ ys) :
    SemanticValuesAtAbi (ks₁ ++ ks₂) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head ih

private theorem join_rows {args : Array Value}
    (short : caps.size ≤ ks.size)
    (left : SemanticValuesAtAbi (ks.extract 0 caps.size).toList caps.toList)
    (right : SemanticValuesAtAbi (ks.extract caps.size ks.size).toList args.toList) :
    SemanticValuesAtAbi ks.toList (caps ++ args).toList := by
  simpa only [← Array.toList_append, Array.extract_append_extract, Nat.zero_min,
    Nat.max_eq_right short, Array.extract_size] using append_typed left right

/-- The continuation and binding actually established by the saturated
call. Keep the continuation from the call site, including its join points. -/
structure CallbackSource (ready t : MachineState) (decl : LCNF.LetDecl .impure)
    (k : LCNF.Code .impure) (d : LCNF.Decl .impure) (args : Array Value)
    (body : LCNF.Code .impure) : Prop where
  /-- The selected declaration supplies an internal body. -/
  internal : d.value = .code body
  /-- The next source instruction belongs to that body. -/
  control : t.control = .code body
  /-- The callback environment binds the entire argument row in order. -/
  bound : bindParams d.params args = .ok t.env
  /-- The receiver’s result binding is still the top frame. -/
  stack : t.frames = (pushBindFrame ready decl k).frames

/-- A nonempty indirect let pushes its own bind frame. Neither a
compiled call site nor a valid closure is needed until invocation. -/
theorem pushIndirect {ready : MachineState} {decl : LCNF.LetDecl .impure}
    {k : LCNF.Code .impure} {id : FVarId} {v : Value}
    {args : Array (LCNF.Arg .impure)} {vs : Array Value}
    (control : ready.control = .code (.let decl k))
    (call : decl.value = .fvar id args)
    (hit : lookup ready.env id = some v)
    (read : evalArgs ready.env args = .ok vs)
    (nonempty : args.isEmpty = false) :
    coreStep ready = .next { pushBindFrame ready decl k with control := .invokeValue v vs } := by
  have positive : vs.isEmpty = false := by
    simpa only [Array.isEmpty, evalArgs_size_of_ok read] using nonempty
  simp [coreStep, control, evalLetValue, call, lookupValue, hit, read, positive,
    Bind.bind, Except.bind, Pure.pure, Except.pure, pushBindFrame]

/-- At saturation the typed supplied arguments fill exactly the suffix
of the resolved declaration. Invoke it with the actual bind frame, even
when the receiver has retained the closure since it was passed in. -/
theorem Capture.invokeTyped (a : Capture s fn d ks caps) {ready : MachineState}
    (decl : LCNF.LetDecl .impure) (k : LCNF.Code .impure)
    {body : LCNF.Code .impure} {vs : Array Value} {consumed : RuntimeState}
    (program : ready.program = s.program)
    (supplied : SemanticValuesAtAbi (ks.extract caps.size ks.size).toList vs.toList)
    (internal : d.value = .code body)
    (take : takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, fn, d.params.size, caps)) :
    let pending : MachineState := { pushBindFrame ready decl k with
      control := .invokeValue (.object (.heap s.runtime.nextLocation)) vs }
    caps.size + vs.size = d.params.size ∧
    ∃ t, coreStep pending = .next t ∧ CallbackSource ready t decl k d (caps ++ vs) body ∧
      t.runtime = consumed ∧ SemanticValuesAtAbi ks.toList (caps ++ vs).toList := by
  intro pending
  have short : caps.size < d.params.size := by rw [evalArgs_size_of_ok a.read]; exact a.short
  have size := declarationParameterKinds?_size_of_some a.params
  have typed := join_rows (by omega) a.allocate.2.2 supplied
  have total : (caps ++ vs).size = d.params.size := by simpa [size] using typed.length.symm
  have arity : caps.size + vs.size = d.params.size := by simpa using total
  have positive : (caps ++ vs).isEmpty = false := by
    simp only [Array.isEmpty, total, decide_eq_false_iff_not]
    omega
  have found : ({ pending with runtime := consumed } : MachineState).program.findDecl? fn =
      some d := by
    change ready.program.findDecl? fn = some d
    rw [program, a.found]
  obtain ⟨env, bound, invoked⟩ := invokeDecl_exact found internal total positive
  refine ⟨arity, { pending with runtime := consumed, control := .code body, env, joins := [] },
    ?_, ⟨internal, rfl, bound, rfl⟩, rfl, typed⟩
  simpa only [coreStep, pending, invokeClosure, pushBindFrame, take] using invoked

/-- Resume the receiver at the binding following the indirect call. -/
def resumeReceiver (ready t : MachineState) (decl : LCNF.LetDecl .impure)
    (k : LCNF.Code .impure) (value : Value) : MachineState :=
  {t with
    control := .code k
    env := bind ready.env decl.fvarId value
    joins := ready.joins
    frames := ready.frames}

/-- Return a local to the actual pending binder, preserving the remaining
stack. Neither the call kind nor the origin of the local matters. -/
theorem return_to_bind {t : MachineState} {id x : FVarId} {value : Value}
    {k : LCNF.Code .impure} {env : Env} {joins : JoinEnv} {frames}
    (control : t.control = .code (.return id)) (hit : lookup t.env id = some value)
    (stack : t.frames = .bind x k env joins :: frames) :
    CoreSteps 2 t {t with control := .code k, env := bind env x value, joins, frames} := by
  refine .step (second := {t with control := .yielded value}) ?_ (.step ?_ (.refl _))
  · simp [coreStep, control, lookupValue, hit]
  · simp [coreStep, stack]

/-- At the callback entry we can type parameter lookups using the
original operands, before widening to the callback signature. Both
lookup rows follow the same insertion order as the actual binding. -/
theorem NamedHop.originEnv (h : NamedHop a)
    {ready t : MachineState} {decl : LCNF.LetDecl .impure} {ctx : Fir.Wasm.Context}
    {k body : LCNF.Code .impure} {extra : LocalKinds} {actual : Array AbiKind}
    (site : SaturatedClosureCallSite ctx decl ready.env)
    (steps : OperandSteps h.entry ready extra)
    (classified : site.args.mapM (supportedArgKind? (extra ++
      semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList)) = some actual)
    (source : CallbackSource ready t decl k d (caps ++ site.semanticArgs) body) :
    SemanticEnvAtLocalKinds (semanticParameterLocalKinds d.params.toList
      (a.actual.toList ++ actual.toList)) t.env := by
  have left := a.preparation.values a.entry.caller a.classified (kindsRefine_refl _) a.read
  have right := steps.values h.caller classified (kindsRefine_refl _) site.argumentsEvaluated
  have typed : SemanticValuesAtAbi (a.actual.toList ++ actual.toList)
      (caps ++ site.semanticArgs).toList := by
    rw [Array.toList_append]
    exact append_typed left right
  refine typed.semanticEnv_of_bindParams ?_ source.bound
  rw [typed.length, Array.length_toList, NamedEntry.bindParams_size_eq source.bound]

/-- A returned parameter is bound at callback entry. Yield it and
restore the receiver's saved environment and join points. -/
theorem CallbackSource.project
    {ready t : MachineState} {decl : LCNF.LetDecl .impure}
    {k : LCNF.Code .impure} {d : LCNF.Decl .impure} {args : Array Value} {id : FVarId}
    (source : CallbackSource ready t decl k d args (.return id))
    (member : ∃ p ∈ d.params.toList, p.fvarId.name = id.name) :
    ∃ value, lookup t.env id = some value ∧
      NamedEntry.CoreSteps 2 t (resumeReceiver ready t decl k value) := by
  obtain ⟨value, hit⟩ := (lookup_bindParams_iff source.bound).mpr member
  exact ⟨value, hit, return_to_bind source.control hit source.stack⟩

/-- Recover the callback argument row and the actual bind at entry.
The supplied binds are for the enclosing function and the intermediary.
The indirect call is observed through two source steps, before and after
pushing its bind frame. Its closure, target and payload are outputs. -/
theorem NamedHop.enter (h : NamedHop a) {ready pending t : MachineState}
    {decl : LCNF.LetDecl .impure} {k body : LCNF.Code .impure}
    {args : Array (LCNF.Arg .impure)} {vs : Array Value}
    {extra : LocalKinds} {actual : Array AbiKind}
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (control : ready.control = .code (.let decl k))
    (call : decl.value = .fvar h.parameter args)
    (classified : args.mapM (supportedArgKind? (extra ++
      semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList)) = some actual)
    (fits : kindsRefine actual (ks.extract caps.size ks.size) = true)
    (read : evalArgs ready.env args = .ok vs)
    (nonempty : args.isEmpty = false)
    (push : coreStep ready = .next pending) (invoke : coreStep pending = .next t)
    (entered : t.control = .code body) (same : t.frames = pending.frames) :
    (∃ n, CoreSteps n a.start t) ∧ pending.program = s.program ∧
    lookup ready.env h.parameter = some (.object (.heap s.runtime.nextLocation)) ∧
    takeClosureApplication pending.runtime s.runtime.nextLocation =
      .ok (t.runtime, fn, d.params.size, caps) ∧
    CallbackSource ready t decl k d (caps ++ vs) body ∧
    invokeClosure pending (.object (.heap s.runtime.nextLocation)) vs = .next t ∧
    (caps ++ vs).size = d.params.size ∧
    SemanticValuesAtAbi ks.toList (caps ++ vs).toList := by
  obtain ⟨⟨_, path⟩, prog, hit, live, left⟩ := h.transfer steps clear
  have toCall := pushIndirect control call hit read nonempty
  have eq := CoreResult.next.inj (push.symm.trans toCall)
  have pc : pending.control = .invokeValue (.object (.heap s.runtime.nextLocation)) vs :=
    congrArg MachineState.control eq
  have program := (congrArg MachineState.program eq).trans prog
  have here : LivePap pending.runtime s.runtime.nextLocation fn d.params.size caps := by
    rw [eq]
    exact live
  obtain ⟨loc, rt, name, n, fixed, atLoc, take, invokeDecl⟩ :=
    closure_invoke_invert pc invoke
  cases ObjectRef.heap.inj (Value.object.inj atLoc)
  obtain ⟨nameEq, arityEq, fixedEq⟩ := here.take take
  subst name n fixed
  obtain ⟨target, found, internal, arity, bound, runtime⟩ := invokeDecl_saturated_invert invokeDecl entered same
  change pending.program.findDecl? _ = _ at found
  rw [program, a.found] at found
  cases found
  have short : caps.size < ks.size := by
    rw [declarationParameterKinds?_size_of_some a.params, evalArgs_size_of_ok a.read]
    exact a.short
  refine ⟨⟨_, path.append (.step push (.step invoke (.refl _)))⟩, program, hit, ?_,
    ⟨internal, entered, bound, by rw [same, eq]⟩, ?_,
    arity, join_rows short.le left (steps.values h.caller classified fits read)⟩
  · rw [runtime]; exact take
  · simpa only [coreStep, pc] using invoke

/-! ## Exact static-to-semantic shape transport across a named call -/

/-- Exact static `ClosureShape` determined by a `Capture` site. -/
def Capture.exactShape (_a : Capture s fn d ks caps) : ClosureShape :=
  { function := fn, arity := d.params.size, fixed := caps.size }

/-- Erase every variable bound by an `OperandSteps` prefix from a
`ClosureShapes` table in execution order. -/
def eraseClosureShapes (shapes : ClosureShapes) (extra : LocalKinds) : ClosureShapes :=
  extra.foldr (fun entry acc => insertClosureShape acc entry.1 none) shapes

/-- Producer lets (`OperandProducer`) always pass `closureApplicationSafe`
and clear their result binder in `ClosureShapes`. -/
theorem OperandProducer.closureFlow {prog : Fir.LeanIR.ImpureProgram}
    {shapes : ClosureShapes} {val : LCNF.LetValue .impure} {kind : AbiKind}
    {result : Value} (p : OperandProducer val result kind) :
    closureApplicationSafe shapes val = true ∧
    closureResultShape? prog shapes val = none := by
  cases p <;> simp [closureApplicationSafe, closureResultShape?]

/-- An unshadowed variable keeps its exact `ClosureShape` across
`eraseClosureShapes`. -/
theorem findClosureShape?_eraseClosureShapes_of_none {shapes : ClosureShapes}
    {extra : LocalKinds} {x : FVarId} (clear : findLocalKind? extra x = none) :
    findClosureShape? (eraseClosureShapes shapes extra) x = findClosureShape? shapes x := by
  induction extra with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨y, k⟩
    simp only [findLocalKind?, beq_iff_eq] at clear
    split at clear
    · contradiction
    · rename_i ne
      have neId : y ≠ x := fun h => ne (congrArg FVarId.name h)
      simp only [eraseClosureShapes, List.foldr_cons]
      rw [findClosureShape?_insertClosureShape_ne _ _ neId]
      exact ih clear

/-- `OperandSteps` preserves `closureFlowSafeCode` while erasing each bound
producer variable from the static shape table. -/
theorem OperandSteps.closureFlowSafeCode_eq {start ready : MachineState} {extra : LocalKinds}
    {prog : Fir.LeanIR.ImpureProgram} {shapes : ClosureShapes}
    {startCode readyCode : LCNF.Code .impure}
    (steps : OperandSteps start ready extra)
    (hStart : start.control = .code startCode)
    (hReady : ready.control = .code readyCode) :
    closureFlowSafeCode prog shapes startCode =
      closureFlowSafeCode prog (eraseClosureShapes shapes extra) readyCode := by
  induction steps generalizing readyCode with
  | nil =>
    rw [hStart] at hReady
    cases Control.code.inj hReady
    rfl
  | @step mid kinds decl k kind rt v prior control producer ok ih =>
    simp only [MachineState.continueWith, Control.code.injEq] at hReady
    subst hReady
    rw [ih control, closureFlowSafeCode_let]
    obtain ⟨appSafe, resNone⟩ := producer.closureFlow (prog := prog)
      (shapes := eraseClosureShapes shapes kinds)
    rw [appSafe, resNone, Bool.true_and]
    rfl

/-- Caller shape table immediately after executing the `.pap` binding `a.decl`. -/
def Capture.callerShapesAfterPap (a : Capture s fn d ks caps) (callerShapes : ClosureShapes) :
    ClosureShapes :=
  insertClosureShape callerShapes a.decl.fvarId
    (closureResultShape? s.program callerShapes a.decl.value)

/-- Callee shape table seeded along the actual named-call argument row. -/
def NamedHop.seededShapes (h : NamedHop a) (callerShapes : ClosureShapes) : ClosureShapes :=
  seedClosureShapes (a.callerShapesAfterPap callerShapes) h.receiver.params h.args

/-- Callee shape table at `ready`, after erasing producer lets in `extra`. -/
def NamedHop.readyShapes (h : NamedHop a) (callerShapes : ClosureShapes) (extra : LocalKinds) :
    ClosureShapes :=
  eraseClosureShapes (h.seededShapes callerShapes) extra

private theorem NamedHop.params_size_eq_args (h : NamedHop a) :
    h.receiver.params.size = h.args.size := by
  have h1 := bindParams_size_eq h.bound
  have h2 := evalArgs_size_of_ok h.read
  omega

/-- The chosen parameter receives the descriptor built at the allocation
site. This holds at any argument position and allows repeated operands. -/
theorem NamedHop.transferShape (h : NamedHop a) (callerShapes : ClosureShapes) :
    findClosureShape? (h.seededShapes callerShapes) h.parameter = some a.exactShape := by
  obtain ⟨_, _, tracked, _, _, _⟩ :=
    closurePap_shape (shapes := callerShapes) (runtime := s.runtime) a.pap a.found a.read a.short
  unfold NamedHop.seededShapes NamedHop.parameter
  rw [findClosureShape?_seedClosureShapes_getElem _ h.distinct h.params_size_eq_args h.index h.valid]
  have pos := h.position
  rw [Array.getElem?_eq_getElem (h.params_size_eq_args ▸ h.valid)] at pos
  rw [Option.some.inj pos]
  exact tracked

/-- A single receiver check applies to any caller supplying the same
remaining arity. Recover the exact descriptor from this edge and keep it
through the receiver's producer lets. The template need not name the
closure that the machine will use. -/
theorem NamedHop.readyFlow (h : NamedHop a)
    {ready : MachineState} {extra : LocalKinds}
    (callerShapes : ClosureShapes) {readyCode : LCNF.Code .impure}
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (control : ready.control = .code readyCode)
    (template : ClosureShape)
    (sameRem : remainingArity template = remainingArity a.exactShape)
    (templateSafe : closureFlowSafeCode s.program
      (insertClosureShape [] h.parameter (some template)) h.body = true) :
    findClosureShape? (h.readyShapes callerShapes extra) h.parameter = some a.exactShape ∧
    closureFlowSafeCode s.program (h.readyShapes callerShapes extra) readyCode = true := by
  have atSeed := h.transferShape callerShapes
  unfold NamedHop.readyShapes
  rw [findClosureShape?_eraseClosureShapes_of_none clear, atSeed,
    ← steps.closureFlowSafeCode_eq rfl control]
  refine ⟨rfl, closureFlowSafeCode_mono _ ?_ _ templateSafe⟩
  intro x n found
  unfold findRemainingArity? at found ⊢
  rw [findClosureShape?_insertClosureShape] at found
  split at found
  · rename_i eq
    have sameX : h.parameter = x := congrArg FVarId.mk (beq_iff_eq.mp eq)
    rw [← sameX, atSeed]
    simpa only [Option.map_some, sameRem] using found
  · simp [findClosureShape?] at found

/-- Producer lets and a possible receiver retain preserve the closure
passed by the caller. The first indirect application observes that
closure and pushes its own frame, for any residual arity. -/
theorem NamedHop.applyReceiver (h : NamedHop a)
    {prepared ready : MachineState} {extra : LocalKinds}
    {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {args : Array (LCNF.Arg .impure)} {vs : Array Value} {consumed : RuntimeState}
    (steps : OperandSteps h.entry prepared extra)
    (clear : findLocalKind? extra h.parameter = none)
    (retain : Retention prepared h.parameter s.runtime.nextLocation ready)
    (control : ready.control = .code (.let decl k))
    (call : decl.value = .fvar h.parameter args)
    (read : evalArgs ready.env args = .ok vs)
    (nonempty : args.isEmpty = false)
    (success : ∃ name arity fixed, takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, name, arity, fixed)) :
    (∃ n, CoreSteps n a.start ready) ∧ ready.program = s.program ∧
    ready.frames = h.entry.frames ∧ ready.env = prepared.env ∧
    lookup ready.env h.parameter = some (.object (.heap s.runtime.nextLocation)) ∧
    coreStep ready = .next { pushBindFrame ready decl k with
      control := .invokeValue (.object (.heap s.runtime.nextLocation)) vs } ∧
    takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, fn, d.params.size, caps) := by
  obtain ⟨⟨_, path⟩, prog, hit, live, _⟩ := h.transfer steps clear
  obtain ⟨⟨_, kept⟩, program, env, frames, here⟩ := retain.transfer hit live
  have lookupAt := (congrArg (fun e => lookup e h.parameter) env).trans hit
  obtain ⟨name, arity, fixed, take⟩ := success
  obtain ⟨rfl, rfl, rfl⟩ := here.take take
  exact ⟨⟨_, path.append kept⟩, program.trans prog, frames.trans steps.preserved.2,
    env, lookupAt, pushIndirect control call lookupAt read nonempty, take⟩

/-- At saturation, a successful take and the evaluated operands determine
the callback entry. Neither the compiler's site nor a flow check is an
input. The trace starts in the caller, before allocating the closure. -/
theorem NamedHop.invokeSaturated (h : NamedHop a)
    {prepared ready : MachineState} {extra : LocalKinds}
    {decl : LCNF.LetDecl .impure} {k body : LCNF.Code .impure} {actual : Array AbiKind}
    {args : Array (LCNF.Arg .impure)} {vs : Array Value} {consumed : RuntimeState}
    (steps : OperandSteps h.entry prepared extra)
    (clear : findLocalKind? extra h.parameter = none)
    (retain : Retention prepared h.parameter s.runtime.nextLocation ready)
    (control : ready.control = .code (.let decl k))
    (call : decl.value = .fvar h.parameter args)
    (read : evalArgs ready.env args = .ok vs)
    (nonempty : args.isEmpty = false)
    (classified : args.mapM (supportedArgKind? (extra ++
      semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList)) = some actual)
    (fits : kindsRefine actual (ks.extract caps.size ks.size) = true)
    (internal : d.value = .code body)
    (success : ∃ name arity fixed, takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, name, arity, fixed)) :
    let pending : MachineState := { pushBindFrame ready decl k with
      control := .invokeValue (.object (.heap s.runtime.nextLocation)) vs }
    (∃ n, CoreSteps n a.start ready) ∧ ready.frames = h.entry.frames ∧
    lookup ready.env h.parameter = some (.object (.heap s.runtime.nextLocation)) ∧
    takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, fn, d.params.size, caps) ∧
    caps.size + vs.size = d.params.size ∧ coreStep ready = .next pending ∧
    ∃ t, coreStep pending = .next t ∧ CallbackSource ready t decl k d (caps ++ vs) body ∧
      t.runtime = consumed ∧ SemanticValuesAtAbi ks.toList (caps ++ vs).toList := by
  obtain ⟨path, prog, frames, env, hit, push, take⟩ :=
    h.applyReceiver steps clear retain control call read nonempty success
  rw [env] at read
  obtain ⟨arity, entered⟩ := a.invokeTyped decl k prog (steps.values h.caller classified fits read)
    internal take
  exact ⟨path, frames, hit, take, arity, push, entered⟩

/-- Strict underapplication across a named call (such as `grow` advancing
`1/3 → 2/3` or `3/5 → 4/5`). Uses an arity-only check on `h.body` together
with the exact transported shape to step both static `ClosureShapes` and the
live runtime closure to the enlarged closure at `consumed.nextLocation`. -/
theorem NamedHop.underapply_of_flow (h : NamedHop a)
    {ready : MachineState} {extra : LocalKinds}
    (callerShapes : ClosureShapes)
    {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {args : Array (LCNF.Arg .impure)} {vs : Array Value}
    {consumed : RuntimeState}
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (control : ready.control = .code (.let decl k))
    (call : decl.value = .fvar h.parameter args)
    (read : evalArgs ready.env args = .ok vs)
    (nonempty : args.isEmpty = false)
    (template : ClosureShape)
    (sameRem : remainingArity template = remainingArity a.exactShape)
    (templateSafe : closureFlowSafeCode s.program
      (insertClosureShape [] h.parameter (some template)) h.body = true)
    (under : args.size < remainingArity a.exactShape)
    (success : ∃ name arity fixed, takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, name, arity, fixed)) :
    let readyShapes := h.readyShapes callerShapes extra
    let nextShapes := insertClosureShape readyShapes decl.fvarId
      (closureResultShape? s.program readyShapes decl.value)
    let nextShape : ClosureShape := { a.exactShape with fixed := caps.size + args.size }
    let nextRuntime := Fir.Wasm.Concrete.semanticClosureResult consumed fn d.params.size (caps ++ vs)
    let nextState : MachineState :=
      { ready with
        control := .code k
        env := bind ready.env decl.fvarId (.object (.heap consumed.nextLocation))
        runtime := nextRuntime }
    0 < remainingArity nextShape ∧
    findClosureShape? nextShapes decl.fvarId = some nextShape ∧
    closureFlowSafeCode s.program nextShapes k = true ∧
    (∃ n, CoreSteps n a.start nextState) ∧
    nextState.program = s.program ∧
    lookup nextState.env decl.fvarId = some (.object (.heap consumed.nextLocation)) ∧
    LivePap nextState.runtime consumed.nextLocation fn d.params.size (caps ++ vs) := by
  obtain ⟨⟨_, path⟩, progEq, _, _, _, push, take⟩ :=
    h.applyReceiver steps clear .direct control call read nonempty success
  obtain ⟨atReady, readySafe⟩ :=
    h.readyFlow callerShapes steps clear control template sameRem templateSafe
  obtain ⟨shape, found, _, contSafe, underShape, _⟩ :=
    closureFlow_step_fvar call nonempty readySafe
  rw [atReady] at found
  cases Option.some.inj found
  have vsSize : vs.size = args.size := evalArgs_size_of_ok read
  have totalUnder : (caps ++ vs).size < d.params.size := by
    rw [Array.size_append, vsSize]
    dsimp only [remainingArity, Capture.exactShape] at under
    omega
  let pending : MachineState :=
    { pushBindFrame ready decl k with
      control := .invokeValue (.object (.heap s.runtime.nextLocation)) vs }
  let yielded : MachineState :=
    { pending with
      control := .yielded (.object (.heap consumed.nextLocation))
      runtime := Fir.Wasm.Concrete.semanticClosureResult consumed fn d.params.size (caps ++ vs) }
  let nextState : MachineState :=
    { ready with
      control := .code k
      env := bind ready.env decl.fvarId (.object (.heap consumed.nextLocation))
      runtime := Fir.Wasm.Concrete.semanticClosureResult consumed fn d.params.size (caps ++ vs) }
  have step2 : coreStep pending = .next yielded := by
    have foundFn : ready.program.findDecl? fn = some d := by
      rw [progEq, a.found]
    simp only [coreStep, pending, invokeClosure, pushBindFrame, take, invokeDecl, foundFn,
      totalUnder, Bool.false_eq_true, ↓reduceIte, MachineState.withValue, alloc, yielded,
      Fir.Wasm.Concrete.semanticClosureResult, Fir.Wasm.Concrete.semanticClosureCell]
  have step3 : coreStep yielded = .next nextState := by
    simp [coreStep, yielded, pending, pushBindFrame, nextState]
  have nextRemPos : 0 < remainingArity { a.exactShape with fixed := caps.size + args.size } := by
    dsimp only [remainingArity, Capture.exactShape] at under ⊢
    omega
  have liveNext :
      LivePap nextState.runtime consumed.nextLocation fn d.params.size (caps ++ vs) :=
    ⟨Nat.lt_succ_self _,
      ⟨Fir.Wasm.Concrete.semanticClosureCell fn d.params.size (caps ++ vs),
        by simp [nextState, Fir.Wasm.Concrete.semanticClosureResult, findCell?], rfl, rfl⟩⟩
  exact ⟨nextRemPos, underShape under, contSafe,
    ⟨_, path.append (.step push (.step step2 (.step step3 (.refl _))))⟩,
    progEq, lookup_bind_self _ _ _, liveNext⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
