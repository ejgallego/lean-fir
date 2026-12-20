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

private theorem OperandSteps.before {start s stop : MachineState} {extra : LocalKinds}
    (steps : OperandSteps start s extra) (tail : ∃ n, CoreSteps n s stop) :
    ∃ n, CoreSteps n start stop := by
  induction steps with
  | nil => exact tail
  | step _ control _ ok ih =>
    obtain ⟨n, rest⟩ := tail
    exact ih ⟨n + 1, .step (by simp [coreStep, control, ok, MachineState.continueWith]) rest⟩

/-- Producer lets preserve both the source program and the caller stack. -/
theorem OperandSteps.preserved {first last : MachineState} {extra : LocalKinds}
    (steps : OperandSteps first last extra) :
    last.program = first.program ∧ last.frames = first.frames := by
  induction steps with
  | nil => exact ⟨rfl, rfl⟩
  | step _ _ _ _ ih => exact ih

private theorem OperandSteps.frame {start s : MachineState} {extra : LocalKinds} {x : FVarId}
    (steps : OperandSteps start s extra) (clear : findLocalKind? extra x = none) :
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

/-- Pass the original reference directly or after a source retain.
The latter makes shared takes reachable from a fresh allocation. -/
inductive Pass (a : Capture s fn d ks caps) : MachineState → Prop where
  /-- Forward the fresh reference with its original owner count. -/
  | direct : Pass a a.bound
  /-- Run a nonpersistent increment on the actual allocation address. -/
  | retain {n : Nat} {check : Bool} {k : LCNF.Code .impure} {rt : RuntimeState}
      (control : a.bound.control = .code (.inc a.decl.fvarId n check false k))
      (inc : incLocation a.bound.runtime s.runtime.nextLocation n = .ok rt) :
      Pass a (a.bound.continueWith rt a.bound.env k)

private theorem Pass.transfer {before : MachineState}
    (pass : Pass a before)
    (live : LivePap a.bound.runtime s.runtime.nextLocation fn d.params.size caps) :
    (∃ n, CoreSteps n a.bound before) ∧ before.program = s.program ∧
    lookup before.env a.decl.fvarId = some (.object (.heap s.runtime.nextLocation)) ∧
    LivePap before.runtime s.runtime.nextLocation fn d.params.size caps := by
  have hit : lookup a.bound.env a.decl.fvarId = some (.object (.heap s.runtime.nextLocation)) :=
    lookup_bind_self _ _ _
  cases pass with
  | direct => exact ⟨⟨_, .refl _⟩, rfl, hit, live⟩
  | retain control inc =>
    refine ⟨⟨1, .step ?_ (.refl _)⟩, rfl, hit, live.retain inc⟩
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

private theorem chain {x y z : MachineState} {m n : Nat}
    (first : CoreSteps m x y) (second : CoreSteps n y z) : ∃ l, CoreSteps l x z := by
  induction first with
  | refl => exact ⟨_, second⟩
  | step head _ ih =>
    obtain ⟨_, tail⟩ := ih second
    exact ⟨_, .step head tail⟩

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
  obtain ⟨⟨_, retained⟩, program, hit, carried⟩ := h.pass.transfer live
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
  obtain ⟨_, prepared⟩ := steps.before ⟨_, .refl _⟩
  exact a.preparation.before (chain (.step allocStep retained) (.step call (.step invoke prepared)))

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
  internal : d.value = .code body
  control : t.control = .code body
  bound : bindParams d.params args = .ok t.env
  stack : t.frames = (pushBindFrame ready decl k).frames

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
  have notEmpty : vs.isEmpty = false := by
    simpa only [Array.isEmpty, evalArgs_size_of_ok read] using nonempty
  have toCall : coreStep ready =
      .next { pushBindFrame ready decl k with
        control := .invokeValue (.object (.heap s.runtime.nextLocation)) vs } := by
    simp [coreStep, control, evalLetValue, call, lookupValue, hit, read, notEmpty,
      Bind.bind, Except.bind, Pure.pure, Except.pure, pushBindFrame]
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
  refine ⟨chain path (.step push (.step invoke (.refl _))), program, hit, ?_,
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
    (p : OperandProducer val kind) :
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

/-- Both ownership transfers (`Pass.direct` and `Pass.retain`) leave
`closureFlowSafeCode` invariant across the optional `.inc`. -/
theorem Pass.closureFlowSafeCode_eq {before : MachineState}
    {shapes : ClosureShapes} {beforeCode : LCNF.Code .impure}
    (pass : Pass a before)
    (hBefore : before.control = .code beforeCode) :
    closureFlowSafeCode s.program shapes a.cont =
      closureFlowSafeCode s.program shapes beforeCode := by
  cases pass with
  | direct =>
    simp only [Capture.bound, MachineState.continueWith, Control.code.injEq] at hBefore
    subst hBefore
    rfl
  | retain control _ =>
    simp only [Capture.bound, MachineState.continueWith, Control.code.injEq] at control hBefore
    rw [control, ← hBefore, closureFlowSafeCode]

/-- Caller shape table immediately after executing the `.pap` binding `a.decl`. -/
def NamedHop.callerShapesAfterPap (_h : NamedHop a) (callerShapes : ClosureShapes) :
    ClosureShapes :=
  insertClosureShape callerShapes a.decl.fvarId
    (closureResultShape? s.program callerShapes a.decl.value)

/-- Callee shape table seeded along the actual named-call argument row. -/
def NamedHop.seededShapes (h : NamedHop a) (callerShapes : ClosureShapes) : ClosureShapes :=
  seedClosureShapes (h.callerShapesAfterPap callerShapes) h.receiver.params h.args

/-- Callee shape table at `ready`, after erasing producer lets in `extra`. -/
def NamedHop.readyShapes (h : NamedHop a) (callerShapes : ClosureShapes) (extra : LocalKinds) :
    ClosureShapes :=
  eraseClosureShapes (h.seededShapes callerShapes) extra

private theorem NamedHop.params_size_eq_args (h : NamedHop a) :
    h.receiver.params.size = h.args.size := by
  have h1 := bindParams_size_eq h.bound
  have h2 := evalArgs_size_of_ok h.read
  omega

/-- Exact static-to-semantic shape transport across a named call.
Combines `closurePap_shape`, the selected argument at `h.index`, distinct
receiver parameter binding, unshadowed `OperandSteps`, and `NamedHop.transfer`
without assuming any receiver lookup or `closureFlowSafeCode` hypothesis. -/
theorem NamedHop.transferShape (h : NamedHop a) {ready : MachineState} {extra : LocalKinds}
    (callerShapes : ClosureShapes) {readyCode : LCNF.Code .impure}
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (hReady : ready.control = .code readyCode) :
    BoundedShape a.exactShape ∧
    0 < remainingArity a.exactShape ∧
    findClosureShape? (h.callerShapesAfterPap callerShapes) a.decl.fvarId = some a.exactShape ∧
    argClosureShape? (h.callerShapesAfterPap callerShapes)
      (h.args[h.index]'(h.params_size_eq_args ▸ h.valid)) = some a.exactShape ∧
    findClosureShape? (h.seededShapes callerShapes) h.parameter = some a.exactShape ∧
    findClosureShape? (h.readyShapes callerShapes extra) h.parameter = some a.exactShape ∧
    closureFlowSafeCode s.program (h.seededShapes callerShapes) h.body =
      closureFlowSafeCode s.program (h.readyShapes callerShapes extra) readyCode ∧
    (∃ n, CoreSteps n a.start ready) ∧ ready.program = s.program ∧
    lookup ready.env h.parameter = some (.object (.heap s.runtime.nextLocation)) ∧
    LivePap ready.runtime s.runtime.nextLocation fn d.params.size caps ∧
    SemanticValuesAtAbi (ks.extract 0 caps.size).toList caps.toList := by
  obtain ⟨_, lt, tracked, _, _, _⟩ :=
    closurePap_shape (shapes := callerShapes) (runtime := s.runtime) a.pap a.found a.read a.short
  have bounded : BoundedShape a.exactShape := Nat.le_of_lt lt
  have posRem : 0 < remainingArity a.exactShape := by
    dsimp only [remainingArity, Capture.exactShape]
    omega
  have atArg :
      argClosureShape? (h.callerShapesAfterPap callerShapes)
        (h.args[h.index]'(h.params_size_eq_args ▸ h.valid)) = some a.exactShape := by
    have hPos := h.position
    rw [Array.getElem?_eq_getElem (h.params_size_eq_args ▸ h.valid)] at hPos
    rw [Option.some.inj hPos]
    exact tracked
  have atSeed :
      findClosureShape? (h.seededShapes callerShapes) h.parameter = some a.exactShape := by
    unfold NamedHop.seededShapes NamedHop.parameter
    rw [findClosureShape?_seedClosureShapes_getElem _ h.distinct h.params_size_eq_args h.index h.valid]
    exact atArg
  have atReady :
      findClosureShape? (h.readyShapes callerShapes extra) h.parameter = some a.exactShape := by
    unfold NamedHop.readyShapes
    rw [findClosureShape?_eraseClosureShapes_of_none clear, atSeed]
  have flowEq :
      closureFlowSafeCode s.program (h.seededShapes callerShapes) h.body =
        closureFlowSafeCode s.program (h.readyShapes callerShapes extra) readyCode :=
    steps.closureFlowSafeCode_eq rfl hReady
  obtain ⟨path, progEq, hit, live, typed⟩ := h.transfer steps clear
  exact ⟨bounded, posRem, tracked, atArg, atSeed, atReady, flowEq,
    path, progEq, hit, live, typed⟩

/-- Arity-only consumer: any single-parameter `closureFlowSafeCode` check on
`h.body` with a template of equal remaining arity upgrades through
`NamedHop.transferShape` to `closureFlowSafeCode` at `ready` under the exact
transported shape table `h.readyShapes callerShapes extra`. -/
theorem NamedHop.readyFlow_of_remainingArity (h : NamedHop a)
    {ready : MachineState} {extra : LocalKinds}
    (callerShapes : ClosureShapes) {readyCode : LCNF.Code .impure}
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (hReady : ready.control = .code readyCode)
    (template : ClosureShape)
    (sameRem : remainingArity template = remainingArity a.exactShape)
    (templateSafe : closureFlowSafeCode s.program
      (insertClosureShape [] h.parameter (some template)) h.body = true) :
    closureFlowSafeCode s.program (h.readyShapes callerShapes extra) readyCode = true := by
  obtain ⟨_, _, _, atArg, _, _, flowEq, _, _, _, _, _⟩ :=
    h.transferShape callerShapes steps clear hReady
  have exactSeedSafe :
      closureFlowSafeCode s.program
        (insertClosureShape [] h.parameter (some a.exactShape)) h.body = true := by
    rw [← closureFlowSafeCode_seed_congr_remainingArity s.program [] h.parameter sameRem h.body]
    exact templateSafe
  have sub :
      ClosureShapesSub
        (insertClosureShape [] h.parameter (some a.exactShape))
        (h.seededShapes callerShapes) :=
    closureShapesSub_single_seed h.distinct h.params_size_eq_args atArg
  have seededSafe : closureFlowSafeCode s.program (h.seededShapes callerShapes) h.body = true :=
    closureFlowSafeCode_mono s.program sub h.body exactSeedSafe
  rw [← flowEq]
  exact seededSafe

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
    (take : takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, fn, d.params.size, caps)) :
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
    BoundedShape nextShape ∧
    0 < remainingArity nextShape ∧
    findClosureShape? nextShapes decl.fvarId = some nextShape ∧
    closureFlowSafeCode s.program nextShapes k = true ∧
    (∃ n, CoreSteps n a.start nextState) ∧
    nextState.program = s.program ∧
    lookup nextState.env decl.fvarId = some (.object (.heap consumed.nextLocation)) ∧
    LivePap nextState.runtime consumed.nextLocation fn d.params.size (caps ++ vs) := by
  obtain ⟨_, _, _, _, _, atReady, _, ⟨_, path⟩, progEq, hit, _, _⟩ :=
    h.transferShape callerShapes steps clear control
  have readySafe := h.readyFlow_of_remainingArity callerShapes steps clear control
    template sameRem templateSafe
  obtain ⟨shape, found, _, _, _, contSafe, underShape, _⟩ :=
    closureFlow_step_fvar call nonempty readySafe
  rw [atReady] at found
  cases Option.some.inj found
  have vsSize : vs.size = args.size := evalArgs_size_of_ok read
  have notEmpty : vs.isEmpty = false := by
    simpa only [Array.isEmpty, vsSize] using nonempty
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
  have step1 : coreStep ready = .next pending := by
    simp [coreStep, control, evalLetValue, call, lookupValue, hit, read, notEmpty,
      Bind.bind, Except.bind, Pure.pure, Except.pure, pending, pushBindFrame]
  have step2 : coreStep pending = .next yielded := by
    have foundFn : ready.program.findDecl? fn = some d := by
      rw [progEq, a.found]
    simp only [coreStep, pending, invokeClosure, pushBindFrame, take, invokeDecl, foundFn,
      totalUnder, Bool.false_eq_true, ↓reduceIte, MachineState.withValue, alloc, yielded,
      Fir.Wasm.Concrete.semanticClosureResult, Fir.Wasm.Concrete.semanticClosureCell]
  have step3 : coreStep yielded = .next nextState := by
    simp [coreStep, yielded, pending, pushBindFrame, nextState]
  have nextBounded : BoundedShape { a.exactShape with fixed := caps.size + args.size } := by
    dsimp only [BoundedShape, Capture.exactShape, remainingArity] at under ⊢
    omega
  have nextRemPos : 0 < remainingArity { a.exactShape with fixed := caps.size + args.size } := by
    dsimp only [remainingArity, Capture.exactShape] at under ⊢
    omega
  have liveNext :
      LivePap nextState.runtime consumed.nextLocation fn d.params.size (caps ++ vs) :=
    ⟨Nat.lt_succ_self _,
      ⟨Fir.Wasm.Concrete.semanticClosureCell fn d.params.size (caps ++ vs),
        by simp [nextState, Fir.Wasm.Concrete.semanticClosureResult, findCell?], rfl, rfl⟩⟩
  exact ⟨nextBounded, nextRemPos, underShape under, contSafe,
    chain path (.step step1 (.step step2 (.step step3 (.refl _)))),
    progEq, lookup_bind_self _ _ _, liveNext⟩

/-- Constructive saturated callback entry driven by an arity-only local flow
check on `h.body` and exact shape transport via `NamedHop.transferShape`.
Eliminates the observed `pending`, `t`, `push`, `invoke`, `entered`, and `same`
hypotheses of `NamedHop.enter`. -/
theorem NamedHop.enter_of_flow (h : NamedHop a)
    {ready : MachineState} {extra : LocalKinds}
    (callerShapes : ClosureShapes)
    {decl : LCNF.LetDecl .impure} {k body : LCNF.Code .impure}
    {args : Array (LCNF.Arg .impure)} {vs : Array Value}
    {actual : Array AbiKind} {consumed : RuntimeState}
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (control : ready.control = .code (.let decl k))
    (call : decl.value = .fvar h.parameter args)
    (classified : args.mapM (supportedArgKind? (extra ++
      semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList)) = some actual)
    (fits : kindsRefine actual (ks.extract caps.size ks.size) = true)
    (read : evalArgs ready.env args = .ok vs)
    (nonempty : args.isEmpty = false)
    (template : ClosureShape)
    (sameRem : remainingArity template = remainingArity a.exactShape)
    (templateSafe : closureFlowSafeCode s.program
      (insertClosureShape [] h.parameter (some template)) h.body = true)
    (internal : d.value = .code body)
    (take : takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, fn, d.params.size, caps)) :
    let readyShapes := h.readyShapes callerShapes extra
    let nextShapes := insertClosureShape readyShapes decl.fvarId
      (closureResultShape? s.program readyShapes decl.value)
    closureFlowSafeCode s.program nextShapes k = true ∧
    findClosureShape? nextShapes decl.fvarId = none ∧
    ∃ pending t,
      coreStep ready = .next pending ∧
      coreStep pending = .next t ∧
      t.control = .code body ∧
      t.frames = pending.frames ∧
      (∃ n, CoreSteps n a.start t) ∧ pending.program = s.program ∧
      lookup ready.env h.parameter = some (.object (.heap s.runtime.nextLocation)) ∧
      takeClosureApplication pending.runtime s.runtime.nextLocation =
        .ok (t.runtime, fn, d.params.size, caps) ∧
      CallbackSource ready t decl k d (caps ++ vs) body ∧
      invokeClosure pending (.object (.heap s.runtime.nextLocation)) vs = .next t ∧
      (caps ++ vs).size = d.params.size ∧
      SemanticValuesAtAbi ks.toList (caps ++ vs).toList := by
  obtain ⟨bounded, _, _, _, _, atReady, _, _, progEq, hit, _, _⟩ :=
    h.transferShape callerShapes steps clear control
  have readySafe := h.readyFlow_of_remainingArity callerShapes steps clear control
    template sameRem templateSafe
  obtain ⟨shape, found, _, _, _, contSafe, _, satShape⟩ :=
    closureFlow_step_fvar call nonempty readySafe
  rw [atReady] at found
  cases Option.some.inj found
  have rightTyped := steps.values h.caller classified fits read
  have vsSize : vs.size = args.size := evalArgs_size_of_ok read
  have ksSize : ks.size = d.params.size := declarationParameterKinds?_size_of_some a.params
  have argsEqRem : args.size = remainingArity a.exactShape := by
    have hLen := rightTyped.length
    simp only [Array.length_toList, Array.size_extract, Nat.min_self, ksSize, vsSize] at hLen
    exact hLen.symm
  have notEmpty : vs.isEmpty = false := by
    simpa only [Array.isEmpty, vsSize] using nonempty
  have totalArity : (caps ++ vs).size = d.params.size := by
    rw [Array.size_append, vsSize, argsEqRem]
    dsimp only [BoundedShape, remainingArity, Capture.exactShape] at bounded ⊢
    omega
  have totalNonempty : (caps ++ vs).isEmpty = false := by
    have hPos : 0 < vs.size := by
      cases hS : vs.size with
      | zero => simp [Array.isEmpty, hS] at notEmpty
      | succ _ => exact Nat.succ_pos _
    have hTot : 0 < (caps ++ vs).size := by
      rw [Array.size_append]
      omega
    cases hS : (caps ++ vs).size with
    | zero => omega
    | succ _ => simp [Array.isEmpty, hS]
  let pending : MachineState :=
    { pushBindFrame ready decl k with
      control := .invokeValue (.object (.heap s.runtime.nextLocation)) vs }
  have push : coreStep ready = .next pending := by
    simp [coreStep, control, evalLetValue, call, lookupValue, hit, read, notEmpty,
      Bind.bind, Except.bind, Pure.pure, Except.pure, pending, pushBindFrame]
  have foundFn : ({ pending with runtime := consumed } : MachineState).program.findDecl? fn =
      some d := by
    change ready.program.findDecl? fn = some d
    rw [progEq, a.found]
  obtain ⟨env, _, invoked⟩ := invokeDecl_exact foundFn internal totalArity totalNonempty
  let t : MachineState :=
    { pending with runtime := consumed, control := .code body, env, joins := [] }
  have invoke : coreStep pending = .next t := by
    simpa only [coreStep, pending, invokeClosure, pushBindFrame, take, t] using invoked
  obtain ⟨path, prog, hit', take', source', inv', arity', typed'⟩ :=
    h.enter steps clear control call classified fits read nonempty push invoke rfl rfl
  exact ⟨contSafe, satShape argsEqRem, pending, t, push, invoke, rfl, rfl,
    path, prog, hit', take', source', inv', arity', typed'⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
