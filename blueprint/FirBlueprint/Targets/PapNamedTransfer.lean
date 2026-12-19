import FirBlueprint.Targets.ClosurePrefixAlignment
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

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
