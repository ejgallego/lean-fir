import FirBlueprint.Targets.FirstReturn

/-!
# Forwarding a host reply through saved callers

A source chain counts the internal calls before a single word import.
Each caller forwards its only parameter and returns the result binding.
The induction is on the source code witness, independent of either runner.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment FirBlueprint.Targets
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace Fir.FirstRequest

variable {p : ImpureProgram} {entry next op : Name} {callee : LCNF.Decl .impure}
  {c : UnifiedCompilation} {n : Nat} {x y : UInt64} {world : Nat}

/-- Source shape of one forwarding declaration. The result identifier
and the parameter can differ between callers. -/
structure Forwarder (p : ImpureProgram) (entry next : Name) where
  /-- The actual declaration in the program. -/
  d : LCNF.Decl .impure
  /-- The argument bound on entry. -/
  param : LCNF.Param .impure
  /-- The binding for the callee's result. -/
  decl : LCNF.LetDecl .impure
  /-- Lookup selects this declaration. -/
  found : p.findDecl? entry = some d
  /-- Exactly one parameter is bound. -/
  params : d.params = #[param]
  /-- The parameter is a single word under the effective ABI. -/
  kind : declarationParameterKinds? p d = some #[.uint64]
  /-- The entry has a result lane. -/
  result : effectiveDeclarationResultKind? d ≠ none
  /-- No work remains after returning the result binding. -/
  code : d.value = .code (.let decl (.return decl.fvarId))
  /-- Only the incoming parameter is passed. -/
  call : decl.value = .fap next #[.fvar param.fvarId]

/-- A path to a word external in the source, with the number of internal
edges before the import. Other declarations need not be forwarders. -/
inductive Chain (p : ImpureProgram) (op : Name) (callee : LCNF.Decl .impure) :
    Name → Nat → Prop where
  /-- The last declaration calls the host directly. -/
  | leaf {entry : Name} (last : Forwarder p entry op) (found : p.findDecl? op = some callee)
      (external : WordExternal callee) : Chain p op callee entry 0
  /-- A named call adds one pending internal caller. -/
  | via {entry next : Name} {n : Nat} (head : Forwarder p entry next) (tail : Chain p op callee next n) :
      Chain p op callee entry (n + 1)

/-- Every saved source continuation binds the reply and returns the same
variable. The outer frames below the chain are arbitrary. -/
inductive Saved (base : List Frame) : Nat → List Frame → Prop where
  /-- All the saved bindings are below the current chain. -/
  | nil : Saved base 0 base
  /-- The new frame will bind the value and return it. -/
  | push {n : Nat} {frames : List Frame} (id : FVarId) (env : Env) (joins : JoinEnv)
      (older : Saved base n frames) :
      Saved base (n+1) (.bind id (.return id) env joins :: frames)

/-- A source transition without a host call. -/
def Silent (s t : MachineState) : Prop := coreStep s = .next t

private theorem Forwarder.stage (h : Forwarder p entry next) {s : MachineState}
    (program : s.program = p) (control : s.control = .invokeName entry (words x)) :
    ∃ t, FinitePath Silent 2 s t ∧ t.program = p ∧
      t.control = .invokeName next (words x) ∧ t.runtime = s.runtime ∧
      Saved s.frames 1 t.frames := by
  let env := bind [] h.param.fvarId (.scalar (.uint64 x))
  let start : MachineState :=
    ⟨p, .code (.let h.decl (.return h.decl.fvarId)), env, [], s.frames, s.runtime⟩
  have first : Silent s start := by
    simp [Silent, coreStep, control, program, invokeDecl, h.found, h.code, h.params,
      words, bindParams, start, env]
  refine ⟨ExternalSite.staged start h.decl (.return h.decl.fvarId) next (words x),
    .cons first (.single ?_), rfl, rfl, rfl, .push _ _ _ .nil⟩
  simp [Silent, coreStep, start, evalLetValue, h.call, env, evalArgs, evalArg, words,
    ExternalSite.staged, pushBindFrame]

private theorem Saved.append {a b d : List Frame} {m : Nat}
    (top : Saved b n d) (bottom : Saved a m b) : Saved a (m+n) d := by
  induction top with
  | nil => exact bottom
  | push id env joins _ ih => exact .push id env joins ih

/-- Every parameter contributes a physical lane, including erased parameters. -/
private theorem countParams (types : List Expr) (acc out : Array AbiKind)
    (compiled : types.foldlM (m := Except AbiError) (init := acc) (fun params type => do
      match ← abiKind? type with
      | some kind => return params.push kind
      | none => return params.push .erased) = .ok out) :
    out.size = acc.size + types.length := by
  induction types generalizing acc with
  | nil => cases compiled; rfl
  | cons type rest ih =>
    rw [List.foldlM_cons] at compiled
    cases h : abiKind? type with
    | error err => simp [h, Bind.bind, Except.bind] at compiled
    | ok k =>
      cases k <;> simp only [h, Bind.bind, Except.bind, pure, Except.pure] at compiled
      all_goals
        have eq := ih _ compiled
        rw [Array.size_push] at eq
        rw [List.length_cons]
        omega

private theorem WordExternal.arity (ext : WordExternal callee) : callee.params.size = 1 := by
  have sig := ext.2
  unfold ExternalTypes.signature at sig
  rw [← Array.foldlM_toList] at sig
  simp only [Bind.bind, Except.bind] at sig
  split at sig
  · contradiction
  · rename_i ks h
    split at sig
    · contradiction
    · simp only [pure, Except.pure, Except.ok.injEq, Signature.mk.injEq] at sig
      have count := countParams _ #[] ks h
      rw [sig.1] at count
      simpa using count.symm

/-- Reach the same request before any implementation is consulted, even
when invocation starts with an arbitrary stack of older callers. -/
theorem Chain.issue (chain : Chain p op callee entry n) {s : MachineState}
    (program : s.program = p) (control : s.control = .invokeName entry (words x)) :
    ∃ t waiting, FinitePath Silent (2*n+2) s t ∧
      coreStep t = .external (declarationExternalRequest callee (words x)) waiting ∧
      waiting.runtime = s.runtime ∧ Saved s.frames (n+1) waiting.frames := by
  induction chain generalizing s with
  | leaf last found external =>
    obtain ⟨t, path, prog, ctl, rt, saved⟩ := last.stage program control
    have named : callee.name = op := by
      simpa [Fir.LeanIR.Program.findDecl?] using (Array.find?_eq_some_iff_getElem.mp found).1
    have arity : (words x).size = callee.params.size := external.arity.symm
    obtain ⟨env, bound⟩ := bindParams_exists_of_size_eq _ _ arity.symm
    obtain ⟨_, ext⟩ := external.1
    refine ⟨t, {t with env, joins := []}, path, ?_, rt, saved⟩
    have nonempty : (words x).isEmpty = false := rfl
    simp [coreStep, ctl, invokeDecl, prog, found, ← arity, bound, ext, nonempty,
      declarationExternalRequest, named]
  | @via entry next n head tail ih =>
    obtain ⟨mid, firstTwo, prog, ctl, rt, older⟩ := head.stage program control
    obtain ⟨t, waiting, path, call, same, saved⟩ := ih prog ctl
    refine ⟨t, waiting, ?_, call, same.trans rt, ?_⟩
    · convert firstTwo.trans path using 1
      omega
    · simpa only [Nat.add_comm 1] using saved.append older

private theorem runSilent {s t : MachineState} (path : FinitePath Silent n s t)
    (impl : ExternalImpl) (fuel : Nat) :
    Fir.LeanIR.Impure.run (fuel + n) impl s = Fir.LeanIR.Impure.run fuel impl t := by
  induction path with
  | refl => rfl
  | cons step _ ih =>
    unfold Silent at step
    rw [Nat.add_succ, Fir.LeanIR.Impure.run, executeStep, step]
    exact ih

private theorem Saved.finish {s : MachineState} (saved : Saved [] n s.frames)
    {v : Value} (ctl : s.control = .yielded v) (impl : ExternalImpl) (more : Nat) :
    Fir.LeanIR.Impure.run (more + (2*n+1)) impl s =
      .done (ReturnedObservation s.runtime v) := by
  generalize eq : s.frames = fs at saved
  induction saved generalizing s with
  | nil => simp [Fir.LeanIR.Impure.run, executeStep, coreStep, ctl, eq, observe, ReturnedObservation]
  | @push n frames id env joins older ih =>
    let resumed : MachineState := { s with env := bind env id v, joins, frames }
    have done := ih (s := resumed) (by exact ctl) rfl
    rw [show more + (2*(n+1)+1) = more + (2*n+1) + 2 by omega]
    have step : Silent s {s with control := .code (.return id), env := bind env id v, joins, frames} := by
      simp [Silent, coreStep, ctl, eq]
    have back : FinitePath Silent 2 s resumed := by
      refine .cons step (.single ?_)
      simp [Silent, coreStep, lookupValue, resumed, ctl]
    exact (runSilent back impl _).trans done

/-- Each saved frame adds a bind step and a return. No further host
agreement is needed during resumption. -/
theorem Chain.source (chain : Chain p op callee entry n) {impl : ExternalImpl}
    (called : impl.call (declarationExternalRequest callee (words x)) {} =
      .ok (reply y world {})) (more : Nat) :
    runProgram (more + (4*n+6)) impl p entry (words x) =
      .done (ReturnedObservation (sourceAfter callee x y world) (.scalar (.uint64 y))) := by
  obtain ⟨t, waiting, path, call, rt, saved⟩ := chain.issue
    (s := initialState p entry (words x)) (x := x) rfl rfl
  change waiting.runtime = {} at rt
  let resumed := resumeExternal (declarationExternalRequest callee (words x)) waiting (reply y world {})
  have finish := Saved.finish (n := n+1) (s := resumed) saved
    (v := .scalar (.uint64 y)) rfl impl more
  rw [runProgram, show more + (4*n+6) = more + (2*(n+1)+1) + 1 + (2*n+2) by omega,
    runSilent path, Fir.LeanIR.Impure.run, executeStep, call]
  simp only [rt, called]
  simpa [resumed, resumeExternal, MachineState.withValue, rt, reply, sourceAfter,
    semanticExternalRuntimeAfter, semanticExternalEvent] using finish

open private reject_integerRefines reject_naturalRefines reject_scalarRefines
  from FirBlueprint.Targets.ScalarRouting.Forward
open private nonRefining_of_allScalar from FirBlueprint.Targets.ScalarRouting.Step
open private oneArgument from FirBlueprint.Targets.FirstRequest

/-- What an internal forwarding call compiles to. The same slot is
written and read. Instructions after the return need not be empty. -/
def ForwardsTo (fn : _root_.Wasm.Function) (id : Nat) : Prop :=
  fn.numParams = 1 ∧ fn.results.length = 1 ∧
  ∀ x : UInt64, let locals := fn.toLocals [.i64 x]
    ∃ arg slot rest, fn.body =
        .localGet arg :: .call id :: .localSet slot :: .localGet slot :: .ret :: rest ∧
      locals.get arg = some (.i64 x) ∧ slot < locals.params.length + locals.locals.length

private theorem wordOperand {w : RefinementWitness} {kinds} {vs : List Wasm.Value}
    (h : ConstructorArgumentsRelated w kinds vs [.scalar (.uint64 x)]) :
    vs = [.i64 x] := by
  cases h with
  | cons head tail =>
    cases tail
    cases head <;> rename_i lane <;> cases lane
    rfl

private theorem Forwarder.index (h : Forwarder p entry next)
    (flow : closureFlowSafeProgram p = true) (compiled : checkUnifiedCompilation p = .ok c)
    {idx fn} (selected : Scalar.Export c entry idx fn) :
    FirTalos.callIndex? c.symbolic (.declaration entry) = some idx := by
  obtain ⟨_, abi⟩ := (effectiveResult_ne_none_iff_abiKind?_some _).mp h.result
  obtain ⟨_, _, row, spec, _, _, _, _, _, named⟩ :=
    named_generated_export flow compiled h.found h.code abi
  have e := row.canonicalExport spec.programNamesUnique spec.lowered spec.adapted
  rw [named, selected.exported] at e
  simpa only [named, Option.some.inj e] using row.callIndexEq

set_option maxHeartbeats 950000 in
/-- Invert the generated body and identify its internal call with the
callee's own export. No execution of the callee is needed. -/
theorem Forwarder.lower (h : Forwarder p entry next) {child : Name}
    (inner : Forwarder p next child)
    (flow : closureFlowSafeProgram p = true) (compiled : checkUnifiedCompilation p = .ok c)
    {idx fn} (selected : Scalar.Export c next idx fn) :
    ∃ i f, Scalar.Export c entry i f ∧ ForwardsTo f idx := by
  have index := inner.index flow compiled selected
  obtain ⟨ctx, symFn, spec, _, _, _, caches, enter⟩ :=
    checked_fresh_iff flow compiled h.found h.code (by simp [h.params]) h.result
  have start (x : UInt64) :=
    (enter (words x) [.i64 x] rejectExternalImpl rejectExternals 0).mpr
      ⟨by rw [freshInputs?, h.kind]; rfl, by decide, reject_integerRefines _,
        reject_naturalRefines _, reject_scalarRefines _⟩
  obtain ⟨_, _, _, z⟩ := start 0
  have arity : spec.targetFunction.numParams = 1 := z.1.symm
  refine ⟨spec.targetFunctionIndex, spec.targetFunction,
    ⟨spec.exported, spec.notImport, spec.targetFunctionFound⟩, arity, spec.singleResult, ?_⟩
  intro x locals
  obtain ⟨env, bound, _, frame⟩ := start x
  have current := spec.validatedCodeRoot caches frame.2
  let focus := current.core.core.focus
  have lookup : ctx.program.findDecl? next = some inner.d := by
    rw [spec.contextProgram, inner.found]
  have read : evalArgs env #[.fvar h.param.fvarId] = .ok (words x) := by
    simp [bindParams, h.params, words] at bound
    subst env
    simp [evalArgs, evalArg, words]
  obtain ⟨_, _, _, _, _, ⟨adm⟩⟩ := current.core.validation.directInternalCallBoundary
    spec.contextProgram h.call lookup inner.code rfl
  have scalar : ∀ k ∈ adm.parameterKinds.toList, k.isScalar = true := by
    have named := (LCNF.LetValue.fap.inj (adm.valueEq.symm.trans h.call)).1
    have found := adm.declarationFound
    rw [named, lookup] at found
    have known := adm.parametersKnown
    rw [← Option.some.inj found, spec.contextProgram, inner.kind] at known
    simp [← Option.some.inj known, AbiKind.isScalar]
  have step : executeStep rejectExternals (sourceCodeState ctx {} env
      (.let h.decl (.return h.decl.fvarId))) = .next
      (ExternalSite.staged (sourceCodeState ctx {} env (.let h.decl (.return h.decl.fvarId)))
        h.decl (.return h.decl.fvarId) next (words x)) := by
    simp [executeStep, coreStep, sourceCodeState, evalLetValue, h.call, read,
      ExternalSite.staged, pushBindFrame]
  obtain ⟨site⟩ := adm.toSite_of_step_ofNonRefining
    (nonRefining_of_allScalar adm.argumentAlignment scalar) adm.localsAgree spec.localsAligned
    focus step
  obtain ⟨named, argsEq⟩ := LCNF.LetValue.fap.inj (site.valueEq.symm.trans h.call)
  obtain ⟨value, code, tail, slot, compiledLet, adapted, found, cont, tape⟩ :=
    CodeAdaptedWithSuffix.let_eq focus.adapted
  have eq : compileLetValue ctx h.decl =
      .ok (site.declarationArgumentCode ++ [.call (.declaration site.declaration)]) := by
    simp [compileLetValue, letValueKind, site.valueEq, site.kindEq, site.declarationFound,
      site.nonCached, site.declarationArgumentsCompiled, Bind.bind, Except.bind, pure, Except.pure]
  have eqCode := Except.ok.inj (compiledLet.symm.trans eq)
  subst value
  obtain ⟨args, j, argCode, called, rfl⟩ := instructions_append_declaration_call_eq adapted
  rw [named, index] at called
  cases called
  have eval := site.argumentsEvaluated
  rw [argsEq, read] at eval
  obtain ⟨vs, ready, _, related⟩ := constructorArgsReady_of_compileDeclarationArguments
    spec.localsAligned site.argumentsCompiled site.declarationArgumentsCompiled argCode
    site.argumentsEvaluated focus.stateRelated
  rw [← Except.ok.inj eval] at related
  have vsEq := wordOperand (x := x) related
  subst vs
  obtain ⟨arg, rfl, get⟩ := oneArgument ready
  obtain ⟨_, _, suffix, _, resultFound, _, rfl⟩ := cont.return_eq spec.localsAligned
  rw [found] at resultFound
  cases resultFound
  refine ⟨arg, slot, suffix, ?_, get, ?_⟩
  · simpa using tape
  · have aligned := focus.frameAligned
    change slot < (spec.targetFunction.toLocals [.i64 x].reverse).params.length +
      (spec.targetFunction.toLocals [.i64 x].reverse).locals.length
    rw [aligned.1, aligned.2]
    simpa only [functionBindings, List.length_append, Array.length_toList] using
      findFVar?_lt_length found

/-- An internal caller saves its locals and the code that copies the
reply into the result slot before returning it. -/
inductive SavedTarget (base : List StructuredWasmFrame) :
    Nat → List StructuredWasmFrame → Prop where
  /-- The frames below this call are untouched. -/
  | nil : SavedTarget base 0 base
  /-- On resumption the saved caller writes and reads the same slot. -/
  | push {n : Nat} {frames : List StructuredWasmFrame} (locals : Wasm.Locals)
      (slot : Nat) (rest : Wasm.Program)
      (bound : slot < locals.params.length + locals.locals.length)
      (older : SavedTarget base n frames) :
      SavedTarget base (n+1)
        (.call 1 [] locals (.localSet slot :: .localGet slot :: .ret :: rest) :: frames)

private theorem SavedTarget.append {a b d : List StructuredWasmFrame} {m : Nat}
    (top : SavedTarget b n d) (bottom : SavedTarget a m b) : SavedTarget a (m+n) d := by
  induction top with
  | nil => exact bottom
  | push l i rest bound _ ih => exact .push l i rest bound ih

/-- Stop at the resolved host call, independently of the host's behavior.
The provider still sees the entry store. Exactly the input is on the
operand stack and the entire forwarding stack is accounted for. -/
def AtImport (c : UnifiedCompilation) (f : _root_.Wasm.Function)
    (op : Name) (callee : LCNF.Decl .impure) (n : Nat) (before : Wasm.Store Host)
    (x : UInt64) : Prop :=
  ∀ base, ∃ id operation imp host, ∃ locals : Wasm.Locals, ∃ slot rest frames,
    Resolved c.target c.hosts op callee id operation imp host ∧
    FirTalos.callIndex? c.symbolic (.declaration op) = some id ∧
    slot < locals.params.length + locals.locals.length ∧
    SavedTarget base n frames ∧
    FinitePath (StructuredWasmStep c.target.wasmModule c.hosts.env) (2*n+1)
      {StructuredWasmState.functionEntry f before [.i64 x] with frames := base}
      ⟨before, .running {locals with values := [.i64 x]}
        (.call id :: .localSet slot :: .localGet slot :: .ret :: rest), frames⟩

private theorem loadWord {m : _root_.Wasm.Module} {hosts : Wasm.HostEnv Host}
    {st : Wasm.Store Host} {l : Wasm.Locals} {arg : Nat} {tape : Wasm.Program}
    {base : List StructuredWasmFrame} (read : l.get arg = some (.i64 x)) :
    StructuredWasmStep m hosts
      ⟨st, .running l (.localGet arg :: tape), base⟩
      ⟨st, .running {l with values := .i64 x :: l.values} tape, base⟩ := by
  exact .atomic (fuel := 1) trivial (by simp only [Wasm.execOne.eq_def, read])

/-- One local read and an internal call extend the prefix under any base stack. -/
theorem ForwardsTo.enter {f g : _root_.Wasm.Function} {id : Nat} {before : Wasm.Store Host}
    (outer : ForwardsTo f id) (selected : Scalar.Export c next id g)
    (arity : g.numParams = 1) (results : g.results.length = 1)
    (inner : AtImport c g op callee n before x) :
    AtImport c f op callee (n+1) before x := by
  intro base
  obtain ⟨arg, slot, rest, body, get, bound⟩ := outer.2.2 x
  let locals := f.toLocals [.i64 x]
  let loaded := {locals with values := [Wasm.Value.i64 x]}
  let ret : Wasm.Program := .localSet slot :: .localGet slot :: .ret :: rest
  let frames := StructuredWasmFrame.call 1 [] loaded ret :: base
  obtain ⟨j, operation, imp, host, l, k, suffix, stack, r, called, ok, saved, path⟩ := inner frames
  have older : SavedTarget base 1 frames := .push loaded slot rest bound .nil
  refine ⟨j, operation, imp, host, l, k, suffix, stack, r, called, ok, ?_, ?_⟩
  · simpa only [Nat.add_comm 1] using saved.append older
  rw [show 2*(n+1)+1 = 2*n+1+2 by omega]
  have call := StructuredWasmStep.enterCall (env := c.hosts.env) (store := before)
    (locals := loaded) (frames := base) (rest := ret) selected.internal selected.selected
  rw [results, arity] at call
  simp only [StructuredWasmState.functionEntry, arity] at path
  simp only [StructuredWasmState.functionEntry, outer.1, body]
  exact .cons (loadWord get) (.cons call path)

/-- The Talos runner delegates to the very same function index. On
success its returned store passes unchanged through the caller. -/
theorem ForwardsTo.resume {f : _root_.Wasm.Function} {id i gas : Nat}
    {before after : Wasm.Store Host}
    (outer : ForwardsTo f id) (selected : Scalar.Export c entry i f)
    (returned : Wasm.run gas c.target.wasmModule id before [.i64 x] c.hosts.env =
      .Success [.i64 y] after) :
    Wasm.run (gas+1) c.target.wasmModule i before [.i64 x] c.hosts.env =
      .Success [.i64 y] after := by
  obtain ⟨arg, slot, rest, body, get, bound⟩ := outer.2.2 x
  let locals := f.toLocals [.i64 x]
  have execute : Wasm.exec (gas+1) c.target.wasmModule before locals
      (.localGet arg :: .call id :: .localSet slot :: .localGet slot :: .ret :: rest)
      c.hosts.env = .Return after [.i64 y] := by
    obtain ⟨updated, set⟩ := locals_set?_exists (value := .i64 y) bound
    have written := (localUpdate_of_set? set).1
    have storeSet := locals_set?_with_values [.i64 y] set
    have read : ({updated with values := []} : Wasm.Locals).get slot = some (.i64 y) := by
      simpa only [Wasm.Locals.get] using written
    rw [Wasm.exec]
    simp only [Wasm.execOne.eq_def, locals, get]
    rw [Wasm.exec_call_cons]
    simp only [show (f.toLocals [.i64 x]).values = [] from rfl, returned, Wasm.exec,
      Wasm.execOne.eq_def, storeSet, read]
  simp only [Wasm.run, selected.internal, selected.selected, outer.1, body, outer.2.1,
    List.take, List.reverse_cons, List.reverse_nil, List.nil_append]
  rw [execute]
  rfl

private theorem Chain.head (chain : Chain p op callee entry n) :
    ∃ child, Nonempty (Forwarder p entry child) := by
  cases chain with
  | leaf last => exact ⟨_, ⟨last⟩⟩
  | via head => exact ⟨_, ⟨head⟩⟩

/-- Simultaneous claim for the two real runners. First reach the request,
then quantify over successful replies at that request alone. -/
def Relays (p : ImpureProgram) (c : UnifiedCompilation) (entry op : Name)
    (callee : LCNF.Decl .impure) (n : Nat) : Prop :=
  ∃ i f, Scalar.Export c entry i f ∧ f.numParams = 1 ∧ f.results.length = 1 ∧
    ∀ (provider : ConcreteExternalImpl) (x : UInt64),
      let before := initialStore c.symbolic c.target.wasmModule provider
      (∃ t waiting, FinitePath Silent (2*n+2) (initialState p entry (words x)) t ∧
        coreStep t = .external (declarationExternalRequest callee (words x)) waiting ∧
        waiting.runtime = {} ∧ Saved [] (n+1) waiting.frames) ∧
      AtImport c f op callee n before x ∧
      ∃ w, ConcreteRuntimeRel before.host.runtime w {} ∧
        ∀ (impl : ExternalImpl) (y : UInt64) (world : Nat),
        impl.call (declarationExternalRequest callee (words x)) {} = .ok (reply y world {}) →
        provider.call (payload callee x) before.host.runtime =
          .ok (concreteReply y world before.host.runtime) →
        let after := targetAfter before callee x y world
        let rt := sourceAfter callee x y world
        ConcreteRuntimeRel after.host.runtime w rt ∧
        (∀ more, runProgram (more + (4*n+6)) impl p entry (words x) =
          .done (ReturnedObservation rt (.scalar (.uint64 y)))) ∧
        ∀ gas, Wasm.run (gas + (n+1)) c.target.wasmModule i before [.i64 x] c.hosts.env =
          .Success [.i64 y] after

private theorem direct {decl : LCNF.LetDecl .impure}
    (reached : Exported p c entry decl (.return decl.fvarId) op callee) :
    Relays p c entry op callee 0 := by
  obtain ⟨i, f, exportRow, run⟩ := reached.returns
  obtain ⟨ctx, fn, j, g, row, arity, results, aligned, start⟩ := reached
  have same := Option.some.inj (exportRow.exported.symm.trans row.exported)
  subst j
  refine ⟨i, g, row, arity, results, ?_⟩
  intro provider x before
  obtain ⟨s, first, empty, frames, source, _, id, slot, operation, imp, hf, locals, arg, rest,
    w, resolved, index, found, _, _, frame, adapted, control, get, _⟩ := start provider x
  obtain ⟨staged, waiting, push, issue, rt, saved⟩ := source
  rw [frames] at saved
  refine ⟨⟨staged, waiting, .cons first (.single push), issue, rt.trans empty, ?_⟩,
    ?_, run provider x⟩
  · rw [saved]
    exact .push _ _ _ .nil
  intro base
  obtain ⟨_, _, suffix, _, resultFound, _, rfl⟩ := adapted.return_eq aligned
  rw [found] at resultFound
  cases resultFound
  have bound : slot < locals.params.length + locals.locals.length := by
    rw [frame.1, frame.2]
    simpa only [functionBindings, List.length_append, Array.length_toList] using
      findFVar?_lt_length found
  refine ⟨id, operation, imp, hf, locals, slot, suffix, base, resolved, index, bound, .nil, ?_⟩
  rw [StructuredWasmState.functionEntry] at control ⊢
  obtain ⟨localEq, codeEq⟩ := StructuredWasmControl.running.inj control
  subst locals
  rw [codeEq]
  exact .single (loadWord get)

/-- A checked source chain reaches the installed request with all callers
saved. Each internal edge adds four source transitions to the completed
run and one level of call depth to the target. -/
theorem Chain.checked (chain : Chain p op callee entry n)
    (flow : closureFlowSafeProgram p = true)
    (compiled : checkUnifiedCompilation p = .ok c) :
    Relays p c entry op callee n := by
  induction chain with
  | leaf last found external =>
    exact direct (FirstRequest.checked flow compiled last.found last.params last.kind
      last.result last.code last.call found external)
  | @via entry next n head tail ih =>
    obtain ⟨child, ⟨inner⟩⟩ := tail.head
    obtain ⟨id, g, selected, arity, results, reached⟩ := ih
    obtain ⟨i, f, outer, lowered⟩ := head.lower inner flow compiled selected
    refine ⟨i, f, outer, lowered.1, lowered.2.1, ?_⟩
    intro provider x before
    obtain ⟨_, request, w, init, answered⟩ := reached provider x
    have whole := Chain.via head tail
    refine ⟨whole.issue (s := initialState p entry (words x)) (x := x) rfl rfl,
      lowered.enter selected arity results request, w, init, ?_⟩
    intro impl y world call reply after rt
    obtain ⟨same, _, ran⟩ := answered impl y world call reply
    exact ⟨same, whole.source call, fun gas => lowered.resume outer (ran gas)⟩

end Fir.FirstRequest
