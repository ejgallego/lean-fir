import FirBlueprint.Targets.FirstReturn

/- A visible word request in the ranked simulation. A suspended call only
contains the generated boundary and the caller's resources. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness FirBlueprint.Targets
open Fir.LeanIR (ImpureProgram)
open Fir.FirstRequest
open private externalNamedResultCompiledForValidation from FirTalos.ConcreteStructuredValidation

namespace Fir.Scalar

/-- A reached import before dispatch. The caller's resources and residual validation
are about the current cut, including every older suspended frame. -/
structure PendingImport (p : ImpureProgram) (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (impl : ExternalImpl) (root : AbiKind) (w : RefinementWitness)
    (s : MachineState) (t : StructuredWasmState Host) where
  /-- Compilation context of the function containing the call. -/
  ctx : Fir.Wasm.Context
  /-- Full body of the current source function. -/
  body : LCNF.Code .impure
  /-- Generated function containing the import instruction. -/
  fn : Fir.Wasm.Function
  /-- Compilation and linking evidence for this function. -/
  spec : ConcreteSupportedFunction p ctx body sym fn target hosts
  /-- Target labels in scope at the call. -/
  labels : FirTalos.LabelContext
  /-- Source binding whose value is the external call. -/
  decl : LCNF.LetDecl .impure
  /-- Source continuation after the binding. -/
  tail : LCNF.Code .impure
  /-- Declaration named by the call. -/
  name : Name
  /-- Argument expressions before evaluation. -/
  xs : Array (LCNF.Arg .impure)
  /-- External declaration selected by lookup. -/
  callee : LCNF.Decl .impure
  /-- Word already loaded on the target stack. -/
  x : UInt64
  /-- Checked argument and result rows at this call site. -/
  rows : ExternalSite.Rows ctx decl name xs callee
  /-- The callee has a one-word request and a one-word reply. -/
  ext : WordExternal callee
  /-- Evaluating the source arguments yields the loaded word. -/
  read : evalArgs s.env xs = .ok (words x)
  /-- The running program agrees with the compilation context. -/
  program : s.program = ctx.program
  /-- Source control is poised to dispatch this request. -/
  invoke : s.control = .invokeName name (words x)
  /-- Callers suspended before this binding. -/
  outer : List Frame
  /-- The new frame retains the environment and join points for resumption. -/
  saved : s.frames = .bind decl.fvarId tail s.env s.joins :: outer
  /-- Target locals and operand stack before the argument load. -/
  locals : Wasm.Locals
  /-- Function index used by the generated call. -/
  idx : Nat
  /-- Local receiving the result after dispatch. -/
  slot : Nat
  /-- Target continuation after the result is stored. -/
  rest : Wasm.Program
  /-- The index resolves to the requested declaration. -/
  call : FirTalos.callIndex? sym (.declaration name) = some idx
  /-- The destination local represents the source binder. -/
  dest : FirTalos.findFVar? (functionBindings fn) decl.fvarId = some slot
  /-- The destination has the word ABI. -/
  kind : (functionBindings fn)[slot]?.map Prod.snd = some .uint64
  /-- The argument is on the stack and the call is still outstanding. -/
  code : t.control = .running {locals with values := .i64 x :: locals.values}
    (.call idx :: .localSet slot :: rest)
  /-- The remaining instructions implement the source continuation. -/
  adapted : CodeAdaptedWithSuffix ctx sym fn labels tail rest
  /-- The runtimes and locals agree before the call. -/
  state : StateRelated fn s.runtime s.env t.store locals w
  /-- The current frame respects the local layout. -/
  aligned : ConcreteLocalFrameAligned fn s.runtime s.env t.store locals w
  /-- Result ABI of the enclosing function. -/
  result : AbiKind
  /-- This ABI comes from the checked function. -/
  active : spec.sourceResultKind = result
  /-- Cached declarations match the source program. -/
  caches : ctx.cachedDeclarations = cachedDeclarationNames p
  /-- Validation of the continuation is independent of the answer. -/
  validated : ConcreteStructuredAlignedValidationState p ctx result tail
  /-- Result kind expected by the immediate caller, if any. -/
  caller : Option AbiKind
  /-- Source runtime on entry to this function. -/
  entryRt : RuntimeState
  /-- Target store at the corresponding entry. -/
  entrySt : Wasm.Store Host
  /-- Representation witness at entry. -/
  entryW : RefinementWitness
  /-- Reuse capacity facts for the active function. -/
  facts : ReuseCapacityFacts
  /-- Remaining capacity before dispatch. -/
  reserve : Nat
  /-- The current and suspended frames retain their resource bounds. -/
  resources : ConcreteStructuredResourceStack p ctx sym fn impl entryRt s.runtime entrySt
    t.store entryW w facts reserve s.env locals result caller outer t.frames
  /-- Validation for the callers below the pending bind. -/
  frames : ConcreteStructuredValidatedFrameStack p sym target hosts result caller outer t.frames
  /-- The same caller stack supports validation and the resource proof. -/
  agrees : frames.supported.Agrees resources.suspended
  /-- The suspended returns lead back to the original export ABI. -/
  rooted : ConcreteStructuredValidationAgreesAtRoot root agrees frames.validation

variable {p : ImpureProgram} {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {impl : ExternalImpl} {root : AbiKind} {w : RefinementWitness}
    {s u : MachineState} {t : StructuredWasmState Host}

theorem PendingImport.observes (q : PendingImport p sym target hosts impl root w s t) :
    ConcretePrefixObservationRel (sourcePrefixObservation s) (concretePrefixObservation t.store) :=
  ⟨w, q.state.1.world, q.state.1.trace⟩

theorem PendingImport.request (q : PendingImport p sym target hosts impl root w s t) :
    ∃ waiting, coreStep s = .external (declarationExternalRequest q.callee (words q.x)) waiting ∧
      waiting.runtime = s.runtime ∧ waiting.program = s.program ∧ waiting.frames = s.frames := by
  have arity : (words q.x).size = q.callee.params.size :=
    (evalArgs_size_of_ok q.read).trans q.rows.arity
  have found : s.program.findDecl? q.name = some q.callee := by rw [q.program, q.rows.found]
  have named : q.callee.name = q.name := by
    simpa [Fir.LeanIR.Program.findDecl?] using (Array.find?_eq_some_iff_getElem.mp found).1
  obtain ⟨env, bind⟩ := bindParams_exists_of_size_eq _ _ arity.symm
  obtain ⟨_, ext⟩ := q.ext.1
  have positive : (words q.x).isEmpty = false := rfl
  simp [coreStep, q.invoke, positive, invokeDecl, found, ← arity, bind, ext,
    declarationExternalRequest, named]

theorem PendingImport.imported (q : PendingImport p sym target hosts impl root w s t) :
    ∃ op imp host, Resolved target hosts q.name q.callee q.idx op imp host ∧
      hosts.spec.contracts[q.idx]? = some (externalContract op .uint64) := by
  have found := q.rows.found
  rw [q.spec.contextProgram] at found
  obtain ⟨op, k, imp, named, md, results, imported, bound, contract, arity, count⟩ :=
    q.spec.externalCall found q.rows.ext q.call
  have sig := Except.ok.inj (md.signature.symm.trans q.ext.2)
  have kind : k = .uint64 := by simpa [sig] using results.symm
  subst k
  obtain ⟨host, installed, invoke⟩ := q.spec.hostsSatisfy.lookup_contract bound contract
  exact ⟨op, imp, host, ⟨named, md, sig, imported, by simpa [sig] using arity,
    count, installed, invoke⟩, contract⟩

private theorem asWord {vs : Array Value} (typed : SemanticValuesAtAbi [.uint64] vs.toList) :
    ∃ x, vs = words x := by
  obtain ⟨l⟩ := vs
  change SemanticValuesAtAbi [.uint64] l at typed
  cases typed with
  | cons hd tl => cases tl; cases hd; exact ⟨_, rfl⟩


/-- The let case of ranked advance. The only dynamic input is the step
that pushes the bind frame. Neither side has executed the import. -/
theorem stageImport {ctx body fn}
    {spec : ConcreteSupportedFunction p ctx body sym fn target hosts}
    {labels entryRt entrySt entryW result caller facts reserve rt env decl tail st locals tape}
    {name xs callee}
    (active : spec.sourceResultKind = result)
    (current : ConcreteStructuredValidatedCodeOutcome p ctx body sym fn target hosts spec
      impl labels entryRt entrySt entryW result caller facts reserve rt env (.let decl tail)
      st locals tape w s t)
    (rooted : ConcreteStructuredValidationAgreesAtRoot root current.agrees current.frames.validation)
    (call : decl.value = .fap name xs) (positive : xs.isEmpty = false)
    (found : p.findDecl? name = some callee) (ext : WordExternal callee)
    (step : executeStep impl s = .next u) :
    ∃ v, FinitePath (StructuredWasmStep target.wasmModule hosts.env) 1 t v ∧
      v.store = t.store ∧ v.frames = t.frames ∧ u.runtime = s.runtime ∧
      compilerStructuredControlRank u < compilerStructuredControlRank s ∧
      ∃ q : PendingImport p sym target hosts impl root w u v,
        q.callee = callee ∧ q.name = name ∧ q.outer = s.frames ∧ q.tail = tail := by
  have f := current.core.core.focus
  have fnd : ctx.program.findDecl? name = some callee := by rw [spec.contextProgram, found]
  obtain ⟨r⟩ := ExternalSite.currentRows current call fnd ext.1 positive
  obtain ⟨params, resultEq, declared, dir⟩ :=
    Rooted.rows_directional_of_signature r ext.2 rfl ⟨by simp, by simp⟩
  obtain ⟨vs, eval⟩ := f.evalArgs_of_fap_step call step
  have args := (ConstructorArgsCompiled.ofCompileArgs r.rawCompiled).semanticValuesAtAbi
    spec.localsAligned (List.mapM_eq_ok_iff_forall₂.mpr (evaluatedArguments eval)) f.stateRelated
  have typed := refineSemanticRow args ((Rooted.rows_directional_iff r).mp dir).1
  rw [params] at typed
  obtain ⟨x, rfl⟩ := asWord typed
  have read : evalArgs s.env xs = .ok (words x) := by rw [f.sourceEnvEq, eval]
  have same := ExecResult.next.inj (step.symm.trans (ExternalSite.stage f.sourceControlEq call read))
  subst u
  have compiled : ∀ {ls k}, supportedLetDeclKind? p ls decl = some k →
      getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, k) := by
    intro ls k accepted
    apply externalNamedResultCompiledForValidation call fnd ext.1
      (r.annotation.trans (congrArg Except.ok declared)) ext.2
      (by rw [r.written, resultEq])
    simpa only [spec.contextProgram] using accepted
  obtain ⟨_, _, _, _, validated⟩ := current.core.validation.letContinuation compiled
  obtain ⟨_, _, idx, slot, _, _, _, ls, arg, rest, _, _, index, dest, kind, _, _,
    adapted, code, _, path⟩ := ofRows spec f r ext read
  have localEq : ls = locals :=
    (StructuredWasmControl.running.inj (code.symm.trans f.targetControlEq)).1
  subst ls
  let point := ExternalSite.staged s decl tail name (words x)
  have rank := compilerStructuredControlRank_invokeName_lt_code f.sourceControlEq
    (show point.control = .invokeName name (words x) from rfl)
  have rEq := f.sourceRuntimeEq
  have eEq := f.sourceEnvEq
  have sEq := f.targetStoreEq
  subst rt env st
  refine ⟨_, path, rfl, rfl, rfl, rank, ?_⟩
  exact ⟨⟨ctx, body, fn, spec, labels, decl, tail, name, xs, callee, x, r, ext, read,
    f.sourceProgramEq, rfl, s.frames, rfl, locals, idx, slot, rest, index, dest, kind, rfl,
    adapted, f.stateRelated, f.frameAligned, result, active, current.contextCaches, validated,
    caller, entryRt, entrySt, entryW, facts, reserve, current.core.core.resources, current.frames,
    current.agrees, rooted⟩, rfl, rfl, rfl, rfl⟩

/-- A refusal observes the same prefix. There is no target error law here. -/
theorem PendingImport.refused (q : PendingImport p sym target hosts impl root w s t)
    {source : ExternalImpl} {fault}
    (refusal : source.call (declarationExternalRequest q.callee (words q.x)) s.runtime =
      .error fault) :
    executeStep source s = .done (observe s (.fault fault)) := by
  obtain ⟨waiting, ask, same, _⟩ := q.request
  simp [executeStep, ask, same, refusal, observe]

/-- The two *actual* responses suffice. No claim about other requests or
other runtimes enters the dispatch. Both heaps and the witness stay fixed. -/
private theorem answerEvidence (q : PendingImport p sym target hosts impl root w s t)
    {op imp host} (r : Resolved target hosts q.name q.callee q.idx op imp host)
    {source : ExternalImpl} {y : UInt64} {world : Nat}
    (called : source.call (declarationExternalRequest q.callee (words q.x)) s.runtime =
      .ok (reply y world s.runtime))
    (concrete : t.store.host.externals.call (payload q.callee q.x) t.store.host.runtime =
      .ok (concreteReply y world t.store.host.runtime)) :
    ConcreteExternalCallEvidence op .uint64 t.store [.i64 q.x] s.runtime
      (semanticExternalRuntimeAfter (declarationExternalRequest q.callee (words q.x))
        s.runtime (reply y world s.runtime))
      (.scalar (.uint64 y)) w (targetAfter t.store q.callee q.x y world) w (.i64 y) := by
  have response : ConcreteExternalResponseRel w w
      (declarationExternalRequest q.callee (words q.x)) s.runtime .uint64
      (concreteReply y world t.store.host.runtime) (reply y world s.runtime) :=
    ⟨.refl _, q.state.1.heap.auxiliary rfl rfl, .uint64, rfl⟩
  obtain ⟨invoked, _, same, _⟩ := ConcreteExternalImpl.invoke_refines
    q.state.1 (r.related w q.x) concrete called response
  refine ⟨?_, .refl _, same, rfl, .word64 .uint64, rfl,
    ⟨rfl, rfl, rfl, rfl⟩, WitnessTransport.ofExtension (.refl w),
    ClosureAllocationsPersistent.refl w, HeaderCapacityTransport.refl _ w,
    OrdinaryPersistenceTransport.refl _, rfl, rfl, rfl⟩
  rw [← r.invoke]
  exact r.dispatch (store := t.store) (x := q.x) invoked

/-- Resume the very same pending pair. The root, callers and witness
survive. Only the new value, world and one event are supplied by the call. -/
theorem PendingImport.resume (q : PendingImport p sym target hosts impl root w s t)
    {source : ExternalImpl} {y : UInt64} {world : Nat}
    (called : source.call (declarationExternalRequest q.callee (words q.x)) s.runtime =
      .ok (reply y world s.runtime))
    (concrete : t.store.host.externals.call (payload q.callee q.x) t.store.host.runtime =
      .ok (concreteReply y world t.store.host.runtime)) :
    ∃ u v, executeStep source s = .next u ∧
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) 1 t v ∧
      u.runtime = semanticExternalRuntimeAfter (declarationExternalRequest q.callee (words q.x))
        s.runtime (reply y world s.runtime) ∧
      v.store = targetAfter t.store q.callee q.x y world ∧
      u.control = .yielded (.scalar (.uint64 y)) ∧ u.frames = s.frames ∧ v.frames = t.frames ∧
      ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w u v := by
  obtain ⟨waiting, ask, same, program, saved⟩ := q.request
  obtain ⟨op, imp, host, r, contract⟩ := q.imported
  have evidence := answerEvidence q r called concrete
  let rt := semanticExternalRuntimeAfter (declarationExternalRequest q.callee (words q.x))
    s.runtime (reply y world s.runtime)
  let st := targetAfter t.store q.callee q.x y world
  let u := resumeExternal (declarationExternalRequest q.callee (words q.x)) waiting
    (reply y world s.runtime)
  let v : StructuredWasmState Host :=
    ⟨st, .running {q.locals with values := .i64 y :: q.locals.values}
      (.localSet q.slot :: q.rest), t.frames⟩
  have runtime : u.runtime = rt := by
    simp [u, resumeExternal, MachineState.withValue, same, rt, semanticExternalRuntimeAfter,
      semanticExternalEvent]
  have path : FinitePath (StructuredWasmStep target.wasmModule hosts.env) 1 t v := by
    have step := structuredWasmImportedCallFinitePath (locals := q.locals)
      (tail := q.locals.values) (frames := t.frames) (targetRest := .localSet q.slot :: q.rest)
      r.imported q.spec.hostsSatisfy (List.getElem?_eq_some_iff.mp r.imported).choose
      contract (show imp.params.length = [(.i64 q.x : Wasm.Value)].length from r.arity)
      (show imp.results.length = [(.i64 y : Wasm.Value)].length from r.results) evidence.operationStep
    have start : t = ⟨t.store, .running {q.locals with values := .i64 q.x :: q.locals.values}
        (.call q.idx :: .localSet q.slot :: q.rest), t.frames⟩ := by rw [← q.code]
    exact start.symm ▸ step
  have before := q.resources.current.budgetedPureExternal
  have frame : ConcreteBudgetedPureExternalFrame q.fn impl (q.reserve - 0) rt s.env st q.locals w :=
    ⟨⟨before.1.1, before.1.2⟩, before.2⟩
  have state : StateRelated q.fn rt s.env st q.locals w :=
    ⟨evidence.runtimeRelated, evidence.failureClear, q.state.2.2⟩
  have scope := q.resources.current.afterExternalCall (stepCost := 0) frame state evidence
  let bound : ConcreteStructuredValidatedExternalBindOutcome p q.ctx q.body sym q.fn target hosts
      q.spec impl q.labels q.entryRt q.entrySt q.entryW q.result q.caller q.facts q.reserve
      rt s.env (.scalar (.uint64 y)) q.decl.fvarId q.tail s.joins q.outer st q.locals
      q.locals.values q.rest t.frames w .uint64 (.i64 y) q.slot u v :=
    ⟨q.active, q.caches,
      ⟨⟨program.trans q.program, rfl, runtime, saved.trans q.saved, rfl, rfl, rfl, q.adapted,
        state, q.aligned, q.dest, q.kind, evidence.valueRelated⟩, scope, q.resources.suspended⟩,
      q.validated, q.frames, q.agrees, q.rooted.toValidationAgrees⟩
  refine ⟨u, v, ?_, path, runtime, rfl, rfl, saved, rfl, .externalBind bound q.rooted⟩
  simp [executeStep, ask, same, called, u]

end Fir.Scalar
