import FirBlueprint.Targets.ScalarRouting.Pending
import FirBlueprint.Targets.ScalarRouting.Source

/-! Visible calls share the internal steps of scalar routing. Both machines
suspend at the import before either handler runs. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness FirBlueprint.Targets
open Fir.LeanIR (ImpureProgram)
open Fir.FirstRequest FirBlueprint.Targets.UnifiedFragment

namespace Fir.Scalar.Visible

def wordService (d : LCNF.Decl .impure) : Bool :=
  match ExternalTypes.signature {params := d.params.map (·.type), result := d.type} with
  | .ok sig => sig.params == #[.uint64] && sig.results == #[.uint64]
  | .error _ => false

/-- The simulation inspects only code with a source origin. Compilation
also needs closure flow for the whole module. Keeping these facts separate
admits both the executable syntax check and the routing hypothesis. -/
structure Supported (p : ImpureProgram) : Prop where
  /-- Parameters and results of declarations found by name are scalar when present. -/
  scalar : AllScalarSignatures p
  /-- Each subterm of a declared body routes scalars or calls a word service. -/
  body : ∀ {code}, Origin p code → checkBody p [] code wordService = true
  /-- The compiler can validate closure flow across the whole module. -/
  flow : closureFlowSafeProgram p = true

theorem Supported.ofChecked {p} (checked : accepts p [] wordService = true) : Supported p :=
  ⟨checkedScalar checked, checkedOrigin checked, checkedFlow checked⟩

variable {p : ImpureProgram} {e : Name} {xs : Array Value} {source : ExternalImpl}
    {provider : ConcreteExternalImpl} {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {root : AbiKind} {w : RefinementWitness}
    {s u : MachineState} {t : StructuredWasmState Host}

/-- Only a successful answer at a request reached from this invocation
needs a matching host reply. A source refusal imposes no condition. -/
def Answers (p : ImpureProgram) (e : Name) (xs : Array Value)
    (source : ExternalImpl) (provider : ConcreteExternalImpl) (w : RefinementWitness) : Prop :=
  ∀ {n s d x waiting resp crt},
    ExecSteps source n (initialState p e xs) s →
    WordExternal d →
    coreStep s = .external (declarationExternalRequest d (words x)) waiting →
    source.call (declarationExternalRequest d (words x)) waiting.runtime = .ok resp →
    ConcreteRuntimeRel crt w waiting.runtime →
    ∃ y world, resp = reply y world waiting.runtime ∧
      provider.call (payload d x) crt = .ok (concreteReply y world crt)

private def Binds (s : MachineState) : Prop :=
  ∀ f ∈ s.frames, ∃ id tail env joins, f = .bind id tail env joins

private theorem Binds.head (saved : Binds s) (nonempty : s.frames ≠ []) :
    ConcreteStructuredBindCallerAtHead s.frames := by
  cases h : s.frames with
  | nil => exact (nonempty h).elim
  | cons f fs =>
    obtain ⟨_, _, _, _, rfl⟩ := saved f (by simp [h])
    exact ⟨_, _, _, _, _, rfl⟩

private def Internal (p : ImpureProgram) : Control → Prop
  | .code _ => True
  | ctrl => Ready p ctrl

private def ImportHead (p : ImpureProgram) (ctrl : Control) : Prop :=
  ∃ (decl : LCNF.LetDecl .impure), ∃ tail name args d, ctrl = .code (.let decl tail) ∧
    decl.value = .fap name args ∧ args.isEmpty = false ∧
    p.findDecl? name = some d ∧ WordExternal d

private theorem classify {n}
    (ok : Supported p)
    (path : ExecSteps source n (initialState p e xs) s)
    (ready : Internal p s.control) :
    RoutingControl p s.control ∨ ImportHead p s.control := by
  cases ctrl : s.control <;> rw [ctrl] at ready <;> try exact .inl ready
  case code c =>
    have yes := ok.body ((Origin.reachable path).2 c ctrl)
    cases c <;> simp only [checkBody] at yes <;> try contradiction
    case «return» => exact .inl RoutingHead.ret
    case cases => exact .inl RoutingHead.branch
    case «let» decl tail =>
      have site := (Bool.and_eq_true_iff.mp yes).1
      cases eq : decl.value <;> rw [eq, checkSite] at site <;> try contradiction
      case fap name args _ =>
        split at site
        · contradiction
        next d found =>
          split at site
          next body code =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at site
            exact .inl (RoutingHead.call eq site.1 found code site.2)
          next md ext =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at site
            refine .inr ⟨decl, tail, name, args, d, rfl, eq, site.1.2, found, ⟨_, ext⟩, ?_⟩
            have passed := site.1.1
            unfold wordService at passed
            split at passed
            next sig sigEq =>
              simp only [Bool.and_eq_true, beq_iff_eq] at passed
              rw [sigEq]
              cases sig
              exact congrArg Except.ok (congrArg₂ Signature.mk passed.1 passed.2)
            · contradiction

-- A routing step is independent of the installed handler.
private theorem silent (program : s.program = p) (head : RoutingControl p s.control)
    (saved : Binds s) (step : executeStep source s = .next u) :
    executeStep rejectExternals s = .next u ∧ Binds u ∧ Internal p u.control := by
  have quiet (h : LocalStep s u) (code : ∀ v, s.control ≠ .yielded v) :
      executeStep rejectExternals s = .next u := by
    obtain ⟨more, fs, base⟩ := h.trim (base := []) (top := s.frames)
      (by simp) (fun v hv => (code v hv).elim)
    simp only [List.append_nil] at fs
    subst more
    simp only [executeStep, base]
  cases ctrl : s.control <;> rw [ctrl] at head
  case invokeValue => exact False.elim head
  case invokeName =>
    change Ready p (.invokeName _ _) at head
    obtain ⟨_, _, found, code, arity, pos⟩ := head
    rw [← program] at found
    obtain ⟨_, rfl, h⟩ := entering step ctrl found code arity pos
    exact ⟨quiet h (by simp [ctrl]), saved, trivial⟩
  case yielded =>
    cases fs : s.frames with
    | nil => simp [executeStep, coreStep, ctrl, fs] at step
    | cons f tail =>
      unfold Binds at saved
      rw [fs, List.forall_mem_cons] at saved
      obtain ⟨_, _, _, _, rfl⟩ := saved.1
      simp only [executeStep, coreStep, ctrl, fs, ExecResult.next.injEq] at step
      subst u
      exact ⟨by simp [executeStep, coreStep, ctrl, fs], saved.2, trivial⟩
  case code =>
    rw [RoutingControl] at head
    cases head with
    | ret =>
      obtain ⟨_, rfl, h⟩ := returning step ctrl
      exact ⟨quiet h (by simp [ctrl]), saved, trivial⟩
    | branch =>
      obtain ⟨_, _, rfl, h⟩ := branching step ctrl
      exact ⟨quiet h (by simp [ctrl]), saved, trivial⟩
    | call site pos found code arity =>
      obtain ⟨_, size, rfl, h⟩ := calling step ctrl site
      exact ⟨quiet h (by simp [ctrl]), List.forall_mem_cons.mpr ⟨⟨_, _, _, _, rfl⟩, saved⟩,
        ⟨_, _, found, code, size.trans arity, positiveArity pos arity⟩⟩

/-- A routing step carries a validated frame stack. An offered import carries
that same stack beneath the pending bind. The pure primitive laws in the
frames are indexed by the rejecting implementation. They are never used to
justify an observable call. -/
structure Linked (p : ImpureProgram) (e : Name) (xs : Array Value)
    (source : ExternalImpl) (provider : ConcreteExternalImpl)
    (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (root : AbiKind) (w : RefinementWitness)
    (s : MachineState) (t : StructuredWasmState Host) : Prop where
  /-- A finite execution with the chosen source handler reaches this state. -/
  reached : ∃ n, ExecSteps source n (initialState p e xs) s
  /-- The target still uses the provider chosen at entry. -/
  installed : t.store.host.externals = provider
  /-- Before the first visible answer, the target still has its entry store. -/
  pristine : t.store.host.runtime.trace.size = 0 →
    t.store = initialStore sym target.wasmModule provider
  /-- Every suspended source frame binds a call result. -/
  saved : Binds s
  /-- Both states are at a routing step or at the same pending import. -/
  paired :
    (Internal p s.control ∧ ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt
      p sym target hosts rejectExternals root w s t) ∨
    Nonempty (PendingImport p sym target hosts rejectExternals root w s t)

theorem Linked.observes (l : Linked p e xs source provider sym target hosts root w s t) :
    ConcretePrefixObservationRel (sourcePrefixObservation s) (concretePrefixObservation t.store) := by
  rcases l.paired with ⟨_, r⟩ | ⟨⟨q⟩⟩
  · exact observesAtRoot r
  · exact q.observes

theorem Linked.beforeReply (l : Linked p e xs source provider sym target hosts root w s t)
    (quiet : s.runtime.trace.size = 0) :
    t.store = initialStore sym target.wasmModule provider := by
  obtain ⟨_, _, rel⟩ := l.observes
  exact l.pristine (rel.size.trans quiet)

private theorem reachImport (head : ImportHead p s.control)
    (paired : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts
      rejectExternals root w s t) (step : executeStep source s = .next u) :
    ∃ v, FinitePath (StructuredWasmStep target.wasmModule hosts.env) 1 t v ∧
      v.store = t.store ∧ compilerStructuredControlRank u < compilerStructuredControlRank s ∧
      ∃ q : PendingImport p sym target hosts rejectExternals root w u v, q.outer = s.frames := by
  obtain ⟨decl, tail, name, args, d, ctrl, site, pos, found, ext⟩ := head
  cases paired with
  | code active current rooted =>
    have eq := current.core.core.focus.sourceControlEq
    cases Control.code.inj (eq.symm.trans ctrl)
    have silentStep : executeStep rejectExternals s = .next u := by
      obtain ⟨_, read⟩ := current.core.core.focus.evalArgs_of_fap_step site step
      rw [← current.core.core.focus.sourceEnvEq] at read
      rw [ExternalSite.stage ctrl site read] at step ⊢
      exact step
    obtain ⟨v, path, store, _, _, rank, q, _, _, outer, _⟩ :=
      stageImport active current rooted site pos found ext silentStep
    exact ⟨v, path, store, rank, q, outer⟩
  | directReady r _ | saturatedReady r _ | lazyReady r _ | externalReady r _ =>
    cases ctrl.symm.trans r.core.ready.sourceControlEq
  | externalBind r _ => cases ctrl.symm.trans r.core.bindFocus.sourceControlEq
  | returned r _ => cases ctrl.symm.trans r.yielded.sourceControlEq

/-- Preserve internal invocation evidence without requiring a host reply
to enter an internal declaration. A dispatched import takes one step. -/
def Segment (p : ImpureProgram) (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (root : AbiKind) (w : RefinementWitness)
    (s u : MachineState) (t : StructuredWasmState Host) (n : Nat)
    (v : StructuredWasmState Host) : Prop :=
  n = 1 ∧ Nonempty (PendingImport p sym target hosts rejectExternals root w s t) ∨
  OnEntry p sym target hosts rejectExternals root w s u t n v

theorem Linked.advance (l : Linked p e xs source provider sym target hosts root w s t)
    (ok : Supported p)
    (law : Answers p e xs source provider w) (step : executeStep source s = .next u) :
    ∃ n v, FinitePath (StructuredWasmStep target.wasmModule hosts.env) n t v ∧
      Linked p e xs source provider sym target hosts root w u v ∧
      (n = 0 → compilerStructuredControlRank u < compilerStructuredControlRank s) ∧
      Segment p sym target hosts root w s u t n v := by
  obtain ⟨count, before⟩ := l.reached
  have after := FirTalos.Correctness.ExecSteps.trans before (.step step (.refl u))
  rcases l.paired with ⟨ready, paired⟩ | ⟨⟨q⟩⟩
  · rcases classify ok before ready with head | head
    · have program := (Origin.reachable before).1
      obtain ⟨silentStep, saved, active⟩ := silent program head l.saved step
      obtain ⟨n, v, path, next, store, entry, rank⟩ :=
        advanceRouting ok.scalar program head l.saved.head paired silentStep
      exact ⟨n, v, path, ⟨after, by rw [store, l.installed],
        by rw [store]; exact l.pristine, saved, .inl ⟨active, next⟩⟩,
        rank, .inr entry⟩
    · obtain ⟨v, path, store, rank, q, outer⟩ := reachImport head paired step
      have saved : Binds u := by
        unfold Binds
        rw [q.saved, outer]
        exact List.forall_mem_cons.mpr ⟨⟨_, _, _, _, rfl⟩, l.saved⟩
      refine ⟨1, v, path, ⟨after, by rw [store, l.installed],
        by rw [store]; exact l.pristine, saved, .inr ⟨q⟩⟩,
        fun _ => rank, .inr ?_⟩
      obtain ⟨_, _, _, _, _, eq, _⟩ := head
      simp [OnEntry, eq]
  · obtain ⟨waiting, ask, same, _⟩ := q.request
    cases answer : source.call (declarationExternalRequest q.callee (words q.x)) s.runtime with
    | error fault =>
      rw [q.refused answer] at step
      contradiction
    | ok resp =>
      have called := answer
      rw [← same] at called
      have rel : ConcreteRuntimeRel t.store.host.runtime w waiting.runtime := same.symm ▸ q.state.1
      obtain ⟨y, world, response, actual⟩ := law before q.ext ask called rel
      rw [same] at response
      subst resp
      rw [← l.installed] at actual
      obtain ⟨u', v, run, path, _, store, value, frames, _, bind⟩ := q.resume answer actual
      cases ExecResult.next.inj (run.symm.trans step)
      refine ⟨1, v, path, ⟨after, ?_, ?_, ?_, .inl ⟨?_, bind⟩⟩, by omega, .inl ⟨rfl, ⟨q⟩⟩⟩
      · rw [store]
        exact l.installed
      · simp [store, targetAfter, replaceRuntime, ConcreteRuntimeState.applyExternalResponse]
      · unfold Binds; rw [frames]; exact l.saved
      · rw [value]; trivial

def simulation (ok : Supported p)
    (law : Answers p e xs source provider w) (sym : Fir.Wasm.Module)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) (root : AbiKind) :
    ConcreteGeneratedTraceSimulation source target.wasmModule hosts.env where
  relation := Linked p e xs source provider sym target hosts root w
  rank := compilerStructuredControlRank
  observes := Linked.observes
  advance := by
    intro s u t link step
    obtain ⟨n, v, path, next, rank, _⟩ := link.advance ok law step
    exact ⟨n, v, path, next, rank⟩

/-- At an external invocation the relation necessarily holds at the actual
import. Internal entry is impossible, even if a host will refuse the call. -/
theorem Linked.offered {name d x}
    (l : Linked p e xs source provider sym target hosts root w s t)
    (ctrl : s.control = .invokeName name (words x))
    (found : p.findDecl? name = some d) (ext : WordExternal d) :
    ∃ q : PendingImport p sym target hosts rejectExternals root w s t,
      q.callee = d ∧ q.x = x := by
  rcases l.paired with ⟨ready, _⟩ | ⟨⟨q⟩⟩
  · simp only [ctrl, Internal, Ready] at ready
    obtain ⟨_, _, other, code, _⟩ := ready
    cases Option.some.inj (found.symm.trans other)
    obtain ⟨_, h⟩ := ext.1
    rw [h] at code
    contradiction
  · obtain ⟨named, args⟩ := Control.invokeName.inj (q.invoke.symm.trans ctrl)
    have looked := q.rows.found
    rw [q.spec.contextProgram, named, found] at looked
    exact ⟨q, (Option.some.inj looked).symm, by simpa [words] using args⟩

/-- Finite prefixes include the last cut before a possible refusal. -/
theorem Linked.cut (l : Linked p e xs source provider sym target hosts root w s t)
    (ok : Supported p) (law : Answers p e xs source provider w)
    {n} (steps : ExecSteps source n s u) :
    ∃ k v, FinitePath (StructuredWasmStep target.wasmModule hosts.env) k t v ∧
      Linked p e xs source provider sym target hosts root w u v ∧
      ConcretePrefixObservationRel (sourcePrefixObservation u) (concretePrefixObservation v.store) :=
  (simulation ok law sym target hosts root).execSteps l steps

/-- Every matched endpoint lies on one cofinal target trajectory, including
the states immediately before and after imports. -/
theorem Linked.forever (l : Linked p e xs source provider sym target hosts root w s t)
    (ok : Supported p) (law : Answers p e xs source provider w)
    (src : SourceRun source) (first : src.state 0 = s) :
    ∃ dst : TargetRun target hosts, dst.state 0 = t ∧
      ∃ k : Nat → Nat, k 0 = 0 ∧ (∀ i j, i ≤ j → k i ≤ k j) ∧ (∀ n, ∃ i, n < k i) ∧
        (∀ i, k (i+1) = k i →
          compilerStructuredControlRank (src.state (i+1)) < compilerStructuredControlRank (src.state i)) ∧
        ∀ i, Linked p e xs source provider sym target hosts root w (src.state i) (dst.state (k i)) ∧
          ConcretePrefixObservationRel (sourcePrefixObservation (src.state i))
            (concretePrefixObservation (dst.state (k i)).store) ∧
          Segment p sym target hosts root w (src.state i) (src.state (i+1))
            (dst.state (k i)) (k (i+1) - k i) (dst.state (k (i+1))) := by
  subst s
  let sim := simulation ok law sym target hosts root
  exact sim.toGeneric.matchInfiniteWith src (start := t) l
    (fun i => Segment p sym target hosts root w (src.state i) (src.state (i+1)))
    (fun i _ linked => Linked.advance linked ok law (src.step_next i))

open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Production compilation fixes one export before choosing inputs or
providers. No matching-answer law is required to establish the initial
relation. Use `Linked.cut` or `Linked.forever` to follow a particular run. -/
theorem start {c : UnifiedCompilation} {d : LCNF.Decl .impure} {body}
    (ok : Supported p) (compiled : checkUnifiedCompilation p = .ok c)
    (found : p.findDecl? e = some d) (code : d.value = .code body)
    (positive : 0 < d.params.size) (result : effectiveDeclarationResultKind? d ≠ none) :
    ∃ ks idx fn root, declarationParameterKinds? p d = some ks ∧
      effectiveDeclarationResultKind? d = some root ∧ Export c e idx fn ∧ fn.results.length = 1 ∧
      ∀ xs inputs, freshInputs? p d xs = some inputs →
      ∀ provider source, inputs.length = fn.numParams ∧ ∃ s, coreStep (initialState p e xs) = .next s ∧
        s.control = .code body ∧ s.frames = [] ∧
        Linked p e xs source provider c.symbolic c.target c.hosts root (witness c) s
          (StructuredWasmState.functionEntry fn
            (initialStore c.symbolic c.target.wasmModule provider) inputs) := by
  obtain ⟨ks, ctx, fn, spec, kinds, abi, row, enter⟩ :=
    compiledEntry ok.flow result compiled found code positive
  refine ⟨ks, _, _, _, kinds, abi, row, spec.singleResult, ?_⟩
  intro args inputs encoded provider source
  obtain ⟨env, core, arity, initial⟩ := enter provider args inputs encoded
  exact ⟨arity, _, core, rfl, rfl, ⟨1, .step (executeStep_of_coreStep_next source core) (.refl _)⟩,
    rfl, fun _ => rfl, by simp [Binds, sourceCodeState], .inl ⟨trivial, initial⟩⟩

/-- Keep the linked pair at the last source step. It supplies both the
observable reply and the store used for the machine's final readback. -/
theorem returned {c : UnifiedCompilation} {idx fn inputs obs value}
    (compiled : checkUnifiedCompilation p = .ok c)
    (row : Export c e idx fn) (single : fn.results.length = 1)
    (arity : List.length inputs = fn.numParams)
    (ok : Supported p) (law : Answers p e xs source provider (witness c))
    (l : Linked p e xs source provider c.symbolic c.target c.hosts root (witness c) s
      (StructuredWasmState.functionEntry fn
        (initialStore c.symbolic c.target.wasmModule provider) inputs))
    (execution : ExecEvaluates source s obs) (answer : obs.outcome = .returned value) :
    let store := initialStore c.symbolic c.target.wasmModule provider
    ∃ last t, Linked p e xs source provider c.symbolic c.target c.hosts root (witness c) last t ∧
      obs = ReturnedObservation last.runtime value ∧
      Finished c.target c.hosts idx (StructuredWasmState.functionEntry fn store inputs)
        store inputs last.runtime value root [] t.store := by
  obtain ⟨_, last, steps, done⟩ := execution
  obtain ⟨count, v, path, live, _⟩ := l.cut ok law steps
  obtain ⟨control, empty, same⟩ := sourceExecReturned_terminal done answer
  rcases live.paired with ⟨_, paired⟩ | ⟨⟨q⟩⟩
  · refine ⟨last, v, live, ?_, ?_⟩
    · simpa only [observe, ReturnedObservation] using same
    · simpa only [List.append_nil] using finishAt (tail := []) (n := count)
        (compilationEquations compiled).2.2.1 row.internal row.selected single arity
        (by simpa only [List.append_nil] using path) paired control empty
  · cases control.symm.trans q.invoke

end Fir.Scalar.Visible
