import FirTalos.Binary.BoundConstants
import FirTalos.Binary.SourceFailure

/-!
# A defined failure of the source shows in the hosted run

The hosted run of an accepted entry follows the source run. If the source run ends in a defined failure,
then the hosted run ends in the same one (`hosted_fails`). The run is within the headroom bound, so it
does not end earlier because memory is exhausted: the general step excludes this itself, and no bound on
the whole hosted run is needed.

The target machine is deterministic and does not depend on the source host. So two source hosts cannot
fail for different reasons on the same start. With `SourceFailure.renamed` this shows that a defined
failure needs a request, related to a target state, that the source host does not answer
(`failure_has_request`).
-/

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement
open FirTalos.HostedSteps
open FirTalos.Binary.RuntimeDecrementBridge

open private routed_artN_facts routed_artN_cacheRows routed_artN_instanceImage
  routed_openStepObligations from FirTalos.HostedProtocolCold
open private routed_entry_and_eval_of_reached from FirTalos.HostedProtocolCold
open private regular_row from FirTalos.HostedProtocolRegular
open private unslotted_step from FirTalos.HostedUnslottedLazy
open private compiled_code_entry from FirTalos.HostedVoidEntry
open private spec_stopped from FirTalos.HostedBalancedRC

/-! ## 1. Along the simulation -/

section Simulation
variable {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {input : SourceInput} {init : TargetInit}
  {initial : StructuredWasmState FirTalos.Concrete.Host} {art : HostedArtifact}
  {hosts : FirTalos.Concrete.ResolvedHosts} {am0 : AddrMap} {tables : ClosureTables}
  {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap →
    Fir.Wasm.AbiKind → Prop}

/-- A simulation within the reserve carries a defined failure of the source to the target. Only the
outcomes of a step are used, not how the step is made. -/
theorem failure_reaches_target
    (stepFn : ∀ (st : SimStateRel mod entry art tables hosts hostedServices oracle tgt
        caches closureCands CustomFrame True input init am0 initial (.lists CallGuard.strict)),
      Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)))
    {extra : Nat} (budget : WithinReserve extra init.state.mem input.rt)
    (room : heapBase + floorBytes + extra < wordModulus)
    (small : SmallRun mod oracle entry input)
    {n : Nat} {tr : Array (Spec.Event .bits32)} {world : Nat} {why : DefinedFailure}
    (failed : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inl (.definedFail tr world why))
    (st : SimStateRel mod entry art tables hosts hostedServices oracle tgt
      caches closureCands CustomFrame True input init am0 initial (.lists CallGuard.strict)) :
    ∃ time trace, GenericTargetMachine.atTime (returnMachine (readInstance art init)
        (hostedServices.trap tgt) art.adapted.wasmModule hosts.env) initial time =
      .inl (.definedFail trace world why) := by
  have before {k : Nat} {s} (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) k = .inr s) : k < n := by
    by_contra le
    rw [spec_stopped failed (Nat.le_of_not_lt le)] at at_
    cases at_
  obtain ⟨out⟩ := stepFn st
  cases out with
  | inl out =>
    cases out with
    | topReturn _ _ _ _ _ _ _ source => exact (SourceFailure.return_atTime source failed).elim
    | definedFail k time _ _ _ trace source _ last =>
      have same : (Sum.inl (.definedFail tr world why) : Spec.Transition .bits32) = _ :=
        ((spec_stopped failed (Nat.le_max_left n k)).symm.trans
          (spec_stopped source (Nat.le_max_right n k)))
      cases same
      exact ⟨time, trace, last⟩
    | exhaustion _ _ _ noRoom _ _ _ _ =>
      exact (noRoom trivial budget room (fun n s at_ => (small.2 n s at_).1)).elim
    | sourceFault _ _ fault _ => exact (small.1 _ _ fault).elim
    | sourceFaultAfter _ _ fault _ _ _ => exact (small.1 _ _ fault).elim
    | next st' later _ _ =>
      have := before st'.sourceAt
      exact failure_reaches_target stepFn budget room small failed st'
  | inr last => exact (SourceFailure.return_atTime last.hSrc failed).elim
termination_by n - st.n

end Simulation

/-! ## 2. For every entry -/

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {input : SourceInput} {init : TargetInit} {src inputSrc : Spec.ExternalOracle .bits32} {tgt : TargetOracle}

/-- A filled slot answers the call at once. -/
theorem cached_never_fails {v : Spec.Value .bits32} {n : Nat} {tr : Array (Spec.Event .bits32)} {w : Nat}
    {why : DefinedFailure} (empty : mod.initOrder = [])
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨ (mod.metaOf entry).initClass = .closedLazy)
    {d : Spec.Decl} {ty : ImpureType} (found : mod.program.findDecl? entry = some d) (nullary : d.params = #[])
    (repr : ImpureType.ofExpr? d.type = some ty) (args : input.args = #[])
    (hit : input.rt.globals.lookup entry = some v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) src (Spec.start mod entry input.args input.rt) n ≠
      .inl (.definedFail tr w why) := by
  have returned : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) 2 = .inr ⟨.ret v, [], input.rt⟩ := by
    rcases lazy with lazy | lazy <;>
      simp [Spec.atTime, Spec.start, Spec.step, Spec.advance, Spec.initNext, Spec.invoke, empty, found, nullary,
        repr, args, lazy, hit, Spec.need, Spec.bindParams, Spec.ensure, bind, Except.bind, pure, Except.pure]
  exact SourceFailure.return_atTime returned

/-- What a run of `src` needs in order to be followed within the headroom bound. -/
structure Followed (mod : Spec.Module) (entry : Name) (tables : ClosureTables) (input : SourceInput)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) : Prop where
  admissible : Spec.ExternalOracle.Admissible mod src
  related : OracleRel mod (MemRel true tables) src tgt
  frugal : Frugal mod (MemRel true tables) src tgt
  small : SmallRun mod src entry input

set_option maxHeartbeats 1600000 in
/-- **One target run follows every source host.** `machine` and `initial` do not depend on `src`. -/
theorem hosted_fails
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) inputSrc
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) art input init)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) (tgt : TargetOracle) :
    ∃ (machine : Nat → StructuredWasmState FirTalos.Concrete.Host →
        Sum HostedOutcome (StructuredWasmState FirTalos.Concrete.Host)) (initial : _),
      ∀ src, Followed mod entry (ClosureTables.ofModule art.artifact.symbolic) input src tgt →
      ∀ {n tr world why}, Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
          (Spec.start mod entry input.args input.rt) n = .inl (.definedFail tr world why) →
        ∃ time trace, GenericTargetMachine.atTime machine initial time =
          .inl (.definedFail trace world why) := by
  obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry art accepted
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted art
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  obtain ⟨m, n, r, order⟩ := reordered_of_compile art
  obtain ⟨pre, layout⟩ := layout_of_checked m Fir.Wasm.Symbol.spelling order.valid
  obtain ⟨mid, adapted⟩ := adapt_routed_of_compiled art (accepted_start accepted).1 m n
    order.lowered order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
  obtain ⟨_, tables, _⟩ := routed_artN_facts (reuse := .lists CallGuard.strict) art order layout adapted init
    (hostedServices.externals tgt)
  have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
    rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolved
  have startAll := start
  obtain ⟨world, am, rel, args⟩ := start
  obtain ⟨rows, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  have rowsN := routed_artN_cacheRows art order layout adapted rows
  have cache := rowsN.withSlotPolicy
  have imageN := routed_artN_instanceImage art order layout adapted image
  have relN : StateRel (MemRel true (ClosureTables.ofModule before.symbolic))
      am input.rt init.state input.base init.hostAddrs := by
    rw [tables]
    exact rel
  obtain ⟨extra, budget, room⟩ := reserve_of_base (init := init) (input := input) bound
  rw [← tables]
  let machine := returnMachine (readInstance before init) (hostedServices.trap tgt) mid.wasmModule hosts.env
  let frame := GeneralFrameV2 mod before (cachedDeclarationNames mod.program) none
  by_cases regular : (mod.metaOf entry).initClass = .regular
  · have uncached : entry ∉ cachedDeclarationNames mod.program :=
      CacheArity.regular_not_cached mod entry (accepted_start accepted).1 found regular
    obtain ⟨sym, mem, f, lowered, translated, selected⟩ :=
      regular_row art order adapted accepted uncached found code
    refine ⟨machine, entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init,
      fun src run {_ _ _ _} failed => ?_⟩
    have first : Nonempty (SimStateRel mod entry before
        (ClosureTables.ofModule before.symbolic) hosts hostedServices src tgt
        (cachedDeclarationNames mod.program) none frame True input init am
        (entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init)
        (.lists CallGuard.strict)) := by
      by_cases hVoid : t = .void
      · subst t
        exact mkInitialSimState_of_void_row (reuse := .lists CallGuard.strict)
          (art := before) (hosts := hosts) (services := hostedServices)
          (oracle := src) (tgt := tgt) (CustomFrame := frame) (budgetGuard := True)
          accepted found regular code repr mem lowered translated rfl
          legal.trace legal.args legal.owned world relN args cache imageN
      · exact mkInitialSimState_of_row (reuse := .lists CallGuard.strict)
          (art := before) (hosts := hosts) (services := hostedServices)
          (oracle := src) (tgt := tgt) (CustomFrame := frame) (budgetGuard := True)
          accepted found regular code repr hVoid mem lowered translated rfl
          legal.trace legal.args legal.owned world relN args cache imageN
    obtain ⟨st⟩ := first
    let steps := routed_openStepObligations (reuse := .lists CallGuard.strict) (budgetGuard := True)
      (init := init) (am0 := am) (entryFn := f) (tgt := tgt)
      art order order.lowered order.valid layout adapted accepted run.admissible resolvedN
      legal.args legal.owned run.related (fun _ => run.frugal)
    refine failure_reaches_target (art := before) (hosts := hosts) ?_ budget room run.small failed st
    intro state
    obtain ⟨outcome⟩ := general_step before accepted run.admissible resolvedN
      legal.args legal.owned steps state
    exact ⟨.inl outcome⟩
  have nullary : d.params = #[] := by
    cases empty : d.params.isEmpty with
    | false => exact (regular (regular_of_nonempty_params accepted found empty)).elim
    | true => simpa using empty
  obtain ⟨_, kind, _⟩ := accepted_nullary_entry_facts accepted found nullary
  have lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy := kind.imp_right (·.1)
  by_cases slotted : entry ∈ instanceSlots art.artifact
  · cases looked : input.rt.globals.lookup entry with
    | some v =>
      have noArgs : input.args = #[] := by
        obtain ⟨e, sameDecl, ins⟩ := legal.args.params
        rw [found] at sameDecl
        cases sameDecl
        have := ins.length
        rw [nullary] at this
        exact Array.eq_empty_of_size_eq_zero (by simpa using this.symm)
      exact ⟨machine, entryFrame (initializeInstance before init (hostedServices.externals tgt)) default init,
        fun src _ {_ _ _ _} failed => (cached_never_fails (accepted_start accepted).2 lazy found nullary repr
          noArgs looked failed).elim⟩
    | none =>
      have kept := slotted_implies_nonvoid art accepted found repr slotted
      obtain ⟨reached⟩ := protocol_coldMiss_reached (reuse := .lists CallGuard.strict)
        (services := hostedServices) (srcOracle := inputSrc) (tgt := tgt)
        art accepted found nullary repr lazy code kept order.lowered order.valid layout legal startAll looked
      obtain ⟨s, routedEntry, ⟨routedEval⟩⟩ :=
        routed_entry_and_eval_of_reached art order request slotted code order.lowered order.valid
          layout adapted reached
      refine ⟨machine, entryFrame (initializeInstance before init (hostedServices.externals tgt))
        (s.entry mid.wasmModule.imports.length) init, fun src run {_ _ _ _} failed => ?_⟩
      let st := entry_simStateRel_of_closedLazy_miss (reuse := .lists CallGuard.strict) (hosts := hosts)
        (services := hostedServices) (oracle := src) (tgt := tgt) (budgetGuard := True)
        accepted run.admissible found nullary repr lazy code routedEntry routedEval
        legal.trace legal.args legal.owned world relN cache imageN looked
      let steps := routed_openStepObligations (reuse := .lists CallGuard.strict) (budgetGuard := True)
        (init := init) (am0 := am) (entryFn := s.entry mid.wasmModule.imports.length)
        art order order.lowered order.valid layout adapted accepted run.admissible resolvedN
        legal.args legal.owned run.related (fun _ => run.frugal)
      refine failure_reaches_target (art := before) (hosts := hosts) ?_ budget room run.small failed st
      intro state
      obtain ⟨outcome⟩ := general_step before accepted run.admissible resolvedN
        legal.args legal.owned steps state
      exact ⟨.inl outcome⟩
  · have uncached : entry ∉ cachedDeclarationNames mod.program := by
      intro mem
      apply slotted
      unfold instanceSlots
      rw [cacheDeclarationNames art.artifact, hostedArtifact_initializers_eq art.compiled,
        Array.mem_toList_iff]
      exact mem
    have miss := legal.entrySlot.resolve_right slotted
    obtain ⟨sym, mem, f, lowered, translated, selected⟩ :=
      regular_row art order adapted accepted uncached found code
    refine ⟨machine, entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init,
      fun src run {_ _ _ _} failed => ?_⟩
    obtain ⟨st⟩ := mkInitialSimState_of_unslotted_lazy (reuse := .lists CallGuard.strict)
      (art := before) (hosts := hosts) (services := hostedServices)
      (oracle := src) (tgt := tgt) (budgetGuard := True)
      accepted found lazy nullary code repr miss mem lowered translated rfl
      legal.trace legal.args legal.owned world relN args cache imageN
    exact failure_reaches_target (art := before) (hosts := hosts)
      (unslotted_step (reuse := .lists CallGuard.strict) (budgetGuard := True)
        (init := init) (am0 := am) (entryFn := f) art order order.lowered order.valid layout adapted
        accepted run.admissible resolvedN legal.args legal.owned lazy miss run.related (fun _ => run.frugal))
      budget room run.small failed st

/-! ## 3. The request behind a failure -/

/-- **A small run fails for a defined reason only if the host refuses or panics in a related state.** The
target host then gives the same answer there. -/
theorem failure_has_request
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) inputSrc
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) art input init)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (run : Followed mod entry (ClosureTables.ofModule art.artifact.symbolic) input src tgt)
    {n : Nat} {tr : Array (Spec.Event .bits32)} {world : Nat} {why : DefinedFailure}
    (failed : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) n = .inl (.definedFail tr world why)) :
    ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (s : MemoryState) (am : AddrMap)
      (args : Array ConcreteValue) (w : Nat), q.wellFormed mod ∧ q.typed h = true ∧ LiveArgs h q.args ∧
      MemRel true (ClosureTables.ofModule art.artifact.symbolic) h s am ∧
      TraceRel (SpecValueRel am) args q.args ∧
      ((∃ r, src q h w = .refuse r ∧ tgt q.name args s w = .refuse r) ∨
        ∃ r, src q h w = .panic r ∧ tgt q.name args s w = .panic r) := by
  by_contra none_
  have empty := (accepted_start accepted).2
  have other : Followed mod entry (ClosureTables.ofModule art.artifact.symbolic) input
      (SourceFailure.renamed src) tgt := by
    refine ⟨SourceFailure.renamed_admissible run.admissible, ?_, ?_, SourceFailure.renamed_small empty run.small⟩
    · intro q h s am args w wf typed live mem vals
      have same := run.related q h s am args w wf typed live mem vals
      cases reply : src q h w with
      | ok v h' w' r => rw [reply] at same; rw [SourceFailure.renamed_ok.mpr reply]; exact same
      | refuse r =>
        rw [reply] at same
        exact (none_ ⟨q, h, s, am, args, w, wf, typed, live, mem, vals, .inl ⟨r, reply, same⟩⟩).elim
      | panic r =>
        rw [reply] at same
        exact (none_ ⟨q, h, s, am, args, w, wf, typed, live, mem, vals, .inr ⟨r, reply, same⟩⟩).elim
    · intro q h s am args w wf typed live mem vals
      have cost := run.frugal q h s am args w wf typed live mem vals
      exact ⟨fun v h' w' r ok => cost.1 v h' w' r (SourceFailure.renamed_ok.mp ok),
        fun v h' w' r x t z e ok => cost.2 v h' w' r x t z e (SourceFailure.renamed_ok.mp ok)⟩
  obtain ⟨machine, initial, follow⟩ := hosted_fails art accepted request legal start bound tgt
  obtain ⟨why', ne, failed'⟩ := SourceFailure.renamed_atTime empty failed
  obtain ⟨i, _, left⟩ := follow src run failed
  obtain ⟨j, _, right⟩ := follow _ other failed'
  have same := (stopped left (Nat.le_max_left i j)).symm.trans (stopped right (Nat.le_max_right i j))
  cases same
  exact ne rfl

end FirTalos.Linking.Headroom
