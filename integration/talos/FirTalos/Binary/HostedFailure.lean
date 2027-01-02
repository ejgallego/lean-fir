module

public import FirTalos.Binary.BoundConstants
public import FirTalos.Binary.SourceFailure
public import FirTalos.Binary.SourceUnreachable
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedVoidEntry
import all FirTalos.HostedProtocolCold
import all FirTalos.HostedProtocolRegular
import all FirTalos.HostedUnslottedLazy

/-!
# A defined failure or explicit source trap in the hosted run

The shared entry simulation follows both kinds of source stop. An unreach
is preserved as a specific reached instruction through tail-call elimination
unless the hosted machine first runs out of memory (`hosted_unreach`).

The hosted run of an accepted entry follows the source run. If the source run ends in a defined failure,
then the hosted run ends in the same one, or memory is exhausted first (`hosted_fails`). A small run
within the headroom bound does not exhaust memory: the general step excludes this itself, and no bound on
the whole hosted run is needed.

The target machine is deterministic and does not depend on the source host. So two source hosts cannot
fail for different reasons on the same start. With `SourceFailure.renamed` this shows that a defined
failure needs a request, related to a target state, that the source host does not answer
(`failure_has_request`). Without the headroom bound, the hosted run is exhausted (`hosted_exhausts`).
-/

@[expose] public section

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
  routed_openStepObligations_observed from FirTalos.HostedProtocolCold
open private routed_entry_and_eval_of_reached from FirTalos.HostedProtocolCold
open private regular_row from FirTalos.HostedProtocolRegular
open private unslotted_step_observed from FirTalos.HostedUnslottedLazy
open private compiled_code_entry from FirTalos.HostedVoidEntry
open private spec_stopped from FirTalos.HostedBalancedRC

/-! ## 1. Along the simulation -/

/-- The headroom of a start, as the simulation uses it. -/
def WithinHeadroom (input : SourceInput) (init : TargetInit) : Prop :=
  ∃ extra, WithinReserve extra init.state.mem input.rt ∧ heapBase + floorBytes + extra < wordModulus

section Simulation
variable {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {input : SourceInput} {init : TargetInit}
  {initial : StructuredWasmState FirTalos.Concrete.Host} {art : HostedArtifact}
  {hosts : FirTalos.Concrete.ResolvedHosts} {am0 : AddrMap} {tables : ClosureTables}
  {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap →
    Fir.Wasm.AbiKind → Prop} {guard : Prop} {calls : CallGuard}

/-- A simulation carries a defined failure of the source to the target, or the target runs out of memory.
Only the outcomes of a step are used, not how the step is made. With `guard` the step knows that the host
is frugal, and a small run within the reserve is not exhausted. -/
theorem failure_reaches_target
    (stepFn : ∀ (st : SimStateRel mod entry art tables hosts hostedServices oracle tgt
        caches closureCands CustomFrame guard input init am0 initial (.lists calls)),
      Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)))
    {n : Nat} {tr : Array (Spec.Event .bits32)} {world : Nat} {why : DefinedFailure}
    (failed : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inl (.definedFail tr world why))
    (st : SimStateRel mod entry art tables hosts hostedServices oracle tgt
      caches closureCands CustomFrame guard input init am0 initial (.lists calls)) :
    ∃ time, (∃ trace, GenericTargetMachine.atTime (returnMachine (readInstance art init)
          (hostedServices.trap tgt) art.adapted.wasmModule hosts.env) initial time =
        .inl (.definedFail trace world why)) ∨
      (∃ trace final witness, GenericTargetMachine.atTime (returnMachine (readInstance art init)
          (hostedServices.trap tgt) art.adapted.wasmModule hosts.env) initial time =
        .inl (.exhausted trace final witness)) ∧
        (guard → WithinHeadroom input init → SmallRun mod oracle entry input → False) := by
  have before {k : Nat} {s} (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) k = .inr s) : k < n := by
    by_contra le
    rw [spec_stopped failed (Nat.le_of_not_lt le)] at at_
    cases at_
  have same {k : Nat} {b} (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) k = .inl b) :
      (Sum.inl (.definedFail tr world why) : Spec.Transition .bits32) = .inl b :=
    (spec_stopped failed (Nat.le_max_left n k)).symm.trans (spec_stopped at_ (Nat.le_max_right n k))
  obtain ⟨out⟩ := stepFn st
  cases out with
  | inl out =>
    cases out with
    | topReturn _ _ _ _ _ _ _ source => exact (SourceFailure.return_atTime source failed).elim
    | definedFail k time _ _ _ trace source _ last =>
      cases same source
      exact ⟨time, .inl ⟨trace, last⟩⟩
    | exhaustion failAt witness _ noRoom _ _ _ last =>
      refine ⟨failAt + 1, .inr ⟨⟨_, _, _, last⟩, fun on ⟨extra, budget, room⟩ small => ?_⟩⟩
      exact noRoom on budget room fun n s at_ => (small.2 n s at_).1
    | sourceFault _ _ fault _ _ => cases same fault
    | sourceFaultAfter _ _ fault _ _ _ _ => cases same fault
    | next st' later _ _ =>
      have := before st'.sourceAt
      exact failure_reaches_target stepFn failed st'
  | inr last => exact (SourceFailure.return_atTime last.hSrc failed).elim
termination_by n - st.n

end Simulation

/-! ## 2. For every entry -/

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {input : SourceInput} {init : TargetInit} {src inputSrc : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
  {calls : CallGuard} [FirTalos.ClosureShapes.Serves mod.program (.lists calls)]

/-- A filled slot answers the call at once. -/
private theorem cached_return {v : Spec.Value .bits32} (empty : mod.initOrder = [])
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨ (mod.metaOf entry).initClass = .closedLazy)
    {d : Spec.Decl} {ty : ImpureType} (found : mod.program.findDecl? entry = some d) (nullary : d.params = #[])
    (repr : ImpureType.ofExpr? d.type = some ty) (args : input.args = #[])
    (hit : input.rt.globals.lookup entry = some v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) 2 = .inr ⟨.ret v, [], input.rt⟩ := by
  rcases lazy with lazy | lazy <;>
    simp [Spec.atTime, Spec.start, Spec.step, Spec.advance, Spec.initNext, Spec.invoke, empty, found, nullary,
      repr, args, lazy, hit, Spec.need, Spec.bindParams, Spec.ensure, bind, Except.bind, pure, Except.pure]

theorem cached_never_fails {v : Spec.Value .bits32} {n : Nat} {tr : Array (Spec.Event .bits32)} {w : Nat}
    {why : DefinedFailure} (empty : mod.initOrder = [])
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨ (mod.metaOf entry).initClass = .closedLazy)
    {d : Spec.Decl} {ty : ImpureType} (found : mod.program.findDecl? entry = some d) (nullary : d.params = #[])
    (repr : ImpureType.ofExpr? d.type = some ty) (args : input.args = #[])
    (hit : input.rt.globals.lookup entry = some v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) src (Spec.start mod entry input.args input.rt) n ≠
      .inl (.definedFail tr w why) := by
  exact SourceFailure.return_atTime (cached_return empty lazy found nullary repr args hit)

/-- What a run of `src` needs in order to be followed. With `guard` the host is frugal. -/
structure Followed (mod : Spec.Module) (tables : ClosureTables) (src : Spec.ExternalOracle .bits32)
    (tgt : TargetOracle) (guard : Prop) : Prop where
  admissible : Spec.ExternalOracle.Admissible mod src
  related : PaidOracleRel mod (MemRel true tables) src tgt
  frugal : guard → PaidFrugal mod (MemRel true tables) src tgt

/-- The entry proof supplies a first simulation state and the steps for this
particular source oracle. The machine and starting frame are shared across
oracles and observations. A report observer can use the dispatch proof
without changing the host implementation used to execute the call. -/
private def HasSimulation (mod : Spec.Module) (tables : ClosureTables) (entry : Name) (src : Spec.ExternalOracle .bits32)
    (tgt : TargetOracle) (guard : Prop) (input : SourceInput) (init : TargetInit) (calls : CallGuard)
    (machine : Nat → StructuredWasmState Host → Sum HostedOutcome (StructuredWasmState Host))
    (initial : StructuredWasmState Host) : Prop :=
  ∀ observe : ∀ t, DispatchObserver hostedServices mod t (.lists calls),
  ∃ (before : HostedArtifact) (hosts : FirTalos.Concrete.ResolvedHosts) (am : AddrMap)
      (frame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → Fir.Wasm.AbiKind → Prop),
    resolveHostsIn (.lists calls) before.symbolic = .ok hosts ∧
    ClosureTables.ofModule before.symbolic = tables ∧
    machine = returnMachine (readInstance before init) (hostedServices.trap tgt)
      before.adapted.wasmModule hosts.env ∧
    let State := SimStateRel mod entry before (ClosureTables.ofModule before.symbolic)
      hosts (observe (ClosureTables.ofModule before.symbolic)).watched src tgt (cachedDeclarationNames mod.program) none frame
      guard input init am initial (.lists calls)
    Nonempty State ∧ ∀ st : State, Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st))

/-- Store invariants, exhaustion and explicit traps survive direct self-call elimination. -/
private def StopsPreserved (art : HostedArtifact) (sym : HostedExport) (tgt : TargetOracle)
    (init : TargetInit) (calls : CallGuard)
    (machine : Nat → StructuredWasmState Host → Sum HostedOutcome (StructuredWasmState Host))
    (initial : StructuredWasmState Host) : Prop :=
  (∀ (P : Wasm.Store Host → Prop),
    (∀ i s, GenericTargetMachine.atTime machine initial i = .inr s → P s.store) →
    ∀ {hosts}, resolveHostsIn (.lists calls) art.symbolic = .ok hosts →
    ∀ {f}, art.adapted.wasmModule.funcs[sym.sourceIndex]? = some f →
    ∀ i s, GenericTargetMachine.atTime (returnMachine (readInstance art init) (hostedServices.trap tgt)
      art.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art init (hostedServices.externals tgt)) f init) i =
        .inr s → P s.store) ∧
  (∀ {time trace final witness}, GenericTargetMachine.atTime machine initial time =
      .inl (.exhausted trace final witness) →
    ∀ {raw}, instanceRunsIn (.lists calls) hostedServices tgt art sym init raw →
      ∃ t w e, raw = .exhausted t w e) ∧
  (ReachesTrapInstruction machine initial → ∀ {hosts}, resolveHostsIn (.lists calls) art.symbolic = .ok hosts →
    ∃ f, art.adapted.wasmModule.funcs[sym.sourceIndex]? = some f ∧
      ReachesTrapInstruction (returnMachine (readInstance art init) (hostedServices.trap tgt)
        art.adapted.wasmModule hosts.env)
        (entryFrame (initializeInstance art init (hostedServices.externals tgt)) f init))

omit [FirTalos.ClosureShapes.Serves mod.program (.lists calls)] in
/-- Both observations use the same adapted layouts, resolved hosts and entry arguments. -/
private theorem stops_after_tail {f : Wasm.Function} {hosts : FirTalos.Concrete.ResolvedHosts}
    {slots : List Name} {HeapRel : HeapRelation} {abi : HostedAbi}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result} {mid : AdaptedModule}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (order : Reordered art m n r)
    (adapted : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (resolved : resolveHostsIn (.lists calls) art.artifact.symbolic = .ok hosts)
    (resolvedN : resolveHostsIn (.lists calls) n = .ok hosts)
    (selected : mid.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f)
    (legal : LegalInput mod entry slots inputSrc HeapRel HostedAbiMatches abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) art input init)
    (count : init.args.size = (show HostedAbi from art.abi).params.length) :
    StopsPreserved art.artifact art.exportSymbol tgt init calls
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt) mid.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) f init) := by
  have post : AdaptedLayout r.module Fir.Wasm.Symbol.spelling art.artifact.adapted := by
    rw [← order.output]
    exact layout_of_adapt art.artifact.adaptedFromSource
  have rowsLayout := layout_of_adapt adapted
  have align := adapt_eliminateDirectSelfCalls_of_layout order.elim rowsLayout post
  have index := (List.getElem?_eq_some_iff.mp selected).1
  rw [align.funcsLengthSrc] at index
  have fn := Array.getElem?_eq_getElem index
  obtain ⟨_, _, old, new, _⟩ := align.funcAligned _ _ fn
  cases Option.some.inj (old.symm.trans selected)
  have sound : HostAritySound mid.wasmModule hosts.env :=
    resolvedHosts_aritySound_of_imports (Tables.of_adapt adapted).imports resolvedN
  have length : (init.args.toList.map fun c => physicalOfLane c.toLaneValue).length =
      n.functions[art.exportSymbol.sourceIndex].params.size := by
    simp only [List.length_map, Array.length_toList]
    exact order.arity count _ fn
  have ready := instance_start_clear art accepted legal start (hostedServices.externals tgt)
  constructor
  · intro P inv other res fn' row
    cases Except.ok.inj (resolved.symm.trans res)
    cases Option.some.inj (new.symm.trans row)
    exact tailCall_storeInvariant_of_layout order.elim rowsLayout post fn old new hosts.env sound
      hostedAtomic (hostedRestartAtomic _) (fun s => s.host.runtime.trace)
      (readReturn (readInstance art.artifact init))
      (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
      (initializeInstance art.artifact init (hostedServices.externals tgt)) _ length P inv
  constructor
  case right =>
    intro trap other chosen
    cases Except.ok.inj (resolved.symm.trans chosen)
    refine ⟨_, new, ?_⟩
    obtain ⟨_, _, enter, paired⟩ :=
      enter_function_sim (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
        (terminal := readReturn (readInstance art.artifact init))
        (classifyTrap := classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
        (env := hosts.env) align fn old new
        (initializeInstance art.artifact init (hostedServices.externals tgt)) _ length CallStackRel.nil
    exact reachesTrapInstruction_of_sim align (Tables.of_adapt adapted).imports sound
      (hostedRestartAtomic _) enter paired trap
  intro time t w e stop raw runs
  unfold instanceRunsIn at runs
  dsimp only at runs
  rw [ready] at runs
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, rawAtIn, resolved, new] at runs
  obtain ⟨out, run, rfl⟩ := runs
  obtain ⟨_, _, both⟩ := tailCall_traceRuns_match_of_layout order.elim rowsLayout post fn old new hosts.env sound
    hostedAtomic (hostedRestartAtomic _) (fun s => s.host.runtime.trace) (fun s => s.host.runtime.world)
    (readReturn (readInstance art.artifact init))
    (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
    (initializeInstance art.artifact init (hostedServices.externals tgt)) _ length
  rcases both out _ run (.finite stop) with rfl | ⟨i, j, s, rfl, bad⟩
  · exact ⟨_, _, _, rfl⟩
  · rcases classifyHeapTrap_cases (viewEvents id) (hostedServices.trap tgt) s with same | ⟨_, same⟩
    · rw [same j] at bad
      simp only [hostedServices] at bad
      split at bad <;> cases bad
    · rw [same i]
      exact ⟨_, _, _, rfl⟩

set_option maxHeartbeats 1600000 in
private theorem entry_simulation
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) inputSrc
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) art input init)
    (tgt : TargetOracle) (guard : Prop) :
    (entry ∈ instanceSlots art.artifact ∧ (∃ v, input.rt.globals.lookup entry = some v) ∧
      ∀ src, ∃ v, Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) 2 = .inr ⟨.ret v, [], input.rt⟩) ∨
    ∃ machine initial,
      (∀ src, Followed mod (ClosureTables.ofModule art.artifact.symbolic) src tgt guard →
        HasSimulation mod (ClosureTables.ofModule art.artifact.symbolic) entry src tgt guard input init calls machine initial) ∧
      StopsPreserved art.artifact art.exportSymbol tgt init calls machine initial := by
  have count := legal_arity art legal start
  obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry art accepted
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted art
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists calls) resolve
  obtain ⟨m, n, r, order⟩ := reordered_of_compile art
  obtain ⟨pre, layout⟩ := layout_of_checked m Fir.Wasm.Symbol.spelling order.valid
  obtain ⟨mid, adapted⟩ := adapt_routed_of_compiled art (accepted_start accepted).1 m n
    order.lowered order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
  obtain ⟨_, tables, _, _, _, storeEq, cacheEq, _⟩ := routed_artN_facts (reuse := .lists calls) art order layout adapted init
    (hostedServices.externals tgt)
  have resolvedN : resolveHostsIn (.lists calls) n = .ok hosts := by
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
  rw [← tables]
  let machine := returnMachine (readInstance before init) (hostedServices.trap tgt) mid.wasmModule hosts.env
  let frame := GeneralFrameV2 mod before (cachedDeclarationNames mod.program) none
  by_cases regular : (mod.metaOf entry).initClass = .regular
  · have uncached : entry ∉ cachedDeclarationNames mod.program :=
      CacheArity.regular_not_cached mod entry (accepted_start accepted).1 found regular
    obtain ⟨sym, mem, f, lowered, translated, selected⟩ :=
      regular_row art order adapted accepted uncached found code
    refine .inr ⟨machine, entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init,
      fun src run observe => ?_, ?_⟩
    rotate_left
    · unfold machine
      rw [cacheEq, storeEq]
      exact stops_after_tail art accepted order adapted resolved resolvedN selected legal startAll count
    have first : Nonempty (SimStateRel mod entry before
        (ClosureTables.ofModule before.symbolic) hosts (observe (ClosureTables.ofModule n)).watched src tgt
        (cachedDeclarationNames mod.program) none frame guard input init am
        (entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init)
        (.lists calls)) := by
      by_cases hVoid : t = .void
      · subst t
        exact mkInitialSimState_of_void_row (reuse := .lists calls)
          (art := before) (hosts := hosts) (services := (observe (ClosureTables.ofModule n)).watched)
          (oracle := src) (tgt := tgt) (CustomFrame := frame) (budgetGuard := guard)
          accepted found regular code repr mem lowered translated rfl
          legal.trace legal.args legal.owned world relN args cache imageN
      · exact mkInitialSimState_of_row (reuse := .lists calls)
          (art := before) (hosts := hosts) (services := (observe (ClosureTables.ofModule n)).watched)
          (oracle := src) (tgt := tgt) (CustomFrame := frame) (budgetGuard := guard)
          accepted found regular code repr hVoid mem lowered translated rfl
          legal.trace legal.args legal.owned world relN args cache imageN
    obtain ⟨st⟩ := first
    let steps := routed_openStepObligations_observed (reuse := .lists calls) (budgetGuard := guard)
      (init := init) (am0 := am) (entryFn := f) (tgt := tgt)
      art order order.lowered order.valid layout adapted accepted (closuresReady_of_compile art) run.admissible resolvedN
      legal.args legal.owned run.related run.frugal (observe _)
    refine ⟨before, hosts, am, frame, resolvedN, rfl, rfl, ⟨st⟩, ?_⟩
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
      exact .inl ⟨slotted, ⟨v, rfl⟩, fun src => ⟨v, cached_return (accepted_start accepted).2 lazy found nullary
        repr noArgs looked⟩⟩
    | none =>
      have kept := slotted_implies_nonvoid art accepted found repr slotted
      obtain ⟨reached⟩ := protocol_coldMiss_reached (reuse := .lists calls)
        (services := hostedServices) (srcOracle := inputSrc) (tgt := tgt)
        art accepted found nullary repr lazy code kept order.lowered order.valid layout legal startAll looked
      obtain ⟨s, routedEntry, ⟨routedEval⟩⟩ :=
        routed_entry_and_eval_of_reached art order request slotted code order.lowered order.valid
          layout adapted reached
      refine .inr ⟨machine, entryFrame (initializeInstance before init (hostedServices.externals tgt))
        (s.entry mid.wasmModule.imports.length) init, fun src run observe => ?_, ?_⟩
      rotate_left
      · unfold machine
        rw [cacheEq, storeEq]
        exact stops_after_tail art accepted order adapted resolved resolvedN routedEntry.publicRow legal
          startAll count
      let st := entry_simStateRel_of_closedLazy_miss (reuse := .lists calls) (hosts := hosts)
        (services := (observe (ClosureTables.ofModule n)).watched) (oracle := src) (tgt := tgt) (budgetGuard := guard)
        accepted run.admissible found nullary repr lazy code routedEntry routedEval
        legal.trace legal.args legal.owned world relN cache imageN looked
      let steps := routed_openStepObligations_observed (reuse := .lists calls) (budgetGuard := guard)
        (init := init) (am0 := am) (entryFn := s.entry mid.wasmModule.imports.length)
        art order order.lowered order.valid layout adapted accepted (closuresReady_of_compile art) run.admissible resolvedN
        legal.args legal.owned run.related run.frugal (observe _)
      refine ⟨before, hosts, am, frame, resolvedN, rfl, rfl, ⟨st⟩, ?_⟩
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
    refine .inr ⟨machine, entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init,
      fun src run observe => ?_, ?_⟩
    rotate_left
    · unfold machine
      rw [cacheEq, storeEq]
      exact stops_after_tail art accepted order adapted resolved resolvedN selected legal startAll count
    obtain ⟨st⟩ := mkInitialSimState_of_unslotted_lazy (reuse := .lists calls)
      (art := before) (hosts := hosts) (services := (observe (ClosureTables.ofModule n)).watched)
      (oracle := src) (tgt := tgt) (budgetGuard := guard)
      accepted found lazy nullary code repr miss mem lowered translated rfl
      legal.trace legal.args legal.owned world relN args cache imageN
    exact ⟨before, hosts, am, UnslottedFrame mod entry before (cachedDeclarationNames mod.program) none,
      resolvedN, rfl, rfl, ⟨st⟩, unslotted_step_observed (reuse := .lists calls) (budgetGuard := guard)
        (init := init) (am0 := am) (entryFn := f) art order order.lowered order.valid layout adapted
        accepted (closuresReady_of_compile art) run.admissible resolvedN legal.args legal.owned
        lazy miss run.related run.frugal (observe _)⟩

/-- **One target run follows every source host.** Either no source run fails, or there is a machine that does
not depend on `src`. It ends as the failed source run, or it is exhausted and then the hosted instance is
exhausted. -/
theorem hosted_fails
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) inputSrc
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) art input init)
    (tgt : TargetOracle) (guard : Prop) :
    (∀ src {n tr world why}, Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠ .inl (.definedFail tr world why)) ∨
    ∃ (machine : Nat → StructuredWasmState FirTalos.Concrete.Host →
        Sum HostedOutcome (StructuredWasmState FirTalos.Concrete.Host)) (initial : _),
      (∀ src, Followed mod (ClosureTables.ofModule art.artifact.symbolic) src tgt guard →
        ∀ {n tr world why}, Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
            (Spec.start mod entry input.args input.rt) n = .inl (.definedFail tr world why) →
          ∃ time, (∃ trace, GenericTargetMachine.atTime machine initial time =
              .inl (.definedFail trace world why)) ∨
            (∃ trace final witness, GenericTargetMachine.atTime machine initial time =
              .inl (.exhausted trace final witness)) ∧
              (guard → WithinHeadroom input init → SmallRun mod src entry input → False)) ∧
      ∀ {time trace final witness}, GenericTargetMachine.atTime machine initial time =
          .inl (.exhausted trace final witness) →
        ∀ {raw}, instanceRunsIn (.lists calls) hostedServices tgt art.artifact art.exportSymbol
          init raw → ∃ t w e, raw = .exhausted t w e := by
  rcases entry_simulation (calls := calls) art accepted request legal start tgt guard with
    cached | ⟨machine, initial, simulate, keep⟩
  · left
    intro src n tr world why
    obtain ⟨_, returned⟩ := cached.2.2 src
    exact SourceFailure.return_atTime returned
  refine .inr ⟨machine, initial, ?_, keep.2.1⟩
  intro src run n tr world why failed
  obtain ⟨_, _, _, _, _, _, rfl, ⟨st⟩, stepFn⟩ := simulate src run (fun _ => .original)
  exact failure_reaches_target stepFn failed st

/-- A source explicitly reaching unreach forces a reached trap in the actual
adapted entry, unless the hosted instance exhausted its memory first. -/
theorem hosted_unreach
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) src
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) art input init)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (related : PaidOracleRel mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : resolveHostsIn (.lists calls) art.artifact.symbolic = .ok hosts)
    (reached : StopsAtUnreach mod src (Spec.start mod entry input.args input.rt))
    {raw : RawTargetBehavior}
    (run : instanceRunsIn (.lists calls) hostedServices tgt art.artifact art.exportSymbol init raw) :
    (∃ f, art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f ∧
      ReachesTrapInstruction (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
        (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) f init)) ∨
    ∃ t w e, raw = .exhausted t w e := by
  rcases entry_simulation (calls := calls) art accepted request legal start tgt False with
    cached | ⟨machine, initial, simulate, keep⟩
  · obtain ⟨_, returned⟩ := cached.2.2 src
    exact (reached.not_return returned).elim
  obtain ⟨_, _, _, _, _, _, rfl, ⟨st⟩, stepFn⟩ :=
    simulate src ⟨admissible, related, False.elim⟩ (fun _ => .original)
  obtain ⟨_, _, _, _, _, at_⟩ := reached
  rcases unreach_reaches_target stepFn at_ st with trap | ⟨_, _, _, _, full⟩
  · exact .inl (keep.2.2 trap resolved)
  · exact .inr (keep.2.1 full run)

/-! ## 3. The request behind a failure -/

/-- **Two related source hosts do not fail for different reasons in a small run.** The hosted machine does not
depend on the source host, and it would show both reasons. -/
theorem small_fails_once {other : Spec.ExternalOracle .bits32}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) inputSrc
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) art input init)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (run : Followed mod (ClosureTables.ofModule art.artifact.symbolic) src tgt True)
    (run' : Followed mod (ClosureTables.ofModule art.artifact.symbolic) other tgt True)
    (small : SmallRun mod src entry input) (small' : SmallRun mod other entry input) {n n' : Nat}
    {tr tr' : Array (Spec.Event .bits32)} {world world' : Nat} {why why' : DefinedFailure}
    (failed : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) n = .inl (.definedFail tr world why))
    (failed' : Spec.atTime mod (Spec.stickyRcPolicy .bits32) other
      (Spec.start mod entry input.args input.rt) n' = .inl (.definedFail tr' world' why')) : why' = why := by
  rcases hosted_fails (calls := .strict) art accepted request legal start tgt True with never | ⟨machine, initial, follow, _⟩
  · exact (never src failed).elim
  have headroom : WithinHeadroom input init := reserve_of_base bound
  obtain ⟨i, ⟨_, left⟩ | ⟨_, no⟩⟩ := follow src run failed
  swap
  · exact (no trivial headroom small).elim
  obtain ⟨j, ⟨_, right⟩ | ⟨_, no⟩⟩ := follow _ run' failed'
  swap
  · exact (no trivial headroom small').elim
  have same := (stopped left (Nat.le_max_left i j)).symm.trans (stopped right (Nat.le_max_right i j))
  cases same
  rfl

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
    (run : Followed mod (ClosureTables.ofModule art.artifact.symbolic) src tgt True)
    (small : SmallRun mod src entry input) {n : Nat} {tr : Array (Spec.Event .bits32)} {world : Nat} {why : DefinedFailure}
    (failed : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) n = .inl (.definedFail tr world why)) :
    ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (s : MemoryState) (am : AddrMap)
      (args : Array ConcreteValue) (w : Nat), q.wellFormed mod ∧ q.typed h = true ∧ LiveArgs h q.args ∧
      Fir.Compiler.Primitives.SharesPaid h q ∧
      MemRel true (ClosureTables.ofModule art.artifact.symbolic) h s am ∧
      TraceRel (SpecValueRel am) args q.args ∧
      ((∃ r, src q h w = .refuse r ∧ tgt q.name args s w = .refuse r) ∨
        ∃ r, src q h w = .panic r ∧ tgt q.name args s w = .panic r) := by
  by_contra none_
  have empty := (accepted_start accepted).2
  have other : Followed mod (ClosureTables.ofModule art.artifact.symbolic)
      (SourceFailure.renamed src) tgt True := by
    refine ⟨SourceFailure.renamed_admissible run.admissible, ?_, fun _ => ?_⟩
    · intro q h s am args w wf typed live paid mem vals
      have same := run.related q h s am args w wf typed live paid mem vals
      cases reply : src q h w with
      | ok v h' w' r => rw [reply] at same; rw [SourceFailure.renamed_ok.mpr reply]; exact same
      | refuse r =>
        rw [reply] at same
        exact (none_ ⟨q, h, s, am, args, w, wf, typed, live, paid, mem, vals, .inl ⟨r, reply, same⟩⟩).elim
      | panic r =>
        rw [reply] at same
        exact (none_ ⟨q, h, s, am, args, w, wf, typed, live, paid, mem, vals, .inr ⟨r, reply, same⟩⟩).elim
    · intro q h s am args w wf typed live paid mem vals
      have cost := run.frugal trivial q h s am args w wf typed live paid mem vals
      exact ⟨fun v h' w' r ok => cost.1 v h' w' r (SourceFailure.renamed_ok.mp ok),
        fun v h' w' r x t z e ok => cost.2 v h' w' r x t z e (SourceFailure.renamed_ok.mp ok)⟩
  obtain ⟨_, ne, failed'⟩ := SourceFailure.renamed_atTime empty failed
  exact ne (small_fails_once art accepted request legal start bound run other small
    (SourceFailure.renamed_small empty small) failed failed')

/-- **If two source hosts fail for different reasons, the hosted instance is exhausted.** This needs no
bound on the memory and no small run. -/
theorem hosted_exhausts {other : Spec.ExternalOracle .bits32}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) inputSrc
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) art input init)
    (run : Followed mod (ClosureTables.ofModule art.artifact.symbolic) src tgt False)
    (run' : Followed mod (ClosureTables.ofModule art.artifact.symbolic) other tgt False)
    {n n' : Nat} {tr tr' : Array (Spec.Event .bits32)} {world world' : Nat} {why why' : DefinedFailure}
    (failed : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) n = .inl (.definedFail tr world why))
    (failed' : Spec.atTime mod (Spec.stickyRcPolicy .bits32) other
      (Spec.start mod entry input.args input.rt) n' = .inl (.definedFail tr' world' why'))
    (ne : why' ≠ why) {raw : RawTargetBehavior}
    (runs : instanceRunsIn (.lists calls) hostedServices tgt art.artifact art.exportSymbol init raw) :
    ∃ t w e, raw = .exhausted t w e := by
  rcases hosted_fails (calls := calls) art accepted request legal start tgt False with never | ⟨machine, initial, follow, ended⟩
  · exact (never src failed).elim
  obtain ⟨i, ⟨_, left⟩ | ⟨⟨_, _, _, stop⟩, _⟩⟩ := follow src run failed
  swap
  · exact ended stop runs
  obtain ⟨j, ⟨_, right⟩ | ⟨⟨_, _, _, stop⟩, _⟩⟩ := follow other run' failed'
  swap
  · exact ended stop runs
  have same := (stopped left (Nat.le_max_left i j)).symm.trans (stopped right (Nat.le_max_right i j))
  cases same
  exact (ne rfl).elim

end FirTalos.Linking.Headroom
