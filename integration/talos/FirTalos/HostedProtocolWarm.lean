module

public import Fir.Wasm.InstructionLaws
public import FirTalos.HostedProtocolLazy
import all FirTalos.HostedCacheStep

/-!
# Warm hits in the hosted export protocol

A requested constant with a populated cache slot returns through the public
guard. Only the slot number matters on this path, even when routing recognizes
an existing guard or the request appears several times. We use the layout of
the plain lowering and the cache image of the actual compiled artifact.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {m : Fir.Wasm.Module} {pre : AdaptedModule} {slot : Nat}

/-- The miss branch is skipped. Its evaluator need not be a fresh private row. -/
private def ReadsSlot (slot : Nat) (f : Wasm.Function) : Prop :=
  ∃ miss rest, f.body = .globalGet (2 * slot) :: .iff 0 0 [] miss ::
    .globalGet (2 * slot + 1) :: .ret :: rest

private theorem recognized_guard_reads {fn : Fir.Wasm.Function} {f : Wasm.Function}
    {kind : AbiKind} (recognized : hasGuard entry slot kind fn.body = true)
    (adapted : FirTalos.function m fn = .ok f) : ReadsSlot slot f := by
  have shape : ∃ miss, fn.body = [.globalGet (2 * slot) .uint32, .ifElse [] miss,
      .globalGet (2 * slot + 1) kind, .ret] := by
    unfold hasGuard at recognized
    split at recognized
    · rw [beq_iff_eq.mp recognized]
      exact ⟨_, rfl⟩
    · contradiction
  obtain ⟨miss, body⟩ := shape
  unfold FirTalos.function at adapted
  rw [body] at adapted
  cases h : instructions m fn [none] miss with
  | error _ => simp [instructions, instruction, h, bind, Except.bind, pure, Except.pure] at adapted
  | ok code =>
    simp only [instructions, instruction, h, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at adapted
    subst f
    exact ⟨code, functionTerminal m fn, rfl⟩

/-- If the plan did not replace the row, the guard test must have succeeded.
In either case the actual row reads the slot indexed by the initializer table. -/
private theorem requested_guard_reads {i : Nat}
    (request : entry ∈ entries) (before : Tables m pre.wasmModule)
    (available : Available m entries.toList)
    (init : m.initializers.findIdx? (· == entry) = some slot)
    (found : m.functions.findIdx? (·.name == entry) = some i) :
    ∃ f, (plan m entries).lookup pre.wasmModule i = some f ∧ ReadsSlot slot f := by
  have bound := (selected found).1
  have path := plan_path m entries bound
  generalize row : (plan m entries).row i = r at path
  rw [Plan.lookup, row]
  cases path with
  | original =>
    obtain ⟨kind, mark, results, call⟩ :=
      available entry (Array.mem_toList_iff.mpr request) slot i init found
    have recognized : hasGuard entry slot kind m.functions[i]!.body = true := by
      apply Bool.eq_true_of_not_eq_false
      intro h
      exact (plan_original_iff bound).mp row entry request
        ⟨slot, kind, mark, init, found, by rw [results]; rfl, call, h⟩
    obtain ⟨f, atRow, adapted⟩ := before.atIndex bound
    exact ⟨f, atRow, recognized_guard_reads recognized adapted⟩
  | @cached s privateName route _ _ _ =>
    have name := route.name_eq.symm.trans (beq_iff_eq.mp (selected found).2.1)
    have index := route.valid.slot
    rw [name, init] at index
    cases Option.some.inj index
    exact ⟨s.entry pre.wasmModule.imports.length, rfl, _, [], rfl⟩

/-- Recover the very same slot in the installed artifact and the protocol
from the legal warm input and the compilation equations. -/
private theorem warm_row
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (request : entry ∈ entries) (lowered : Fir.Wasm.lower mod.program = .ok m)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (slotted : entry ∈ instanceSlots art.artifact) :
    ∃ slot kind f, (cacheDeclarations art.artifact.symbolic)[slot]? = some (entry, kind) ∧
      (plan m entries).lookup pre.wasmModule art.exportSymbol.sourceIndex = some f ∧
      ReadsSlot slot f := by
  obtain ⟨n, r, reord⟩ := reordered_of_compile_eq art lowered
  obtain ⟨img, available⟩ := route_image reord.valid reord.routed
  obtain ⟨_, _, eq⟩ := eliminateDirectSelfCalls_module_eq reord.elim
  have names : (cacheDeclarations art.artifact.symbolic).map Prod.fst = m.initializers.toList := by
    rw [cacheDeclarationNames art.artifact, reord.output, eq, img.initializers]
  have mem : entry ∈ m.initializers := by
    change entry ∈ (cacheDeclarations art.artifact.symbolic).map Prod.fst at slotted
    rwa [names, Array.mem_toList_iff] at slotted
  obtain ⟨slot, atSlot⟩ := Option.isSome_iff_exists.mp (show
      (m.initializers.findIdx? (· == entry)).isSome = true from by
    rw [Array.findIdx?_isSome]
    exact Array.any_eq_true'.mpr ⟨_, mem, by simp⟩)
  obtain ⟨bound, name, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp atSlot
  have nameAt : ((cacheDeclarations art.artifact.symbolic).map Prod.fst)[slot]? = some entry := by
    rw [names, Array.getElem?_toList, Array.getElem?_eq_some_getElem _ _ bound, beq_iff_eq.mp name]
  rw [List.getElem?_map] at nameAt
  obtain ⟨⟨nm, kind⟩, decl, same⟩ := Option.map_eq_some_iff.mp nameAt
  change nm = entry at same
  subst nm
  obtain ⟨f, lookup, reads⟩ := requested_guard_reads request
    (Tables.of_layout reord.valid layout) available atSlot reord.found
  exact ⟨slot, kind, f, decl, lookup, reads⟩

open private cache_atomic_get from FirTalos.HostedCacheStep

/-- With the flag set, the guard reads the value without ever calling the
evaluator. The explicit return leaves the heap and the cache image untouched. -/
private theorem warm_stop (p : Plan) (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (init : TargetInit) {store : Wasm.Store Host} {f : Wasm.Function} {v : Wasm.Value}
    (reads : ReadsSlot slot f)
    (flag : store.globals.globals[2 * slot]? = some (.i32 1))
    (value : store.globals.globals[2 * slot + 1]? = some v) :
    atTime (protocolMachine p module env cache trap) (entryFrame store f init) 7 =
      .inl (readReturn cache store [v]) := by
  obtain ⟨miss, rest, body⟩ := reads
  let step := protocolMachine p module env cache trap
  let start := entryFrame store f init
  let locals := entryLocals f init
  let tail : Wasm.Program := .globalGet (2 * slot + 1) :: .ret :: rest
  have getFlag : atTime step start 1 = .inr
      ⟨store, .running {locals with values := [.i32 1]} (.iff 0 0 [] miss :: tail), []⟩ := by
    unfold start entryFrame
    rw [body, atTime_succ, atTime_zero]
    exact cache_atomic_get (isAtomic := hostedAtomic)
      (fun s : Wasm.Store Host => s.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) module env (locals := locals)
      (rest := .iff 0 0 [] miss :: tail) (frames := []) (n := 0) rfl flag
  have skip : atTime step start 3 = .inr ⟨store, .running locals tail, []⟩ := by
    rw [atTime_succ, atTime_succ, getFlag]
    rfl
  have getValue : atTime step start 4 = .inr
      ⟨store, .running {locals with values := [v]} (.ret :: rest), []⟩ := by
    rw [atTime_succ, skip]
    exact cache_atomic_get (isAtomic := hostedAtomic)
      (fun s : Wasm.Store Host => s.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) module env (locals := locals)
      (rest := .ret :: rest) (frames := []) (n := 3) rfl value
  change atTime step start 7 = _
  rw [atTime_succ, atTime_succ, atTime_succ, getValue]
  rfl

/-- A concrete stopping time determines every maximal run. -/
private theorem result_of_stop
    {step : Nat → StructuredWasmState Host → Sum HostedOutcome (StructuredWasmState Host)}
    {start : StructuredWasmState Host} {out terminal : HostedOutcome} {time : Nat}
    (run : TraceRuns step hostedTrace hostedWorld start out)
    (stop : atTime step start time = .inl terminal) : out = terminal := by
  cases run with
  | @finite n _ h =>
    exact Sum.inl.inj ((stopped h (Nat.le_max_left n time)).symm.trans
      (stopped stop (Nat.le_max_right n time)))
  | infinite path _ => rw [path.atTime_eq] at stop; contradiction

variable {reuse : FirTalos.Concrete.Hosting} {services : HostServices}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
  {input : SourceInput} {init : TargetInit} {v : Spec.Value .bits32}
  {decl : Spec.Decl} {evalTy : ImpureType}

/-- The observable result of a protocol hit is unique, including the caller's
addresses and the projection of all the other initialized slots. -/
theorem protocol_warm_result
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (request : entry ∈ entries) (accepted : Accepted mod entry)
    (lowered : Fir.Wasm.lower mod.program = .ok m) (valid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (legal : LegalInput mod entry ((hostedModelIn reuse services).slots art.artifact) src
      ((hostedModelIn reuse services).HeapRel art.artifact) HostedAbiMatches art.abi input)
    (start : RelatedStart ((hostedModelIn reuse services).HeapRel art.artifact) art input init)
    (hit : input.rt.globals.lookup entry = some v) :
    let store := initializeInstance art.artifact init (services.externals tgt)
    ∃ c, SpecValueRel start.2.choose c v ∧
      CacheView (instanceSlots art.artifact) start.2.choose input.rt.globals
        (readInstance art.artifact init store) ∧
      ∀ b, ProtocolBehaves reuse services tgt m entries pre art.exportSymbol init b →
        b = .terminates #[] input.rt.world
          ⟨⟨{mem := init.state.mem, caches := readInstance art.artifact init store}, c⟩,
            init.hostAddrs⟩ := by
  have slotted := legal.entrySlot.resolve_left (by rw [hit]; simp)
  obtain ⟨i, kind, f, atSlot, lookup, reads⟩ :=
    warm_row art request lowered layout slotted
  obtain ⟨_, _, reord⟩ := reordered_of_compile_eq art lowered
  obtain ⟨_, restored, projected, _⟩ :=
    reordered_tables_and_start reord layout init (services.externals tgt)
  obtain ⟨_, image⟩ := compiledCacheStart (input := input) (init := init)
    art accepted legal.caches start.2.choose_spec.1.caches (services.externals tgt)
  obtain ⟨c, related, published⟩ := image.slot_hit atSlot hit
  obtain ⟨hosts, resolved⟩ := resolveHostsIn_of_lowerProgram reuse
    (Spec.checkModule_sound accepted.start.1).typed lowered valid
  have stop := warm_stop (plan m entries) pre.wasmModule hosts.env
    (readInstance art.artifact init) (services.trap tgt) init reads published.flag published.value
  refine ⟨c, related, image.view, ?_⟩
  rintro b ⟨raw, run, rfl⟩
  simp only [protocolInstanceFromIn, ← restored, ← projected, published.healthy,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, protocolRawFromIn, resolved, lookup] at run
  obtain ⟨out, trace, rfl⟩ := run
  rw [result_of_stop trace stop]
  simp [readReturn, returnedLane_physical, filterMapEvents, keepHost, start.1,
    initializeInstance_heap art.artifact, initializeInstance_trace art.artifact,
    initializeInstance_world art.artifact]

/-- A hit uses no external calls. Prove ownership with a refusing oracle,
then use the very same two source steps with the supplied oracle. -/
private theorem warm_source
    (accepted : Accepted mod entry) (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[]) (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (args : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (empty : input.rt.trace = #[]) (hit : input.rt.globals.lookup entry = some v) :
    Spec.Owned mod ⟨.ret v, [], input.rt⟩ [] Spec.noSlots input.base ∧
    SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input
      (.terminates #[] input.rt.world ⟨input.rt, v, .owned, input.base⟩) := by
  let deny : Spec.ExternalOracle .bits32 := fun _ _ _ => .refuse "unexpected call"
  have admissible : Spec.ExternalOracle.Admissible mod deny := by
    constructor
    · intro _ _ _ _ _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ _ _ _; rfl
  have two (oracle : Spec.ExternalOracle .bits32) :=
    source_closedLazy_hit_atTwo (oracle := oracle) accepted found nullary args declTy lazy hit
  have own := owned_return_of_accepted_any accepted args initial admissible (two deny)
  refine ⟨own, ?_⟩
  have trace : publicObservedTrace mod input.rt.trace = #[] := by
    simp [publicObservedTrace, empty, Spec.publicTrace]
  simpa [trace] using source_of_owned_return empty (two src) own

/-- Warm starts discharge both obligations without any headroom or oracle
hypothesis. The source takes two steps and the target stops at step seven. -/
theorem protocol_warm_refines
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (cut : Array Observed → Nat → ExhaustionWitness → Prop)
    (request : entry ∈ entries) (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[]) (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (lowered : Fir.Wasm.lower mod.program = .ok m) (valid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (legal : LegalInput mod entry ((hostedModelIn reuse services).slots art.artifact) src
      ((hostedModelIn reuse services).HeapRel art.artifact) HostedAbiMatches art.abi input)
    (start : RelatedStart ((hostedModelIn reuse services).HeapRel art.artifact) art input init)
    (hit : input.rt.globals.lookup entry = some v) :
    (∀ b, ProtocolBehaves reuse services tgt m entries pre art.exportSymbol init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse services).HeapRel art.artifact))
          cut b s) ∧
    (∀ tr w ev, ¬ ProtocolBehaves reuse services tgt m entries pre art.exportSymbol init
      (.exhausted tr w ev)) := by
  obtain ⟨c, related, view, terminal⟩ := protocol_warm_result (tgt := tgt)
    art request accepted lowered valid layout legal start hit
  constructor
  · intro b run
    obtain ⟨own, source⟩ := warm_source (src := src) accepted found nullary declTy lazy
      legal.args legal.owned legal.trace hit
    rw [terminal b run]
    have state := start.2.choose_spec.1
    refine ⟨_, source, ⟨rfl, fun _ _ _ => rfl⟩, rfl, ?_⟩
    exact CacheView.result view state.host (fun _ _ _ h => h) state.heap legal.caches own related
  · intro tr w ev run
    cases terminal _ run

/-- For the requested exports in `Contract.Correct`, it suffices to
continue the cold evaluator and bound its resource use. Merely looking up a
symbol does not request routing, hence the explicit export membership. -/
theorem compiled_meetsContract_of_closedLazy_cold {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (cut : TargetInit → Array Observed → Nat → ExhaustionWitness → Prop)
    (request : entry ∈ entries) (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (hNotVoid : evalTy ≠ .void)
    (coldSimulation : ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule)
      (input : SourceInput) (init : TargetInit) (am0 : AddrMap),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre →
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      input.rt.globals.lookup entry = none →
      ProtocolColdMissReached reuse mod entries entry decl body evalTy art m pre
        hostedServices src tgt input init am0 →
      ∀ b, ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse hostedServices).HeapRel art.artifact))
          (cut init) b s)
    (coldFits : ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule)
      (input : SourceInput) (init : TargetInit) (am0 : AddrMap)
      (frugalOracle : Spec.ExternalOracle .bits32),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre →
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      (hostedModelIn reuse hostedServices).FitsHeadroom art.artifact src tgt mod entry input init →
      input.rt.globals.lookup entry = none →
      ProtocolColdMissReached reuse mod entries entry decl body evalTy art m pre
        hostedServices frugalOracle tgt input init am0 →
      ∀ tr w ev, ¬ ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init
        (.exhausted tr w ev))
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  refine compiled_meetsContract_of_closedLazy_protocol art src tgt cut accepted found nullary
    declTy lazy declCode hNotVoid coldSimulation ?_ coldFits ?_
  · intro m pre input init v lowered valid layout legal start hit
    exact (protocol_warm_refines (tgt := tgt) art (cut init) request accepted found nullary
      declTy lazy lowered valid layout legal start hit).1
  · intro m pre input init v lowered valid layout legal start _ hit
    exact (protocol_warm_refines (tgt := tgt) art (cut init) request accepted found nullary
      declTy lazy lowered valid layout legal start hit).2

end FirTalos.HostedSteps
