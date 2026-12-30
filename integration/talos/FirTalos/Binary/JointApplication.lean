import FirTalos.Binary.JointGuard
import FirTalos.Binary.JointPlacement
import FirTalos.Binary.JointReleased
import FirTalos.HostedClosureIdle

/-!
# The joint contract with closure operations

`jointContract_all` is the joint contract for every table `E` of helpers and every entry `K` of closure operations. It
has one premise that `jointContract` does not have, `AllClosures K`: `K` covers every closure operation. Operations
outside `K` must be called with no application in progress, and this holds for all operations except the closure
operations. `jointContract_closures` is the case where `K` covers `ClosureCall`.

The comparison has two steps. `idle_at_call` says that the hosted run with the guard `strictIn (TablesFit program)`
calls an ordinary import only with no application in progress (`idleRun_of_start`). `JointGuard` makes a run
with the guard `strict` of it, and `idleEnv` refuses nothing on that run. `JointOperations` are the operations of
that machine.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentAllocator FirTalos.Resident.Reuse
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryPureBridge
open FirTalos.Binary.HelperStays (FloorLinked ClosureOps)
open Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.HostedValidate
open Headroom
open private initializeCacheSlots initializeCacheSlot from FirTalos.HostedCacheState
open private rows_of_decoded from FirTalos.Binary.HostedStoreRuns
open private reportDescriptor_translated_eq from FirTalos.Binary.HostedStoreStart
open private service_unused from FirTalos.Binary.HostedInstanceRuns

variable {prims : Primitives} {host : Spec.Module → TargetOracle}

/-! ## 1. The hosted run is idle -/

/-- `K` covers every closure operation. -/
def AllClosures (K : ClosureEntry host) : Prop := ∀ op, ClosureOps op → K.covers (.runtime op)

theorem closureOps_renamed {r : Name → Name} {op : RuntimeOp} (own : ClosureOps op) : ClosureOps (Renaming.renOp r op) := by
  rcases own with proj | hit
  · cases op <;> first | cases proj | exact .inl proj
  · cases op <;> first | exact .inr rfl | cases hit

/-- An import that `K` does not cover is not a closure operation. -/
theorem ordinary_key {K : ClosureEntry host} (every : AllClosures K) {source : FwModule} {row : Fir.Wasm.Import}
    (other : ¬ K.covers (targetOf source row)) {op : RuntimeOp} (key : row.key = .runtime op) : ¬ ClosureOps op := by
  intro own
  refine other ?_
  have at_ : targetOf source row = .runtime (Renaming.renOp (reference source) op) := by simp only [targetOf, key]
  rw [at_]
  exact every _ (closureOps_renamed own)

private theorem cacheSlots_remaining (store : Store Host) (declarations : List (Name × AbiKind))
    (caches : List (Name × ConcreteValue)) (index : Nat) :
    (initializeCacheSlots store declarations caches index).host.closureRemaining = store.host.closureRemaining := by
  induction declarations generalizing store index with
  | nil => simp [initializeCacheSlots]
  | cons head rest ih =>
    obtain ⟨name, kind⟩ := head
    unfold initializeCacheSlots
    split
    · rfl
    · split
      · exact ih ..
      · refine (ih ..).trans ?_
        unfold initializeCacheSlot
        dsimp only
        repeat' split
        all_goals rfl

/-- A fresh instance has no application in progress. -/
theorem initializeInstance_remaining (hosted : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance hosted init externals).host.closureRemaining = 0 :=
  cacheSlots_remaining ..

section
variable {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}

/-- The guard of the hosted run. A test of a closure needs descriptors that fit the functions of the program. -/
noncomputable abbrev fitGuard (mod : Spec.Module) : CallGuard := .strictIn (ClosureShapes.TablesFit mod.program)

/-- **The use of `idle_at_call`.** The run from any start makes ordinary calls only with no application in progress,
whatever the fallback is. -/
theorem idleRun_of_start {K : ClosureEntry host} (every : AllClosures K)
    {art : BinaryArtifact} (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (same : h.artifact.symbolic.imports = art.source.imports)
    (checked : Spec.checkModule .bits32 mod = true) {init : TargetInit} {hosts : FirTalos.Concrete.ResolvedHosts}
    {f : Wasm.Function} (resolved : resolveHostsIn (.lists (fitGuard mod)) h.artifact.symbolic = .ok hosts)
    (row : h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some f)
    (cache : CacheProjection) (fallback : Nat → Store Host → HostedOutcome) :
    IdleRun h.artifact.adapted.wasmModule hosts.env (Ordinary K art h.artifact) cache fallback
      (entryFrame (initializeInstance h.artifact init (hostedServices.externals tgt)) f init) := by
  intro i x at_ ls l rest imp control imported own
  have count := adapt_preserves_import_count h.artifact.adaptedFromSource
  have lt : l < h.artifact.symbolic.imports.size := count ▸ (List.getElem?_eq_some_iff.mp imported).1
  have there := Array.getElem?_eq_getElem lt
  refine ClosureShapes.idle_at_call h (Spec.checkModule_sound checked).typed.names resolved row at_ control there
    fun key kind => ordinary_key every (own _ there) key (.inl ?_)
  refine FirTalos.Binary.HelperStays.isClosureProj_iff.mpr ⟨_, _, _, _, _, rfl, ?_⟩
  rename_i k
  cases k <;> first | rfl | exact absurd rfl kind.1 | exact absurd rfl kind.2

end

/-! ## 2. The two comparisons -/

section
variable {K : ClosureEntry host} {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
  {hosted : HostedArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {dsc : ResidentPanicReport.Descriptor}
  {c : Linker.Code} {ρ : Nat → Nat} {before : FwModule} {blocks : ReleasedBlockIndex} {heap : Spec.Heap .bits32}
  {am : AddrMap} {tgt : TargetOracle} {init : TargetInit} {hosts : FirTalos.Concrete.ResolvedHosts}
  {k : Nat} {f : Wasm.Function} {out : RawTargetBehavior} {tight : CallGuard}
  {hosts' : FirTalos.Concrete.ResolvedHosts}

/-- The related start, with the state of the application. -/
private theorem start_related
    (compiled : compileBinaryArtifact program entries = .ok art) (d : Decoded art.linked art.bytes rows decoded)
    (linked : FloorLinked (prepare art.source) art.linked dsc c ρ)
    (same : hosted.symbolic.initializers = art.source.initializers) (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept art hosted) (related : BinaryBlocks art blocks heap init.state.mem am)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init)
      (hostedServices.externals tgt)).host.failure? = none)
    {Known : Nat → Nat × Nat → Prop}
    (fits : ∀ g, Linker.HeapStart art.linked g → ∃ cells,
      AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g (some cells) ∧ Known g cells) :
    let n := translated art.linked rows
    let T := Linker.table before art.linked c ρ
    let initial := initializeInstance hosted (binaryHostedInit art rows blocks init) (hostedServices.externals tgt)
    ∃ g cells, Linker.HeapStart art.linked g ∧ Known g cells ∧
      Sized (HostedStoreRel n T (linkedReportFinish art.linked) g init.world (closureDispatch hosted.symbolic)
        (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt)))
        (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length
        (art.linked.cacheGlobalKinds.size + art.linked.globals.size) initial
        (binaryInitialStore n (binarySlots art) init) ∧
      JointAppState K art.linked T g (some cells) initial (binaryInitialStore n (binarySlots art) init) := by
  intro n T initial
  obtain ⟨distinct, sep⟩ := compiled_hosted_apart compiled d linked same bare before
  have places := compiled_hostedPlaces (hosted := hosted) compiled linked before same
  obtain ⟨g, startG, rel⟩ := compiled_hostedStoreRel_warm (hosted := hosted) (input := binaryHostedInit art rows blocks init)
    (externals := hostedServices.externals tgt) (observe := hostedServices.observe tgt) (T := T) (init := init)
    (slots := binarySlots art) compiled d related rfl rfl rfl ready places
    (compiled_hosted_globals compiled d linked same bare constants before) distinct sep
  obtain ⟨cells, fit, known⟩ := fits g startG
  have length := warm_globals_length same bare
  refine ⟨g, cells, startG, known, ⟨rel, initializeInstance_globals_length ready,
    compiled_start_globals_length compiled d related _⟩, ?_⟩
  exact JointAppState.start (T := T) fit d (startG.frontierSetter compiled d) startG.data related places
    (initializeInstance_remaining ..) ((initializeInstance_globals_length ready).trans length)
    (by rw [List.length_map, ← length]; exact hosted_slots_range hosted)

/-- The descriptor of the panic reports lies between the base of the heap and its start. -/
private theorem report_bounds (d : Decoded art.linked art.bytes rows decoded) :
    let n := translated art.linked rows
    heapBase ≤ (reportDescriptor n).start ∧ (reportDescriptor n).finish ≤ linkedReportFinish art.linked := by
  intro n
  have desc : reportDescriptor decoded = reportDescriptor n := (binary_transport_step d).2.1
  constructor
  · rw [← desc, (reportDescriptor_eq_linked d).1]
    exact linkedReportStart_ge_heapBase _
  · rw [← desc, (reportDescriptor_eq_linked d).2]

/-- **A safe hosted run and the run of the binary agree**, also during an application. This is
`pinned_hostedInstance_binaryRuns_warm` with the state of the application. -/
theorem application_binaryRuns {entry : Name} {sym : HostedExport} {exp : Nat} {binaryAbi : HostedAbi}
    {raw : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art) (d : Decoded art.linked art.bytes rows decoded)
    (link : InstanceLinkAt before art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (layout : Linker.Layout before art.linked c ρ) (linked : FloorLinked (prepare art.source) art.linked dsc c ρ)
    (same : hosted.symbolic.initializers = art.source.initializers) (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept art hosted) (related : BinaryBlocks art blocks heap init.state.mem am)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (tighter : Tighter tight .strict) (guarded : resolveHostsIn (.lists tight) hosted.symbolic = .ok hosts')
    (args : init.args.size = sym.symbolicFunction.params.size)
    (operations : ∀ g, Linker.HeapStart art.linked g → ∃ cells,
      AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g (some cells) ∧
      JointOperations K before art hosted c ρ rows hosts tgt init (binarySlots art) g (some cells))
    (idle : ∀ {f}, hosted.adapted.wasmModule.funcs[sym.sourceIndex]? = some f → ∀ fallback,
      IdleRun hosted.adapted.wasmModule hosts'.env (Ordinary K art hosted)
        (readInstance hosted (binaryHostedInit art rows blocks init)) fallback
        (entryFrame (initializeInstance hosted (binaryHostedInit art rows blocks init) (hostedServices.externals tgt)) f
          (binaryHostedInit art rows blocks init)))
    (run : instanceRunsIn (.lists tight) hostedServices tgt hosted sym (binaryHostedInit art rows blocks init) raw)
    (safe : raw.isSafe) (noFail : ∀ tr w err, raw ≠ .definedFail tr w err) (exec : binaryRuns tgt art exp init out) :
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out
      (atWorld init.world raw) := by
  let n := translated art.linked rows
  let T := Linker.table before art.linked c ρ
  let start := linkedReportFinish art.linked
  let input := binaryHostedInit art rows blocks init
  let initial := initializeInstance hosted input (hostedServices.externals tgt)
  let slots := binarySlots art
  have requested := Binary.CompiledAbi.requested_of_resolved (compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩) binary
  obtain ⟨kept, target, localFn, offset, f, row, params, _⟩ :=
    requested_instance (code := c) (ρ := ρ) compiled d requested link binary
  unfold instanceRunsIn at run
  dsimp only at run
  have ready : initial.host.failure? = none := by
    cases failed : initial.host.failure? with
    | none => rfl
    | some failure =>
      rw [show (initializeInstance hosted input (hostedServices.externals tgt)).host.failure? = some failure from failed] at run
      simp only [Option.isSome_some, ↓reduceIte] at run
      rw [run] at safe
      exact safe.elim
  rw [show (initializeInstance hosted input (hostedServices.externals tgt)).host.failure? = none from ready] at run
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, rawAtIn, guarded, row] at run
  obtain ⟨result, trace, rfl⟩ := run
  have clean : result.isSafe := by cases result <;> trivial
  have replay := run_without_fallback (fallback' := fun _ a => .goesWrong a.host.runtime.trace)
    trace (service_unused (tgt := tgt) safe noFail)
  have count : init.args.size = f.numParams := args.trans params.symm
  have realRow := offset.symm ▸ row
  obtain ⟨g, cells, startG, known, sized, state⟩ := start_related (K := K) (before := before) (tgt := tgt) (init := init)
    compiled d linked same bare constants related ready operations
  have rel := sized.rel
  have fits : start ≤ UInt32.size := rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits)
  obtain ⟨first, last⟩ := report_bounds d
  have places := compiled_hostedPlaces (hosted := hosted) compiled linked before same
  have joined := Linker.linked_of_layout layout link.rows (rows_of_decoded d) known.1
    (fun i v alive r at_ => hostedStoreRel_globalGet i v alive r.1.1.rel at_)
    (fun i v _ alive r at_ =>
      ⟨⟨⟨hostedStoreRel_globalSet i v alive r.1.1.rel at_, (List.length_set ..).trans r.1.1.size,
        (List.length_set ..).trans r.1.1.size'⟩, r.1.2⟩,
        r.2.globalSet v alive (List.getElem?_eq_some_iff.mp at_).1⟩)
  have cuts : binaryValidCut tgt art exp init = moduleValidCut n slots exp init := by
    funext tr world ev
    apply propext
    unfold binaryValidCut moduleValidCut
    rw [d.parsed]
    exact moduleRuns_eq_translated d _ exp init _
  rw [cuts]
  apply afterEntryCall_refines
  subst target
  have refuses := resolved_refuses tighter guarded resolved
  have outer := hostedCall_runs_adapted (hosted := hosted) (a := initial) (init := init) guarded localFn realRow count
    unsafeTrapFallback_goesWrong replay clean
  have unused : Unrefused _ _ _ _ _ := .of_run outer fun k a eq =>
    unsafeTrapFallback_goesWrong k a (by
      have safe := afterEntryCall_safe clean
      rwa [eq] at safe)
  exact hosted_runs_idle joined resolved
    (fun r => hostedStoreRel_observerView r.1.1.rel fun _ => returnedCaches_readInstance
      (hosted := hosted) (slots := slots) (input := input) r.1.1.rel places (r.1.1.size ▸ hosted_slots_range hosted))
    (FrontierExport.compiled compiled d startG) last unsafeTrapFallback_goesWrong (translated_emitted d)
    (hostedCall_related localFn kept ⟨⟨sized, initializeInstance_externals hosted input _⟩, state⟩ init)
    (supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init) (art := hosted) resolved localFn
      realRow (by simp [binaryEntryArgs, count]))
    ((IdleRun.outer (init := init) localFn realRow count (idle row _)).guard refuses unused)
    (runs_guard refuses unused outer)
    (afterEntryCall_safe clean) ((binaryRuns_eq_translated d tgt _ init out).mp exec)

/-- **The binary does not run out of memory if the hosted run stays in its bound**, also during an application. This is
`compiled_pinned_binary_excludes_warm_kept` with the state of the application. -/
theorem application_excludes
    (compiled : compileBinaryArtifact program entries = .ok art) (d : Decoded art.linked art.bytes rows decoded)
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked c ρ) (linked : FloorLinked (prepare art.source) art.linked dsc c ρ)
    (same : hosted.symbolic.initializers = art.source.initializers) (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept art hosted) (related : BinaryBlocks art blocks heap init.state.mem am)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (tighter : Tighter tight .strict) (guarded : resolveHostsIn (.lists tight) hosted.symbolic = .ok hosts')
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (operations : ∀ g, Linker.HeapStart art.linked g → ∃ cells,
      AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g (some cells) ∧
      JointOperations K before art hosted c ρ rows hosts tgt init (binarySlots art) g (some cells))
    (kept : (Linker.table before art.linked c ρ).kept k) :
    let input := binaryHostedInit art rows blocks init
    let initial := initializeInstance hosted input (hostedServices.externals tgt)
    initial.host.failure? = none →
    IdleRun hosted.adapted.wasmModule hosts'.env (Ordinary K art hosted) (readInstance hosted input)
      (hostedServices.trap tgt) (entryFrame initial f input) →
    (∀ i, Bounded (atTime (returnMachine (readInstance hosted input) (hostedServices.trap tgt)
      hosted.adapted.wasmModule hosts'.env) (hostedCall k initial init) i)) →
    binaryRuns tgt art ((Linker.table before art.linked c ρ).func k) init out → ∀ tr w ev, out ≠ .exhausted tr w ev := by
  intro input initial ready idle bound run
  let n := translated art.linked rows
  let T := Linker.table before art.linked c ρ
  let start := linkedReportFinish art.linked
  let slots := binarySlots art
  obtain ⟨g, cells, startG, known, sized, state⟩ := start_related (K := K) (before := before) (tgt := tgt) (init := init)
    compiled d linked same bare constants related ready operations
  have rel := sized.rel
  obtain ⟨_, setter, base⟩ := Linker.compiled_frontierSetter compiled d
  obtain ⟨used, flag⟩ := binaryInitialStore_reportHeader (init := init) d setter base.data base.memory related
  have room := roomStore_of_hostedStoreRel rel
    (binaryInitialStore_roomCap (init := init) d setter base.data base.memory related) used flag
  obtain ⟨first, last⟩ := report_bounds d
  have header : reportHeaderBytes ≤ (reportDescriptor n).byteLength := by
    rw [(reportDescriptor_translated_eq d base.data).2.1]
    decide
  have joined := Linker.linked_of_layout layout beforeRows (rows_of_decoded d) known.2
    (fun i v alive r at_ => roomGlobalGet i v alive r.1.1.rel at_)
    (fun i v _ alive r at_ =>
      ⟨⟨⟨roomGlobalSet i v alive r.1.1.rel at_, (List.length_set ..).trans r.1.1.size,
        (List.length_set ..).trans r.1.1.size'⟩, r.1.2⟩,
        r.2.globalSet v alive (List.getElem?_eq_some_iff.mp at_).1⟩)
  have refuses := resolved_refuses tighter guarded resolved
  have unused := Unrefused.of_bounded bound
  refine bounded_no_exhaust_idle (hosted := hosted) (tgt := tgt) (cache := readInstance hosted input)
    (o := observer n slots init) resolved joined (translated_emitted d)
    (hostedCall_related localFn kept
      ⟨⟨⟨room, sized.size, sized.size'⟩, initializeInstance_externals hosted input _⟩, state⟩ init)
    (Observer.start_fits _ _ _) ?_ ?_
    (supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init) (art := hosted) resolved localFn
      row (by simp [binaryEntryArgs, args]))
    (fun i => atTime_guard refuses unused i ▸ bound i)
    ((IdleRun.outer (init := init) localFn row args idle).guard refuses unused) ((binaryRuns_eq_translated d tgt _ init out).mp run)
  · intro a b r
    have clear : readPanicReports b.mem (reportDescriptor n) = .ok (#[], false) := roomReportOpen r.1.1.rel header last
    simp [observer, clear]
  · intro a b vs tr w ev r
    exact roomReturned_ne_exhausted_slots r.1.1.rel header last vs tr w ev

end

/-! ## 3. The contract -/

/-- The host of the table, which declines every other name. -/
noncomputable def HelperEntry.closedHost (E : HelperEntry prims host) : Spec.Module → TargetOracle := fun m =>
  SourceFailure.restrictTarget (E.scope m) (host m)

/-- The table over that host. The binary is the same, and so is each covered call. -/
noncomputable def HelperEntry.closed (E : HelperEntry prims host) (declared : ∀ {m t}, E.covers m t → ∃ n, t = .declaration n) :
    HelperEntry prims E.closedHost :=
  E.move declared fun _ _ c _ => by simp only [closedHost, SourceFailure.restrictTarget, HelperEntry.scope, c, ↓reduceIte]

/-- **The joint contract for every table.** -/
theorem jointScoped_all (E : HelperEntry prims host) (K : ClosureEntry host)
    (every : AllClosures K) : JointScoped prims host E K := by
  intro mod entries entry src artifact accepted priv from_ shut calls imports unchanged
  by_cases bare : ∀ row ∈ artifact.artifact.source.imports, ¬ K.covers (targetOf artifact.artifact.source row)
  · exact jointScoped_bare E K artifact accepted priv from_ shut calls imports unchanged bare
  have used : ∃ row ∈ artifact.artifact.source.imports, K.covers (targetOf artifact.artifact.source row) := by
    simpa only [not_forall, not_not, exists_prop] using bare
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := artifacts_of_checked_binary compiled (accepted_start accepted).1 entry request
  obtain ⟨R, c, ρ, dsc, parts, layout, linked, placed⟩ := jointPlaced E K artifact h accepted priv calls imports unchanged
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  let tables := ClosureTables.ofModule h.artifact.symbolic
  let tgt := typedTarget mod tables (host mod)
  have oracle : OracleRel mod (MemRel true tables) src tgt := E.served.oracleRel E.quiet shut prog from_
  have operations {hosts rows decoded} (resolved : resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts)
      (d : Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded) (init : TargetInit) (g : Nat)
      (heap : Linker.HeapStart artifact.artifact.linked g) :
      ∃ cells, AppCells K artifact.artifact.linked (translated artifact.artifact.linked rows) ρ
          artifact.artifact.source.cacheGlobalCount g (some cells) ∧
        JointOperations K R artifact.artifact h.artifact c ρ rows hosts tgt init (binarySlots artifact.artifact) g
          (some cells) := by
    obtain ⟨cells, there, fit, all⟩ := placed hosts resolved rows decoded d g heap
    cases cells with
    | none => exact absurd (there.mpr used) (by simp)
    | some cells => exact ⟨cells, fit, all init⟩
  have checked := (accepted_start accepted).1
  have hosted : MeetsContract (hostedModelIn (.lists (fitGuard mod)) hostedServices) h src tgt :=
    compiled_meetsContract_hosted h src tgt accepted (closuresReady_of_compile h) request from_.admissible oracle
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  obtain ⟨hosts', guarded⟩ := resolveHosts_reuse (reuse := .lists (fitGuard mod)) resolve
  refine ⟨?_, ?_, binaryModel_validCutIsReal artifact src (host mod)⟩
  · refine binaryArtifactRefines_mixed_of_transfer (calls := fitGuard mod) (tgt := tgt) artifact h accepted parts ?_
      (fun _ _ _ legal start _ runs _ behavior =>
        transferable_of_table E.served E.quiet shut artifact h prog request from_ calls.calls.listed legal start runs behavior)
      hosted.1
    intro rows decoded d input init legal _ blocks start args raw out run safe noFail exec
    have state := start
    obtain ⟨_, _, state, _⟩ := state
    exact application_binaryRuns compiled d parts.link artifact.exported layout linked parts.same parts.bare
      parts.constants state.heap resolved (strictIn_tighter _) guarded args (operations resolved d init)
      (fun row => idleRun_of_start every h parts.imports checked guarded row _) run safe noFail exec
  · rintro input init legal start ⟨base, small⟩ trace world why
    have noFail := jointNoFailure E artifact accepted priv from_ shut calls legal start base small
    obtain ⟨related, frugal⟩ := E.served.laws (tables := tables) E.quiet shut prog from_
    refine start_excludes_of_bounded (calls := fitGuard mod) (host mod) artifact h accepted request parts
      (supported_external compiled accepted)
      from_.admissible (typedTarget_related related) (typedTarget_frugal frugal)
      (externals_cursorGrow (Ext := FirTalos.Binary.ExternalSlots.ExternalDecl mod) (tgt := tgt)
        fun ok => E.served.cursorGrow shut prog ok) legal start base small noFail ?_
    intro _ rows decoded blocks f out guarded d start _ _ ready localFn row realRow args bound run
    have state := start
    obtain ⟨_, _, state, _⟩ := state
    obtain ⟨kept, target, _⟩ := requested_instance (code := c) (ρ := ρ) compiled d request parts.link artifact.exported
    exact application_excludes compiled d parts.link.rows layout linked parts.same parts.bare parts.constants state.heap
      resolved (strictIn_tighter _) guarded localFn realRow args (operations resolved d init) kept ready
      (idleRun_of_start every h parts.imports checked guarded row _ _) bound
      (target.symm ▸ run)

/-- **The joint contract for every table of helpers together with all closure operations.** A program may declare
externals that the table lacks, as long as no run can enter them: `contract_agree` replaces the source host by one that
declines them. -/
theorem jointContract_closures (E : HelperEntry prims host) (declared : ∀ {m t}, E.covers m t → ∃ n, t = .declaration n)
    (K : ClosureEntry E.closedHost) (all : K.covers = ClosureCall) :
    JointContract prims E.scope fun m t => E.covers m t ∨ K.covers t := by
  intro mod entries entry src tgt artifact accepted priv admissible agrees calls imports unchanged
  rw [← SourceFailure.contract_agree calls.calls (accepted_start accepted).2 (SourceFailure.restrict_agrees src) artifact tgt]
  refine jointScoped_all (E.closed declared) K (fun op own => all ▸ ⟨op, rfl, own⟩) artifact accepted priv
    ⟨SourceFailure.restrict_admissible admissible, fun q h w wf io sel => ?_, fun q h w no => ?_⟩ (fun n args s w no => ?_) calls imports unchanged
  · have sel : E.scope mod q.name := sel
    simp only [SourceFailure.restrict, sel, ↓reduceIte]
    exact agrees q h w wf io
  · have no : ¬ E.scope mod q.name := no
    simp only [SourceFailure.restrict, no, ↓reduceIte]
  · have no : ¬ E.scope mod n := no
    simp only [HelperEntry.closedHost, SourceFailure.restrictTarget, no, ↓reduceIte]

end FirTalos.Linking.Joint
