import FirTalos.Binary.JointReportFault
import FirTalos.Binary.JointPlacement
import FirTalos.Binary.JointReleased
import FirTalos.HostedClosureIdle

/-!
# The joint contract with closure operations

`jointScoped_all` is the joint contract for every table `E` of helpers and every entry `K` of closure operations. It
has one premise that `jointContract` does not have, `AllClosures K`: `K` covers every closure operation. Operations
outside `K` must be called with no application in progress, and this holds for all operations except the closure
operations. `jointContract_closures` is the case where `K` covers `ClosureCall`.

The same proof handles programs with and without application cells. With no cells the idle guard is empty.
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
open private initializeCacheSlot from FirTalos.HostedCacheState
open FirTalos.HostedSteps (initializeCacheSlots)
open private rows_of_decoded from FirTalos.Binary.HostedStoreRuns
open private reportDescriptor_translated_eq from FirTalos.Binary.HostedStoreStart

variable {prims : Primitives} {host : TableHost}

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

/-- With no application cells the linker uses the ordinary environment.
A guard with an empty set of guarded calls gives exactly that environment. -/
private theorem appEnv_guard {ordinary : Nat → Prop} {env : HostEnv Host}
    {cells : Option (Nat × Nat)} :
    appEnv ordinary env cells = idleEnv (fun i => cells.isSome = true ∧ ordinary i) env := by
  cases cells with
  | none =>
    cases env
    simp [appEnv, idleEnv]
    apply List.ext_getElem?
    intro i
    simp [List.getElem?_mapIdx]
  | some _ => simp [appEnv]

/-- Masking the idle check preserves every run already idle on ordinary calls. -/
private theorem idle_with_cells {ordinary : Nat → Prop} {env : HostEnv Host}
    {m : Wasm.Module} {cache : CacheProjection} {fallback : Nat → Store Host → HostedOutcome}
    {a : StructuredWasmState Host} (cells : Option (Nat × Nat))
    (idle : IdleRun m env ordinary cache fallback a) :
    IdleRun m env (fun i => cells.isSome = true ∧ ordinary i) cache fallback a :=
  fun i x at_ _ _ _ _ ctrl imp own => idle i x at_ ctrl imp own.2

/-- The related start, with the state of the application. -/
private theorem start_related
    (compiled : compileBinaryArtifact program entries = .ok art) (d : Decoded art.linked art.bytes rows decoded)
    (linked : FloorLinked (prepare art.source) art.linked dsc c ρ)
    (same : hosted.symbolic.initializers = art.source.initializers) (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept art hosted) (related : BinaryBlocks art blocks heap init.state.mem am)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init)
      (hostedServices.externals tgt)).host.failure? = none)
    {Known : Nat → Option (Nat × Nat) → Prop}
    (fits : ∀ g, Linker.HeapStart art.linked g → ∃ cells,
      AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g cells ∧ Known g cells) :
    let n := translated art.linked rows
    let T := Linker.table before art.linked c ρ
    let initial := initializeInstance hosted (binaryHostedInit art rows blocks init) (hostedServices.externals tgt)
    ∃ g cells, Linker.HeapStart art.linked g ∧ Known g cells ∧
      Sized (HostedStoreRel n T (linkedReportFinish art.linked) g init.world (closureDispatch hosted.symbolic)
        (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt)))
        (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length
        (art.linked.cacheGlobalKinds.size + art.linked.globals.size) initial
        (binaryInitialStore n (binarySlots art) init) ∧
      JointAppState K art.linked T g cells initial (binaryInitialStore n (binarySlots art) init) := by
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

/-- The observing operations give the linking relation, with the same
global access and closure-state proofs for every host guard. -/
theorem linked_observing {g world0 count count' : Nat} {cells : Option (Nat × Nat)}
    {env : HostEnv Host} {V : Type} {view : Store Unit → V} {full : Store Unit → Prop}
    (d : Decoded art.linked art.bytes rows decoded)
    (layout : Linker.Layout before art.linked c ρ)
    (source : Linker.Rows before hosted.adapted.wasmModule) :
    let n := translated art.linked rows
    let T := Linker.table before art.linked c ρ
    let R := Sized (HostedStoreRel n T (linkedReportFinish art.linked) g world0
      hosted.symbolic.closureDispatch hosted.symbolic.closureDescriptors
      (ReportImage n (hostedServices.observe tgt))) count count'
    OperationsAt K before art hosted c ρ rows g cells env tgt R view full HostedExhausted →
    Linked T hosted.adapted.wasmModule n
      (idleEnv (fun i => cells.isSome = true ∧ Ordinary K art hosted i) env)
      (fun a b => Pinned (hostedServices.externals tgt) R a b ∧ JointAppState K art.linked T g cells a b)
      view full HostedExhausted := by
  intro n T R operations
  have joined := Linker.linked_of_layout layout source (rows_of_decoded d) operations
    (fun i v alive r at_ => hostedStoreRel_globalGet i v alive r.1.1.rel at_)
    (fun i v _ alive r at_ =>
      ⟨⟨⟨hostedStoreRel_globalSet i v alive r.1.1.rel at_, (List.length_set ..).trans r.1.1.size,
        (List.length_set ..).trans r.1.1.size'⟩, r.1.2⟩,
        r.2.globalSet v alive (List.getElem?_eq_some_iff.mp at_).1⟩)
  rw [appEnv_guard] at joined
  exact joined

/-- The guarded entry and the decoded binary agree, also during an application.
For a reached explicit trap, agreement includes the reports before the trap. -/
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
      AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g cells ∧
      JointOperations K before art hosted c ρ rows hosts tgt init (binarySlots art) g cells)
    (idle : ∀ {f}, hosted.adapted.wasmModule.funcs[sym.sourceIndex]? = some f → ∀ fallback,
      IdleRun hosted.adapted.wasmModule hosts'.env (Ordinary K art hosted)
        (readInstance hosted (binaryHostedInit art rows blocks init)) fallback
        (entryFrame (initializeInstance hosted (binaryHostedInit art rows blocks init) (hostedServices.externals tgt)) f
          (binaryHostedInit art rows blocks init)))
    (run : instanceRunsIn (.lists tight) hostedServices tgt hosted sym (binaryHostedInit art rows blocks init) raw)
    (can : Replayable raw (ReachesUnreachable hosted sym tgt hosts'.env (binaryHostedInit art rows blocks init)))
    (exec : binaryRuns tgt art exp init out) :
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out
      (atWorld init.world raw) := by
  let input := binaryHostedInit art rows blocks init
  let initial := initializeInstance hosted input (hostedServices.externals tgt)
  let slots := binarySlots art
  have requested := Binary.CompiledAbi.requested_of_resolved (compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩) binary
  obtain ⟨kept, target, localFn, offset, f, row, params, _⟩ :=
    requested_instance (code := c) (ρ := ρ) compiled d requested link binary
  have ready : initial.host.failure? = none := by
    rcases can with ⟨safe, _⟩ | hit
    · exact instance_ready_of_safe run safe
    · exact hit.1
  obtain ⟨g, cells, startG, known, sized, state⟩ := start_related (K := K) (before := before) (tgt := tgt) (init := init)
    compiled d linked same bare constants related ready operations
  have places := compiled_hostedPlaces (hosted := hosted) compiled linked before same
  have joined := linked_observing d layout link.rows known.1
  subst target
  exact guarded_entry_refines (blocks := blocks) d joined resolved tighter guarded
    (FrontierExport.compiled compiled d startG) localFn offset row (args.trans params.symm)
    (fun r => hostedStoreRel_observerView r.1.1.rel fun _ => returnedCaches_readInstance
      (hosted := hosted) (slots := slots) (input := input) r.1.1.rel places (r.1.1.size ▸ hosted_slots_range hosted))
    (hostedCall_related localFn kept ⟨⟨sized, initializeInstance_externals hosted input _⟩, state⟩ init)
    (fun fallback => idle_with_cells cells (idle row fallback)) ready run can exec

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
      AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g cells ∧
      JointOperations K before art hosted c ρ rows hosts tgt init (binarySlots art) g cells)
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
    (binaryInitialStore_roomCap (init := init) d setter base.data base.memory related) used flag (initializeInstance_trace _ _ _)
  have last := (translatedReportDescriptor_bounds d).2.le
  have header : reportHeaderBytes ≤ (reportDescriptor n).byteLength := by
    rw [(reportDescriptor_translated_eq d base.data).2.1]
    decide
  have joined := Linker.linked_of_layout layout beforeRows (rows_of_decoded d) known.2
    (fun i v alive r at_ => roomGlobalGet i v alive r.1.1.rel at_)
    (fun i v _ alive r at_ =>
      ⟨⟨⟨roomGlobalSet i v alive r.1.1.rel at_, (List.length_set ..).trans r.1.1.size,
        (List.length_set ..).trans r.1.1.size'⟩, r.1.2⟩,
        r.2.globalSet v alive (List.getElem?_eq_some_iff.mp at_).1⟩)
  rw [appEnv_guard] at joined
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
    ((IdleRun.outer (init := init) localFn row args (idle_with_cells cells idle)).guard refuses unused)
    ((binaryRuns_eq_translated d tgt _ init out).mp run)
  · intro a b r
    have clear := roomReportOpen r.1.1.rel last
    rintro ⟨_, full⟩
    cases clear.symm.trans full
  · intro a b vs tr w ev r
    exact roomReturned_ne_exhausted_slots r.1.1.rel last vs tr w ev

end

/-! ## 3. The contract -/

/-- The host of the table, which declines every other name. -/
noncomputable def HelperEntry.closedHost (E : HelperEntry prims host) : TableHost := fun D m =>
  SourceFailure.restrictTarget (E.scope m) (host D m)

/-- The table over that host. The binary is the same, and so is each covered call. -/
noncomputable def HelperEntry.closed (E : HelperEntry prims host) (declared : ∀ {m t}, E.covers m t → ∃ n, t = .declaration n) :
    HelperEntry prims E.closedHost :=
  E.move declared fun _ _ c _ => by simp only [closedHost, SourceFailure.restrictTarget, HelperEntry.scope, c, ↓reduceIte]

open SourceFailure

/-- Refine all legal source invocations, including a public fault when
the source stops at an explicit unreach. The hosted trap follows from the
simulation, including direct self-call elimination. The placement
premise is the usual operation proof for each decoded import. For calls
outside the private table the selection premise requires a panic report. -/
theorem application_refines (E : HelperEntry prims host) (K : ClosureEntry host)
    (every : AllClosures K) {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {D : ClosureDescriptorTable}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (priv : PrivatePrimitives mod)
    (from_ : ScopedHost (E.scope mod) mod prims src) (shut : ∀ D, Declines (E.scope mod) (host D mod))
    {R : FwModule} {c : Linker.Code} {ρ : Nat → Nat} {dsc : ResidentPanicReport.Descriptor}
    (parts : MixedParts artifact h R) (layout : Linker.Layout R artifact.artifact.linked c ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc c ρ)
    {hosts hosts' : FirTalos.Concrete.ResolvedHosts}
    (resolved : resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts)
    (guarded : resolveHostsIn (.lists (fitGuard mod)) h.artifact.symbolic = .ok hosts') :
    let art := artifact.artifact
    let tables := ClosureTables.ofModule h.artifact.symbolic
    let tgt := typedTarget mod tables (host tables.descriptors mod)
    let legal := LegalInput mod entry (instanceSlots h.artifact) src (MemRel true tables) HostedAbiMatches h.abi
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ init g, Linker.HeapStart art.linked g →
      ∃ cells, AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g cells ∧
        JointOperations K R art h.artifact c ρ rows hosts tgt init (binarySlots art) g cells) →
    (∀ input, legal input → SelectedOrReports (E.scope mod) mod (Spec.stickyRcPolicy .bits32) src entry input) →
    (∀ input u, legal input → source input u →
      PublicFault mod (Spec.stickyRcPolicy .bits32) src entry input u →
      StopsAtUnreach mod src (Spec.start mod entry input.args input.rt)) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryModel.ValidCut (host D mod) art artifact.exportSymbol)
      (LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches)
      (RelatedStart (binaryHeapRel art)) source (binaryModel.Behaves (host D mod)) := by
  intro art tables tgt legal source operations selected unreach
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  have oracle : PaidOracleRel mod (MemRel true tables) src tgt := E.served.oracleRel E.quiet (shut _) prog from_
  have hosted := compiled_meetsContract_hosted_paid (reuse := .lists (fitGuard mod))
    h src tgt accepted (closuresReady_of_compile h) request from_.admissible oracle
  refine binaryArtifactRefines_mixed_of_transfer (calls := fitGuard mod) (tgt := tgt)
    (ReachesUnreachable h.artifact h.exportSymbol tgt hosts'.env) artifact h accepted parts ?_ ?_ hosted.1
  · intro rows decoded d input init _ _ blocks start args raw out run can exec
    obtain ⟨_, _, state, _⟩ := start
    exact application_binaryRuns compiled d parts.link artifact.exported layout linked parts.same parts.bare
      parts.constants state.heap resolved (strictIn_tighter _) guarded args (operations rows decoded d init)
      (fun row => idleRun_of_start (art := art) every h (accepted_start accepted).1 guarded row _) run can exec
  · intro input initial _ ok start b runs u behavior
    rcases transferable_of_table_with_reports E.served E.quiet shut h prog request from_
        (selected input ok) ok start runs behavior with ordinary | ⟨fault, bad⟩
    · exact .inl ordinary
    · obtain ⟨tr, wrong, _⟩ := fault.reports
      rcases hosted_unreach h accepted request ok start from_.admissible oracle guarded
          (unreach input u ok behavior fault) runs with ⟨f, row, k, st, ls, rest, hit, op⟩ | ⟨_, _, _, full⟩
      · exact .inr ⟨⟨tr, wrong⟩, instance_start_clear h accepted ok start _, f, k, st, ls, rest, row, hit, op⟩
      · subst b
        rcases bad with ⟨_, impossible | ⟨_, _, impossible⟩⟩ <;> cases impossible

/-- **The joint contract for every table.** -/
theorem jointScoped_all (E : HelperEntry prims host) (K : ClosureEntry host)
    (every : AllClosures K) : JointScoped prims host E K := by
  intro mod entries entry src D artifact accepted priv from_ shut calls imports unchanged
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := artifacts_of_checked_binary compiled (accepted_start accepted).1 entry request
  obtain ⟨R, c, ρ, dsc, parts, layout, linked, placed⟩ := jointPlaced E K artifact h accepted priv calls imports unchanged
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  let tables := ClosureTables.ofModule h.artifact.symbolic
  let tgt := typedTarget mod tables (host tables.descriptors mod)
  have operations {hosts rows decoded} (resolved : resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts)
      (d : Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded) (init : TargetInit) (g : Nat)
      (heap : Linker.HeapStart artifact.artifact.linked g) :
      ∃ cells, AppCells K artifact.artifact.linked (translated artifact.artifact.linked rows) ρ
          artifact.artifact.source.cacheGlobalCount g cells ∧
        JointOperations K R artifact.artifact h.artifact c ρ rows hosts tgt init (binarySlots artifact.artifact) g
          cells := by
    obtain ⟨cells, _, fit, all⟩ := placed hosts resolved rows decoded d g heap
    exact ⟨cells, fit, all init⟩
  have checked := (accepted_start accepted).1
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  obtain ⟨hosts', guarded⟩ := resolveHosts_reuse (reuse := .lists (fitGuard mod)) resolve
  refine ⟨?_, ?_, binaryModel_validCutIsReal artifact src (host D mod)⟩
  · have selected (input : SourceInput) :
        Selected (E.scope mod) mod (Spec.stickyRcPolicy .bits32) src entry input :=
      calls.calls.listed.selected (accepted_start accepted).2 src input
    refine application_refines E K every artifact h accepted priv from_ shut parts layout linked resolved guarded
      (fun _ _ d => operations resolved d)
      (fun input _ => fun at_ sent => .inr (selected input at_ sent)) ?_
    intro input _ _ _ fault
    exact (fault.not_private (privateRun_of_selected E.quiet priv (selected input))).elim
  · rintro input init legal start ⟨base, small⟩ trace world why
    have noFail := jointNoFailure E artifact accepted priv from_ shut calls.calls legal start base small
    obtain ⟨related, frugal⟩ := E.served.laws (tables := tables) E.quiet (shut _) prog from_
    refine start_excludes_of_bounded (calls := fitGuard mod) (host D mod) artifact h accepted request parts
      (supported_external compiled accepted)
      from_.admissible (typedTarget_related related) (typedTarget_frugal frugal)
      (externals_cursorGrow (Ext := FirTalos.Binary.ExternalSlots.ExternalDecl mod) (tgt := tgt)
        fun ok => E.served.cursorGrow (shut _) prog ok) legal start base small noFail ?_
    intro _ rows decoded blocks f out guarded d start _ _ ready localFn row realRow args bound run
    have state := start
    obtain ⟨_, _, state, _⟩ := state
    obtain ⟨kept, target, _⟩ := requested_instance (code := c) (ρ := ρ) compiled d request parts.link artifact.exported
    exact application_excludes compiled d parts.link.rows layout linked parts.same parts.bare parts.constants state.heap
      resolved (strictIn_tighter _) guarded localFn realRow args (operations resolved d init) kept ready
      (idleRun_of_start (art := artifact.artifact) every h checked guarded row _ _) bound
      (target.symm ▸ run)

/-- **The joint contract for every table of helpers together with all closure operations.** A program may declare
externals that the table lacks, as long as no run can enter them: `contract_agree` replaces the source host by one that
declines them. -/
theorem jointContract_closures (E : HelperEntry prims host) (declared : ∀ {m t}, E.covers m t → ∃ n, t = .declaration n)
    (K : ClosureEntry E.closedHost) (all : K.covers = ClosureCall) :
    JointContract prims E.scope fun m t => E.covers m t ∨ K.covers t := by
  intro mod entries entry src tgt artifact accepted priv admissible agrees calls imports unchanged
  rw [← SourceFailure.contract_agree calls.calls (accepted_start accepted).2 (SourceFailure.restrict_agrees src) artifact tgt]
  -- The bytes run without a host, so any descriptor table does for the statement.
  refine jointScoped_all (D := #[]) (E.closed declared) K (fun op own => all ▸ ⟨op, rfl, own⟩) artifact accepted priv
    ⟨SourceFailure.restrict_admissible admissible, fun q h w wf io sel => ?_, fun q h w no => ?_⟩ (fun D n args s w no => ?_) calls imports unchanged
  · have sel : E.scope mod q.name := sel
    simp only [SourceFailure.restrict, sel, ↓reduceIte]
    exact agrees q h w wf io
  · have no : ¬ E.scope mod q.name := no
    simp only [SourceFailure.restrict, no, ↓reduceIte]
  · have no : ¬ E.scope mod n := no
    simp only [HelperEntry.closedHost, SourceFailure.restrictTarget, no, ↓reduceIte]

end FirTalos.Linking.Joint
