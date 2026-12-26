import FirTalos.Binary.CacheFloor
import FirTalos.Binary.CacheInstalled
import FirTalos.Binary.AllocOpsPlaced
import FirTalos.Binary.ExternalResolve
import FirTalos.Binary.DecrementHeadroomOperations
import FirTalos.Binary.RuntimeOperations

/-!
# The core and the cache operations of a compiled binary together

`link_all_core` gives the code of the linker for the fifteen core operations, and `link_counts_caches_floor` gives it for the
cache operations with their marker and their floor. Each has a code and a placing of the globals of its own. Here one run of
the linker gives both (`link_core_caches`, `compiled_core_caches`), so that one linking table serves all operations.

For this table every operation holds under one store relation: that of the table, with the number of globals fixed on both
sides (`core_cache_operationAt`). The core operations hold for any relation that reads, writes and allocates, so they hold
for this one. The cache operations need the fixed number of globals for the floor of their helper.

The binary has the prepared name of a constant where the host has the name of the source. The helper of a cache operation
does not depend on the name, so `operation_cacheSet_scalar_at` and `operation_cacheSet_object_at` repeat
`operation_cacheSet_scalar_placed` and `operation_cacheSet_object_placed` with two names.
-/

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (Code Front Free Placed HeapStart)
open FirTalos.Binary.NonAllocatingCoreContract
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open private lowerWithTailCalls_empty_storage from FirTalos.Binary.BinaryScalarContract
open private Guarded KnownUnder.guarded KnownRecycled.underReady alloc_disjoint from FirTalos.Binary.AllocOpsPlaced

/-! ## One code for the core and the cache operations -/

/-- Two invariants of the plans hold together. -/
theorem PlanInvariant.and {I J : List ResidentLinker.Step → Fir.Wasm.Module → Prop} (a : PlanInvariant I) (b : PlanInvariant J) :
    PlanInvariant (fun ss m => I ss m ∧ J ss m) where
  probe h := ⟨a.probe h.1, b.probe h.2⟩
  step plain h ok := ⟨a.step plain h.1 ok, b.step plain h.2 ok⟩
  tails n tail h := ⟨a.tails n tail h.1, b.tails n tail h.2⟩
  plan plain h ok := ⟨a.plan plain h.1 ok, b.plan plain h.2 ok⟩

/-- What is known under an invariant is known under a stronger one. -/
theorem KnownUnder.weaken {I J : List ResidentLinker.Step → Fir.Wasm.Module → Prop} {G : Maker} {D : RuntimeOp → Prop}
    {s : ResidentLinker.Step} (sub : ∀ ss m, J ss m → I ss m) (known : KnownUnder I G D s) : KnownUnder J G D s :=
  fun plain op inside {_} m ready => known plain op inside m (sub _ m ready)

/-- **`link_all_core` and `link_counts_caches_floor` for the same code and the same places.** The core operations, the cache
operations with their marker and their floor: all speak of one `c` and one `ρ`. -/
theorem link_core_caches {config : ResidentPanicReport.Config} {source out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (plain : policy.validateEachStep = false) (order : AllocatorOrder policy) (ahead : FrontierOrder policy)
    (start : ∀ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      s.initializers = source.initializers ∧ s.globals = #[])
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
        Resolved CacheSets IsCacheSet out c ρ ∧ MarkerResolved out c ∧ FloorLinked source out d c ρ ∧
        ∀ op, NonAllocatingOps op ∨ AllocatingOps op → Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  let G := ((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or (Guarded (AllocatingMaker source) AllocatingOps)).or
    (FloorSets source.cacheGlobalCount)
  let D := fun op => (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op
  have notCache : ∀ op, NonAllocatingOps op ∨ AllocatingOps op → ResidentCache.isCacheSet op = false := fun op h =>
    h.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op)
  have core : ∀ s, s ≠ .cacheSets → KnownUnder (AllocReady source)
      ((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or (Guarded (AllocatingMaker source) AllocatingOps))
      (fun op => NonAllocatingOps op ∨ AllocatingOps op) s := fun s nc =>
    (KnownUnder.guarded (KnownRecycled.underReady nonAllocatingRecycled_knownRecycled source nc)).or
      (KnownUnder.guarded (allocating_known source s))
  obtain ⟨p, s, install, front, c, ρ, shape, all, ⟨x, _, at_, ends⟩, marker⟩ :=
    link_code_run ((allocReady_invariant source).and (slotsReady_invariant source)) (frontierAt_run source) (G := G) (D := D)
      (fun {_} x ready => by
        rintro op (one | one) set k floor f floors index made
        · rw [notCache op one] at set; cases set
        · exact .inr (floorSets_own source x ready.2 op one set k floor f floors index made))
      (by
        rintro op p f _ ((⟨non, made⟩ | ⟨_, made⟩) | made)
        · exact nonAllocatingRecycled_free _ _ _ non made
        · exact (allocating_core made).free
        · exact cacheSets_free made.cacheSets)
      plain
      (fun s _ other => ((core s other).weaken fun _ _ h => h.1).or (floorSets_known _ s other).under)
      (fun p s install front =>
        have rest := start p s install front
        ⟨⟨allocReady_start order.before install front, rest.1, .inr ⟨rest.2, ahead.ahead⟩⟩,
          rest.1, .inr ⟨rest.2, ahead.ahead⟩⟩) ok
  have non : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inl (.inl h)) ?_
    rintro op p f b ((⟨_, made⟩ | ⟨a, _⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
    · cases notCache _ (.inl b)
  have alloc : Resolved (AllocatingMaker source) AllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inl (.inr h)) ?_
    rintro op p f a ((⟨b, _⟩ | ⟨_, made⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact (alloc_disjoint a b).elim
    · exact made
    · cases notCache _ (.inr a)
  have floor : Resolved (FloorSets source.cacheGlobalCount) IsCacheSet out c ρ := by
    refine all.pick (fun _ => .inr) ?_
    rintro _ p f ⟨_, _, rfl⟩ ((⟨b, _⟩ | ⟨a, _⟩) | made)
    · cases notCache _ (.inl b)
    · cases notCache _ (.inr a)
    · exact made
  exact ⟨p, s, install, front, c, ρ, shape, non, alloc, floor.pick (fun _ h => h) (fun _ _ _ _ made => made.cacheSets), marker,
    ⟨floor, x, at_, ends⟩, fun _ h => h.elim (nonAllocatingRecycled_falls non) (allocating_falls alloc)⟩

/-- What the linker gives for a compiled binary: the installed panic functions `p`, the module `s` behind the front, one code
`c`, one placing `ρ` of the globals and the frontier `g`, for the core operations and for the cache operations with their
marker and their floor. -/
structure CoreCachePlaced (entries : Array Name) (art : BinaryArtifact) (p s : Fir.Wasm.Module)
    (d : ResidentPanicReport.Descriptor) (c : Code) (ρ : Nat → Nat) (g : Nat) : Prop where
  install : ResidentPanicReport.installFunctions { capacity := Fir.Compiler.Contract.floorReportBytes }
    (BinaryNames.prepare art.source) = .ok (p, d)
  front : Front (FirTalos.Linker.artifactFrontPolicy art entries) p s
  shape : ∀ f ∈ s.functions, Free f.name → c (.declaration f.name) = [.call (.declaration f.name)] ∧
    ((∃ h ∈ art.linked.functions, h.name = f.name) → ∃ h ∈ art.linked.functions, Placed c ρ f h)
  non : Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked c ρ
  alloc : Resolved (AllocatingMaker (BinaryNames.prepare art.source)) AllocatingOps art.linked c ρ
  caches : Resolved CacheSets IsCacheSet art.linked c ρ
  marker : MarkerResolved art.linked c
  floor : FloorLinked (BinaryNames.prepare art.source) art.linked d c ρ
  heap : HeapStart art.linked g
  falls : ∀ op, NonAllocatingOps op ∨ AllocatingOps op → Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ []

/-- **The code of every compiled binary**: one `c`, one `ρ` and the frontier `g` for the core operations and for the cache
operations with their marker and their floor. -/
theorem compiled_core_caches {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : Code) (ρ : Nat → Nat) (g : Nat), CoreCachePlaced entries art p s d c ρ g := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link success
  obtain ⟨g, heap⟩ := FirTalos.Linker.compiled_heapStart success
  have storage := (lowerWithTailCalls_empty_storage (Fir.Compiler.Contract.compileBinaryArtifact_source success)).2.1
  have empty : (BinaryNames.prepare art.source).globals = #[] :=
    (FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source).2.1.trans storage
  obtain ⟨p, s, install, front, c, ρ, shape, non, alloc, caches, marker, floor, falls⟩ :=
    link_core_caches rfl (closed_before_allocator _ _) (closed_frontier_ahead _ _)
      (fun p s first front => ⟨(front_rest front).1.trans (install_rest first).1,
        (front_rest front).2.trans ((install_rest first).2.trans empty)⟩) link
  exact ⟨p, s, d, c, ρ, g, install, front, shape, non, alloc, caches, marker, floor, heap, falls⟩

end FirTalos.Binary.HelperStays

namespace FirTalos.Linking
open Fir.LeanIR
open FirTalos.Binary
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Concrete.ResidentAllocator FirTalos.ExecSteps FirTalos.ResidentMark
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentAllocator (setFrontierName)
open FirTalos.Linker (regl reglOne Rows HeapStart targets targetsOne targets_found defined_target instructions_cons)
open Fir.Wasm.Emit.ResidentAllocator (frontierName frontierFunction oomFrontierMark)
open private cacheSetFunction markPersistentFunction markPersistentName objectParam from Fir.Wasm.Emit.ResidentCache
open private cacheSetFunction_fields from FirTalos.Binary.LinkerCacheSet
open private coreOpSpec_source from FirTalos.Binary.DecrementHeadroomOperations

/-! ## The cache operations under another name

The binary is linked from the source with prepared names, so its cache operation for a constant has the prepared name of
the constant, and the host has the name of the source. -/

/-- The helper of a cache operation does not depend on the name of the constant. -/
theorem cacheSet_name (ordinal : Nat) (a b : Name) (kind : AbiKind) (floor : Option Nat) :
    cacheSetFunction ordinal (.cacheSet a kind) floor = cacheSetFunction ordinal (.cacheSet b kind) floor := rfl

/-- `operation_cacheSet_scalar_placed` when the binary has another name for the constant than the host. The helper does not
depend on the name. -/
theorem operation_cacheSet_scalar_at {art : BinaryArtifact} {rs : List Wasm.Function} {decoded : Wasm.Module}
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {s : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (resolved : Resolved CacheSets IsCacheSet art.linked c ρ)
    {V : Type} {m : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {z : Shape} {j k : Nat} {imp : ImportDecl} {name name' : Name} {kind : AbiKind}
    {q : Wasm.Program} (scalar : kind.isObjectLike = false) (recording : Recording R)
    (target : FirTalos.callIndex? s (.runtime (.cacheSet name' kind)) = some k)
    (hit : (FirTalos.Linker.table s art.linked c ρ).code j k q)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.cacheSet name kind) (cacheSetFn name kind))) :
    Operation m (FirTalos.Binary.CompiledTransport.translated art.linked rs) env R view full HostedExhausted z k q := by
  have r := decoded_rows d
  obtain ⟨i, f, e, rfl, ⟨ordinal, floor, _, _, eq, floors, made, _⟩, found, moved⟩ :=
    operation_hit r d.closed resolved ⟨name', kind, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, _, _, call⟩; exact call) target hit
  cases eq
  obtain rfl : floor = none := by
    cases floor with
    | none => rfl
    | some x => rw [floors (by simp)] at scalar; cases scalar
  have same : e = f := by
    have still : regl ρ f.body = f.body ∧ f.locals = #[] := by
      unfold cacheSetFunction at made
      revert made
      cases kind <;> first | (cases scalar; done) | skip
      all_goals
        simp only [RuntimeOp.abiWellFormed, AbiKind.isObjectLike, bind, Except.bind, pure, Except.pure]
        intro made
        first
          | (cases made; simp [regl, reglOne]; done)
          | cases made
    exact moved_same moved still.1 still.2
  subst same
  rw [cacheSet_name ordinal name' name kind none] at made
  obtain ⟨gf, here, adapted⟩ := r.row i e found
  have empty : (FirTalos.Binary.CompiledTransport.translated art.linked rs).imports = [] := by rw [r.imports, d.closed]; rfl
  refine operation_guarded hostedExhausted_not_refused imported host
    (operation_cacheSet_scalar ?_ (cacheSet_scalar_fault scalar) empty (FirTalos.Binary.BinaryModel.translated_emitted d) scalar made
      adapted here
      imported one (withHost_at host))
  intro a b lane runtime rel wrote
  obtain ⟨record, rfl⟩ : ∃ record, runtime = { a.host.runtime with globals := record } := by
    simp only [ConcreteRuntimeState.writeGlobal, persistGlobalValue] at wrote
    cases kind <;> first | (cases scalar; done) | skip
    all_goals
      simp only [pure, Except.pure, Bind.bind, Except.bind] at wrote
      split at wrote
      · cases wrote
      · cases wrote; exact ⟨_, rfl⟩
  exact recording record rel

/-- `operation_cacheSet_object_placed` when the binary has another name for the constant than the host. -/
theorem operation_cacheSet_object_at {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {s : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (resolved : Resolved CacheSets IsCacheSet art.linked c ρ)
    (marked : MarkerResolved art.linked c)
    {V : Type} {m : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {z : Shape} {j k start g : Nat} {imp : ImportDecl} {name name' : Name} {kind : AbiKind}
    {q : Wasm.Program} (object : kind.isObjectLike = true) (heap : HeapStart art.linked g)
    (writing : Writing R HostedExhausted start g) (recording : Recording R)
    (low : ∀ {a b}, R a b → heapBase ≤ a.host.runtime.heap.heapCursor)
    (table : ∀ {a b}, R a b → a.host.closureDescriptors = art.source.closureDescriptors)
    (floating : ∀ {x ordinal : Nat} {h : Fir.Wasm.Function}, h ∈ art.linked.functions →
      cacheSetFunction ordinal (.cacheSet name' kind) (some x) = .ok h →
      c (.runtime (.cacheSet name' kind)) = [.call (.declaration h.name)] → Floating R (some x))
    (target : FirTalos.callIndex? s (.runtime (.cacheSet name' kind)) = some k)
    (hit : (FirTalos.Linker.table s art.linked c ρ).code j k q)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.cacheSet name kind) (cacheSetFn name kind))) :
    Operation m (FirTalos.Binary.CompiledTransport.translated art.linked rs) env R view full HostedExhausted z k q := by
  have r := decoded_rows d
  have marker : Marking art.linked (FirTalos.Binary.CompiledTransport.translated art.linked rs) art.source.closureDescriptors :=
    marking_of_ships r d.closed (marker_shipped success d resolved marked object target hit)
  obtain ⟨i, f, e, rfl, ⟨ordinal, floor, _, _, eq, _, made, _⟩, found, moved, code⟩ :=
    operation_hit_calls r d.closed resolved ⟨name', kind, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, _, _, call⟩; exact call) target hit
  cases eq
  have made := cacheSet_moved moved made
  obtain ⟨gf, here, adapted⟩ := r.row i e found
  have empty : (FirTalos.Binary.CompiledTransport.translated art.linked rs).imports = [] := by rw [r.imports, d.closed]; rfl
  obtain ⟨mark, callMark⟩ : ∃ mark, FirTalos.callIndex? art.linked (.declaration markPersistentName) = some mark := by
    have code := adapted
    unfold FirTalos.function at code
    obtain ⟨p, code, _⟩ := FirTalos.Linker.bind_ok code
    refine targets_found _ _ _ code _ ?_
    rw [(cacheSetFunction_fields made).2.2.2.2]
    cases floor <;> simp [object, targets, targetsOne]
  obtain ⟨front, gFront, callFront, adaptedFront, foundFront⟩ := frontier_installed success r d.closed heap
  refine operation_cacheSet_object_linked (floor := floor.map ρ) object writing recording ?_ low (fun rel => table rel) ?_ empty
    (FirTalos.Binary.BinaryModel.translated_emitted d) here imported one host
  · cases floor with
    | none => exact ⟨fun _ h => (nomatch h), fun _ rel => rel⟩
    | some x => exact floating (Array.mem_of_getElem? found) made (by rw [moved.name]; exact code)
  · intro tables eq
    exact stores_of_visits object made adapted here empty callMark (marker eq callMark) fun _ => ⟨callFront, adaptedFront, foundFront⟩

/-! ## All operations of the table -/

/-- The store relation of the linking table of `before`, for `count` globals in the hosted module. -/
abbrev TableRel (art : BinaryArtifact) (rows : List Wasm.Function) (before : Fir.Wasm.Module) (hosted : HostedArtifact)
    (c : Linker.Code) (ρ : Nat → Nat) (g world0 : Nat) (lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop) :
    Store Host → Store Unit → Prop :=
  HostedStoreRel (translated art.linked rows) (Linker.table before art.linked c ρ) (linkedReportFinish art.linked) g world0
    (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) lowInv

/-- **Every operation of the table, core or cache, for one store relation.** The relation is that of the linking table, with
the number of globals fixed on both sides (`Sized`). The hosted module may differ from the source of the binary, as after the
decrement pass: it has the same function names and closure tables, and each of its runtime imports has its index in
`before` under the prepared name. Nothing is assumed about the constants of the source. -/
theorem core_cache_operationAt {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {before : Fir.Wasm.Module} {hosted : HostedArtifact}
    {hosts : FirTalos.Concrete.ResolvedHosts} {c : Linker.Code} {ρ : Nat → Nat} {g count world0 : Nat}
    {dR : Fir.Wasm.Emit.ResidentPanicReport.Descriptor} {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {V : Type} {view : Store Unit → V} {full : Store Unit → Prop}
    (success : compileBinaryArtifact program entries = .ok art) (d : Decoded art.linked art.bytes rows decoded)
    (non : Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked c ρ)
    (alloc : Resolved (AllocatingMaker (prepare art.source)) AllocatingOps art.linked c ρ)
    (caches : Resolved CacheSets IsCacheSet art.linked c ρ) (marker : MarkerResolved art.linked c)
    (floor : FloorLinked (prepare art.source) art.linked dR c ρ) (heap : HeapStart art.linked g)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (names : hosted.symbolic.functions.toList.map Fir.Wasm.Function.name =
      art.source.functions.toList.map Fir.Wasm.Function.name)
    (dispatch : hosted.symbolic.closureDispatch = art.source.closureDispatch)
    (descriptors : hosted.symbolic.closureDescriptors = art.source.closureDescriptors)
    (separate : Renaming.Separate hosted.symbolic (reference art.source))
    (clean : Linker.GetTagCallersClean before)
    (ops : ∀ l srcImp, hosted.symbolic.imports[l]? = some srcImp → ∃ op, srcImp.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) ∧
      FirTalos.callIndex? before (.runtime (Renaming.renOp (reference art.source) op)) = some l)
    (small : count ≤ art.source.cacheGlobalCount)
    (reading : Reading (TableRel art rows before hosted c ρ g world0 lowInv) HostedExhausted (linkedReportFinish art.linked) g)
    (writing : Writing (TableRel art rows before hosted c ρ g world0 lowInv) HostedExhausted (linkedReportFinish art.linked) g)
    (allocating : Allocating (translated art.linked rows) (TableRel art rows before hosted c ρ g world0 lowInv) view full
      HostedExhausted (linkedReportFinish art.linked) g)
    {j l : Nat} {imp : Wasm.ImportDecl} {q : Wasm.Program}
    (hit : (Linker.table before art.linked c ρ).code j l q) (imported : hosted.adapted.wasmModule.imports[l]? = some imp) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env
      (Sized (TableRel art rows before hosted c ρ g world0 lowInv) count (art.linked.cacheGlobalKinds.size + art.linked.globals.size))
      view full HostedExhausted ((Linker.table before art.linked c ρ).shape j) l q := by
  obtain ⟨srcImp, srcAt, _, _, _⟩ := import_of_adapted_at imported
  obtain ⟨op, key, one, target⟩ := ops l srcImp srcAt
  rcases one with core | ⟨name, kind, rfl⟩
  · have spec := FirTalos.Binary.ExternalResolve.runtimeCoreSpecAt success non alloc core hit target clean
    have valid := FirTalos.DecrementPass.valid_of_adapt hosted.adaptedFromSource
    have tables : Renaming.Tables hosted.symbolic (prepare hosted.symbolic) (reference hosted.symbolic) := by
      have refEq : reference hosted.symbolic = reference art.source := by
        funext n
        unfold reference
        rw [names]
      have separate' : Renaming.Separate hosted.symbolic (reference hosted.symbolic) := by rw [refEq]; exact separate
      simpa only [Renaming.prepare_eq] using Renaming.tables_ren separate' valid
    have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ success
    have setter : setFrontierName ∈ art.linked.exports := by
      rw [exports.2.2.1]
      simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
    exact operation_of_coreOpSpec_poly (art := { art with source := hosted.symbolic }) (hosted := hosted) (d := d) (hSame := rfl)
      (hTables := tables) (resolved := resolved) (hStart := heap) (hExported := setter)
      (hShipped := by rw [descriptors]; exact compiled_ships success)
      (hBase := by show heapBase ≤ linkedReportFinish art.linked; rw [heap.finish]; decide)
      reading.sized writing.sized (fun r => r.rel.dispatchEq) (fun r => r.rel.descriptorsEq) (fun _ o => o)
      (allocOpCallbacks_of_allocating (art := { art with source := hosted.symbolic }) allocating.sized) imported srcAt key
      (coreOpSpec_source names dispatch descriptors spec)
  · obtain ⟨hf, reuse, host, _, results, _⟩ := host_runtime_at_strict resolved imported srcAt key
    obtain rfl : hf = cacheSetFn name kind := by
      simp only [reusingFn?, hostFn?, reuseStep?] at reuse
      split at reuse
      · simpa using reuse.symm
      · cases reuse
    have single : imp.results.length = 1 := by simpa [RuntimeOp.signature] using results
    have recording : Recording (Sized (TableRel art rows before hosted c ρ g world0 lowInv) count
        (art.linked.cacheGlobalKinds.size + art.linked.globals.size)) := Recording.sized hostedStoreRel_recording
    cases object : kind.isObjectLike with
    | false => exact operation_cacheSet_scalar_at d caches object recording target hit imported single host
    | true =>
      refine operation_cacheSet_object_at success d caches marker object heap writing.sized recording
        (fun r => Nat.le_trans r.rel.startBase r.rel.startLe) (fun r => r.rel.descriptorsEq.trans descriptors) ?_ target hit
        imported single host
      intro x ordinal h mem made calls
      obtain ⟨front, inside, slots⟩ := floor_free floor heap mem made calls
      exact hostedStoreRel_floating (fun _ is => by cases is; exact inside) (fun _ is => by cases is; exact front)
        (fun _ is i _ lt => by
          cases is
          exact slots i (Nat.lt_of_lt_of_le lt (Nat.le_trans small (Nat.le_of_eq (prepare_count _).symm))))

/-- **The operations of every compiled binary whose runtime imports are core or cache operations**, for the hosted module
of the source itself. There is one code, one placing of the globals and one frontier (`CoreCachePlaced`), and for the store
relation of their table every operation of the table holds. The constants of the source are not assumed to be absent.

What remains assumed: the hosted module is the source (`same`), which holds today for a source without constants; the
functions that call `getTag` keep the scratch locals apart (`clean`), which is derived today for a source without constants;
and the hosted module has at most the slots of the source as globals (`small`). The start of the relation is not part of
this theorem. -/
theorem compiled_core_cache_operations {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) :
    ∃ p s dR, ∃ (c : Linker.Code) (ρ : Nat → Nat) (g : Nat), CoreCachePlaced entries art p s dR c ρ g ∧
      ∀ {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts} {count world0 : Nat}
        {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop} {V : Type} {view : Store Unit → V}
        {full : Store Unit → Prop} {j l : Nat} {imp : Wasm.ImportDecl} {q : Wasm.Program},
        hosted.symbolic = art.source → resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts →
        (∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧ ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) →
        Linker.GetTagCallersClean (prepare art.source) → count ≤ art.source.cacheGlobalCount →
        Reading (TableRel art rows (prepare art.source) hosted c ρ g world0 lowInv) HostedExhausted
          (linkedReportFinish art.linked) g →
        Writing (TableRel art rows (prepare art.source) hosted c ρ g world0 lowInv) HostedExhausted
          (linkedReportFinish art.linked) g →
        Allocating (translated art.linked rows) (TableRel art rows (prepare art.source) hosted c ρ g world0 lowInv) view full
          HostedExhausted (linkedReportFinish art.linked) g →
        (Linker.table (prepare art.source) art.linked c ρ).code j l q → hosted.adapted.wasmModule.imports[l]? = some imp →
        Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env
          (Sized (TableRel art rows (prepare art.source) hosted c ρ g world0 lowInv) count
            (art.linked.cacheGlobalKinds.size + art.linked.globals.size))
          view full HostedExhausted ((Linker.table (prepare art.source) art.linked c ρ).shape j) l q := by
  obtain ⟨p, s, dR, c, ρ, g, placed⟩ := compiled_core_caches (entries := entries) success
  refine ⟨p, s, dR, c, ρ, g, placed, ?_⟩
  intro hosted hosts count world0 lowInv V view full j l imp q same resolved ops clean small reading writing allocating hit imported
  obtain ⟨low, hLow, _, sep⟩ := Renaming.compiled_separate success
  cases Except.ok.inj (hLow.symm.trans (Fir.Compiler.Contract.compileBinaryArtifact_source success))
  exact core_cache_operationAt success d placed.non placed.alloc placed.caches placed.marker placed.floor placed.heap resolved
    (by rw [same]) (by rw [same]) (by rw [same]) (same ▸ sep) clean
    (fun l srcImp found => by
      rw [same] at found
      obtain ⟨op, key, one⟩ := ops srcImp (Array.mem_of_getElem? found)
      exact ⟨op, key, one, compiled_prepared_runtime_import_index success found key⟩)
    small reading writing allocating hit imported

end FirTalos.Linking
