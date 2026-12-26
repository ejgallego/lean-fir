import FirTalos.Binary.ExternalFinish
import FirTalos.Binary.CacheFloor
import FirTalos.Binary.CacheInstalled
import FirTalos.Binary.AllocOpsPlaced
import FirTalos.Binary.ExternalResolve
import FirTalos.Binary.ExternalWarmSpec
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
does not depend on the name, so `operation_cacheSet_scalar_placed` and `operation_cacheSet_object_placed` take both names.
-/

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays
open Lean (Name)
open FirTalos.Binary.ExternalSlots
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker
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
theorem link_core_caches_with {F : Name → Function → Prop} {Ext : Name → Prop}
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (external : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n → Installs F n s)
    {config : ResidentPanicReport.Config} {source out : Fir.Wasm.Module}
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
        DeclResolved F Ext out c ρ ∧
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
  obtain ⟨p, s, install, front, c, ρ, shape, all, declarations, ⟨x, _, at_, ends⟩, marker⟩ :=
    link_joint_run declFree external ((allocReady_invariant source).and (slotsReady_invariant source))
      (frontierAt_run source) (G := G) (D := D)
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
    ⟨floor, x, at_, ends⟩, declarations, fun _ h => h.elim (nonAllocatingRecycled_falls non) (allocating_falls alloc)⟩

/-- The core and cache families without any declaration obligations. -/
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
  obtain ⟨p, s, install, front, c, ρ, shape, non, alloc, caches, marker, floor, _, falls⟩ :=
    link_core_caches_with (F := fun _ _ => False) (Ext := fun _ => False)
      (by simp) (by simp) plain order ahead start ok
  exact ⟨p, s, install, front, c, ρ, shape, non, alloc, caches, marker, floor, falls⟩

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

/-- **The code of every compiled binary**: one `c`, one `ρ` and the frontier `g` for the core and cache
operations, their marker and floor, and the supplied declaration families. -/
theorem compiled_core_caches_with {F : Name → Function → Prop} {Ext : Name → Prop}
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (external : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n → Installs F n s)
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : Code) (ρ : Nat → Nat) (g : Nat), CoreCachePlaced entries art p s d c ρ g ∧
      DeclResolved F Ext art.linked c ρ := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link success
  obtain ⟨g, heap⟩ := FirTalos.Linker.compiled_heapStart success
  have storage := (lowerWithTailCalls_empty_storage (Fir.Compiler.Contract.compileBinaryArtifact_source success)).2.1
  have empty : (BinaryNames.prepare art.source).globals = #[] :=
    (FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source).2.1.trans storage
  obtain ⟨p, s, install, front, c, ρ, shape, non, alloc, caches, marker, floor, declarations, falls⟩ :=
    link_core_caches_with declFree external rfl (closed_before_allocator _ _) (closed_frontier_ahead _ _)
      (fun p s first front => ⟨(front_rest front).1.trans (install_rest first).1,
        (front_rest front).2.trans ((install_rest first).2.trans empty)⟩) link
  exact ⟨p, s, d, c, ρ, g, ⟨install, front, shape, non, alloc, caches, marker, floor, heap, falls⟩, declarations⟩

/-- Projection to core and cache operations on a single placement. -/
theorem compiled_core_caches {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : Code) (ρ : Nat → Nat) (g : Nat), CoreCachePlaced entries art p s d c ρ g := by
  obtain ⟨p, s, d, c, ρ, g, placed, _⟩ :=
    compiled_core_caches_with (F := fun _ _ => False) (Ext := fun _ => False)
      (by simp) (by simp) success
  exact ⟨p, s, d, c, ρ, g, placed⟩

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

/-! ## All operations of the table -/

/-- The store relation of the linking table of `before`, for `count` globals in the hosted module. -/
abbrev TableRel (art : BinaryArtifact) (rows : List Wasm.Function) (before : Fir.Wasm.Module) (hosted : HostedArtifact)
    (c : Linker.Code) (ρ : Nat → Nat) (g world0 : Nat) (lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop) :
    Store Host → Store Unit → Prop :=
  HostedStoreRel (translated art.linked rows) (Linker.table before art.linked c ρ) (linkedReportFinish art.linked) g world0
    (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) lowInv

/-- A runtime row of a routed table. Only the names present in the closure dispatch
table have to agree under preparation. Extra evaluator definitions, a different
import environment and private scalar declarations are allowed. -/
theorem runtime_operationAt {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {before : Fir.Wasm.Module} {hosted : HostedArtifact}
    {hosts : FirTalos.Concrete.ResolvedHosts} {c : Linker.Code} {ρ : Nat → Nat} {g count : Nat}
    {dR : Fir.Wasm.Emit.ResidentPanicReport.Descriptor}
    {V : Type} {view : Store Unit → V} {full : Store Unit → Prop}
    {env' : HostEnv Host} {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    (success : compileBinaryArtifact program entries = .ok art) (d : Decoded art.linked art.bytes rows decoded)
    (non : Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked c ρ)
    (alloc : Resolved (AllocatingMaker (prepare art.source)) AllocatingOps art.linked c ρ)
    (caches : Resolved CacheSets IsCacheSet art.linked c ρ) (marker : MarkerResolved art.linked c)
    (floor : FloorLinked (prepare art.source) art.linked dR c ρ) (heap : HeapStart art.linked g)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (tables : Renaming.Tables hosted.symbolic (prepare hosted.symbolic) (reference hosted.symbolic))
    (agree : ∀ n ∈ art.source.closureDispatch, reference hosted.symbolic n = reference art.source n)
    (dispatch : hosted.symbolic.closureDispatch = art.source.closureDispatch)
    (descriptors : hosted.symbolic.closureDescriptors = art.source.closureDescriptors)
    (clean : Linker.GetTagCallersClean before)
    (small : count ≤ art.source.cacheGlobalCount)
    (reading : Reading R ends (linkedReportFinish art.linked) g)
    (writing : Writing R ends (linkedReportFinish art.linked) g)
    (allocating : AllocOpCallbacks { art with source := hosted.symbolic }
      hosted.adapted.wasmModule (translated art.linked rows) hosts.env env' R view full ends
      (linkedReportFinish art.linked) g)
    (lift : ∀ {z k imp q}, hosted.adapted.wasmModule.imports[k]? = some imp →
      Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z k q →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z k q)
    (cacheWriting : Writing R HostedExhausted (linkedReportFinish art.linked) g)
    (recording : Recording R)
    (floating : ∀ x, x < art.linked.cacheGlobalKinds.size + art.linked.globals.size →
      x ≠ g → (∀ i, i < count → ρ i ≠ x) → Floating R (some x))
    (cacheLift : ∀ {z k imp q}, hosted.adapted.wasmModule.imports[k]? = some imp →
      Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full HostedExhausted z k q →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z k q)
    (low : ∀ {a b}, R a b → heapBase ≤ a.host.runtime.heap.heapCursor)
    (disp : ∀ {a b}, R a b → a.host.closureDispatch = closureDispatch hosted.symbolic)
    (desc : ∀ {a b}, R a b → a.host.closureDescriptors = closureDescriptors hosted.symbolic)
    {j l : Nat} {imp : Wasm.ImportDecl} {q : Wasm.Program} {srcImp : Fir.Wasm.Import} {op : RuntimeOp}
    (hit : (Linker.table before art.linked c ρ).code j l q) (imported : hosted.adapted.wasmModule.imports[l]? = some imp)
    (srcAt : hosted.symbolic.imports[l]? = some srcImp) (key : srcImp.key = .runtime op)
    (one : (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    (target : FirTalos.callIndex? before (.runtime (Renaming.renOp (reference art.source) op)) = some l) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends
      ((Linker.table before art.linked c ρ).shape j) l q := by
  rcases one with core | ⟨name, kind, rfl⟩
  · have spec := FirTalos.Binary.ExternalResolve.runtimeCoreSpecAt success non alloc core hit target clean
    have valid := FirTalos.DecrementPass.valid_of_adapt hosted.adaptedFromSource
    have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ success
    have setter : setFrontierName ∈ art.linked.exports := by
      rw [exports.2.2.1]
      simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
    exact operation_of_coreOpSpec_poly (art := { art with source := hosted.symbolic }) (hosted := hosted) (d := d) (hSame := rfl)
      (hTables := tables) (resolved := resolved) (hStart := heap) (hExported := setter)
      (hShipped := by rw [descriptors]; exact compiled_ships success)
      (hBase := by show heapBase ≤ linkedReportFinish art.linked; rw [heap.finish]; decide)
      reading writing disp desc lift allocating imported srcAt key
      (coreOpSpec_routed valid srcAt key dispatch descriptors agree spec)
  · obtain ⟨hf, reuse, host, _, results, _⟩ := host_runtime_at_strict resolved imported srcAt key
    obtain rfl : hf = cacheSetFn name kind := by
      simp only [reusingFn?, hostFn?, reuseStep?] at reuse
      split at reuse
      · simpa using reuse.symm
      · cases reuse
    have single : imp.results.length = 1 := by simpa [RuntimeOp.signature] using results
    apply cacheLift imported
    cases object : kind.isObjectLike with
    | false => exact operation_cacheSet_scalar_placed d caches object recording target hit imported single host
    | true =>
      refine operation_cacheSet_object_placed success d caches marker object heap cacheWriting recording
        low (fun r => (desc r).trans descriptors) ?_ target hit imported single host
      intro x ordinal h mem made calls
      obtain ⟨front, inside, slots⟩ := floor_free floor heap mem made calls
      exact floating x inside front fun i lt =>
        slots i (Nat.lt_of_lt_of_le lt (Nat.le_trans small (Nat.le_of_eq (prepare_count _).symm)))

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
  have valid := FirTalos.DecrementPass.valid_of_adapt hosted.adaptedFromSource
  have refEq : reference hosted.symbolic = reference art.source := by
    funext n
    unfold reference
    rw [names]
  have tables : Renaming.Tables hosted.symbolic (prepare hosted.symbolic) (reference hosted.symbolic) := by
    have separate' : Renaming.Separate hosted.symbolic (reference hosted.symbolic) := by rw [refEq]; exact separate
    simpa only [Renaming.prepare_eq] using Renaming.tables_ren separate' valid
  refine runtime_operationAt success d non alloc caches marker floor heap resolved tables
    (fun n _ => congrFun refEq n) dispatch descriptors clean small reading.sized writing.sized
    (allocOpCallbacks_of_allocating (art := { art with source := hosted.symbolic }) allocating.sized)
    (fun _ o => o) writing.sized (Recording.sized hostedStoreRel_recording) ?_ (fun _ o => o)
    (fun r => Nat.le_trans r.rel.startBase r.rel.startLe) (fun r => r.rel.dispatchEq) (fun r => r.rel.descriptorsEq)
    hit imported srcAt key one target
  intro x inside front slots
  exact hostedStoreRel_floating (fun _ is => by cases is; exact inside) (fun _ is => by cases is; exact front)
    (fun _ is i _ lt => by cases is; exact slots i lt)

/-- **The operations of every compiled binary whose runtime imports are core or cache operations**, for the hosted module
of the source itself. There is one code, one placing of the globals and one frontier (`CoreCachePlaced`), and for the store
relation of their table every operation of the table holds. The constants of the source are not assumed to be absent.

What remains assumed: the hosted module is the source (`same`), which only holds without routed constants, since the
hosted module routes its exports (use `core_cache_operationAt` otherwise); the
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
