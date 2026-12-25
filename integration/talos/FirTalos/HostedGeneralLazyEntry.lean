import Batteries.Tactic.OpenPrivate
import FirTalos.ExportRoutingRefinementCache
import FirTalos.HostedGeneralCases

/-!
# Routed `closedLazy` public entry (`HostedGeneralLazyEntry.lean`)

Provides the public entry bridge for a routed `closedLazy` nullary export over
arbitrary `{reuse : Bool}` (both bump `reuse = false` and free-list reuse
`reuse = true` hosts):

1. **Initial store preservation & readiness:**
   - `initializeInstance_heap`, `initializeInstance_trace`,
     `initializeInstance_world`, `initializeInstance_descriptors`
   - `initializeInstance_ready` (`host.failure? = none`, reusing `InstanceImage.initialReady`)
   - `initializeInstance_clearFailure` (`clearFailure store = store`)
2. **Case 1 — Cold cache-miss entry (`entry_simStateRel_of_closedLazy_miss`):**
   - When `input.rt.globals.lookup entry = none`, executes the routed wrapper guard
     (`ExportRoutingRefinement.Slot.entry_miss_to_evaluator`) into the translated
     private evaluator (`RoutedLazyEvaluator`), constructing the exact initial
     `SimStateRel` with `GeneralFrameV2.cacheTop` on `st.sFrames`/`st.restWasm`
     (matching `general_meetsContract.initAndObs` and `generalFrameV2_cacheTop_return`).
   - All translated evaluator row facts are factored explicitly in `RoutedLazyEvaluator`
     so `ExportRoutingRefinement` discharges them cleanly at integration.
3. **Case 2 — Warm cache-hit entry (`entry_terminal_of_closedLazy_hit`):**
   - When `input.rt.globals.lookup entry = some v`, there is no `SimStateRel` code
     state because the routed guard immediately returns the cached global without
     entering the evaluator.
   - Proves the direct terminal source/target match (`target_closedLazy_hit_behaves`,
     `entry_terminal_of_closedLazy_hit`, `entry_refines_of_closedLazy_hit`,
     `entry_noExhaustion_of_closedLazy_hit`), yielding `SourceBehaves`, unique
     `TargetBehavior`, `ResultRel`, `Behavior.Refines`, and `NoExhaustion` over
     arbitrary `{reuse : Bool}` and arbitrary value representations (scalar, object,
     tagged, erased).
4. **Combined cold+warm dispatcher (`routed_closedLazy_refines_and_noExhaustion`):**
   - Composes Case 1 (`entry_simStateRel_of_closedLazy_miss` + `general_refines_artifact` /
     `general_noExhaustion`) and Case 2 (`entry_terminal_of_closedLazy_hit`) into a
     single branch-free interface over any `input.rt.globals`.
-/

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel hostHeapRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open FirTalos.ExportRoutingRefinement

open private initializeCacheSlot initializeCacheSlots initializationFailure from FirTalos.HostedCacheState

/-! ## 1. Initial Store Preservation & Readiness (`initializeInstance`) -/

private theorem initializeCacheSlot_preserves_runtime_fields
    (store : Wasm.Store Host) (index : Nat) (name : Name) (kind : AbiKind) (value : ConcreteValue) :
    (initializeCacheSlot store index name kind value).host.runtime.heap = store.host.runtime.heap ∧
    (initializeCacheSlot store index name kind value).host.runtime.trace = store.host.runtime.trace ∧
    (initializeCacheSlot store index name kind value).host.runtime.world = store.host.runtime.world ∧
    (initializeCacheSlot store index name kind value).host.closureDescriptors =
      store.host.closureDescriptors := by
  unfold initializeCacheSlot
  cases hDec : decodePhysicalLane kind (physicalOfLane value.toLaneValue) with
  | error err => simp [hDec, initializationFailure]
  | ok lane =>
      cases hWr : store.host.runtime.globals.write name kind lane with
      | error err => simp [hDec, hWr, initializationFailure]
      | ok globals => simp [hDec, hWr, writeWasmGlobal]

private theorem initializeCacheSlots_preserves_runtime_fields
    (ds : List (Name × AbiKind)) (caches : List (Name × ConcreteValue))
    (index : Nat) (store : Wasm.Store Host) :
    (initializeCacheSlots store ds caches index).host.runtime.heap = store.host.runtime.heap ∧
    (initializeCacheSlots store ds caches index).host.runtime.trace = store.host.runtime.trace ∧
    (initializeCacheSlots store ds caches index).host.runtime.world = store.host.runtime.world ∧
    (initializeCacheSlots store ds caches index).host.closureDescriptors =
      store.host.closureDescriptors := by
  induction ds generalizing index store with
  | nil => simp [initializeCacheSlots]
  | cons head rest ih =>
      rcases head with ⟨name, kind⟩
      unfold initializeCacheSlots
      by_cases hFail : store.host.failure?.isSome
      · simp [hFail]
      · simp only [hFail, Bool.false_eq_true, ↓reduceIte]
        cases hLook : caches.lookup name with
        | none => exact ih (index + 1) store
        | some val =>
            have hStep := initializeCacheSlot_preserves_runtime_fields store index name kind val
            have hTail := ih (index + 1) (initializeCacheSlot store index name kind val)
            exact ⟨hTail.1.trans hStep.1, hTail.2.1.trans hStep.2.1,
              hTail.2.2.1.trans hStep.2.2.1, hTail.2.2.2.trans hStep.2.2.2⟩

/-- `initializeInstance` preserves the concrete input heap verbatim. -/
theorem initializeInstance_heap
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.runtime.heap = init.state.mem := by
  have h := (initializeCacheSlots_preserves_runtime_fields
    (cacheDeclarations art.symbolic) init.state.caches 0 (entryStore art init externals)).1
  simpa [initializeInstance, entryStore] using h

/-- `initializeInstance` begins with an empty concrete external trace. -/
theorem initializeInstance_trace
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.runtime.trace = #[] := by
  have h := (initializeCacheSlots_preserves_runtime_fields
    (cacheDeclarations art.symbolic) init.state.caches 0 (entryStore art init externals)).2.1
  simpa [initializeInstance, entryStore, FirTalos.Concrete.initialStore,
    FirTalos.Concrete.initialHost] using h

/-- `initializeInstance` installs the caller's initial world. -/
theorem initializeInstance_world
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.runtime.world = init.world := by
  have h := (initializeCacheSlots_preserves_runtime_fields
    (cacheDeclarations art.symbolic) init.state.caches 0 (entryStore art init externals)).2.2.1
  simpa [initializeInstance, entryStore] using h

/-- `initializeInstance` carries the compiled module's closure descriptors. -/
theorem initializeInstance_descriptors
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.closureDescriptors =
      (ClosureTables.ofModule art.symbolic).descriptors := by
  have h := (initializeCacheSlots_preserves_runtime_fields
    (cacheDeclarations art.symbolic) init.state.caches 0 (entryStore art init externals)).2.2.2
  simpa [initializeInstance, entryStore, FirTalos.Concrete.initialStore,
    FirTalos.Concrete.initialHost, FirTalos.Concrete.closureDescriptors,
    ClosureTables.ofModule] using h

/-- `initializeInstance` has no pending host failure whenever an `InstanceImage`
witnesses its initialized slots (directly reusing `InstanceImage.initialReady`). -/
theorem initializeInstance_ready
    {art : HostedArtifact} {init : TargetInit} {externals : ConcreteExternalImpl}
    {am : AddrMap} {gs : List (Name × Spec.Value .bits32)}
    (image : InstanceImage art init am gs (initializeInstance art init externals)) :
    (initializeInstance art init externals).host.failure? = none :=
  image.initialReady

/-- A healthy initialized instance is a fixed point of `clearFailure`. -/
theorem initializeInstance_clearFailure
    {art : HostedArtifact} {init : TargetInit} {externals : ConcreteExternalImpl}
    {am : AddrMap} {gs : List (Name × Spec.Value .bits32)}
    (image : InstanceImage art init am gs (initializeInstance art init externals)) :
    clearFailure (initializeInstance art init externals) =
      initializeInstance art init externals := by
  have hReady : (initializeInstance art init externals).host.failure? = none :=
    image.initialReady
  unfold clearFailure
  cases hSt : initializeInstance art init externals with
  | mk globals globalIds functionIds mem extraMems memoryCaps memoryIds dataSegments
      tables tableIds elementSegments elementValues tagIds exns gcHeap host =>
      cases host with
      | mk rt disp desc app ext fail =>
          simp only [hSt] at hReady
          subst fail
          rfl

/-! ## 2. Source Entry Facts for Tier-1 Accepted `closedLazy` Declarations -/

/-- For any Tier-1 `Accepted` nullary declaration, `Spec.RC.certify` guarantees:
`mod.initOrder = []`, the entry is either `.simpleGround` or non-eager `.closedLazy`,
and its definition is `.code body` (nullary `.extern` entries are rejected). -/
theorem accepted_nullary_entry_facts
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[]) :
    mod.initOrder = [] ∧
    ((mod.metaOf entry).initClass = .simpleGround ∨
      ((mod.metaOf entry).initClass = .closedLazy ∧ (mod.metaOf entry).eager = false)) ∧
    ∃ body, decl.value = .code body := by
  have hMod : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  have hInitOrd : mod.initOrder = [] := (accepted_start accepted).2
  have hCert : ∃ p, Spec.RC.certify true .bits32 mod entry = .ok p := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith at accepted
    simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
    cases hC : Spec.RC.certify true .bits32 mod entry with
    | error _ => simp [hC] at accepted
    | ok p => exact ⟨p, rfl⟩
  obtain ⟨_, hCert⟩ := hCert
  unfold Spec.RC.certify at hCert
  cases hInit : Spec.RC.require (mod.initOrder = []) "initialization" with
  | error _ => simp [hInit, bind, Except.bind] at hCert
  | ok pInit =>
      simp only [hInit, bind, Except.bind] at hCert
      cases hGetD : Spec.RC.get (mod.program.findDecl? entry) "unknown entry" with
      | error _ => simp [hGetD] at hCert
      | ok pDecl =>
          simp only [hGetD] at hCert
          rcases pDecl with ⟨d', hFound'⟩
          have hDeclEq : d' = decl := Option.some.inj (hFound'.symm.trans found)
          subst d'
          cases hGetT : Spec.RC.get (ImpureType.ofExpr? decl.type) "entry type" with
          | error _ => simp [hGetT] at hCert
          | ok pTy =>
              simp only [hGetT] at hCert
              have hEmpty : decl.params.isEmpty = true := by simp [nullary]
              simp only [hEmpty, ↓reduceDIte] at hCert
              cases hKind : Spec.RC.require ((mod.metaOf entry).initClass = .simpleGround ∨
                  (mod.metaOf entry).initClass = .closedLazy ∧ (mod.metaOf entry).eager = false)
                  "initializer" with
              | error _ => simp [hKind] at hCert
              | ok pKind =>
                  simp only [hKind] at hCert
                  split at hCert
                  · cases hCert
                  · rename_i body hVal
                    exact ⟨hInitOrd, pKind.down, body, hVal⟩

/-- Under `Accepted`, a nullary `.closedLazy` entry is always non-eager and defined by `.code`. -/
theorem accepted_closedLazy_entry
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (lazy : (mod.metaOf entry).initClass = .closedLazy) :
    mod.initOrder = [] ∧ (mod.metaOf entry).eager = false ∧ ∃ body, decl.value = .code body := by
  obtain ⟨hInit, hClass, hBody⟩ := accepted_nullary_entry_facts accepted found nullary
  rcases hClass with hGround | ⟨_, hNotEager⟩
  · rw [lazy] at hGround; cases hGround
  · exact ⟨hInit, hNotEager, hBody⟩

/-- Under `Accepted` + `NoSimpleGround`, every nullary entry is non-eager `.closedLazy` `.code`. -/
theorem accepted_nullary_entry_of_noSimpleGround
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[]) :
    (mod.metaOf entry).initClass = .closedLazy ∧ (mod.metaOf entry).eager = false ∧
    ∃ body, decl.value = .code body := by
  obtain ⟨_, hClass, hBody⟩ := accepted_nullary_entry_facts accepted found nullary
  rcases hClass with hGround | ⟨hLazy, hNotEager⟩
  · have hMem : decl ∈ mod.program.decls := by
      simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
    have hName : decl.name = entry := by simpa using Array.find?_some found
    exact False.elim (noGround decl hMem (by rwa [hName]))
  · exact ⟨hLazy, hNotEager, hBody⟩

private theorem entryArgs_empty_of_nullary
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {input : SourceInput}
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base) :
    input.args = #[] := by
  obtain ⟨d', hLook, hInputs⟩ := entryArgs.params
  rw [found] at hLook
  cases hLook
  have hSize : input.args.size = 0 := by
    have hLen := hInputs.length
    simpa [nullary] using hLen.symm
  exact Array.eq_empty_of_size_eq_zero hSize

/-- Source warm cache hit for a public `.closedLazy` entry: in two steps,
`Spec.start` returns the cached value `v` with unchanged `input.rt` and empty frames
(for arbitrary result type `evalTy` — scalar, object, tagged, or erased). -/
theorem source_closedLazy_hit_atTwo
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {evalTy : ImpureType}
    {oracle : Spec.ExternalOracle .bits32} {input : SourceInput} {v : Spec.Value .bits32}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (hit : input.rt.globals.lookup entry = some v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
        .inr ⟨.ret v, [], input.rt⟩ := by
  have hArgsEmpty := entryArgs_empty_of_nullary found nullary entryArgs
  have hStep1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 1 = .inr ⟨.call entry #[], [], input.rt⟩ := by
    simp [Spec.atTime, Spec.step, Spec.advance, Spec.start, Spec.initNext,
      (accepted_start accepted).2, hArgsEmpty,
      Bind.bind, Except.bind, pure, Except.pure]
  have hStep2 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.call entry #[], [], input.rt⟩ = .inr ⟨.ret v, [], input.rt⟩ := by
    simp [Spec.step, Spec.advance, Spec.invoke, found, nullary, declTy, lazy, hit,
      Spec.bindParams, Spec.need, Spec.ensure, Bind.bind, Except.bind,
      pure, Except.pure]
  rw [Spec.atTime, hStep1]
  exact hStep2

/-- Source cold cache miss for a public `.closedLazy` entry: in two steps,
`Spec.start` enters the evaluator body `body` with empty environment, expected
result type `some evalTy`, and the top-level publication frame `[.cache entry]`. -/
theorem source_closedLazy_miss_atTwo
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code}
    {evalTy : ImpureType} {oracle : Spec.ExternalOracle .bits32} {input : SourceInput}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (miss : input.rt.globals.lookup entry = none) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
        .inr ⟨.code { env := [], result := some evalTy } body, [.cache entry], input.rt⟩ := by
  have hArgsEmpty := entryArgs_empty_of_nullary found nullary entryArgs
  obtain ⟨hInitOrd, hNotEager, _⟩ := accepted_closedLazy_entry accepted found nullary lazy
  have hStep1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 1 = .inr ⟨.call entry #[], [], input.rt⟩ := by
    simp [Spec.atTime, Spec.step, Spec.advance, Spec.start, Spec.initNext,
      hInitOrd, hArgsEmpty, Bind.bind, Except.bind, pure, Except.pure]
  have hNotIo : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := by decide
  have hStep2 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.call entry #[], [], input.rt⟩ =
        .inr ⟨.code { env := [], result := some evalTy } body, [.cache entry], input.rt⟩ := by
    simp [Spec.step, Spec.advance, Spec.invoke, found, nullary, declTy, lazy, hNotEager,
      hNotIo, miss, declCode, Spec.bindParams, Spec.need, Spec.ensure,
      Bind.bind, Except.bind, pure, Except.pure]
  rw [Spec.atTime, hStep1]
  exact hStep2

/-! ## 3. Routed `closedLazy` Public Entry & Translated Evaluator Row Interface -/

/-- Public routed cache-wrapper row for a `.closedLazy` export `entry`,
matching `ExportRoutingRefinement.Installed` (`publicRow` and `call` + `slotAt`).
Sufficient by itself for the warm cache-hit path (no evaluator body is entered
on a hit). -/
structure RoutedLazyEntry
    (mod : Spec.Module) (art : HostedArtifact) (expSym : HostedExport)
    (entry : Name) (s : ExportRoutingRefinement.Slot) : Prop where
  nameEq : s.name = entry
  slotRef : CacheSlotRef art entry s.slot s.kind s.mark
  publicRow : art.adapted.wasmModule.funcs[expSym.sourceIndex]? =
    some (s.entry art.adapted.wasmModule.imports.length)

/-- Explicit translated-evaluator row facts for the cold-miss path of a routed
`closedLazy` export. Factored cleanly so `ExportRoutingRefinement` discharges
every field at integration even when the private evaluator is installed under a
fresh alias name in `art.symbolic.functions`. -/
structure RoutedLazyEvaluator
    (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (decl : Spec.Decl) (body : Spec.Code)
    (s : ExportRoutingRefinement.Slot) where
  fnSym : Fir.Wasm.Function
  fnWasm : Wasm.Function
  evalRow : art.adapted.wasmModule.funcs[s.evaluator]? = some fnWasm
  lowered : lowerDeclWithClosureCandidates mod.program caches closureCands decl = .ok (some fnSym)
  effectiveKind : effectiveDeclarationResultKind? decl = some s.kind
  adapted : FirTalos.function art.symbolic fnSym = .ok fnWasm
  nodup : ((fnSym.params.toList ++ fnSym.locals.toList).map fun r => r.fst.name).Nodup
  validated : ∃ fl, checkInstructions (fnCheckContextWithLabels art.symbolic fnSym [])
    (some []) fnSym.body = .ok fl

/-! ## 4. Case 2: Public `closedLazy` Warm Cache-Hit Entry (Direct Terminal Match) -/

/-- Polymorphic `{reuse : Bool}` version of `rawAt_of_return`: a successful top-level
physical return uniquely determines `rawAtIn reuse`. -/
private theorem rawAtIn_of_return
    {reuse : Bool} {art : HostedArtifact} {expSym : HostedExport}
    {hosts : FirTalos.Concrete.ResolvedHosts} {store : Wasm.Store Host}
    {value : Wasm.Value} {f : Wasm.Function}
    (services : HostServices) (tgt : TargetOracle)
    (init : TargetInit) (cache : CacheProjection)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (row : art.adapted.wasmModule.funcs[expSym.sourceIndex]? = some f)
    {time : Nat} {finish : Wasm.Store Host}
    (returned : atTime (returnMachine cache (services.trap tgt) art.adapted.wasmModule hosts.env)
      (entryFrame store f init) time = .inr ⟨finish, .returning [value], []⟩)
    (raw : RawTargetBehavior) :
    rawAtIn reuse services tgt art expSym init store cache raw ↔
      raw = filterMapEvents (services.observe tgt) init.world (readReturn cache finish [value]) := by
  have actual : rawAtIn reuse services tgt art expSym init store cache
      (filterMapEvents (services.observe tgt) init.world (readReturn cache finish [value])) := by
    simp only [rawAtIn, resolved, row]
    refine ⟨_, TraceRuns.finite (n := time + 1 + 1) ?_, rfl⟩
    rw [atTime_succ, atTime_succ, returned]
    rfl
  exact ⟨fun h => rawAtIn_unique h actual, fun h => h.symm ▸ actual⟩

/-- On a warm cache hit (`input.rt.globals.lookup entry = some v`), the routed
public wrapper immediately returns the related concrete value `c` in 5+2 target
steps with unchanged heap, world, empty trace, and preserved `InstanceImage`,
uniformly over `{reuse : Bool}`. -/
theorem target_closedLazy_hit_behaves
    {reuse : Bool} {mod : Spec.Module} {art : HostedArtifact} {expSym : HostedExport}
    {hosts : FirTalos.Concrete.ResolvedHosts} {entry : Name}
    {s : ExportRoutingRefinement.Slot} {services : HostServices} {tgt : TargetOracle}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {v : Spec.Value .bits32}
    (routed : RoutedLazyEntry mod art expSym entry s)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hWorld : init.world = input.rt.world)
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (hHit : input.rt.globals.lookup entry = some v) :
    let store := initializeInstance art init (services.externals tgt)
    store.host.failure? = none ∧
    ∃ c : ConcreteValue,
      SpecValueRel am0 c v ∧
      PublishedSlot store entry s.slot s.kind c ∧
      ∀ out, (hostedModelIn reuse services).Behaves tgt art expSym init out ↔
        out = .terminates #[] input.rt.world
          ⟨⟨{ mem := init.state.mem, caches := readInstance art init store }, c⟩,
            init.hostAddrs⟩ := by
  let store := initializeInstance art init (services.externals tgt)
  have hReady : store.host.failure? = none := image.initialReady
  obtain ⟨c, hValRel, hWarm⟩ := image.slot_hit routed.slotRef.slotAt hHit
  refine ⟨hReady, c, hValRel, hWarm, ?_⟩
  let guard := s.entry art.adapted.wasmModule.imports.length
  have hGuardEmpty : (entryLocals guard init).values = [] := by
    simp [entryLocals, Wasm.Function.toLocals]
  have hNonzero : (1 : UInt32) ≠ 0 := by decide
  have hReturned : atTime (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) (entryFrame store guard init) 5 =
      .inr ⟨store, .returning [physicalOfLane c.toLaneValue], []⟩ :=
    s.entry_hit (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env (time := 0) (frames := []) (rest := [])
      (locals := entryLocals guard init) hGuardEmpty hNonzero hWarm.flag hWarm.value rfl
  have hRawIff : ∀ raw, rawAtIn reuse services tgt art expSym init store
      (readInstance art init) raw ↔
      raw = .terminates #[] input.rt.world
        ⟨{ mem := init.state.mem, caches := readInstance art init store }, c⟩ := by
    intro raw
    rw [rawAtIn_of_return services tgt init (readInstance art init) resolved
      routed.publicRow hReturned raw]
    have hHeap : store.host.runtime.heap = init.state.mem :=
      initializeInstance_heap art init (services.externals tgt)
    have hTr : store.host.runtime.trace = #[] :=
      initializeInstance_trace art init (services.externals tgt)
    have hW : store.host.runtime.world = init.world :=
      initializeInstance_world art init (services.externals tgt)
    simp [readReturn, returnedLane_physical, hHeap, hTr, hW, hWorld, filterMapEvents]
  have hNotFailed : store.host.failure?.isSome = false := by simp [hReady]
  intro out
  simp only [TargetModel.Behaves, hostedModelIn, instanceRunsIn]
  change (∃ raw, (if store.host.failure?.isSome then raw = .goesWrong #[]
      else rawAtIn reuse services tgt art expSym init store (readInstance art init) raw) ∧
      out = keepHost init raw) ↔ _
  simp only [hNotFailed, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨raw, hRaw, rfl⟩
    rw [(hRawIff raw).mp hRaw]
    rfl
  · rintro rfl
    exact ⟨_, (hRawIff _).mpr rfl, rfl⟩

/-- Immediate non-exhaustion for a warm `closedLazy` public cache hit (zero
allocations, terminates in 7 steps; needs no `FitsHeadroom` or `SmallRun`). -/
theorem entry_noExhaustion_of_closedLazy_hit
    {reuse : Bool} {mod : Spec.Module} {art : HostedArtifact} {expSym : HostedExport}
    {hosts : FirTalos.Concrete.ResolvedHosts} {entry : Name}
    {s : ExportRoutingRefinement.Slot} {services : HostServices} {tgt : TargetOracle}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {v : Spec.Value .bits32}
    (routed : RoutedLazyEntry mod art expSym entry s)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hWorld : init.world = input.rt.world)
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (hHit : input.rt.globals.lookup entry = some v)
    {tr : Array Observed} {w : Nat} {ev : ExhaustionWitness} :
    ¬ (hostedModelIn reuse services).Behaves tgt art expSym init (.exhausted tr w ev) := by
  obtain ⟨_, c, _, _, hBeh⟩ :=
    target_closedLazy_hit_behaves routed resolved hWorld image hHit
  intro hExh
  have hEq := (hBeh _).mp hExh
  cases hEq

/-- **Case 2 — Public `closedLazy` warm cache-hit terminal match (`entry_terminal_of_closedLazy_hit`):**
When `input.rt.globals.lookup entry = some v`, pairs the source two-step hit with the
target routed-wrapper hit, proving:
- initial host readiness (`host.failure? = none`),
- source termination with `v` and unchanged runtime,
- unique target termination with related `c` (`SpecValueRel am0 c v`),
- `ResultRel` via `InstanceImage.view` and `CacheView.result`,
- `Behavior.Refines` matching `general_refines_artifact`, and
- unconditional `NoExhaustion` over arbitrary `{reuse : Bool}`. -/
theorem entry_terminal_of_closedLazy_hit
    {reuse : Bool} {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    {evalTy : ImpureType} {art : HostedArtifact} {expSym : HostedExport}
    {abi : HostedAbi} {hosts : FirTalos.Concrete.ResolvedHosts}
    {s : ExportRoutingRefinement.Slot} {services : HostServices}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {v : Spec.Value .bits32}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (routed : RoutedLazyEntry mod art expSym entry s)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (legal : LegalInput mod entry (instanceSlots art) oracle
      (MemRel reuse (ClosureTables.ofModule art.symbolic)) HostedAbiMatches abi input)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (hHit : input.rt.globals.lookup entry = some v) :
    let store := initializeInstance art init (services.externals tgt)
    store.host.failure? = none ∧
    ∃ c : ConcreteValue,
      SpecValueRel am0 c v ∧
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
        (.terminates #[] input.rt.world ⟨input.rt, v, .owned, input.base⟩) ∧
      (∀ out, (hostedModelIn reuse services).Behaves tgt art expSym init out ↔
        out = .terminates #[] input.rt.world
          ⟨⟨{ mem := init.state.mem, caches := readInstance art init store }, c⟩,
            init.hostAddrs⟩) ∧
      ResultRel mod oracle (MemRel reuse (ClosureTables.ofModule art.symbolic))
        ⟨⟨{ mem := init.state.mem, caches := readInstance art init store }, c⟩, init.hostAddrs⟩
        ⟨input.rt, v, .owned, input.base⟩ ∧
      (∀ out, (hostedModelIn reuse services).Behaves tgt art expSym init out →
        ∃ sBeh,
          SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input sBeh ∧
          Behavior.Refines Eq
            (ResultRel mod oracle (MemRel reuse (ClosureTables.ofModule art.symbolic)))
            ((hostedModelIn reuse services).ValidCut tgt art expSym init) out sBeh) ∧
      (∀ tr w ev, ¬ (hostedModelIn reuse services).Behaves tgt art expSym init
        (.exhausted tr w ev)) := by
  let store := initializeInstance art init (services.externals tgt)
  obtain ⟨hReady, c, hValRel, _, hBeh⟩ :=
    target_closedLazy_hit_behaves routed resolved hWorld image hHit
  have hSrcAt2 := source_closedLazy_hit_atTwo (oracle := oracle)
    accepted found nullary legal.args declTy lazy hHit
  have hOwnedRet : Spec.Owned mod ⟨.ret v, [], input.rt⟩ [] Spec.noSlots input.base :=
    owned_return_of_accepted_any accepted legal.args legal.owned admissible hSrcAt2
  have hSrcBehRaw := source_of_owned_return legal.trace hSrcAt2 hOwnedRet
  have hPubEmpty : publicObservedTrace mod input.rt.trace = #[] := by
    simp [publicObservedTrace, legal.trace, Spec.publicTrace]
  have hSrcBeh : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
      (.terminates #[] input.rt.world ⟨input.rt, v, .owned, input.base⟩) := by
    simpa [hPubEmpty] using hSrcBehRaw
  have hView : CacheView (instanceSlots art) am0 input.rt.globals (readInstance art init store) :=
    image.view
  have hResRel : ResultRel mod oracle (MemRel reuse (ClosureTables.ofModule art.symbolic))
      ⟨⟨{ mem := init.state.mem, caches := readInstance art init store }, c⟩, init.hostAddrs⟩
      ⟨input.rt, v, .owned, input.base⟩ :=
    CacheView.result hView related.host (fun _ _ _ h => h) related.heap
      legal.caches hOwnedRet hValRel
  refine ⟨hReady, c, hValRel, hSrcBeh, hBeh, hResRel, ?_, ?_⟩
  · intro out hRun
    rw [(hBeh out).mp hRun]
    exact ⟨_, hSrcBeh, ⟨rfl, fun _ _ _ => rfl⟩, rfl, hResRel⟩
  · intro tr w ev hExh
    exact entry_noExhaustion_of_closedLazy_hit routed resolved hWorld image hHit hExh

/-- Exact per-input refinement statement matching `general_refines_artifact` for a
warm `closedLazy` cache hit. -/
theorem entry_refines_of_closedLazy_hit
    {reuse : Bool} {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    {evalTy : ImpureType} {art : HostedArtifact} {expSym : HostedExport}
    {abi : HostedAbi} {hosts : FirTalos.Concrete.ResolvedHosts}
    {s : ExportRoutingRefinement.Slot} {services : HostServices}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {v : Spec.Value .bits32}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (routed : RoutedLazyEntry mod art expSym entry s)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (legal : LegalInput mod entry (instanceSlots art) oracle
      (MemRel reuse (ClosureTables.ofModule art.symbolic)) HostedAbiMatches abi input)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (hHit : input.rt.globals.lookup entry = some v)
    {out : TargetBehavior}
    (run : (hostedModelIn reuse services).Behaves tgt art expSym init out) :
    ∃ sBeh,
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input sBeh ∧
      Behavior.Refines Eq
        (ResultRel mod oracle (MemRel reuse (ClosureTables.ofModule art.symbolic)))
        ((hostedModelIn reuse services).ValidCut tgt art expSym init) out sBeh :=
  (entry_terminal_of_closedLazy_hit accepted admissible found nullary declTy lazy
    routed resolved legal hWorld related image hHit).2.choose_spec.2.2.2.2.1 out run

/-! ## 5. Case 1: Public `closedLazy` Cold Cache-Miss Entry (`SimStateRel` + `cacheTop`) -/

/-- **Case 1 — Public `closedLazy` cold cache-miss entry (`entry_simStateRel_of_closedLazy_miss`):**
For ANY `{reuse : Bool}`, ANY `budgetGuard : Prop`, and ANY admissible `oracle`
(usable for BOTH Run 1 on the caller's oracle and Run 2 on the frugal oracle — no
`GenuineCaches` required!), when `input.rt.globals.lookup entry = none`, steps the
routed wrapper guard (`ExportRoutingRefinement.Slot.entry_miss_to_evaluator`) into
the translated evaluator body (`RoutedLazyEvaluator`) and builds the exact initial
`SimStateRel` with `GeneralFrameV2.cacheTop` on `st.sFrames`/`st.restWasm`. -/
noncomputable def entry_simStateRel_of_closedLazy_miss
    {reuse : Bool} {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    {body : Spec.Code} {evalTy : ImpureType} {art : HostedArtifact}
    {expSym : HostedExport} {hosts : FirTalos.Concrete.ResolvedHosts}
    {s : ExportRoutingRefinement.Slot} {services : HostServices}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureCands : Option (Array Spec.Decl)} {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (routed : RoutedLazyEntry mod art expSym entry s)
    (eval : RoutedLazyEvaluator mod art (cachedDeclarationNames mod.program) closureCands
      decl body s)
    (hTrace : input.rt.trace = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (rows : CacheRows mod art (cachedDeclarationNames mod.program))
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (hMiss : input.rt.globals.lookup entry = none) :
    SimStateRel mod entry art (ClosureTables.ofModule art.symbolic) hosts services oracle tgt
      (cachedDeclarationNames mod.program) closureCands
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program) closureCands)
      budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt))
        (s.entry art.adapted.wasmModule.imports.length) init)
      reuse := by
  let store := initializeInstance art init (services.externals tgt)
  let guard := s.entry art.adapted.wasmModule.imports.length
  have hChecked : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have hDeclName : decl.name = entry := by simpa using Array.find?_some found
  have hUniqueParams := checkedModule_declarationParams_nodup hChecked found
  obtain ⟨hParamOrder, hEvalCompiledRaw⟩ := regular_lower hUniqueParams declCode eval.lowered
  have hEvalCompiled : compileCode
      { program := mod.program
        localKinds := eval.fnSym.params.toList ++ eval.fnSym.locals.toList
        joins := []
        cachedDeclarations := cachedDeclarationNames mod.program
        closureCandidates? := closureCands } body = .ok eval.fnSym.body := by
    simpa [entryContext] using hEvalCompiledRaw
  obtain ⟨hEvalResults, hEvalRetSound⟩ :=
    lowerCode_effective_result_kind_sound declCode declTy eval.effectiveKind eval.lowered
  have hEmitEx : ∃ evalProg, instructions art.symbolic eval.fnSym [] eval.fnSym.body = .ok evalProg ∧
      eval.fnWasm.params = [] ∧ eval.fnWasm.results = [abiKind s.kind] ∧
      eval.fnWasm.body = evalProg ++ functionTerminal art.symbolic eval.fnSym := by
    have hAdapted := eval.adapted
    unfold FirTalos.function at hAdapted
    cases hEmit : instructions art.symbolic eval.fnSym [] eval.fnSym.body with
    | error err => simp [hEmit, bind, Except.bind] at hAdapted
    | ok evalProg =>
        simp only [hEmit, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdapted
        have hParamsNil : eval.fnSym.params.toList = [] := by
          have hMapNil : eval.fnSym.params.toList.map Prod.fst = [] := by
            simpa [nullary] using hParamOrder
          cases hP : eval.fnSym.params.toList with
          | nil => rfl
          | cons _ _ => simp [hP] at hMapNil
        refine ⟨evalProg, rfl, ?_, ?_, ?_⟩
        · rw [← hAdapted]; simp [hParamsNil]
        · rw [← hAdapted]; simp [hEvalResults]
        · rw [← hAdapted]
  let evalProg := hEmitEx.choose
  have hEmit : instructions art.symbolic eval.fnSym [] eval.fnSym.body = .ok evalProg :=
    hEmitEx.choose_spec.1
  have hWasmParams : eval.fnWasm.params = [] := hEmitEx.choose_spec.2.1
  have hWasmResults : eval.fnWasm.results = [abiKind s.kind] := hEmitEx.choose_spec.2.2.1
  have hWasmBody : eval.fnWasm.body = evalProg ++ functionTerminal art.symbolic eval.fnSym :=
    hEmitEx.choose_spec.2.2.2
  have hCold : EmptySlot store entry s.slot s.kind :=
    image.slot_miss routed.slotRef.slotAt hMiss
  have hTarget3 : atTime (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) (entryFrame store guard init) 3 =
      .inr ⟨store, .running (eval.fnWasm.toLocals [])
        (evalProg ++ functionTerminal art.symbolic eval.fnSym),
        [] ++ [.call 1 [] (entryLocals guard init) (cachePublishProg s.mark s.slot),
          .label 0 [] (cacheReadRetProg s.slot)]⟩ := by
    have hMissStep := s.entry_miss_to_evaluator (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env (start := entryFrame store guard init)
      (time := 0) (frames := []) (rest := []) (locals := entryLocals guard init)
      eval.evalRow hWasmParams hWasmResults hCold.flag rfl
    have hGuardEmpty : (entryLocals guard init).values = [] := by
      simp [entryLocals, Wasm.Function.toLocals]
    simpa [hWasmBody, hGuardEmpty, Slot.publish, Slot.read,
      cachePublishProg, cacheReadRetProg] using hMissStep
  have hSource2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
      .inr ⟨.code { env := [], result := some evalTy } body, [.cache entry], input.rt⟩ :=
    source_closedLazy_miss_atTwo accepted found nullary entryArgs declTy lazy declCode hMiss
  have hCheckBody : ∃ g, Spec.Check.code g body = .ok () := by
    obtain ⟨ty', g', hTy', _, hChk⟩ :=
      (Spec.checkModule_sound hChecked).typed.declarations decl hDeclMem
    rw [declCode] at hChk
    exact ⟨g', hChk⟩
  have hArgsRelEmpty : TraceRel (SpecValueRel am0)
      (#[] : Array ConcreteValue) (#[] : Array (Spec.Value .bits32)) :=
    ⟨rfl, fun i hi _ => by simp at hi⟩
  have hLocalImage : LocalImage am0 { env := [], result := some evalTy } (fun _ => True)
      eval.fnSym (eval.fnWasm.toLocals []) := by
    have hImg := callee_entry_locals (am := am0) (ty := evalTy) (cs := []) (bs := [])
      hParamOrder hUniqueParams (by simp [nullary]) hArgsRelEmpty eval.adapted
    have hImg' : Nonempty (LocalImage am0 { env := [], result := some evalTy }
        (fun _ => True) eval.fnSym (eval.fnWasm.toLocals [])) := by
      simpa [nullary, Fir.LeanIR.Spec.RC.pairs] using hImg
    exact Classical.choice hImg'
  have hKindSound : KindSound (eval.fnSym.params.toList ++ eval.fnSym.locals.toList)
      ({ env := [], result := some evalTy } : Spec.Scope .bits32) := by
    intro x v k hGet _
    simp [Spec.Scope.get, Spec.need] at hGet
  have hHygiene : ImpureHygiene.BinderNamesUnique
      (([] : List FVarId) ++ ([] : List FVarId) ++ ImpureHygiene.codeBinders body) := by
    have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
      (Spec.checkModule_sound hChecked).typed.hygiene decl hDeclMem
    have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
    simpa [ImpureHygiene.declBinders, ImpureHygiene.paramIds, nullary, declCode] using hBNU
  have hGuardEmpty : (entryLocals guard init).values = [] := by
    simp [entryLocals, Wasm.Function.toLocals]
  have hStackRel : GeneralFrameStackRel mod art (cachedDeclarationNames mod.program)
      closureCands (GeneralFrameV2 mod art (cachedDeclarationNames mod.program) closureCands)
      [.cache entry]
      [.call 1 [] (entryLocals guard init) (cachePublishProg s.mark s.slot),
       .label 0 [] (cacheReadRetProg s.slot)]
      am0 s.kind :=
    .custom (.cacheTop routed.slotRef hDeclMem hDeclName lazy declTy hGuardEmpty)
  have hStoreHeap : store.host.runtime.heap = init.state.mem :=
    initializeInstance_heap art init (services.externals tgt)
  have hStoreTrace : store.host.runtime.trace = #[] :=
    initializeInstance_trace art init (services.externals tgt)
  have hStoreWorld : store.host.runtime.world = init.world :=
    initializeInstance_world art init (services.externals tgt)
  have hStoreDesc : store.host.closureDescriptors =
      (ClosureTables.ofModule art.symbolic).descriptors :=
    initializeInstance_descriptors art init (services.externals tgt)
  have hStoreReady : clearFailure store = store :=
    initializeInstance_clearFailure image
  have hTraceRel : TraceRel Eq
      (store.host.runtime.trace.filterMap (services.observe tgt))
      (publicObservedTrace mod input.rt.trace) := by
    simp [hStoreTrace, hTrace, publicObservedTrace, Spec.publicTrace, TraceRel]
  have hHiddenWorld : ∀ (i : Nat), i ≤ store.host.runtime.trace.size →
      (∀ j, i ≤ j → (hj : j < store.host.runtime.trace.size) →
        services.observe tgt store.host.runtime.trace[j] = none) →
      (match i with
       | 0 => init.world
       | k + 1 =>
         match store.host.runtime.trace[k]? with
         | some e => e.worldAfter
         | none => init.world) = store.host.runtime.world := by
    intro i hi _
    rw [hStoreTrace] at hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact hStoreWorld.symm
  exact {
    n := 2
    time := 3
    decl := decl
    declBody := body
    fn := eval.fnSym
    labels := []
    joinsCtx := []
    checkLabels := []
    curFlow := eval.validated.choose
    sc := { env := [], result := some evalTy }
    body := body
    sFrames := [.cache entry]
    rt := input.rt
    am := am0
    store := store
    ls := eval.fnWasm.toLocals []
    code := eval.fnSym.body
    prog := evalProg
    outer := functionTerminal art.symbolic eval.fnSym
    curLabels := []
    restWasm := [.call 1 [] (entryLocals guard init) (cachePublishProg s.mark s.slot),
      .label 0 [] (cacheReadRetProg s.slot)]
    resTy := evalTy
    retKind := s.kind
    declMem := hDeclMem
    declCode := declCode
    lowered := eval.lowered
    results := hEvalResults
    bodySub := .refl body
    checkCode := hCheckBody
    declTy := declTy
    resEq := rfl
    retSound := hEvalRetSound
    compiled := hEvalCompiled
    emitted := hEmit
    validated := eval.validated.choose_spec
    nodup := eval.nodup
    image := hLocalImage
    emptyStack := by simp [Wasm.Function.toLocals]
    kindSound := hKindSound
    hygiene := hHygiene
    labelStack := .nil
    stackRel := hStackRel
    sourceAt := hSource2
    traceRel := hTraceRel
    worldEq := hStoreWorld.trans hWorld
    hiddenWorld := hHiddenWorld
    cachesRel := image
    cacheLayout := rows.withPolicy noGround
    genuineLift := fun hGen0 hPres =>
      genuineLift_of_atTime accepted entryArgs owned admissible hSource2 hGen0 hPres
    amExt := .refl am0
    heapRel := by simpa [hStoreHeap] using related.heap
    descriptors := hStoreDesc
    ready := hStoreReady
    chargeKeep := fun _ hBudget => by simpa [hStoreHeap] using hBudget
    targetAt := hTarget3
  }

/-- The `SimStateRel` constructed by `entry_simStateRel_of_closedLazy_miss` sits on
top of the exact `GeneralFrameV2.cacheTop` frame shape (`[.cache entry]`). -/
theorem entry_simStateRel_of_closedLazy_miss_frames
    {reuse : Bool} {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    {body : Spec.Code} {evalTy : ImpureType} {art : HostedArtifact}
    {expSym : HostedExport} {hosts : FirTalos.Concrete.ResolvedHosts}
    {s : ExportRoutingRefinement.Slot} {services : HostServices}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureCands : Option (Array Spec.Decl)} {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (routed : RoutedLazyEntry mod art expSym entry s)
    (eval : RoutedLazyEvaluator mod art (cachedDeclarationNames mod.program) closureCands
      decl body s)
    (hTrace : input.rt.trace = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (rows : CacheRows mod art (cachedDeclarationNames mod.program))
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (hMiss : input.rt.globals.lookup entry = none) :
    let st0 := entry_simStateRel_of_closedLazy_miss (hosts := hosts) (services := services)
      (oracle := oracle) (tgt := tgt) (budgetGuard := budgetGuard)
      accepted noGround admissible found nullary declTy lazy declCode routed eval
      hTrace entryArgs owned hWorld related rows image hMiss
    st0.sFrames = [.cache entry] ∧
    st0.restWasm =
      [.call 1 [] (entryLocals (s.entry art.adapted.wasmModule.imports.length) init)
          (cachePublishProg s.mark s.slot),
       .label 0 [] (cacheReadRetProg s.slot)] := by
  exact ⟨rfl, rfl⟩

/-! ## 6. Combined Cold + Warm Routed `closedLazy` Public Entry Dispatcher -/

/-- Unified per-input refinement for a routed `closedLazy` public export covering
BOTH warm cache hits (`entry_refines_of_closedLazy_hit`, no evaluator entered) AND
cold cache misses (`entry_simStateRel_of_closedLazy_miss` + `general_refines_artifact`),
uniformly over `{reuse : Bool}`! -/
theorem routed_closedLazy_refines
    {reuse : Bool} {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    {body : Spec.Code} {evalTy : ImpureType} {art : HostedArtifact}
    {expSym : HostedExport} {abi : HostedAbi} {hosts : FirTalos.Concrete.ResolvedHosts}
    {s : ExportRoutingRefinement.Slot} {services : HostServices}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureCands : Option (Array Spec.Decl)} {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (routed : RoutedLazyEntry mod art expSym entry s)
    (eval : RoutedLazyEvaluator mod art (cachedDeclarationNames mod.program) closureCands
      decl body s)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (ordinary : OrdinaryTraps (services.trap tgt))
    (trapTrace : TrapPreservesTrace (services.trap tgt))
    (legal : LegalInput mod entry (instanceSlots art) oracle
      (MemRel reuse (ClosureTables.ofModule art.symbolic)) HostedAbiMatches abi input)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (rows : CacheRows mod art (cachedDeclarationNames mod.program))
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (openObsOnMiss : input.rt.globals.lookup entry = none →
      OpenStepObligations mod entry art (ClosureTables.ofModule art.symbolic)
        hosts services oracle tgt (cachedDeclarationNames mod.program) closureCands
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program) closureCands)
        budgetGuard input init am0
        (entryFrame (initializeInstance art init (services.externals tgt))
          (s.entry art.adapted.wasmModule.imports.length) init) reuse)
    {out : TargetBehavior}
    (run : (hostedModelIn reuse services).Behaves tgt art expSym init out) :
    ∃ sBeh,
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input sBeh ∧
      Behavior.Refines Eq
        (ResultRel mod oracle (MemRel reuse (ClosureTables.ofModule art.symbolic)))
        ((hostedModelIn reuse services).ValidCut tgt art expSym init) out sBeh := by
  cases hLook : input.rt.globals.lookup entry with
  | some v =>
      exact entry_refines_of_closedLazy_hit accepted admissible found nullary declTy lazy
        routed resolved legal hWorld related image hLook run
  | none =>
      let st0 := entry_simStateRel_of_closedLazy_miss (hosts := hosts) (services := services)
        (oracle := oracle) (tgt := tgt) (budgetGuard := budgetGuard)
        accepted noGround admissible found nullary declTy lazy declCode routed eval
        legal.trace legal.args legal.owned hWorld related rows image hLook
      exact general_refines_artifact art expSym abi accepted admissible resolved
        routed.publicRow services tgt ordinary trapTrace legal related image.initialReady
        st0 (openObsOnMiss hLook) run

/-- Unified per-input non-exhaustion for a routed `closedLazy` public export covering
BOTH warm cache hits (unconditional, zero allocations) AND cold cache misses
(`entry_simStateRel_of_closedLazy_miss` + `general_noExhaustion`), uniformly over
`{reuse : Bool}`! -/
theorem routed_closedLazy_noExhaustion
    {reuse : Bool} {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    {body : Spec.Code} {evalTy : ImpureType} {art : HostedArtifact}
    {expSym : HostedExport} {hosts : FirTalos.Concrete.ResolvedHosts}
    {s : ExportRoutingRefinement.Slot} {services : HostServices}
    {frugalOracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureCands : Option (Array Spec.Decl)} {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (admissible : Spec.ExternalOracle.Admissible mod frugalOracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (routed : RoutedLazyEntry mod art expSym entry s)
    (eval : RoutedLazyEvaluator mod art (cachedDeclarationNames mod.program) closureCands
      decl body s)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hTrace : input.rt.trace = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (rows : CacheRows mod art (cachedDeclarationNames mod.program))
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (hGuard : budgetGuard)
    (hWithin : WithinCharge init.state.mem input.rt.heap)
    (hSmall : SmallRun mod frugalOracle entry input)
    (openObsOnMiss : input.rt.globals.lookup entry = none →
      OpenStepObligations mod entry art (ClosureTables.ofModule art.symbolic)
        hosts services frugalOracle tgt (cachedDeclarationNames mod.program) closureCands
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program) closureCands)
        budgetGuard input init am0
        (entryFrame (initializeInstance art init (services.externals tgt))
          (s.entry art.adapted.wasmModule.imports.length) init) reuse)
    {tr : Array Observed} {w : Nat} {ev : ExhaustionWitness}
    (noExhaustOnSourceFault :
      ∀ {faultN : Nat} {faultTr : Array (Spec.Event .bits32)},
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) frugalOracle
          (Spec.start mod entry input.args input.rt) faultN = .inl (.goesWrong faultTr) →
        ¬ (hostedModelIn reuse services).Behaves tgt art expSym init (.exhausted tr w ev))
    (exhausted : (hostedModelIn reuse services).Behaves tgt art expSym init (.exhausted tr w ev)) :
    False := by
  cases hLook : input.rt.globals.lookup entry with
  | some v =>
      exact entry_noExhaustion_of_closedLazy_hit routed resolved hWorld image hLook exhausted
  | none =>
      let st0 := entry_simStateRel_of_closedLazy_miss (hosts := hosts) (services := services)
        (oracle := frugalOracle) (tgt := tgt) (budgetGuard := budgetGuard)
        accepted noGround admissible found nullary declTy lazy declCode routed eval
        hTrace entryArgs owned hWorld related rows image hLook
      exact general_noExhaustion art expSym accepted admissible resolved routed.publicRow
        services tgt hTrace entryArgs owned hGuard hWithin hSmall image.initialReady
        st0 (openObsOnMiss hLook) noExhaustOnSourceFault exhausted

end FirTalos.HostedSteps
