import FirTalos.HostedCacheState

/-!
# One-slot cache initialization image

These lemmas follow the production adapter layout through instance setup and
the subsequent cache projection. The caller may supply any other cache names;
only the declaration named by the single module slot is consumed.
-/

namespace FirTalos.HostedSteps

open Lean
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete

open private initializeCacheSlot initializeCacheSlots readDeclaredCaches readDeclaredCachesFrom from
  FirTalos.HostedCacheState

/-- The source-side facts for a module with one generated lazy-cache slot. -/
def SingleCacheDeclaration (art : HostedArtifact) (name : Name) (kind : AbiKind) : Prop :=
  art.symbolic.initializers = #[name] ∧
    (art.symbolic.callSignature? (.declaration name)).bind (·.results[0]?) = some kind

theorem singleCacheDeclaration_cacheDeclarations
    {art : HostedArtifact} {name : Name} {kind : AbiKind}
    (single : SingleCacheDeclaration art name kind) :
    cacheDeclarations art.symbolic = [(name, kind)] := by
  rcases single with ⟨initializers, signature⟩
  unfold cacheDeclarations
  have initializerList : art.symbolic.initializers.toList = [name] := by
    simp [initializers]
  rw [initializerList]
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases call : art.symbolic.callSignature? (.declaration name) with
  | none => simp [call] at signature
  | some found =>
      cases result : found.results[0]? with
      | none => simp [call, result] at signature
      | some foundKind =>
          have kindEq : foundKind = kind := by simpa [call, result] using signature
          subst foundKind
          simp [result]

theorem singleCacheDeclaration_cacheGlobalKinds
    {art : HostedArtifact} {name : Name} {kind : AbiKind}
    (single : SingleCacheDeclaration art name kind) :
    art.symbolic.cacheGlobalKinds = #[.uint32, kind] := by
  rcases single with ⟨initializers, signature⟩
  unfold Fir.Wasm.Module.cacheGlobalKinds
  rw [initializers]
  cases call : art.symbolic.callSignature? (.declaration name) with
  | none => simp [call] at signature
  | some found =>
      cases result : found.results[0]? with
      | none => simp [call, result] at signature
      | some foundKind =>
          have kindEq : foundKind = kind := by simpa [call, result] using signature
          subst foundKind
          simp [call, result]

private theorem entryStore_global_layout
    {art : HostedArtifact} :
    art.adapted.wasmModule.globals = globalDecls art.symbolic := by
  obtain ⟨functions, _, targetEq⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout art.adaptedFromSource
  rw [targetEq]

private theorem entryStore_one_slot_flag
    {art : HostedArtifact} {init : Fir.Compiler.Contract.TargetInit}
    {externals : ConcreteExternalImpl} {name : Name} {kind : AbiKind}
    (single : SingleCacheDeclaration art name kind) :
    (entryStore art init externals).globals.globals[0]? = some (.i32 0) := by
  have globalLayout := entryStore_global_layout (art := art)
  have kinds := singleCacheDeclaration_cacheGlobalKinds single
  change (art.adapted.wasmModule.globals.map (·.init))[0]? = some (.i32 0)
  rw [globalLayout]
  simp [FirTalos.globalDecls, kinds, FirTalos.zeroValue, FirTalos.abiKind,
    FirTalos.valueType, Fir.Wasm.AbiKind.valueType]

private theorem entryStore_one_slot_value
    {art : HostedArtifact} {init : Fir.Compiler.Contract.TargetInit}
    {externals : ConcreteExternalImpl} {name : Name} {kind : AbiKind}
    (single : SingleCacheDeclaration art name kind) :
    (entryStore art init externals).globals.globals[1]? =
      some (FirTalos.zeroValue kind) := by
  have globalLayout := entryStore_global_layout (art := art)
  have kinds := singleCacheDeclaration_cacheGlobalKinds single
  change (art.adapted.wasmModule.globals.map (·.init))[1]? =
    some (FirTalos.zeroValue kind)
  rw [globalLayout]
  simp [FirTalos.globalDecls, kinds, FirTalos.zeroValue, FirTalos.abiKind,
    FirTalos.valueType, Fir.Wasm.AbiKind.valueType]

private theorem entryStore_one_slot_host_uninitialized
    {art : HostedArtifact} {init : Fir.Compiler.Contract.TargetInit}
    {externals : ConcreteExternalImpl} {name : Name} {kind : AbiKind}
    (single : SingleCacheDeclaration art name kind) :
    (entryStore art init externals).host.runtime.globals.find? name =
      some { name, kind, value? := none } := by
  simp [entryStore, Concrete.initialStore, Concrete.initialHost,
    singleCacheDeclaration_cacheDeclarations single, ConcreteGlobals.declare,
    ConcreteGlobals.find?]

/-- A cold one-slot instance starts with a clear physical flag, the adapter's
zero value lane, and an uninitialized typed host slot. Every other caller
cache entry remains visible to `readInstance` in its original order. -/
theorem initializeInstance_one_slot_cold
    {art : HostedArtifact} {init : Fir.Compiler.Contract.TargetInit}
    {externals : ConcreteExternalImpl} {name : Name} {kind : AbiKind}
    (single : SingleCacheDeclaration art name kind)
    (miss : init.state.caches.lookup name = none) :
    let store := initializeInstance art init externals
    store.globals.globals[0]? = some (.i32 0) ∧
      store.globals.globals[1]? = some (FirTalos.zeroValue kind) ∧
      store.host.runtime.globals.find? name =
        some { name, kind, value? := none } ∧
      store.host.runtime.heap = init.state.mem ∧
      store.host.runtime.world = init.world ∧
      store.host.runtime.trace = #[] ∧
      store.host.failure? = none ∧
      (readInstance art init store) =
        init.state.caches.filter fun cache => cache.1 ≠ name := by
  dsimp only
  have declarations := singleCacheDeclaration_cacheDeclarations single
  have initialized :
      initializeInstance art init externals = entryStore art init externals := by
    unfold initializeInstance
    rw [declarations]
    have healthy : (entryStore art init externals).host.failure?.isSome = false := by
      rfl
    simp [initializeCacheSlots, miss, healthy]
  rw [initialized]
  have projection :
      readInstance art init (entryStore art init externals) =
        init.state.caches.filter fun cache => cache.1 ≠ name := by
    simp [readInstance, declarations, readDeclaredCaches, readDeclaredCachesFrom,
      entryStore_one_slot_flag single]
  exact ⟨entryStore_one_slot_flag single,
    entryStore_one_slot_value single,
    entryStore_one_slot_host_uninitialized single,
    rfl, rfl, rfl, rfl, projection⟩

/-- A physical lane whose Wasm value type matches the concrete scalar value's
lane is decoded without changing its bits. -/
theorem decodePhysicalLane_physicalOfConcreteValue
    {kind : AbiKind} {value : ConcreteValue}
    (compatible : kind.valueType = value.toLaneValue.valueType) :
    decodePhysicalLane kind (physicalOfLane value.toLaneValue) =
      .ok value.toLaneValue := by
  cases value <;> cases kind <;>
    simp_all [decodePhysicalLane, physicalOfLane, ConcreteValue.toLaneValue,
      LaneValue.valueType, Fir.Wasm.AbiKind.valueType,
      Fir.Wasm.Concrete.Word32.ofUInt32_ofNat_value]

/-- Readout from the actual one-slot physical global pair. This projection
lemma is independent of how the pair was installed, so cache publication
steps can compose with it directly. -/
theorem readInstance_one_slot_of_globals
    {art : HostedArtifact} {init : Fir.Compiler.Contract.TargetInit}
    {store : Wasm.Store Host} {name : Name} {kind : AbiKind}
    {physical : Wasm.Value} {value : ConcreteValue}
    (single : SingleCacheDeclaration art name kind)
    (flag : store.globals.globals[0]? = some (.i32 1))
    (valueGlobal : store.globals.globals[1]? = some physical)
    (decoded : returnedLane physical = some value) :
    readInstance art init store =
      (name, value) :: init.state.caches.filter fun cache => cache.1 ≠ name := by
  have declarations := singleCacheDeclaration_cacheDeclarations single
  simp [readInstance, declarations, readDeclaredCaches, readDeclaredCachesFrom,
    flag, valueGlobal, decoded]

private theorem persistGlobalValue_of_scalar
    {state} {kind : AbiKind}
    {value : LaneValue} {descriptors : ClosureDescriptorTable}
    (scalar : kind.isScalar = true) :
    persistGlobalValue state kind value descriptors = .ok state := by
  cases kind <;> simp_all [AbiKind.isScalar, persistGlobalValue]
  all_goals rfl

/-- A scalar cache publication updates the typed host slot and returns the
same physical lane. It preserves the caller heap, world, trace, external
configuration, and Wasm globals. The host failure field is clear on return,
matching `cacheSetStep`'s initial `clearFailure` operation. -/
theorem cacheSetStep_scalar
    {store : Wasm.Store Host} {name : Name} {kind : AbiKind}
    {value : ConcreteValue}
    (slot : store.host.runtime.globals.find? name =
      some { name, kind, value? := none })
    (scalar : kind.isScalar = true)
    (compatible : kind.valueType = value.toLaneValue.valueType)
    (_healthy : store.host.failure? = none) :
    ∃ after,
      cacheSetStep name kind store [physicalOfLane value.toLaneValue] =
        .Return [physicalOfLane value.toLaneValue] after ∧
      after.host.runtime.globals.read name kind = .ok value.toLaneValue ∧
      after.host.runtime.heap = store.host.runtime.heap ∧
      after.host.runtime.world = store.host.runtime.world ∧
      after.host.runtime.trace = store.host.runtime.trace ∧
      after.host.failure? = none ∧
      after.globals = store.globals ∧
      after.host.externals = store.host.externals ∧
      after.host.closureDispatch = store.host.closureDispatch ∧
      after.host.closureDescriptors = store.host.closureDescriptors := by
  let lane := value.toLaneValue
  let physical := physicalOfLane lane
  have decoded : decodePhysicalLane kind physical = .ok lane := by
    exact decodePhysicalLane_physicalOfConcreteValue compatible
  obtain ⟨updatedGlobals, globalsWrite, updatedSlot, _frame⟩ :=
    ConcreteGlobals.write_of_find (value := lane) slot rfl
  have heapWrite :
      persistGlobalValue store.host.runtime.heap kind lane
        store.host.closureDescriptors = .ok store.host.runtime.heap :=
    persistGlobalValue_of_scalar scalar
  let updatedRuntime := { store.host.runtime with globals := updatedGlobals }
  have runtimeWrite :
      store.host.runtime.writeGlobal name kind lane store.host.closureDescriptors =
        .ok updatedRuntime := by
    simp [ConcreteRuntimeState.writeGlobal, heapWrite, globalsWrite, updatedRuntime]
    rfl
  let after := replaceRuntime store updatedRuntime
  have updatedRead : after.host.runtime.globals.read name kind = .ok lane := by
    have found : after.host.runtime.globals.find? name =
        some { name, kind, value? := some lane } := by
      simpa [after, replaceRuntime, clearFailure, updatedRuntime] using updatedSlot
    exact ConcreteGlobals.read_of_find found rfl rfl
  refine ⟨after, ?_, updatedRead, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cacheSetStep, lane, physical, decoded, runtimeWrite, after,
      replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure, updatedRuntime]
  · simp [after, replaceRuntime, clearFailure, updatedRuntime]
  · simp [after, replaceRuntime, clearFailure, updatedRuntime]
  · simp [after, replaceRuntime, clearFailure]
  · rfl
  · rfl
  · rfl
  · rfl

/-- A warm one-slot instance installs the typed host value, writes the exact
physical lane and initialized flag, and projects the value before every
caller-provided cache whose name is not this slot. -/
theorem initializeInstance_one_slot_warm
    {art : HostedArtifact} {init : Fir.Compiler.Contract.TargetInit}
    {externals : ConcreteExternalImpl} {name : Name} {kind : AbiKind}
    {value : ConcreteValue}
    (single : SingleCacheDeclaration art name kind)
    (hit : init.state.caches.lookup name = some value)
    (compatible : kind.valueType = value.toLaneValue.valueType) :
    let store := initializeInstance art init externals
    store.globals.globals[0]? = some (.i32 1) ∧
      store.globals.globals[1]? = some (physicalOfLane value.toLaneValue) ∧
      store.host.runtime.globals.read name kind = .ok value.toLaneValue ∧
      store.host.runtime.heap = init.state.mem ∧
      store.host.runtime.world = init.world ∧
      store.host.runtime.trace = #[] ∧
      store.host.failure? = none ∧
      (readInstance art init store) =
        (name, value) :: init.state.caches.filter fun cache => cache.1 ≠ name := by
  dsimp only
  have declarations := singleCacheDeclaration_cacheDeclarations single
  have decoded := decodePhysicalLane_physicalOfConcreteValue compatible
  let base := entryStore art init externals
  let typedGlobals : ConcreteGlobals := [{ name, kind, value? := some value.toLaneValue }]
  let typedSlot : ConcreteGlobalSlot := { name, kind, value? := some value.toLaneValue }
  let typedRuntime := { base.host.runtime with globals := typedGlobals }
  let typedStore := { base with host := { base.host with runtime := typedRuntime } }
  let valueStore := writeWasmGlobal typedStore 1 (physicalOfLane value.toLaneValue)
  let finalStore := writeWasmGlobal valueStore 0 (.i32 1)
  have baseGlobals : base.host.runtime.globals = [{ name, kind, value? := none }] := by
    simp [base, entryStore, Concrete.initialStore, Concrete.initialHost, declarations,
      ConcreteGlobals.declare]
  have hostWrite : base.host.runtime.globals.write name kind value.toLaneValue =
      .ok typedGlobals := by
    rw [baseGlobals]
    simp [typedGlobals, ConcreteGlobals.write]
  have initialized :
      initializeInstance art init externals = finalStore := by
    unfold initializeInstance
    rw [declarations]
    have healthy : base.host.failure?.isSome = false := by
      rfl
    change initializeCacheSlots base [(name, kind)] init.state.caches 0 = finalStore
    simp [initializeCacheSlots, initializeCacheSlot, healthy, hit, decoded,
      hostWrite, finalStore, valueStore, typedStore, typedRuntime, typedGlobals,
      Bool.false_eq_true]
  rw [initialized]
  have initialFlag := entryStore_one_slot_flag (init := init)
    (externals := externals) single
  have initialValue := entryStore_one_slot_value (init := init)
    (externals := externals) single
  have typedInitialValue : typedStore.globals.globals[1]? =
      some (FirTalos.zeroValue kind) := by
    simpa [typedStore, base] using initialValue
  have typedInitialFlag : typedStore.globals.globals[0]? = some (.i32 0) := by
    simpa [typedStore, base] using
      entryStore_one_slot_flag (init := init) (externals := externals) single
  have valueWritten : valueStore.globals.globals[1]? =
      some (physicalOfLane value.toLaneValue) := by
    exact writeWasmGlobal_get_self typedInitialValue
  have flagBefore : valueStore.globals.globals[0]? = some (.i32 0) := by
    rw [writeWasmGlobal_get_ne (written := 1) (read := 0) (by omega)]
    exact typedInitialFlag
  have flagWritten : finalStore.globals.globals[0]? = some (.i32 1) := by
    simpa [finalStore] using writeWasmGlobal_get_self flagBefore
  have valueFinal : finalStore.globals.globals[1]? =
      some (physicalOfLane value.toLaneValue) := by
    rw [writeWasmGlobal_get_ne (written := 0) (read := 1) (by omega)]
    exact valueWritten
  have hostRead : finalStore.host.runtime.globals.read name kind =
      .ok value.toLaneValue := by
    change typedGlobals.read name kind = .ok value.toLaneValue
    have typedFind : typedGlobals.find? name =
        some typedSlot := by
      simp [typedGlobals, typedSlot, ConcreteGlobals.find?]
    exact ConcreteGlobals.read_of_find typedFind rfl rfl
  have projection :
      readInstance art init finalStore =
        (name, value) :: init.state.caches.filter fun cache => cache.1 ≠ name := by
    simp [readInstance, declarations, readDeclaredCaches, readDeclaredCachesFrom,
      finalStore, valueFinal, flagWritten, returnedLane_physical]
  exact ⟨flagWritten, valueFinal, hostRead, rfl, rfl, rfl, rfl, projection⟩

end FirTalos.HostedSteps
