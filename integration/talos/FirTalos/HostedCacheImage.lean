module

public import FirTalos.HostedCacheState
import all FirTalos.HostedCacheState

/-!
# One-slot cache initialization image

These lemmas follow the production adapter layout through instance setup and
the subsequent cache projection. The caller may supply any other cache names;
only the declaration named by the single module slot is consumed.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete

open FirTalos.HostedSteps (initializeCacheSlot)
open FirTalos.HostedSteps (initializeCacheSlots readDeclaredCaches readDeclaredCachesFrom)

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

end FirTalos.HostedSteps
