import FirBlueprint.Targets.UnifiedFragmentPreservationCore

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CoreFragment (AllObjectFields)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private FirBlueprint.Targets.UnifiedFragment.fieldsAfterSet
  FirBlueprint.Targets.UnifiedFragment.fieldsAfterIncrement
  FirBlueprint.Targets.UnifiedFragment.fieldsAfterFold
  FirBlueprint.Targets.UnifiedFragment.findOfLive
  from FirBlueprint.Targets.UnifiedFragmentPreservationCore

private theorem fieldsAfterRetain {before after : RuntimeState} {value : Value}
    (fields : AllObjectFields before) (retained : retainOwnedValue before value = .ok after) :
    AllObjectFields after := by
  cases value with
  | object ref =>
    cases ref with
    | heap location =>
      exact FirBlueprint.Targets.UnifiedFragment.fieldsAfterIncrement fields
        (object := .object (.heap location)) (amount := 1) retained
    | tagged _ =>
      cases retained
      exact fields
  | _ =>
    cases retained
    exact fields

/-- Consuming a closure application preserves `AllObjectFields` across all
ownership cases: persistent closures, exclusive closure release, and shared
closure capture retention. -/
theorem allObjectFields_takeClosureApplication
    {before after : RuntimeState} {location : Location} {function : Name}
    {arity : Nat} {captures : Array Value}
    (fields : AllObjectFields before)
    (semanticOperation :
      Fir.LeanIR.Impure.takeClosureApplication before location =
        .ok (after, function, arity, captures)) :
    AllObjectFields after := by
  unfold Fir.LeanIR.Impure.takeClosureApplication at semanticOperation
  cases hit : getLiveCell before location with
  | error _ =>
    simp [hit, Bind.bind, Except.bind] at semanticOperation
  | ok cell =>
    have found := FirBlueprint.Targets.UnifiedFragment.findOfLive hit
    simp only [hit, Bind.bind, Except.bind] at semanticOperation
    rcases cell with ⟨object, rc, persistent, live⟩
    cases object with
    | closure fn a fixed =>
      dsimp only at semanticOperation
      split at semanticOperation
      · cases semanticOperation
        exact fields
      split at semanticOperation
      · cases semanticOperation
      split at semanticOperation
      · cases set : setCell before location
            { object := .closure fn a fixed, rc := 0, persistent, live := false } with
        | error _ =>
          simp [set] at semanticOperation
        | ok middle =>
          simp only [set, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at semanticOperation
          obtain ⟨rfl, _, _, _⟩ := semanticOperation
          exact FirBlueprint.Targets.UnifiedFragment.fieldsAfterSet fields found (by rfl) set
      · cases set : setCell before location
            { object := .closure fn a fixed, rc := rc - 1, persistent, live } with
        | error _ =>
          simp [set] at semanticOperation
        | ok middle =>
          simp only [set] at semanticOperation
          have kept : AllObjectFields middle :=
            FirBlueprint.Targets.UnifiedFragment.fieldsAfterSet fields found (by rfl) set
          cases retained : fixed.foldlM (init := middle) retainOwnedValue with
          | error _ =>
            simp [retained] at semanticOperation
          | ok post =>
            simp only [retained, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at semanticOperation
            obtain ⟨rfl, _, _, _⟩ := semanticOperation
            rw [← Array.foldlM_toList] at retained
            exact FirBlueprint.Targets.UnifiedFragment.fieldsAfterFold
              fieldsAfterRetain kept retained
    | _ =>
      simp [throw, throwThe, MonadExceptOf.throw] at semanticOperation

/-- A successful closure match consumes one closure reference, records the
typed capture snapshot, frames non-heap store state and header capacities, and
preserves the unified `ExecutionState` with the same witness and allocation
reserve. -/
theorem closureMatch_preservesExecutionState
    {provider : ConcreteExternalImpl} {runtime nextRuntime : RuntimeState}
    {initial : Wasm.Store Host} {witness : RefinementWitness} {reserve : Nat}
    {location : Location} {address : Word32} {cell : HeapCell}
    {function : Name} {arity : Nat} {captures : Array Value}
    (state : ExecutionState provider runtime initial witness reserve)
    (mapped : witness.locations.lookup? location = some address)
    (found : findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure function arity captures)
    (sharedCapacity : ∀ parentRuntime,
      setCell runtime location { cell with rc := cell.rc - 1 } = .ok parentRuntime →
        ClosureRetainCapacity parentRuntime captures.toList)
    (semanticOperation :
      Fir.LeanIR.Impure.takeClosureApplication runtime location =
        .ok (nextRuntime, function, arity, captures)) :
    ∃ (next : Wasm.Store Host) (application : ClosureApplication)
        (captureKinds : Array AbiKind),
      (closureMatchesFn function arity captures.size).invoke initial
          [.i32 (UInt32.ofNat address.value)] =
        .Return [.i32 1] next ∧
      next.host.closureApplication? = some application ∧
      ClosureApplicationRel witness application address function arity
        captureKinds captures ∧
      ClosureMatchStoreFrame initial next ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      ExecutionState provider nextRuntime next witness reserve := by
  have identityTrue :
      (function == function && arity == arity && captures.size == captures.size) = true := by
    simp
  obtain ⟨next, application, captureKinds, concrete, snapshot, applicationRelated,
      runtimeRelated, capacity, cursor, storeFrame⟩ :=
    FirTalos.Concrete.closureMatchesStep_hit_of_refines state.related state.tables.dispatch
      state.tables.descriptors.symm mapped found live objectEq identityTrue
      sharedCapacity semanticOperation
  have objects : AllObjectFields nextRuntime :=
    allObjectFields_takeClosureApplication state.objects semanticOperation
  have tables : ClosureTablesAgree next witness :=
    ⟨state.tables.dispatch.trans storeFrame.dispatch.symm,
      storeFrame.descriptors.trans state.tables.descriptors⟩
  have budget : next.host.runtime.heap.AddressSpaceBudget reserve :=
    state.budget.of_heapCursor_eq cursor
  exact ⟨next, application, captureKinds, concrete, snapshot, applicationRelated,
    storeFrame, capacity,
    ⟨runtimeRelated, objects, storeFrame.externals.trans state.installed,
      storeFrame.failureClear, tables, budget⟩⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
