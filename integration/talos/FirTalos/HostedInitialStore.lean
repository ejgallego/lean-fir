module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedCacheState
public import Fir.Compiler.HeapClosures
import all FirTalos.HostedCacheState

/-!
# Hosted store initialization

Cache restoration can update globals or record a failure. It preserves
the caller's memory and world, the fresh trace, the closure descriptors,
and the external implementation, even if a later slot fails.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete

open FirTalos.HostedSteps (initializationFailure)
open FirTalos.HostedSteps (initializeCacheSlot)
open FirTalos.HostedSteps (initializeCacheSlots)

private theorem initializeCacheSlot_preserves_fields
    (store : Wasm.Store Host) (index : Nat) (name : Name) (kind : AbiKind)
    (value : ConcreteValue) :
    (initializeCacheSlot store index name kind value).host.runtime.heap =
      store.host.runtime.heap ∧
    (initializeCacheSlot store index name kind value).host.runtime.world =
      store.host.runtime.world ∧
    (initializeCacheSlot store index name kind value).host.runtime.trace =
      store.host.runtime.trace ∧
    (initializeCacheSlot store index name kind value).host.closureDescriptors =
      store.host.closureDescriptors ∧
    (initializeCacheSlot store index name kind value).host.externals =
      store.host.externals := by
  unfold initializeCacheSlot
  cases hDec : decodePhysicalLane kind (physicalOfLane value.toLaneValue) with
  | error _ =>
      simp [hDec, initializationFailure]
  | ok lane =>
      cases hWr : store.host.runtime.globals.write name kind lane with
      | error _ =>
          simp [hDec, hWr, initializationFailure]
      | ok globals =>
          simp [hDec, hWr, writeWasmGlobal]

private theorem initializeCacheSlots_preserves_fields
    (store : Wasm.Store Host)
    (declarations : List (Name × AbiKind))
    (caches : List (Name × ConcreteValue)) (index : Nat) :
    (initializeCacheSlots store declarations caches index).host.runtime.heap =
      store.host.runtime.heap ∧
    (initializeCacheSlots store declarations caches index).host.runtime.world =
      store.host.runtime.world ∧
    (initializeCacheSlots store declarations caches index).host.runtime.trace =
      store.host.runtime.trace ∧
    (initializeCacheSlots store declarations caches index).host.closureDescriptors =
      store.host.closureDescriptors ∧
    (initializeCacheSlots store declarations caches index).host.externals =
      store.host.externals := by
  induction declarations generalizing store index with
  | nil =>
      simp [initializeCacheSlots]
  | cons head rest ih =>
      rcases head with ⟨name, kind⟩
      unfold initializeCacheSlots
      by_cases hFail : store.host.failure?.isSome = true
      · simp [hFail]
      · simp only [hFail, Bool.false_eq_true, ↓reduceIte]
        cases caches.lookup name with
        | none =>
            exact ih store (index + 1)
        | some value =>
            have hSlot := initializeCacheSlot_preserves_fields store index name kind value
            have hRest := ih (initializeCacheSlot store index name kind value) (index + 1)
            exact ⟨hRest.1.trans hSlot.1, hRest.2.1.trans hSlot.2.1,
              hRest.2.2.1.trans hSlot.2.2.1, hRest.2.2.2.1.trans hSlot.2.2.2.1,
              hRest.2.2.2.2.trans hSlot.2.2.2.2⟩

/-- `initializeInstance` preserves the input memory heap for arbitrary cache initializers. -/
theorem initializeInstance_heap
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.runtime.heap = init.state.mem := by
  have h := (initializeCacheSlots_preserves_fields
    (entryStore art init externals) (cacheDeclarations art.symbolic) init.state.caches 0).1
  simpa [initializeInstance, entryStore] using h

/-- `initializeInstance` preserves the input world counter for arbitrary cache initializers. -/
theorem initializeInstance_world
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.runtime.world = init.world := by
  have h := (initializeCacheSlots_preserves_fields
    (entryStore art init externals) (cacheDeclarations art.symbolic) init.state.caches 0).2.1
  simpa [initializeInstance, entryStore] using h

/-- `initializeInstance` starts with an empty external event trace for arbitrary cache initializers. -/
theorem initializeInstance_trace
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.runtime.trace = #[] := by
  have h := (initializeCacheSlots_preserves_fields
    (entryStore art init externals) (cacheDeclarations art.symbolic) init.state.caches 0).2.2.1
  simpa [initializeInstance, entryStore, FirTalos.Concrete.initialStore,
    FirTalos.Concrete.initialHost] using h

/-- `initializeInstance` installs `(ClosureTables.ofModule art.symbolic).descriptors`
for arbitrary cache initializers. -/
theorem initializeInstance_closureDescriptors
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.closureDescriptors =
      (ClosureTables.ofModule art.symbolic).descriptors := by
  have h := (initializeCacheSlots_preserves_fields
    (entryStore art init externals) (cacheDeclarations art.symbolic) init.state.caches 0).2.2.2.1
  simpa [initializeInstance, entryStore, FirTalos.Concrete.initialStore,
    FirTalos.Concrete.initialHost, FirTalos.Concrete.closureDescriptors,
    ClosureTables.ofModule] using h

private theorem initializeCacheSlot_closures (store : Wasm.Store Host) (index : Nat) (name : Name) (kind : AbiKind)
    (value : ConcreteValue) :
    (initializeCacheSlot store index name kind value).host.closureRemaining = store.host.closureRemaining ∧
      (initializeCacheSlot store index name kind value).host.closureDispatch = store.host.closureDispatch := by
  unfold initializeCacheSlot
  cases hDec : decodePhysicalLane kind (physicalOfLane value.toLaneValue) with
  | error _ => simp [hDec, initializationFailure]
  | ok lane =>
    cases hWr : store.host.runtime.globals.write name kind lane with
    | error _ => simp [hDec, hWr, initializationFailure]
    | ok globals => simp [hDec, hWr, writeWasmGlobal]

private theorem initializeCacheSlots_closures (caches : List (Name × ConcreteValue)) :
    ∀ (cells : List (Name × AbiKind)) (store : Wasm.Store Host) (index : Nat),
      (initializeCacheSlots store cells caches index).host.closureRemaining = store.host.closureRemaining ∧
        (initializeCacheSlots store cells caches index).host.closureDispatch = store.host.closureDispatch := by
  intro cells
  induction cells with
  | nil => intro store index; simp [initializeCacheSlots]
  | cons head rest ih =>
    intro store index
    unfold initializeCacheSlots
    split
    · exact ⟨rfl, rfl⟩
    · cases caches.lookup head.1 with
      | none => exact ih store (index + 1)
      | some value =>
        have one := initializeCacheSlot_closures store index head.1 head.2 value
        have more := ih (initializeCacheSlot store index head.1 head.2 value) (index + 1)
        exact ⟨more.1.trans one.1, more.2.trans one.2⟩

/-- A fresh instance has the function table of the module, and no application has started. -/
theorem initializeInstance_closures (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.closureRemaining = 0 ∧
      (initializeInstance art init externals).host.closureDispatch = (ClosureTables.ofModule art.symbolic).dispatch :=
  initializeCacheSlots_closures _ _ (entryStore art init externals) 0

/-- `initializeInstance` preserves the installed external implementation `externals`
for arbitrary cache initializers. -/
theorem initializeInstance_externals
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    (initializeInstance art init externals).host.externals = externals := by
  have h := (initializeCacheSlots_preserves_fields
    (entryStore art init externals) (cacheDeclarations art.symbolic) init.state.caches 0).2.2.2.2
  simpa [initializeInstance, entryStore, FirTalos.Concrete.initialStore,
    FirTalos.Concrete.initialHost] using h

/-- Any store with `store.host.failure? = none` is fixed by `clearFailure`. -/
theorem clearFailure_of_failure_none {store : Wasm.Store Host}
    (hReady : store.host.failure? = none) :
    clearFailure store = store := by
  have hHost : { store.host with failure? := none } = store.host := by
    cases h : store.host
    simp only [h] at hReady
    subst hReady
    rfl
  unfold clearFailure
  rw [hHost]

end FirTalos.HostedSteps
