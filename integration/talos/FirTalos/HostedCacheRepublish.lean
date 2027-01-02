module

public import FirTalos.HostedCachePublication
import all FirTalos.HostedCachePersist
import all FirTalos.HostedCacheImage

/-!
# General cache publication for a previously initialized slot

The cache import may publish into a typed host slot which already contains a
value. Persistence is determined by the source value, while the concrete
global write replaces only the selected optional value.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete

open private persistGlobalValue_of_related heapBytes_persistAt from
  FirTalos.HostedCachePersist
open private persistAt_sameObjects from FirTalos.HostedCachePersist
open private persistGlobalValue_of_scalar from FirTalos.HostedCacheImage

theorem CachePayload.compatible {am : AddrMap} {kind : AbiKind} {c : ConcreteValue}
    {v : Spec.Value .bits32} (payload : CachePayload am kind c v) :
    kind.valueType = c.toLaneValue.valueType := by
  cases payload with
  | scalar value => exact (scalarCacheLane value).1
  | object objectKind value =>
      cases kind <;> simp_all [AbiKind.isObjectLike, AbiKind.valueType,
        ConcreteValue.toLaneValue, LaneValue.valueType]

private theorem runtimeWrite_find_other
    {before after : ConcreteRuntimeState} {name other : Name}
    {kind : AbiKind} {lane : LaneValue} {descriptors : ClosureDescriptorTable}
    {slot : ConcreteGlobalSlot}
    (operation : before.writeGlobal name kind lane descriptors = .ok after)
    (found : before.globals.find? name = some slot)
    (slotKind : slot.kind = kind)
    (otherNe : other ≠ name) :
    after.globals.find? other = before.globals.find? other := by
  obtain ⟨updated, globalWrite, _, frame⟩ :=
    ConcreteGlobals.write_of_find (value := lane) found slotKind
  unfold ConcreteRuntimeState.writeGlobal at operation
  cases persisted : persistGlobalValue before.heap kind lane descriptors with
  | error failure =>
      simp only [persisted, Bind.bind, Except.bind] at operation
      cases operation
  | ok heap =>
      simp only [persisted, Bind.bind, Except.bind] at operation
      rw [globalWrite] at operation
      have stateEq : { before with heap := heap, globals := updated } = after :=
        Except.ok.inj operation
      cases stateEq
      exact frame other otherNe

/-- A successful `cacheSetStep` changes no typed runtime-global entry other
than the declaration it publishes. -/
theorem cacheSetStep_preservesOtherHostGlobal
    {store after : Wasm.Store Host} {name other : Name}
    {kind : AbiKind} {physical : Wasm.Value} {lane : LaneValue}
    {slot : ConcreteGlobalSlot}
    (operation : cacheSetStep name kind store [physical] =
      .Return [physical] after)
    (decoded : decodePhysicalLane kind physical = .ok lane)
    (found : store.host.runtime.globals.find? name = some slot)
    (slotKind : slot.kind = kind)
    (otherNe : other ≠ name) :
    after.host.runtime.globals.find? other = store.host.runtime.globals.find? other := by
  have foundClear : (clearFailure store).host.runtime.globals.find? name = some slot := by
    simpa [clearFailure] using found
  unfold cacheSetStep at operation
  simp only [decoded] at operation
  cases write : (clearFailure store).host.runtime.writeGlobal name kind lane
      (clearFailure store).host.closureDescriptors with
  | error failure => simp [write, trap] at operation
  | ok runtime =>
      simp only [write] at operation
      rcases Wasm.HostResult.Return.inj operation with ⟨_, runtimeEq⟩
      subst after
      have frame := runtimeWrite_find_other write foundClear slotKind otherNe
      simpa [replaceRuntime, clearFailure] using frame

/-- Complete one production cache write from a successful persistence walk
and a successful typed global update. No source or target charge bound is
needed: persistence preserves the source heap's byte count. -/
private theorem cacheSetStep_persistedLane
    {tables : ClosureTables} {mapping : AddrMap}
    {persisted : Spec.Heap .bits32} {store : Wasm.Store Host}
    {name : Name} {kind : AbiKind} {physical : Wasm.Value} {lane : LaneValue}
    {persistedMemory : MemoryState} {updatedGlobals : ConcreteGlobals}
    {slot : ConcreteGlobalSlot}
    (rel : HeapRel tables persisted persistedMemory mapping)
    (cursor : persistedMemory.heapCursor = store.host.runtime.heap.heapCursor)
    (persistGlobal : persistGlobalValue store.host.runtime.heap kind lane
      store.host.closureDescriptors = .ok persistedMemory)
    (globalWrite : store.host.runtime.globals.write name kind lane = .ok updatedGlobals)
    (updatedSlot : updatedGlobals.find? name =
      some { slot with value? := some lane })
    (decoded : decodePhysicalLane kind physical = .ok lane)
    (slotKind : slot.kind = kind) :
    ∃ after,
      cacheSetStep name kind store [physical] = .Return [physical] after ∧
      HeapRel tables persisted after.host.runtime.heap mapping ∧
      after.host.runtime.heap.heapCursor = store.host.runtime.heap.heapCursor ∧
      after.host.runtime.globals.read name kind = .ok lane ∧
      after.globals = store.globals ∧
      after.host.runtime.world = store.host.runtime.world ∧
      after.host.runtime.trace = store.host.runtime.trace ∧
      after.host.failure? = none ∧
      after.host.externals = store.host.externals ∧
      after.host.closureDispatch = store.host.closureDispatch ∧
      after.host.closureDescriptors = store.host.closureDescriptors := by
  have runtimeWrite :
      store.host.runtime.writeGlobal name kind lane store.host.closureDescriptors =
        .ok { store.host.runtime with heap := persistedMemory, globals := updatedGlobals } := by
    simp [ConcreteRuntimeState.writeGlobal, persistGlobal, globalWrite,
      Bind.bind, Except.bind, pure, Except.pure]
  have updatedRead : updatedGlobals.read name kind = .ok lane :=
    ConcreteGlobals.read_of_find updatedSlot slotKind rfl
  let after := replaceRuntime store
    { store.host.runtime with heap := persistedMemory, globals := updatedGlobals }
  have afterHeap : after.host.runtime.heap = persistedMemory := by
    simp [after, replaceRuntime, clearFailure]
  refine ⟨after, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cacheSetStep, decoded, runtimeWrite, after, replaceRuntime, clearFailure]
  · rw [afterHeap]
    exact rel
  · rw [afterHeap, cursor]
  · simpa [after, replaceRuntime, clearFailure] using updatedRead
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]

/-- A compatible payload is published over either an empty or initialized
typed slot. The source persistence result is arbitrary; no unconditional
`WithinCharge` hypothesis is used. -/
theorem CachePayload.republish
    {tables : ClosureTables} {mapping : AddrMap}
    {sourceHeap persisted : Spec.Heap .bits32} {store : Wasm.Store Host}
    {name : Name} {kind : AbiKind} {c : ConcreteValue} {v : Spec.Value .bits32}
    {prior : Option LaneValue}
    (payload : CachePayload mapping kind c v)
    (rel : HeapRel tables sourceHeap store.host.runtime.heap mapping)
    (descriptors : store.host.closureDescriptors = tables.descriptors)
    (persist : Spec.persistAt sourceHeap.size sourceHeap v = .ok persisted)
    (found : store.host.runtime.globals.find? name =
      some { name, kind, value? := prior }) :
    ∃ after,
      cacheSetStep name kind store [physicalOfLane c.toLaneValue] =
        .Return [physicalOfLane c.toLaneValue] after ∧
      HeapRel tables persisted after.host.runtime.heap mapping ∧
      after.host.runtime.heap.heapCursor = store.host.runtime.heap.heapCursor ∧
      heapBytes persisted = heapBytes sourceHeap ∧
      after.host.runtime.globals.read name kind = .ok c.toLaneValue ∧
      after.globals = store.globals ∧
      after.host.runtime.world = store.host.runtime.world ∧
      after.host.runtime.trace = store.host.runtime.trace ∧
      after.host.failure? = none ∧
      after.host.externals = store.host.externals ∧
      after.host.closureDispatch = store.host.closureDispatch ∧
      after.host.closureDescriptors = store.host.closureDescriptors := by
  cases payload with
  | scalar value =>
      obtain ⟨compatible, scalar⟩ := scalarCacheLane value
      have sourceEq : sourceHeap = persisted := by
        simpa [Spec.persistAt] using persist
      subst persisted
      obtain ⟨updatedGlobals, globalWrite, updatedSlot, _frame⟩ :=
        ConcreteGlobals.write_of_find (value := c.toLaneValue) found rfl
      have persistGlobal := persistGlobalValue_of_scalar
        (state := store.host.runtime.heap) (value := c.toLaneValue)
        (descriptors := store.host.closureDescriptors) scalar
      obtain ⟨after, operation, afterRel, cursor, read, wasmGlobals, world,
        trace, ready, externals, dispatch, descriptorTable⟩ :=
        cacheSetStep_persistedLane rel rfl persistGlobal globalWrite updatedSlot
          (decodePhysicalLane_physicalOfConcreteValue compatible) rfl
      refine ⟨after, operation, afterRel, cursor, ?_, read, wasmGlobals, world,
        trace, ready, externals, dispatch, descriptorTable⟩
      rfl
  | @object _ address _ objectKind objectRelated =>
      have compatible : kind.valueType = (ConcreteValue.word32 address).toLaneValue.valueType := by
        cases kind <;> first | rfl | contradiction
      obtain ⟨persistedMemory, persistGlobal, cursor, persistedRel⟩ :=
        persistGlobalValue_of_related objectKind rel descriptors objectRelated persist
      obtain ⟨updatedGlobals, globalWrite, updatedSlot, _frame⟩ :=
        ConcreteGlobals.write_of_find (value := .word32 address) found rfl
      obtain ⟨after, operation, afterRel, afterCursor, read, wasmGlobals,
        world, trace, ready, externals, dispatch, descriptorTable⟩ :=
        cacheSetStep_persistedLane persistedRel cursor persistGlobal globalWrite
          updatedSlot (decodePhysicalLane_physicalOfConcreteValue compatible)
          rfl
      refine ⟨after, operation, afterRel, afterCursor, ?_, read, wasmGlobals, world,
        trace, ready, externals, dispatch, descriptorTable⟩
      exact heapBytes_persistAt persist

private theorem persistAt_preserves_livePersistentCell
    {depth : Nat} {heap after : Spec.Heap .bits32}
    {value : Spec.Value .bits32} {location : Spec.Location}
    {cell : Spec.HeapCell .bits32}
    (run : Spec.persistAt depth heap value = .ok after)
    (atCell : heap[location]? = some cell)
    (live : cell.live = true) (persistent : cell.persistent = true) :
    ∃ afterCell, after[location]? = some afterCell ∧
      afterCell.live = true ∧ afterCell.persistent = true := by
  induction depth generalizing heap after value location cell with
  | zero =>
      cases value with
      | erased => cases run; exact ⟨cell, atCell, live, persistent⟩
      | scalar scalar => cases run; exact ⟨cell, atCell, live, persistent⟩
      | object reference =>
          cases reference with
          | tagged tag bound => cases run; exact ⟨cell, atCell, live, persistent⟩
          | heap object => simp [Spec.persistAt] at run
  | succ depth ih =>
      cases value with
      | erased => cases run; exact ⟨cell, atCell, live, persistent⟩
      | scalar scalar => cases run; exact ⟨cell, atCell, live, persistent⟩
      | object reference =>
          cases reference with
          | tagged tag bound => cases run; exact ⟨cell, atCell, live, persistent⟩
          | heap root =>
              rw [Spec.persistAt] at run
              cases rootRun : Spec.live heap root with
              | error failure => simp [rootRun, Bind.bind, Except.bind] at run
              | ok rootCell =>
                  simp only [rootRun, Bind.bind, Except.bind] at run
                  cases rootPersistent : rootCell.persistent with
                  | true =>
                      simp only [rootPersistent, ↓reduceIte, pure, Except.pure,
                        Except.ok.injEq] at run
                      cases run
                      exact ⟨cell, atCell, live, persistent⟩
                  | false =>
                      simp only [rootPersistent, Bool.false_eq_true, ↓reduceIte] at run
                      let updated := heap.setIfInBounds root
                        {rootCell with persistent := true, rc := 0, frozen := false}
                      have rootAt : heap[root]? = some rootCell := (Fir.LeanIR.Spec.live_ok rootRun).1
                      have rootLive : rootCell.live = true := (Fir.LeanIR.Spec.live_ok rootRun).2
                      have rootBound := (Array.getElem?_eq_some_iff.mp rootAt).1
                      have rootUpdated : updated[root]? =
                          some {rootCell with persistent := true, rc := 0, frozen := false} := by
                        simp [updated, rootBound]
                      have updatedAt : ∃ updatedCell, updated[location]? = some updatedCell ∧
                          updatedCell.live = true ∧ updatedCell.persistent = true := by
                        by_cases same : location = root
                        · subst location
                          have cellEq : cell = rootCell := Option.some.inj (atCell.symm.trans rootAt)
                          subst cell
                          exact ⟨{rootCell with persistent := true, rc := 0, frozen := false},
                            rootUpdated, rootLive, rfl⟩
                        · have otherAt : updated[location]? = some cell := by
                            rw [Array.getElem?_setIfInBounds]
                            simp [Ne.symm same, atCell]
                          exact ⟨cell, otherAt, live, persistent⟩
                      have foldRun : rootCell.object.fields.toList.foldlM
                          (Spec.persistAt depth) updated = .ok after := by
                        simpa [updated, ← Array.foldlM_toList] using run
                      have foldPreserves : ∀ {values : List (Spec.Value .bits32)}
                          {first last : Spec.Heap .bits32} {firstCell : Spec.HeapCell .bits32},
                          values.foldlM (Spec.persistAt depth) first = .ok last →
                          first[location]? = some firstCell → firstCell.live = true →
                          firstCell.persistent = true →
                          ∃ lastCell, last[location]? = some lastCell ∧
                            lastCell.live = true ∧ lastCell.persistent = true := by
                        intro values
                        induction values with
                        | nil =>
                            intro first last firstCell folded firstAt firstLive firstPersistent
                            simp at folded
                            cases folded
                            exact ⟨firstCell, firstAt, firstLive, firstPersistent⟩
                        | cons child rest more =>
                            intro first last firstCell folded firstAt firstLive firstPersistent
                            rw [List.foldlM_cons] at folded
                            cases childRun : Spec.persistAt depth first child with
                            | error failure => simp [childRun, Bind.bind, Except.bind] at folded
                            | ok middle =>
                                simp only [childRun, Bind.bind, Except.bind] at folded
                                obtain ⟨middleCell, middleAt, middleLive, middlePersistent⟩ :=
                                  ih childRun firstAt firstLive firstPersistent
                                exact more folded middleAt middleLive middlePersistent
                      obtain ⟨updatedCell, updatedFound, updatedLive, updatedPersistent⟩ :=
                        updatedAt
                      obtain ⟨afterCell, afterAt, afterLive, afterPersistent⟩ :=
                        foldPreserves foldRun updatedFound updatedLive updatedPersistent
                      exact ⟨afterCell, afterAt, afterLive, afterPersistent⟩

/-- Any successful `persistAt` walk leaves its resulting graph persistent on
a second walk. The first pass has made the root persistent and recursive walks
preserve all already persistent live cells. -/
theorem persistAt_idempotent
    {heap after : Spec.Heap .bits32} {value : Spec.Value .bits32}
    (run : Spec.persistAt heap.size heap value = .ok after) :
    Spec.persistAt after.size after value = .ok after := by
  have sameSize := (persistAt_sameObjects run).1
  rw [← sameSize]
  cases value with
  | erased => simp [Spec.persistAt] at run ⊢
  | scalar scalar => simp [Spec.persistAt] at run ⊢
  | object reference =>
      cases reference with
      | tagged tag bound => simp [Spec.persistAt] at run ⊢
      | heap location =>
          cases depthEq : heap.size with
          | zero => simp [Spec.persistAt, depthEq] at run
          | succ depth =>
              have firstPersist : Spec.persistAt (depth + 1) heap
                  (.object (.heap location)) = .ok after := by
                simpa [depthEq] using run
              rw [Spec.persistAt] at firstPersist ⊢
              cases rootRun : Spec.live heap location with
              | error failure => simp [rootRun, Bind.bind, Except.bind] at firstPersist
              | ok cell =>
                  simp only [rootRun, Bind.bind, Except.bind] at firstPersist
                  cases cellPersistent : cell.persistent with
                  | true =>
                      simp only [cellPersistent, ↓reduceIte, pure, Except.pure,
                        Except.ok.injEq] at firstPersist
                      cases firstPersist
                      simp [rootRun, cellPersistent, Bind.bind, Except.bind, pure, Except.pure]
                  | false =>
                      simp only [cellPersistent, Bool.false_eq_true, ↓reduceIte] at firstPersist
                      let updated := heap.setIfInBounds location
                        {cell with persistent := true, rc := 0, frozen := false}
                      have cellAt : heap[location]? = some cell := (Fir.LeanIR.Spec.live_ok rootRun).1
                      have cellLive : cell.live = true := (Fir.LeanIR.Spec.live_ok rootRun).2
                      have cellBound := (Array.getElem?_eq_some_iff.mp cellAt).1
                      have cellUpdated : updated[location]? =
                          some {cell with persistent := true, rc := 0, frozen := false} := by
                        simp [updated, cellBound]
                      have foldRun : cell.object.fields.toList.foldlM
                          (Spec.persistAt depth) updated = .ok after := by
                        simpa [updated, ← Array.foldlM_toList] using firstPersist
                      have afterRoot : ∃ afterCell, after[location]? = some afterCell ∧
                          afterCell.live = true ∧ afterCell.persistent = true := by
                        have foldPreserves : ∀ {values : List (Spec.Value .bits32)}
                            {first last : Spec.Heap .bits32} {firstCell : Spec.HeapCell .bits32},
                            values.foldlM (Spec.persistAt depth) first = .ok last →
                            first[location]? = some firstCell → firstCell.live = true →
                            firstCell.persistent = true →
                            ∃ lastCell, last[location]? = some lastCell ∧
                              lastCell.live = true ∧ lastCell.persistent = true := by
                          intro values
                          induction values with
                          | nil =>
                              intro first last firstCell folded firstAt firstLive firstPersistent
                              simp at folded
                              cases folded
                              exact ⟨firstCell, firstAt, firstLive, firstPersistent⟩
                          | cons child rest more =>
                              intro first last firstCell folded firstAt firstLive firstPersistent
                              rw [List.foldlM_cons] at folded
                              cases childRun : Spec.persistAt depth first child with
                              | error failure => simp [childRun, Bind.bind, Except.bind] at folded
                              | ok middle =>
                                  simp only [childRun, Bind.bind, Except.bind] at folded
                                  obtain ⟨middleCell, middleAt, middleLive, middlePersistent⟩ :=
                                    persistAt_preserves_livePersistentCell childRun firstAt firstLive firstPersistent
                                  exact more folded middleAt middleLive middlePersistent
                        exact foldPreserves foldRun cellUpdated cellLive rfl
                      obtain ⟨afterCell, afterAt, afterLive, afterPersistent⟩ := afterRoot
                      have liveAfter : Spec.live after location = .ok afterCell := by
                        simp [Spec.live, Spec.need, Spec.ensure, afterAt, afterLive,
                          Bind.bind, Except.bind, pure, Except.pure]
                      rw [liveAfter]
                      simp [afterPersistent, Bind.bind, Except.bind, pure, Except.pure]

end FirTalos.HostedSteps
