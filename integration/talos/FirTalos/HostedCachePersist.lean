module

public import Fir.Compiler.ArrayHost
public import FirTalos.HostedCacheImage
public import Fir.Wasm.Concrete.SpecHeapPersist

/-!
# Heap-valued cache publication

The cache host persists object-like initializer results before publishing the
typed host global.  The physical value returned to the emitted Wasm sequence
is unchanged; this proof relates the concrete persistent heap back to the
source `Spec.persistAt` result.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler
open Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete

private def SameObjectEntries (before after : Spec.Heap .bits32) : Prop :=
  before.size = after.size ∧
    ∀ (i : Nat),
      (before[i]?.map (fun (cell : Spec.HeapCell .bits32) => cell.object)) =
        (after[i]?.map (fun (cell : Spec.HeapCell .bits32) => cell.object))

private theorem SameObjectEntries.refl (heap : Spec.Heap .bits32) :
    SameObjectEntries heap heap := ⟨rfl, fun _ => rfl⟩

private theorem SameObjectEntries.trans {first mid last : Spec.Heap .bits32}
    (left : SameObjectEntries first mid) (right : SameObjectEntries mid last) :
    SameObjectEntries first last := by
  exact ⟨left.1.trans right.1, fun i => (left.2 i).trans (right.2 i)⟩

private theorem setIfInBounds_sameObjects {heap : Spec.Heap .bits32}
    {index : Nat} {old next : Spec.HeapCell .bits32}
    (found : heap[index]? = some old) (object : next.object = old.object) :
    SameObjectEntries heap (heap.setIfInBounds index next) := by
  refine ⟨Array.size_setIfInBounds.symm, ?_⟩
  intro i
  rw [Array.getElem?_setIfInBounds]
  by_cases same : index = i
  · subst i
    rw [ite_eq_left rfl, ite_eq_left (Array.getElem?_eq_some_iff.mp found).1, found]
    simp only [Option.map_some,object]
  · rw [ite_eq_right same]

/-- A successful persistence walk changes cell metadata without changing the
heap array's size or any cell's object payload. -/
private theorem persistAt_sameObjects {depth : Nat} {heap after : Spec.Heap .bits32}
    {value : Spec.Value .bits32}
    (run : Spec.persistAt depth heap value = .ok after) :
    SameObjectEntries heap after := by
  induction depth generalizing heap after value with
  | zero =>
      cases value with
      | erased | scalar => cases run; exact SameObjectEntries.refl _
      | object ref =>
          cases ref with
          | tagged => cases run; exact SameObjectEntries.refl _
          | heap _ => simp [Spec.persistAt] at run
  | succ depth ih =>
      have foldSame {values : List (Spec.Value .bits32)} {first last : Spec.Heap .bits32}
          (fold : values.foldlM (Spec.persistAt depth) first = .ok last) :
          SameObjectEntries first last := by
        induction values generalizing first last with
        | nil => cases fold; exact SameObjectEntries.refl _
        | cons child values more =>
            rw [List.foldlM_cons] at fold
            cases firstRun : Spec.persistAt depth first child with
            | error fault => simp [firstRun, Bind.bind, Except.bind] at fold
            | ok mid =>
                simp only [firstRun, Bind.bind, Except.bind] at fold
                exact (ih firstRun).trans (more fold)
      cases value with
      | erased | scalar => cases run; exact SameObjectEntries.refl _
      | object ref =>
          cases ref with
          | tagged => cases run; exact SameObjectEntries.refl _
          | heap index =>
              rw [Spec.persistAt] at run
              cases liveRun : Spec.live heap index with
              | error fault => simp [liveRun, Bind.bind, Except.bind] at run
              | ok cell =>
                  simp only [liveRun, Bind.bind, Except.bind] at run
                  by_cases persistent : cell.persistent
                  · simp only [persistent, ↓reduceIte, pure, Except.pure,
                      Except.ok.injEq] at run
                    cases run
                    exact SameObjectEntries.refl _
                  · simp only [persistent, Bool.false_eq_true, ↓reduceIte] at run
                    let updated :=
                      heap.setIfInBounds index
                        {cell with persistent := true, rc := 0, frozen := false}
                    have updateSame : SameObjectEntries heap updated := by
                      apply setIfInBounds_sameObjects (Spec.live_ok liveRun).1
                      rfl
                    have walkSame :
                        SameObjectEntries updated after := by
                      apply foldSame
                      simpa [updated, ← Array.foldlM_toList] using run
                    exact updateSame.trans walkSame

private theorem heapBytes_persistAt {heap after : Spec.Heap .bits32}
    {value : Spec.Value .bits32}
    (run : Spec.persistAt heap.size heap value = .ok after) :
    heapBytes after = heapBytes heap := by
  have shape := persistAt_sameObjects run
  apply Fir.Compiler.Primitives.heapBytes_objects shape.1.symm
  intro i cell found
  have entries := shape.2 i
  rw [found] at entries
  cases afterAt : after[i]? with
  | none => simp [afterAt] at entries
  | some updated =>
    simp only [afterAt, Option.map_some] at entries
    exact ⟨updated, rfl, Option.some.inj entries.symm⟩

private theorem persistGlobalValue_of_related
    {tables : ClosureTables} {mapping : AddrMap}
    {sourceHeap persisted : Spec.Heap .bits32} {memory : MemoryState}
    {address : Word32} {value : Spec.Value .bits32}
    {kind : AbiKind} {descriptors : ClosureDescriptorTable}
    (objectKind : kind.isObjectLike = true)
    (rel : HeapRel tables sourceHeap memory mapping)
    (descriptorsEq : descriptors = tables.descriptors)
    (related : SpecObjectRel mapping address value)
    (persist : Spec.persistAt sourceHeap.size sourceHeap value = .ok persisted) :
    ∃ after,
      persistGlobalValue memory kind (.word32 address) descriptors = .ok after ∧
      after.heapCursor = memory.heapCursor ∧
      HeapRel tables persisted after mapping := by
  obtain ⟨after, marked, cursor, heapRel, _canonical⟩ := rel.persist related persist
  cases kind <;> simp [AbiKind.isObjectLike] at objectKind
  · subst descriptors
    exact ⟨after, by simpa [persistGlobalValue] using marked, cursor, heapRel⟩
  · subst descriptors
    exact ⟨after, by simpa [persistGlobalValue] using marked, cursor, heapRel⟩
  · subst descriptors
    exact ⟨after, by simpa [persistGlobalValue] using marked, cursor, heapRel⟩

/-- The production cache host writes the same physical object lane, persists
exactly the source result, and preserves the heap charge and observations.
`globalWrite` is the concrete typed slot write obligation; callers may derive
it from a declared slot with `ConcreteGlobals.write_of_find`. -/
theorem cacheSetStep_persistedObject
    {tables : ClosureTables} {mapping : AddrMap}
    {sourceHeap persisted : Spec.Heap .bits32} {store : Wasm.Store Host}
    {name : Name} {kind : AbiKind} {physical : Wasm.Value}
    {address : Word32} {value : Spec.Value .bits32}
    {updatedGlobals : ConcreteGlobals}
    (objectKind : kind.isObjectLike = true)
    (rel : HeapRel tables sourceHeap store.host.runtime.heap mapping)
    (charge : WithinCharge store.host.runtime.heap sourceHeap)
    (descriptorsEq : store.host.closureDescriptors = tables.descriptors)
    (related : SpecObjectRel mapping address value)
    (decoded : decodePhysicalLane kind physical = .ok (.word32 address))
    (persist : Spec.persistAt sourceHeap.size sourceHeap value = .ok persisted)
    (globalWrite : store.host.runtime.globals.write name kind (.word32 address) =
      .ok updatedGlobals) :
    ∃ after,
      cacheSetStep name kind store [physical] = .Return [physical] after ∧
      HeapRel tables persisted after.host.runtime.heap mapping ∧
      WithinCharge after.host.runtime.heap persisted ∧
      after.host.runtime.globals = updatedGlobals ∧
      after.globals = store.globals ∧
      after.host.runtime.world = store.host.runtime.world ∧
      after.host.runtime.trace = store.host.runtime.trace ∧
      after.host.failure? = none ∧
      after.host.externals = store.host.externals ∧
      after.host.closureDispatch = store.host.closureDispatch ∧
      after.host.closureDescriptors = store.host.closureDescriptors := by
  obtain ⟨persistedMemory, persistGlobal, cursor, persistedRel⟩ :=
    persistGlobalValue_of_related objectKind rel descriptorsEq related persist
  have runtimeWrite :
      store.host.runtime.writeGlobal name kind (.word32 address)
        store.host.closureDescriptors =
      .ok {store.host.runtime with heap := persistedMemory, globals := updatedGlobals} := by
    simp [ConcreteRuntimeState.writeGlobal, persistGlobal, globalWrite,
      Bind.bind, Except.bind, pure, Except.pure]
  let after := replaceRuntime store
    {store.host.runtime with heap := persistedMemory, globals := updatedGlobals}
  have postCharge : WithinCharge persistedMemory persisted := by
    unfold WithinCharge at charge ⊢
    rw [cursor, heapBytes_persistAt persist]
    exact charge
  refine ⟨after, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cacheSetStep, decoded, runtimeWrite, after, replaceRuntime, clearFailure]
  · simpa [after, replaceRuntime, clearFailure] using persistedRel
  · simpa [after, replaceRuntime, clearFailure] using postCharge
  · rfl
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]
  · simp [after, replaceRuntime, clearFailure]

/-- The usual cache-table fact discharges `globalWrite` without assuming that
the slot is uninitialized or has a particular prior cached value. -/
theorem cacheSetStep_persistedObject_of_slot
    {tables : ClosureTables} {mapping : AddrMap}
    {sourceHeap persisted : Spec.Heap .bits32} {store : Wasm.Store Host}
    {name : Name} {kind : AbiKind} {physical : Wasm.Value}
    {address : Word32} {value : Spec.Value .bits32} {slot : ConcreteGlobalSlot}
    (objectKind : kind.isObjectLike = true)
    (rel : HeapRel tables sourceHeap store.host.runtime.heap mapping)
    (charge : WithinCharge store.host.runtime.heap sourceHeap)
    (descriptorsEq : store.host.closureDescriptors = tables.descriptors)
    (related : SpecObjectRel mapping address value)
    (decoded : decodePhysicalLane kind physical = .ok (.word32 address))
    (persist : Spec.persistAt sourceHeap.size sourceHeap value = .ok persisted)
    (slotFound : store.host.runtime.globals.find? name = some slot)
    (slotKind : slot.kind = kind) :
    ∃ after,
      cacheSetStep name kind store [physical] = .Return [physical] after ∧
      HeapRel tables persisted after.host.runtime.heap mapping ∧
      WithinCharge after.host.runtime.heap persisted ∧
      after.host.runtime.globals.read name kind = .ok (.word32 address) ∧
      after.globals = store.globals ∧
      after.host.runtime.world = store.host.runtime.world ∧
      after.host.runtime.trace = store.host.runtime.trace ∧
      after.host.failure? = none ∧
      after.host.externals = store.host.externals ∧
      after.host.closureDispatch = store.host.closureDispatch ∧
      after.host.closureDescriptors = store.host.closureDescriptors := by
  obtain ⟨updatedGlobals, globalWrite, updatedSlot, _frame⟩ :=
    ConcreteGlobals.write_of_find (value := .word32 address) slotFound slotKind
  obtain ⟨after, operation, heapRel, postCharge, hostGlobals, wasmGlobals, world, trace,
      healthy, externals, dispatch, descriptors⟩ :=
    cacheSetStep_persistedObject objectKind rel charge descriptorsEq related decoded
      persist globalWrite
  have updatedRead : updatedGlobals.read name kind = .ok (.word32 address) :=
    ConcreteGlobals.read_of_find updatedSlot (by simpa using slotKind) rfl
  exact ⟨after, operation, heapRel, postCharge,
    by rw [hostGlobals]; exact updatedRead,
    wasmGlobals, world, trace, healthy, externals, dispatch, descriptors⟩

end FirTalos.HostedSteps
