import Batteries.Tactic.OpenPrivate
import FirTalos.HostedReuse
import FirTalos.HostedUpdateSteps
import FirTalos.HostedIncrement
import FirTalos.HostedCachePersist
import Fir.Wasm.Concrete.SpecHeapPersist

/-!
# The heap relation of a store with released blocks at every kind of step

`HostedReuse` has the steps that allocate or release. Here are the other steps:
the entry, updates of a live object, increments, cache writes and external
calls. A general simulation can then use `StoreRel` in place of `HeapRel`.

A start and the answer of an external host bring their own list of released
blocks. The heap relation `hostHeapRel true` says that this list is correct.
-/

set_option autoImplicit false
namespace FirTalos.HostedReuse
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps
open Primitives

variable {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m m' : AddrMap} {store out : Wasm.Store Host} {a : Word32}

/-! ## The entry -/

theorem StoreRel.of_hostHeapRel (rel : hostHeapRel true tables h store.host.runtime.heap m) : StoreRel tables h store m :=
  ⟨rel.1.1, rel.2⟩

/-- The other direction, for a map without dead objects. -/
theorem StoreRel.hostHeapRel (rel : StoreRel tables h store m) (live : ∀ l a, m l = some a → Spec.LiveAt h l) :
    hostHeapRel true tables h store.host.runtime.heap m := ⟨⟨rel.heap, live⟩, rel.free⟩

/-! ## Updates of live objects -/

/-- The result of a step that changes only live objects. -/
def Kept (tables : ClosureTables) (h' : Spec.Heap .bits32) (store : Wasm.Store Host) (m : AddrMap)
    (result : Wasm.HostResult Host) : Prop :=
  ∃ mem, result = .Return [] (replaceHeap store mem) ∧ mem.heapCursor = store.host.runtime.heap.heapCursor ∧
    StoreRel tables h' (replaceHeap store mem) m

private def ListKept (store : Wasm.Store Host) (result : Wasm.HostResult Host) : Prop :=
  ∀ values out, result = .Return values out → out.host.runtime.heap.released = store.host.runtime.heap.released

/-- Follow the host function to the memory operation that gave the new heap. -/
local macro "list_kept" : tactic => `(tactic| (
  intro values out ran
  simp only [objectSetFn, objectSetStep, usizeSetFn, usizeSetStep, scalarSetFn, scalarSetStep, setTagFn, setTagStep,
    incrementFn, incrementStep] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran
       rename_i ok
       first
        | exact Keeps.writeObjectField _ ok | exact Keeps.writeUSizeSlot _ ok | exact Keeps.writeTag _ ok
        | exact Keeps.incrementReference _ ok | exact Keeps.writeUInt8 _ ok | exact Keeps.writeUInt16 _ ok
        | exact Keeps.writeUInt32 _ ok | exact Keeps.writeUInt64 _ ok)))

private theorem StoreRel.kept (rel : StoreRel tables h store m) {result : Wasm.HostResult Host}
    (step : ∃ mem, result = .Return [] (replaceHeap store mem) ∧ mem.heapCursor = store.host.runtime.heap.heapCursor ∧
      (HeapRel tables h' mem m ∧ ∀ {blocks : ReleasedBlockIndex},
        Blocks blocks h store.host.runtime.heap m → Blocks blocks h' mem m))
    (list : ListKept store result) : Kept tables h' store m result := by
  obtain ⟨mem, ok, cursor, heap, free⟩ := step
  refine ⟨mem, ok, cursor, heap, ?_⟩
  change Blocks mem.released h' mem m
  rw [show mem.released = _ from list _ _ ok]
  exact free rel.free

theorem StoreRel.objectSet (rel : StoreRel tables h store m) {v x : Spec.Value .bits32} {w : Word32} {i : Nat} {k : AbiKind}
    (val : SpecValueRel m (.word32 a) v) (field : SpecObjectRel m w x)
    (step : Spec.modifyCtor h v (fun c => do
      Spec.ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i x }) = .ok h') :
    Kept tables h' store m
      ((objectSetFn i k).invoke store [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofNat w.value)]) :=
  rel.kept (objectSetStep_of_blocks rel.heap val field step) (by list_kept)

theorem StoreRel.usizeSet (rel : StoreRel tables h store m) {v : Spec.Value .bits32} {slot : Nat} {u : Spec.USizeVal .bits32}
    (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => do
      let idx ← c.usizeIndex slot
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h') :
    Kept tables h' store m
      ((usizeSetFn slot).invoke store [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofBitVec u)]) :=
  rel.kept (usizeSetStep_of_blocks rel.heap val step) (by list_kept)

theorem StoreRel.scalarSet (rel : StoreRel tables h store m) {v : Spec.Value .bits32} {cv : ConcreteValue}
    {sv : Spec.ScalarValue .bits32} {slot off : Nat} (val : SpecValueRel m (.word32 a) v)
    (scalar : SpecValueRel m cv (.scalar sv)) (step : Spec.modifyCtor h v (·.write slot off sv) = .ok h') :
    Kept tables h' store m ((scalarSetFn slot off (scalarKind sv.type).abiKind).invoke store
      [.i32 (UInt32.ofNat a.value), physicalOfLane cv.toLaneValue]) :=
  rel.kept (scalarSetStep_of_blocks rel.heap val scalar step) (by list_kept)

theorem StoreRel.setTag (rel : StoreRel tables h store m) {v : Spec.Value .bits32} {tag : Nat} (fits : tag < UInt32.size)
    (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => .ok { c with tag := tag }) = .ok h') :
    Kept tables h' store m ((setTagFn tag).invoke store [.i32 (UInt32.ofNat a.value)]) :=
  rel.kept (setTagStep_of_blocks fits rel.heap val step) (by list_kept)

theorem StoreRel.increment (rel : StoreRel tables h store m) {v : Spec.Value .bits32} {n : Nat} {check : Bool}
    (val : SpecObjectRel m a v) (step : Spec.retains h v n check = .ok h') :
    Kept tables h' store m ((incrementFn n check).invoke store [.i32 (UInt32.ofNat a.value)]) := by
  refine rel.kept ?_ (by list_kept)
  obtain ⟨mem, ok, cursor, post, _⟩ := rel.heap.inc_value_with CountStable.trivial True.intro val step
  refine ⟨mem, ?_, cursor, post, fun {blocks} free => ?_⟩
  · simp [incrementFn, incrementStep, clearFailure, Word32.ofUInt32_ofNat_value, ok, replaceHeap]
  · obtain ⟨mem', ok', _, _, keep⟩ :=
      rel.heap.inc_value_with (I := fun h s => Blocks blocks h s m) Blocks.stable free val step
    cases ok.symm.trans ok'
    exact keep

/-! ## Cache writes -/

/-- A cache write makes the object persistent. The released blocks stay free. -/
theorem StoreRel.persist (rel : StoreRel tables h store m) {v : Spec.Value .bits32} (val : SpecObjectRel m a v)
    (step : Spec.persistAt h.size h v = .ok h')
    (ok : markPersistent store.host.runtime.heap a tables.descriptors = .ok out.host.runtime.heap)
    (heap : HeapRel tables h' out.host.runtime.heap m) : StoreRel tables h' out m :=
  ⟨heap, by
    rw [show out.host.runtime.heap.released = _ from Keeps.markPersistent _ ok]
    exact rel.heap.persist_blocks val step ok rel.free⟩

/-- A step that leaves the heap alone. -/
theorem StoreRel.same (rel : StoreRel tables h store m) (heap : out.host.runtime.heap = store.host.runtime.heap) :
    StoreRel tables h out m := ⟨heap ▸ rel.heap, heap ▸ rel.free⟩

end FirTalos.HostedReuse
