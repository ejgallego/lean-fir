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

An external host may put new objects in released blocks. The hosts with reuse
forget all blocks before such a call, so the new relation has none.
-/

set_option autoImplicit false
namespace FirTalos.HostedReuse
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps
open private initializeCacheSlots initializeCacheSlot from FirTalos.HostedCacheState

variable {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m m' : AddrMap} {store out : Wasm.Store Host} {a : Word32}

/-! ## The entry -/

theorem StoreRel.of_none (heap : HeapRel tables h store.host.runtime.heap m) (none_ : store.host.blocks = []) :
    StoreRel tables h store m := ⟨heap, none_ ▸ Blocks.none⟩

private theorem slot_blocks (index : Nat) (name : Name) (kind : AbiKind) (value : ConcreteValue) :
    (initializeCacheSlot store index name kind value).host.blocks = store.host.blocks := by
  unfold initializeCacheSlot
  dsimp only
  split
  · rfl
  · split <;> rfl

private theorem slots_blocks (caches : List (Name × ConcreteValue)) (decls : List (Name × AbiKind)) :
    ∀ (store : Wasm.Store Host) (index : Nat),
      (initializeCacheSlots store decls caches index).host.blocks = store.host.blocks := by
  induction decls with
  | nil => intro _ _; rfl
  | cons d rest ih =>
    intro store index
    unfold initializeCacheSlots
    dsimp only
    split
    · rfl
    · rw [ih]; split
      · rfl
      · exact slot_blocks ..

/-- A call starts without released blocks. -/
theorem initializeInstance_blocks (art : HostedArtifact) (init : TargetInit) (ext : ConcreteExternalImpl) :
    (initializeInstance art init ext).host.blocks = [] := slots_blocks _ _ _ _

theorem StoreRel.entry {art : HostedArtifact} {init : TargetInit} {ext : ConcreteExternalImpl}
    (heap : HeapRel tables h (initializeInstance art init ext).host.runtime.heap m) :
    StoreRel tables h (initializeInstance art init ext) m := .of_none heap (initializeInstance_blocks ..)

/-! ## Updates of live objects -/

/-- The result of a step that changes only live objects. -/
def Kept (tables : ClosureTables) (h' : Spec.Heap .bits32) (store : Wasm.Store Host) (m : AddrMap)
    (result : Wasm.HostResult Host) : Prop :=
  ∃ mem, result = .Return [] (replaceHeap store mem) ∧ mem.heapCursor = store.host.runtime.heap.heapCursor ∧
    StoreRel tables h' (replaceHeap store mem) m

private theorem StoreRel.kept (rel : StoreRel tables h store m) {result : Wasm.HostResult Host}
    (step : ∃ mem, result = .Return [] (replaceHeap store mem) ∧ mem.heapCursor = store.host.runtime.heap.heapCursor ∧
      (HeapRel tables h' mem m ∧ ∀ {blocks : ReleasedBlockIndex},
        Blocks blocks h store.host.runtime.heap m → Blocks blocks h' mem m)) : Kept tables h' store m result := by
  obtain ⟨mem, ok, cursor, heap, free⟩ := step
  exact ⟨mem, ok, cursor, heap, free rel.free⟩

theorem StoreRel.objectSet (rel : StoreRel tables h store m) {v x : Spec.Value .bits32} {w : Word32} {i : Nat} {k : AbiKind}
    (val : SpecValueRel m (.word32 a) v) (field : SpecObjectRel m w x)
    (step : Spec.modifyCtor h v (fun c => do
      Spec.ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i x }) = .ok h') :
    Kept tables h' store m
      ((objectSetFn i k).invoke store [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofNat w.value)]) :=
  rel.kept (objectSetStep_of_blocks rel.heap val field step)

theorem StoreRel.usizeSet (rel : StoreRel tables h store m) {v : Spec.Value .bits32} {slot : Nat} {u : Spec.USizeVal .bits32}
    (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => do
      let idx ← c.usizeIndex slot
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h') :
    Kept tables h' store m
      ((usizeSetFn slot).invoke store [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofBitVec u)]) :=
  rel.kept (usizeSetStep_of_blocks rel.heap val step)

theorem StoreRel.scalarSet (rel : StoreRel tables h store m) {v : Spec.Value .bits32} {cv : ConcreteValue}
    {sv : Spec.ScalarValue .bits32} {slot off : Nat} (val : SpecValueRel m (.word32 a) v)
    (scalar : SpecValueRel m cv (.scalar sv)) (step : Spec.modifyCtor h v (·.write slot off sv) = .ok h') :
    Kept tables h' store m ((scalarSetFn slot off (scalarKind sv.type).abiKind).invoke store
      [.i32 (UInt32.ofNat a.value), physicalOfLane cv.toLaneValue]) :=
  rel.kept (scalarSetStep_of_blocks rel.heap val scalar step)

theorem StoreRel.setTag (rel : StoreRel tables h store m) {v : Spec.Value .bits32} {tag : Nat} (fits : tag < UInt32.size)
    (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => .ok { c with tag := tag }) = .ok h') :
    Kept tables h' store m ((setTagFn tag).invoke store [.i32 (UInt32.ofNat a.value)]) :=
  rel.kept (setTagStep_of_blocks fits rel.heap val step)

theorem StoreRel.increment (rel : StoreRel tables h store m) {v : Spec.Value .bits32} {n : Nat} {check : Bool}
    (val : SpecObjectRel m a v) (step : Spec.retains h v n check = .ok h') :
    Kept tables h' store m ((incrementFn n check).invoke store [.i32 (UInt32.ofNat a.value)]) := by
  refine rel.kept ?_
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
    (heap : HeapRel tables h' out.host.runtime.heap m) (same : out.host.blocks = store.host.blocks) :
    StoreRel tables h' out m := ⟨heap, same ▸ rel.heap.persist_blocks val step ok rel.free⟩

/-- A step that leaves the heap and the blocks alone. -/
theorem StoreRel.same (rel : StoreRel tables h store m) (heap : out.host.runtime.heap = store.host.runtime.heap)
    (blocks : out.host.blocks = store.host.blocks) : StoreRel tables h out m :=
  ⟨heap ▸ rel.heap, by rw [heap, blocks]; exact rel.free⟩

/-! ## External calls -/

theorem externalStep_blocks {op : ExternalOperation} {k : AbiKind} {args results : List Wasm.Value}
    (run : externalStep op k store args = .Return results out) : out.host.blocks = store.host.blocks := by
  unfold externalStep at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run; rfl
      · cases run

theorem externalVoidStep_blocks {op : ExternalOperation} {args results : List Wasm.Value}
    (run : externalVoidStep op store args = .Return results out) : out.host.blocks = store.host.blocks := by
  unfold externalVoidStep at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run; rfl
      · cases run

/-- After an external call with reuse, the heap relation alone gives the relation of the store. -/
theorem StoreRel.external {f : Wasm.HostFn Host} {args results : List Wasm.Value}
    (keeps : ∀ {s o rs}, f.invoke s args = .Return rs o → o.host.blocks = s.host.blocks)
    (run : (forgetting true f).invoke store args = .Return results out)
    (heap : HeapRel tables h' out.host.runtime.heap m') : StoreRel tables h' out m' :=
  .of_none heap (keeps run)

end FirTalos.HostedReuse
