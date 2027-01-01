module

public import FirTalos.HostedStoreSteps

/-!
# One heap relation for the hosts with and without reuse

`MemRel reuse` is the heap relation; with reuse, the memory state must also
list its released blocks correctly. The steps without a result are here. They
have the same statement for both kinds of hosts, so the general simulation
needs one proof only. `HostedMemSteps` has the steps that allocate.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedReuse
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps

variable {reuse : FirTalos.Concrete.Hosting} {tables : ClosureTables} {h h' : Spec.Heap .bits32} {mem : MemoryState} {m : AddrMap}
  {store : Wasm.Store Host} {a : Word32}

theorem _root_.Fir.Compiler.Primitives.MemRel.toStore (rel : MemRel true tables h store.host.runtime.heap m) :
    StoreRel tables h store m := ⟨rel.1, rel.2⟩

theorem StoreRel.toMem (rel : StoreRel tables h (replaceHeap store mem) m) : MemRel true tables h mem m :=
  ⟨rel.heap, rel.free⟩

/-! ## Steps without a result -/

/-- The host function returns nothing, allocates nothing and keeps the relation. -/
def Changed (reuse : FirTalos.Concrete.Hosting) (tables : ClosureTables) (h' : Spec.Heap .bits32) (store : Wasm.Store Host) (m : AddrMap)
    (result : Wasm.HostResult Host) : Prop :=
  ∃ mem, result = .Return [] (replaceHeap store mem) ∧ mem.heapCursor = store.host.runtime.heap.heapCursor ∧
    MemRel reuse tables h' mem m

private theorem changed {result : Wasm.HostResult Host}
    (plain : ∃ mem, result = .Return [] (replaceHeap store mem) ∧
      mem.heapCursor = store.host.runtime.heap.heapCursor ∧ HeapRel tables h' mem m)
    (kept : reuse = true → Kept tables h' store m result) : Changed reuse tables h' store m result := by
  cases reuse
  · obtain ⟨mem, ok, cursor, heap⟩ := plain
    exact ⟨mem, ok, cursor, heap⟩
  · obtain ⟨mem, ok, cursor, rel⟩ := kept rfl
    exact ⟨mem, ok, cursor, rel.toMem⟩

section Updates
variable (rel : MemRel reuse tables h store.host.runtime.heap m) {v x : Spec.Value .bits32}
include rel

theorem _root_.Fir.Compiler.Primitives.MemRel.objectSet {w : Word32} {i : Nat} {k : AbiKind}
    (val : SpecValueRel m (.word32 a) v) (field : SpecObjectRel m w x)
    (step : Spec.modifyCtor h v (fun c => do
      Spec.ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i x }) = .ok h') :
    Changed reuse tables h' store m
      ((objectSetFn i k).invoke store [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofNat w.value)]) :=
  changed (objectSetStep_of_heapRel rel.heap val field step) fun e => (e ▸ rel).toStore.objectSet val field step

theorem _root_.Fir.Compiler.Primitives.MemRel.usizeSet {slot : Nat} {u : Spec.USizeVal .bits32} (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => do
      let idx ← c.usizeIndex slot
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h') :
    Changed reuse tables h' store m
      ((usizeSetFn slot).invoke store [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofBitVec u)]) :=
  changed (usizeSetStep_of_heapRel rel.heap val step) fun e => (e ▸ rel).toStore.usizeSet val step

theorem _root_.Fir.Compiler.Primitives.MemRel.scalarSet {cv : ConcreteValue} {sv : Spec.ScalarValue .bits32} {slot off : Nat}
    (val : SpecValueRel m (.word32 a) v) (scalar : SpecValueRel m cv (.scalar sv))
    (step : Spec.modifyCtor h v (·.write slot off sv) = .ok h') :
    Changed reuse tables h' store m ((scalarSetFn slot off (scalarKind sv.type).abiKind).invoke store
      [.i32 (UInt32.ofNat a.value), physicalOfLane cv.toLaneValue]) :=
  changed (scalarSetStep_of_heapRel rel.heap val scalar step) fun e => (e ▸ rel).toStore.scalarSet val scalar step

theorem _root_.Fir.Compiler.Primitives.MemRel.setTag {tag : Nat} (fits : tag < UInt32.size) (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => .ok { c with tag := tag }) = .ok h') :
    Changed reuse tables h' store m ((setTagFn tag).invoke store [.i32 (UInt32.ofNat a.value)]) :=
  changed (setTagStep_of_heapRel fits rel.heap val step) fun e => (e ▸ rel).toStore.setTag fits val step

theorem _root_.Fir.Compiler.Primitives.MemRel.increment {n : Nat} {check : Bool} (val : SpecObjectRel m a v)
    (step : Spec.retains h v n check = .ok h') :
    Changed reuse tables h' store m ((incrementFn n check).invoke store [.i32 (UInt32.ofNat a.value)]) :=
  changed (incrementStep_of_objectRel rel.heap val step) fun e => (e ▸ rel).toStore.increment val step

/-- The host function of a decrement keeps the relation, in either model. -/
theorem _root_.Fir.Compiler.Primitives.MemRel.decrement (descriptors : store.host.closureDescriptors = tables.descriptors)
    (object : SpecObjectRel m a v) {check : Bool} {known : Option Nat}
    (released : Spec.release h v check known = .ok h') :
    ∃ f, FirTalos.Concrete.hostFnIn? reuse (.dec 1 check known) = some f ∧
      Changed reuse tables h' store m (f.invoke store [.i32 (UInt32.ofNat a.value)]) := by
  cases reuse
  · obtain ⟨mem, ok, cursor, heap⟩ := decrementStep_of_objectRel rel.heap descriptors object released
    exact ⟨_, rfl, mem, ok, cursor, heap⟩
  · obtain ⟨mem, blocks, ok, cursor, post⟩ := decrement_step rel.toStore descriptors object released
    exact ⟨_, rfl, { mem with released := blocks },
      (Hosting.wrap_decrement rel descriptors object released).trans ok, cursor, post.toMem⟩

/-- The same for the deletion of an object. -/
theorem _root_.Fir.Compiler.Primitives.MemRel.delete (object : SpecObjectRel m a v) (step : specDel h v = .ok h') :
    ∃ f, FirTalos.Concrete.hostFnIn? reuse .delete = some f ∧
      Changed reuse tables h' store m (f.invoke store [.i32 (UInt32.ofNat a.value)]) := by
  cases reuse
  · obtain ⟨mem, ok, cursor, heap⟩ := deleteStep_of_objectRel rel.heap object step
    exact ⟨_, rfl, mem, ok, cursor, heap⟩
  · refine ⟨_, rfl, ?_⟩
    refine Eq.mpr (congrArg (Changed _ tables h' store m) (Hosting.wrap_delete rel object step)) ?_
    cases object with
    | erased =>
        simp only [specDel, pure, Except.pure, Except.ok.injEq] at step
        subst h'
        refine ⟨store.host.runtime.heap, ?_, rfl, rel⟩
        simp only [Word32.ofUInt32_ofNat_value, deleteIn, deleteObject_zero, Except.map]
        cases store.host.runtime.heap.readLiveHeader Word32.zero <;> rfl
    | tagged _ _ => simp [specDel, Spec.need, Spec.Value.loc?, Bind.bind, Except.bind] at step
    | heap l _ map heap =>
        simp only [specDel, Spec.need, Spec.Value.loc?, Bind.bind, Except.bind] at step
        split at step
        · cases step
        · rename_i c live
          have done : h' = h.setIfInBounds l { c with live := false, rc := 0 } := by
            revert step
            cases c.object <;> simp [Spec.ensure, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
            split <;> simp_all
          subst h'
          obtain ⟨mem, blocks, ok, cursor, post⟩ := delete_step rel.toStore (.heap l _ map heap) live
          exact ⟨{ mem with released := blocks }, ok, cursor, post.toMem⟩

end Updates

/-- A cache write, when the operation and the plain relation are known. -/
theorem _root_.Fir.Compiler.Primitives.MemRel.persist {out : MemoryState} {v : Spec.Value .bits32} (rel : MemRel reuse tables h mem m)
    (val : SpecObjectRel m a v) (step : Spec.persistAt h.size h v = .ok h')
    (ok : markPersistent mem a tables.descriptors = .ok out) (heap : HeapRel tables h' out m) :
    MemRel reuse tables h' out m :=
  match reuse, rel with
  | .frontier, _ => heap
  | .lists _, rel => ⟨heap, by
    rw [show out.released = _ from Keeps.markPersistent _ ok]
    exact rel.1.persist_free val step ok rel.2⟩

end FirTalos.HostedReuse
