import FirTalos.HostedStoreSteps

/-!
# One heap relation for the hosts with and without reuse

`MemRel reuse` is the heap relation; with reuse, the memory state must also
list its released blocks correctly. The steps without a result are here. They
have the same statement for both kinds of hosts, so the general simulation
needs one proof only. `HostedMemSteps` has the steps that allocate.
-/

set_option autoImplicit false
namespace FirTalos.HostedReuse
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps

variable {reuse : Bool} {tables : ClosureTables} {h h' : Spec.Heap .bits32} {mem : MemoryState} {m : AddrMap}
  {store : Wasm.Store Host} {a : Word32}

/-- `HeapRel`, and with reuse also a correct list of released blocks. -/
structure MemRel (reuse : Bool) (tables : ClosureTables) (h : Spec.Heap .bits32) (mem : MemoryState) (m : AddrMap) :
    Prop where
  heap : HeapRel tables h mem m
  free : reuse = true → Blocks mem.released h mem m

theorem memRel_false : MemRel false tables h mem m ↔ HeapRel tables h mem m := ⟨(·.heap), fun r => ⟨r, nofun⟩⟩

theorem MemRel.toStore (rel : MemRel true tables h store.host.runtime.heap m) : StoreRel tables h store m :=
  ⟨rel.heap, rel.free rfl⟩

theorem StoreRel.toMem (rel : StoreRel tables h (replaceHeap store mem) m) : MemRel true tables h mem m :=
  ⟨rel.heap, fun _ => rel.free⟩

theorem memRel_of_host (rel : hostHeapRel reuse tables h mem m) : MemRel reuse tables h mem m := by
  cases reuse
  · exact memRel_false.mpr rel.1
  · exact ⟨rel.1.1, fun _ => rel.2⟩

theorem MemRel.host (rel : MemRel reuse tables h mem m) (live : ∀ l a, m l = some a → Spec.LiveAt h l) :
    hostHeapRel reuse tables h mem m := by
  cases reuse
  · exact ⟨rel.heap, live⟩
  · exact ⟨⟨rel.heap, live⟩, rel.free rfl⟩

/-! ## Steps without a result -/

/-- The host function returns nothing, allocates nothing and keeps the relation. -/
def Changed (reuse : Bool) (tables : ClosureTables) (h' : Spec.Heap .bits32) (store : Wasm.Store Host) (m : AddrMap)
    (result : Wasm.HostResult Host) : Prop :=
  ∃ mem, result = .Return [] (replaceHeap store mem) ∧ mem.heapCursor = store.host.runtime.heap.heapCursor ∧
    MemRel reuse tables h' mem m

private theorem changed {result : Wasm.HostResult Host}
    (plain : ∃ mem, result = .Return [] (replaceHeap store mem) ∧
      mem.heapCursor = store.host.runtime.heap.heapCursor ∧ HeapRel tables h' mem m)
    (kept : reuse = true → Kept tables h' store m result) : Changed reuse tables h' store m result := by
  cases reuse
  · obtain ⟨mem, ok, cursor, heap⟩ := plain
    exact ⟨mem, ok, cursor, memRel_false.mpr heap⟩
  · obtain ⟨mem, ok, cursor, rel⟩ := kept rfl
    exact ⟨mem, ok, cursor, rel.toMem⟩

section Updates
variable (rel : MemRel reuse tables h store.host.runtime.heap m) {v x : Spec.Value .bits32}
include rel

theorem MemRel.objectSet {w : Word32} {i : Nat} {k : AbiKind}
    (val : SpecValueRel m (.word32 a) v) (field : SpecObjectRel m w x)
    (step : Spec.modifyCtor h v (fun c => do
      Spec.ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i x }) = .ok h') :
    Changed reuse tables h' store m
      ((objectSetFn i k).invoke store [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofNat w.value)]) :=
  changed (objectSetStep_of_heapRel rel.heap val field step) fun e => (e ▸ rel).toStore.objectSet val field step

theorem MemRel.usizeSet {slot : Nat} {u : Spec.USizeVal .bits32} (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => do
      let idx ← c.usizeIndex slot
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h') :
    Changed reuse tables h' store m
      ((usizeSetFn slot).invoke store [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofBitVec u)]) :=
  changed (usizeSetStep_of_heapRel rel.heap val step) fun e => (e ▸ rel).toStore.usizeSet val step

theorem MemRel.scalarSet {cv : ConcreteValue} {sv : Spec.ScalarValue .bits32} {slot off : Nat}
    (val : SpecValueRel m (.word32 a) v) (scalar : SpecValueRel m cv (.scalar sv))
    (step : Spec.modifyCtor h v (·.write slot off sv) = .ok h') :
    Changed reuse tables h' store m ((scalarSetFn slot off (scalarKind sv.type).abiKind).invoke store
      [.i32 (UInt32.ofNat a.value), physicalOfLane cv.toLaneValue]) :=
  changed (scalarSetStep_of_heapRel rel.heap val scalar step) fun e => (e ▸ rel).toStore.scalarSet val scalar step

theorem MemRel.setTag {tag : Nat} (fits : tag < UInt32.size) (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => .ok { c with tag := tag }) = .ok h') :
    Changed reuse tables h' store m ((setTagFn tag).invoke store [.i32 (UInt32.ofNat a.value)]) :=
  changed (setTagStep_of_heapRel fits rel.heap val step) fun e => (e ▸ rel).toStore.setTag fits val step

theorem MemRel.increment {n : Nat} {check : Bool} (val : SpecObjectRel m a v)
    (step : Spec.retains h v n check = .ok h') :
    Changed reuse tables h' store m ((incrementFn n check).invoke store [.i32 (UInt32.ofNat a.value)]) :=
  changed (incrementStep_of_objectRel rel.heap val step) fun e => (e ▸ rel).toStore.increment val step

/-- The host function of a decrement keeps the relation, in either model. -/
theorem MemRel.decrement (descriptors : store.host.closureDescriptors = tables.descriptors)
    (object : SpecObjectRel m a v) {check : Bool} {known : Option Nat}
    (released : Spec.release h v check known = .ok h') :
    ∃ f, FirTalos.Concrete.hostFnIn? reuse (.dec 1 check known) = some f ∧ f.params.length = 1 ∧ f.results.length = 0 ∧
      Changed reuse tables h' store m (f.invoke store [.i32 (UInt32.ofNat a.value)]) := by
  cases reuse
  · obtain ⟨mem, ok, cursor, heap⟩ := decrementStep_of_objectRel rel.heap descriptors object released
    exact ⟨_, rfl, rfl, rfl, mem, ok, cursor, memRel_false.mpr heap⟩
  · obtain ⟨mem, blocks, ok, cursor, post⟩ := decrement_step rel.toStore descriptors object released
    exact ⟨_, rfl, rfl, rfl, { mem with released := blocks }, ok, cursor, post.toMem⟩

end Updates

/-- A cache write, when the operation and the plain relation are known. -/
theorem MemRel.persist {out : MemoryState} {v : Spec.Value .bits32} (rel : MemRel reuse tables h mem m)
    (val : SpecObjectRel m a v) (step : Spec.persistAt h.size h v = .ok h')
    (ok : markPersistent mem a tables.descriptors = .ok out) (heap : HeapRel tables h' out m) :
    MemRel reuse tables h' out m :=
  ⟨heap, fun e => by
    rw [show out.released = _ from Keeps.markPersistent _ ok]
    exact rel.heap.persist_blocks val step ok (rel.free e)⟩

end FirTalos.HostedReuse
