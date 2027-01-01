module

public import FirTalos.HostedSteps
public import Fir.Compiler.HeapReuse
public import Fir.Wasm.Concrete.SpecHeapReleased

/-!
# Steps of the hosts that reuse released blocks

Every reusing host function returns with the new heap and the new list of
blocks, or it traps. It traps only if the operation also fails at the
frontier, so the exhaustion proofs for the frontier apply.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedReuse
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete

variable {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap} {store : Wasm.Store Host} {a : Word32}

/-- The heap relation of a store with its released blocks. -/
structure StoreRel (tables : ClosureTables) (h : Spec.Heap .bits32) (store : Wasm.Store Host) (m : AddrMap) : Prop where
  heap : HeapRel tables h store.host.runtime.heap m
  free : Free store.host.runtime.heap.released h store.host.runtime.heap m

/-- The three facts about an allocating step: the relation, the value and the space. -/
structure Alloc (tables : ClosureTables) (h : Spec.Heap .bits32) (store out : Wasm.Store Host) (m : AddrMap) (a : Word32)
    (obj : Spec.HeapObject .bits32) : Prop where
  ext : m.Extends (m.extend h.size a)
  rel : StoreRel tables (Spec.alloc h obj).1 out (m.extend h.size a)
  val : SpecValueRel (m.extend h.size a) (.word32 a) (Spec.alloc h obj).2
  spent : out.host.runtime.heap.heapCursor ≤ store.host.runtime.heap.heapCursor + objectBytes obj

/-- An allocating step returns the new object, or the operation fails at the frontier. -/
theorem allocStep_cases {op : MemoryState → Except ConcreteError (MemoryState × Word32)} {obj : Spec.HeapObject .bits32}
    (took : ∀ {t rest a}, allocateIn op store.host.runtime.heap.released store.host.runtime.heap = .ok (t, rest, a) →
      Took tables h store.host.runtime.heap t m a rest obj) :
    (∃ heap blocks a, allocStep op store = .Return [.i32 (UInt32.ofNat a.value)] (setHeap store heap blocks) ∧
      Alloc tables h store (setHeap store heap blocks) m a obj) ∨
    ∃ e, op store.host.runtime.heap = .error e ∧ allocStep op store = trap store (.runtime e.toTrap) := by
  unfold allocStep
  cases ran : allocateIn op store.host.runtime.heap.released store.host.runtime.heap with
  | error e => exact .inr ⟨e, (allocateIn_fails ran).1, rfl⟩
  | ok r =>
    obtain ⟨t, rest, a⟩ := r
    have := took ran
    exact .inl ⟨t, rest, a, rfl, this.ext, ⟨this.heap.withReleased _, this.free.withReleased _⟩, this.val, this.spent⟩

theorem leaf_step (rel : StoreRel tables h store m) {o : Spec.HeapObject .bits32}
    (fine : Primitives.answerable (.leaf o) = true) :
    (∃ heap blocks a, allocStep (Primitives.allocateLeaf · o) store =
        .Return [.i32 (UInt32.ofNat a.value)] (setHeap store heap blocks) ∧
      Alloc tables h store (setHeap store heap blocks) m a o) ∨
    ∃ e, Primitives.allocateLeaf store.host.runtime.heap o = .error e ∧
      allocStep (Primitives.allocateLeaf · o) store = trap store (.runtime e.toTrap) :=
  allocStep_cases fun ran => rel.heap.leaf_in rel.free fine ran

/-- A tagged result changes only the failure field. -/
theorem tagged_step (rel : StoreRel tables h store m) {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    (same : ∀ s, op s = .ok (s, a)) :
    allocStep op store = .Return [.i32 (UInt32.ofNat a.value)] (clearFailure store) := by
  unfold allocStep
  rw [allocateIn_tagged rel.free.blocks same]
  rfl

theorem ctor_step (rel : StoreRel tables h store m)
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array Word32} {xs : Array (Spec.Value .bits32)}
    (fits : Spec.layoutFits .bits32 .leanC info = true) (ref : info.isRef = true)
    (arity : fields.size = info.size) (count : xs.size = info.size)
    (words : ∀ (i : Nat) (x : Spec.Value .bits32), xs[i]? = some x → ∃ w, fields[i]? = some w ∧ SpecObjectRel m w x) :
    (∃ heap blocks a, allocStep (allocateConstructor · info fields) store =
        .Return [.i32 (UInt32.ofNat a.value)] (setHeap store heap blocks) ∧
      Alloc tables h store (setHeap store heap blocks) m a (.ctor (newCtor info xs))) ∨
    ∃ e, allocateConstructor store.host.runtime.heap info fields = .error e ∧
      allocStep (allocateConstructor · info fields) store = trap store (.runtime e.toTrap) :=
  allocStep_cases fun ran => rel.heap.ctor_in rel.free fits ref arity count words ran

theorem closure_step (rel : StoreRel tables h store m)
    {ks : Array AbiKind} {xs : Array (Spec.Value .bits32)} {lanes : Array LaneValue} {f : Lean.Name} {arity : Nat}
    (caps : Captures m ks xs lanes) (lt : xs.size < arity) (fits : arity < UInt32.size) (res : tables.resolves f ks = true) :
    (∃ heap blocks a, allocStep (allocateClosure · tables.dispatch tables.descriptors f arity ks lanes) store =
        .Return [.i32 (UInt32.ofNat a.value)] (setHeap store heap blocks) ∧
      Alloc tables h store (setHeap store heap blocks) m a (.closure f arity xs)) ∨
    ∃ e, allocateClosure store.host.runtime.heap tables.dispatch tables.descriptors f arity ks lanes = .error e ∧
      allocStep (allocateClosure · tables.dispatch tables.descriptors f arity ks lanes) store = trap store (.runtime e.toTrap) :=
  allocStep_cases fun ran => rel.heap.closure_in rel.free caps lt fits res ran

/-- A decrement never fails when the source does not. -/
theorem decrement_step (rel : StoreRel tables h store m) (descriptors : store.host.closureDescriptors = tables.descriptors)
    {v : Spec.Value .bits32} (object : SpecObjectRel m a v) {check : Bool} {known : Option Nat}
    (released : Spec.release h v check known = .ok h') :
    ∃ heap blocks, decrementReuse 1 check store [.i32 (UInt32.ofNat a.value)] = .Return [] (setHeap store heap blocks) ∧
      heap.heapCursor = store.host.runtime.heap.heapCursor ∧ StoreRel tables h' (setHeap store heap blocks) m := by
  obtain ⟨t, blocks, ok, cursor, heap, ⟨headers, numbers⟩, free⟩ :=
    rel.heap.dec_blocks (CountStable.and (CanonicalFrom.stable (low := 0)) Numbers.stable)
      ⟨rel.free.headers, rel.free.numbers⟩ rel.free.blocks object released
  refine ⟨t, blocks, ?_, cursor, heap.withReleased _, ⟨free.withReleased _, headers.withReleased _, numbers⟩⟩
  rw [← descriptors] at ok
  simp only [decrementReuse, releaseStep, releaseMany, clearFailure, Word32.ofUInt32_ofNat_value,
    List.replicate_succ, List.replicate_zero, List.foldlM_cons, List.foldlM_nil, ok, bind, Except.bind, pure, Except.pure]
  rfl

theorem delete_step (rel : StoreRel tables h store m) {l : Spec.Location} {c : Spec.HeapCell .bits32}
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c) :
    ∃ heap blocks, deleteReuse store [.i32 (UInt32.ofNat a.value)] = .Return [] (setHeap store heap blocks) ∧
      heap.heapCursor = store.host.runtime.heap.heapCursor ∧
      StoreRel tables (h.setIfInBounds l {c with live := false, rc := 0}) (setHeap store heap blocks) m := by
  obtain ⟨t, rest, ok, cursor, heap, free⟩ := rel.heap.delete_in rel.free val live
  refine ⟨t, rest, ?_, cursor, heap.withReleased _, free.withReleased _⟩
  simp only [deleteReuse, releaseStep, clearFailure, Word32.ofUInt32_ofNat_value, ok]
  rfl

end FirTalos.HostedReuse
