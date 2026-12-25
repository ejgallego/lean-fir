import Fir.Compiler.PrimitiveHeap
import Fir.Compiler.HeapClosureCall
import Fir.Wasm.Concrete.SpecHeapReuse

/-!
# Which operations may allocate in a released block

`HeapRel.allocateIn` has one premise per operation. This file proves it for
leaf objects, constructors and closures. An operation that returns a tagged
value allocates nothing.
-/

set_option autoImplicit false
namespace Fir.Wasm.Concrete.SpecHeap
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Lean.Compiler (LCNF.CtorInfo)

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {s t : MemoryState} {m : AddrMap} {a : Word32}
  {blocks rest : ReleasedBlockIndex}

/-- What an allocation in `h` gives, in a released block or at the frontier. -/
structure Took (tables : ClosureTables) (h : Spec.Heap .bits32) (s t : MemoryState) (m : AddrMap) (a : Word32)
    (rest : ReleasedBlockIndex) (obj : Spec.HeapObject .bits32) : Prop where
  ext : m.Extends (m.extend h.size a)
  heap : HeapRel tables (Spec.alloc h obj).1 t (m.extend h.size a)
  val : SpecValueRel (m.extend h.size a) (.word32 a) (Spec.alloc h obj).2
  free : Blocks rest (Spec.alloc h obj).1 t (m.extend h.size a)
  growth : s.heapCursor ≤ t.heapCursor
  spent : t.heapCursor ≤ s.heapCursor + objectBytes obj

theorem HeapRel.leaf_in (rel : HeapRel tables h s m) (free : Blocks blocks h s m) {o : Spec.HeapObject .bits32}
    (fine : Primitives.answerable (.leaf o) = true)
    (ran : allocateIn (Primitives.allocateLeaf · o) blocks s = .ok (t, rest, a)) : Took tables h s t m a rest o := by
  obtain ⟨ext, heap, val, free, growth, spent⟩ := rel.alloc_in (bytes := cellBytes o) (obj := o) free
    (fun v mem => by
      have leaf := Primitives.answerable_isLeaf fine
      cases o <;> first | (cases leaf; done) | exact absurd mem (Array.not_mem_empty _))
    (fun rel _ ok => by
      have p := Primitives.allocateLeaf_placed rel fine ok
      exact ⟨p.frontier, p.growth, p.fresh, p.heap, p.cell _, p.spent⟩) ran
  exact ⟨ext, heap, val, free, growth, Nat.le_trans spent (Nat.add_le_add_left (cellBytes_le o) _)⟩

theorem HeapRel.ctor_in (rel : HeapRel tables h s m) (free : Blocks blocks h s m)
    {info : LCNF.CtorInfo} {fields : Array Word32} {xs : Array (Spec.Value .bits32)}
    (fits : Spec.layoutFits .bits32 .leanC info = true) (ref : info.isRef = true)
    (arity : fields.size = info.size) (count : xs.size = info.size)
    (words : ∀ (i : Nat) (x : Spec.Value .bits32), xs[i]? = some x → ∃ w, fields[i]? = some w ∧ SpecObjectRel m w x)
    (ran : allocateIn (allocateConstructor · info fields) blocks s = .ok (t, rest, a)) :
    Took tables h s t m a rest (.ctor (newCtor info xs)) := by
  obtain ⟨ext, heap, val, free, growth, spent⟩ := rel.alloc_in (bytes := (ConstructorLayout.ofInfo info).allocationBytes)
    (obj := .ctor (newCtor info xs)) free
    (fun v mem => by
      obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
      obtain ⟨w, _, val⟩ := words i v at_
      exact ⟨w, val⟩)
    (fun {h₀ s₀ t₀ a₀} rel size ok => by
      have ⟨_, next, _⟩ := rel.alloc_ctor_new fits ref arity count words ok
      obtain ⟨nonempty, tag, sz, usize, ssize⟩ := layoutFits_bits32_ref_bounds fits ref
      have growth := allocateConstructor_nonempty_prefixExtension _ _ info fields _ rel.frontier arity nonempty tag sz usize ssize ok
      obtain ⟨_, alloc, _, _⟩ := allocateConstructor_nonempty_decompose _ _ info fields _ arity nonempty tag sz usize ssize ok
      rw [← size]
      exact .of_rel next growth (Nat.le_of_eq (rel.frontier.allocateObject_address alloc).symm)
        (rel.ctor_spent fits ref arity ok)) ran
  refine ⟨ext, heap, val, free, growth, Nat.le_trans spent (Nat.add_le_add_left ?_ _)⟩
  have same : (ConstructorLayout.ofInfo info).allocationBytes = cellBytes (.ctor (newCtor info xs)) := by
    simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, count, Fir.Wasm.Concrete.target, Nat.add_assoc]
  rw [same]
  exact cellBytes_le _

theorem HeapRel.closure_in (rel : HeapRel tables h s m) (free : Blocks blocks h s m)
    {ks : Array Fir.Wasm.AbiKind} {xs : Array (Spec.Value .bits32)} {lanes : Array LaneValue} {f : Lean.Name} {arity : Nat}
    (caps : Captures m ks xs lanes) (lt : xs.size < arity) (fits : arity < UInt32.size) (res : tables.resolves f ks = true)
    (ran : allocateIn (allocateClosure · tables.dispatch tables.descriptors f arity ks lanes) blocks s = .ok (t, rest, a)) :
    Took tables h s t m a rest (.closure f arity xs) := by
  obtain ⟨ext, heap, val, free, growth, spent⟩ := rel.alloc_in (bytes := objectBytes (.closure f arity xs)) (obj := .closure f arity xs) free
    (fun v mem => by
      obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
      have lt := (Array.getElem?_eq_some_iff.mp at_).1
      obtain ⟨_, w, _, val⟩ := caps.slot i _ v (Array.getElem?_eq_getElem (by rw [caps.count]; exact lt)) at_
      exact ⟨w, val⟩)
    (fun {h₀ s₀ t₀ a₀} rel size ok => by
      obtain ⟨_, next, _, spent⟩ := rel.alloc_closure caps lt fits res ok
      obtain ⟨i, j, hi, hj⟩ := ClosureTables.ids res
      have lt' : lanes.size < arity := by rw [caps.size]; exact lt
      have post := allocateClosure_block _ _ tables.dispatch tables.descriptors f arity ks lanes
        _ i j rel.frontier (caps.count.trans caps.size.symm) lt' hi hj fits (Nat.lt_trans lt' fits) caps.typed ok
      rw [← size]
      exact .of_rel next post.frame (Nat.le_of_eq post.fresh.symm) spent) ran
  exact ⟨ext, heap, val, free, growth, spent⟩

/-- An operation that returns a tagged value leaves the blocks and the heap as they are. -/
theorem allocateIn_tagged (free : Blocks blocks h s m) {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    (same : ∀ s, op s = .ok (s, a)) : allocateIn op blocks s = .ok (s, blocks, a) := by
  cases ran : allocateIn op blocks s with
  | error e =>
    cases (allocateIn_fails ran).1.symm.trans (same s)
  | ok r =>
    unfold allocateIn at ran
    simp only [same, Nat.sub_self] at ran
    split at ran
    · exact ran.symm
    · next b rest found =>
      have take := ReleasedBlockIndex.takeExact_sound found
      have least := (free.fits b ((takeExact_perm take).mem_iff.mpr (List.mem_cons_self ..))).2.2
      rw [take.selectedExact] at least
      cases least

/-- An explicit deletion frees one block. -/
theorem HeapRel.delete_in (rel : HeapRel tables h s m) (free : Blocks blocks h s m) {l : Spec.Location} {c : Spec.HeapCell .bits32}
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c) :
    ∃ t rest, deleteIn (s, blocks) a = .ok (t, rest) ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables (h.setIfInBounds l {c with live := false, rc := 0}) t m ∧
      Blocks rest (h.setIfInBounds l {c with live := false, rc := 0}) t m := by
  cases val with
  | heap _ _ map heap =>
    obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
    obtain ⟨hdr, read, _, _, obj⟩ := rel.at_live atCell alive map
    obtain ⟨t, write, cursor, image⟩ := rel.update_header atCell alive map read
      (next := {c with live := false, rc := 0}) (new := hdr.forRelease) (by simp)
    have nonzero : (a == Word32.zero) = false := by
      change (a.value == 0) = false
      apply beq_eq_false_iff_ne.mpr
      intro zero
      simp [Word32.classify, zero] at heap
    refine ⟨t, blocks.free a hdr, ?_, cursor, image, ?_⟩
    · simp [deleteIn, deleteObject, nonzero, heap, read, liftMemory, bind, Except.bind, obj.not_promoted read, write, Except.map]
    · have dead := free.dead rel atCell alive map read (next := {c with live := false, rc := 0}) rfl write
      unfold ReleasedBlockIndex.free
      split
      · exact dead
      · exact dead.sub (List.sublist_cons_self ..)

end Fir.Wasm.Concrete.SpecHeap
