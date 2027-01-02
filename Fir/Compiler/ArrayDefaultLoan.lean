module

public import Fir.Compiler.ArrayHost

@[expose] public section

set_option autoImplicit false

/-!
# A lent default must keep its count

`Array.get!InternalBorrowed` lends its result. Out of bounds this is the default,
so the source heap does not change. A helper that retains the default first, as
`lean_array_get_borrowed` does, takes a share that nobody releases, and the memory
then no longer represents the source heap. The emitted helper does not.
-/

namespace Fir.Compiler.Primitives

open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap

/-- After one retain without an owner, no address map relates the default's
address to the unchanged source cell. -/
theorem retained_loan_unrelated {tables : ClosureTables} {s t : MemoryState} {am am' : AddrMap}
    {h : Heap .bits32} {l : Location} {a : Word32} {c : HeapCell .bits32}
    (rel : HeapRel tables h s am) (map : am l = some a) (heap : a.classify = .heap)
    (cell : h[l]? = some c) (live : c.live = true) (counted : c.persistent = false ∧ c.frozen = false)
    (inc : incrementReference s a 1 true = .ok t) (map' : am' l = some a) :
    ¬ HeapRel tables h t am' := by
  intro after
  have run : retains h (.object (.heap l)) = .ok (h.setIfInBounds l (c.retain 1)) := by
    rw [retains_cell, cell]; simp [live]
  obtain ⟨t', inc', _, next⟩ := rel.inc_value (.heap l a map heap) run
  cases inc.symm.trans inc'
  have lt := (Array.getElem?_eq_some_iff.mp cell).1
  have cell' : (h.setIfInBounds l (c.retain 1))[l]? = some (c.retain 1) := by simp [lt]
  obtain ⟨hdr, read, _, old, _⟩ := after.at_live cell live map'
  obtain ⟨hdr', read', _, new, _⟩ := next.at_live cell' ((retainFacts c 1).1.trans live) map
  cases read.symm.trans read'
  obtain ⟨_, froz, counts⟩ := old
  obtain ⟨_, froz', counts'⟩ := new
  rw [counted.2] at froz
  rw [froz] at froz'
  simp only [counted.1, counted.2] at counts
  have same : hdr.refCount.toNat = c.rc := by simp at counts; exact counts.2.2
  unfold HeapCell.retain at froz' counts'
  simp only [live, counted.1, counted.2, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
    at froz' counts'
  split at froz'
  · cases froz'
  · next small =>
    have more : hdr.refCount.toNat = c.rc + 1 := by
      simp only [small, ite_false] at counts'
      simp at counts'
      exact counts'.2
    omega

end Fir.Compiler.Primitives
