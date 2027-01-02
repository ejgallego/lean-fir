module

public import Fir.Compiler.PrimitiveHost

/-!
# Separation for the reversible division pass

The worker must retain separation from the typed call. Framing each
operand against released blocks alone would allow overlapping operands.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.NatDivInputs

open Fir.LeanIR Fir.Compiler.Primitives Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

variable {tables : ClosureTables} {s : MemoryState} {am : AddrMap} {h : Spec.Heap .bits32}

/-- The gap tested by the wide path rules out equal values. -/
theorem wide_order {x y : Nat} (gap : 32 ≤ x.log2 - y.log2) : y < x := by
  apply Nat.lt_of_not_ge
  intro h
  by_cases zero : x = 0
  · subst x
    simp at gap
  have := (Nat.le_log2 (by omega : y ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le zero) h)
  omega

private theorem operand {l : Spec.Location} {a : Word32} {c : Spec.HeapCell .bits32} {x : Nat}
    (heap : HeapRel tables h s am)
    (value : SpecValueRel am (.word32 a) (.object (.heap l)))
    (live : LiveValue h (.object (.heap l)))
    (atLoc : h[l]? = some c) (num : c.object = .natural x) :
    c.live = true ∧ am l = some a ∧ ∃ hdr, s.readLiveHeader a = .ok hdr ∧
      a.value + hdr.allocationBytes.toNat ≤ s.heapCursor ∧
      32 + 8 * hdr.aux1.toNat ≤ hdr.allocationBytes.toNat := by
  cases value with
  | heap _ _ mapped _ =>
    obtain ⟨c', eq, alive⟩ := live l rfl
    cases atLoc.symm.trans eq
    obtain ⟨a', eq', _, hdr, read, bound, _, obj⟩ := heap.live l c atLoc alive
    cases mapped.symm.trans eq'
    simp only [ObjectRel, num] at obj
    exact ⟨alive, mapped, hdr, read, bound, obj.2.2.1⟩

/-- On unequal natural arguments each eight-byte write to the dividend
is below the frontier and misses the entire live divisor block. -/
theorem dividend_frame {l r : Spec.Location} {a b : Word32} {c d : Spec.HeapCell .bits32}
    {x y : Nat} {left right : Header}
    (heap : HeapRel tables h s am)
    (va : SpecValueRel am (.word32 a) (.object (.heap l)))
    (vb : SpecValueRel am (.word32 b) (.object (.heap r)))
    (la : LiveValue h (.object (.heap l))) (lb : LiveValue h (.object (.heap r)))
    (ca : h[l]? = some c) (cb : h[r]? = some d)
    (xa : c.object = .natural x) (yb : d.object = .natural y)
    (ra : s.readLiveHeader a = .ok left) (rb : s.readLiveHeader b = .ok right)
    (order : y < x) :
    a ≠ b ∧ ∀ i < left.aux1.toNat, let p := a.value + 32 + 8 * i
      p + 8 ≤ s.heapCursor ∧
      (p + 8 ≤ b.value ∨ b.value + right.allocationBytes.toNat ≤ p) := by
  obtain ⟨alive, ma, ha, read, bound, size⟩ := operand heap va la ca xa
  obtain ⟨alive', mb, hb, read', _, size'⟩ := operand heap vb lb cb yb
  cases ra.symm.trans read
  cases rb.symm.trans read'
  have ne : l ≠ r := by
    rintro rfl
    cases ca.symm.trans cb
    cases xa.symm.trans yb
    exact (Nat.lt_irrefl _ order)
  have := heap.disjoint _ _ _ _ _ _ _ _ ne ca alive cb alive' ma mb ra rb
  constructor
  · intro same
    have eq := congrArg Word32.value same
    omega
  intro i hi p
  unfold p
  omega

end FirTalos.Binary.NatDivInputs
