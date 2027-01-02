import FirTalos.Binary.NatDivScanLoop

/-! # The initial remainder and the byte-exact inverse of the packed scan -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivScan
open Wasm FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivReversible (radix)
open FirTalos.Binary.NatDivBit (Frame Register)
open FirTalos.Binary.NatDivPreload (ptr walk)
open FirTalos.Binary.NatDivUnload (unload)
open FirTalos.Binary.NatDivMemory (Digits)
open FirTalos.Concrete.ResidentMemoryRel
open private write from FirTalos.Binary.NatDivFrame
open private different from FirTalos.Binary.NatDivShiftValue
open private lane from FirTalos.Binary.NatDivMemory
open private low_same from FirTalos.Binary.NatDivScanMemory

structure Inputs (l : Layout) (x y : Nat) (m : Mem) : Prop where
  bounds : Bounds l.p m
  left : Digits m (l.left.toNat + 32) (l.top+l.p.b) x
  right : Digits m (l.p.rhs.toNat + 32) l.p.b y
  large : 2 ≤ l.p.b
  width : x < radix^(l.top+l.p.b)
  small : x / radix^(l.top+1) < y
  fit : y < radix^l.p.b

variable {l : Layout} {x y : Nat} {m t : Mem}

theorem raw_ptr (l : Layout) (j : Nat) : ptr l.p.raw j = ptr l.left (l.top+j) := by
  unfold ptr
  rw [l.base]
  congr 1
  omega

theorem displaced (h : Inputs l x y m) :
    m.read64 (ptr l.p.raw 0) = digit x l.top := by
  rw [raw_ptr, Nat.add_zero]
  have := l.pos
  exact h.left _ (by omega)

def pack (l : Layout) (m : Mem) :=
  (walk l.p.raw m (l.p.b-1)).write64 (ptr l.p.raw (l.p.b-1)) 0

private theorem walk_value (h : Inputs l x y m) (i : Nat) (lt : i < l.p.b) :
    let t := walk l.p.raw m i
    Frame l.p m t ∧ Digits t (l.p.rhs.toNat+32) l.p.b y ∧
      ∀ j < l.p.b, t.read64 (ptr l.p.raw j) = digit x (l.top + (if j < i then j+1 else j)) := by
  induction i with
  | zero =>
    refine ⟨Frame.refl _ _, h.right, ?_⟩
    intro j hj
    rw [raw_ptr, ite_eq_right (Nat.not_lt_zero _)]
    exact h.left _ (by omega)
  | succ i ih =>
    obtain ⟨fr,right,words⟩ := ih (by omega)
    let t := walk l.p.raw m i
    let a := t.read64 (ptr l.p.raw i + 8)
    obtain ⟨step,dy⟩ := write (fr.bounds h.bounds) (show i < l.p.b by omega) right a
    refine ⟨fr.trans step, dy, ?_⟩
    intro j hj
    change (t.write64 (ptr l.p.raw i) a).read64 (ptr l.p.raw j) = _
    by_cases same : i = j
    · subst j
      have next : ptr l.p.raw i + 8 = ptr l.p.raw (i+1) := by
        unfold ptr
        rw [show l.p.raw.toNat + 32 + 8*(i+1) = l.p.raw.toNat + 32 + 8*i + 8 by omega,
          UInt32.ofNat_add _ 8]
        rfl
      rw [read64_write64_self, ite_eq_left (Nat.lt_succ_self _)]
      unfold a t
      rw [next, words (i+1) lt, ite_eq_right (by omega)]
    rw [different h.bounds.xSize (by omega) hj same]
    unfold t
    rw [words j hj]
    simp only [show j < i+1 ↔ j < i by omega]

theorem packed (h : Inputs l x y m) :
    Frame l.all m (pack l m) ∧ Position l x y (l.top+1) (pack l m) := by
  have large := h.large
  have last : l.p.b-1 < l.p.b := by omega
  obtain ⟨fr,right,words⟩ := walk_value h (l.p.b-1) last
  obtain ⟨step,dy⟩ := write (fr.bounds h.bounds) last right 0
  have all : Frame l.p m (pack l m) := fr.trans step
  refine ⟨whole _ all, ⟨all.bounds h.bounds, ?_, dy⟩, ?_⟩
  · intro j hj
    have digit_eq : digit (rem x y (l.top+1)) j = digit x (l.top+(j+1)) := by
      unfold digit rem
      rw [Nat.mod_eq_of_lt h.small, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show l.top+1+j = l.top+(j+1) by omega]
    change (pack l m).read64 (ptr l.p.raw j) = digit (rem x y (l.top+1)) j
    rw [digit_eq, pack]
    by_cases same : l.p.b-1 = j
    · subst j
      rw [read64_write64_self, show l.p.b-1+1 = l.p.b by omega, digit, Nat.div_eq_of_lt h.width]
      rfl
    rw [different h.bounds.xSize last hj same, words j hj, ite_eq_left (by omega)]
  · intro j hj
    rw [low_same h.bounds all hj, ite_eq_left (by omega)]
    exact h.left _ (by omega)

/-- Compare the packed memory to a fresh packing of the reference. The
reference can include the final result block, since the argument uses only
its dividend and divisor digits and the frame outside the dividend. -/
theorem repacked (h : Inputs l x y m) (frame : Frame l.all m t)
    (endPos : Position l x y (l.top+1) t) : t = pack l m := by
  obtain ⟨fr,pos⟩ := packed h
  have eq := fr.symm.trans frame
  have words (i : Nat) (lt : i < l.top+l.p.b) :
      t.read64 (ptr l.left i) = (pack l m).read64 (ptr l.left i) := by
    by_cases low : i < l.top
    · exact (endPos.digits i low).trans (pos.digits i low).symm
    let j := i-l.top
    have hj : j < l.p.b := by unfold j; omega
    have same : ptr l.left i = ptr l.p.raw j := by rw [raw_ptr, Nat.add_sub_of_le (by omega)]
    rw [same]
    exact (endPos.reg.left j hj).trans (pos.reg.left j hj).symm
  have bytes : t.bytes = (pack l m).bytes := by
    funext j
    by_cases out : j < l.left.toNat+32 ∨ l.left.toNat+32+8*(l.top+l.p.b) ≤ j
    · exact eq.other j out
    let i := (j-(l.left.toNat+32))/8
    have lt : i < l.top+l.p.b := by unfold i; omega
    have := (size l h.bounds).1
    have addr : (ptr l.left i).toNat = l.left.toNat+32+8*i := UInt32.toNat_ofNat_of_lt' (by omega)
    apply lane (words i lt) <;> rw [addr] <;> unfold i <;> omega
  have pages := eq.pages
  generalize pack l m = a at pages bytes ⊢
  cases t
  cases a
  congr

theorem unpack (h : Inputs l x y m) (frame : Frame l.all m t)
    (endPos : Position l x y (l.top+1) t) :
    (unload l.p.raw (l.p.b-1) t).write64 (ptr l.p.raw 0) (digit x l.top) = m := by
  rw [repacked h frame endPos, ← displaced h]
  have := h.bounds.xSize
  have := l.pos
  exact NatDivUnload.restore_prefix _ _ _ _ (by omega)

end FirTalos.Binary.NatDivScan
