import FirTalos.Binary.NatDivTrim

/-! # Framing the copy of the exact result against both operand regions -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivOutput
open Wasm Fir.Wasm.Concrete FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivBit (Frame Register)
open FirTalos.Binary.NatDivMemory (Digits)
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivReversible (radix)
open private read_other from FirTalos.Binary.NatDivUnload

structure Writable (l : Layout) (out : UInt32) (k : Nat) (m : Mem) : Prop where
  size : out.toNat + 32 + 8*k ≤ UInt32.size
  room : out.toNat + 32 + 8*k ≤ m.pages * 65536
  left : l.left.toNat + 32 + 8*(l.top+l.p.b) ≤ out.toNat + 32 ∨
    out.toNat + 32 + 8*k ≤ l.left.toNat + 32
  right : l.p.rhs.toNat + 32 + 8*l.p.b ≤ out.toNat + 32 ∨
    out.toNat + 32 + 8*k ≤ l.p.rhs.toNat + 32

def fill (out : UInt32) (z : Nat) (m : Mem) : Nat → Mem
  | 0 => m
  | i+1 => (fill out z m i).write64 (ptr out i) (digit z i)

variable {l : Layout} {out : UInt32} {x y z i k : Nat} {m t : Mem}

theorem pages (out : UInt32) (z : Nat) (m : Mem) (i : Nat) :
    (fill out z m i).pages = m.pages := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem Writable.same (b : Writable l out k m) (eq : t.pages = m.pages) : Writable l out k t :=
  ⟨b.size, by rw [eq]; exact b.room, b.left, b.right⟩

private theorem keep (b : Writable l out k m) (z : Nat) (le : i ≤ k)
    {r : UInt32} {j : Nat} (sz : r.toNat+32+8*j+8 ≤ UInt32.size)
    (sep : r.toNat+32+8*j+8 ≤ out.toNat+32 ∨ out.toNat+32+8*k ≤ r.toNat+32+8*j) :
    (fill out z m i).read64 (ptr r j) = m.read64 (ptr r j) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fill, read_other, ih (by omega)]
    have := b.size
    unfold ptr
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

private theorem right (b : Writable l out k m) (bounds : Bounds l.p m)
    (h : Digits m (l.p.rhs.toNat+32) l.p.b y) (z : Nat) (le : i ≤ k) :
    Digits (fill out z m i) (l.p.rhs.toNat+32) l.p.b y := by
  intro j hj
  have := bounds.ySize
  have := b.right
  exact (keep b z le (r := l.p.rhs) (j := j) (by omega) (by omega)).trans (h j hj)

private theorem bounds (h : Bounds l.p m) (out : UInt32) (z i : Nat) :
    Bounds l.p (fill out z m i) :=
  ⟨h.xSize, h.ySize, by rw [pages]; exact h.xRoom, by rw [pages]; exact h.yRoom, h.apart⟩

theorem keep_inputs (b : Writable l out k m) (h : Inputs l x y m) (z : Nat) (le : i ≤ k) :
    Inputs l x y (fill out z m i) := by
  refine ⟨bounds h.bounds out z i, ?_, right b h.bounds h.right z le,
    h.large, h.width, h.small, h.fit⟩
  intro j hj
  have := (size l h.bounds).1
  have := b.left
  exact (keep b z le (r := l.left) (j := j) (by omega) (by omega)).trans (h.left j hj)

theorem keep_position (b : Writable l out k m) (h : Position l x y 0 m) (z : Nat) (le : i ≤ k) :
    Position l x y 0 (fill out z m i) := by
  have := (size l h.reg.bounds).1
  have := b.left
  have := l.base
  refine ⟨⟨bounds h.reg.bounds out z i, ?_, right b h.reg.bounds h.reg.right z le⟩, ?_⟩
  · intro j hj
    exact (keep b z le (r := l.p.raw) (j := j) (by omega) (by omega)).trans (h.reg.left j hj)
  · intro j hj
    exact (keep b z le (r := l.left) (j := j) (by omega) (by omega)).trans (h.digits j hj)

/-- Apply the same writes to the reference memory. This gives the
frame required by reverse_wp even if the answer precedes the operands. -/
theorem fill_frame (h : Frame l.all m t) (out : UInt32) (z i : Nat) :
    Frame l.all (fill out z m i) (fill out z t i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    refine ⟨ih.pages, ?_⟩
    intro j hj
    simp only [fill, Mem.write64, ih.other j hj]

theorem length_fits (h : Inputs l x y m) (q : Bool) :
    0 < (naturalLimbs (result q x y)).length ∧
      (naturalLimbs (result q x y)).length ≤ width q l := by
  let z := result q x y
  have positive : 0 < width q l := by unfold width; split; omega; exact l.pos
  have high := width_fits h q
  by_cases zero : result q x y = 0
  · rw [zero, one_limb (by decide : 0 < radix)]
    exact ⟨by decide, positive⟩
  obtain ⟨lower, _⟩ := naturalLimbs_pow_bounds _ (Nat.pos_of_ne_zero zero)
  have short : (naturalLimbs (result q x y)).length-1 < width q l := by
    apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_lt_of_le (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < radix) ge)
      lower) high
  rw [NatShortDivision.limb_count] at short ⊢
  omega

end FirTalos.Binary.NatDivOutput
