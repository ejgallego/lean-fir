import FirTalos.Binary.NatDivBit

/-! # Framing the remainder through a forward or backward bit step -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivBit
open Wasm FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivReversible (radix)
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivMemory (Digits)
open FirTalos.Binary.NatDivLeftLoop (shift)
open FirTalos.Binary.NatDivRightLoop (back)
open FirTalos.Concrete.ResidentMemoryRel
open private bit_out from FirTalos.Binary.NatDivRightLoop
open private lane from FirTalos.Binary.NatDivMemory
open private read_other from FirTalos.Binary.NatDivUnload
open private different from FirTalos.Binary.NatDivShiftValue

structure Frame (p : Area) (m t : Mem) : Prop where
  pages : t.pages = m.pages
  other : ∀ j, j < p.raw.toNat + 32 ∨ p.raw.toNat + 32 + 8*p.b ≤ j → t.bytes j = m.bytes j

variable {p : Area} {m t u : Mem} {r y : Nat}

theorem Frame.refl (p : Area) (m : Mem) : Frame p m m := ⟨rfl, fun _ _ => rfl⟩

theorem Frame.symm (h : Frame p m t) : Frame p t m :=
  ⟨h.pages.symm, fun j hj => (h.other j hj).symm⟩

theorem Frame.trans (h : Frame p m t) (k : Frame p t u) : Frame p m u :=
  ⟨k.pages.trans h.pages, fun j hj => (k.other j hj).trans (h.other j hj)⟩

theorem Frame.bounds (h : Frame p m t) (b : Bounds p m) : Bounds p t :=
  ⟨b.xSize, b.ySize, h.pages.symm ▸ b.xRoom, h.pages.symm ▸ b.yRoom, b.apart⟩

theorem Frame.eq (h : Frame p m t) (b : Bounds p m)
    (a : Digits m (p.raw.toNat + 32) p.b r) (d : Digits t (p.raw.toNat + 32) p.b r) :
    t = m := by
  have bytes : t.bytes = m.bytes := by
    funext j
    by_cases out : j < p.raw.toNat + 32 ∨ p.raw.toNat + 32 + 8*p.b ≤ j
    · exact h.other j out
    let i := (j - (p.raw.toNat + 32)) / 8
    have lt : i < p.b := by unfold i; omega
    have := b.xSize
    have eq : (ptr p.raw i).toNat = p.raw.toNat + 32 + 8*i := UInt32.toNat_ofNat_of_lt' (by omega)
    apply lane (a := ptr p.raw i) ((d i lt).trans (a i lt).symm) <;> rw [eq] <;> unfold i <;> omega
  cases t
  cases m
  have := h.pages
  congr

structure Register (p : Area) (m : Mem) (r y : Nat) : Prop where
  bounds : Bounds p m
  left : Digits m (p.raw.toNat + 32) p.b r
  right : Digits m (p.rhs.toNat + 32) p.b y

private theorem write {i : Nat} (b : Bounds p m) (lt : i < p.b)
    (dy : Digits m (p.rhs.toNat + 32) p.b y) (d : UInt64) :
    Frame p m (m.write64 (ptr p.raw i) d) ∧
    Digits (m.write64 (ptr p.raw i) d) (p.rhs.toNat + 32) p.b y := by
  have := b.xSize
  have eq : (ptr p.raw i).toNat = p.raw.toNat + 32 + 8*i := UInt32.toNat_ofNat_of_lt' (by omega)
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro j hj
    simp (disch := omega) only [Mem.write64, ite_eq_right]
  · intro j hj
    change (m.write64 _ _).read64 (ptr p.rhs j) = _
    rw [read_other]
    · exact dy j hj
    · have := b.ySize
      have ij : (ptr p.rhs j).toNat = p.rhs.toNat + 32 + 8*j := UInt32.toNat_ofNat_of_lt' (by omega)
      have := b.apart i lt
      dsimp only at this
      rw [eq, ij]
      omega

theorem shifted (h : Register p m r y) (c : UInt64) (i : Nat) (le : i ≤ p.b) :
    Frame p m (shift p.raw m c i).1 ∧
      Digits (shift p.raw m c i).1 (p.rhs.toNat + 32) p.b y := by
  induction i with
  | zero => exact ⟨Frame.refl _ _, h.right⟩
  | succ i ih =>
    obtain ⟨frame, dy⟩ := ih (by omega)
    let pair := shift p.raw m c i
    obtain ⟨next, right⟩ := write (frame.bounds h.bounds) le dy
      ((pair.1.read64 (ptr p.raw i) <<< 1) ||| pair.2)
    exact ⟨frame.trans next, right⟩

/-- A reference memory for the inverse shift, with arbitrary original
digits in the remainder region. The proof constructs no Wasm allocation. -/
private theorem reference (b : Bounds p m) (dy : Digits m (p.rhs.toNat + 32) p.b y) (z : Nat) :
    ∃ t, Frame p m t ∧ Register p t z y := by
  have build (i : Nat) (le : i ≤ p.b) : ∃ t, Frame p m t ∧
      Digits t (p.rhs.toNat + 32) p.b y ∧ Digits t (p.raw.toNat + 32) i z := by
    induction i with
    | zero => exact ⟨m, Frame.refl _ _, dy, fun _ h => by omega⟩
    | succ i ih =>
      obtain ⟨t, frame, right, dx⟩ := ih (by omega)
      obtain ⟨step, next⟩ := write (frame.bounds b) le right (digit z i)
      refine ⟨_, frame.trans step, next, ?_⟩
      intro j hj
      change (t.write64 _ _).read64 (ptr p.raw j) = _
      by_cases eq : i = j
      · subst j
        rw [read64_write64_self]
        rfl
      rw [different b.xSize le (by omega) eq]
      exact dx j (by omega)
  obtain ⟨t, frame, right, dx⟩ := build p.b (Nat.le_refl _)
  exact ⟨t, frame, frame.bounds b, dx, right⟩

theorem unshift {c : UInt64} (h : Register p m r y)
    (fit : y < radix^p.b) (lt : r < 2*y) (carry : c.toNat = r / radix^p.b) :
    let t := back p.raw p.b m c
    Frame p m t.1 ∧ Register p t.1 (r/2) y ∧ t.2.toNat % 2 = r % 2 := by
  obtain ⟨orig, frame, reg⟩ := reference h.bounds h.right (r/2)
  let bit := UInt64.ofNat (r%2)
  have low : bit.toNat = r % 2 := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have small : bit.toNat ≤ 1 := by omega
  obtain ⟨digits, high, _⟩ := NatDivShiftValue.shift_value reg.bounds.xSize reg.left
    (show r/2 < y by omega) fit small
  rw [show 2*(r/2) + bit.toNat = r by omega] at digits high
  have equal := (frame.trans (shifted reg bit p.b (Nat.le_refl _)).1).eq h.bounds h.left digits
  have bounded := bit_out p.raw orig small p.b
  have link : c.toNat % 2 = (shift p.raw orig bit p.b).2.toNat := by omega
  have round := NatDivRightLoop.shift_roundtrip p.raw orig small p.b link
  dsimp only at round ⊢
  rw [equal, low] at round
  rw [round.1]
  exact ⟨frame, reg, round.2⟩

end FirTalos.Binary.NatDivBit
