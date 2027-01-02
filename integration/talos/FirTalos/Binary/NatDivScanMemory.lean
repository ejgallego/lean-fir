import FirTalos.Binary.NatDivScan

/-! # The mixed dividend and quotient in the outer loop -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivScan
open Wasm FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivReversible (radix State Valid)
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivBit (Frame Register qr)
open FirTalos.Concrete.ResidentMemoryRel
open private read_other from FirTalos.Binary.NatDivUnload
open private join from FirTalos.Binary.NatDivReversible

structure Layout where
  left : UInt32
  top : Nat
  p : Area
  base : p.raw.toNat = left.toNat + 8*top
  pos : 0 < p.b
  low : ∀ i < top, let a := left.toNat + 32 + 8*i
                   a + 8 ≤ p.rhs.toNat ∨ p.rhs.toNat + 32 + 8*p.b ≤ a

def Layout.all (l : Layout) : Area := ⟨l.left, l.p.rhs, l.top + l.p.b⟩

def rem (x y i : Nat) := x / radix^i % y

def part (x y i : Nat) : State := (rem x y (i+1), (digit x i).toNat)

def number (x y : Nat) (u : Bool) := if u then x/y else x

def count (u : Bool) (i : Nat) := if u then i else i+1

variable {l : Layout} {x y i : Nat} {u : Bool} {m t : Mem}

theorem part_ok (pos : 0 < y) : Valid y (part x y i) :=
  ⟨Nat.mod_lt _ pos, (digit x i).toNat_lt⟩

theorem part_qr (pos : 0 < y) :
    qr y (part x y i) = (rem x y i, (digit (x/y) i).toNat) := by
  let a := x / radix^i
  let v := (a / radix % y) * radix + a % radix
  have eq : part x y i = (a / radix % y, a % radix) := by
    unfold part rem
    rw [Nat.pow_succ radix i, ← Nat.div_div_eq_div_mul]
    rfl
  have ok := (NatDivReversible.undo (part_ok (x := x) (i := i) pos) 64).1
  rw [(NatDivReversible.word (part_ok pos)).1, eq] at ok
  have fits : v / y < radix := ok.2
  obtain ⟨r,q⟩ := join (x := a) pos
  rw [eq]
  refine Prod.ext r ?_
  change v/y = x/y / radix^i % radix
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm y, ← Nat.div_div_eq_div_mul]
  change v/y = a/y % radix
  rw [← q, Nat.add_comm, Nat.mul_comm (a / radix / y) radix, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt fits).symm

theorem part_direction (pos : 0 < y) (u : Bool) :
    (if u then qr y (part x y i) else part x y i) =
      (rem x y (count u i), (digit (number x y u) i).toNat) := by
  cases u
  · rfl
  · exact part_qr pos

structure Position (l : Layout) (x y i : Nat) (m : Mem) : Prop where
  reg : Register l.p m (rem x y i) y
  digits : ∀ j < l.top, m.read64 (ptr l.left j) =
    if j < i then digit x j else digit (x/y) j

theorem size (l : Layout) (b : Bounds l.p m) :
    l.left.toNat + 32 + 8*(l.top+l.p.b) ≤ UInt32.size ∧
    l.left.toNat + 32 + 8*(l.top+l.p.b) ≤ m.pages * 65536 := by
  have := l.base
  have := b.xSize
  have := b.xRoom
  omega

theorem ptr_eq (b : Bounds l.p m) (lt : i < l.top) :
    (ptr l.left i).toNat = l.left.toNat + 32 + 8*i := by
  have := (size l b).1
  exact UInt32.toNat_ofNat_of_lt' (by omega)

theorem low_read (h : Position l x y (count u i) m) (lt : i < l.top) :
    m.read64 (ptr l.left i) = digit (number x y u) i := by
  rw [h.digits i lt]
  cases u <;> simp [count, number]

private theorem low_same (b : Bounds l.p m) (fr : Frame l.p m t)
    {j : Nat} (lt : j < l.top) : t.read64 (ptr l.left j) = m.read64 (ptr l.left j) := by
  have := ptr_eq b lt
  have := l.base
  simp (disch := omega) only [Mem.read64, fr.other]

theorem whole (l : Layout) (fr : Frame l.p m t) : Frame l.all m t := by
  refine ⟨fr.pages, fun j hj => fr.other j ?_⟩
  have := l.base
  simp only [Layout.all] at hj
  omega

/-- At the top position the digit lives in locals, otherwise exactly
one word below the register changes. -/
def put (l : Layout) (i : Nat) (t : Mem) (d : UInt64) :=
  if i = l.top then t else t.write64 (ptr l.left i) d

private theorem update_reg (lt : i < l.top) {r : Nat} (h : Register l.p t r y) (d : UInt64) :
    Register l.p (t.write64 (ptr l.left i) d) r y := by
  have ix := ptr_eq h.bounds lt
  have base := l.base
  refine ⟨⟨h.bounds.xSize, h.bounds.ySize, h.bounds.xRoom, h.bounds.yRoom, h.bounds.apart⟩, ?_, ?_⟩
  · intro j hj
    have := h.bounds.xSize
    rw [read_other, h.left j hj]
    left
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  · intro j hj
    have := h.bounds.ySize
    have sep := l.low i lt
    dsimp only at sep
    rw [read_other, h.right j hj]
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

theorem after_word (h : Position l x y (count u i) m) (le : i ≤ l.top)
    (fr : Frame l.p m t) (result : Register l.p t (rem x y (count (!u) i)) y) :
    let m' := put l i t (digit (number x y (!u)) i)
    Frame l.all m m' ∧ Position l x y (count (!u) i) m' := by
  have b := h.reg.bounds
  have still (j : Nat) (lt : j < l.top) (ne : i ≠ j) :
      t.read64 (ptr l.left j) =
        if j < count (!u) i then digit x j else digit (x/y) j := by
    rw [low_same b fr lt, h.digits j lt]
    have eq : j < count u i ↔ j < count (!u) i := by cases u <;> simp [count] <;> omega
    simp only [eq]
  dsimp only [put]
  split
  next top =>
    exact ⟨whole l fr, result, fun j hj => still j hj (by omega)⟩
  next ne =>
    have lt : i < l.top := by omega
    have ix := ptr_eq b lt
    refine ⟨(whole l fr).trans ⟨rfl, ?_⟩, update_reg lt result _, ?_⟩
    · intro j hj
      simp only [Layout.all] at hj
      simp (disch := omega) only [Mem.write64, ite_eq_right]
    · intro j hj
      by_cases same : i = j
      · subst j
        rw [read64_write64_self]
        cases u <;> simp [count, number]
      rw [read_other, still j hj same]
      rw [ptr_eq b hj, ix]
      omega

end FirTalos.Binary.NatDivScan
