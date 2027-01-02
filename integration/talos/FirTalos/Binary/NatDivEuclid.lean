module

public import Std

/-! # High-to-low Euclidean division in groups of bits -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.NatDivEuclid

def takeHigh (x i : Nat) := x / 2^i
def residue (x y i : Nat) := takeHigh x i % y
def group (x i k : Nat) := takeHigh x i % 2^k
def current (x y i k : Nat) := residue x y (i+k) * 2^k + group x i k

variable {x y i k : Nat}

theorem group_lt (x i k : Nat) : group x i k < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem bound (pos : 0 < y) : current x y i k < y * 2^k := by
  have rem : residue x y (i+k) < y := Nat.mod_lt _ pos
  have ge := Nat.mul_le_mul_right (2^k) rem
  rw [Nat.succ_mul] at ge
  have := group_lt x i k
  unfold current
  omega

theorem step (pos : 0 < y) :
    current x y i k % y = residue x y i ∧ current x y i k / y = group (x/y) i k := by
  let a := takeHigh x (i+k)
  let d := current x y i k
  have eq : takeHigh x i = d + y * (a / y * 2^k) := by
    have split : takeHigh x i = a * 2^k + group x i k := by
      unfold a takeHigh group
      rw [Nat.pow_add,← Nat.div_div_eq_div_mul]
      rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    rw [split]
    change a * _ + _ = a % y * _ + _ + _
    conv => lhs; lhs; lhs; rw [← Nat.mod_add_div a y]
    grind
  have rem : takeHigh x i % y = d % y := by
    conv => lhs; rw [eq,Nat.add_mul_mod_self_left]
  refine ⟨rem.symm,?_⟩
  have div : takeHigh x i / y = d / y + a / y * 2^k := by
    conv => lhs; rw [eq,Nat.add_mul_div_left _ _ pos]
  have swap : takeHigh (x/y) i = takeHigh x i / y := by
    simp only [takeHigh,Nat.div_div_eq_div_mul,Nat.mul_comm]
  have small : d/y < 2^k := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]
    exact bound pos
  rw [group,swap,div,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]

theorem bit (pos : 0 < y) :
    let d := current x y i 1
    residue x y i = (if d ≥ y then d-y else d) ∧
    group (x/y) i 1 = if d ≥ y then 1 else 0 := by
  have lt := bound (x := x) (i := i) (k := 1) pos
  obtain ⟨r,q⟩ := step (x := x) (i := i) (k := 1) pos
  simp only [← r,← q]
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, Nat.div_eq_of_lt_le (by omega) (by omega)⟩
  · rw [Nat.mod_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]
    exact ⟨rfl,rfl⟩

def partialWord (x i j : Nat) := group x (i+j) (64-j) * 2^j

theorem partial_lt {j : Nat} (le : j ≤ 64) : partialWord x i j < 2^64 := by
  have lt := Nat.mul_lt_mul_of_pos_right (group_lt x (i+j) (64-j))
    (Nat.pow_pos (by decide : 0 < 2) (n := j))
  rwa [← Nat.pow_add,Nat.sub_add_cancel le] at lt

theorem partial_start (x i : Nat) : partialWord x i 64 = 0 := by
  simp [partialWord,group,Nat.mod_one]

theorem partial_end (x i : Nat) : partialWord x i 0 = group x i 64 := by
  simp [partialWord]

theorem extend {j : Nat} (lt : j < 64) :
    partialWord x i j = partialWord x i (j+1) + group x (i+j) 1 * 2^j := by
  have split : takeHigh x (i+j) =
      takeHigh x (i+(j+1))*2 + group x (i+j) 1 := by
    unfold group takeHigh
    rw [← Nat.add_assoc,Nat.pow_succ,← Nat.div_div_eq_div_mul]
    omega
  unfold partialWord
  let a := takeHigh x (i+(j+1))
  let p := 2^(64-(j+1))
  let b := group x (i+j) 1
  have bit : b < 2 := group_lt _ _ _
  have small : a%p < p := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have eq : group x (i+j) (64-j) = a%p * 2 + b := by
    unfold group
    rw [split,show 64-j = 64-(j+1)+1 by omega,Nat.pow_succ]
    change (a*2+b) % (p*2) = _
    have h : a*2+b = (a%p * 2 + b) + p*2*(a/p) := by
      conv => lhs; lhs; lhs; rw [← Nat.mod_add_div a p]
      grind
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  rw [eq,Nat.pow_succ]
  change (a%p*2+b)*_ = a%p*_+b*_
  grind

theorem record {j : Nat} (lt : j < 64) (one : group x (i+j) 1 = 1) :
    partialWord x i j = partialWord x i (j+1) ||| 2^j := by
  rw [extend lt,one,Nat.one_mul]
  have low : 2^j < 2^(j+1) := by
    have := Nat.pow_pos (n := j) (by decide : 0 < 2)
    rw [Nat.pow_succ]; omega
  unfold partialWord
  rw [Nat.mul_comm,Nat.two_pow_add_eq_or_of_lt low]

def amount (j : Nat) := UInt64.ofNat (UInt32.ofNat j).toNat % 64
def w (x i : Nat) := UInt64.ofNat (group x i 64)
def r (x y i : Nat) := UInt64.ofNat (residue x y i)
def d (div : Bool) (x y i j : Nat) := if div then UInt64.ofNat (partialWord (x/y) i j) else 0
def readBit (x i j : Nat) := (w x i >>> amount j) &&& 1
def shifted (x y i j : Nat) := (r x y (i+(j+1)) <<< 1) ||| readBit x i j
def carry (x y i j : Nat) := r x y (i+(j+1)) >>> 63

variable {j : Nat} {div : Bool}

theorem amount_eq (lt : j < 64) : (amount j).toNat = j := by
  rw [amount,UInt64.toNat_mod,UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega),
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  exact Nat.mod_eq_of_lt lt

theorem read_eq (lt : j < 64) :
    (readBit x i j).toNat = group x (i+j) 1 := by
  rw [readBit,UInt64.toNat_and,UInt64.toNat_shiftRight,w,
    UInt64.toNat_ofNat_of_lt' (group_lt x i 64),amount_eq lt,Nat.mod_eq_of_lt lt,
    Nat.shiftRight_eq_div_pow]
  change group x i 64 / 2^j &&& 1 = _
  rw [Nat.and_one_is_mod,group,group,takeHigh,takeHigh,Nat.pow_add,← Nat.div_div_eq_div_mul]
  have dvd : 2^j * 2 ∣ 2^64 := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow _ lt
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd,Nat.mod_mul_right_div_self]

theorem record_eq (lt : j < 64) (one : group (x/y) (i+j) 1 = 1) :
    d true x y i (j+1) ||| ((1:UInt64) <<< amount j) = d true x y i j := by
  simp only [d, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or,UInt64.toNat_shiftLeft,amount_eq lt,Nat.mod_eq_of_lt lt,
    Nat.shiftLeft_eq,UInt64.toNat_ofNat_of_lt' (partial_lt lt),
    UInt64.toNat_ofNat_of_lt' (partial_lt (Nat.le_of_lt lt)),record lt one]
  change (_ ||| (1 * 2^j % 2^64)) = _
  rw [Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)]

theorem stay (lt : j < 64) (zero : group (x/y) (i+j) 1 = 0) :
    d div x y i (j+1) = d div x y i j := by
  simp [d,extend lt,zero]

def cur32 (x y i : Nat) :=
  (r x y (i+32) <<< 32) ||| UInt64.ofNat (UInt32.ofNat (takeHigh x i)).toNat

theorem residue_lt (pos : 0 < y) : residue x y i < y := Nat.mod_lt _ pos

theorem cur32_eq (pos : 0 < y) (small : y < 2^32) :
    (cur32 x y i).toNat = current x y i 32 := by
  have lt := residue_lt (i := i+32) (x := x) pos
  rw [cur32,UInt64.toNat_or,r,UInt64.toNat_shiftLeft,
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (UInt32.toNat_lt _) (by decide))]
  change (residue x y (i+32) <<< 32) % 2^64 ||| group x i 32 = _
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (group_lt x i 32),Nat.shiftLeft_eq]
  rfl

theorem rem32 (pos : 0 < y) (small : y < 2^32) :
    cur32 x y i % UInt64.ofNat y = r x y i := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod,cur32_eq pos small,UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    (step pos).1,r,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (residue_lt pos) (by unfold UInt64.size; omega))]

theorem div32 (pos : 0 < y) (small : y < 2^32) :
    cur32 x y i / UInt64.ofNat y = UInt64.ofNat (group (x/y) i 32) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div,cur32_eq pos small,UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    (step pos).2,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (group_lt _ _ _) (by decide))]

end FirTalos.Binary.NatDivEuclid
