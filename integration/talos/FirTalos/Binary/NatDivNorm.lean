import FirTalos.Binary.NatDivNormMath
import FirTalos.Binary.NatDivDispatch

/-! # In-bounds normalization of either operand -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivShort

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan (index)
open FirTalos.Binary.NatDivOutput (limbs fill)
open FirTalos.Binary.NatDivHalf (part addr write)
open FirTalos.Binary.NatDivPrefix
open Fir.Wasm.Concrete.NatQuotientDigits
open FirTalos.Binary.NatDivTransfer (worker)


variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {st : Store Unit} {m : Mem}
  {a b : Word32} {x y i j k q : Nat} {s : Saved} {tmp cnt : Value} {out : UInt32}
  {Q : Assertion Unit} {rest : Program}

open FirTalos.Linking
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open Fir.Wasm.Concrete.NatShortDivision

variable {start g : Nat} {host : Store Host} {t : MemoryState} {ix c : Value}
open FirTalos.Binary.NatDivPreload (ptr addr_eq)
open FirTalos.Binary.NatDivMulti (top gap)
open FirTalos.Binary.NatDivUpdate (digit)
open private load_ok from FirTalos.Binary.NatDivRead

variable {div : Bool} {u v w : UInt64}

def normalize (p src dst : Nat) : Program :=
  [.localGet src,.clzI64,.localSet 20,.localGet src,.localGet 20,.shlI64,.localSet dst,
   .localGet 20,.eqzI64,.iff 0 0 [] (
     [.localGet (p+2),.const 2,.sub,.localSet 4,.localGet dst] ++ NatDivOutput.addr p ++
     [.load64 0,.constI64 64,.localGet 20,.subI64,.shrUI64,.orI64,.localSet dst])]

def leading (div : Bool) (a b : Word32) (x y : Nat) (ix : Value) (u v w : UInt64) : Locals :=
  ⟨[index a.value,index b.value],index (limbs x) :: index (limbs y) :: ix ::
    .i32 2 :: .i32 0 :: .i32 0 :: .i32 0 :: index (x.log2+1) :: .i32 (gap x y) ::
    .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 :: .i64 u :: .i64 (top x) ::
    .i64 v :: .i64 (top y) :: .i64 w :: NatDivGeneric.extra div, []⟩

theorem mod_shift {j : Nat} (lt : j < 64) : UInt64.ofNat j % 64 = UInt64.ofNat j := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod,UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  exact Nat.mod_eq_of_lt lt

structure LowerAt (m : Mem) (a : Word32) (x : Nat) : Prop where
  dec : UInt32.ofNat (limbs x) - 2 = UInt32.ofNat (skip x)
  address : (UInt32.ofNat (skip x) <<< ((3 : UInt32) % 32)) + (32 + UInt32.ofNat a.value) =
    ptr (UInt32.ofNat a.value) (skip x)
  room : ¬ ((ptr (UInt32.ofNat a.value) (skip x)).toNat + (0 : UInt32).toNat + 8 >
    m.pages*65536)
  read : m.read64 (ptr (UInt32.ofNat a.value) (skip x)) = digit x (skip x)

theorem lower_at (L : Operand m a x) (large : 2^64 ≤ x) : LowerAt m a x := by
  have lg := (Nat.le_log2 (by omega : x ≠ 0)).mpr large
  have pos : 2 ≤ limbs x := by rw [limbs,limb_count]; omega
  have lt : skip x < limbs x := by unfold skip; omega
  have eq := UInt32.toNat_ofNat_of_lt' a.isLt
  have sz := L.size
  have room := L.room
  refine ⟨(UInt32.ofNat_sub pos).symm, addr_eq _ _ (by omega),
    load_ok (n := limbs x) (by omega) (by omega) lt, ?_⟩
  unfold ptr
  rw [eq]
  exact L.words _ lt

theorem left_wp (L : Operand st.mem a x) (large : 2^64 ≤ x)
    (post : ∀ i, wp n rest Q st (leading div a b x y i u (UInt64.ofNat (normalizedTop x))
      (UInt64.ofNat (shift x))) {}) :
    wp n (normalize 0 17 18 ++ rest) Q st (leading div a b x y ix u v w) {} := by
  have loc := lower_at L large
  have sz := size_shift x
  simp (disch := omega) only [normalize,leading,index,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,
    wp_clzI64_cons,shift_eq (by omega : x ≠ 0),wp_shlI64_cons,mod_shift sz,wp_eqzI64_cons]
  apply wp_iff_cons rfl
  by_cases zero : shift x = 0
  · have eq : UInt64.ofNat (shift x) = 0 := by rw [zero]; rfl
    rw [ite_eq_left eq,ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append]
    rw [← upper,no_shift large zero]
    exact post ix
  · have nz : UInt64.ofNat (shift x) ≠ 0 := by
      rw [ne_eq,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
      exact zero
    rw [ite_eq_right nz,ite_eq_right (not_not.mpr rfl)]
    have sub : ((64:UInt64) - UInt64.ofNat (shift x)) % 64 = 64 - UInt64.ofNat (shift x) := by
      rw [show (64:UInt64) - UInt64.ofNat (shift x) = UInt64.ofNat (64-shift x) from
        (UInt64.ofNat_sub (Nat.le_of_lt sz)).symm]
      exact mod_shift (by omega)
    simp (disch := omega) only [NatDivOutput.addr,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,
      wp_sub_cons,loc.dec,wp_add_cons,wp_shl_cons,loc.address,wp_load64_cons,loc.room,
      UInt32.add_zero,loc.read,wp_constI64_cons,wp_subI64_cons,wp_shrUI64_cons,sub,
      wp_orI64_cons,wp_nil,List.take_zero,List.drop_zero]
    rw [← upper,← lower,join_eq large zero]
    exact post (index (skip x))

theorem right_wp (L : Operand st.mem b y) (large : 2^64 ≤ y)
    (post : ∀ i, wp n rest Q st (leading div a b x y i (UInt64.ofNat (normalizedTop y)) v
      (UInt64.ofNat (shift y))) {}) :
    wp n (normalize 1 19 16 ++ rest) Q st (leading div a b x y ix u v w) {} := by
  have loc := lower_at L large
  have sz := size_shift y
  simp (disch := omega) only [normalize,leading,index,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,
    wp_clzI64_cons,shift_eq (by omega : y ≠ 0),wp_shlI64_cons,mod_shift sz,wp_eqzI64_cons]
  apply wp_iff_cons rfl
  by_cases zero : shift y = 0
  · have eq : UInt64.ofNat (shift y) = 0 := by rw [zero]; rfl
    rw [ite_eq_left eq,ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append]
    rw [← upper,no_shift large zero]
    exact post ix
  · have nz : UInt64.ofNat (shift y) ≠ 0 := by
      rw [ne_eq,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
      exact zero
    rw [ite_eq_right nz,ite_eq_right (not_not.mpr rfl)]
    have sub : ((64:UInt64) - UInt64.ofNat (shift y)) % 64 = 64 - UInt64.ofNat (shift y) := by
      rw [show (64:UInt64) - UInt64.ofNat (shift y) = UInt64.ofNat (64-shift y) from
        (UInt64.ofNat_sub (Nat.le_of_lt sz)).symm]
      exact mod_shift (by omega)
    simp (disch := omega) only [NatDivOutput.addr,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,
      wp_sub_cons,loc.dec,wp_add_cons,wp_shl_cons,loc.address,wp_load64_cons,loc.room,
      UInt32.add_zero,loc.read,wp_constI64_cons,wp_subI64_cons,wp_shrUI64_cons,sub,
      wp_orI64_cons,wp_nil,List.take_zero,List.drop_zero]
    rw [← upper,← lower,join_eq large zero]
    exact post (index (skip y))

end FirTalos.Binary.NatDivShort
