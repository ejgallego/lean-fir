import FirTalos.Binary.NatDivNorm
import FirTalos.Binary.NatDivRemEnd

/-! # The short quotient estimate and the unscanned dividend prefix -/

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

open Fir.Wasm.Concrete.NatQuotientEstimate

def numerator (x y : Nat) :=
  UInt64.ofNat (normalizedTop x) >>> (UInt64.ofNat ((32 : UInt32) - gap x y).toNat % 64)
def denominator (y : Nat) := UInt64.ofNat (normalizedTop y) >>> ((32:UInt64) % 64)

theorem denom (large : 2^64 ≤ y) :
    (denominator y).toNat = normalizedTop y / 2^32 := by
  rw [denominator,UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' (norm_lt large),
    Nat.shiftRight_eq_div_pow]
  rfl

theorem denom_ne (large : 2^64 ≤ y) : denominator y ≠ 0 := by
  obtain ⟨_,h⟩ := normalized_top_divisions (Nat.le_refl y) large (by omega)
  have lo := (quotient_estimate_bounds (Nat.le_refl y) large (by omega)).1
  rw [ne_eq,← UInt64.toNat_inj,denom large,normalizedTop_eq large,h]
  change y / divisorScale y ≠ 0
  omega

theorem division (large : 2^64 ≤ y) (le : y ≤ x) (short : x.log2-y.log2 < 32) :
    numerator x y / denominator y = UInt64.ofNat (estimate x y) := by
  have lg := (Nat.le_log2 (by omega : x ≠ 0)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega : y ≠ 0)) le)
  have dist : ((32 : UInt32) - gap x y).toNat = 32 - (x.log2-y.log2) := by
    rw [gap,← UInt32.ofNat_sub (by omega : y.log2+1 ≤ x.log2+1),Nat.add_sub_add_right,
      show (32:UInt32) = UInt32.ofNat 32 by rfl, ← UInt32.ofNat_sub (by omega : x.log2-y.log2 ≤ 32)]
    apply UInt32.toNat_ofNat_of_lt'
    unfold UInt32.size
    omega
  have bound : estimate x y < UInt64.size := by
    rw [estimate_eq le large short]
    exact Nat.lt_trans (quotient_estimate_bounds le large short).2.2.2.2.2 (by decide)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div,denom large,UInt64.toNat_ofNat_of_lt' bound,numerator,dist,
    mod_shift (by omega),UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' (norm_lt (by omega)),
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow]
  rfl

theorem above_digits (large : 2^64 ≤ y) (le : y ≤ x) (short : x.log2-y.log2 < 32) :
    high x y < UInt64.size ∧
    (if limbs x = limbs y then 0 else top x) = UInt64.ofNat (high x y) := by
  have cnt := count_mono le
  have close : limbs x ≤ limbs y + 1 := by rw [limbs,limbs,limb_count,limb_count]; omega
  have lt : x < UInt64.size ^ limbs x := (naturalLimbs_pow_bounds x (by omega)).2
  rw [high,Nat.pow_mul,show base ^ 2 = UInt64.size by rfl]
  split
  next eq =>
    rw [eq] at lt
    rw [Nat.div_eq_of_lt lt]
    exact ⟨by decide,rfl⟩
  next ne =>
    have eq : limbs x = limbs y + 1 := by omega
    rw [eq,Nat.pow_succ'] at lt
    refine ⟨(Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr lt,?_⟩
    rw [top,NatDivMulti.last,eq,Nat.add_sub_cancel]
    rfl


def divide : Program :=
  [.localGet 18,.const 32,.localGet 10,.sub,.extendUI32,.shrUI64,
   .localGet 16,.constI64 32,.shrUI64,.divUI64,.localSet 16,
   .localGet 2,.localGet 3,.eq,.iff 0 0 [.constI64 0,.localSet 17] [],
   .localGet 3,.const 1,.shl,.localSet 11]

def ready (div : Bool) (x y : Nat) : Saved :=
  ⟨.i32 2,.i32 0,.i32 0,.i32 0,.i32 (gap x y),.i32 0,.i32 0,.i32 0,.i32 0,
    .i64 (UInt64.ofNat (high x y)),.i64 (UInt64.ofNat (shift y)) :: NatDivGeneric.extra div⟩

theorem divide_wp (L : Operand st.mem a x) (R : Operand st.mem b y)
    (large : 2^64 ≤ y) (le : y ≤ x) (short : x.log2-y.log2 < 32)
    (post : ∀ cnt, wp n rest Q st (finish div (ready div x y) a b x y (x/y) cnt) {}) :
    wp n (divide ++ .loop 0 0 (retry div) :: rest) Q st
      (leading div a b x y ix (UInt64.ofNat (normalizedTop y)) (UInt64.ofNat (normalizedTop x))
        (UInt64.ofNat (shift y))) {} := by
  obtain ⟨cap,hi⟩ := above_digits large le short
  have K := correct_wp (ix := ix) (cnt := index (x.log2+1))
    (c := .i64 (UInt64.ofNat (normalizedTop x))) (tmp := .i64 (top y))
    L R large le short cap (s := ready div x y) rfl post
  have twice : UInt32.ofNat (limbs y) <<< ((1 : UInt32) % 32) = UInt32.ofNat (2*limbs y) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (limbs y % 2^32 * 2^1 % 2^32) = (2*limbs y) % 2^32
    omega
  have same : UInt32.ofNat (limbs x) = UInt32.ofNat (limbs y) ↔ limbs x = limbs y := by
    have sz := L.size
    have sz' := R.size
    rw [← UInt32.toNat_inj,UInt32.toNat_ofNat_of_lt' (by omega),UInt32.toNat_ofNat_of_lt' (by omega)]
  simp (disch := omega) only [divide,leading,index,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,
    wp_sub_cons,wp_extendUI32_cons,wp_shrUI64_cons,wp_constI64_cons,wp_divUI64_cons]
  rw [← denominator,ite_eq_right (denom_ne large),← numerator,division large le short]
  simp only [wp_eq_cons,same]
  apply wp_iff_cons rfl
  split <;> rename_i eq
  · rw [ite_eq_left eq] at hi
    rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp (disch := omega) only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,
      wp_constI64_cons,wp_nil,List.take_zero,List.drop_zero,List.nil_append,wp_shl_cons,twice]
    simp only [initial,loc,ready,← hi] at K
    exact K
  · rw [ite_eq_right eq] at hi
    rw [ite_eq_right (not_not.mpr rfl)]
    simp (disch := omega) only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,
      wp_nil,List.take_zero,List.drop_zero,List.nil_append,wp_shl_cons,twice]
    rw [hi]
    exact K

end FirTalos.Binary.NatDivShort
