import FirTalos.Binary.NatDivRemainder

/-! # Exact choice of register return or final allocation for the remainder -/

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

theorem remainder_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (large : 2^64 ≤ y) (le : y ≤ x) (small : x/y < base)
    {aux : Value} {tail : List Value} (hTail : s.tail = aux :: tail)
    (post : Outcome H.toAllocators host st a b x y (x%y) Q) :
    wp n (remainderCode H.make H.big) Q st (finish false s a b x y (x/y) cnt) {} := by
  let k := 2*limbs y
  let v := measured x y (x/y)
  let c := borrow x y (x/y) k
  let tmp := temp x y (x/y) (k-1)
  have size : v = if x%y = 0 then 0 else limbs (x%y) := measured_eq (by omega) small
  have cap := Nat.lt_of_le_of_lt (count_mono (Nat.mod_le x y)) (count_lt mem left)
  have sz : v < UInt32.size := by unfold UInt32.size; split at size <;> omega
  have test : UInt32.ofNat v < 2 ↔ v < 2 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' sz]
    rfl
  change wp n (remainderCode H.make H.big) Q st (loc s a b x y (x/y) k k (index v) c tmp) {}
  simp (disch := omega) only [remainderCode,loc,index,List.cons_append,List.nil_append,
    wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,ite_eq_left,Nat.reduceAdd,
    Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero,
    wp_const_cons, wp_ltU_cons,test]
  apply wp_iff_cons rfl
  by_cases fits : v < 2
  · rw [ite_eq_left fits,ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    have bound : x%y < UInt64.size := by
      split at size
      next zero => rw [zero]; decide
      next nz =>
        have hi := (naturalLimbs_pow_bounds (x%y) (by omega)).2
        have one : (naturalLimbs (x%y)).length = 1 := by
          unfold limbs at size
          rw [limb_count] at size ⊢
          omega
        rw [one,Nat.pow_one] at hi
        exact hi
    apply small_wp (k := k) (ix := index k) (c := c) (cnt := index v) (tmp := tmp)
      H sv floor (operand mem left (by omega)) (operand mem right (by omega)) hTail bound
    exact post.weaken (fun _ _ h => h) (fun _ _ h => h)
  · rw [ite_eq_right fits,ite_eq_right (not_not.mpr rfl)]
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append]
    split at size
    next => omega
    next nz =>
      have lo := (naturalLimbs_pow_bounds (x%y) (by omega)).1
      have low := Nat.le_trans (Nat.le_self_pow
        (by change limbs (x%y)-1 ≠ 0; omega) UInt64.size) lo
      have big := Nat.le_trans (by decide : 2^31 ≤ UInt64.size) low
      rw [size]
      exact large_wp (k := k) (ix := index k) (c := c) (tmp := tmp) (s := s)
        (rest := []) H sv floor mem left right large le small big post

end FirTalos.Binary.NatDivShort
