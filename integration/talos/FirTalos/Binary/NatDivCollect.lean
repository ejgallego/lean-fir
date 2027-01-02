import FirTalos.Binary.NatDivPassCode

/-! # The digit pass updates the last nonzero limb or writes the result -/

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


def used (x y q i : Nat) := index (((pass x y q i).used + 1)/2)

theorem advance_wp {c : Value} (lt : i < k) (sz : k < UInt32.size)
    (post : if i+1 < k then Q (.Break 0 st (loc s a b x y q k (i+1) cnt c tmp))
      else Q (.Fallthrough st (loc s a b x y q k (i+1) cnt c tmp))) :
    wp n advance Q st (loc s a b x y q k i cnt c tmp) {} := by
  have add : 1 + UInt32.ofNat i = UInt32.ofNat (i+1) := by
    rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
  have cmp : UInt32.ofNat (i+1) < UInt32.ofNat k ↔ i+1 < k := by
    rw [UInt32.lt_iff_toNat_lt,UInt32.toNat_ofNat_of_lt' (by omega),UInt32.toNat_ofNat_of_lt' sz]
  simp (disch := omega) only [advance,loc,index,wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons, wp_add_cons,add,wp_ltU_cons,cmp]
  apply wp_iff_cons rfl
  split at post
  next more =>
    rw [ite_eq_left more, ite_eq_left (by decide : (1:UInt32) ≠ 0),wp_br_cons]
    exact post
  next done =>
    rw [ite_eq_right done, ite_eq_right (not_not.mpr rfl)]
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append]
    exact post

theorem measure_wp {c : Value} (hq : q < base) (sz : i < UInt32.size)
    (post : wp n rest Q st (loc s a b x y q k i (used x y q (i+1)) c (temp x y q i)) {}) :
    wp n (collect .measure ++ rest) Q st
      (loc s a b x y q k i (used x y q i) c (temp x y q i)) {} := by
  have add : 1 + (UInt32.ofNat i >>> ((1:UInt32) % 32)) = UInt32.ofNat (i/2 + 1) := by
    rw [UInt32.add_comm, UInt32.ofNat_add]
    have eq : UInt32.ofNat i >>> ((1:UInt32) % 32) = UInt32.ofNat (i/2) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' sz, Nat.shiftRight_eq_div_pow,
        UInt32.toNat_ofNat_of_lt' (by omega : i/2 < UInt32.size)]
      rfl
    rw [eq]; rfl
  have test := nonzero hq x y i
  unfold wrap at test
  unfold used at post
  rw [NatDivPrefix.measure] at post
  simp (disch := omega) only [collect,loc,temp,List.cons_append,List.nil_append,wp_localGet_cons,
    Locals.get,List.length_cons,List.length_nil,ite_eq_left,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,
    ↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero,wp_wrapI64_cons,wp_const_cons,wp_ne_cons,test]
  apply wp_iff_cons rfl
  by_cases zero : (update x y q i).1 = 0
  · rw [ite_eq_left zero] at post
    simp only [zero,ne_eq,not_true_eq_false,↓reduceIte,wp_nil,List.take_zero,List.drop_zero,List.nil_append]
    exact post
  · rw [ite_eq_right zero] at post
    rw [ite_eq_left zero, ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp (disch := omega) only [wp_nil,List.take_zero,List.drop_zero,index,List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,wp_add_cons,wp_shrU_cons,add]
    exact post

theorem write_wp {c : Value} (hq : q < base) (ok : q*y ≤ x)
    (dest : s.dest = .i32 out)
    (size : out.toNat + 32 + 4*i + 4 ≤ UInt32.size)
    (room : out.toNat + 32 + 4*i + 4 ≤ st.mem.pages*65536)
    (post : wp n rest Q {st with mem := st.mem.write32 (addr out.toNat i) (part (x-q*y) i)}
      (loc s a b x y q k i cnt c (temp x y q i)) {}) :
    wp n (collect .write ++ rest) Q st
      (loc s a b x y q k i cnt c (temp x y q i)) {} := by
  have safe : ¬ ((addr out.toNat i).toNat + (0:UInt32).toNat + 4 > st.mem.pages*65536) := by
    unfold addr
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    change ¬ (_ + 0 + 4 > _); omega
  have eq := complement hq ok i
  unfold wrap at eq
  simp (disch := omega) only [collect,loc,temp,index,address,List.cons_append,List.nil_append,
    wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,ite_eq_left,Nat.reduceAdd,Nat.reduceLT,
    Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero,dest,wp_add_cons,wp_shl_cons,
    wp_wrapI64_cons,wp_const_cons,wp_xor_cons,wp_store32_cons,eq,address_eq out i size,safe,UInt32.add_zero]
  rw [← dest]
  exact post

end FirTalos.Binary.NatDivShort
