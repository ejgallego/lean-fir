import FirTalos.Binary.NatDivPassReady

/-! # The correction loop accepts exactly the Euclidean quotient -/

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

variable {div : Bool} {ix c : Value}

def high (x y : Nat) := x / base ^ (2*limbs y)
def compare : Program :=
  [.localGet 18,.localGet 17,.gtUI64,
    .iff 0 0 [.localGet 16,.constI64 1,.subI64,.localSet 16,.br 1] []]

def retry (div : Bool) := runPass (check div) ++ compare

def finish (div : Bool) (s : Saved) (a b : Word32) (x y q : Nat) (cnt : Value) :=
  state (check div) s a b x y q (2*limbs y) (2*limbs y) cnt (temp x y q (2*limbs y-1))

theorem test (large : 2^64 ≤ y) (small : q < base) (fits : high x y < UInt64.size) :
    UInt64.ofNat (pass x y q (2*limbs y)).borrow > UInt64.ofNat (high x y) ↔ x/y < q := by
  have pos : 0 < y := by omega
  have lim : y < base^(2*limbs y) := by
    rw [Nat.pow_mul,show base ^ 2 = UInt64.size by rfl]
    exact (naturalLimbs_pow_bounds y pos).2
  have c := (pass_valid (x := x) (y := y) (k := 2*limbs y) small).borrow
  rw [gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fits,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans c (by decide)), ← Nat.not_le, high,
    pass_final_carry_iff small lim, ← Nat.le_div_iff_mul_le pos, Nat.not_le]

theorem retry_wp (L : Operand st.mem a x) (R : Operand st.mem b y)
    (large : 2^64 ≤ y) (le : y ≤ x) (small : q < base) (ge : x/y ≤ q)
    (fits : high x y < UInt64.size) (held : s.top = .i64 (UInt64.ofNat (high x y)))
    (done : q = x/y → Q (.Fallthrough st (finish div s a b x y q cnt)))
    (again : x/y < q → Q (.Break 0 st (initial s a b x y (q-1) (2*limbs y)
      (index (2*limbs y)) (count (check div) cnt x y q (2*limbs y))
      (borrow x y q (2*limbs y)) (temp x y q (2*limbs y-1))))) :
    wp n (retry div) Q st (initial s a b x y q (2*limbs y) ix cnt c tmp) {} := by
  have v := dry (s := s) div L R le small
  have pos : 0 < 2 * limbs y := by rw [limbs,NatShortDivision.limb_count]; omega
  apply pass_wp v pos
  have noWrite : storeAt (check div) st 0 (x-q*y) (2*limbs y) = st := by cases div <;> rfl
  rw [noWrite]
  simp (disch := omega) only [state,loc,compare,borrow,held,wp_localGet_cons,Locals.get,
    List.length_cons,List.length_nil,ite_eq_left,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,
    ↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero,wp_gtUI64_cons,test large small fits]
  apply wp_iff_cons rfl
  split
  next greater =>
    rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    have nonneg := Nat.zero_le (x/y)
    have sub : UInt64.ofNat q - 1 = UInt64.ofNat (q-1) := by
      rw [UInt64.ofNat_sub (by omega : 1 ≤ q)]; rfl
    simp (disch := omega) only [wp_localGet_cons,Locals.get,wp_localSet_cons,Locals.set?,
      List.length_cons,List.length_nil,ite_eq_left,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,
      ↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero,List.set_cons_succ,List.set_cons_zero,
      wp_constI64_cons,wp_subI64_cons,sub,wp_br_cons]
    rw [← held]
    exact again greater
  next no =>
    simp only [ne_eq,not_true_eq_false,↓reduceIte,wp_nil,List.take_zero,List.drop_zero,List.nil_append]
    rw [← held]
    exact done (by omega)

open Fir.Wasm.Concrete.NatShortDivision Fir.Wasm.Concrete.NatQuotientEstimate

theorem correct_wp (L : Operand st.mem a x) (R : Operand st.mem b y)
    (large : 2^64 ≤ y) (le : y ≤ x) (short : x.log2-y.log2 < 32)
    (fits : high x y < UInt64.size) (held : s.top = .i64 (UInt64.ofNat (high x y)))
    (done : ∀ v, wp n rest Q st (finish div s a b x y (x/y) v) {}) :
    wp n (.loop 0 0 (retry div) :: rest) Q st
      (initial s a b x y (estimate x y) (2*limbs y) ix cnt c tmp) {} := by
  let inv : AssertionF Unit := fun cur ls => ∃ j ix' cnt' c' tmp', j < base ∧ x/y ≤ j ∧
    cur = st ∧ ls = initial s a b x y j (2*limbs y) ix' cnt' c' tmp'
  let fuel := fun (_ : Store Unit) (ls : Locals) =>
    match ls.locals[14]? with | some (.i64 w) => w.toNat | _ => 0
  obtain ⟨_,_,_,lo,_,hi⟩ := quotient_estimate_bounds le large short
  rw [estimate_eq le large short]
  apply wp_loop_cons inv fuel ⟨_,ix,cnt,c,tmp,hi,lo,rfl,rfl⟩
  rintro _ _ ⟨j,ix',cnt',c',tmp',small,ge,rfl,rfl⟩
  apply retry_wp L R large le small ge fits held
  · intro eq
    subst j
    exact done cnt'
  · intro above
    have nonneg := Nat.zero_le (x/y)
    refine ⟨⟨j-1,_,_,_,_,by omega,by omega,rfl,rfl⟩,?_⟩
    change (UInt64.ofNat (j-1)).toNat < (UInt64.ofNat j).toNat
    have lt : j < UInt64.size := Nat.lt_trans small (by decide)
    rw [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' lt]
    omega

end FirTalos.Binary.NatDivShort
