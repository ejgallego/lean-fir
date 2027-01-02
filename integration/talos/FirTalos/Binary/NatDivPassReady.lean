import FirTalos.Binary.NatDivPassLoop

/-! # Operand access when correcting the estimate and writing the remainder -/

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


def check (div : Bool) : Mode := if div then .compare else .measure

theorem dry (div : Bool) (L : Operand st.mem a x) (R : Operand st.mem b y)
    (le : y ≤ x) (hq : q < base) :
    Valid (check div) st a b x y q (2*limbs y) s 0 := by
  have n := count_mono le
  have := R.size
  refine ⟨by omega,hq,?_,?_,?_⟩
  · intro j lt
    cases div <;> exact reading L (by omega)
  · intro j lt
    cases div <;> exact reading R lt
  · cases div <;> intro eq <;> cases eq

theorem write_read {z : Nat} (buf : Buffer m out z) (keep : Preserved m out z a x)
    (big : 2^31 ≤ x) (le : z ≤ x) (lt : i < 2*limbs z) :
    Read (write m out z i) a x i := by
  have := count_mono le
  have r := reading (keep big).1 (show i < 2*limbs x by omega)
  exact ⟨r.location,by rw [pages_write]; exact r.safe,
    NatDivHalf.during buf keep big (by omega) (by omega)⟩

theorem write_pass {ix c : Value} (buf : Buffer st.mem out (x%y))
    (keepL : Preserved st.mem out (x%y) a x)
    (keepR : Preserved st.mem out (x%y) b y)
    (dest : s.dest = .i32 out)
    (large : 2^64 ≤ y) (le : y ≤ x) (small : x / y < base)
    (post : wp n rest Q {st with mem := fill out (x%y) st.mem (limbs (x%y))}
      (state .write s a b x y (x/y) (2*limbs (x%y)) (2*limbs (x%y)) cnt
        (temp x y (x/y) (2*limbs (x%y)-1))) {}) :
    wp n (runPass .write ++ rest) Q st
      (initial s a b x y (x/y) (2*limbs (x%y)) ix cnt c tmp) {} := by
  have sub : x - x/y*y = x%y := by rw [Nat.mul_comm,← Nat.mod_eq_sub_mul_div]
  have sz := buf.size
  have room := buf.room
  have v : Valid .write st a b x y (x/y) (2*limbs (x%y)) s out := by
    refine ⟨by omega,small,?_,?_,fun _ => ⟨Nat.div_mul_le_self x y,dest,by omega,by omega⟩⟩
    · intro j lt
      rw [sub]
      exact write_read buf keepL (by omega) (Nat.mod_le x y) lt
    · intro j lt
      rw [sub]
      exact write_read buf keepR (by omega) (Nat.le_of_lt (Nat.mod_lt x (by omega))) lt
  apply pass_wp v
  · rw [limbs,NatShortDivision.limb_count]; omega
  · simp only [storeAt,sub,NatDivHalf.paired buf (Nat.le_refl _)]
    exact post

end FirTalos.Binary.NatDivShort
