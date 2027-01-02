import FirTalos.Binary.NatDivRead

/-! # The measuring pass returns either a tagged answer or the exact allocation count -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivOutput
open Wasm Fir.Wasm.Concrete FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivReversible (radix)

def tag (z : Nat) : UInt32 := if z < 2^31 then UInt32.ofNat (2*z+1) else 0

private theorem tag_eq {z : Nat} (small : z < 2^31) :
    (lo (digit z 0) <<< (1 % 32)) ||| 1 = tag z := by
  rw [tag, ite_eq_left small]
  have low : (lo (digit z 0)).toNat = z := by
    change z / 1 % 2^64 % 2^32 % 2^32 = z
    omega
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, low, UInt32.toNat_ofNat]
  change ((z <<< 1) % 2^32 ||| 1) = (2*z+1)%2^32
  have fits : z <<< 1 < 2^32 := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt fits, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2^1),
    Nat.shiftLeft_eq]
  omega

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {l : Layout} {s : Keep} {w : Vars}
  {x y i z : Nat} {q : Bool} {a : Value}

def state (s : Keep) (l : Layout) (w : Vars) (z i : Nat) (out : UInt32) :=
  loc {s with out := .i32 out} l w i (i+1) (.i64 (digit z i))

private theorem first_wp (fits : z < radix)
    (k : Q (.Fallthrough st (state s l w z 0 (tag z)))) :
    wp n adjust Q st (state s l w z 0 0) env := by
  have cmp : digit z 0 < 2147483648 ↔ z < 2^31 := by
    rw [UInt64.lt_iff_toNat_lt]
    change z / 1 % 2^64 < 2^31 ↔ _
    rw [Nat.div_one, Nat.mod_eq_of_lt fits]
  simp (disch := omega) only [adjust, state, loc, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    index, current, wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, wp_eqz_cons, show UInt32.ofNat 0 = 0 from rfl]
  apply wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp (disch := omega) only [wp_localGet_cons, Locals.get, List.length_cons, List.length_nil,
    ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, wp_constI64_cons, wp_ltUI64_cons, cmp]
  apply wp_iff_cons rfl
  by_cases small : z < 2^31
  · rw [ite_eq_left small, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp (disch := omega) only [wp_localGet_cons, Locals.get, List.length_cons, List.length_nil,
      ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, wp_const_cons, wp_wrapI64_cons, wp_shl_cons, wp_or_cons,
      wp_localSet_cons, Locals.set?, List.set_cons_succ, List.set_cons_zero, wp_nil,
      List.take_zero, List.drop_zero, List.nil_append]
    rw [← tag_eq small] at k
    exact k
  · simp only [small, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero,
      List.drop_zero, List.nil_append]
    rw [tag, ite_eq_right small] at k
    exact k

private theorem higher_wp (pos : 0 < i) (small : i < UInt32.size)
    (k : if digit z i = 0 then Q (.Break 0 st
        (loc {s with out := .i32 0} l w i i (.i64 (digit z i))))
      else Q (.Fallthrough st (state s l w z i 0))) :
    wp n adjust Q st (state s l w z i 0) env := by
  have nz : UInt32.ofNat i ≠ 0 := by
    rw [Ne, ← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' small]
    exact Nat.ne_of_gt pos
  simp (disch := omega) only [adjust, state, loc, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    index, current, wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, wp_eqz_cons, nz]
  apply wp_iff_cons rfl
  rw [ite_eq_right (not_not.mpr rfl)]
  simp (disch := omega) only [wp_localGet_cons, Locals.get, List.length_cons, List.length_nil,
    ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, wp_eqzI64_cons]
  apply wp_iff_cons rfl
  split at k
  next zero =>
    rw [ite_eq_left zero, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp (disch := omega) only [wp_localGet_cons, Locals.get, List.length_cons, List.length_nil,
      ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, wp_localSet_cons, Locals.set?, List.set_cons_succ, List.set_cons_zero,
      wp_br_cons]
    exact k
  next ne =>
    simp only [ne, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero,
      List.drop_zero, List.nil_append]
    exact k

private def prev (s : Keep) (l : Layout) (w : Vars) (j : Value) (k : Nat) (a : Value) :=
  Keep.loc {s with len := index k, out := .i32 0} l (index 0)
    {w with work := {w.work with ix := j, temps := {w.work.temps with cur := a}}}

private theorem trim_wp {j : Value} (pos : Position l x y 0 st.mem) (held : Held l x y 0 w)
    (lt : i < width q l)
    (k : wp n adjust Q st (state s l w (result q x y) i 0) env) :
    wp n (trim q) Q st (prev s l w j (i+1) a) env := by
  have dec : UInt32.ofNat (i+1) - 1 = UInt32.ofNat i := by
    rw [UInt32.ofNat_add]
    exact UInt32.add_sub_cancel _ _
  simp (disch := omega) only [trim, prev, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    index, List.cons_append, List.nil_append, wp_localGet_cons, Locals.get,
    List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, wp_const_cons, wp_sub_cons,
    wp_localSet_cons, Locals.set?, List.set_cons_succ, List.set_cons_zero, dec]
  exact read_wp (s := {s with out := .i32 0}) (a := a) (k := i+1) pos held lt k

private def fuel (_ : Store H) (ls : Locals) : Nat :=
  match (ls.locals[7]? : Option Value) with | some (.i32 c) => c.toNat | _ => 0

def measured (s : Keep) (l : Layout) (w : Vars) (z : Nat) :=
  state s l w z ((naturalLimbs z).length - 1) (tag z)

theorem one_limb {z : Nat} (fits : z < radix) : (naturalLimbs z).length = 1 := by
  have lt : z < UInt64.size := fits
  rw [naturalLimbs, dite_eq_left lt]
  rfl

theorem measure_wp {m : Mem} (h : Inputs l x y m)
    (pos : Position l x y 0 st.mem) (held : Held l x y 0 w)
    (k : wp n rest Q st (measured s l w (result q x y)) env) :
    wp n (measure q ++ rest) Q st (Keep.loc {s with out := .i32 0} l (index 0) w) env := by
  let z := result q x y
  let b := width q l
  have high : z < radix^b := width_fits h q
  have small : b < UInt32.size := width_small l q h.bounds
  have nonzero : 0 < b := by unfold b width; split; omega; exact l.pos
  let inv : AssertionF H := fun cur ls => ∃ (i : Nat) (j a : Value),
    i < b ∧ z < radix^(i+1) ∧ cur = st ∧
    ls = prev s l w j (i+1) a
  have beginLoop : wp n (.loop 0 0 (trim q) :: rest) Q st
      (prev s l w w.work.ix b w.work.temps.cur) env := by
    have init : inv st (prev s l w w.work.ix b w.work.temps.cur) := by
      refine ⟨b-1, w.work.ix, w.work.temps.cur, by omega, ?_, rfl, ?_⟩ <;> rw [show b-1+1 = b by omega]
      exact high
    apply wp_loop_cons inv fuel init
    rintro cur ls ⟨i,j,a,lt,fit,rfl,rfl⟩
    apply trim_wp (j := j) (s := s) (a := a) pos held lt
    cases i with
    | zero =>
      rw [Nat.pow_one] at fit
      apply first_wp fit
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      unfold measured at k
      rw [one_limb fit] at k
      exact k
    | succ i =>
      have top : z / radix^(i+1) < radix := by
        apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < radix))).mpr
        rwa [Nat.mul_comm, ← Nat.pow_succ]
      have digit_eq : (digit z (i+1)).toNat = z / radix^(i+1) := UInt64.toNat_ofNat_of_lt' top
      apply higher_wp (Nat.succ_pos _) (by omega)
      split
      next zero =>
        have low : z < radix^(i+1) := by
          apply (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide : 0 < radix))).mp
          rw [← digit_eq, zero]
          rfl
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        refine ⟨⟨i,index (i+1),.i64 (digit z (i+1)), by omega,low,rfl,rfl⟩, ?_⟩
        change (UInt32.ofNat (i+1)).toNat < (UInt32.ofNat (i+2)).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
        omega
      next ne =>
        have lower : radix^(i+1) ≤ z := by
          apply Nat.le_of_not_gt
          intro low
          apply ne
          apply UInt64.toNat_inj.mp
          rw [digit_eq, Nat.div_eq_of_lt low]
          rfl
        have len := naturalLimbs_length_eq_of_pow_bounds (width := i+2) (by omega) lower fit
        have big : 2^31 ≤ z := Nat.le_trans (by decide : 2^31 ≤ radix)
          (Nat.le_trans (Nat.le_self_pow (by omega : i+1 ≠ 0) radix) lower)
        have noTag : tag z = 0 := ite_eq_right (Nat.not_lt_of_ge big)
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        unfold measured at k
        rw [len, noTag] at k
        exact k
  have inc : 1 + UInt32.ofNat l.top = UInt32.ofNat (l.top+1) := by
    rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
  cases q <;>
    simp (disch := omega) only [measure, Bool.false_eq_true, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
      index, List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
      Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.set_cons_succ, List.set_cons_zero, wp_const_cons, wp_add_cons, inc] <;> exact beginLoop

end FirTalos.Binary.NatDivOutput
