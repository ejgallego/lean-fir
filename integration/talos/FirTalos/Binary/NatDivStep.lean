import FirTalos.Binary.NatDivFrame

/-! # Execution of a complete quotient-bit step -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivBit
open Wasm FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivReversible (radix half State Valid)
open FirTalos.Binary.NatDivLeftLoop (shift)
open FirTalos.Binary.NatDivRightLoop (back)

structure Fixed where
  left : Value
  count : Value
  part : Value
  limb : Value
  len : Value
  low : Value
  high : Value
  out : Value
  rem : Value
  tail : List Value
  stack : List Value

structure Work where
  ix : Value
  cmp : Value
  carry : Value
  temps : Temps

def Fixed.loc (f : Fixed) (p : Area) (j : Value) (d : UInt64) (w : Work) : Locals :=
  ⟨[f.left, .i32 p.rhs], f.count :: .i32 (UInt32.ofNat p.b) :: w.ix :: w.cmp ::
    f.part :: j :: f.limb :: f.len :: f.low :: f.high :: .i32 p.raw :: f.out ::
    w.temps.addr :: f.rem :: w.temps.old :: w.carry :: w.temps.cur :: w.temps.tmp ::
    .i64 d :: f.tail, f.stack⟩

def Fixed.sh (f : Fixed) (p : Area) (j : Value) (d : UInt64) (w : Work) : NatDivLeftLoop.Saved :=
  ⟨f.left, .i32 p.rhs, f.count, [w.cmp, f.part, j, f.limb, f.len, f.low, f.high],
    f.out, f.rem, w.temps.old, w.temps.tmp :: .i64 d :: f.tail, f.stack⟩

def Fixed.test (f : Fixed) (j : Value) (d : UInt64) (w : Work) : NatDivCompareLoop.Saved :=
  ⟨f.left, f.count, f.part, j, f.limb, f.len, f.low, f.high,
    f.out, w.temps.addr, f.rem, w.carry, w.temps.tmp :: .i64 d :: f.tail, f.stack⟩

def Fixed.arith (f : Fixed) (j : Value) (d : UInt64) (cmp : Value) : NatDivUpdate.Saved :=
  ⟨f.left, f.count, cmp, f.part, j, f.limb, f.len, f.low, f.high, f.out, f.rem,
    .i64 d :: f.tail, f.stack⟩

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {p : Area} {f : Fixed} {w : Work}
  {d c : UInt64} {v y r : Nat} {j : Value}

def testCode : Program :=
  [.const 1, .localSet 5, .localGet 17, .eqzI64,
   .iff 0 0 [.localGet 3, .localSet 4, .block 0 0 [.loop 0 0 NatDivCompareLoop.body]] []]

def flag (y v : Nat) : UInt32 := if y ≤ v then 1 else 0

private theorem test_wp (reg : Register p st.mem v y)
    (cmp : c ≠ 0 ∨ NatDivCompare.ge v y p.b = true ↔ y ≤ v)
    (k : ∀ t : Work, t.cmp = .i32 (flag y v) → wp n rest Q st (f.loc p j d t) env) :
    wp n (testCode ++ rest) Q st (f.loc p j d {w with carry := .i64 c}) env := by
  simp (disch := omega) only [testCode, Fixed.loc, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, wp_const_cons, wp_eqzI64_cons, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  apply wp_iff_cons rfl
  by_cases zero : c = 0
  · rw [ite_eq_left zero, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp (disch := omega) only [wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?,
      List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ,
      List.set_cons_zero]
    have b := reg.bounds
    apply NatDivCompareLoop.loop_wp (s := f.test j d {w with carry := .i64 c})
      (u := w.temps.old) (v := w.temps.cur) b.xSize b.ySize b.xRoom b.yRoom reg.left reg.right
    intro i a z
    simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    refine k ⟨.i32 (UInt32.ofNat i), .i32 (if NatDivCompare.ge v y p.b then 1 else 0),
      .i64 c, {w.temps with old := a, cur := z}⟩ ?_
    simp only [zero, ne_eq, not_true_eq_false, false_or] at cmp
    simp only [flag, cmp]
  · simp only [zero, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero,
      List.drop_zero, List.nil_append]
    refine k {w with cmp := .i32 1, carry := .i64 c} ?_
    simp only [flag, cmp.mp (.inl zero), ↓reduceIte]

def subCode : Program :=
  [.localGet 5,
   .iff 0 0 [.constI64 0, .localSet 17, .const 0, .localSet 4, .block 0 0 [.loop 0 0 subBody]] []]

private theorem sub_wp (reg : Register p st.mem v y) (fits : y < radix^p.b) (lt : v < 2*y)
    (k : ∀ m (t : Work), Frame p st.mem m → Register p m (if y ≤ v then v-y else v) y →
      wp n rest Q {st with mem := m} (f.loc p j d {t with cmp := .i32 (flag y v)}) env) :
    wp n (subCode ++ rest) Q st (f.loc p j d {w with cmp := .i32 (flag y v)}) env := by
  simp (disch := omega) only [subCode, Fixed.loc, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply wp_iff_cons rfl
  by_cases le : y ≤ v
  · have one : flag y v = 1 := ite_eq_left le
    rw [ite_eq_left (by rw [one]; decide : flag y v ≠ 0)]
    simp (disch := omega) only [wp_constI64_cons, wp_const_cons, wp_localSet_cons, Locals.set?,
      List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
    apply NatDivUpdate.sub_wp (s := f.arith j d (.i32 (flag y v))) (t := w.temps)
      reg.bounds (show v = y + (v-y) by omega) fits (by omega) reg.left reg.right
    intro m c t h
    simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    have frame : Frame p st.mem m := ⟨h.pages, h.other⟩
    refine k m ⟨.i32 (UInt32.ofNat p.b), w.cmp, .i64 c, t⟩ frame ?_
    rw [ite_eq_left le]
    exact ⟨frame.bounds reg.bounds, h.digits, h.divisor⟩
  · have zero : flag y v = 0 := ite_eq_right le
    rw [ite_eq_right (not_not.mpr zero)]
    simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    exact k st.mem w (Frame.refl _ _) (by rwa [ite_eq_right le])

def advanceDigit (d : UInt64) (y v : Nat) := (d <<< 1) ||| UInt64.ofNat (flag y v).toNat

private theorem next (d : UInt64) (y v : Nat) :
    (advanceDigit d y v).toNat = 2 * (d.toNat % half) + (if y ≤ v then 1 else 0) := by
  let c := UInt64.ofNat (flag y v).toNat
  have sm : c.toNat ≤ 1 := by unfold c flag; split <;> decide
  have bit : c.toNat = (if y ≤ v then 1 else 0) := by unfold c flag; split <;> rfl
  have eq := NatDivDigits.shift d c sm
  rw [UInt64.toNat_shiftRight, bit] at eq
  change (advanceDigit d y v).toNat + 2^64 * (d.toNat >>> 63) =
    2*d.toNat + (if y ≤ v then 1 else 0) at eq
  rw [Nat.shiftRight_eq_div_pow] at eq
  unfold half
  omega

private theorem inject_wp (k : wp n rest Q st
    (f.loc p j (advanceDigit d y v) {w with cmp := .i32 (flag y v)}) env) :
    wp n ([.localGet 20, .constI64 1, .shlI64, .localGet 5, .extendUI32, .orI64, .localSet 20] ++
      rest) Q st (f.loc p j d {w with cmp := .i32 (flag y v)}) env := by
  simp (disch := omega) only [Fixed.loc, List.cons_append, List.nil_append, wp_localGet_cons,
    Locals.get, wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil, ite_eq_left,
    wp_constI64_cons, wp_shlI64_cons, wp_orI64_cons, wp_extendUI32_cons, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  exact k

theorem forward_wp (reg : Register p st.mem r y) (fits : y < radix^p.b) (lt : r < y)
    (k : let a := NatDivReversible.forward y (r,d.toNat)
         ∀ m t, Frame p st.mem m → Register p m a.1 y →
           wp n rest Q {st with mem := m} (f.loc p j (UInt64.ofNat a.2) t) env) :
    wp n (forward ++ rest) Q st (f.loc p j d w) env := by
  let bit := d >>> 63
  let v := 2*r + bit.toNat
  have value : bit.toNat = d.toNat / half := by
    unfold bit
    rw [UInt64.toNat_shiftRight]
    exact Nat.shiftRight_eq_div_pow _ _
  have small : bit.toNat ≤ 1 := by
    have := d.toNat_lt
    rw [value]
    unfold half
    omega
  have b := reg.bounds
  simp (disch := omega) only [forward, Fixed.loc, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil,
    ite_eq_left, wp_constI64_cons, wp_shrUI64_cons, wp_const_cons, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  apply NatDivShiftValue.shift_wp (s := f.sh p j d w) (c := bit) (ad := w.temps.addr)
    (last := w.temps.cur) rfl b.xSize b.xRoom reg.left lt fits small
  intro ad last digits high cmp
  obtain ⟨frame, dy⟩ := shifted reg bit p.b (Nat.le_refl _)
  let pair := shift p.raw st.mem bit p.b
  have now : Register p pair.1 v y := ⟨frame.bounds b, digits, dy⟩
  let w' : Work := ⟨.i32 (UInt32.ofNat p.b), w.cmp, .i64 pair.2,
    {w.temps with addr := ad, cur := last}⟩
  apply test_wp (w := w') (p := p) (f := f) (j := j) (d := d) (c := pair.2) now cmp
  intro a ha
  have eq : a = {a with cmp := .i32 (flag y v)} := by rw [← ha]
  rw [eq]
  apply sub_wp now fits (by unfold v; omega)
  intro m t frame' result
  apply inject_wp
  have step : NatDivReversible.forward y (r,d.toNat) =
      (if y ≤ v then v-y else v, (advanceDigit d y v).toNat) := by
    rw [next, NatDivReversible.forward]
    simp only [v, value]
    split <;> simp
  dsimp only at k
  rw [step] at k
  simp only [UInt64.ofNat_toNat] at k
  exact k m _ (frame.trans frame') result

def undoValue (d : UInt64) (r y : Nat) := r + (if d.toNat % 2 = 1 then y else 0)

def addCode : Program :=
  [.constI64 0, .localSet 17, .localGet 20, .constI64 1, .andI64, .eqzI64,
   .iff 0 0 [] [.const 0, .localSet 4, .loop 0 0 addBody]]

private theorem add_wp (reg : Register p st.mem r y) (fits : y < radix^p.b) (lt : r < y)
    (pos : 0 < p.b)
    (k : let v := undoValue d r y
         ∀ m (t : Work) (c : UInt64), Frame p st.mem m → Register p m v y →
         c.toNat = v / radix^p.b →
         wp n rest Q {st with mem := m} (f.loc p j d {t with carry := .i64 c}) env) :
    wp n (addCode ++ rest) Q st (f.loc p j d w) env := by
  simp (disch := omega) only [addCode, Fixed.loc, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, wp_constI64_cons, wp_eqzI64_cons, wp_localSet_cons,
    wp_andI64_cons, Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  apply wp_iff_cons rfl
  have zero : d &&& 1 = 0 ↔ d.toNat % 2 ≠ 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and]
    change d.toNat &&& 1 = 0 ↔ _
    rw [Nat.and_one_is_mod]
    omega
  dsimp only [undoValue] at k
  by_cases one : d.toNat % 2 = 1
  · have nz : d &&& 1 ≠ 0 := fun h => zero.mp h one
    rw [ite_eq_right nz, ite_eq_right (not_not.mpr rfl)]
    simp (disch := omega) only [wp_const_cons, wp_localSet_cons, Locals.set?,
      List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
    apply NatDivUpdate.add_wp (s := f.arith j d w.cmp) (t := w.temps)
      reg.bounds pos (show r+y = y+r by omega) fits lt reg.left reg.right
    intro m c t h
    simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    have frame : Frame p st.mem m := ⟨h.pages, h.other⟩
    rw [ite_eq_left one] at k
    exact k m ⟨.i32 (UInt32.ofNat p.b), w.cmp, .i64 c, t⟩ c frame
      ⟨frame.bounds reg.bounds, h.digits, h.divisor⟩ h.high
  · rw [ite_eq_left (zero.mpr one), ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    rw [ite_eq_right one, Nat.add_zero] at k
    exact k st.mem w 0 (Frame.refl _ _) reg (Nat.div_eq_of_lt (Nat.lt_trans lt fits)).symm

set_option maxRecDepth 4096 in
theorem backward_wp (reg : Register p st.mem r y) (fits : y < radix^p.b) (lt : r < y)
    (pos : 0 < p.b)
    (k : let a := NatDivReversible.backward y (r,d.toNat)
         ∀ m t, Frame p st.mem m → Register p m a.1 y →
           wp n rest Q {st with mem := m} (f.loc p j (UInt64.ofNat a.2) t) env) :
    wp n (backward ++ rest) Q st (f.loc p j d w) env := by
  let v := undoValue d r y
  have small : v < 2*y := by unfold v undoValue; split <;> omega
  apply add_wp (rest := ([.localGet 3, .localSet 4, .loop 0 0 NatDivRightLoop.body,
      .localGet 20, .constI64 1, .shrUI64, .localGet 17, .constI64 63, .shlI64, .orI64,
      .localSet 20] : Program) ++ rest) reg fits lt pos
  dsimp only
  intro m t c frame now high
  have b := now.bounds
  simp (disch := omega) only [Fixed.loc, List.cons_append, List.nil_append, wp_localGet_cons,
    Locals.get, wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil, ite_eq_left,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
  apply NatDivRightLoop.loop_wp (raw := p.raw) (b := p.b) (st := {st with mem := m})
    (s := f.sh p j d t) (c := c) (ad := t.temps.addr)
    (last := t.temps.cur) rfl pos b.xSize b.xRoom
  intro ad last
  let pair := back p.raw p.b m c
  obtain ⟨backFrame, result, low⟩ := unshift now fits small high
  let t' : Work := ⟨.i32 0, t.cmp, .i64 pair.2, {t.temps with addr := ad, cur := last}⟩
  let d' := ((d >>> 1) ||| (pair.2 <<< 63))
  have digitEq : UInt64.ofNat ((v % 2)*half + d.toNat/2) = d' := by
    have digit := NatDivDigits.shiftBack d pair.2
    rw [show pair.2.toNat % 2 = v % 2 from low] at digit
    rw [← show d'.toNat = (v % 2)*half + d.toNat/2 from digit, UInt64.ofNat_toNat]
  have post := k pair.1 t' (frame.trans backFrame) result
  change wp n rest Q _ (f.loc p j (UInt64.ofNat ((v % 2)*half + d.toNat/2)) t') env at post
  rw [digitEq] at post
  simp (disch := omega) only [NatDivLeftLoop.Saved.loc, Fixed.sh, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil,
    ite_eq_left, wp_constI64_cons, wp_shrUI64_cons, wp_shlI64_cons, wp_orI64_cons,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
  exact post

end FirTalos.Binary.NatDivBit
