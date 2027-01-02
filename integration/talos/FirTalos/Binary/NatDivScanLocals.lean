import FirTalos.Binary.NatDivScanMemory

/-! # Loading and storing a word, including the top word kept in locals -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivPreload
open private address from FirTalos.Binary.NatDivPreload
theorem addr_eq (a : UInt32) (i : Nat) (room : a.toNat + 32 + 8*i + 8 ≤ UInt32.size) :
    (UInt32.ofNat i <<< ((3 : UInt32) % 32)) + (32 + a) = ptr a i := address a i room
end FirTalos.Binary.NatDivPreload

namespace FirTalos.Binary.NatDivScan
open Wasm FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivReversible (radix)
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivBit (Frame Register Work)


def lo (d : UInt64) := UInt32.ofNat (d.toNat % 2^32)
def hi (d : UInt64) := lo (d >>> 32)

private theorem combine (x : Nat) (lt : x < 2^64) :
    ((((x >>> 32) % 2^32) <<< 32) % 2^64 ||| x % 2^32) = x := by
  rw [Nat.shiftRight_eq_div_pow]
  have eq : (((x / 2^32) % 2^32) <<< 32) % 2^64 = (x / 2^32) <<< 32 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  rw [eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : x % 2^32 < 2^32), Nat.shiftLeft_eq]
  omega

theorem join_top (d : UInt64) :
    (UInt64.ofNat (hi d).toNat <<< 32) ||| UInt64.ofNat (lo d).toNat = d := by
  have narrow (v : UInt64) : lo v = v.toUInt32 := by
    apply UInt32.toNat_inj.mp
    change v.toNat % 2^32 % 2^32 = v.toNat % 2^32
    omega
  have widen (v : UInt32) : UInt64.ofNat v.toNat = v.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat_of_lt' (by have := v.toNat_lt; unfold UInt64.size; omega)]
    rfl
  simp only [hi, narrow, widen]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  exact combine d.toNat d.toNat_lt

structure Keep where
  count : Value
  len : Value
  out : Value
  rem : Value
  tail : List Value
  stack : List Value

structure Vars where
  work : Work
  bit : Value
  low : Value
  high : Value
  aux : UInt64

def Keep.fixed (s : Keep) (l : Layout) (i : Value) (w : Vars) : NatDivBit.Fixed :=
  ⟨.i32 l.left, s.count, i, .i32 (UInt32.ofNat l.top), s.len,
   w.high, w.low, s.out, s.rem, s.tail, s.stack⟩

def Keep.loc (s : Keep) (l : Layout) (i : Value) (w : Vars) : Locals :=
  (s.fixed l i w).loc l.p w.bit w.aux w.work

def index (i : Nat) : Value := .i32 (UInt32.ofNat i)

def Held (l : Layout) (x y i : Nat) (w : Vars) : Prop :=
  if i = l.top+1 then w.aux = digit x l.top
  else let a := digit (x/y) l.top
       w.low = .i32 (lo a) ∧ w.high = .i32 (hi a)

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {l : Layout} {s : Keep} {w : Vars}
  {d : UInt64} {x y i : Nat} {u : Bool}

theorem top_small (l : Layout) {m : Mem} (b : Bounds l.p m) : l.top < UInt32.size := by
  have := (size l b).1
  omega

private theorem top_wp (le : i ≤ l.top) (small : l.top < UInt32.size)
    {a b : Program}
    (k : wp n (if i = l.top then a else b)
       (fun c => match c with
        | .Fallthrough t ls | .Break 0 t ls =>
          wp n rest Q t {ls with values := s.stack} env
        | .Break (j+1) t ls => Q (.Break j t ls)
        | other => Q other)
       st (s.loc l (index i) w) env) :
    wp n (top ++ (.iff 0 0 a b :: rest)) Q st (s.loc l (index i) w) env := by
  have eq : UInt32.ofNat i = UInt32.ofNat l.top ↔ i = l.top := by
    rw [← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' small]
  simp (disch := omega) only [top, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, index,
    List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, List.length_cons,
    List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, wp_eq_cons, eq]
  apply wp_iff_cons rfl
  have test : ((if i = l.top then 1 else 0 : UInt32) ≠ 0) ↔ i = l.top := by
    split <;> simp_all
  simp only [test, List.take_zero, List.drop_zero, List.nil_append]
  exact k

private theorem bound {m : Mem} (b : Bounds l.p m) (lt : i < l.top) :
    ¬ ((ptr l.left i).toNat + (0 : UInt32).toNat + 8 > m.pages * 65536) := by
  have := (size l b).2
  rw [ptr_eq b lt]
  change ¬ (l.left.toNat + 32 + 8*i + 0 + 8 > _)
  omega

theorem start_wp (h : Position l x y (count u i) st.mem) (le : i ≤ l.top)
    (held : Held l x y (count u i) w)
    (k : wp n rest Q st (s.loc l (index i) {w with aux := digit (number x y u) i}) env) :
    wp n (start u ++ rest) Q st (s.loc l (index i) w) env := by
  have b := h.reg.bounds
  rw [start, List.append_assoc, List.cons_append, List.nil_append]
  apply top_wp le (top_small l b)
  by_cases same : i = l.top
  · rw [ite_eq_left same]
    subst i
    cases u
    · simp only [Held, count, Bool.false_eq_true, ↓reduceIte] at held
      simp only [Bool.false_eq_true, ↓reduceIte, wp_nil]
      simp only [number, Bool.false_eq_true, ↓reduceIte, ← held] at k
      exact k
    · simp only [Held, count, Nat.ne_of_lt (Nat.lt_succ_self l.top), ↓reduceIte] at held
      simp (disch := omega) only [readTop, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, held.1,
        held.2, wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?, List.length_cons,
        List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero,
        wp_constI64_cons, wp_shlI64_cons, wp_orI64_cons, wp_extendUI32_cons, wp_nil,
        show (32 : UInt64) % 64 = 32 from rfl, join_top]
      simp only [Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, held.1, held.2] at k
      exact k
  · rw [ite_eq_right same]
    have lt := Nat.lt_of_le_of_ne le same
    have := (size l b).1
    have addr := NatDivPreload.addr_eq l.left i (by omega)
    simp (disch := omega) only [load, NatDivScan.address, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
      index, List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
      Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ,
      List.set_cons_zero, wp_const_cons, wp_add_cons, wp_shl_cons, wp_load64_cons, wp_nil, addr,
      bound b lt, UInt32.add_zero, low_read h lt]
    exact k


private theorem save_wp (b : Bounds l.p st.mem) (lt : i < l.top)
    (k : wp n rest Q {st with mem := st.mem.write64 (ptr l.left i) w.aux}
      (s.loc l (index i) w) env) :
    wp n (save ++ rest) Q st (s.loc l (index i) w) env := by
  have := (size l b).1
  have addr := NatDivPreload.addr_eq l.left i (by omega)
  simp (disch := omega) only [save, NatDivScan.address, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    index, List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, List.length_cons,
    List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, wp_const_cons, wp_add_cons, wp_shl_cons,
    wp_store64_cons, addr, bound b lt, UInt32.add_zero]
  exact k

def more (u : Bool) (l : Layout) (i : Nat) := if u then decide (i < l.top) else decide (i ≠ 0)

def advance (u : Bool) (i : Nat) := if u then i+1 else i-1

def saved (l : Layout) (i : Nat) (u : Bool) (w : Vars) : Vars :=
  if i = l.top ∧ u = false then {w with low := .i32 (lo w.aux), high := .i32 (hi w.aux)} else w

def resume {Q : Assertion H} (u : Bool) (l : Layout) (i : Nat) (s : Keep) (w : Vars) (st : Store H) :=
  let loc := s.loc l (index (if more u l i then advance u i else i)) (saved l i u w)
  if more u l i then Q (.Break 0 {st with mem := put l i st.mem w.aux} loc)
  else Q (.Fallthrough {st with mem := put l i st.mem w.aux} loc)

private theorem decrement (small : i < UInt32.size)
    (k : if i = 0 then Q (.Fallthrough st (s.loc l (index i) w))
         else Q (.Break 0 st (s.loc l (index (i-1)) w))) :
    wp n [.localGet 6, .iff 0 0 [.localGet 6, .const 1, .sub, .localSet 6, .br 1] []]
      Q st (s.loc l (index i) w) env := by
  have nz : UInt32.ofNat i ≠ 0 ↔ i ≠ 0 := by
    rw [Ne, ← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' small]
    rfl
  simp (disch := omega) only [Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, index, wp_localGet_cons,
    Locals.get, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply wp_iff_cons rfl
  split at k
  next done =>
    rw [ite_eq_right (mt nz.mp (not_not.mpr done))]
    simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    exact k
  next nz' =>
    rw [ite_eq_left (nz.mpr nz')]
    have dec : UInt32.ofNat i - 1 = UInt32.ofNat (i-1) := (UInt32.ofNat_sub (by omega : 1 ≤ i)).symm
    simp (disch := omega) only [wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?,
      List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ,
      List.set_cons_zero, wp_const_cons, wp_sub_cons, wp_br_cons, dec]
    exact k

private theorem top_save_wp
    (k : Q (.Fallthrough st (s.loc l (index i)
      {w with low := .i32 (lo w.aux), high := .i32 (hi w.aux)}))) :
    wp n saveTop Q st (s.loc l (index i) w) env := by
  simp (disch := omega) only [saveTop, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?, List.length_cons,
    List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero,
    wp_constI64_cons, wp_shrUI64_cons, wp_wrapI64_cons, wp_nil]
  exact k

theorem finish_wp (le : i ≤ l.top) (b : Bounds l.p st.mem)
    (k : resume (Q := Q) u l i s w st) :
    wp n (finish u) Q st (s.loc l (index i) w) env := by
  have small := top_small l b
  cases u
  · apply top_wp (rest := [.localGet 6, .iff 0 0 [.localGet 6, .const 1, .sub, .localSet 6,
      .br 1] []]) (a := saveTop) (b := save) le small
    by_cases same : i = l.top
    · rw [ite_eq_left same]
      apply top_save_wp
      apply decrement (w := {w with low := .i32 (lo w.aux), high := .i32 (hi w.aux)}) (s := s) (l := l) (i := i) (by omega)
      by_cases nz : i ≠ 0
      · rw [ite_eq_right nz]
        simp [resume, more, nz, advance] at k
        simp [saved, put, same] at k ⊢
        exact k
      · have zero := Decidable.not_not.mp nz
        rw [ite_eq_left zero]
        simp [resume, more, zero] at k
        simp [saved, put] at k
        simp [zero] at same ⊢
        simp [← same] at k
        exact k
    · rw [ite_eq_right same, ← List.append_nil save]
      apply save_wp b (by omega)
      rw [wp_nil]
      apply decrement (w := w) (s := s) (l := l) (i := i) (by omega)
      by_cases nz : i ≠ 0
      · rw [ite_eq_right nz]
        simp [resume, more, nz, advance] at k
        simp [saved, put, same] at k ⊢
        exact k
      · have zero := Decidable.not_not.mp nz
        rw [ite_eq_left zero]
        simp [resume, more, zero] at k
        simp [saved, put] at k
        simp [zero] at same ⊢
        simp [same] at k
        exact k
  · apply top_wp (rest := []) (a := []) (b := save ++ ([.localGet 6, .const 1, .add,
      .localSet 6, .br 1] : Program)) le small
    by_cases same : i = l.top
    · rw [ite_eq_left same, wp_nil]
      simp only [wp_nil]
      simp [resume, more, saved, put] at k
      rw [same] at k ⊢
      simp at k
      exact k
    · have lt := Nat.lt_of_le_of_ne le same
      rw [ite_eq_right same]
      apply save_wp b lt
      have inc : 1 + UInt32.ofNat i = UInt32.ofNat (i+1) := by
        rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
      simp (disch := omega) only [Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, index,
        wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?, List.length_cons,
        List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero,
        wp_const_cons, wp_add_cons, wp_br_cons, inc]
      simp only [resume, more, saved, put, same, advance, lt, ↓reduceIte, false_and, decide_true] at k
      exact k

end FirTalos.Binary.NatDivScan
