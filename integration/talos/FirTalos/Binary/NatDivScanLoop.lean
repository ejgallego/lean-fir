import FirTalos.Binary.NatDivScanLocals

/-! # Execution of both outer word loops over the packed dividend -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivScan
open Wasm FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivReversible (radix)
open FirTalos.Binary.NatDivBit (Frame Register Work)
open private divScanWords from Fir.Wasm.Emit.ResidentNatArithmetic

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {l : Layout} {s : Keep} {w : Vars}
  {x y i : Nat} {u : Bool}

private theorem word_at (h : Position l x y (count u i) st.mem)
    (pos : 0 < y) (fits : y < radix^l.p.b)
    (k : ∀ m t, Frame l.p st.mem m → Register l.p m (rem x y (count (!u) i)) y →
      wp n rest Q {st with mem := m} (s.loc l (index i)
        {w with aux := digit (number x y (!u)) i, bit := .i32 0, work := t}) env) :
    wp n (word u ++ rest) Q st
      (s.loc l (index i) {w with aux := digit (number x y u) i}) env := by
  have reg : Register l.p st.mem (if u then NatDivBit.qr y (part x y i) else part x y i).1 y := by
    rw [part_direction pos]
    exact h.reg
  have r := NatDivBit.word_wp (n := n) (env := env) (st := st) (rest := rest) (Q := Q)
    (f := s.fixed l (index i) w) (w := w.work) (part_ok pos) fits l.pos reg w.bit
  have out : (if u then part x y i else NatDivBit.qr y (part x y i)) =
      (rem x y (count (!u) i), (digit (number x y (!u)) i).toNat) := by
    cases u
    · exact part_qr pos
    · rfl
  rw [part_direction pos, out] at r
  simp only [UInt64.ofNat_toNat] at r
  exact r k

def doneVars (l : Layout) (x y i : Nat) (u : Bool) (w : Vars) (t : Work) :=
  saved l i u {w with aux := digit (number x y (!u)) i, bit := .i32 0, work := t}

private theorem held_after (le : i ≤ l.top) (h : Held l x y (count u i) w) (t : Work) :
    Held l x y (count (!u) i) (doneVars l x y i u w t) := by
  cases u <;> by_cases same : i = l.top
  · subst i
    simp [Held, count, doneVars, saved, number]
  · have ne : i+1 ≠ l.top+1 := by omega
    have ne' : i ≠ l.top+1 := by omega
    simpa [Held, count, doneVars, saved, same, ne, ne'] using h
  · subst i
    simp [Held, count, doneVars, saved, number]
  · have ne : i+1 ≠ l.top+1 := by omega
    have ne' : i ≠ l.top+1 := by omega
    simpa [Held, count, doneVars, saved, same, ne, ne'] using h

private theorem body_wp (pos : 0 < y) (fits : y < radix^l.p.b)
    (le : i ≤ l.top) (h : Position l x y (count u i) st.mem)
    (held : Held l x y (count u i) w)
    (k : ∀ m t, Frame l.all st.mem m → Position l x y (count (!u) i) m →
      Held l x y (count (!u) i) t →
      if more u l i then Q (.Break 0 {st with mem := m} (s.loc l (index (advance u i)) t))
      else Q (.Fallthrough {st with mem := m} (s.loc l (index i) t))) :
    wp n (body u) Q st (s.loc l (index i) w) env := by
  apply start_wp h le held
  apply word_at h pos fits
  intro m t frame result
  apply finish_wp le result.bounds
  obtain ⟨outside, next⟩ := after_word h le frame result
  have post := k _ _ outside next (held_after le held t)
  unfold resume
  split <;> rename_i hm <;> simp only [hm, ↓reduceIte] at post ⊢ <;> exact post

def first (u : Bool) (l : Layout) := if u then 0 else l.top

def before (u : Bool) (l : Layout) := if u then 0 else l.top+1

private def fuel (u : Bool) (l : Layout) (_ : Store H) (ls : Locals) : Nat :=
  match (ls.locals[4]? : Option Value) with
  | some (.i32 w) => if u then l.top - w.toNat else w.toNat
  | _ => 0

private theorem next_index (le : i ≤ l.top) (h : more u l i) :
    advance u i ≤ l.top ∧ count u (advance u i) = count (!u) i ∧
    (if u then l.top - advance u i else advance u i) < (if u then l.top - i else i) := by
  cases u <;> simp [more, advance, count] at * <;> omega

private theorem end_index (le : i ≤ l.top) (h : ¬ more u l i) :
    i = first (!u) l ∧ count (!u) i = before (!u) l := by
  cases u <;> simp [more, before, first, count] at * <;> omega

private theorem loop_wp (pos : 0 < y) (fits : y < radix^l.p.b)
    (h : Position l x y (before u l) st.mem) (held : Held l x y (before u l) w)
    (k : ∀ m t, Frame l.all st.mem m → Position l x y (before (!u) l) m →
      Held l x y (before (!u) l) t →
      wp n rest Q {st with mem := m} (s.loc l (index (first (!u) l)) t) env) :
    wp n (.loop 0 0 (body u) :: rest) Q st (s.loc l (index (first u l)) w) env := by
  have small := top_small l h.reg.bounds
  let inv : AssertionF H := fun cur ls => ∃ (i : Nat) (t : Vars) (m : Mem), i ≤ l.top ∧
    Frame l.all st.mem m ∧ Position l x y (count u i) m ∧ Held l x y (count u i) t ∧
    cur = {st with mem := m} ∧ ls = s.loc l (index i) t
  have count0 : before u l = count u (first u l) := by cases u <;> rfl
  rw [count0] at h held
  have init : first u l ≤ l.top := by cases u <;> simp [first]
  apply wp_loop_cons inv (fuel u l) ⟨_, w, st.mem, init, Frame.refl _ _, h, held, rfl, rfl⟩
  rintro cur ls ⟨i,t,m,le,frame,now,high,rfl,rfl⟩
  apply body_wp pos fits le now high
  intro m' t' frame' after high'
  have all := frame.trans frame'
  split
  next again =>
    obtain ⟨lt, eq, less⟩ := next_index le again
    rw [← eq] at after high'
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    refine ⟨⟨_, t', m', lt, all, after, high', rfl, rfl⟩, ?_⟩
    change (if u then l.top - (UInt32.ofNat (advance u i)).toNat
      else (UInt32.ofNat (advance u i)).toNat) <
      (if u then l.top - (UInt32.ofNat i).toNat else (UInt32.ofNat i).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    exact less
  next done =>
    obtain ⟨last, eq⟩ := end_index le done
    rw [eq] at after high'
    rw [last]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    exact k m' t' all after high'

/-- Forward, the initial remainder is the leading dividend prefix.
Backward, the initial remainder is the residue, and the leading quotient
word is recovered from locals even when there are no lower words. -/
theorem scan_wp {sm : Fir.Wasm.Module} {q : Bool} {labels : LabelContext} {code : Program}
    (adapt : instructions sm (NatDivTransfer.worker q) labels (divScanWords u) = .ok code)
    (pos : 0 < y) (fits : y < radix^l.p.b)
    (h : Position l x y (before u l) st.mem) (held : Held l x y (before u l) w)
    (part : Value)
    (k : ∀ m t, Frame l.all st.mem m → Position l x y (before (!u) l) m →
      Held l x y (before (!u) l) t →
      wp n rest Q {st with mem := m} (s.loc l (index (first (!u) l)) t) env) :
    wp n (code ++ rest) Q st (s.loc l part w) env := by
  rw [adapted] at adapt
  cases adapt
  have run := loop_wp (s := s) pos fits h held k
  cases u <;>
    simp (disch := omega) only [scan, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
      Bool.false_eq_true, List.cons_append, List.nil_append, wp_localGet_cons, Locals.get,
      wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
      Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.set_cons_succ, List.set_cons_zero, wp_const_cons] <;> exact run

end FirTalos.Binary.NatDivScan
