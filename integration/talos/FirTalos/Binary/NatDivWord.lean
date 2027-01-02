import FirTalos.Binary.NatDivStep

/-! # Sixty-four reversible iterations replace one word by a quotient word -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivBit
open Wasm FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivReversible (radix State Valid steps)

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {p : Area} {f : Fixed} {w : Work}
  {d : UInt64} {y : Nat} {s : State} {u : Bool} {i : Nat}

def atCount (y : Nat) (s : State) (u : Bool) (remaining : Nat) :=
  steps (NatDivReversible.forward y) (if u then remaining else 64 - remaining) s

private theorem next (ok : Valid y s) (lt : i < 64) :
    (if u then NatDivReversible.backward y else NatDivReversible.forward y)
      (atCount y s u (i+1)) = atCount y s u i := by
  cases u
  · simp only [atCount, Bool.false_eq_true, ↓reduceIte]
    rw [show 64-i = 64-(i+1)+1 by omega, steps]
  · simp only [atCount, ↓reduceIte]
    rw [steps]
    exact (NatDivReversible.oneBit (NatDivReversible.undo ok i).1).2.1

def counter : Program :=
  [.localGet 7, .const 1, .sub, .localSet 7, .localGet 7, .iff 0 0 [.br 1] []]

private theorem counter_wp (lt : i < 64)
    (k : let ls := f.loc p (.i32 (UInt32.ofNat i)) d w
         if i = 0 then Q (.Fallthrough st ls) else Q (.Break 0 st ls)) :
    wp n counter Q st (f.loc p (.i32 (UInt32.ofNat (i+1))) d w) env := by
  have dec : UInt32.ofNat (i+1) - 1 = UInt32.ofNat i := by
    rw [UInt32.ofNat_add]
    exact UInt32.add_sub_cancel _ _
  have small : i < UInt32.size := Nat.lt_trans lt (by decide)
  have nz : UInt32.ofNat i ≠ 0 ↔ i ≠ 0 := by
    rw [Ne, ← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' small]
    rfl
  simp (disch := omega) only [counter, Fixed.loc, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, wp_const_cons, wp_sub_cons,
    dec, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
  apply wp_iff_cons rfl
  dsimp only at k
  split at k
  next done =>
    rw [ite_eq_right (mt nz.mp (not_not.mpr done))]
    simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    exact k
  next more =>
    rw [ite_eq_left (nz.mpr more), wp_br_cons]
    exact k

private theorem body_wp (ok : Valid y s) (lt : i < 64)
    (reg : Register p st.mem (atCount y s u (i+1)).1 y) (fits : y < radix^p.b) (pos : 0 < p.b)
    (k : ∀ m t, Frame p st.mem m → Register p m (atCount y s u i).1 y →
      let ls := f.loc p (.i32 (UInt32.ofNat i)) (UInt64.ofNat (atCount y s u i).2) t
      if i = 0 then Q (.Fallthrough {st with mem := m} ls)
      else Q (.Break 0 {st with mem := m} ls)) :
    wp n (body u) Q st
      (f.loc p (.i32 (UInt32.ofNat (i+1))) (UInt64.ofNat (atCount y s u (i+1)).2) w) env := by
  have valid : Valid y (atCount y s u (i+1)) := (NatDivReversible.undo ok _).1
  have conv : (UInt64.ofNat (atCount y s u (i+1)).2).toNat = (atCount y s u (i+1)).2 :=
    UInt64.toNat_ofNat_of_lt' valid.2
  have move := next (u := u) ok lt
  cases u
  · apply forward_wp (rest := counter) reg fits valid.1
    dsimp only
    rw [conv, Prod.mk.eta, show NatDivReversible.forward y _ = _ from move]
    intro m t frame result
    exact counter_wp lt (k m t frame result)
  · apply backward_wp (rest := counter) reg fits valid.1 pos
    dsimp only
    rw [conv, Prod.mk.eta, show NatDivReversible.backward y _ = _ from move]
    intro m t frame result
    exact counter_wp lt (k m t frame result)

private def fuel (_ : Store H) (ls : Locals) : Nat :=
  match (ls.locals[5]? : Option Value) with | some (.i32 w) => w.toNat | _ => 0

private theorem run (ok : Valid y s) (reg : Register p st.mem (atCount y s u 64).1 y)
    (fits : y < radix^p.b) (pos : 0 < p.b)
    (k : ∀ m t, Frame p st.mem m → Register p m (atCount y s u 0).1 y →
      wp n rest Q {st with mem := m}
        (f.loc p (.i32 0) (UInt64.ofNat (atCount y s u 0).2) t) env) :
    wp n (.loop 0 0 (body u) :: rest) Q st
      (f.loc p (.i32 64) (UInt64.ofNat (atCount y s u 64).2) w) env := by
  let inv : AssertionF H := fun cur ls => ∃ (i : Nat) (t : Work) (m : Mem), i < 64 ∧
    Frame p st.mem m ∧ Register p m (atCount y s u (i+1)).1 y ∧
    cur = {st with mem := m} ∧
    ls = f.loc p (.i32 (UInt32.ofNat (i+1))) (UInt64.ofNat (atCount y s u (i+1)).2) t
  apply wp_loop_cons inv fuel ⟨63, w, st.mem, by decide, Frame.refl _ _, reg, rfl, rfl⟩
  rintro cur ls ⟨i,t,m,lt,frame,now,rfl,rfl⟩
  apply body_wp ok lt now fits pos
  intro m' t' frame' after
  have total := frame.trans frame'
  cases i with
  | zero =>
    simp only [↓reduceIte, List.take_zero, List.drop_zero, List.nil_append]
    exact k m' t' total after
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, List.take_zero, List.drop_zero, List.nil_append]
    refine ⟨⟨i, t', m', by omega, total, after, rfl, rfl⟩, ?_⟩
    change (UInt32.ofNat (i+1)).toNat < (UInt32.ofNat (i+2)).toNat
    have cap : UInt32.size = 2^32 := rfl
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

def qr (y : Nat) (s : State) : State :=
  let v := s.1*radix + s.2
  (v%y, v/y)

/-- The direction determines which state is input. The same relation
applies on the second pass after the result block has been allocated. -/
theorem word_wp
    (ok : Valid y s) (fits : y < radix^p.b) (pos : 0 < p.b)
    (reg : Register p st.mem (if u then qr y s else s).1 y) (j : Value)
    (k : ∀ m t, Frame p st.mem m → Register p m (if u then s else qr y s).1 y →
      wp n rest Q {st with mem := m}
        (f.loc p (.i32 0) (UInt64.ofNat (if u then s else qr y s).2) t) env) :
    wp n (.const 64 :: .localSet 7 :: .loop 0 0 (body u) :: rest) Q st (f.loc p j (UInt64.ofNat (if u then qr y s else s).2) w) env := by
  have start : atCount y s u 64 = if u then qr y s else s := by
    cases u
    · rfl
    · exact (NatDivReversible.word ok).1
  have stop : atCount y s u 0 = if u then s else qr y s := by
    cases u
    · exact (NatDivReversible.word ok).1
    · rfl
  rw [← start] at reg ⊢
  rw [← stop] at k
  simp (disch := omega) only [Fixed.loc, wp_const_cons,
    wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
  exact run (f := f) (w := w) ok reg fits pos k

end FirTalos.Binary.NatDivBit
