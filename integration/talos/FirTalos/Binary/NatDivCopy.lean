import FirTalos.Binary.NatDivFill

/-! # The complete result-copy loop -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivOutput
open Wasm Fir.Wasm.Concrete FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivPreload (ptr)

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {l : Layout} {s : Keep} {w : Vars}
  {x y i z k : Nat} {q : Bool} {out : UInt32}

def copying (s : Keep) (l : Layout) (w : Vars) (out : UInt32) (i k : Nat) (a : Value) :=
  loc {s with out := .i32 out} l w i k a

private theorem store_wp (b : Writable l out k st.mem) (lt : i < k)
    (post : let a := digit z i
            let t := {st with mem := st.mem.write64 (ptr out i) a}
            let ls := copying s l w out (i+1) k (.i64 a)
            if i+1 < k then Q (.Break 0 t ls) else Q (.Fallthrough t ls)) :
    wp n store Q st (copying s l w out i k (.i64 (digit z i))) env := by
  have cap : UInt32.size = 2^32 := rfl
  have sz := b.size
  have atI := NatDivPreload.addr_eq out i (by omega)
  have room : ¬ ((ptr out i).toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
    have := b.room
    have eq : (ptr out i).toNat = out.toNat + 32 + 8*i := UInt32.toNat_ofNat_of_lt' (by omega)
    rw [eq]
    change ¬ (out.toNat + 32 + 8*i + 0 + 8 > _)
    omega
  have inc : 1 + UInt32.ofNat i = UInt32.ofNat (i+1) := by
    rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
  have cmp : UInt32.ofNat (i+1) < UInt32.ofNat k ↔ i+1 < k := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]
  simp (disch := omega) only [store, addr, copying, loc, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    index, current, List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ,
    List.set_cons_zero, wp_const_cons, wp_add_cons, wp_shl_cons, wp_store64_cons,
    atI, room, UInt32.add_zero, inc, wp_ltU_cons, cmp]
  apply wp_iff_cons rfl
  dsimp only at post
  split at post
  next yes =>
    rw [ite_eq_left yes, ite_eq_left (by decide : (1 : UInt32) ≠ 0), wp_br_cons]
    exact post
  next no =>
    simp only [no, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero,
      List.drop_zero, List.nil_append]
    exact post

private def remaining (k : Nat) (_ : Store H) (ls : Locals) : Nat :=
  match (ls.locals[2]? : Option Value) with | some (.i32 w) => k - w.toNat | _ => 0

theorem copy_wp (pos : Position l x y 0 st.mem) (held : Held l x y 0 w)
    (writable : Writable l out k st.mem) (positive : 0 < k) (le : k ≤ width q l)
    (post : wp n rest Q {st with mem := fill out (result q x y) st.mem k}
      (copying s l w out k k (.i64 (digit (result q x y) (k-1)))) env) :
    wp n (copy q ++ rest) Q st
      (Keep.loc {s with len := index k, out := .i32 out} l (index 0) w) env := by
  let z := result q x y
  have small := width_small l q pos.reg.bounds
  let inv : AssertionF H := fun cur ls => ∃ (i : Nat) (a : Value), i < k ∧
    cur = {st with mem := fill out z st.mem i} ∧ ls = copying s l w out i k a
  simp (disch := omega) only [copy, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, List.cons_append,
    List.nil_append, wp_const_cons, wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil,
    ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.set_cons_succ,
    List.set_cons_zero]
  apply wp_loop_cons inv (remaining k) ⟨0, w.work.temps.cur, positive, rfl, rfl⟩
  rintro cur ls ⟨i,a,lt,rfl,rfl⟩
  have stage := keep_position writable pos z (Nat.le_of_lt lt)
  apply read_wp (s := {s with out := .i32 out}) (a := a) (k := k) stage held (Nat.lt_of_lt_of_le lt le)
  apply store_wp (z := z) (s := s) (w := w) (writable.same (pages out z st.mem i)) lt
  dsimp only
  split
  next more =>
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    refine ⟨⟨i+1, .i64 (digit z i), more, rfl, rfl⟩, ?_⟩
    change k - (UInt32.ofNat (i+1)).toNat < k - (UInt32.ofNat i).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  next done =>
    have last : k = i+1 := by omega
    subst k
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    exact post

end FirTalos.Binary.NatDivOutput
