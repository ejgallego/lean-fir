import FirTalos.Binary.NatDivLeftLoop
import FirTalos.Binary.NatDivUnload

/-! # The complete reverse shift of the in-place remainder -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivRightLoop
open Wasm FirTalos.Binary.NatDivTransfer
open FirTalos.Binary.NatDivLeftLoop (Saved)
open FirTalos.Binary.NatDivPreload (ptr)
open private address from FirTalos.Binary.NatDivPreload
open private divUndoBit divLocal limbAddress rawLocal indexLocal divAddrLocal
  divCur64Local divRem64Local from Fir.Wasm.Emit.ResidentNatArithmetic

def body : Program :=
  [.localGet 4, .const 1, .sub, .localSet 4,
   .localGet 12, .const 32, .add, .localGet 4, .const 3, .shl, .add, .localSet 14,
   .localGet 14, .load64 0, .localSet 18, .localGet 14, .localGet 18, .constI64 1,
   .shrUI64, .localGet 17, .constI64 63, .shlI64, .orI64, .store64 0,
   .localGet 18, .localSet 17, .localGet 4, .iff 0 0 [.br 1] []]

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels ((divUndoBit.drop 9).take 1) =
      .ok [.loop 0 0 body] := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have ad : findFVar? loc divAddrLocal = some 14 := by unfold loc; cases q <;> decide
  have base : findFVar? loc rawLocal = some 12 := by unfold loc; cases q <;> decide
  have ix : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have cur : findFVar? loc divCur64Local = some 18 := by unfold loc; cases q <;> decide
  have rem : findFVar? loc divRem64Local = some 17 := by unfold loc; cases q <;> decide
  unfold loc at ad base ix cur rem
  let again := divLocal "shiftBack"
  have shape : (divUndoBit.drop 9).take 1 = [.loop again
      ([.localGet indexLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
       limbAddress rawLocal indexLocal 3 ++ [
       .localSet divAddrLocal, .localGet divAddrLocal, .i64Load .uint64 0, .localSet divCur64Local,
       .localGet divAddrLocal, .localGet divCur64Local, .i64Const .uint64 1, .i64ShrU,
       .localGet divRem64Local, .i64Const .uint64 63, .i64Shl, .i64Or, .i64Store .uint64 0,
       .localGet divCur64Local, .localSet divRem64Local, .localGet indexLocal,
       .ifElse [.br again] []])] := rfl
  have more : findLabel? (none :: some again :: labels) again = some 1 := rfl
  simp only [body, shape, limbAddress, List.cons_append, List.nil_append,
    instructions, instruction, ad, base, ix, cur, rem, more, Bind.bind, Except.bind, pure, Except.pure]
  rfl

def back (raw : UInt32) : Nat → Mem → UInt64 → Mem × UInt64
  | 0, m, c => (m,c)
  | i+1, m, c =>
    let a := m.read64 (ptr raw i)
    back raw i (m.write64 (ptr raw i) ((a >>> 1) ||| (c <<< 63))) a

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H}

set_option maxHeartbeats 800000 in
private theorem write {raw : UInt32} {b i : Nat} {s : Saved} {last ad : Value} {c : UInt64}
    (locals : s.other.length = 7) (lt : i < b)
    (size : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (k : let p := ptr raw i
         let a := st.mem.read64 p
         let cur := {st with mem := st.mem.write64 p ((a >>> 1) ||| (c <<< 63))}
         let loc := s.loc raw b i a (.i32 p) (.i64 a)
         if i ≠ 0 then Q (.Break 0 cur loc) else Q (.Fallthrough cur loc)) :
    wp n body Q st (s.loc raw b (i+1) c ad last) env := by
  have cap : UInt32.size = 2^32 := rfl
  have atI := address raw i (by omega)
  have exactAddr : (ptr raw i).toNat = raw.toNat + 32 + 8*i :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have lo : ¬ ((ptr raw i).toNat + (0 : UInt32).toNat + 8 >
      st.mem.pages * 65536) := by
    rw [exactAddr]
    clear * - room lt
    change ¬ (raw.toNat + 32 + 8*i + 0 + 8 > st.mem.pages * 65536)
    omega
  have dec : UInt32.ofNat (i+1) - 1 = UInt32.ofNat i := by
    rw [UInt32.ofNat_add]
    exact UInt32.add_sub_cancel _ _
  have nz : UInt32.ofNat i ≠ 0 ↔ i ≠ 0 := by
    rw [Ne, ← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' (by omega)]
    rfl
  simp (disch := omega) only [body, Saved.loc, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_append, List.length_cons, List.length_nil, locals, wp_sub_cons,
    wp_const_cons, wp_add_cons, wp_shl_cons, wp_load64_cons, wp_store64_cons,
    wp_shlI64_cons, wp_constI64_cons, wp_orI64_cons, wp_shrUI64_cons,
    lo, UInt32.add_zero, ite_eq_left, dec, atI, ↓reduceIte,
    List.getElem?_append_right, List.set_append_right, Nat.reduceSub,
    Nat.reduceAdd, Nat.reduceLT, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  apply wp_iff_cons rfl

  dsimp only at k
  by_cases more : i ≠ 0
  · rw [ite_eq_left more] at k
    rw [ite_eq_left (nz.mpr more), wp_br_cons]
    exact k
  · rw [ite_eq_right more] at k
    rw [ite_eq_right (mt nz.mp more)]
    simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    exact k

theorem loop_wp {raw : UInt32} {b : Nat} {s : Saved} {c : UInt64} {ad last : Value}
    (locals : s.other.length = 7) (large : 0 < b)
    (size : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (k : ∀ a v, wp n rest Q {st with mem := (back raw b st.mem c).1}
      (s.loc raw b 0 (back raw b st.mem c).2 a v) env) :
    wp n (.loop 0 0 body :: rest) Q st (s.loc raw b b c ad last) env := by
  let inv : AssertionF H := fun cur ls => ∃ (i : Nat) (w : UInt64) (p v : Value), i < b ∧
    raw.toNat + 32 + 8*b ≤ cur.mem.pages * 65536 ∧ ls = s.loc raw b (i+1) w p v ∧
    ∀ a d, wp n rest Q {cur with mem := (back raw (i+1) cur.mem w).1}
      (s.loc raw b 0 (back raw (i+1) cur.mem w).2 a d) env
  let fuel := fun (_ : Store H) (ls : Locals) =>
    match ls.get 4 with | some (.i32 w) => w.toNat | _ => 0
  have init : inv st (s.loc raw b b c ad last) := by
    refine ⟨b-1, c, ad, last, by omega, room, ?_, ?_⟩ <;> rw [show b-1+1 = b by omega]
    exact k
  apply wp_loop_cons inv fuel init
  rintro cur ls ⟨i,w,p,v,lt,space,rfl,post⟩
  apply write locals lt size space
  dsimp only
  cases i with
  | zero =>
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.take_zero, List.drop_zero, List.nil_append]
    exact post _ _
  | succ i =>
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    let a := cur.mem.read64 (ptr raw (i+1))
    refine ⟨⟨i, a, .i32 (ptr raw (i+1)), .i64 a, by omega, space, rfl, post⟩, ?_⟩
    simp (disch := omega) only [fuel, Saved.loc, Locals.get, List.length_cons, List.length_nil,
      List.length_append, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

open FirTalos.Binary.NatDivLeftLoop (shift)
open private overwrite from FirTalos.Binary.NatDivUnload
open FirTalos.Concrete.ResidentMemoryRel

private theorem bit_out (raw : UInt32) (m : Mem) {c : UInt64} (small : c.toNat ≤ 1) (k : Nat) :
    (shift raw m c k).2.toNat ≤ 1 := by
  cases k with
  | zero => exact small
  | succ k =>
    let a := (shift raw m c k).1.read64 (ptr raw k)
    change (a >>> 63).toNat ≤ 1
    have := a.toNat_lt
    rw [UInt64.toNat_shiftRight]
    change a.toNat >>> 63 ≤ 1
    rw [Nat.shiftRight_eq_div_pow]
    omega

/-- All bytes, including those outside the register, return to their
original values. The last carry recovers the incoming dividend bit. -/
theorem shift_roundtrip (raw : UInt32) (m : Mem) {c : UInt64} (small : c.toNat ≤ 1)
    (k : Nat) {next : UInt64} (link : next.toNat % 2 = (shift raw m c k).2.toNat) :
    let t := back raw k (shift raw m c k).1 next
    t.1 = m ∧ t.2.toNat % 2 = c.toNat := by
  induction k generalizing next with
  | zero => exact ⟨rfl, link⟩
  | succ k ih =>
    let t := shift raw m c k
    let a := t.1.read64 (ptr raw k)
    let d := a <<< 1 ||| t.2
    have undo := NatDivDigits.inverse_shift a t.2 next (bit_out raw m small k) link
    have original : (t.1.write64 (ptr raw k) d).write64 (ptr raw k)
        ((d >>> 1) ||| (next <<< 63)) = t.1 := by
      rw [overwrite, show ((d >>> 1) ||| (next <<< 63)) = a from undo.1]
      exact write64_read64_self _ _
    have eq : back raw (k+1) (shift raw m c (k+1)).1 next = back raw k t.1 d := by
      change back raw (k+1) (t.1.write64 (ptr raw k) d) next = _
      simp only [back, read64_write64_self, original]
    rw [eq]
    exact ih undo.2

end FirTalos.Binary.NatDivRightLoop
