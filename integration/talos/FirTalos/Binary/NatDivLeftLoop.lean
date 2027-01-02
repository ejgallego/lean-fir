import FirTalos.Binary.NatDivPreload
import FirTalos.Binary.NatDivShift

/-! # The complete forward shift of the in-place remainder -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivLeftLoop
open Wasm FirTalos.Binary.NatDivTransfer
open FirTalos.Binary.NatDivPreload (ptr)
open private address from FirTalos.Binary.NatDivPreload
open private divMultiStep divLocal limbAddress rawLocal indexLocal divAddrLocal rightCountLocal
  divCur64Local divRem64Local from Fir.Wasm.Emit.ResidentNatArithmetic

def work : Program :=
  [.localGet 12, .const 32, .add, .localGet 4, .const 3, .shl, .add, .localSet 14,
   .localGet 14, .load64 0, .localSet 18, .localGet 14, .localGet 18, .constI64 1,
   .shlI64, .localGet 17, .orI64, .store64 0,
   .localGet 18, .constI64 63, .shrUI64, .localSet 17,
   .localGet 4, .const 1, .add, .localSet 4, .br 0]

def body : Program :=
  [.localGet 4, .localGet 3, .eq, .iff 0 0 [.br 2] []] ++ work

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels ((divMultiStep.drop 6).take 1) =
      .ok [.block 0 0 [.loop 0 0 body]] := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have ad : findFVar? loc divAddrLocal = some 14 := by unfold loc; cases q <;> decide
  have base : findFVar? loc rawLocal = some 12 := by unfold loc; cases q <;> decide
  have ix : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have cnt : findFVar? loc rightCountLocal = some 3 := by unfold loc; cases q <;> decide
  have cur : findFVar? loc divCur64Local = some 18 := by unfold loc; cases q <;> decide
  have rem : findFVar? loc divRem64Local = some 17 := by unfold loc; cases q <;> decide
  unfold loc at ad base ix cnt cur rem
  let done := divLocal "divideShlDone"
  let again := divLocal "divideShlLoop"
  have shape : (divMultiStep.drop 6).take 1 = [.block done [.loop again
      ([.localGet indexLocal, .localGet rightCountLocal, .i32Eq, .ifElse [.br done] []] ++
       limbAddress rawLocal indexLocal 3 ++ [
       .localSet divAddrLocal, .localGet divAddrLocal, .i64Load .uint64 0, .localSet divCur64Local,
       .localGet divAddrLocal, .localGet divCur64Local, .i64Const .uint64 1, .i64Shl,
       .localGet divRem64Local, .i64Or, .i64Store .uint64 0,
       .localGet divCur64Local, .i64Const .uint64 63, .i64ShrU, .localSet divRem64Local,
       .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
       .br again])]] := rfl
  have stop : findLabel? (none :: some again :: some done :: labels) done = some 2 := rfl
  have more : findLabel? (some again :: some done :: labels) again = some 0 := rfl
  simp only [body, work, shape, limbAddress, List.cons_append, List.nil_append,
    instructions, instruction, ad, base, ix, cnt, cur, rem, stop, more,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

structure Saved where
  left : Value
  right : Value
  count : Value
  other : List Value
  out : Value
  r15 : Value
  r16 : Value
  tail : List Value
  stack : List Value

def Saved.loc (s : Saved) (raw : UInt32) (b i : Nat) (c : UInt64) (addr last : Value) : Locals :=
  ⟨[s.left, s.right], s.count :: .i32 (UInt32.ofNat b) :: .i32 (UInt32.ofNat i) ::
    (s.other ++ (.i32 raw :: s.out :: addr :: s.r15 :: s.r16 :: .i64 c :: last :: s.tail)), s.stack⟩

def shift (raw : UInt32) (m : Mem) (c : UInt64) : Nat → Mem × UInt64
  | 0 => (m,c)
  | i+1 =>
    let t := shift raw m c i
    let a := t.1.read64 (ptr raw i)
    (t.1.write64 (ptr raw i) ((a <<< 1) ||| t.2), a >>> 63)

theorem pages (raw : UInt32) (m : Mem) (c : UInt64) (i : Nat) :
    (shift raw m c i).1.pages = m.pages := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H}

set_option maxHeartbeats 800000 in
private theorem write {raw : UInt32} {b i : Nat} {s : Saved} {last ad : Value} {c : UInt64}
    (locals : s.other.length = 7) (lt : i < b)
    (size : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (k : let p := ptr raw i
         let a := st.mem.read64 p
         Q (.Break 0 {st with mem := st.mem.write64 p ((a <<< 1) ||| c)}
           (s.loc raw b (i+1) (a >>> 63) (.i32 p) (.i64 a)))) :
    wp n work Q st (s.loc raw b i c ad last) env := by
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
  have step (j : Nat) : 1 + UInt32.ofNat j = UInt32.ofNat (j+1) := by
    rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
  simp (disch := omega) only [work, Saved.loc, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_append, List.length_cons, List.length_nil, locals, wp_br_cons,
    wp_const_cons, wp_add_cons, wp_shl_cons, wp_load64_cons, wp_store64_cons,
    wp_shlI64_cons, wp_constI64_cons, wp_orI64_cons, wp_shrUI64_cons,
    lo, UInt32.add_zero, ite_eq_left, step, atI, ↓reduceIte,
    List.getElem?_append_right, List.set_append_right, Nat.reduceSub,
    Nat.reduceAdd, Nat.reduceLT, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  exact k

private theorem guard_step {raw : UInt32} {b i : Nat} {s : Saved} {last ad : Value} {c : UInt64}
    (le : i ≤ b) (small : b < UInt32.size)
    (k : if i = b then Q (.Break 1 st (s.loc raw b i c ad last))
         else wp n work Q st (s.loc raw b i c ad last) env) :
    wp n body Q st (s.loc raw b i c ad last) env := by
  have eq : UInt32.ofNat i = UInt32.ofNat b ↔ i = b := by
    rw [← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' small]
  simp (disch := omega) only [body, List.cons_append, List.nil_append, Saved.loc,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, List.length_append,
    ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, wp_eq_cons, eq]
  apply wp_iff_cons rfl
  split at k
  next done =>
    subst i
    simp only [↓reduceIte]
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), wp_br_cons]
    exact k
  next more =>
    simp only [more, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero, List.drop_zero,
      List.nil_append]
    exact k

theorem loop_wp {raw : UInt32} {b : Nat} {s : Saved} {c : UInt64} {ad last : Value}
    (locals : s.other.length = 7)
    (size : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (k : ∀ a v, wp n rest Q {st with mem := (shift raw st.mem c b).1}
      (s.loc raw b b (shift raw st.mem c b).2 a v) env) :
    wp n (.block 0 0 [.loop 0 0 body] :: rest) Q st (s.loc raw b 0 c ad last) env := by
  have cap : UInt32.size = 2^32 := rfl
  let inv : AssertionF H := fun cur ls => ∃ (i : Nat) (p v : Value), i ≤ b ∧
    cur = {st with mem := (shift raw st.mem c i).1} ∧
    ls = s.loc raw b i (shift raw st.mem c i).2 p v
  let fuel := fun (_ : Store H) (ls : Locals) =>
    match ls.get 4 with | some (.i32 w) => b - w.toNat | _ => 0
  apply wp_block_cons
  apply wp_loop_cons inv fuel ⟨0, ad, last, Nat.zero_le _, rfl, rfl⟩
  rintro cur ls ⟨i,p,v,le,rfl,rfl⟩
  apply guard_step le (by omega)
  split
  next done =>
    subst i
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    exact k p v
  next more =>
    have lt : i < b := by omega
    apply write locals lt size
    · change raw.toNat + 32 + 8*b ≤ (shift raw st.mem c i).1.pages * 65536
      rwa [pages]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    refine ⟨⟨i+1, .i32 (ptr raw i), .i64 ((shift raw st.mem c i).1.read64 (ptr raw i)),
      lt, rfl, rfl⟩, ?_⟩
    simp (disch := omega) only [fuel, Saved.loc, Locals.get, List.length_cons, List.length_nil,
      List.length_append, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    exact Nat.sub_lt_sub_left lt (Nat.lt_succ_self i)

end FirTalos.Binary.NatDivLeftLoop
