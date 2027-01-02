import FirTalos.Binary.NatDivPreload
import FirTalos.Binary.NatDivCompare
import FirTalos.Binary.NatDivMemory

/-! # The high-to-low comparison of the shifted remainder with the divisor -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivCompareLoop
open Wasm FirTalos.Binary.NatDivTransfer FirTalos.Binary.NatDivCompare
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivMemory (Digits)
open private address from FirTalos.Binary.NatDivPreload
open private divMultiStep divLocal limbAddress rawLocal indexLocal comparisonLocal rightParam
  divCur64Local divB64Local rightCountLocal from Fir.Wasm.Emit.ResidentNatArithmetic

def work : Program :=
  [.localGet 4, .const 1, .sub, .localSet 4,
   .localGet 12, .const 32, .add, .localGet 4, .const 3, .shl, .add, .load64 0, .localSet 16,
   .localGet 1, .const 32, .add, .localGet 4, .const 3, .shl, .add, .load64 0, .localSet 18,
   .localGet 16, .localGet 18, .neI64, .iff 0 0
     [.localGet 16, .localGet 18, .ltUI64, .iff 0 0 [.const 0, .localSet 5] [], .br 2] [],
   .br 0]

def body : Program := [.localGet 4, .eqz, .iff 0 0 [.br 2] []] ++ work

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels ((divMultiStep.drop 11).take 1) =
      .ok [.iff 0 0 [.localGet 3, .localSet 4, .block 0 0 [.loop 0 0 body]] []] := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have cmp : findFVar? loc comparisonLocal = some 5 := by unfold loc; cases q <;> decide
  have base : findFVar? loc rawLocal = some 12 := by unfold loc; cases q <;> decide
  have rp : findFVar? loc rightParam = some 1 := by unfold loc; cases q <;> decide
  have ix : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have cnt : findFVar? loc rightCountLocal = some 3 := by unfold loc; cases q <;> decide
  have cur : findFVar? loc divCur64Local = some 18 := by unfold loc; cases q <;> decide
  have old : findFVar? loc divB64Local = some 16 := by unfold loc; cases q <;> decide
  unfold loc at cmp base rp ix cnt cur old
  let done := divLocal "divideCmpDone"
  let again := divLocal "divideCmpLoop"
  have shape : (divMultiStep.drop 11).take 1 = [.ifElse [
    .localGet rightCountLocal, .localSet indexLocal,
    .block done [.loop again ([
        .localGet indexLocal, .i32Eqz, .ifElse [.br done] [],
        .localGet indexLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
        limbAddress rawLocal indexLocal 3 ++ [.i64Load .uint64 0, .localSet divB64Local] ++
        limbAddress rightParam indexLocal 3 ++ [.i64Load .uint64 0, .localSet divCur64Local,
        .localGet divB64Local, .localGet divCur64Local, .i64Ne,
        .ifElse [.localGet divB64Local, .localGet divCur64Local, .i64LtU,
          .ifElse [.i32Const .uint32 0, .localSet comparisonLocal] [], .br done] [],
        .br again])]] []] := rfl
  have stop : findLabel? (none :: some again :: some done :: none :: labels) done = some 2 := rfl
  have more : findLabel? (some again :: some done :: none :: labels) again = some 0 := rfl
  simp only [body, work, shape, limbAddress, List.cons_append, List.nil_append,
    instructions, instruction, cmp, base, rp, ix, cnt, cur, old, stop, more,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

structure Saved where
  left : Value
  count : Value
  part : Value
  bit : Value
  limb : Value
  len : Value
  low : Value
  high : Value
  out : Value
  addr : Value
  rem : Value
  carry : Value
  tail : List Value
  stack : List Value

def Saved.loc (s : Saved) (raw rhs : UInt32) (b i : Nat) (cmp : UInt32) (u v : Value) : Locals :=
  ⟨[s.left, .i32 rhs], s.count :: .i32 (UInt32.ofNat b) :: .i32 (UInt32.ofNat i) ::
    .i32 cmp :: s.part :: s.bit :: s.limb :: s.len :: s.low :: s.high :: .i32 raw ::
    s.out :: s.addr :: s.rem :: u :: s.carry :: v :: s.tail, s.stack⟩

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H}

private theorem read {p : UInt32} {m : Mem} {b x i : Nat} (lt : i < b)
    (size : p.toNat + 32 + 8*b ≤ UInt32.size)
    (room : p.toNat + 32 + 8*b ≤ m.pages * 65536)
    (digits : Digits m (p.toNat + 32) b x) :
    ¬ ((ptr p i).toNat + (0 : UInt32).toNat + 8 > m.pages * 65536) ∧
    m.read64 (ptr p i) = digit x i := by
  constructor
  · have eq : (ptr p i).toNat = p.toNat + 32 + 8*i := UInt32.toNat_ofNat_of_lt' (by omega)
    rw [eq]
    change ¬ (p.toNat + 32 + 8*i + 0 + 8 > m.pages * 65536)
    omega
  · unfold digit
    rw [Nat.pow_mul]
    exact digits i lt

set_option maxHeartbeats 800000 in
private theorem step {raw rhs : UInt32} {b i x y : Nat} {s : Saved} {u v : Value}
    (lt : i < b)
    (sz : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (sz' : rhs.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (room' : rhs.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (dx : Digits st.mem (raw.toNat + 32) b x) (dy : Digits st.mem (rhs.toNat + 32) b y)
    (k : let a := digit x i
         let d := digit y i
         if a = d then Q (.Break 0 st (s.loc raw rhs b i 1 (.i64 a) (.i64 d)))
         else Q (.Break 1 st (s.loc raw rhs b i (if a < d then 0 else 1) (.i64 a) (.i64 d)))) :
    wp n work Q st (s.loc raw rhs b (i+1) 1 u v) env := by
  have cap : UInt32.size = 2^32 := rfl
  have atI := address raw i (by omega)
  have atJ := address rhs i (by omega)
  obtain ⟨lo, a⟩ := read lt sz room dx
  obtain ⟨hi, d⟩ := read lt sz' room' dy
  have dec : UInt32.ofNat (i+1) - 1 = UInt32.ofNat i := by
    rw [UInt32.ofNat_add]
    exact UInt32.add_sub_cancel _ _
  simp (disch := omega) only [ite_eq_left, work, Saved.loc, wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?,
    List.length_cons, List.length_nil, wp_const_cons, wp_add_cons, wp_shl_cons, wp_load64_cons,
    wp_sub_cons, wp_neI64_cons, lo, hi, a, d, UInt32.add_zero, dec, atI, atJ, ↓reduceIte,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  apply wp_iff_cons rfl
  dsimp only at k
  by_cases eq : digit x i = digit y i
  · rw [ite_eq_left eq] at k
    simp only [eq, ne_eq, not_true_eq_false, ↓reduceIte, wp_nil, List.take_zero, List.drop_zero,
      List.nil_append, wp_br_cons]
    rw [eq] at k
    exact k
  · rw [ite_eq_right eq] at k
    rw [ite_eq_left eq, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp (disch := omega) only [ite_eq_left, wp_localGet_cons, Locals.get, List.length_cons, List.length_nil,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT, List.getElem?_cons_succ, List.getElem?_cons_zero,
      ↓reduceIte, wp_ltUI64_cons]
    apply wp_iff_cons rfl
    by_cases small : digit x i < digit y i
    · rw [ite_eq_left small] at k
      rw [ite_eq_left small, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp (disch := omega) only [ite_eq_left, wp_const_cons, wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT, List.set_cons_succ, List.set_cons_zero,
        ↓reduceIte, wp_nil, List.take_zero, List.drop_zero, List.nil_append, wp_br_cons]
      exact k
    · rw [ite_eq_right small] at k
      simp only [small, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero,
        List.drop_zero, List.nil_append, wp_br_cons]
      exact k

theorem loop_wp {raw rhs : UInt32} {b x y : Nat} {s : Saved} {u v : Value}
    (sz : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (sz' : rhs.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (room' : rhs.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (dx : Digits st.mem (raw.toNat + 32) b x) (dy : Digits st.mem (rhs.toNat + 32) b y)
    (k : ∀ i a d, wp n rest Q st (s.loc raw rhs b i (if ge x y b then 1 else 0) a d) env) :
    wp n (.block 0 0 [.loop 0 0 body] :: rest) Q st (s.loc raw rhs b b 1 u v) env := by
  have cap : UInt32.size = 2^32 := rfl
  let inv : AssertionF H := fun cur ls => ∃ (i : Nat) (a d : Value), i ≤ b ∧
    ge x y b = ge x y i ∧ cur = st ∧ ls = s.loc raw rhs b i 1 a d
  let fuel := fun (_ : Store H) (ls : Locals) =>
    match ls.get 4 with | some (.i32 w) => w.toNat | _ => 0
  apply wp_block_cons
  apply wp_loop_cons inv fuel ⟨b, u, v, Nat.le_refl _, rfl, rfl, rfl⟩
  rintro cur ls ⟨i,a,d,le,value,rfl,rfl⟩
  simp (disch := omega) only [body, List.cons_append, List.nil_append, Saved.loc, wp_localGet_cons,
    Locals.get, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, wp_eqz_cons]
  apply wp_iff_cons rfl
  cases i with
  | zero =>
    rw [value, ge] at k
    simp only [show UInt32.ofNat 0 = 0 from rfl, ↓reduceIte]
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), wp_br_cons]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    exact k 0 a d
  | succ i =>
    have nz : UInt32.ofNat (i+1) ≠ 0 := by
      rw [Ne, ← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' (by omega)]
      change i+1 ≠ 0
      omega
    simp only [nz, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero,
      List.drop_zero, List.nil_append]
    apply step (s := s) le sz sz' room room' dx dy
    dsimp only
    rw [ge] at value
    split
    next same =>
      rw [ite_eq_right (not_not.mpr same)] at value
      refine ⟨⟨i, .i64 (digit x i), .i64 (digit y i), by omega, value, rfl, rfl⟩, ?_⟩
      simp (disch := omega) only [fuel, Saved.loc, Locals.get, List.length_cons, List.length_nil,
        ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
      omega
    next ne =>
      rw [ite_eq_left ne] at value
      rw [value] at k
      have result : (if digit x i < digit y i then (0 : UInt32) else 1) =
          (if decide (digit y i < digit x i) then 1 else 0) := by
        simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
        have := mt UInt64.toNat_inj.mp ne
        split_ifs <;> first | rfl | omega
      rw [result]
      exact k i _ _

end FirTalos.Binary.NatDivCompareLoop
