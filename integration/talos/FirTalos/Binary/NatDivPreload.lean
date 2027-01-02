import FirTalos.Binary.NatDivTransfer
import Interpreter.Wasm.Wp.Loop
import Interpreter.Wasm.Wp.Block

/-! # Execution of the preload loop over any number of divisor limbs -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivPreload
open Wasm FirTalos.Binary.NatDivTransfer
open private divScan divLocal limbAddress rawLocal indexLocal divAddrLocal rightCountLocal
  from Fir.Wasm.Emit.ResidentNatArithmetic

def body : Program :=
  [.localGet 12, .const 32, .add, .localGet 4, .const 3, .shl, .add, .localSet 14,
   .localGet 14, .localGet 14, .load64 8, .store64 0,
   .localGet 4, .const 1, .add, .localSet 4,
   .localGet 4, .const 1, .add, .localGet 3, .ltU, .iff 0 0 [.br 1] []]

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels ((divScan.drop 15).take 1) =
      .ok [.loop 0 0 body] := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have ad : findFVar? loc divAddrLocal = some 14 := by unfold loc; cases q <;> decide
  have ptr : findFVar? loc rawLocal = some 12 := by unfold loc; cases q <;> decide
  have ix : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have cnt : findFVar? loc rightCountLocal = some 3 := by unfold loc; cases q <;> decide
  unfold loc at ad ptr ix cnt
  have shape : (divScan.drop 15).take 1 = [.loop (divLocal "preload")
      (limbAddress rawLocal indexLocal 3 ++ [
       .localSet divAddrLocal, .localGet divAddrLocal, .localGet divAddrLocal,
       .i64Load .uint64 8, .i64Store .uint64 0, .localGet indexLocal,
       .i32Const .uint32 1, .i32Add, .localSet indexLocal,
       .localGet indexLocal, .i32Const .uint32 1, .i32Add,
       .localGet rightCountLocal, .i32LtU, .ifElse [.br (divLocal "preload")] []])] := rfl
  have lbl : findLabel? (none :: some (divLocal "preload") :: labels) (divLocal "preload") =
      some 1 := rfl
  simp only [body, shape, limbAddress, List.cons_append, List.nil_append,
    instructions, instruction, ad, ptr, ix, cnt, lbl, Bind.bind, Except.bind, pure, Except.pure]
  rfl

structure Saved where
  left : Value
  right : Value
  count : Value
  other : List Value
  out : Value
  tail : List Value
  stack : List Value

def Saved.loc (s : Saved) (raw : UInt32) (b i : Nat) (addr : Value) : Locals :=
  ⟨[s.left, s.right], s.count :: .i32 (UInt32.ofNat b) :: .i32 (UInt32.ofNat i) ::
    (s.other ++ (.i32 raw :: s.out :: addr :: s.tail)), s.stack⟩

def ptr (raw : UInt32) (i : Nat) := UInt32.ofNat (raw.toNat + 32 + 8*i)

def walk (raw : UInt32) (m : Mem) : Nat → Mem
  | 0 => m
  | i+1 => transfer (walk raw m i) (ptr raw i) false

theorem pages (raw : UInt32) (m : Mem) (i : Nat) : (walk raw m i).pages = m.pages := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

private theorem address (raw : UInt32) (i : Nat)
    (room : raw.toNat + 32 + 8*i + 8 ≤ UInt32.size) :
    (UInt32.ofNat i <<< ((3 : UInt32) % 32)) + (32 + raw) = ptr raw i := by
  apply UInt32.toNat_inj.mp
  unfold ptr
  simp only [UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat, Nat.shiftLeft_eq]
  change ((i % 2^32 * 2^3 % 2^32 + (32 + raw.toNat) % 2^32) % 2^32) = (raw.toNat + 32 + 8*i) % 2^32
  change raw.toNat + 32 + 8*i + 8 ≤ 2^32 at room
  omega

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem step {raw : UInt32} {b i : Nat} {s : Saved} {last : Value}
    (locals : s.other.length = 7) (lt : i+1 < b)
    (size : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (k : let t := {st with mem := transfer st.mem (ptr raw i) false}
         let loc := s.loc raw b (i+1) (.i32 (ptr raw i))
         if i+2 < b then Q (.Break 0 t loc) else Q (.Fallthrough t loc)) :
    wp n body Q st (s.loc raw b i last) env := by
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
  have hi : ¬ ((ptr raw i).toNat + (8 : UInt32).toNat + 8 >
      st.mem.pages * 65536) := by
    rw [exactAddr]
    clear * - room lt
    change ¬ (raw.toNat + 32 + 8*i + 8 + 8 > st.mem.pages * 65536)
    omega
  have step (j : Nat) : 1 + UInt32.ofNat j = UInt32.ofNat (j+1) := by
    rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
  have cmp : UInt32.ofNat (i+1+1) < UInt32.ofNat b ↔ i+2 < b := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]
  simp (disch := omega) only [body, Saved.loc, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_append, List.length_cons, List.length_nil, locals,
    wp_const_cons, wp_add_cons, wp_shl_cons, wp_load64_cons, wp_store64_cons, wp_ltU_cons,
    lo, hi, UInt32.add_zero, ite_eq_left, step, atI, cmp, ↓reduceIte,
    List.getElem?_append_right, List.set_append_right, Nat.reduceSub,
    Nat.reduceAdd, Nat.reduceLT, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  apply wp_iff_cons rfl

  by_cases more : i+2 < b
  · dsimp only at k
    rw [ite_eq_left more] at k
    simp only [more, ↓reduceIte]
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), wp_br_cons]
    exact k
  · dsimp only at k
    rw [ite_eq_right more] at k
    simp only [more, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero,
      List.drop_zero, List.nil_append]
    exact k

theorem preload_wp {raw : UInt32} {b : Nat} {s : Saved} {first : Value}
    (locals : s.other.length = 7) (large : 2 ≤ b)
    (size : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (k : wp n rest Q {st with mem := walk raw st.mem (b-1)}
      (s.loc raw b (b-1) (.i32 (ptr raw (b-2)))) env) :
    wp n (.loop 0 0 body :: rest) Q st (s.loc raw b 0 first) env := by
  let inv : AssertionF H := fun cur ls => ∃ (i : Nat) (last : Value), i+1 < b ∧
    cur = {st with mem := walk raw st.mem i} ∧ ls = s.loc raw b i last
  let fuel := fun (_ : Store H) (ls : Locals) =>
    match ls.get 4 with | some (.i32 w) => b - w.toNat | _ => 0
  apply wp_loop_cons inv fuel ⟨0, first, by omega, rfl, rfl⟩
  rintro cur ls ⟨i,last,lt,rfl,rfl⟩
  apply step locals lt size
  · change raw.toNat + 32 + 8*b ≤ (walk raw st.mem i).pages * 65536
    rwa [pages]
  have cap : UInt32.size = 2^32 := rfl
  dsimp only
  by_cases more : i+2 < b
  · simp only [more, ↓reduceIte, List.take_zero, List.drop_zero, List.nil_append]
    refine ⟨⟨i+1, .i32 (ptr raw i), more, rfl, rfl⟩, ?_⟩
    simp (disch := omega) only [fuel, Saved.loc, Locals.get, List.length_cons, List.length_nil, List.length_append,
      ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    exact Nat.sub_lt_sub_left (by omega : i < b) (Nat.lt_succ_self i)
  · simp only [more, ↓reduceIte, List.take_zero, List.drop_zero, List.nil_append]
    rw [show b-1 = i+1 by omega, show b-2 = i by omega] at k
    exact k

end FirTalos.Binary.NatDivPreload
