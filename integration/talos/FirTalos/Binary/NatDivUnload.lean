import FirTalos.Binary.NatDivPreload

/-! # Execution of the unload loop over any number of divisor limbs -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivUnload
open FirTalos.Binary.NatDivPreload (Saved ptr)
open private address from FirTalos.Binary.NatDivPreload
open Wasm FirTalos.Binary.NatDivTransfer
open private divRestore divScanWords divLocal limbAddress rawLocal indexLocal divAddrLocal
  from Fir.Wasm.Emit.ResidentNatArithmetic

def body : Program :=
  [.localGet 4, .const 1, .sub, .localSet 4,
   .localGet 12, .const 32, .add, .localGet 4, .const 3, .shl, .add, .localSet 14,
   .localGet 14, .localGet 14, .load64 0, .store64 8,
   .localGet 4, .iff 0 0 [.br 1] []]

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels ((divRestore.drop ((divScanWords true).length + 4)).take 1) =
      .ok [.loop 0 0 body] := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have ad : findFVar? loc divAddrLocal = some 14 := by unfold loc; cases q <;> decide
  have ptr : findFVar? loc rawLocal = some 12 := by unfold loc; cases q <;> decide
  have ix : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  unfold loc at ad ptr ix
  have shape : (divRestore.drop ((divScanWords true).length + 4)).take 1 = [.loop (divLocal "unload")
      ([.localGet indexLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
       limbAddress rawLocal indexLocal 3 ++ [
       .localSet divAddrLocal, .localGet divAddrLocal, .localGet divAddrLocal,
       .i64Load .uint64 0, .i64Store .uint64 8, .localGet indexLocal,
       .ifElse [.br (divLocal "unload")] []])] := rfl
  have lbl : findLabel? (none :: some (divLocal "unload") :: labels) (divLocal "unload") =
      some 1 := rfl
  simp only [body, shape, limbAddress, List.cons_append, List.nil_append,
    instructions, instruction, ad, ptr, ix, lbl, Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- Visit the source words in descending order to move the remainder
prefix back up one slot. -/
def unload (raw : UInt32) : Nat → Mem → Mem
  | 0, m => m
  | i+1, m => unload raw i (transfer m (ptr raw i) true)

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem step {raw : UInt32} {b i : Nat} {s : Saved} {last : Value}
    (locals : s.other.length = 7) (lt : i+1 < b)
    (size : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (k : let t := {st with mem := transfer st.mem (ptr raw i) true}
         let loc := s.loc raw b i (.i32 (ptr raw i))
         if i ≠ 0 then Q (.Break 0 t loc) else Q (.Fallthrough t loc)) :
    wp n body Q st (s.loc raw b (i+1) last) env := by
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
  have dec : UInt32.ofNat (i+1) - 1 = UInt32.ofNat i := by
    rw [UInt32.ofNat_add]
    exact UInt32.add_sub_cancel _ _
  have nz : UInt32.ofNat i ≠ 0 ↔ i ≠ 0 := by
    rw [Ne, ← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' (by omega)]
    rfl
  simp (disch := omega) only [body, Saved.loc, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_append, List.length_cons, List.length_nil, locals,
    wp_const_cons, wp_add_cons, wp_shl_cons, wp_load64_cons, wp_store64_cons, wp_sub_cons,
    lo, hi, UInt32.add_zero, ite_eq_left, dec, atI, ↓reduceIte,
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

theorem unload_wp {raw : UInt32} {b : Nat} {s : Saved} {first : Value}
    (locals : s.other.length = 7) (large : 2 ≤ b)
    (size : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (k : wp n rest Q {st with mem := unload raw (b-1) st.mem}
      (s.loc raw b 0 (.i32 (ptr raw 0))) env) :
    wp n (.loop 0 0 body :: rest) Q st (s.loc raw b (b-1) first) env := by
  let inv : AssertionF H := fun cur ls => ∃ (i : Nat) (last : Value), i+1 < b ∧
    raw.toNat + 32 + 8*b ≤ cur.mem.pages * 65536 ∧ ls = s.loc raw b (i+1) last ∧
    wp n rest Q {cur with mem := unload raw (i+1) cur.mem}
      (s.loc raw b 0 (.i32 (ptr raw 0))) env
  let fuel := fun (_ : Store H) (ls : Locals) =>
    match ls.get 4 with | some (.i32 w) => w.toNat | _ => 0
  have init : inv st (s.loc raw b (b-1) first) := by
    refine ⟨b-2, first, by omega, room, ?_, ?_⟩ <;> rw [show b-2+1 = b-1 by omega]
    exact k
  apply wp_loop_cons inv fuel init
  rintro cur ls ⟨i,last,lt,space,rfl,post⟩
  apply step locals lt size space
  dsimp only
  cases i with
  | zero =>
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.take_zero, List.drop_zero, List.nil_append]
    exact post
  | succ i =>
    simp only [List.take_zero, List.drop_zero,
      List.nil_append]
    refine ⟨⟨i, .i32 (ptr raw (i+1)), by omega, space, rfl, post⟩, ?_⟩
    simp (disch := omega) only [fuel, Saved.loc, Locals.get, List.length_cons, List.length_nil,
      List.length_append, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

open FirTalos.Concrete.ResidentMemoryRel
open FirTalos.Binary.NatDivPreload (walk)

private theorem overwrite (m : Mem) (p : UInt32) (a b : UInt64) :
    (m.write64 p a).write64 p b = m.write64 p b := by
  simp only [Mem.write64, Mem.mk.injEq, true_and]
  funext j
  split_ifs <;> rfl

private theorem next (raw : UInt32) (i : Nat) :
    ptr raw i + 8 = ptr raw (i+1) := by
  unfold ptr
  rw [show raw.toNat + 32 + 8*(i+1) = raw.toNat + 32 + 8*i + 8 by omega, UInt32.ofNat_add _ 8]
  rfl

private theorem read_other {m : Mem} {p q : UInt32} {d : UInt64}
    (apart : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (m.write64 p d).read64 q = m.read64 q := by
  simp (disch := omega) only [Mem.read64, Mem.write64, ite_eq_right]

/-- Moving a digit down and moving it back up restores the higher
word, even when that higher slot was clobbered between the moves. -/
private theorem swap_back (m : Mem) (p : UInt32) (d : UInt64)
    (bound : p.toNat + 8 < UInt32.size) :
    transfer ((transfer m p false).write64 (p+8) d) p true = transfer m p false := by
  have eq : (p+8).toNat = p.toNat + 8 := by
    rw [UInt32.toNat_add]
    exact Nat.mod_eq_of_lt bound
  let t := transfer m p false
  have keep : t.read64 (p+8) = m.read64 (p+8) :=
    read_other (.inl (by omega))
  have read : (t.write64 (p+8) d).read64 p = t.read64 (p+8) := by
    rw [read_other (.inr (by omega)), keep]
    exact read64_write64_self _ _ _
  change (t.write64 (p+8) d).write64 (p+8) ((t.write64 (p+8) d).read64 p) = t
  rw [read, overwrite, write64_read64_self]

/-- Physical round trip of the two opposite copy loops. The last slot
can contain any word, including the zero written after the preload. -/
theorem restore_prefix (m : Mem) (raw : UInt32) (n : Nat) (d : UInt64)
    (room : raw.toNat + 32 + 8*n + 8 ≤ UInt32.size) :
    (unload raw n ((walk raw m n).write64 (ptr raw n) d)).write64
      (ptr raw 0) (m.read64 (ptr raw 0)) = m := by
  induction n generalizing d with
  | zero =>
    rw [walk, unload, overwrite, write64_read64_self]
  | succ i ih =>
    have pos : (ptr raw i).toNat = raw.toNat + 32 + 8*i :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    rw [walk, unload, ← next, swap_back _ _ _ (by omega)]
    exact ih ((walk raw m i).read64 (ptr raw i + 8)) (by omega)

end FirTalos.Binary.NatDivUnload
