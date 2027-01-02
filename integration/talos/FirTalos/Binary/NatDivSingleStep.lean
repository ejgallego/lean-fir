import FirTalos.Binary.NatDivSingleBit

/-! # Execution of a restoring division step with a single-word remainder -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivSingle

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan (index)
open FirTalos.Binary.NatDivOutput (limbs fill)
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.NatDivEuclid
open FirTalos.Linking
open FirTalos.Binary.LinkerNatArith (NaturalRep)

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {st next : Store Unit} {m : Mem}
  {a b : Word32} {x y i j k z : Nat} {div : Bool} {out : UInt32}
  {Q : Assertion Unit} {rest : Program} {start g : Nat} {host : Store Host} {t : MemoryState}

def locals (a b : Word32) (x y : Nat) (ix part bit limb word : Value)
    (rem cur tmp aux : UInt64) (tail : List Value) : Locals :=
  ⟨[index a.value,index b.value],index (limbs x) :: index (limbs y) :: ix :: .i32 2 ::
    part :: bit :: limb :: .i32 0 :: .i32 0 :: word :: .i32 0 :: .i32 0 :: .i32 0 ::
    .i32 0 :: .i64 (UInt64.ofNat y) :: .i64 rem :: .i64 cur :: .i64 tmp :: .i64 aux :: tail, []⟩

def bitLoc (div : Bool) (a b : Word32) (x y i j : Nat) (ix : Value) (tmp : UInt64)
    (tail : List Value) :=
  locals a b x y ix (.i32 0) (index j) (index i) (.i32 0) (r x y (64*i+j)) (w x (64*i))
    tmp (d div x y (64*i) j) tail

def recordCode : Program :=
  [.localGet 20,.constI64 1,.localGet 7,.extendUI32,.shlI64,.orI64,.localSet 20]

def subtractCode (div : Bool) : Program :=
  [.localGet 17,.localGet 16,.subI64,.localSet 17] ++ (if div then recordCode else [])

def bitStep (div : Bool) : Program :=
  [.localGet 7,.const 1,.sub,.localSet 7,.localGet 17,.constI64 63,.shrUI64,.localSet 19,
   .localGet 17,.constI64 1,.shlI64,.localGet 18,.localGet 7,.extendUI32,.shrUI64,
   .constI64 1,.andI64,.orI64,.localSet 17,.localGet 19,.constI64 0,.neI64,
   .localGet 17,.localGet 16,.geUI64,.or,.iff 0 0 (subtractCode div) [],.br 0]

variable {ix : Value} {tmp : UInt64} {tail : List Value}

theorem bit_step (pos : 0 < y) (small : y < 2^64) (lt : j < 64)
    (post : Q (.Break 0 st (bitLoc div a b x y i j ix (carry x y (64*i) j) tail))) :
    wp n (bitStep div) Q st (bitLoc div a b x y i (j+1) ix tmp tail) {} := by
  have sub : UInt32.ofNat (j+1) - 1 = UInt32.ofNat j := by
    rw [UInt32.ofNat_add]; exact UInt32.add_sub_cancel _ _
  simp (disch := omega) only [bitStep,bitLoc,locals,index,wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,
    wp_sub_cons,sub,wp_constI64_cons,wp_shrUI64_cons,wp_shlI64_cons,wp_extendUI32_cons,
    wp_andI64_cons,wp_orI64_cons,wp_neI64_cons,wp_geUI64_cons,wp_or_cons,
    show (63:UInt64) % 64 = 63 from rfl,show (1:UInt64) % 64 = 1 from rfl]
  apply wp_iff_cons rfl
  rw [← amount,← readBit,← shifted,← carry,← flag]
  simp only [flag_iff pos small lt]
  split
  next yes =>
    obtain ⟨red,one⟩ := reduce pos small lt yes
    cases div <;>
      simp (disch := omega) only [subtractCode,recordCode,Bool.false_eq_true,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,
        wp_subI64_cons,red,wp_constI64_cons,wp_extendUI32_cons,wp_shlI64_cons,
        wp_orI64_cons,wp_nil,List.take_zero,List.drop_zero,wp_br_cons]
    · exact post
    · rw [← amount,record_eq lt one]
      exact post
  next no =>
    obtain ⟨eq,zero⟩ := keep pos small lt no
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append,wp_br_cons,eq,stay lt zero]
    exact post

def bitBody (div : Bool) : Program :=
  [.localGet 7,.eqz,.iff 0 0 [.br 2] []] ++ bitStep div

def bits (div : Bool) : Program :=
  [.constI64 0,.localSet 20,.const 64,.localSet 7,.block 0 0 [.loop 0 0 (bitBody div)]]

theorem bit_loop (pos : 0 < y) (small : y < 2^64)
    (post : ∀ t, wp n rest Q st (bitLoc div a b x y i 0 ix t tail) {}) :
    wp n (.block 0 0 [.loop 0 0 (bitBody div)] :: rest) Q st
      (bitLoc div a b x y i 64 ix tmp tail) {} := by
  let inv : AssertionF Unit := fun cur ls => ∃ j tmp, j ≤ 64 ∧ cur = st ∧
    ls = bitLoc div a b x y i j ix tmp tail
  let fuel := fun (_ : Store Unit) (ls : Locals) =>
    match ls.locals[5]? with | some (.i32 w) => w.toNat | _ => 0
  apply wp_block_cons
  apply wp_loop_cons inv fuel ⟨64,tmp,Nat.le_refl _,rfl,rfl⟩
  rintro _ _ ⟨j,t,le,rfl,rfl⟩
  simp (disch := omega) only [bitBody,bitLoc,locals,index,List.cons_append,List.nil_append,
    wp_localGet_cons,Locals.get,List.length_cons,ite_eq_left,List.getElem?_cons_succ,wp_eqz_cons]
  apply wp_iff_cons rfl
  cases j with
  | zero =>
    rw [ite_eq_left (by rfl : UInt32.ofNat 0 = 0),ite_eq_left (by decide : (1:UInt32) ≠ 0),
      wp_br_cons]
    exact post t
  | succ j =>
    have nz : UInt32.ofNat (j+1) ≠ 0 := by
      rw [ne_eq,← UInt32.toNat_inj,UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
      exact Nat.succ_ne_zero _
    rw [ite_eq_right nz,ite_eq_right (not_not.mpr rfl)]
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append]
    apply bit_step (div := div) (x := x) (y := y) (a := a) (b := b) (i := i)
      (ix := ix) (tmp := t) (tail := tail) pos small le
    refine ⟨⟨j,_,by omega,rfl,rfl⟩,?_⟩
    change (UInt32.ofNat j).toNat < (UInt32.ofNat (j+1)).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega),
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
    omega

theorem bits_wp {v : Value} {aux : UInt64} (pos : 0 < y) (small : y < 2^64)
    (post : ∀ t, wp n rest Q st (locals a b x y ix (.i32 0) (.i32 0) (index i) (.i32 0)
      (r x y (64*i)) (w x (64*i)) t (if div then w (x/y) (64*i) else 0) tail) {}) :
    wp n (bits div ++ rest) Q st (locals a b x y ix (.i32 0) v (index i) (.i32 0)
      (r x y (64*(i+1))) (w x (64*i)) tmp aux tail) {} := by
  have K := bit_loop (div := div) (ix := ix) (tmp := tmp) (tail := tail) (a := a) (b := b)
    (x := x) (i := i) (n := n) (Q := Q) (st := st) (rest := rest) pos small (by
      intro t
      simp only [bitLoc,d,partial_end,Nat.add_zero]
      exact post t)
  simp (disch := omega) only [bits,locals,List.cons_append, List.nil_append, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,
    wp_constI64_cons,Nat.mul_succ]
  simp only [bitLoc,d,partial_start,show UInt64.ofNat 0 = 0 from rfl,ite_self] at K
  exact K

end FirTalos.Binary.NatDivSingle
