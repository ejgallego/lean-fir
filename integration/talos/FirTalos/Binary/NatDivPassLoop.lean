import FirTalos.Binary.NatDivCollect

/-! # A single loop invariant for the three short-quotient passes -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivShort

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan (index)
open FirTalos.Binary.NatDivOutput (limbs fill)
open FirTalos.Binary.NatDivHalf (part addr write)
open FirTalos.Binary.NatDivPrefix
open Fir.Wasm.Concrete.NatQuotientDigits
open FirTalos.Binary.NatDivTransfer (worker)


variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {st : Store Unit} {m : Mem}
  {a b : Word32} {x y i j k q : Nat} {s : Saved} {tmp cnt : Value} {out : UInt32}
  {Q : Assertion Unit} {rest : Program}

variable {p : Mode}

def count (p : Mode) (cnt : Value) (x y q i : Nat) :=
  match p with
  | .measure => used x y q i
  | _ => cnt

def storeAt (p : Mode) (st : Store Unit) (out : UInt32) (z i : Nat) :=
  match p with
  | .write => {st with mem := write st.mem out z i}
  | _ => st

structure Valid (p : Mode) (st : Store Unit) (a b : Word32) (x y q k : Nat) (s : Saved)
    (out : UInt32) : Prop where
  size : k < UInt32.size
  small : q < base
  left : ∀ i < k, Read (storeAt p st out (x-q*y) i).mem a x i
  right : ∀ i < k, Read (storeAt p st out (x-q*y) i).mem b y i
  writes : p = .write → q*y ≤ x ∧ s.dest = .i32 out ∧
    out.toNat+32+4*k ≤ UInt32.size ∧ out.toNat+32+4*k ≤ st.mem.pages*65536

theorem pages_write (m : Mem) (out : UInt32) (z i : Nat) :
    (write m out z i).pages = m.pages := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

def state (p : Mode) (s : Saved) (a b : Word32) (x y q k i : Nat) (cnt tmp : Value) :=
  loc s a b x y q k i (count p cnt x y q i) (borrow x y q i) tmp

theorem step_wp (v : Valid p st a b x y q k s out) (lt : i < k)
    (post : let next := storeAt p st out (x-q*y) (i+1)
            let ls := state p s a b x y q k (i+1) cnt (temp x y q i)
            if i+1 < k then Q (.Break 0 next ls) else Q (.Fallthrough next ls)) :
    wp n (step p) Q (storeAt p st out (x-q*y) i) (state p s a b x y q k i cnt tmp) {} := by
  apply multiply_wp (v.left i lt) (v.right i lt) v.small
  cases p with
  | compare => exact advance_wp lt v.size post
  | measure =>
    apply measure_wp v.small (Nat.lt_trans lt v.size)
    exact advance_wp lt v.size post
  | write =>
    obtain ⟨ok,dest,sz,room⟩ := v.writes rfl
    apply write_wp v.small ok dest (by omega)
    · simp only [storeAt,pages_write]; omega
    · exact advance_wp lt v.size post

theorem loop_wp (v : Valid p st a b x y q k s out) (pos : 0 < k)
    (post : wp n rest Q (storeAt p st out (x-q*y) k)
      (state p s a b x y q k k cnt (temp x y q (k-1))) {}) :
    wp n (.loop 0 0 (step p) :: rest) Q st (state p s a b x y q k 0 cnt tmp) {} := by
  let inv : AssertionF Unit := fun cur ls => ∃ j t, j < k ∧
    cur = storeAt p st out (x-q*y) j ∧ ls = state p s a b x y q k j cnt t
  let fuel := fun (_ : Store Unit) (ls : Locals) =>
    match ls.locals[2]? with | some (.i32 w) => k - w.toNat | _ => 0
  apply wp_loop_cons inv fuel ⟨0,tmp,pos,by cases p <;> rfl,rfl⟩
  rintro _ _ ⟨j,t,lt,rfl,rfl⟩
  apply step_wp v lt
  dsimp only
  split
  next more =>
    refine ⟨⟨j+1,_,more,rfl,rfl⟩,?_⟩
    change k - (UInt32.ofNat (j+1)).toNat < k - (UInt32.ofNat j).toNat
    have := v.size
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  next done =>
    rw [show j+1 = k by omega,show j = k-1 by omega]
    exact post

def initial (s : Saved) (a b : Word32) (x y q k : Nat) (ix cnt c tmp : Value) :=
  {loc s a b x y q k 0 cnt c tmp with locals := index (limbs x) :: index (limbs y) :: ix ::
        (loc s a b x y q k 0 cnt c tmp).locals.drop 3}

theorem pass_wp {ix c : Value} (v : Valid p st a b x y q k s out) (pos : 0 < k)
    (post : wp n rest Q (storeAt p st out (x-q*y) k)
      (state p s a b x y q k k cnt (temp x y q (k-1))) {}) :
    wp n (runPass p ++ rest) Q st
      (initial s a b x y q k ix cnt c tmp) {} := by
  have restWP := loop_wp (tmp := tmp) v pos post
  have bz : borrow x y q 0 = .i64 0 := by simp [borrow,pass,passAux]
  have uz : used x y q 0 = .i32 0 := by simp [used,pass,passAux,index]
  cases p <;> simp only [state,count,bz,uz] at restWP <;>
    simp (disch := omega) only [runPass,clear,initial,loc,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,wp_localSet_cons,Locals.set?, List.length_cons,
      List.length_nil,ite_eq_left,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,
      ↓reduceIte,List.set_cons_succ,List.set_cons_zero,wp_const_cons,wp_constI64_cons] <;> exact restWP

end FirTalos.Binary.NatDivShort
