import FirTalos.Binary.NatDivSinglePlan

/-! # The 64-bit path deposits only significant quotient limbs -/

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

open FirTalos.Binary.NatDivHalf (part addr write)
open FirTalos.Binary.NatDivPreload (ptr addr_eq)
open FirTalos.Binary.NatDivUpdate (digit)
open FirTalos.Binary.NatDivMulti (last top)
open FirTalos.Binary.NatDivOutput (result)
open FirTalos.Binary.NatDivGeneric (beginLoop extra)
open private load_ok from FirTalos.Binary.NatDivRead
open private naturalRep_heap_lowBit_and_large from FirTalos.Binary.LinkerNatAddSubAlloc

variable {ix : Value} {tmp cur aux : UInt64} {tail : List Value} {make : Nat}

variable {wide : Bool}

variable {P : Assertion Unit} {v : Value}

def put64 : Program :=
  [.localGet 8,.localGet 22,.ltU,.iff 0 0
    [.localGet 22,.const 1,.eq,.iff 0 0 [.localGet 20,.localSet 23]
      (address 21 8 3 ++ [.localGet 20,.store64 0])] []]

def loc64 (div : Bool) (out : UInt32) (a b : Word32) (x y i : Nat)
    (ix v : Value) (cur tmp aux : UInt64) :=
  locals a b x y ix (.i32 0) v (index i) (.i32 0) (r x y (64*i)) cur tmp aux
    (extraQ true div out (x/y) i)

theorem put64_wp (p : Plan true true n make st out a x y (i+1) P)
    (sz : limbs (x/y) < UInt32.size) (cap : i < UInt32.size)
    (post : ∀ s, Plan true true n make s out a x y i P →
      Q (.Break 0 s (loc64 true out a b x y i ix (.i32 0) cur tmp (w (x/y) (64*i))))) :
    wp n (put64 ++ [.br 0]) Q st (locals a b x y ix (.i32 0) (.i32 0) (index i) (.i32 0)
      (r x y (64*i)) cur tmp (w (x/y) (64*i)) (extraQ true true out (x/y) (i+1))) {} := by
  have cmp : UInt32.ofNat i < UInt32.ofNat (limbs (x/y)) ↔ i < limbs (x/y) := by
    rw [UInt32.lt_iff_toNat_lt,UInt32.toNat_ofNat_of_lt' cap,UInt32.toNat_ofNat_of_lt' sz]
  have pos := pos_limbs (x/y)
  have one : UInt32.ofNat (limbs (x/y)) = 1 ↔ limbs (x/y) = 1 := by
    rw [← UInt32.toNat_inj,UInt32.toNat_ofNat_of_lt' sz]; rfl
  simp only [put64,locals,extraQ,index,List.cons_append,List.nil_append,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero,wp_ltU_cons,cmp]
  apply wp_iff_cons rfl
  split
  next lt =>
    rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp only [wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero,wp_const_cons,wp_eq_cons,one]
    apply wp_iff_cons rfl
    split
    next eq =>
      rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
      simp only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.set_cons_succ, List.set_cons_zero,
        wp_nil,List.take_zero,List.drop_zero,List.nil_append,wp_br_cons]
      have h : w (x/y) (64*i) = hold true (x/y) i := by
        rw [show i = 0 by omega,hold,ite_eq_left eq,ite_eq_left rfl,digit_eq,digit,
          Nat.pow_zero,Nat.div_one]
      have k := post st (reg_step p eq)
      rw [h] at k ⊢
      exact k
    next ne =>
      rw [ite_eq_right (not_not.mpr rfl)]
      obtain ⟨buf,next⟩ := store64 p lt (by omega)
      have cap := buf.size
      have loc := addr_eq out i (by omega)
      have room := load_ok buf.size buf.room lt
      have zero (j : Nat) : hold true (x/y) j = 0 := by rw [hold,ite_eq_right ne]
      simp only [address,List.cons_append,List.nil_append,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero,wp_const_cons,
        wp_add_cons,wp_shl_cons,show UInt32.ofNat 3 = 3 from rfl,loc,wp_store64_cons,
        room,UInt32.add_zero,digit_eq,zero,wp_nil,List.take_zero,List.drop_zero,List.nil_append,wp_br_cons]
      have k := post _ next
      simp only [loc64,extraQ,↓reduceIte,zero,digit_eq] at k
      exact k
  next ge =>
    rw [ite_eq_right (not_not.mpr rfl)]
    have le : units true (x/y) ≤ i := Nat.le_of_not_gt ge
    have k := post st (skip p le)
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append,wp_br_cons,hold_zero _ _ _ (Nat.le.step le)]
    simp only [loc64,extraQ,↓reduceIte,hold_zero _ _ _ le] at k
    exact k

def step64 (div : Bool) : Program :=
  [.localGet 8,.const 1,.sub,.localSet 8] ++ load 0 8 18 ++ bits div ++
    (if div then put64 else []) ++ [.br 0]

theorem step64_wp (rep : NaturalRep t a x) (p : Plan true div n make st out a x y (i+1) P)
    (pos : 0 < y) (small : y < 2^64) (lt : i < limbs x) (cap : limbs x < UInt32.size)
    (post : ∀ s tmp, Plan true div n make s out a x y i P →
      Q (.Break 0 s (loc64 div out a b x y i ix (.i32 0) (w x (64*i)) tmp
        (if div then w (x/y) (64*i) else 0)))) :
    wp n (step64 div) Q st (loc64 div out a b x y (i+1) ix v cur tmp aux) {} := by
  have sub : UInt32.ofNat (i+1) - 1 = UInt32.ofNat i := by
    rw [UInt32.ofNat_add]; exact UInt32.add_sub_cancel _ _
  rw [step64,List.append_assoc,List.append_assoc,List.append_assoc]
  simp (disch := omega) only [loc64,locals,index,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,wp_sub_cons,sub]
  let init := locals a b x y ix (.i32 0) v (index i) (.i32 0) (r x y (64*(i+1)))
    (digit x i) tmp aux (extraQ true div out (x/y) (i+1))
  apply load_wp (ls' := init) rep p.read lt rfl rfl rfl rfl rfl
  unfold init
  rw [← digit_eq]
  apply bits_wp pos small
  intro t
  cases div
  · rw [ite_eq_right (by decide : ¬ false = true),List.nil_append,wp_br_cons]
    exact post st t (mod_step p)
  · rw [ite_eq_left rfl]
    exact put64_wp p (Nat.lt_of_le_of_lt (count_mono (Nat.div_le_self x y)) cap)
      (by omega) (fun s => post s t)

def loopTest (idx : Nat) : Program := [.localGet idx,.eqz,.iff 0 0 [.br 2] []]

theorem test_wp {ls : Locals} {idx : Nat} (empty : ls.values = [])
    (read : ls.get idx = some (index i)) (bound : i < UInt32.size)
    (post : if i = 0 then Q (.Break 1 st ls) else wp n rest Q st ls {}) :
    wp n (loopTest idx ++ rest) Q st ls {} := by
  have eq : UInt32.ofNat i = 0 ↔ i = 0 := by
    rw [← UInt32.toNat_inj,UInt32.toNat_ofNat_of_lt' bound]; rfl
  have back : {ls with values := []} = ls := by rw [← empty]
  simp only [loopTest,List.cons_append,List.nil_append,wp_localGet_cons,read,index,wp_eqz_cons,eq,empty]
  apply wp_iff_cons rfl
  split at post
  next done =>
    rw [ite_eq_left done,ite_eq_left (by decide : (1:UInt32) ≠ 0),wp_br_cons]
    change Q (.Break 1 st {ls with values := []})
    rwa [back]
  next more =>
    rw [ite_eq_right more,ite_eq_right (not_not.mpr rfl)]
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append,back]
    exact post

def run64 (div : Bool) (make : Nat) : Program :=
  [.localGet 2,.localSet 8,.block 0 0 [.loop 0 0 (loopTest 8 ++ step64 div)]] ++ endCode div make

theorem run64_wp (rep : NaturalRep t a x) (plan : Plan true div n make st out a x y (limbs x) Q)
    (pos : 0 < y) (small : y < 2^64) (cap : limbs x < UInt32.size) :
    wp n (run64 div make) Q st
      (locals a b x y ix (.i32 0) (.i32 0) (.i32 0) (.i32 0) 0 0 0 0
        (extraQ true div out (x/y) (limbs x))) {} := by
  let inv : AssertionF Unit := fun s ls => ∃ i v cur tmp aux, i ≤ limbs x ∧
    Plan true div n make s out a x y i Q ∧ ls = loc64 div out a b x y i ix v cur tmp aux
  let fuel := fun (_ : Store Unit) (ls : Locals) =>
    match ls.locals[6]? with | some (.i32 w) => w.toNat | _ => 0
  simp (disch := omega) only [run64,locals,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  apply wp_block_cons
  apply wp_loop_cons inv fuel ⟨limbs x,.i32 0,0,0,0,Nat.le_refl _,plan,by rw [loc64,initial64]; rfl⟩
  rintro s _ ⟨i,v,u,t',d,le,p,rfl⟩
  apply test_wp (i := i) rfl rfl (by omega)
  cases i with
  | zero =>
    rw [ite_eq_left rfl]
    simp only [List.take_zero,List.drop_zero,List.nil_append]
    exact end_wp (p := .i32 0) (v := v) (u := index 0) (t := .i32 0)
      (ix := ix) (cur := u) (tmp := t') (aux := d) p
      (Nat.lt_of_le_of_lt (count_mono (Nat.div_le_self x y)) cap)
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    apply step64_wp rep p pos small le cap
    intro next t' p'
    refine ⟨⟨i,.i32 0,_,t',_,by omega,p',rfl⟩,?_⟩
    change (UInt32.ofNat i).toNat < (UInt32.ofNat (i+1)).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega),UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

end FirTalos.Binary.NatDivSingle
