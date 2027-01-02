import FirTalos.Binary.NatDivPut64

/-! # Packing one quotient word and writing 32-bit result digits -/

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

variable {P : Assertion Unit}

def qpart (z i : Nat) := UInt64.ofNat (group z (32*i) 32)

theorem twice (i : Nat) : UInt32.ofNat i <<< ((1 : UInt32) % 32) = UInt32.ofNat (2*i) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (i % 2^32 * 2^1 % 2^32) = (2*i) % 2^32
  omega

theorem wrap (z i : Nat) : UInt32.ofNat ((qpart z i).toNat % 2^32) = part z i := by
  rw [qpart,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (group_lt _ _ _) (by decide)),← part_eq]
  apply UInt32.toNat_inj.mp
  change (takeHigh z (32*i) % 2^32 % 2^32) % 2^32 = takeHigh z (32*i) % 2^32
  omega

theorem join_high (one : limbs z = 1) :
    hold false z 2 ||| (qpart z 1 <<< ((32:UInt64) % 64)) = hold false z 1 := by
  simp [hold,one,qpart]

open private combine from FirTalos.Binary.NatDivScanLocals

theorem join_low (one : limbs z = 1) :
    hold false z 1 ||| qpart z 0 = hold false z 0 := by
  have fit := upper z
  rw [one,Nat.pow_one] at fit
  have high : hold false z 1 = UInt64.ofNat (group z 32 32) <<< 32 := by
    simp [hold,one]
  have low : qpart z 0 = UInt64.ofNat (z % 2^32) := by
    rw [qpart,group,takeHigh,Nat.mul_zero,Nat.pow_zero,Nat.div_one]
  rw [high,low,hold,ite_eq_left one,ite_eq_left rfl]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or,UInt64.toNat_shiftLeft,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (group_lt z 32 32) (by decide)),
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt z (by decide : 0 < 2^32)) (by decide)),
    UInt64.toNat_ofNat_of_lt' fit]
  have eq := combine z fit
  rw [Nat.shiftRight_eq_div_pow] at eq
  exact eq

def pack32 : Program :=
  [.localGet 6,.eqz,.iff 0 0 [.localGet 23,.localGet 19,.orI64,.localSet 23]
    [.localGet 23,.localGet 19,.constI64 32,.shlI64,.orI64,.localSet 23]]

def save32 : Program :=
  [.localGet 22,.const 1,.eq,.iff 0 0 pack32
    (address 21 6 2 ++ [.localGet 19,.wrapI64,.store32 0])]

def loc32 (div : Bool) (out : UInt32) (a b : Word32) (x y i : Nat) (ix v : Value) (cur tmp : UInt64) :=
  loop32 a b x y i ix v cur tmp (extraQ false div out (x/y) i)

theorem save32_wp {v : Value} (p : Plan false true n make st out a x y (i+1) P)
    (lt : i < 2*limbs (x/y)) (sz : limbs (x/y) < UInt32.size)
    (post : ∀ s, Plan false true n make s out a x y i P →
      Q (.Fallthrough s (loc32 true out a b x y i ix v cur (qpart (x/y) i)))) :
    wp n save32 Q st (loop32 a b x y i ix v cur (qpart (x/y) i)
      (extraQ false true out (x/y) (i+1))) {} := by
  have one : UInt32.ofNat (limbs (x/y)) = 1 ↔ limbs (x/y) = 1 := by
    rw [← UInt32.toNat_inj,UInt32.toNat_ofNat_of_lt' sz]; rfl
  simp only [save32,loop32,locals,extraQ,index,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero,wp_const_cons,wp_eq_cons,one]
  apply wp_iff_cons rfl
  split
  next eq =>
    rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp only [pack32,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero,wp_eqz_cons]
    apply wp_iff_cons rfl
    have k := post st (reg_step p eq)
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl
    · rw [ite_eq_left (by rfl : UInt32.ofNat 0 = 0),ite_eq_left (by decide : (1:UInt32) ≠ 0)]
      simp only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,wp_orI64_cons,
        join_low eq,wp_nil,List.take_zero,List.drop_zero,List.nil_append]
      exact k
    · rw [ite_eq_right (by decide : UInt32.ofNat 1 ≠ 0),ite_eq_right (not_not.mpr rfl)]
      simp only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,wp_constI64_cons,
        wp_shlI64_cons,wp_orI64_cons,join_high eq,wp_nil,List.take_zero,List.drop_zero,List.nil_append]
      exact k
  next ne =>
    rw [ite_eq_right (not_not.mpr rfl)]
    have pos := pos_limbs (x/y)
    obtain ⟨buf,next⟩ := store32 p lt (by omega)
    have cap := buf.size
    have room := buf.room
    have safe : ¬ ((addr out.toNat i).toNat + (0:UInt32).toNat + 4 > st.mem.pages*65536) := by
      unfold addr
      rw [UInt32.toNat_ofNat_of_lt' (by omega)]
      change ¬ (_ + 0 + 4 > _); omega
    have loc := NatDivShort.address_eq out i (by omega)
    have zero (j : Nat) : hold false (x/y) j = 0 := by rw [hold,ite_eq_right ne]
    simp only [address,List.cons_append,List.nil_append,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero,wp_const_cons,
      wp_add_cons,wp_shl_cons,show UInt32.ofNat 2 = 2 from rfl,loc,wp_store32_cons,
      safe,UInt32.add_zero,wp_wrapI64_cons,wrap,zero,wp_nil,List.take_zero,List.drop_zero]
    have k := post _ next
    simp only [loc32,extraQ,↓reduceIte,zero] at k
    exact k

def put32 : Program :=
  [.localGet 6,.localGet 22,.const 1,.shl,.ltU,.iff 0 0
    ([.localGet 18,.localGet 16,.divUI64,.localSet 19] ++ save32) []]

theorem put32_wp (p : Plan false true n make st out a x y (i+1) P)
    (pos : 0 < y) (small : y < 2^32) (sz : 2*limbs (x/y) < UInt32.size)
    (cap : i < UInt32.size)
    (post : ∀ s tmp, Plan false true n make s out a x y i P →
      Q (.Break 0 s (loc32 true out a b x y i ix (.i32 (part x i)) (cur32 x y (32*i)) tmp))) :
    wp n (put32 ++ [.br 0]) Q st (loop32 a b x y i ix (.i32 (part x i)) (cur32 x y (32*i)) tmp
      (extraQ false true out (x/y) (i+1))) {} := by
  have cmp : UInt32.ofNat i < UInt32.ofNat (2*limbs (x/y)) ↔ i < 2*limbs (x/y) := by
    rw [UInt32.lt_iff_toNat_lt,UInt32.toNat_ofNat_of_lt' cap,UInt32.toNat_ofNat_of_lt' sz]
  have nz : UInt64.ofNat y ≠ 0 := by
    rw [ne_eq,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    exact Nat.ne_of_gt pos
  simp only [put32,loop32,locals,extraQ,index,List.cons_append,List.nil_append,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero,
    wp_const_cons,wp_shl_cons,twice,wp_ltU_cons,cmp]
  apply wp_iff_cons rfl
  split
  next lt =>
    rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,wp_divUI64_cons,nz,div32 pos small]
    apply save32_wp (v := .i32 (part x i)) (cur := cur32 x y (32*i)) (ix := ix) (b := b)
      p lt (by omega)
    intro s h
    simp only [wp_br_cons,List.take_zero,List.drop_zero,List.nil_append]
    exact post s _ h
  next ge =>
    rw [ite_eq_right (not_not.mpr rfl)]
    have le : units false (x/y) ≤ i := Nat.le_of_not_gt ge
    have k := post st tmp (skip p le)
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append,wp_br_cons,hold_zero _ _ _ (Nat.le.step le)]
    simp only [loc32,extraQ,↓reduceIte,hold_zero _ _ _ le] at k
    exact k

def step32 (div : Bool) : Program :=
  [.localGet 6,.const 1,.sub,.localSet 6] ++ loadPart ++
    [.localGet 17,.constI64 32,.shlI64,.localGet 11,.extendUI32,.orI64,.localSet 18,
     .localGet 18,.localGet 16,.remUI64,.localSet 17] ++ (if div then put32 else []) ++ [.br 0]

theorem step32_wp {v : Value} (rep : NaturalRep t a x)
    (p : Plan false div n make st out a x y (i+1) P)
    (pos : 0 < y) (small : y < 2^32) (lt : i < 2*limbs x) (cap : 2*limbs x < UInt32.size)
    (post : ∀ s tmp, Plan false div n make s out a x y i P →
      Q (.Break 0 s (loc32 div out a b x y i ix (.i32 (part x i)) (cur32 x y (32*i)) tmp))) :
    wp n (step32 div) Q st (loc32 div out a b x y (i+1) ix v cur tmp) {} := by
  have sub : UInt32.ofNat (i+1) - 1 = UInt32.ofNat i := by
    rw [UInt32.ofNat_add]; exact UInt32.add_sub_cancel _ _
  have nz : UInt64.ofNat y ≠ 0 := by
    rw [ne_eq,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    exact Nat.ne_of_gt pos
  rw [step32,List.append_assoc,List.append_assoc,List.append_assoc]
  simp (disch := omega) only [loc32,loop32,locals,index,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,wp_sub_cons,sub]
  apply load_part_wp (v := v) (b := b) (cur := cur) (tmp := tmp) (ix := ix)
    (tail := extraQ false div out (x/y) (i+1)) rep p.read lt
  have eq : r x y (32*(i+1)) <<< ((32:UInt64) % 64) ||| UInt64.ofNat (part x i).toNat =
      cur32 x y (32*i) := by
    rw [Nat.mul_succ,← part_eq]
    rfl
  simp (disch := omega) only [locals,wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,wp_constI64_cons,
    wp_shlI64_cons,wp_extendUI32_cons,wp_orI64_cons,eq,wp_remUI64_cons,nz,rem32 pos small]
  cases div
  · rw [ite_eq_right (by decide : ¬ false = true),List.nil_append,wp_br_cons]
    exact post st tmp (mod_step p)
  · rw [ite_eq_left rfl]
    have le := count_mono (Nat.div_le_self x y)
    exact put32_wp p pos small (by omega) (by omega) post

def run32 (div : Bool) (make : Nat) : Program :=
  [.localGet 2,.const 1,.shl,.localSet 6,.block 0 0 [.loop 0 0 (loopTest 6 ++ step32 div)]] ++ endCode div make

theorem run32_wp (rep : NaturalRep t a x) (plan : Plan false div n make st out a x y (2*limbs x) Q)
    (pos : 0 < y) (small : y < 2^32) (cap : 2*limbs x < UInt32.size) :
    wp n (run32 div make) Q st
      (locals a b x y ix (.i32 0) (.i32 0) (.i32 0) (.i32 0) 0 0 0 0
        (extraQ false div out (x/y) (2*limbs x))) {} := by
  let inv : AssertionF Unit := fun s ls => ∃ i v cur tmp, i ≤ 2*limbs x ∧
    Plan false div n make s out a x y i Q ∧ ls = loc32 div out a b x y i ix v cur tmp
  let fuel := fun (_ : Store Unit) (ls : Locals) =>
    match ls.locals[4]? with | some (.i32 w) => w.toNat | _ => 0
  simp (disch := omega) only [run32,locals,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,wp_const_cons,wp_shl_cons,index,twice]
  apply wp_block_cons
  apply wp_loop_cons inv fuel ⟨2*limbs x,.i32 0,0,0,Nat.le_refl _,plan,by rw [loc32,loop32,initial32]; rfl⟩
  rintro s _ ⟨i,v,u,t',le,p,rfl⟩
  apply test_wp (i := i) rfl rfl (by omega)
  cases i with
  | zero =>
    rw [ite_eq_left rfl]
    simp only [List.take_zero,List.drop_zero,List.nil_append]
    exact end_wp (p := index 0) (v := .i32 0) (u := .i32 0) (t := v)
      (ix := ix) (cur := u) (tmp := t') (aux := 0) p
      (Nat.lt_of_le_of_lt (count_mono (Nat.div_le_self x y)) (by omega : limbs x < UInt32.size))
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    apply step32_wp rep p pos small le cap
    intro next t' p'
    refine ⟨⟨i,_,_,t',by omega,p',rfl⟩,?_⟩
    change (UInt32.ofNat i).toNat < (UInt32.ofNat (i+1)).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega),UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

end FirTalos.Binary.NatDivSingle
