import FirTalos.Binary.NatDivChoose

/-! # Exact allocation before the descending quotient loop -/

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

theorem reserve_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (pos : 0 < y) (le : y < x) (small : y < 2^64)
    (post : Outcome H.toAllocators host st a b x y (x/y) Q) :
    wp n (reserve H.big ++ choose true H.make) Q st (startLoc true 0 a b x y ix tmp) {} := by
  have bound := count_lt mem left
  have cap : 2*limbs x < UInt32.size := by unfold UInt32.size; omega
  have sz := count_mono (Nat.div_le_self x y)
  have cmp : UInt32.ofNat (limbs (x/y)) > 1 ↔ 1 < limbs (x/y) := by
    rw [gt_iff_lt,UInt32.lt_iff_toNat_lt,UInt32.toNat_ofNat_of_lt' (by omega)]; rfl
  simp only [reserve,startLoc,locals,qinit,index,List.cons_append,List.nil_append,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero,
    wp_const_cons,wp_gtU_cons,cmp]
  apply wp_iff_cons rfl
  split
  next big =>
    rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    have low := (naturalLimbs_pow_bounds (x/y) (Nat.div_pos le.le pos)).1
    have fit : 2^31 ≤ x/y :=
      Nat.le_trans (by decide : 2^31 ≤ UInt64.size)
        ((Nat.le_self_pow (by change limbs (x/y)-1 ≠ 0; omega) _).trans low)
    simp only [allocate,wp_const_cons,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero]
    refine buffer_wp H.toAllocators sv floor mem left right fit (Nat.div_le_self x y) ?_ ?_ ?_
    · rfl
    · exact post.weaken (fun _ _ h => h) (fun _ _ h => h)
    intro next out buf keep _ ret
    simp only [wp_localSet_cons,Locals.set?,List.length_cons,List.length_nil,Nat.reduceAdd,
      Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.set_cons_succ,List.set_cons_zero,
      wp_nil,List.take_zero,List.drop_zero,List.nil_append,wp_constI64_cons]
    exact with_buffer (b := b) (ix := ix) (tmp := tmp) left cap pos small big buf keep ret
  next no =>
    rw [ite_eq_right (not_not.mpr rfl)]
    simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append,wp_constI64_cons,wp_localSet_cons,
      Locals.set?,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,
      ↓reduceIte,List.set_cons_succ,List.set_cons_zero]
    exact no_buffer (div := true) (b := b) (ix := ix) (tmp := tmp) H sv floor mem left pos small
      (fun h => no h.2) post

theorem setup_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (pos : 0 < y) (le : y < x) (small : y < 2^64)
    (post : Outcome H.toAllocators host st a b x y (x/y) Q) :
    wp n (setup H.big ++ choose true H.make) Q st
      (locals a b x y (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) 0 0 0 0 (extra true)) {} := by
  have px := pos_limbs x
  have sub : UInt32.ofNat (limbs x) - 1 = UInt32.ofNat (last x) := (UInt32.ofNat_sub px).symm
  have lt : last x < limbs x := by unfold last; omega
  have test := top_test pos le.le small
  have k := reserve_wp (ix := index (last x)) (tmp := top x) H sv floor mem left right
    pos le small post
  let init := locals a b x y (index (last x)) (.i32 0) (.i32 0) (.i32 0) (.i32 0)
    (top x) 0 0 0 (extra true)
  rw [setup,List.append_assoc,List.append_assoc,List.append_assoc]
  simp (disch := omega) only [locals,index,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,wp_sub_cons,sub]
  apply load_wp (ls' := init) left (operand mem left) lt rfl rfl rfl rfl rfl
  simp (disch := omega) only [init,locals,index,countQ,List.cons_append,List.nil_append,
    wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    ite_eq_left,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
    List.getElem?_cons_zero,wp_ltUI64_cons]
  apply wp_iff_cons rfl
  unfold startLoc locals qinit at k
  split
  next yes =>
    rw [ite_eq_left yes] at test
    rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp (disch := omega) only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero,
    List.set_cons_succ, wp_const_cons,
      wp_sub_cons,sub,wp_nil,List.take_zero,List.drop_zero,List.nil_append]
    rw [← test] at k
    exact k
  next no =>
    rw [ite_eq_right no] at test
    rw [ite_eq_right (not_not.mpr rfl)]
    simp (disch := omega) only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero,
    List.set_cons_succ,
      wp_nil,List.take_zero,List.drop_zero,List.nil_append]
    rw [← test] at k
    exact k

theorem body_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (pos : 0 < y) (le : y < x) (small : y < 2^64)
    (post : Outcome H.toAllocators host st a b x y (result div x y) Q) :
    wp n (body div H.make H.big) Q st (beginLoop div a b x y) {} := by
  rw [body,List.append_assoc,List.append_assoc]
  simp only [beginLoop,counted,index,List.cons_append,List.nil_append,wp_localGet_cons,Locals.get,
    List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,↓reduceIte,
    List.getElem?_cons_succ,List.getElem?_cons_zero,wp_const_cons,wp_eq_cons,tag_three right]
  apply wp_iff_cons rfl
  split
  next one =>
    rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    subst y
    cases div
    · change Outcome H.toAllocators host st a b x 1 (x%1) Q at post
      rw [Nat.mod_one,Outcome,ite_eq_left (by decide : 0 < 2^31)] at post
      simp only [copyOne,Bool.false_eq_true,↓reduceIte,wp_const_cons,wp_ret_cons]
      exact post
    · change Outcome H.toAllocators host st a b x 1 (x/1) Q at post
      rw [Nat.div_one] at post
      let f := {NatDivGeneric.fields true 2 with rhs := index (limbs 1)}
      refine NatDivFresh.copy_wp (rest := []) (ix := .i32 0) (v := .i32 0) (f := f)
        H.toAllocators sv floor mem left right ?_
      exact post.weaken (fun _ _ h => h) (fun _ _ h => h)
  next ne =>
    rw [ite_eq_right (not_not.mpr rfl)]
    simp (disch := omega) only [wp_nil,List.take_zero,List.drop_zero,List.nil_append,
      wp_const_cons,wp_localSet_cons,Locals.set?,List.length_cons,List.length_nil,ite_eq_left,
      Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.set_cons_succ,List.set_cons_zero]
    let init := locals a b x y (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) 0 0 0 0 (extra div)
    have val : digit y 0 = UInt64.ofNat y := by rw [digit,Nat.pow_zero,Nat.div_one]
    apply load_wp (ls' := init) right (operand mem right) (pos_limbs y) rfl rfl rfl
      (by rw [val]; rfl) rfl
    cases div
    · exact no_buffer (div := false) (ix := .i32 0) (tmp := 0) H sv floor mem left pos small
        (by simp) post
    · exact setup_wp H sv floor mem left right pos le small post

end FirTalos.Binary.NatDivSingle
