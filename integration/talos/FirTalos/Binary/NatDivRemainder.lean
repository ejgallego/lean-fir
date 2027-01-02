import FirTalos.Binary.NatDivRetry

/-! # The short quotient and the one-limb remainder return in registers -/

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

open FirTalos.Linking
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open Fir.Wasm.Concrete.NatShortDivision

variable {start g : Nat} {host : Store Host} {t : MemoryState} {ix c : Value}

def smallCode (make : Nat) : Program :=
  [.localGet 0,.load64 32,.localGet 1,.load64 32,.localGet 16,.mulI64,.subI64,.localSet 20] ++
    return64 20 make

def largeCode (big : Nat) : Program :=
  [.const ObjectKind.natural.code,.const bigNaturalMarker,.const 0,.localGet 9,.call big,
    .localSet 13,.localGet 9,.const 1,.shl,.localSet 11] ++ runPass .write ++ [.localGet 13] ++ retype

def remainderCode (make big : Nat) : Program :=
  [.localGet 9,.const 2,.ltU,.iff 0 0 (smallCode make) []] ++ largeCode big

theorem quotient_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor) (small : x/y < base)
    (post : Outcome H.toAllocators host st a b x y (x/y) Q) :
    wp n (return64 16 H.make) Q st (finish true s a b x y (x/y) cnt) {} := by
  refine return64_wp (rest := []) (d := UInt64.ofNat (x/y)) H sv floor rfl rfl ?_ post
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans small (by decide))

private theorem first (op : Operand m a x) :
    (¬ ((UInt32.ofNat a.value).toNat + (32:UInt32).toNat + 8 > m.pages*65536)) ∧
    m.read64 (UInt32.ofNat a.value + 32) = UInt64.ofNat x := by
  have pos : 0 < limbs x := by rw [limbs,limb_count]; omega
  constructor
  · have := op.room
    rw [UInt32.toNat_ofNat_of_lt' a.isLt]
    change ¬ (_ + 32 + 8 > _); omega
  · have h := op.words 0 pos
    simp only [Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.div_one,UInt32.ofNat_add] at h
    exact h

theorem small_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor)
    (L : Operand st.mem a x) (R : Operand st.mem b y)
    {aux : Value} {tail : List Value} (hTail : s.tail = aux :: tail)
    (small : x%y < UInt64.size) (post : Outcome H.toAllocators host st a b x y (x%y) Q) :
    wp n (smallCode H.make) Q st (initial s a b x y (x/y) k ix cnt c tmp) {} := by
  have eq : UInt64.ofNat x - UInt64.ofNat y * UInt64.ofNat (x/y) = UInt64.ofNat (x%y) := by
    rw [← UInt64.ofNat_mul,Nat.mul_comm y,← UInt64.ofNat_sub (Nat.div_mul_le_self x y),
      Nat.mul_comm (x/y),← Nat.mod_eq_sub_mul_div]
  obtain ⟨hl,el⟩ := first L
  obtain ⟨hr,er⟩ := first R
  simp (disch := omega) only [smallCode,hTail,initial,loc,index,List.drop_succ_cons,List.drop_zero,
    List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,wp_load64_cons,hl,el,hr,er,wp_mulI64_cons,wp_subI64_cons,eq]
  refine return64_wp (rest := []) (i := 20) (d := UInt64.ofNat (x%y)) H sv floor ?_ ?_ ?_ post
  · simp [Locals.get]; omega
  · rfl
  exact UInt64.toNat_ofNat_of_lt' small

theorem large_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (large : 2^64 ≤ y) (le : y ≤ x) (small : x/y < base)
    (big : 2^31 ≤ x%y) (post : Outcome H.toAllocators host st a b x y (x%y) Q) :
    wp n (largeCode H.big ++ rest) Q st
      (initial s a b x y (x/y) k ix (index (limbs (x%y))) c tmp) {} := by
  have cap := Nat.lt_of_le_of_lt (count_mono (Nat.mod_le x y)) (count_lt mem left)
  have shift : UInt32.ofNat (limbs (x%y)) <<< ((1 : UInt32) % 32) =
      UInt32.ofNat (2*limbs (x%y)) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (limbs (x%y) % 2^32 * 2^1 % 2^32) = (2*limbs (x%y)) % 2^32
    omega
  simp (disch := omega) only [largeCode,initial,loc,index,List.drop_succ_cons,List.drop_zero,
    List.cons_append,List.nil_append,List.append_assoc,wp_localGet_cons,Locals.get,List.length_cons,
    List.length_nil,ite_eq_left,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,
    List.getElem?_cons_succ,List.getElem?_cons_zero,wp_const_cons]
  refine buffer_wp H.toAllocators sv floor mem left right big (Nat.mod_le x y) ?_ post ?_
  · rfl
  intro next out buf keepL keepR done
  simp (disch := omega) only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons, wp_shl_cons, shift]
  apply write_pass (s := {s with dest := .i32 out}) (ix := ix) (c := c) (tmp := tmp)
    (cnt := index (limbs (x%y))) buf keepL keepR rfl large le small
  simp (disch := omega) only [state,loc,wp_localGet_cons,Locals.get,
    List.length_cons,List.length_nil,ite_eq_left,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,
    ↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero]
  refine retype_wp (v := out) ?_ done
  rfl

end FirTalos.Binary.NatDivShort
