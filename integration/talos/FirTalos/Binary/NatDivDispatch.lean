import FirTalos.Binary.NatDivGeneric

/-! # Operand validation, zero-divisor semantics and dispatch by magnitude -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivGeneric
open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Linking FirTalos.Linking.NatDecision FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open private divSingleLimbBody divMultiLimbBody from Fir.Wasm.Emit.ResidentNatArithmetic
open private naturalRep_heap_lowBit_and_large from FirTalos.Binary.LinkerNatAddSubAlloc

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {g start : Nat} {q : Bool}
  {host : Store Host} {st : Store Unit} {t : MemoryState} {a b : Word32} {x y : Nat}
  {Q : Assertion Unit} {rest : Program}

def extra (q : Bool) : List Value := if q then [.i32 0, .i32 0, .i64 0] else []

def fields (q : Bool) (cmp : UInt32) : NatDivFresh.Saved :=
  ⟨.i32 0, .i32 cmp, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
    .i32 0 :: .i32 0 :: .i64 0 :: .i64 0 :: .i64 0 :: .i64 0 :: .i64 0 :: extra q⟩

def ready (q : Bool) (a b : Word32) (x : Nat) (cmp : UInt32) : Locals :=
  NatDivFresh.loc a b x (fields q cmp) (.i32 0) (.i32 0)

def entry (q : Bool) (a b : Word32) : Locals :=
  ⟨[index a.value,index b.value],
    .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 ::
    .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 :: .i32 0 ::
    .i64 0 :: .i64 0 :: .i64 0 :: .i64 0 :: .i64 0 :: extra q, []⟩

def saved (q : Bool) : Keep := ⟨.i32 0,.i32 0,.i32 0,.i32 0,extra q,[]⟩

def work : Vars :=
  ⟨⟨.i32 0, .i32 2, .i64 0, ⟨.i32 0,.i64 0,.i64 0,.i64 0⟩⟩, .i32 0,.i32 0,.i32 0,0⟩

def beginLoop (q : Bool) (a b : Word32) (x y : Nat) : Locals :=
  counted a b x y (saved q) work (.i32 0) (.i32 0) (.i32 0) (.i64 0)

theorem word (rep : NaturalRep t a x) : NatWordRel t (UInt32.ofNat a.value) x := by
  cases rep with
  | immediate fits eq => rw [eq]; exact .immediate x fits
  | heap hdr adm => exact .heap a x hdr adm

theorem zero_iff (rep : NaturalRep t a x) : UInt32.ofNat a.value = 1 ↔ x = 0 := by
  cases rep with
  | immediate fits eq =>
    rw [eq, ← UInt32.toNat_inj, Word32.encodeImmediate_uint32_toNat]
    change x*2+1 = 1 ↔ _
    omega
  | heap hdr adm =>
    have := adm.addressBase
    have big : maxImmediatePayload < x := adm.heapBacked
    unfold maxImmediatePayload at big
    unfold heapBase at this
    rw [← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' a.isLt]
    change a.value = 1 ↔ _
    omega

def dispatch (q : Bool) (nc big : Nat) : Program :=
  [.localGet 5, .const 1, .eq, .iff 0 0 (if q then [.const 1, .ret] else NatDivFresh.copy big) [],
   .localGet 5, .eqz, .iff 0 0 [.const (if q then 3 else 1), .ret] [],
   .localGet 1, .call nc, .localSet 3, .localGet 3, .const 1, .eq]

def compareCode (H : Core sm n g) (q : Bool) : Program :=
  [.localGet 0, .const 0, .localGet 1, .const 0, .call H.read.compareIdx, .localSet 5] ++
    dispatch q H.read.naturalCountIdx H.big

def maybeZero (H : Core sm n g) (q : Bool) : Program :=
  (if q then [] else [.localGet 1, .const 1, .eq, .iff 0 0 (NatDivFresh.copy H.big) []]) ++
    compareCode H q

theorem init_wp (H : Core sm n g) (mem : ResidentMemoryRel t st.mem)
    (left : NaturalRep t a x) (right : NaturalRep t b y)
    (post : wp n (maybeZero H q ++ rest) Q st (ready q a b x 0) {}) :
    wp n (pre H q ++ rest) Q st (entry q a b) {} := by
  have eq : pre H q = [.localGet 0, .call H.read.validateNaturalIdx,
      .localGet 1, .call H.read.validateNaturalIdx, .localGet 0, .call H.read.naturalCountIdx,
      .localSet 2] ++ maybeZero H q := by cases q <;> rfl
  rw [eq, List.append_assoc]
  simp only [entry, index, List.cons_append, List.nil_append, wp_localGet_cons, Locals.get,
    List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,↓reduceIte,List.getElem?_cons_zero]
  apply wp_call_tw (terminatesWith_validateNatural H.read mem (word left))
  rintro _ _ ⟨rfl,rfl⟩
  simp only [wp_localGet_cons, Locals.get, List.length_cons,List.length_nil,Nat.reduceAdd,
    Nat.reduceLT,↓reduceIte,List.getElem?_cons_zero,List.getElem?_cons_succ]
  apply wp_call_tw (terminatesWith_validateNatural H.read mem (word right))
  rintro _ _ ⟨rfl,rfl⟩
  simp only [wp_localGet_cons, Locals.get, List.length_cons,List.length_nil,Nat.reduceAdd,
    Nat.reduceLT,↓reduceIte,List.getElem?_cons_zero]
  apply wp_call_tw (terminatesWith_naturalCount H.read.toCompareCoreInstalled mem (word left))
  rintro _ _ ⟨rfl,rfl⟩
  simp (disch := omega) only [wp_localSet_cons,Locals.set?, List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.set_cons_zero,ite_eq_left]
  exact post

theorem compare_wp (H : Core sm n g) (mem : ResidentMemoryRel t st.mem)
    (left : NaturalRep t a x) (right : NaturalRep t b y)
    (post : wp n (dispatch q H.read.naturalCountIdx H.big ++ rest) Q st
      (ready q a b x (cmpCode x y)) {}) :
    wp n (compareCode H q ++ rest) Q st (ready q a b x 0) {} := by
  simp only [compareCode, ready, NatDivFresh.loc, index, List.cons_append, List.nil_append,
    wp_localGet_cons, wp_const_cons, Locals.get, List.length_cons,List.length_nil,Nat.reduceAdd,
    Nat.reduceLT,↓reduceIte,List.getElem?_cons_zero,List.getElem?_cons_succ]
  apply wp_call_tw (terminatesWith_compare H.read.toCompareCoreInstalled mem
    (.ofNat (word left)) (.ofNat (word right)))
  rintro _ _ ⟨rfl,rfl⟩
  simp (disch := omega) only [wp_localSet_cons,Locals.set?, List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.set_cons_succ,List.set_cons_zero,ite_eq_left]
  exact post

theorem zero_wp (H : Core sm n g) (sv : StoreView start g host st)
    (base : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (pos : q = true → 0 < y)
    (k : Outcome H.toAllocators host st a b x y (result q x y) Q)
    (post : 0 < y → wp n (compareCode H q ++ rest) Q st (ready q a b x 0) {}) :
    wp n (maybeZero H q ++ rest) Q st (ready q a b x 0) {} := by
  cases q
  case true => exact post (pos rfl)
  case false =>
    simp only [maybeZero, Bool.false_eq_true, ↓reduceIte, ready, NatDivFresh.loc, index,
      List.cons_append, List.nil_append, wp_localGet_cons, wp_const_cons, wp_eq_cons,
      Locals.get, List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,
      List.getElem?_cons_zero,List.getElem?_cons_succ,zero_iff right]
    apply wp_iff_cons rfl
    by_cases zero : y = 0
    · rw [ite_eq_left zero, ite_eq_left (by decide : (1:UInt32) ≠ 0)]
      have eq : result false x y = x := by simp [result,zero]
      rw [eq] at k
      refine NatDivFresh.copy_wp (rest := []) (f := fields false 0) (ix := .i32 0) (v := .i32 0)
        H.toAllocators sv base mem left right ?_
      exact k.weaken (fun _ _ h => h) (fun _ _ h => h)
    · rw [ite_eq_right zero, ite_eq_right (not_not.mpr rfl), wp_nil]
      exact post (Nat.pos_of_ne_zero zero)

def branch (y : Nat) := if UInt32.ofNat (limbs y) = 1 then (1:UInt32) else 0

theorem dispatch_wp (H : Core sm n g) (sv : StoreView start g host st)
    (base : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (pos : 0 < y)
    (k : Outcome H.toAllocators host st a b x y (result q x y) Q)
    (post : y < x → wp n rest Q st
      {beginLoop q a b x y with values := [.i32 (branch y)]} {}) :
    wp n (dispatch q H.read.naturalCountIdx H.big ++ rest) Q st
      (ready q a b x (cmpCode x y)) {} := by
  simp (disch := omega) only [dispatch,ready,NatDivFresh.loc,fields,
    List.cons_append,List.nil_append, wp_localGet_cons,wp_const_cons,wp_eq_cons,
    Locals.get, List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,
    ↓reduceIte,List.getElem?_cons_zero,List.getElem?_cons_succ]
  apply wp_iff_cons rfl
  by_cases lt : x < y
  · have eq : cmpCode x y = 1 := by rw [cmpCode,ite_eq_right (Nat.ne_of_lt lt),ite_eq_left lt]
    rw [eq, ite_eq_left rfl, ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    cases q
    · simp only [Bool.false_eq_true,↓reduceIte]
      have r : result false x y = x := Nat.mod_eq_of_lt lt
      rw [r] at k
      refine NatDivFresh.copy_wp (rest := []) (f := fields false 1) (ix := .i32 0) (v := .i32 0)
        H.toAllocators sv base mem left right ?_
      exact k.weaken (fun _ _ h => h) (fun _ _ h => h)
    · have r : result true x y = 0 := Nat.div_eq_of_lt lt
      rw [r,Outcome,ite_eq_left (by decide : 0 < 2^31)] at k
      simp only [↓reduceIte,wp_const_cons,wp_ret_cons]
      exact k
  have ne : cmpCode x y ≠ 1 := by unfold cmpCode; split <;> simp
  rw [ite_eq_right ne, ite_eq_right (not_not.mpr rfl)]
  simp (disch := omega) only [wp_nil, List.take_zero,List.drop_zero,List.nil_append,
    wp_localGet_cons,wp_eqz_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_zero,List.getElem?_cons_succ]
  apply wp_iff_cons rfl
  by_cases same : x = y
  · have eq : cmpCode x y = 0 := by simp [cmpCode,same]
    rw [eq,ite_eq_left rfl,ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp only [wp_const_cons, wp_ret_cons]
    cases q
    · have r : result false x y = 0 := by simp [result,same]
      rw [r,Outcome,ite_eq_left (by decide : 0 < 2^31)] at k
      exact k
    · have r : result true x y = 1 := by simp [result,same,Nat.div_self pos]
      rw [r,Outcome,ite_eq_left (by decide : 1 < 2^31)] at k
      exact k
  have eq : cmpCode x y = 2 := by simp [cmpCode,same,lt]
  rw [eq,ite_eq_right (by decide : (2:UInt32) ≠ 0),ite_eq_right (not_not.mpr rfl)]
  simp only [wp_nil,List.take_zero,List.drop_zero,List.nil_append,
    wp_localGet_cons, Locals.get, List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,
    ↓reduceIte,List.getElem?_cons_zero,List.getElem?_cons_succ,index]
  apply wp_call_tw (terminatesWith_naturalCount H.read.toCompareCoreInstalled mem (word right))
  rintro _ _ ⟨rfl,rfl⟩
  simp (disch := omega) only [wp_localSet_cons,Locals.set?,wp_localGet_cons,Locals.get,
    List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,
    List.set_cons_succ,List.set_cons_zero,List.getElem?_cons_succ,List.getElem?_cons_zero,
    wp_const_cons,wp_eq_cons,ite_eq_left]
  exact post (by omega)

open FirTalos.Linking.Joint.NatDiv

theorem single_iff (mem : ResidentMemoryRel t st.mem) (right : NaturalRep t b y) :
    branch y ≠ 0 ↔ y < 2^64 := by
  have fit : limbs y < UInt32.size := Nat.lt_trans (count_lt mem right) (by decide)
  have size : UInt32.ofNat (limbs y) = 1 ↔ limbs y = 1 := by
    rw [← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' fit]
    rfl
  by_cases small : y < 2^64
  · have one : limbs y = 1 := by rw [limbs,naturalLimbs,dite_eq_left (show y < UInt64.size from small)]; rfl
    rw [branch,ite_eq_left (size.mpr one)]
    simp only [small]; decide
  · have high := (Nat.le_log2 (by omega : y ≠ 0)).mpr (Nat.le_of_not_gt small)
    have many : limbs y ≠ 1 := by rw [limbs,NatShortDivision.limb_count]; omega
    rw [branch,ite_eq_right (mt size.mp many)]
    simp only [small]; decide

theorem worker_wp {code : Program}
    (H : Core sm n g) (sv : StoreView start g host st)
    (base : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (separate : WideFrame t a b x y) (pos : q = true → 0 < y)
    (ad : instructions sm (worker q) [] (worker q).body = .ok code)
    (k : Outcome H.toAllocators host st a b x y (result q x y) Q)
    (single : ∀ body P, 0 < y → y < x → y < 2^64 →
      instructions sm (worker q) [none] (divSingleLimbBody q) = .ok body →
      Outcome H.toAllocators host st a b x y (result q x y) P →
      wp n body P st (beginLoop q a b x y) {})
    (short : ∀ body P, 2^64 ≤ y → y < x → x.log2-y.log2 < 32 →
      instructions sm (worker q) [none] (divMultiLimbBody q) = .ok body →
      Outcome H.toAllocators host st a b x y (result q x y) P →
      wp n body P st (beginLoop q a b x y) {}) :
    wp n (code ++ rest) Q st (entry q a b) {} := by
  obtain ⟨one,multi,tail,adOne,adMulti,rfl⟩ := adapted H ad
  rw [List.append_assoc, List.cons_append]
  apply init_wp H mem left right
  apply zero_wp H sv base mem left right pos k
  intro positive
  apply compare_wp H mem left right
  apply dispatch_wp H sv base mem left right positive k
  intro order
  apply wp_iff_cons rfl
  by_cases small : y < 2^64
  · rw [ite_eq_left ((single_iff mem right).mpr small)]
    refine single _ _ positive order small adOne ?_
    exact k.weaken (fun _ _ h => h) (fun _ _ h => h)
  rw [ite_eq_right (mt (single_iff mem right).mp small)]
  have large := Nat.le_of_not_gt small
  by_cases gap : x.log2-y.log2 < 32
  · refine short _ _ large order gap adMulti ?_
    exact k.weaken (fun _ _ h => h) (fun _ _ h => h)
  rw [← List.append_nil multi]
  refine NatDivMulti.wide_branch (rest := []) (s := saved q) (w := work) (part := .i32 0)
    (limb := .i32 0) (raw := .i32 0) (aux := .i64 0) H.toAllocators sv base mem left right
    separate large (Nat.le_of_not_gt gap) adMulti ?_
  exact k.weaken (fun _ _ h => h) (fun _ _ h => h)

end FirTalos.Binary.NatDivGeneric
