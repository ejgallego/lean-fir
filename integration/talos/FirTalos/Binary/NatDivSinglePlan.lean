import FirTalos.Binary.NatDivSingleLoad

/-! # A common return invariant for the descending loops -/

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

def units (wide : Bool) (x : Nat) := if wide then limbs x else 2*limbs x

def complete (wide : Bool) (m : Mem) (out : UInt32) (z i : Nat) :=
  if wide then fill out z m i else write m out z i

def hold (wide : Bool) (z i : Nat) : UInt64 :=
  if limbs z = 1 then
    if i = 0 then UInt64.ofNat z
    else if !wide && i == 1 then UInt64.ofNat (group z 32 32) <<< 32 else 0
  else 0

def extraQ (wide div : Bool) (out : UInt32) (z i : Nat) : List Value :=
  if div then [.i32 out,index (limbs z),.i64 (hold wide z i)] else []

def Reads (wide : Bool) (m : Mem) (a : Word32) (x : Nat) :=
  2^31 ≤ x → if wide then Operand m a x else Halves m a x

def Register (n : Wasm.Module) (make : Nat) (st : Store Unit) (z : Nat) (Q : Assertion Unit) :=
  ∀ (P : Assertion Unit) (ls : Locals) (i : Nat),
    (∀ t v, Q (.Return t [.i32 v]) → P (.Return t [.i32 v])) →
    (∀ t msg, Q (.Trap t msg) → P (.Trap t msg)) →
    ls.get i = some (.i64 (UInt64.ofNat z)) → ls.values = [] →
    wp n (return64 i make) P st ls {}

def Heap (wide : Bool) (st : Store Unit) (out : UInt32) (a : Word32)
    (x z i : Nat) (Q : Assertion Unit) :=
  Buffer st.mem out z ∧ (2^31 ≤ x → Apart (UInt32.ofNat a.value) (limbs x) out z) ∧
  Q (.Return {st with mem := complete wide st.mem out z (min i (units wide z))} [.i32 out])

structure Plan (wide div : Bool) (n : Wasm.Module) (make : Nat) (st : Store Unit) (out : UInt32)
    (a : Word32) (x y i : Nat) (Q : Assertion Unit) : Prop where
  read : Reads wide st.mem a x
  finish : if div ∧ 1 < limbs (x/y) then Heap wide st out a x (x/y) i Q
    else Register n make st (result div x y) Q

theorem register (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor) (fit : z < UInt64.size)
    (post : Outcome H.toAllocators host st a b x y z Q) : Register n H.make st z Q := by
  intro P ls i ret trap get empty
  exact return64_wp (rest := []) H sv floor get empty (UInt64.toNat_ofNat_of_lt' fit)
    (post.weaken ret trap)

theorem hold_zero (wide : Bool) (z i : Nat) (le : units wide z ≤ i) :
    hold wide z i = 0 := by
  have pos := pos_limbs z
  cases wide <;> simp only [units,Bool.false_eq_true,↓reduceIte] at le <;>
    simp [hold,show i ≠ 0 by omega]
  intros
  omega

theorem skip (p : Plan wide div n make st out a x y (i+1) Q)
    (le : units wide (x/y) ≤ i) : Plan wide div n make st out a x y i Q := by
  refine ⟨p.read,?_⟩
  have h := p.finish
  split
  next big =>
    rw [ite_eq_left big] at h
    simpa only [Heap,Nat.min_eq_right le,Nat.min_eq_right (Nat.le.step le)] using h
  next no => rwa [ite_eq_right no] at h

theorem mod_step (p : Plan wide false n make st out a x y (i+1) Q) :
    Plan wide false n make st out a x y i Q := by
  refine ⟨p.read,?_⟩
  simpa only [Bool.false_eq_true,false_and,↓reduceIte] using p.finish

theorem reg_step (p : Plan wide true n make st out a x y (i+1) Q)
    (one : limbs (x/y) = 1) : Plan wide true n make st out a x y i Q := by
  refine ⟨p.read,?_⟩
  simpa only [one,lt_self_iff_false,and_false,↓reduceIte] using p.finish

def endCode (div : Bool) (make : Nat) : Program :=
  if div then [.localGet 22,.const 1,.eq,.iff 0 0 (return64 23 make) ([.localGet 21] ++ retype)]
  else return64 17 make

theorem end_wp {p v u t : Value} (plan : Plan wide div n make st out a x y 0 Q)
    (sz : limbs (x/y) < UInt32.size) :
    wp n (endCode div make) Q st (locals a b x y ix p v u t (r x y 0) cur tmp aux
      (extraQ wide div out (x/y) 0)) {} := by
  have h := plan.finish
  rw [final_rem]
  cases div
  · simp only [Bool.false_eq_true,false_and,↓reduceIte] at h
    exact h Q _ 17 (fun _ _ g => g) (fun _ _ g => g) rfl rfl
  · have one : UInt32.ofNat (limbs (x/y)) = 1 ↔ limbs (x/y) = 1 := by
      rw [← UInt32.toNat_inj,UInt32.toNat_ofNat_of_lt' sz]; rfl
    simp (disch := omega) only [endCode,extraQ,locals,index,wp_localGet_cons,Locals.get,
      List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,
      ↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero,wp_const_cons,wp_eq_cons,one]
    apply wp_iff_cons rfl
    have pos := pos_limbs (x/y)
    split
    next eq =>
      rw [ite_eq_left (by decide : (1:UInt32) ≠ 0)]
      rw [ite_eq_right (by omega : ¬ (true = true ∧ 1 < limbs (x/y)))] at h
      rw [hold,ite_eq_left eq,ite_eq_left rfl]
      exact h _ _ 23 (fun _ _ g => g) (fun _ _ g => g) rfl rfl
    next ne =>
      rw [ite_eq_right (not_not.mpr rfl)]
      rw [ite_eq_left (show true = true ∧ 1 < limbs (x/y) from ⟨rfl,by omega⟩)] at h
      have ret := h.2.2
      have empty : complete wide st.mem out (x/y) (min 0 (units wide (x/y))) = st.mem := by
        cases wide <;> rfl
      rw [empty] at ret
      simp only [List.singleton_append,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
        Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
        List.getElem?_cons_zero]
      exact retype_wp (rest := []) rfl ret

theorem store64 (plan : Plan true true n make st out a x y (i+1) Q)
    (lt : i < units true (x/y)) (big : 1 < limbs (x/y)) :
    Buffer st.mem out (x/y) ∧ Plan true true n make
      {st with mem := st.mem.write64 (ptr out i) (digit (x/y) i)} out a x y i Q := by
  let m := st.mem.write64 (ptr out i) (digit (x/y) i)
  have h := plan.finish
  rw [ite_eq_left (show true = true ∧ 1 < limbs (x/y) from ⟨rfl,big⟩)] at h
  obtain ⟨buf,sep,ret⟩ := h
  have keep : Preserved st.mem out (x/y) a x := fun large => ⟨plan.read large,sep large⟩
  have after := retain64 buf keep lt
  refine ⟨buf,fun large => (after large).1,?_⟩
  rw [ite_eq_left (show true = true ∧ 1 < limbs (x/y) from ⟨rfl,big⟩)]
  refine ⟨⟨buf.size,buf.room⟩,fun large => (after large).2,?_⟩
  rw [Nat.min_eq_left (Nat.le_of_lt lt)]
  rw [Nat.min_eq_left lt] at ret
  have eq : complete true m out (x/y) i = complete true st.mem out (x/y) (i+1) :=
    complete64 buf lt (Nat.le_refl i)
  change Q (.Return {st with mem := complete true m out (x/y) i} [.i32 out])
  rwa [eq]

theorem store32 (plan : Plan false true n make st out a x y (i+1) Q)
    (lt : i < units false (x/y)) (big : 1 < limbs (x/y)) :
    Buffer st.mem out (x/y) ∧ Plan false true n make
      {st with mem := st.mem.write32 (addr out.toNat i) (part (x/y) i)} out a x y i Q := by
  let m := st.mem.write32 (addr out.toNat i) (part (x/y) i)
  have h := plan.finish
  rw [ite_eq_left (show true = true ∧ 1 < limbs (x/y) from ⟨rfl,big⟩)] at h
  obtain ⟨buf,sep,ret⟩ := h
  have keep : Separated st.mem out (x/y) a x := fun large => ⟨plan.read large,sep large⟩
  have after := retain32 buf keep lt
  refine ⟨buf,fun large => (after large).1,?_⟩
  rw [ite_eq_left (show true = true ∧ 1 < limbs (x/y) from ⟨rfl,big⟩)]
  refine ⟨⟨buf.size,buf.room⟩,fun large => (after large).2,?_⟩
  rw [Nat.min_eq_left (Nat.le_of_lt lt)]
  rw [Nat.min_eq_left lt] at ret
  have eq : complete false m out (x/y) i = complete false st.mem out (x/y) (i+1) :=
    complete32 buf lt (Nat.le_refl i)
  change Q (.Return {st with mem := complete false m out (x/y) i} [.i32 out])
  rwa [eq]

end FirTalos.Binary.NatDivSingle
