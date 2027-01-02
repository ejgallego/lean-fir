import FirTalos.Binary.NatDivSave32

/-! # Dispatch by divisor width and initial result invariant -/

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

def qinit (div : Bool) (out : UInt32) (z : Nat) : List Value :=
  if div then [.i32 out,index (limbs z),.i64 0] else []

def startLoc (div : Bool) (out : UInt32) (a b : Word32) (x y : Nat) (ix : Value) (u : UInt64) :=
  locals a b x y ix (.i32 0) (.i32 0) (.i32 0) (.i32 0) u 0 0 0 (qinit div out (x/y))

def choose (div : Bool) (make : Nat) : Program :=
  [.constI64 0,.localSet 17,.localGet 16,.constI64 32,.shrUI64,.eqzI64,
   .iff 0 0 (run32 div make) (run64 div make)]

theorem Plan.weaken {P : Assertion Unit} (p : Plan wide div n make st out a x y i Q)
    (ret : ∀ t v, Q (.Return t [.i32 v]) → P (.Return t [.i32 v]))
    (trap : ∀ t msg, Q (.Trap t msg) → P (.Trap t msg)) :
    Plan wide div n make st out a x y i P := by
  refine ⟨p.read,?_⟩
  have h := p.finish
  split
  next big =>
    rw [ite_eq_left big] at h
    exact ⟨h.1,h.2.1,ret _ _ h.2.2⟩
  next no =>
    rw [ite_eq_right no] at h
    exact fun _ ls i r t => h _ ls i (fun s v k => r _ _ (ret s v k)) (fun s msg k => t _ _ (trap s msg k))

theorem startQ (wide div : Bool) (out : UInt32) (x y : Nat) :
    extraQ wide div out (x/y) (units wide x) = qinit div out (x/y) := by
  have le := count_mono (Nat.div_le_self x y)
  have size : units wide (x/y) ≤ units wide x := by unfold units; split <;> omega
  rw [extraQ,hold_zero wide _ _ size]
  rfl

theorem choose_wp (rep : NaturalRep t a x) (cap : 2*limbs x < UInt32.size)
    (pos : 0 < y) (small : y < 2^64)
    (plan : ∀ wide, Plan wide div n make st out a x y (units wide x) Q) :
    wp n (choose div make) Q st (startLoc div out a b x y ix tmp) {} := by
  have cmp : UInt64.ofNat y >>> ((32:UInt64) % 64) = 0 ↔ y < 2^32 := by
    rw [← UInt64.toNat_inj,UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' small,
      Nat.shiftRight_eq_div_pow]
    change y / 2^32 = 0 ↔ _
    omega
  simp (disch := omega) only [choose,startLoc,locals,wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero,wp_constI64_cons,
    wp_shrUI64_cons,wp_eqzI64_cons,cmp]
  apply wp_iff_cons rfl
  split
  next narrow =>
    rw [ite_eq_left (by decide : (1:UInt32) ≠ 0),← startQ false]
    apply run32_wp rep _ pos narrow cap
    exact (plan false).weaken (fun _ _ h => h) (fun _ _ h => h)
  next wide =>
    rw [ite_eq_right (not_not.mpr rfl),← startQ true]
    apply run64_wp rep _ pos small (by omega)
    exact (plan true).weaken (fun _ _ h => h) (fun _ _ h => h)

theorem no_buffer (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x)
    (pos : 0 < y) (small : y < 2^64) (no : ¬ (div = true ∧ 1 < limbs (x/y)))
    (post : Outcome H.toAllocators host st a b x y (result div x y) Q) :
    wp n (choose div H.make) Q st (startLoc div 0 a b x y ix tmp) {} := by
  have bound := count_lt mem left
  apply choose_wp left (by unfold UInt32.size; omega) pos small
  intro wide
  refine ⟨?_,?_⟩
  · intro big
    split
    · exact operand mem left big
    · exact halves (operand mem left big)
  rw [ite_eq_right no]
  apply register H sv floor _ post
  cases div
  · exact Nat.lt_trans (Nat.mod_lt x pos) small
  · have one : limbs (x/y) = 1 := by have := pos_limbs (x/y); simp only [true_and] at no; omega
    have fit := upper (x/y)
    rw [one,Nat.pow_one] at fit
    exact fit

theorem with_buffer (left : NaturalRep t a x) (cap : 2*limbs x < UInt32.size)
    (pos : 0 < y) (small : y < 2^64) (big : 1 < limbs (x/y))
    (buf : Buffer st.mem out (x/y)) (keep : Preserved st.mem out (x/y) a x)
    (ret : Q (.Return {st with mem := fill out (x/y) st.mem (limbs (x/y))} [.i32 out])) :
    wp n (choose true make) Q st (startLoc true out a b x y ix tmp) {} := by
  apply choose_wp left cap pos small
  intro wide
  refine ⟨?_,?_⟩
  · intro large
    split
    · exact (keep large).1
    · exact halves (keep large).1
  rw [ite_eq_left (show true = true ∧ 1 < limbs (x/y) from ⟨rfl,big⟩)]
  refine ⟨buf,fun large => (keep large).2,?_⟩
  have le := count_mono (Nat.div_le_self x y)
  have size : units wide (x/y) ≤ units wide x := by unfold units; split <;> omega
  rw [Nat.min_eq_right size]
  cases wide
  · simp only [complete,units,Bool.false_eq_true,↓reduceIte,NatDivHalf.paired buf (Nat.le_refl _)]
    exact ret
  · exact ret

def allocate (big : Nat) : Program :=
  [.const ObjectKind.natural.code,.const bigNaturalMarker,.const 0,.localGet 22,.call big,.localSet 21]

def reserve (big : Nat) : Program :=
  [.localGet 22,.const 1,.gtU,.iff 0 0 (allocate big) [],.constI64 0,.localSet 23]

def countQ : Program :=
  [.localGet 17,.localGet 16,.ltUI64,.iff 0 0
    [.localGet 2,.const 1,.sub,.localSet 22] [.localGet 2,.localSet 22]]

def setup (big : Nat) : Program :=
  [.localGet 2,.const 1,.sub,.localSet 4] ++ load 0 4 17 ++ countQ ++ reserve big

def copyOne (div : Bool) (big : Nat) : Program :=
  if div then NatDivFresh.copy big else [.const 1,.ret]

def body (div : Bool) (make big : Nat) : Program :=
  [.localGet 1,.const 3,.eq,.iff 0 0 (copyOne div big) [],.const 0,.localSet 4] ++
    load 1 4 16 ++ (if div then setup big else []) ++ choose div make

end FirTalos.Binary.NatDivSingle
