import FirTalos.Binary.NatDivDescending
import FirTalos.Binary.NatDivSingleSize
import FirTalos.Binary.NatDivSingleStep

/-! # Operand reads for a one-word divisor -/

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

def address (p j k : Nat) : Program :=
  [.localGet p,.const 32,.add,.localGet j,.const (UInt32.ofNat k),.shl,.add]

def load (p j dst : Nat) : Program :=
  [.localGet p,.const 1,.and,.iff 0 0
    [.localGet p,.const 1,.shrU,.extendUI32,.localSet dst]
    (address p j 3 ++ [.load64 0,.localSet dst])]

def loadPart : Program :=
  [.localGet 0,.const 1,.and,.iff 0 0
    [.localGet 6,.eqz,.iff 0 0 [.localGet 0,.const 1,.shrU,.localSet 11] [.const 0,.localSet 11]]
    (address 0 6 2 ++ [.load32 0,.localSet 11])]

structure AtWord (m : Mem) (a : Word32) (x i : Nat) : Prop where
  address : (UInt32.ofNat i <<< ((3 : UInt32) % 32)) + (32 + UInt32.ofNat a.value) =
    ptr (UInt32.ofNat a.value) i
  room : ¬ ((ptr (UInt32.ofNat a.value) i).toNat + (0 : UInt32).toNat + 8 >
    m.pages*65536)
  read : m.read64 (ptr (UInt32.ofNat a.value) i) = digit x i

theorem at_word (op : Operand m a x) (lt : i < limbs x) : AtWord m a x i := by
  have eq := UInt32.toNat_ofNat_of_lt' a.isLt
  have sz := op.size
  have room := op.room
  refine ⟨addr_eq _ _ (by omega), load_ok (n := limbs x) (by omega) (by omega) lt,?_⟩
  unfold ptr
  rw [eq]
  exact op.words _ lt

theorem at_part (op : Halves m a x) (lt : i < 2*limbs x) : NatDivShort.Read m a x i := by
  have eq := UInt32.toNat_ofNat_of_lt' a.isLt
  have sz := op.size
  have room := op.room
  refine ⟨?_,?_,op.words _ lt⟩
  · rw [NatDivShort.address_eq _ _ (by omega),eq]
  · unfold addr
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    have e : (0:UInt32).toNat = 0 := rfl
    omega

theorem immediate (fits : x ≤ maxImmediatePayload) (eq : a = Word32.encodeImmediate x fits) :
    UInt32.ofNat a.value >>> ((1:UInt32) % 32) = UInt32.ofNat x ∧ limbs x = 1 ∧ x < 2^31 := by
  have small : x < 2^31 := by unfold maxImmediatePayload at fits; omega
  have cnt := (cut x 1).mp (by rw [Nat.pow_one]; unfold UInt64.size; omega)
  have pos := pos_limbs x
  refine ⟨?_,?_,small⟩
  · rw [eq]; exact NaturalRep.immediate_shr1 fits
  rcases cnt with h | rfl
  · omega
  · rw [limbs,NatShortDivision.limb_count]; rfl

theorem tag_three (right : NaturalRep t b y) : UInt32.ofNat b.value = 3 ↔ y = 1 := by
  cases right with
  | immediate fits eq =>
    rw [eq,← UInt32.toNat_inj,Word32.encodeImmediate_uint32_toNat]
    change y*2+1 = 3 ↔ _
    omega
  | heap hdr adm =>
    obtain ⟨low,big⟩ := naturalRep_heap_lowBit_and_large adm
    unfold maxImmediatePayload at big
    constructor
    · intro eq
      rw [eq] at low
      contradiction
    · omega

theorem read_case (rep : NaturalRep t a x) (large : 2^31 ≤ x → Operand m a x) (lt : i < limbs x) :
    (1 &&& UInt32.ofNat a.value = 1 ∧
      UInt64.ofNat (UInt32.ofNat a.value >>> ((1:UInt32)%32)).toNat = digit x i) ∨
    (1 &&& UInt32.ofNat a.value = 0 ∧ AtWord m a x i) := by
  cases rep with
  | immediate fits eq =>
    obtain ⟨shr,cnt,small⟩ := immediate fits eq
    refine Or.inl ⟨NaturalRep.immediate_lowBit fits eq,?_⟩
    rw [shr,UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega),show i = 0 by omega,
      digit,Nat.pow_zero,Nat.div_one]
  | heap hdr adm =>
    obtain ⟨low,big⟩ := naturalRep_heap_lowBit_and_large adm
    exact Or.inr ⟨low,at_word (large big) lt⟩

theorem load_wp {p idx dst : Nat} {ls ls' : Locals}
    (rep : NaturalRep t a x) (large : 2^31 ≤ x → Operand st.mem a x) (lt : i < limbs x)
    (empty : ls.values = []) (ptr : ls.get p = some (index a.value))
    (ix : ls.get idx = some (index i))
    (set : ({ls with values := [.i64 (digit x i)]} : Locals).set? dst (.i64 (digit x i)) =
      some {ls' with values := [.i64 (digit x i)]}) (done : ls'.values = [])
    (post : wp n rest Q st ls' {}) :
    wp n (load p idx dst ++ rest) Q st ls {} := by
  have p' (vs : List Value) : ({ls with values := vs} : Locals).get p = some (index a.value) := ptr
  have i' (vs : List Value) : ({ls with values := vs} : Locals).get idx = some (index i) := ix
  have back : {ls' with values := []} = ls' := by rw [← done]
  simp only [load,List.cons_append,List.nil_append,wp_localGet_cons,ptr,empty,index,wp_const_cons,
    wp_and_cons]
  apply wp_iff_cons rfl
  rcases read_case rep large lt with ⟨tag,h⟩ | ⟨tag,h⟩
  · rw [tag,ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp only [wp_localGet_cons,p',index,wp_const_cons,wp_shrU_cons,wp_extendUI32_cons,
      h,wp_localSet_cons,set,wp_nil,List.take_zero,List.drop_zero,List.nil_append,back]
    exact post
  · rw [tag,ite_eq_right (not_not.mpr rfl)]
    simp only [address,List.cons_append,List.nil_append,wp_localGet_cons,p',i',index,
      wp_const_cons,wp_add_cons,wp_shl_cons,show UInt32.ofNat 3 = 3 from rfl,h.address,
      wp_load64_cons,h.room,UInt32.add_zero,h.read,wp_localSet_cons,set,wp_nil,List.take_zero,
      List.drop_zero,List.nil_append,back]
    exact post

def loop32 (dividend divisor : Word32) (x y i : Nat) (ix v : Value) (cur tmp : UInt64)
    (tail : List Value) :=
  locals dividend divisor x y ix (index i) (.i32 0) (.i32 0) v (r x y (32*i)) cur tmp 0 tail

theorem load_part_wp {v : Value} (rep : NaturalRep t a x) (large : 2^31 ≤ x → Halves st.mem a x)
    (lt : i < 2 * limbs x)
    (post : wp n rest Q st (locals a b x y ix (index i) (.i32 0) (.i32 0) (.i32 (part x i))
      (r x y (32*(i+1))) cur tmp 0 tail) {}) :
    wp n (loadPart ++ rest) Q st (locals a b x y ix (index i) (.i32 0) (.i32 0) v
      (r x y (32*(i+1))) cur tmp 0 tail) {} := by
  simp (disch := omega) only [loadPart,locals,index,List.cons_append,List.nil_append,
    wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,
    ↓reduceIte,List.getElem?_cons_zero,wp_const_cons,wp_and_cons]
  apply wp_iff_cons rfl
  cases rep with
  | immediate fits eq =>
    obtain ⟨shr,cnt,small⟩ := immediate fits eq
    rw [NaturalRep.immediate_lowBit fits eq,ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp (disch := omega) only [wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
      ite_eq_left,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,↓reduceIte,List.getElem?_cons_succ,
      List.getElem?_cons_zero,wp_eqz_cons]
    apply wp_iff_cons rfl
    have choices : i = 0 ∨ i = 1 := by omega
    rcases choices with rfl | rfl
    · rw [ite_eq_left (by rfl : UInt32.ofNat 0 = 0),ite_eq_left (by decide : (1:UInt32) ≠ 0)]
      have zero : part x 0 = UInt32.ofNat x := by rw [part,Nat.pow_zero,Nat.div_one]
      rw [zero] at post
      simp (disch := omega) only [wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,
        wp_shrU_cons,shr,wp_nil,List.take_zero,List.drop_zero,List.nil_append]
      exact post
    · rw [ite_eq_right (by decide : UInt32.ofNat 1 ≠ 0),ite_eq_right (not_not.mpr rfl)]
      have one : part x 1 = 0 := by
        rw [part,Nat.pow_one,Nat.div_eq_of_lt (by change x < 2^32; omega)]
        rfl
      rw [one] at post
      simp (disch := omega) only [wp_const_cons,wp_localSet_cons,Locals.set?,List.length_cons,
        List.length_nil,ite_eq_left,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,↓reduceIte,
        List.set_cons_succ,List.set_cons_zero,wp_nil,List.take_zero,List.drop_zero,List.nil_append]
      exact post
  | heap hdr adm =>
    obtain ⟨tag,big⟩ := naturalRep_heap_lowBit_and_large adm
    have h := at_part (large big) lt
    rw [tag,ite_eq_right (not_not.mpr rfl)]
    simp (disch := omega) only [address,List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons,wp_add_cons,wp_shl_cons,
      show UInt32.ofNat 2 = 2 from rfl,h.location,wp_load32_cons,h.safe,UInt32.add_zero,
      h.val,wp_nil,List.take_zero,List.drop_zero]
    exact post

end FirTalos.Binary.NatDivSingle
