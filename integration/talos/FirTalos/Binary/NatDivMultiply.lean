import FirTalos.Binary.NatDivProduct

/-! # The common arithmetic prefix of comparison, measurement and writing -/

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


def address (p : Nat) : Program :=
  [.localGet p,.const 32,.add,.localGet 4,.const 2,.shl,.add]

def multiply : Program :=
  address 1 ++ [.load32 0, .extendUI32, .localGet 16, .mulI64, .localGet 18, .addI64] ++
  address 0 ++ [.load32 0, .const 4294967295, .xor, .extendUI32, .addI64, .localSet 19,
    .localGet 19, .constI64 32, .shrUI64, .localSet 18]

structure Saved where
  cmp : Value
  pos : Value
  bit : Value
  limb : Value
  shift : Value
  raw : Value
  dest : Value
  addr : Value
  rem : Value
  top : Value
  tail : List Value

def loc (s : Saved) (a b : Word32) (x y q k i : Nat) (cnt c tmp : Value) : Locals :=
  ⟨[index a.value,index b.value],index (limbs x) :: index (limbs y) :: index i ::
    s.cmp :: s.pos :: s.bit :: s.limb :: cnt :: s.shift :: index k :: s.raw :: s.dest ::
    s.addr :: s.rem :: .i64 (UInt64.ofNat q) :: s.top :: c :: tmp :: s.tail, []⟩

def borrow (x y q i : Nat) := Value.i64 (UInt64.ofNat (pass x y q i).borrow)
def temp (x y q i : Nat) := Value.i64 (UInt64.ofNat (product x y q i))

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {st : Store Unit} {m : Mem}
  {a b : Word32} {x y i j k q : Nat} {s : Saved} {tmp cnt : Value} {out : UInt32}
  {Q : Assertion Unit} {rest : Program}


theorem address_eq (raw : UInt32) (i : Nat)
    (room : raw.toNat + 32 + 4*i + 4 ≤ UInt32.size) :
    (UInt32.ofNat i <<< ((2 : UInt32) % 32)) + (32 + raw) = addr raw.toNat i := by
  apply UInt32.toNat_inj.mp
  unfold addr
  simp only [UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat, Nat.shiftLeft_eq]
  change ((i % 2^32 * 2^2 % 2^32 + (32 + raw.toNat) % 2^32) % 2^32) = (raw.toNat + 32 + 4*i) % 2^32
  change raw.toNat + 32 + 4*i + 4 ≤ 2^32 at room
  omega

structure Read (m : Mem) (a : Word32) (x i : Nat) : Prop where
  location : (UInt32.ofNat i <<< ((2 : UInt32) % 32)) + (32 + UInt32.ofNat a.value) =
    addr a.value i
  safe : ¬ ((addr a.value i).toNat + (0:UInt32).toNat + 4 > m.pages*65536)
  val : m.read32 (addr a.value i) = part x i

theorem reading (op : Operand m a x) (lt : i < 2*limbs x) : Read m a x i := by
  have := op.size
  have := op.room
  refine ⟨?_,?_,NatDivHalf.read op lt⟩
  · have eq := UInt32.toNat_ofNat_of_lt' a.isLt
    simpa only [eq] using address_eq (UInt32.ofNat a.value) i (by rw [eq]; omega)
  · unfold addr
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    change ¬ (_ + 0 + 4 > _); omega

set_option maxHeartbeats 600000 in
theorem multiply_wp (L : Read st.mem a x i) (R : Read st.mem b y i) (hq : q < base)
    (post : wp n rest Q st (loc s a b x y q k i cnt (borrow x y q (i+1)) (temp x y q i)) {}) :
    wp n (multiply ++ rest) Q st (loc s a b x y q k i cnt (borrow x y q i) tmp) {} := by
  simp (disch := omega) only [multiply,address,loc,index,borrow,
    List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, wp_const_cons, wp_add_cons,wp_shl_cons,
    wp_load32_cons,L.location,R.location,L.safe,R.safe,UInt32.add_zero,L.val,R.val,
    wp_mulI64_cons,wp_addI64_cons,wp_xor_cons,wp_extendUI32_cons,wp_constI64_cons,
    wp_shrUI64_cons,eval,carry hq]
  exact post

end FirTalos.Binary.NatDivShort
