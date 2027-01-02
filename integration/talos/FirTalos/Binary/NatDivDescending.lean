import FirTalos.Binary.NatDivSingleBit

/-! # Completing a canonical result from high to low -/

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
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivUpdate (digit)
open FirTalos.Concrete.ResidentMemoryRel
open private read_other from FirTalos.Binary.NatDivUnload

theorem swap32 {p q : UInt32} {u v : UInt32} (apart : p.toNat + 4 ≤ q.toNat) :
    (m.write32 p u).write32 q v = (m.write32 q v).write32 p u := by
  refine Mem.mk.injEq .. |>.mpr ⟨rfl,?_⟩
  funext j
  have same {s t : Mem} {a : UInt32} {d : UInt32} (eq : s.bytes j = t.bytes j) :
      (s.write32 a d).bytes j = (t.write32 a d).bytes j := by simp only [Mem.write32,eq]
  by_cases lt : j < q.toNat
  · have off (a : Mem) : (a.write32 q v).bytes j = a.bytes j := by
      simp (disch := omega) only [Mem.write32,ite_eq_right]
    exact (off _).trans (same (a := p) (d := u) (off m).symm)
  · have off (a : Mem) : (a.write32 p u).bytes j = a.bytes j := by
      simp (disch := omega) only [Mem.write32,ite_eq_right]
    exact (same (a := q) (d := v) (off m)).trans (off _).symm

theorem complete32 (buf : Buffer m out z) (lt : i < 2 * limbs z) (le : j ≤ i) :
    write (m.write32 (addr out.toNat i) (part z i)) out z j =
      (write m out z j).write32 (addr out.toNat i) (part z i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [write,write,ih (by omega)]
    apply Eq.symm
    apply swap32
    have := buf.size
    unfold addr
    rw [UInt32.toNat_ofNat_of_lt' (by omega),UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

theorem swap64 {p q : UInt32} {u v : UInt64} (apart : p.toNat + 8 ≤ q.toNat) :
    (m.write64 p u).write64 q v = (m.write64 q v).write64 p u := by
  refine Mem.mk.injEq .. |>.mpr ⟨rfl,?_⟩
  funext j
  have same {s t : Mem} {a : UInt32} {d : UInt64} (eq : s.bytes j = t.bytes j) :
      (s.write64 a d).bytes j = (t.write64 a d).bytes j := by simp only [Mem.write64,eq]
  by_cases lt : j < q.toNat
  · have off (a : Mem) : (a.write64 q v).bytes j = a.bytes j := by
      simp (disch := omega) only [Mem.write64,ite_eq_right]
    exact (off _).trans (same (a := p) (d := u) (off m).symm)
  · have off (a : Mem) : (a.write64 p u).bytes j = a.bytes j := by
      simp (disch := omega) only [Mem.write64,ite_eq_right]
    exact (same (a := q) (d := v) (off m)).trans (off _).symm

theorem complete64 (buf : Buffer m out z) (lt : i < limbs z) (le : j ≤ i) :
    fill out z (m.write64 (ptr out i) (digit z i)) j =
      (fill out z m j).write64 (ptr out i) (digit z i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fill,fill,ih (by omega)]
    apply Eq.symm
    apply swap64
    have := buf.size
    unfold ptr
    rw [UInt32.toNat_ofNat_of_lt' (by omega),UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

theorem retain64 (buf : Buffer m out z) (keep : Preserved m out z a x) (lt : i < limbs z) :
    Preserved (m.write64 (ptr out i) (digit z i)) out z a x := by
  intro big
  obtain ⟨⟨sz,cap,d⟩,sep⟩ := keep big
  refine ⟨⟨sz,cap,?_⟩,sep⟩
  intro j hj
  rw [read_other,d j hj]
  unfold Apart at sep
  rw [UInt32.toNat_ofNat_of_lt' a.isLt] at sep
  have := buf.size
  unfold ptr
  rw [UInt32.toNat_ofNat_of_lt' (by omega),UInt32.toNat_ofNat_of_lt' (by omega)]
  omega

structure Halves (m : Mem) (a : Word32) (x : Nat) : Prop where
  size : a.value+32+8*limbs x ≤ UInt32.size
  room : a.value+32+8*limbs x ≤ m.pages*65536
  words : ∀ i < 2 * limbs x, m.read32 (addr a.value i) = part x i

def Separated (m : Mem) (out : UInt32) (z : Nat) (a : Word32) (x : Nat) :=
  2^31 ≤ x → Halves m a x ∧ Apart (UInt32.ofNat a.value) (limbs x) out z

theorem halves (op : Operand m a x) : Halves m a x :=
  ⟨op.size,op.room,fun _ => NatDivHalf.read op⟩

theorem retain32 (buf : Buffer m out z) (keep : Separated m out z a x) (lt : i < 2 * limbs z) :
    Separated (m.write32 (addr out.toNat i) (part z i)) out z a x := by
  intro big
  obtain ⟨⟨sz,cap,d⟩,sep⟩ := keep big
  refine ⟨⟨sz,cap,?_⟩,sep⟩
  intro j hj
  rw [read32_write32_disjoint,d j hj]
  unfold Apart at sep
  rw [UInt32.toNat_ofNat_of_lt' a.isLt] at sep
  have := buf.size
  unfold addr
  rw [UInt32.toNat_ofNat_of_lt' (by omega),UInt32.toNat_ofNat_of_lt' (by omega)]
  omega

end FirTalos.Binary.NatDivSingle
