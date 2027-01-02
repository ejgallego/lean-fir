import FirTalos.Binary.NatDivWide
import FirTalos.Binary.JointNatDivInputs
import FirTalos.Binary.LinkerNatMulDiv

/-! # From canonical linked operands to the wide-path memory invariant -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivLinked
open Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivUpdate FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivMemory (Digits)
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivReversible (radix)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open FirTalos.Linking FirTalos.Linking.NatMulDiv FirTalos.Linking.Joint.NatDiv
open private prefix_lt from FirTalos.Binary.NatDivReversible

variable {t : MemoryState} {m : Mem} {a b : Word32} {x y z i : Nat} {hdr : Header}

theorem address_eq (a : UInt32) (i : Nat) :
    ptr a i = a + UInt32.ofNat headerBytes + UInt32.ofNat (8*i) := by
  unfold ptr
  rw [UInt32.ofNat_add, UInt32.ofNat_add, UInt32.ofNat_toNat]
  rfl

theorem digit_eq (z i : Nat) : digit z i = UInt64.ofNat (natLimb64 z i) := by
  unfold digit natLimb64
  rw [Nat.pow_mul]
  apply UInt64.toNat_inj.mp
  change z / radix^i % 2^64 = z / radix^i % 2^64 % 2^64
  omega

theorem fill_eq (out : UInt32) (z : Nat) (m : Mem) (i : Nat) :
    fill out z m i = writeLimbs64Prefix m out z i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fill, ih, address_eq, digit_eq, writeLimbs64Prefix]

def header (m : Mem) (out : UInt32) (z : Nat) :=
  writeHeader32 m out ObjectKind.natural.code bigNaturalMarker
    (UInt32.ofNat (limbs z)) (UInt32.ofNat (32 + 8*limbs z))

theorem fill_header (m : Mem) (out : UInt32) (z : Nat)
    (bound : out.toNat + 32 + 8*limbs z ≤ UInt32.size) :
    fill out z (header m out z) (limbs z) = writeNaturalBytes m out z := by
  have align : align8 (headerBytes + naturalLimbBytes * (naturalLimbs z).length) =
      32 + 8*limbs z := by unfold align8 headerBytes naturalLimbBytes limbs; omega
  have eq := writeLimbsWasm_after_header_eq_writeNaturalBytes m out z (by rw [align]; omega)
  dsimp only at eq
  rw [align] at eq
  rw [fill_eq, writeLimbs64Prefix_eq_writeLimbsWasm _ _ _ bound]
  exact eq

theorem admitted (mem : ResidentMemoryRel t m) (fit : t.memory.size ≤ UInt32.size)
    (adm : NaturalValidatorAdmission t a x hdr) :
    a.value + 32 + 8*limbs x ≤ UInt32.size ∧
    a.value + 32 + 8*limbs x ≤ m.pages*65536 ∧
    Digits m (a.value+32) (limbs x) x := by
  have extent := (MemoryState.PrefixExtension.readLiveHeader_facts t a hdr adm.headerRead).2.2.2.2.2
  rw [adm.allocationBytes] at extent
  change a.value + (32 + 8*limbs x) ≤ t.memory.size at extent
  have room : t.memory.size = m.pages * 65536 := mem.size_eq
  have bound : a.value+32+8*limbs x ≤ UInt32.size := by omega
  refine ⟨bound, by omega, ?_⟩
  intro i hi
  obtain ⟨_, _, eq⟩ := naturalAdmission_read64 mem adm bound hi
  have ptr_eq : UInt32.ofNat (a.value+32+8*i) = ptr (UInt32.ofNat a.value) i := by
    unfold ptr
    rw [UInt32.toNat_ofNat_of_lt' a.isLt]
  rw [ptr_eq, address_eq]
  exact eq.trans (digit_eq x i).symm

/-- The gap and the validator admissions force a large dividend and
divisor. The per-word disjointness comes from the original typed call. -/
theorem layout (mem : ResidentMemoryRel t m) (fit : t.memory.size ≤ UInt32.size)
    (left : NaturalRep t a x) (right : NaturalRep t b y) (separate : WideFrame t a b x y)
    (large : 2^64 ≤ y) (gap : 32 ≤ x.log2-y.log2) :
    ∃ l : Layout, l.left = UInt32.ofNat a.value ∧ l.p.rhs = UInt32.ofNat b.value ∧
      l.top+l.p.b = limbs x ∧ l.p.b = limbs y ∧ Inputs l x y m := by
  have order := NatDivInputs.wide_order gap
  cases left with
  | immediate fits => unfold Fir.Wasm.Concrete.maxImmediatePayload at fits; omega
  | heap ha left =>
    cases right with
    | immediate fits => unfold Fir.Wasm.Concrete.maxImmediatePayload at fits; omega
    | heap hb right =>
      obtain ⟨sx,rx,dx⟩ := admitted mem fit left
      obtain ⟨sy,ry,dy⟩ := admitted mem fit right
      let k := limbs x - limbs y
      have count : k = x.log2/64 - y.log2/64 := by
        unfold k limbs
        rw [NatShortDivision.limb_count, NatShortDivision.limb_count]; omega
      have mono : y.log2 ≤ x.log2 := (Nat.le_log2 (by omega : x ≠ 0)).mpr
        (Nat.le_trans (Nat.log2_self_le (by omega : y ≠ 0)) (Nat.le_of_lt order))
      have wide : 2 ≤ limbs y := by
        have log := (Nat.le_log2 (by omega : y ≠ 0)).mpr large
        rw [limbs, NatShortDivision.limb_count]
        omega
      have eq : k + limbs y = limbs x := by
        unfold limbs at *
        rw [NatShortDivision.limb_count, NatShortDivision.limb_count]; omega
      let p : Area := ⟨UInt32.ofNat (a.value+8*k), UInt32.ofNat b.value, limbs y⟩
      have aEq := UInt32.toNat_ofNat_of_lt' a.isLt
      have bEq : p.rhs.toNat = b.value := UInt32.toNat_ofNat_of_lt' b.isLt
      have raw : p.raw.toNat = a.value+8*k := UInt32.toNat_ofNat_of_lt' (by omega)
      have sep := (separate large gap).2
      let l : Layout := ⟨UInt32.ofNat a.value,k,p, by rw [raw,aEq], Nat.lt_of_lt_of_le (by decide : 0 < 2) wide, by
        intro j hj
        have step := (sep j (by change j < limbs x; omega)).2
        change a.value+32+8*j+8 ≤ b.value ∨ b.value+(32+8*limbs y) ≤ a.value+32+8*j at step
        dsimp only
        rw [aEq,bEq,show p.b = limbs y from rfl]
        omega⟩
      refine ⟨l,rfl,rfl,eq,rfl,?_,?_,?_,wide,?_,?_,?_⟩
      · change Bounds p m
        have pb : p.b = limbs y := rfl
        refine ⟨by omega,by omega,by omega,by omega,?_⟩
        intro j hj
        have step := (sep (k+j) (by change k+j < limbs x; omega)).2
        change a.value+32+8*(k+j)+8 ≤ b.value ∨
          b.value+(32+8*limbs y) ≤ a.value+32+8*(k+j) at step
        dsimp only
        omega
      · change Digits m ((UInt32.ofNat a.value).toNat+32) (k+limbs y) x
        rwa [eq,aEq]
      · change Digits m (p.rhs.toNat+32) (limbs y) y
        rwa [bEq]
      · change x < radix^(k+limbs y)
        rw [eq]
        exact (naturalLimbs_pow_bounds x (by omega)).2
      · change x / radix^(k+1) < y
        rw [count]
        exact prefix_lt large order
      · exact (naturalLimbs_pow_bounds y (by omega)).2

end FirTalos.Binary.NatDivLinked
