import FirTalos.Binary.NatDivMake

/-! # Fresh result buffers for the copy, short-division and single-limb loops -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivLinked
open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Linking FirTalos.Linking.NatMulDiv
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivMemory (Digits)
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open private agrees from FirTalos.Binary.NatDivAllocated
open private read_other from FirTalos.Binary.NatDivUnload

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat}
  {host : Store Host} {st next : Store Unit} {a b : Word32} {t : MemoryState}
  {x y z i : Nat} {Q : Assertion Unit} {rest : Program} {ls : Locals}
  {m : Mem} {out : UInt32}

structure Buffer (m : Mem) (out : UInt32) (z : Nat) : Prop where
  size : out.toNat + 32 + 8*limbs z ≤ UInt32.size
  room : out.toNat + 32 + 8*limbs z ≤ m.pages * 65536

structure Operand (m : Mem) (a : Word32) (x : Nat) : Prop where
  size : a.value+32+8*limbs x ≤ UInt32.size
  room : a.value+32+8*limbs x ≤ m.pages*65536
  words : Digits m (a.value+32) (limbs x) x

theorem operand (mem : ResidentMemoryRel t m) (rep : NaturalRep t a x) (large : 2^31 ≤ x) :
    Operand m a x := by
  cases rep with
  | immediate small => unfold maxImmediatePayload at small; omega
  | heap hdr adm =>
    obtain ⟨sz,cap,d⟩ := admitted mem mem.size_le adm
    exact ⟨sz,cap,d⟩

theorem count_lt (mem : ResidentMemoryRel t m) (rep : NaturalRep t a x) :
    limbs x < 536870908 := by
  cases rep with
  | immediate small =>
    have lt : x < UInt64.size := Nat.lt_of_le_of_lt small (by decide)
    rw [limbs, naturalLimbs, dite_eq_left lt]
    exact (by decide : 1 < 536870908)
  | heap hdr adm =>
    have sz := (admitted mem mem.size_le adm).1
    have := adm.addressBase
    unfold heapBase at this
    unfold UInt32.size at sz
    omega

theorem count_mono {x z : Nat} (le : z ≤ x) : limbs z ≤ limbs x := by
  have lg : z.log2 ≤ x.log2 := by
    by_cases zero : z = 0
    · simp [zero]
    exact (Nat.le_log2 (by omega : x ≠ 0)).mpr ((Nat.log2_self_le zero).trans le)
  rw [limbs, limbs, NatShortDivision.limb_count, NatShortDivision.limb_count]
  omega

def Preserved (m : Mem) (out : UInt32) (z : Nat) (a : Word32) (x : Nat) :=
  2^31 ≤ x → Operand m a x ∧ Apart (UInt32.ofNat a.value) (limbs x) out z

theorem preserved (mem : ResidentMemoryRel t st.mem) (rep : NaturalRep t a x)
    (pages : st.mem.pages ≤ next.mem.pages)
    (keep : 2^31 ≤ x → Agrees st.mem next.mem (UInt32.ofNat a.value) (limbs x) ∧
        Apart (UInt32.ofNat a.value) (limbs x) out z)
    (room : out.toNat+32+8*limbs z ≤ UInt32.size) :
    Preserved (header next.mem out z) out z a x := by
  intro big
  obtain ⟨ag,sep⟩ := keep big
  obtain ⟨sz,cap,d⟩ := operand mem rep big
  have eq := UInt32.toNat_ofNat_of_lt' a.isLt
  have same : (header next.mem out z).pages = next.mem.pages := by simp [header]
  refine ⟨⟨sz, by rw [same]; exact cap.trans (Nat.mul_le_mul_right _ pages), ?_⟩,sep⟩
  rw [← eq]
  exact agrees ag sep room (by rwa [eq]) (by rwa [eq])

theorem during_fill (buf : Buffer m out z) (keep : Preserved m out z a x)
    (big : 2^31 ≤ x) (le : i ≤ limbs z) : Operand (fill out z m i) a x := by
  obtain ⟨⟨sz,cap,d⟩,sep⟩ := keep big
  unfold Apart at sep
  rw [UInt32.toNat_ofNat_of_lt' a.isLt] at sep
  refine ⟨sz,by rwa [pages],?_⟩
  intro j hj
  have bound := buf.size
  induction i with
  | zero => exact d j hj
  | succ i ih =>
    rw [fill, read_other, ih (by omega)]
    unfold ptr
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

/-- All three remaining allocating loops start with the same header and
finish with the canonical limb sequence. -/
theorem buffer_wp (H : Allocators sm n g) (sv : StoreView start g host st)
    (base : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (large : 2^31 ≤ z) (le : z ≤ x)
    (values : ls.values = NatDivWide.args z)
    (k : Outcome H host st a b x y z Q)
    (write : ∀ (next : Store Unit) (out : UInt32), Buffer next.mem out z →
      Preserved next.mem out z a x → Preserved next.mem out z b y →
      Q (.Return {next with mem := fill out z next.mem (limbs z)} [.i32 out]) →
      wp n rest Q next {ls with values := [.i32 out]} {}) :
    wp n (.call H.big :: rest) Q st ls {} := by
  have safe := Nat.lt_of_le_of_lt (count_mono le) (count_lt mem left)
  rw [Outcome, ite_eq_right (Nat.not_lt.mpr large)] at k
  rcases k with ⟨t,out,pages,L,R,_,bound,cap,run,ok⟩ | ⟨miss,room,accept⟩
  · have big := bigNaturalAllocate_runs_of_alloc (tail := []) H.rawAt H.bigAdapted H.bigLocal
      H.bigInstalled safe run (by unfold headerBytes wasmPageBytes; omega) (by unfold headerBytes; omega)
    change TerminatesWith {} n H.big st (NatDivWide.args z)
      (fun s vs => s = {t with mem := header t.mem out z} ∧ vs = [.i32 out]) at big
    rw [← values] at big
    apply wp_call_tw big
    rintro _ _ ⟨rfl,rfl⟩
    apply write _ _ ⟨bound,by simp only [header,writeHeader32,Mem.write32]; exact cap⟩
      (preserved mem left pages L bound) (preserved mem right pages R bound)
    change Q (.Return {t with mem := fill out z (header t.mem out z) (limbs z)} [.i32 out])
    rwa [fill_header _ _ _ bound]
  · have trap := bigNaturalAllocate_runs_oom_alloc (tail := []) sv base H.rawAdapted H.rawLocal
      H.rawInstalled H.memory32 H.rawAt H.bigAdapted H.bigLocal H.bigInstalled safe miss room
    apply wp_call_trap _ accept
    rw [values]
    exact trap

end FirTalos.Binary.NatDivLinked
