import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointNatBitwise
import FirTalos.Binary.JointStringPosRawAlloc
import FirTalos.Binary.LinkerNatAddSubAlloc

/-!
# Allocating Joint-Table Entry for Arbitrary-Precision `Nat.shiftLeft` over `tableHostIn`

Constructs the complete, unconditional `HelperEntry tablePrimitives tableHostIn` for
`Nat.shiftLeft` (`FirTalos.Linking.Joint.NatShiftLeft.entry`), with ZERO argument
conditions in `covers` and ZERO extra premises, covering both observing and bounded
execution modes (`JointTable.Mode`) across:

- `x = 0`: immediate `0` in zero allocations (even for huge shift counts `y ≥ 2^35`),
- `y = 0` with immediate `x`: returns `x` in zero allocations,
- `x > 0` with `y ≥ 2^35` or result limb count `≥ 536870908`: marked OOM trap
  (`setFrontierStore b g oomFrontierMark` `"unreachable"`), matching `tableHostIn`,
- 1-limb results (`x <<< y < 2^64`): immediate via `makeNatural`, 40-byte reuse/bump
  allocation (including fresh copy for heap `x <<< 0`), or marked OOM,
- multi-limb results (`2 ≤ count < 536870908`): single exact-size `bigAllocate` +
  zero-limb loop + streaming shift loop + optional top-carry store, with zero
  temporary heap allocations and zero operand aliasing.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatShiftLeft

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.Joint.NatBitwise
open FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (oomTrapFunction oomTrapName oomFrontierMark)

open private requiredHelpers shiftLeftLimbs leftCarry loadNaturalLimb limbAddress
  allocateNaturalLimbs returnNatural64 asNaturalObject validateInputs returnImmediate
  naturalCount leftParam rightParam leftCountLocal rightCountLocal indexLocal
  partIndexLocal partCountLocal countLocal rawLocal shiftBits raw64Local shiftCarry
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private natPair_external_host bounded_contradicts_oom
  natArith_present_nonempty natArith_required_names
  callee_mem_of_valid kept_decode_same callIndex_of_mem_name
  bigCoreHelpers numericCoreHelpers compiled_bigCore_ships compiled_numericCore_ships
  writeHeader32_outside_block unpack_natPair_return unpack_natPair_trap naturalLimbAt_toNat
  from FirTalos.Binary.JointNatBitwise
open private oomTrap_in_linked from FirTalos.Binary.JointStringPosRawAlloc

/-! ## Section 1: Host Side (`ShiftLeft.Typed`, `ShiftLeft.served`) -/

section HostSide

/-- Source declaration signature for `Nat.shiftLeft`: two lent objects, returns an owned object. -/
def ShiftLeft.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.shiftLeft ∧ TwoObjects m n

/-- Complete host-side `Served` proof for `Nat.shiftLeft` over `tableHostIn`. -/
theorem ShiftLeft.served : Served tablePrimitives tableHostIn ShiftLeft.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.shiftLeft) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

end HostSide

/-! ## Section 2: Linker Installation (`shiftLeftInstalled`, `ShiftLeftCoreInstalled`) -/

section LinkerShipping

/-- Direct out-of-line installation proof for `ResidentNatArithmetic.shiftLeftFunction`. -/
def shiftLeftInstalled : HelperInstalled (· = .declaration ``Nat.shiftLeft)
    (fun _ _ p fs => p = [.call (.declaration ResidentNatArithmetic.shiftLeftFunction.name)] ∧
      fs = [ResidentNatArithmetic.shiftLeftFunction]) :=
  arithmeticDirectInstalled _ _ (.inr (.inl rfl)) rfl (by
    intro m out ok enabled
    have nonempty := natArith_present_nonempty
      (by simp [ResidentNatArithmetic.externalDeclarations]) enabled
    have mem := (natArithmetic_step_installs ok).2.2 enabled |>.1
    refine ⟨⟨_, mem, .refl _⟩, natShiftLeft_invariants.settled, ?_, natShiftLeft_invariants.helper, by decide⟩
    exact natShiftLeft_callees.imp (fun nm hNm => by
      refine natArith_required_names (CompiledAbi.mapError_ok ok) nonempty ?_
      rcases hNm with rfl | rfl | rfl | rfl <;> simp [requiredHelpers]) _)

/-- Exact installed helper bundle reachable from `ResidentNatArithmetic.shiftLeftFunction`. -/
structure ShiftLeftCoreInstalled (sm : FwModule) (n : Wasm.Module) (g : Nat) where
  closed : n.imports = []
  memory32 : n.memIs64 = false
  core : NatCoreInstalled sm n
  oneLimbIdx : Nat
  allocIdx : Nat
  bigAllocIdx : Nat
  oomIdx : Nat
  oneLimbFn : Wasm.Function
  allocFn : Wasm.Function
  bigAllocFn : Wasm.Function
  oomFn : Wasm.Function
  oneLimbFound : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx
  allocFound : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx
  bigAllocFound : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some bigAllocIdx
  oomFound : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx
  oneLimbAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok oneLimbFn
  allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok allocFn
  bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok bigAllocFn
  oomAdapted : FirTalos.function sm (oomTrapFunction g) = .ok oomFn
  oneLimbAt : n.funcs[oneLimbIdx]? = some oneLimbFn
  allocAt : n.funcs[allocIdx]? = some allocFn
  bigAllocAt : n.funcs[bigAllocIdx]? = some bigAllocFn
  oomAt : n.funcs[oomIdx]? = some oomFn

private theorem shiftLeftCoreInstalled_of_mem {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName)
    (hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName)
    (hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName)
    (hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName) :
    Nonempty (ShiftLeftCoreInstalled art.linked (translated art.linked rows) g) := by
  have hKeptNum := compiled_numericCore_ships compiled
  have hKeptBig := compiled_bigCore_ships compiled
  obtain ⟨allocIdx, allocFn, hAllocCall, _, hAllocAdapt, hAllocAt⟩ :=
    decoded_func_of_mem d frontier.allocator
  obtain ⟨mnIdx, mnAct, mnFn, hMnMem, hMnSame, hMnCall, hMnAdapt, hMnAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.makeNaturalFunction) (by simp [numericCoreHelpers]) hMN
  have hOneThere : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.allocateOneLimbName :=
    callee_mem_of_valid d.valid d.closed hMnMem (hMnSame.body ▸ (by decide +kernel))
  obtain ⟨oneIdx, oneAct, oneFn, _, hOneSame, hOneCall, hOneAdapt, hOneAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.allocateOneLimbFunction) (by simp [numericCoreHelpers]) hOneThere
  obtain ⟨vnIdx, vnAct, vnFn, hVnMem, hVnSame, hVnCall, hVnAdapt, hVnAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateNaturalFunction) (by simp [bigCoreHelpers]) hVN
  have hVC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateCommonName :=
    callee_mem_of_valid d.valid d.closed hVnMem (hVnSame.body ▸ (by decide +kernel))
  have hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName :=
    callee_mem_of_valid d.valid d.closed hVnMem (hVnSame.body ▸ (by decide +kernel))
  have hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName :=
    callee_mem_of_valid d.valid d.closed hVnMem (hVnSame.body ▸ (by decide +kernel))
  obtain ⟨vcIdx, vcAct, vcFn, _, hVcSame, hVcCall, hVcAdapt, hVcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateCommonFunction) (by simp [bigCoreHelpers]) hVC
  obtain ⟨ncIdx, ncAct, ncFn, _, hNcSame, hNcCall, hNcAdapt, hNcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalCountFunction) (by simp [bigCoreHelpers]) hNC
  obtain ⟨nlIdx, nlAct, nlFn, _, hNlSame, hNlCall, hNlAdapt, hNlAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalLowFunction) (by simp [bigCoreHelpers]) hNL
  obtain ⟨nhIdx, nhAct, nhFn, _, hNhSame, hNhCall, hNhAdapt, hNhAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalHighFunction) (by simp [bigCoreHelpers]) hNH
  obtain ⟨baIdx, baAct, baFn, hBaMem, hBaSame, hBaCall, hBaAdapt, hBaAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.allocateFunction) (by simp [bigCoreHelpers]) hBA
  have hOomThere : ∃ h ∈ art.linked.functions, h.name = ResidentAllocator.oomTrapName :=
    callee_mem_of_valid d.valid d.closed hBaMem (hBaSame.body ▸ (by decide +kernel))
  have hOomMem : ResidentAllocator.oomTrapFunction g ∈ art.linked.functions :=
    oomTrap_in_linked compiled d.valid frontier hOomThere
  obtain ⟨oomIdx, oomFn, hOomCall, _, hOomAdapt, hOomAt⟩ :=
    decoded_func_of_mem d hOomMem
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    unfold Wasm.Module.memIs64 translated
    cases art.linked.memory <;> rfl
  let hCore : NatCoreInstalled art.linked (translated art.linked rows) := {
    validateCommonIdx := vcIdx, validateNaturalIdx := vnIdx,
    naturalCountIdx := ncIdx, naturalLowIdx := nlIdx, naturalHighIdx := nhIdx,
    makeNaturalIdx := mnIdx,
    validateCommonActual := vcAct, validateNaturalActual := vnAct,
    naturalLowActual := nlAct, naturalHighActual := nhAct,
    validateCommonFn := vcFn, validateNaturalFn := vnFn,
    naturalCountFn := ncFn, naturalLowFn := nlFn, naturalHighFn := nhFn,
    makeNaturalFn := mnFn,
    validateCommonSame := hVcSame, validateNaturalSame := hVnSame,
    naturalLowSame := hNlSame, naturalHighSame := hNhSame,
    validateCommonFound := hVcCall, validateNaturalFound := hVnCall,
    naturalCountFound := hNcCall, naturalLowFound := hNlCall, naturalHighFound := hNhCall,
    makeNaturalFound := hMnCall,
    validateCommonAdapted := hVcAdapt, validateNaturalAdapted := hVnAdapt,
    naturalCountAdapted := naturalCount_adapt_of_same hNcSame hNcAdapt,
    naturalLowAdapted := hNlAdapt, naturalHighAdapted := hNhAdapt,
    makeNaturalAdapted := makeNatural_adapt_of_same hMnSame hMnAdapt,
    validateCommonNotImp := by simp [hClosed], validateNaturalNotImp := by simp [hClosed],
    naturalCountNotImp := by simp [hClosed], naturalLowNotImp := by simp [hClosed],
    naturalHighNotImp := by simp [hClosed], makeNaturalNotImp := by simp [hClosed],
    validateCommonAt := by simpa [hClosed] using hVcAt,
    validateNaturalAt := by simpa [hClosed] using hVnAt,
    naturalCountAt := by simpa [hClosed] using hNcAt,
    naturalLowAt := by simpa [hClosed] using hNlAt,
    naturalHighAt := by simpa [hClosed] using hNhAt,
    makeNaturalAt := by simpa [hClosed] using hMnAt }
  exact ⟨{
    closed := hClosed, memory32 := hMem32, core := hCore,
    oneLimbIdx := oneIdx, allocIdx := allocIdx, bigAllocIdx := baIdx, oomIdx := oomIdx,
    oneLimbFn := oneFn, allocFn := allocFn, bigAllocFn := baFn, oomFn := oomFn,
    oneLimbFound := hOneCall, allocFound := hAllocCall,
    bigAllocFound := hBaCall, oomFound := hOomCall,
    oneLimbAdapted := allocateOneLimb_adapt_of_same hOneSame hOneAdapt,
    allocAdapted := hAllocAdapt,
    bigAllocAdapted := bigAllocate_adapt_of_same hBaSame hBaAdapt,
    oomAdapted := hOomAdapt,
    oneLimbAt := hOneAt, allocAt := hAllocAt, bigAllocAt := hBaAt, oomAt := hOomAt }⟩

private theorem shiftLeftCore_validateNatural {host : Type} {sm : FwModule} {n : Wasm.Module}
    {env : Wasm.HostEnv host} {g : Nat} (inst : ShiftLeftCoreInstalled sm n g)
    {t : MemoryState} {store : Store host} {w : Word32} {v : Nat} {tail : List Wasm.Value}
    (hMem : ResidentMemoryRel t store.mem) (hRep : NaturalRep t w v) :
    Wasm.TerminatesWith env n inst.core.validateNaturalIdx store (.i32 (UInt32.ofNat w.value) :: tail)
      (fun final values => final = store ∧ values = tail) :=
  inst.core.validateNatural hMem hRep

private theorem shiftLeftCore_naturalCount {host : Type} {sm : FwModule} {n : Wasm.Module}
    {env : Wasm.HostEnv host} {g : Nat} (inst : ShiftLeftCoreInstalled sm n g)
    {t : MemoryState} {store : Store host} {w : Word32} {v : Nat} {tail : List Wasm.Value}
    (hMem : ResidentMemoryRel t store.mem) (hRep : NaturalRep t w v) :
    Wasm.TerminatesWith env n inst.core.naturalCountIdx store (.i32 (UInt32.ofNat w.value) :: tail)
      (fun final values => final = store ∧
        values = .i32 (UInt32.ofNat (naturalLimbs v).length) :: tail) :=
  inst.core.naturalCount hMem hRep

private theorem shiftLeftCore_makeNatural_immediate {host : Type} {sm : FwModule} {n : Wasm.Module}
    {env : Wasm.HostEnv host} {g : Nat} (inst : ShiftLeftCoreInstalled sm n g)
    {store : Store host} {v : Nat} (hv : v ≤ maxImmediatePayload) {tail : List Wasm.Value} :
    Wasm.TerminatesWith env n inst.core.makeNaturalIdx store
      (.i32 0 :: .i32 (UInt32.ofNat v) :: tail)
      (fun final values => final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate v hv).value) :: tail) :=
  inst.core.makeNatural_immediate hv

end LinkerShipping

/-! ## Section 3: Pure Limb Arithmetic for Arbitrary-Precision Left Shift -/

section ShiftLimbArith

/-- Carry bits shifted out of a 64-bit limb `u` by `r < 64` bits. -/
private def shiftCarry64 (r : Nat) (u : UInt64) : UInt64 :=
  if r = 0 then 0 else u >>> UInt64.ofNat (64 - r)

/-- Streaming 64-bit limb shift with incoming carry. -/
private def shiftedLimbsAux (r : Nat) (carry : UInt64) : List UInt64 → List UInt64
  | [] => []
  | u :: rest =>
    ((u <<< UInt64.ofNat r) ||| carry) :: shiftedLimbsAux r (shiftCarry64 r u) rest

/-- Shifted main limbs (same length as input `xs`) starting from zero carry. -/
private def shiftedLimbs (r : Nat) (xs : List UInt64) : List UInt64 :=
  shiftedLimbsAux r 0 xs

private theorem shiftedLimbsAux_length (r : Nat) (carry : UInt64) (xs : List UInt64) :
    (shiftedLimbsAux r carry xs).length = xs.length := by
  induction xs generalizing carry with
  | nil => rfl
  | cons u rest ih => simp [shiftedLimbsAux, ih]

private theorem shiftedLimbs_length (r : Nat) (xs : List UInt64) :
    (shiftedLimbs r xs).length = xs.length := shiftedLimbsAux_length r 0 xs

private theorem shiftCarry64_toNat {r : Nat} (hr : r < 64) (u : UInt64) :
    (shiftCarry64 r u).toNat = (u.toNat * 2 ^ r) / 2 ^ 64 := by
  unfold shiftCarry64
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, UInt64.toNat_zero, Nat.pow_zero, Nat.mul_one]
    exact (Nat.div_eq_of_lt u.toNat_lt).symm
  · simp only [hr0, ↓reduceIte]
    have h64r : 64 - r < 64 := by omega
    have hLt64 : 64 - r < UInt64.size := Nat.lt_trans h64r (by decide)
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hLt64, Nat.mod_eq_of_lt h64r,
      Nat.shiftRight_eq_div_pow]
    have hPow : 2 ^ 64 = 2 ^ (64 - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
    rw [hPow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos r)]

private theorem shiftCarry64_lt {r : Nat} (hr : r < 64) (u : UInt64) :
    (shiftCarry64 r u).toNat < 2 ^ r := by
  rw [shiftCarry64_toNat hr]
  have hu : u.toNat < 2 ^ 64 := u.toNat_lt
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr
    (by rw [Nat.mul_comm (2 ^ r)]; exact Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos r))

private theorem shl_or_carry_toNat {r : Nat} (hr : r < 64) (u carry : UInt64)
    (hc : carry.toNat < 2 ^ r) :
    ((u <<< UInt64.ofNat r) ||| carry).toNat = (u.toNat * 2 ^ r + carry.toNat) % 2 ^ 64 := by
  have hLt64 : r < UInt64.size := Nat.lt_trans hr (by decide)
  have hShl : (u <<< UInt64.ofNat r).toNat = (u.toNat * 2 ^ r) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' hLt64, Nat.mod_eq_of_lt hr, Nat.shiftLeft_eq]
  have hDiv : 2 ^ r ∣ (u <<< UInt64.ofNat r).toNat := by
    rw [hShl]
    have hPow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hPow]
    exact Nat.dvd_mod_iff (Nat.dvd_mul_right (2 ^ r) _) |>.mpr (Nat.dvd_mul_left (2 ^ r) _)
  obtain ⟨q, hq⟩ := hDiv
  have hOrEq : ((u <<< UInt64.ofNat r) ||| carry).toNat = (u <<< UInt64.ofNat r).toNat + carry.toNat := by
    rw [UInt64.toNat_or, hq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add q hc i, Nat.mul_comm (2 ^ r) q,
      Nat.testBit_mul_two_pow]
    by_cases hi : i < r
    · have hFalse : ¬ (r ≤ i) := by omega
      simp [hi, hFalse]
    · have hGe : r ≤ i := Nat.le_of_not_lt hi
      have hCLt : carry.toNat < 2 ^ i := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hGe)
      simp [hi, hGe, Nat.testBit_lt_two_pow hCLt]
  rw [hOrEq, hShl]
  have hModLe : (u.toNat * 2 ^ r) % 2 ^ 64 + carry.toNat < 2 ^ 64 := by
    have hPow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hShl] at hq
    have hQLt : q < 2 ^ (64 - r) := by
      have hLt : (u.toNat * 2 ^ r) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      rw [hq, hPow] at hLt
      exact Nat.lt_of_mul_lt_mul_left hLt
    have hQLe : q + 1 ≤ 2 ^ (64 - r) := hQLt
    have hMulLe : 2 ^ r * q + 2 ^ r ≤ 2 ^ 64 := by
      calc 2 ^ r * q + 2 ^ r = 2 ^ r * (q + 1) := by ring
        _ ≤ 2 ^ r * 2 ^ (64 - r) := Nat.mul_le_mul_left _ hQLe
        _ = 2 ^ 64 := hPow.symm
    omega
  have hCong : (u.toNat * 2 ^ r + carry.toNat) % 2 ^ 64 =
      ((u.toNat * 2 ^ r) % 2 ^ 64 + carry.toNat) % 2 ^ 64 := by
    simp [Nat.add_mod]
  rw [hCong, Nat.mod_eq_of_lt hModLe]

private theorem naturalLimbs_of_limbsValue_pos (ls : List UInt64)
    (hNe : ls ≠ []) (hLast : ls.getLast hNe ≠ 0) :
    naturalLimbs (naturalLimbsValue ls) = ls := by
  induction ls with
  | nil => contradiction
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [naturalLimbsValue, Nat.mul_zero, Nat.add_zero]
      unfold naturalLimbs
      rw [dite_eq_left u.toNat_lt, UInt64.ofNat_toNat]
    | cons v rest' =>
      have hNeRest : v :: rest' ≠ [] := List.cons_ne_nil _ _
      have hLastRest : (v :: rest').getLast hNeRest ≠ 0 := by
        simpa [List.getLast_cons hNeRest] using hLast
      have hRestPos : 0 < naturalLimbsValue (v :: rest') := by
        by_contra hZ
        have h0 : naturalLimbsValue (v :: rest') = 0 := by omega
        have hEq := ih hNeRest hLastRest
        rw [h0] at hEq
        have hNat0 : naturalLimbs 0 = [0] := by unfold naturalLimbs; rw [dite_eq_left (by decide)]; rfl
        rw [hNat0] at hEq
        have hLast0 : (v :: rest').getLast hNeRest = 0 := by
          have : ([0] : List UInt64).getLast (by simp) = 0 := rfl
          cases hEq; exact this
        exact hLastRest hLast0
      have hBig : ¬ (naturalLimbsValue (u :: v :: rest') < UInt64.size) := by
        rw [naturalLimbsValue]
        have hGe : UInt64.size ≤ UInt64.size * naturalLimbsValue (v :: rest') :=
          Nat.le_mul_of_pos_right UInt64.size hRestPos
        omega
      have hMod : naturalLimbsValue (u :: v :: rest') % UInt64.size = u.toNat := by
        simp only [naturalLimbsValue]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.toNat_lt]
      have hDiv : naturalLimbsValue (u :: v :: rest') / UInt64.size = naturalLimbsValue (v :: rest') := by
        simp only [naturalLimbsValue]
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < UInt64.size), Nat.div_eq_of_lt u.toNat_lt, Nat.zero_add]
      unfold naturalLimbs
      rw [dite_eq_right hBig, hMod, UInt64.ofNat_toNat, hDiv, ih hNeRest hLastRest]

private theorem naturalLimbsValue_replicate_zero (q : Nat) (ls : List UInt64) :
    naturalLimbsValue (List.replicate q 0 ++ ls) = naturalLimbsValue ls * (2 ^ 64) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [List.replicate_succ, List.cons_append, naturalLimbsValue, UInt64.toNat_zero,
      Nat.zero_add, ih, Nat.pow_succ]
    change (2 ^ 64) * (naturalLimbsValue ls * (2 ^ 64) ^ q) = _
    ring

private theorem shiftedLimbsAux_value {r : Nat} (hr : r < 64) (xs : List UInt64)
    (hNe : xs ≠ []) (carry : UInt64) (hc : carry.toNat < 2 ^ r) :
    let topCarry := shiftCarry64 r (xs.getLast hNe)
    naturalLimbsValue (shiftedLimbsAux r carry xs ++ if topCarry = 0 then [] else [topCarry]) =
      naturalLimbsValue xs * 2 ^ r + carry.toNat := by
  induction xs generalizing carry with
  | nil => contradiction
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton, shiftedLimbsAux, List.cons_append, List.nil_append,
        naturalLimbsValue, Nat.mul_zero, Nat.add_zero]
      have hHead := shl_or_carry_toNat hr u carry hc
      have hTop := shiftCarry64_toNat hr u
      by_cases hC0 : shiftCarry64 r u = 0
      · simp only [hC0, ↓reduceIte, naturalLimbsValue, Nat.mul_zero, Nat.add_zero, hHead]
        have hDiv0 : (u.toNat * 2 ^ r) / 2 ^ 64 = 0 := by rw [← hTop, hC0]; rfl
        have hLt64 : u.toNat * 2 ^ r < 2 ^ 64 := (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 64)).mp hDiv0
        have hSumLt : u.toNat * 2 ^ r + carry.toNat < 2 ^ 64 := by
          have hPow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← Nat.pow_add]; congr 1; omega
          have hULt : u.toNat < 2 ^ (64 - r) := by
            rw [hPow, Nat.mul_comm] at hLt64
            exact Nat.lt_of_mul_lt_mul_left hLt64
          have hULe : u.toNat + 1 ≤ 2 ^ (64 - r) := hULt
          have hMulLe : u.toNat * 2 ^ r + 2 ^ r ≤ 2 ^ 64 := by
            calc u.toNat * 2 ^ r + 2 ^ r = (u.toNat + 1) * 2 ^ r := by ring
              _ ≤ 2 ^ (64 - r) * 2 ^ r := Nat.mul_le_mul_right _ hULe
              _ = 2 ^ 64 := by rw [Nat.mul_comm]; exact hPow.symm
          omega
        exact Nat.mod_eq_of_lt hSumLt
      · simp only [hC0, ↓reduceIte, naturalLimbsValue, Nat.mul_zero, Nat.add_zero, hHead]
        change (u.toNat * 2 ^ r + carry.toNat) % 2 ^ 64 + 2 ^ 64 * (shiftCarry64 r u).toNat = _
        rw [hTop]
        have hDivEq : (u.toNat * 2 ^ r + carry.toNat) / 2 ^ 64 = (u.toNat * 2 ^ r) / 2 ^ 64 := by
          have hPow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← Nat.pow_add]; congr 1; omega
          have hModLe : (u.toNat * 2 ^ r) % 2 ^ 64 + carry.toNat < 2 ^ 64 := by
            have hDvd : 2 ^ r ∣ (u.toNat * 2 ^ r) % 2 ^ 64 := by
              rw [hPow]
              exact Nat.dvd_mod_iff (Nat.dvd_mul_right (2 ^ r) _) |>.mpr (Nat.dvd_mul_left (2 ^ r) _)
            obtain ⟨q, hq⟩ := hDvd
            have hLt : 2 ^ r * q < 2 ^ r * 2 ^ (64 - r) := by
              rw [← hq, ← hPow]; exact Nat.mod_lt _ (by decide)
            have hQLt : q < 2 ^ (64 - r) := Nat.lt_of_mul_lt_mul_left hLt
            have hMulLe : 2 ^ r * q + 2 ^ r ≤ 2 ^ 64 := by
              calc 2 ^ r * q + 2 ^ r = 2 ^ r * (q + 1) := by ring
                _ ≤ 2 ^ r * 2 ^ (64 - r) := Nat.mul_le_mul_left _ hQLt
                _ = 2 ^ 64 := hPow.symm
            omega
          have hDecomp : u.toNat * 2 ^ r = 2 ^ 64 * ((u.toNat * 2 ^ r) / 2 ^ 64) + (u.toNat * 2 ^ r) % 2 ^ 64 :=
            (Nat.div_add_mod _ _).symm
          have hSumDecomp : u.toNat * 2 ^ r + carry.toNat =
              ((u.toNat * 2 ^ r) % 2 ^ 64 + carry.toNat) + 2 ^ 64 * ((u.toNat * 2 ^ r) / 2 ^ 64) := by omega
          rw [hSumDecomp, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 64),
            Nat.div_eq_of_lt hModLe, Nat.zero_add]
        rw [← hDivEq, Nat.add_comm]
        exact Nat.div_add_mod (u.toNat * 2 ^ r + carry.toNat) (2 ^ 64)
    | cons v rest' =>
      have hNeRest : v :: rest' ≠ [] := List.cons_ne_nil _ _
      dsimp only
      rw [shiftedLimbsAux, List.cons_append, naturalLimbsValue, List.getLast_cons hNeRest]
      have hIH := ih hNeRest (shiftCarry64 r u) (shiftCarry64_lt hr u)
      dsimp only at hIH
      rw [hIH, shl_or_carry_toNat hr u carry hc, shiftCarry64_toNat hr u]
      have hSz : UInt64.size = 2 ^ 64 := rfl
      rw [hSz]
      have hDivEq : (u.toNat * 2 ^ r + carry.toNat) / 2 ^ 64 = (u.toNat * 2 ^ r) / 2 ^ 64 := by
        have hPow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← Nat.pow_add]; congr 1; omega
        have hModLe : (u.toNat * 2 ^ r) % 2 ^ 64 + carry.toNat < 2 ^ 64 := by
          have hDvd : 2 ^ r ∣ (u.toNat * 2 ^ r) % 2 ^ 64 := by
            rw [hPow]
            exact Nat.dvd_mod_iff (Nat.dvd_mul_right (2 ^ r) _) |>.mpr (Nat.dvd_mul_left (2 ^ r) _)
          obtain ⟨q, hq⟩ := hDvd
          have hLt : 2 ^ r * q < 2 ^ r * 2 ^ (64 - r) := by
            rw [← hq, ← hPow]; exact Nat.mod_lt _ (by decide)
          have hQLt : q < 2 ^ (64 - r) := Nat.lt_of_mul_lt_mul_left hLt
          have hMulLe : 2 ^ r * q + 2 ^ r ≤ 2 ^ 64 := by
            calc 2 ^ r * q + 2 ^ r = 2 ^ r * (q + 1) := by ring
              _ ≤ 2 ^ r * 2 ^ (64 - r) := Nat.mul_le_mul_left _ hQLt
              _ = 2 ^ 64 := hPow.symm
          omega
        have hDecomp : u.toNat * 2 ^ r = 2 ^ 64 * ((u.toNat * 2 ^ r) / 2 ^ 64) + (u.toNat * 2 ^ r) % 2 ^ 64 :=
          (Nat.div_add_mod _ _).symm
        have hSumDecomp : u.toNat * 2 ^ r + carry.toNat =
            ((u.toNat * 2 ^ r) % 2 ^ 64 + carry.toNat) + 2 ^ 64 * ((u.toNat * 2 ^ r) / 2 ^ 64) := by omega
        rw [hSumDecomp, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 64),
          Nat.div_eq_of_lt hModLe, Nat.zero_add]
      have hDM := Nat.div_add_mod (u.toNat * 2 ^ r + carry.toNat) (2 ^ 64)
      rw [hDivEq] at hDM
      simp only [naturalLimbsValue, hSz]
      calc (u.toNat * 2 ^ r + carry.toNat) % 2 ^ 64 +
            2 ^ 64 * ((v.toNat + 2 ^ 64 * naturalLimbsValue rest') * 2 ^ r + (u.toNat * 2 ^ r) / 2 ^ 64)
          = (2 ^ 64 * ((u.toNat * 2 ^ r) / 2 ^ 64) + (u.toNat * 2 ^ r + carry.toNat) % 2 ^ 64) +
            2 ^ 64 * (v.toNat + 2 ^ 64 * naturalLimbsValue rest') * 2 ^ r := by ring
        _ = (u.toNat * 2 ^ r + carry.toNat) + 2 ^ 64 * (v.toNat + 2 ^ 64 * naturalLimbsValue rest') * 2 ^ r := by rw [hDM]
        _ = (u.toNat + 2 ^ 64 * (v.toNat + 2 ^ 64 * naturalLimbsValue rest')) * 2 ^ r + carry.toNat := by ring

private theorem shiftedLimbsAux_last_ne_zero {r : Nat} (hr : r < 64) (xs : List UInt64)
    (hNe : xs ≠ []) (hLast : xs.getLast hNe ≠ 0) (carry : UInt64) (hc : carry.toNat < 2 ^ r) :
    let topCarry := shiftCarry64 r (xs.getLast hNe)
    let out := shiftedLimbsAux r carry xs ++ if topCarry = 0 then [] else [topCarry]
    ∃ hOut : out ≠ [], out.getLast hOut ≠ 0 := by
  induction xs generalizing carry with
  | nil => contradiction
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton, shiftedLimbsAux] at hLast ⊢
      by_cases hC0 : shiftCarry64 r u = 0
      · simp only [hC0, ↓reduceIte, List.append_nil]
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        simp only [List.getLast_singleton]
        intro hZero
        have hToNat := shl_or_carry_toNat hr u carry hc
        rw [hZero, UInt64.toNat_zero] at hToNat
        have hDiv0 : (u.toNat * 2 ^ r) / 2 ^ 64 = 0 := by
          rw [← shiftCarry64_toNat hr u, hC0]; rfl
        have hLt64 : u.toNat * 2 ^ r < 2 ^ 64 :=
          (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 64)).mp hDiv0
        have hPow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← Nat.pow_add]; congr 1; omega
        have hULt : u.toNat < 2 ^ (64 - r) := by
          rw [hPow, Nat.mul_comm (2 ^ r)] at hLt64; exact Nat.lt_of_mul_lt_mul_right hLt64
        have hSumLt : u.toNat * 2 ^ r + carry.toNat < 2 ^ 64 := by
          have hMulLe : u.toNat * 2 ^ r + 2 ^ r ≤ 2 ^ 64 := by
            calc u.toNat * 2 ^ r + 2 ^ r = (u.toNat + 1) * 2 ^ r := by ring
              _ ≤ 2 ^ (64 - r) * 2 ^ r := Nat.mul_le_mul_right _ hULt
              _ = 2 ^ 64 := by rw [Nat.mul_comm]; exact hPow.symm
          omega
        rw [Nat.mod_eq_of_lt hSumLt] at hToNat
        have hUPos : 0 < u.toNat := by
          by_contra hUZ; exact hLast (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega))
        have hProdPos : 0 < u.toNat * 2 ^ r := Nat.mul_pos hUPos (Nat.two_pow_pos r)
        omega
      · simp only [hC0, ↓reduceIte, List.cons_append, List.nil_append]
        exact ⟨List.cons_ne_nil _ _, by simpa using hC0⟩
    | cons v rest' =>
      have hNeRest : v :: rest' ≠ [] := List.cons_ne_nil _ _
      have hLastRest : (v :: rest').getLast hNeRest ≠ 0 := by
        simpa [List.getLast_cons hNeRest] using hLast
      obtain ⟨hOutR, hLastR⟩ := ih hNeRest hLastRest (shiftCarry64 r u) (shiftCarry64_lt hr u)
      dsimp only
      rw [shiftedLimbsAux, List.cons_append, List.getLast_cons hNeRest]
      exact ⟨List.cons_ne_nil _ _, by rw [List.getLast_cons hOutR]; exact hLastR⟩

private theorem naturalLimbs_getLast_ne_zero {x : Nat} (hx : 0 < x) :
    (naturalLimbs x).getLast (naturalLimbs_ne_nil x) ≠ 0 := by
  have hPos := naturalLimbs_length_pos x
  have hLastEq : (naturalLimbs x).getLast (naturalLimbs_ne_nil x) =
      naturalLimbAt x ((naturalLimbs x).length - 1) := by
    unfold naturalLimbAt
    rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hLastEq]
  by_cases hLen1 : (naturalLimbs x).length = 1
  · have hLt := (naturalLimbs_length_eq_one_iff x).mp hLen1
    have hL : naturalLimbs x = [UInt64.ofNat x] := by
      unfold naturalLimbs; rw [dite_eq_left hLt]
    simp only [naturalLimbAt, hL, List.length_singleton, Nat.sub_self, List.getD_cons_zero]
    intro hZ
    have h0 := congrArg UInt64.toNat hZ
    rw [UInt64.toNat_ofNat_of_lt' hLt, UInt64.toNat_zero] at h0
    omega
  · have hGe2 : 2 ≤ (naturalLimbs x).length := by omega
    have hGe := naturalLimbs_ge_pow_pred x hGe2
    have hTop := naturalLimbAt_toNat x ((naturalLimbs x).length - 1)
    have hLt := naturalLimbs_lt_pow x
    have hPowEq : UInt64.size ^ (naturalLimbs x).length =
        UInt64.size ^ ((naturalLimbs x).length - 1) * UInt64.size := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hDivLt : x / UInt64.size ^ ((naturalLimbs x).length - 1) < UInt64.size :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < UInt64.size))).mpr
        (by rw [Nat.mul_comm, ← hPowEq]; exact hLt)
    have hDivPos : 0 < x / UInt64.size ^ ((naturalLimbs x).length - 1) :=
      (Nat.div_pos_iff).mpr ⟨Nat.pow_pos (by decide : 0 < UInt64.size), hGe⟩
    intro hZ
    have h0 := congrArg UInt64.toNat hZ
    rw [hTop, Nat.mod_eq_of_lt hDivLt, UInt64.toNat_zero] at h0
    omega

/-- Exact canonical 64-bit limbs of `x <<< y` for any nonzero `x : Nat` and arbitrary `y : Nat`. -/
theorem naturalLimbs_shiftLeft_exact {x y : Nat} (hx : 0 < x) :
    let top := naturalLimbAt x ((naturalLimbs x).length - 1)
    let topCarry := shiftCarry64 (y % 64) top
    naturalLimbs (x <<< y) =
      List.replicate (y / 64) 0 ++
        shiftedLimbs (y % 64) (naturalLimbs x) ++
        (if topCarry = 0 then [] else [topCarry]) := by
  set q := y / 64
  set r := y % 64
  have hr : r < 64 := Nat.mod_lt y (by decide)
  have hNeX : naturalLimbs x ≠ [] := naturalLimbs_ne_nil x
  have hLastX : (naturalLimbs x).getLast hNeX ≠ 0 := naturalLimbs_getLast_ne_zero hx
  have hTopEq : (naturalLimbs x).getLast hNeX = naturalLimbAt x ((naturalLimbs x).length - 1) := by
    have hPos := naturalLimbs_length_pos x
    unfold naturalLimbAt
    rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  set topCarry := shiftCarry64 r (naturalLimbAt x ((naturalLimbs x).length - 1))
  set tail := shiftedLimbs r (naturalLimbs x) ++ (if topCarry = 0 then [] else [topCarry])
  obtain ⟨hTailNe, hTailLast⟩ := shiftedLimbsAux_last_ne_zero hr (naturalLimbs x) hNeX hLastX 0 (Nat.two_pow_pos r)
  have hTailNe' : tail ≠ [] := by simpa [tail, shiftedLimbs, topCarry, hTopEq] using hTailNe
  have hTailLast' : tail.getLast hTailNe' ≠ 0 := by simpa [tail, shiftedLimbs, topCarry, hTopEq] using hTailLast
  have hFullNe : List.replicate q 0 ++ tail ≠ [] := by
    intro h; exact hTailNe' (List.append_eq_nil_iff.mp h).2
  have hFullLast : (List.replicate q 0 ++ tail).getLast hFullNe ≠ 0 := by
    rw [List.getLast_append_of_ne_nil _ hTailNe']; exact hTailLast'
  have hValTail : naturalLimbsValue tail = x * 2 ^ r := by
    have hV := shiftedLimbsAux_value hr (naturalLimbs x) hNeX 0 (Nat.two_pow_pos r)
    rw [naturalLimbs_value, UInt64.toNat_zero, Nat.add_zero] at hV
    simpa [tail, shiftedLimbs, topCarry, hTopEq] using hV
  have hValFull : naturalLimbsValue (List.replicate q 0 ++ tail) = x <<< y := by
    rw [naturalLimbsValue_replicate_zero, hValTail, Nat.shiftLeft_eq]
    have hy : y = 64 * q + r := by omega
    rw [hy, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ r)]
  rw [← hValFull, naturalLimbs_of_limbsValue_pos _ hFullNe hFullLast]
  simp [tail, List.append_assoc, topCarry, q, r]

theorem naturalLimbs_shiftLeft_length {x y : Nat} (hx : 0 < x) :
    let top := naturalLimbAt x ((naturalLimbs x).length - 1)
    let topCarry := shiftCarry64 (y % 64) top
    (naturalLimbs (x <<< y)).length =
      (naturalLimbs x).length + y / 64 + (if topCarry = 0 then 0 else 1) := by
  rw [naturalLimbs_shiftLeft_exact hx]
  simp only [List.length_append, List.length_replicate, shiftedLimbs_length]
  split <;> simp <;> omega

private theorem shiftedLimbsAux_getElem {r : Nat} (carry : UInt64) (xs : List UInt64) :
    ∀ i (hi : i < xs.length),
      let prevCarry : UInt64 :=
        if _h0 : i = 0 then carry else shiftCarry64 r (xs[i - 1]'(by omega))
      (shiftedLimbsAux r carry xs).take (i + 1) =
        (shiftedLimbsAux r carry xs).take i ++ [((xs[i] <<< UInt64.ofNat r) ||| prevCarry)] := by
  induction xs generalizing carry with
  | nil => intro i hi; cases hi
  | cons u rest ih =>
    intro i hi
    cases i with
    | zero => simp [shiftedLimbsAux]
    | succ k =>
      simp only [shiftedLimbsAux, List.take_succ_cons, List.cons_append]
      congr 1
      have hSub := ih (shiftCarry64 r u) k (by simpa using hi)
      cases k with
      | zero => simpa using hSub
      | succ k' => simpa using hSub

end ShiftLimbArith

/-! ## Section 4: Adapted Wasm Program & Complete Refinement (`shiftLeft_allocating_refines`) -/

section WasmRefinement

private def shiftLimbAddrProg (ptr idx : Nat) : Wasm.Program := [
  .localGet ptr, .const (UInt32.ofNat headerBytes), .add,
  .localGet idx, .const 3, .shl, .add]

private def shiftLoadLimbProg (ptr idx dest : Nat) : Wasm.Program := [
  .localGet ptr, .const 1, .and,
  .iff 0 0
    [.localGet ptr, .const 1, .shrU, .extendUI32, .localSet dest]
    (shiftLimbAddrProg ptr idx ++ [.load64 0, .localSet dest])]

private def shiftLeftCarryProg : Wasm.Program := [
  .localGet 9, .eqzI64,
  .iff 0 0 [.constI64 0, .localSet 11] [
    .localGet 10, .constI64 64, .localGet 9, .subI64, .shrUI64, .localSet 11]]

private def shiftLeftLimbsProg (cntIdx makeIdx bigAllocIdx : Nat) : Wasm.Program :=
  [.localGet 1, .call cntIdx, .localSet 3,
   .const 0, .localSet 4,
   .localGet 3, .const 1, .eq,
   .iff 0 0 (shiftLoadLimbProg 1 4 9) [.constI64 34359738368, .localSet 9],
   .localGet 9, .constI64 34359738368, .ltUI64,
   .iff 0 0 [.localGet 9, .constI64 6, .shrUI64, .wrapI64, .localSet 6]
     [.const 536870912, .localSet 6],
   .localGet 9, .constI64 63, .andI64, .localSet 9,
   .localGet 0, .call cntIdx, .localSet 2,
   .localGet 2, .const 1, .sub, .localSet 4] ++
  shiftLoadLimbProg 0 4 10 ++ shiftLeftCarryProg ++ [
   .localGet 2, .localGet 6, .add,
   .localGet 11, .eqzI64, .eqz, .add, .localSet 7,
   .localGet 7, .const 1, .eq,
   .iff 0 0 [
     .localGet 10, .localGet 9, .shlI64, .localSet 10,
     .localGet 10, .wrapI64,
     .localGet 10, .constI64 32, .shrUI64, .wrapI64,
     .call makeIdx, .extendUI32, .wrapI64, .ret] [],
   .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
   .localGet 7, .call bigAllocIdx, .localSet 8,
   .const 0, .localSet 5,
   .loop 0 0 [
     .localGet 5, .localGet 6, .ltU,
     .iff 0 0 (shiftLimbAddrProg 8 5 ++ [
       .constI64 0, .store64 0,
       .localGet 5, .const 1, .add, .localSet 5,
       .br 1]) []],
   .const 0, .localSet 4,
   .constI64 0, .localSet 11,
   .loop 0 0 (shiftLoadLimbProg 0 4 10 ++ shiftLimbAddrProg 8 5 ++ [
     .localGet 10, .localGet 9, .shlI64, .localGet 11, .orI64, .store64 0] ++
     shiftLeftCarryProg ++ [
     .localGet 5, .const 1, .add, .localSet 5,
     .localGet 4, .const 1, .add, .localSet 4,
     .localGet 4, .localGet 2, .ltU, .iff 0 0 [.br 1] []]),
   .localGet 11, .eqzI64,
   .iff 0 0 [] (shiftLimbAddrProg 8 5 ++ [.localGet 11, .store64 0]),
   .localGet 8, .extendUI32, .wrapI64, .ret]

private def shiftLeftFullProg (valIdx cntIdx makeIdx bigAllocIdx : Nat) : Wasm.Program := [
  .localGet 0, .call valIdx,
  .localGet 1, .call valIdx,
  .localGet 0, .const 1, .eq,
  .iff 0 0 [.const 1, .ret] [
    .localGet 1, .const 1, .eq, .localGet 0, .and,
    .iff 0 0 [.localGet 0, .ret] (shiftLeftLimbsProg cntIdx makeIdx bigAllocIdx)]]

mutual
private def adaptShlInstr (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : Fir.Wasm.Instruction → Option Wasm.Instruction
  | .i32Const _ v => some (.const v)
  | .i64Const _ v => some (.constI64 v)
  | .localGet fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localGetObject fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localSet fv => (FirTalos.findFVar? locals fv).map .localSet
  | .call (.declaration nm) => (calls.lookup nm).map .call
  | .i32Eqz => some .eqz
  | .i32Eq => some .eq
  | .i32LtU => some .ltU
  | .i32Add => some .add
  | .i32Sub => some .sub
  | .i32And => some .and
  | .i32Shl => some .shl
  | .i32ShrU => some .shrU
  | .i64Eqz => some .eqzI64
  | .i64LtU => some .ltUI64
  | .i64Sub => some .subI64
  | .i64And => some .andI64
  | .i64Or => some .orI64
  | .i64Shl => some .shlI64
  | .i64ShrU => some .shrUI64
  | .i64ExtendI32U _ => some .extendUI32
  | .i32WrapI64 _ => some .wrapI64
  | .i64Load _ off => some (.load64 off)
  | .i64Store _ off => some (.store64 off)
  | .block l body => (adaptShlInstrs locals calls (some l :: labels) body).map (.block 0 0)
  | .loop l body => (adaptShlInstrs locals calls (some l :: labels) body).map (.loop 0 0)
  | .ifElse t e =>
      match adaptShlInstrs locals calls (none :: labels) t,
            adaptShlInstrs locals calls (none :: labels) e with
      | some wt, some we => some (.iff 0 0 wt we)
      | _, _ => none
  | .br l => (FirTalos.findLabel? labels l).map .br
  | .ret => some .ret
  | _ => none

private def adaptShlInstrs (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match adaptShlInstr locals calls labels i, adaptShlInstrs locals calls labels is with
      | some w, some ws => some (w :: ws)
      | _, _ => none
end

private theorem lookup_mem_shl {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: xs, k, v, h => by
      simp only [List.lookup] at h
      by_cases hk : (k == a) = true
      · simp only [hk, Option.some.injEq] at h
        have ha : k = a := eq_of_beq hk
        subst ha; subst h; exact List.mem_cons_self
      · simp only [hk] at h
        exact List.mem_cons_of_mem _ (lookup_mem_shl xs k v h)

private theorem adaptShl_sound_aux {sm : FwModule} {f : FwFunction}
    {calls : List (Name × Nat)}
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2) :
    ∀ (sz : Nat),
      (∀ (i : Fir.Wasm.Instruction), sizeOf i ≤ sz → ∀ labels w,
        adaptShlInstr (f.params.toList ++ f.locals.toList) calls labels i = some w →
        FirTalos.instruction sm f labels i = .ok w) ∧
      (∀ (is : List Fir.Wasm.Instruction), sizeOf is ≤ sz → ∀ labels ws,
        adaptShlInstrs (f.params.toList ++ f.locals.toList) calls labels is = some ws →
        FirTalos.instructions sm f labels is = .ok ws)
  | 0 => ⟨fun i h => by cases i <;> simp at h, fun is h => by cases is <;> simp at h⟩
  | sz + 1 =>
    let ih := adaptShl_sound_aux hCalls sz
    ⟨fun i hSz labels w h => by
      cases i with
      | i32Const _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Const _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | localGet _ =>
        simp only [adaptShlInstr, Option.map_eq_some_iff] at h
        obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
      | localGetObject _ =>
        simp only [adaptShlInstr, Option.map_eq_some_iff] at h
        obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
      | localSet _ =>
        simp only [adaptShlInstr, Option.map_eq_some_iff] at h
        obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
      | call target =>
        cases target with
        | declaration nm =>
          simp only [adaptShlInstr, Option.map_eq_some_iff] at h
          obtain ⟨idx, hLk, rfl⟩ := h
          have hMem := lookup_mem_shl calls nm idx hLk
          simp [FirTalos.instruction, hCalls _ hMem, pure, Except.pure]
        | runtime _ => simp [adaptShlInstr] at h
      | i32Eqz => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Eq => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32LtU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Add => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Sub => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32And => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Shl => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32ShrU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Eqz => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64LtU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Sub => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64And => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Or => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Shl => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64ShrU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64ExtendI32U _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32WrapI64 _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Load _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Store _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | block l body =>
        simp only [adaptShlInstr, Option.map_eq_some_iff] at h
        obtain ⟨ws, hWs, rfl⟩ := h
        have hSub : sizeOf body ≤ sz := by simp at hSz; omega
        rw [FirTalos.instruction, ih.2 body hSub (some l :: labels) ws hWs]; rfl
      | loop l body =>
        simp only [adaptShlInstr, Option.map_eq_some_iff] at h
        obtain ⟨ws, hWs, rfl⟩ := h
        have hSub : sizeOf body ≤ sz := by simp at hSz; omega
        rw [FirTalos.instruction, ih.2 body hSub (some l :: labels) ws hWs]; rfl
      | ifElse t e =>
        simp only [adaptShlInstr] at h
        cases ht : adaptShlInstrs (f.params.toList ++ f.locals.toList) calls (none :: labels) t with
        | none => rw [ht] at h; cases h
        | some wt =>
          cases he : adaptShlInstrs (f.params.toList ++ f.locals.toList) calls (none :: labels) e with
          | none => rw [ht, he] at h; cases h
          | some we =>
            rw [ht, he] at h; cases h
            have hSubT : sizeOf t ≤ sz := by simp at hSz; omega
            have hSubE : sizeOf e ≤ sz := by simp at hSz; omega
            rw [FirTalos.instruction, ih.2 t hSubT (none :: labels) wt ht,
              ih.2 e hSubE (none :: labels) we he]; rfl
      | br _ =>
        simp only [adaptShlInstr, Option.map_eq_some_iff] at h
        obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
      | ret => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | _ => simp [adaptShlInstr] at h,
     fun is hSz labels ws h => by
      cases is with
      | nil => cases h; simp [FirTalos.instructions, pure, Except.pure]
      | cons hd tl =>
        simp only [adaptShlInstrs] at h
        cases hi : adaptShlInstr (f.params.toList ++ f.locals.toList) calls labels hd with
        | none => rw [hi] at h; cases h
        | some w =>
          cases his : adaptShlInstrs (f.params.toList ++ f.locals.toList) calls labels tl with
          | none => rw [hi, his] at h; cases h
          | some ws' =>
            rw [hi, his] at h; cases h
            have hSubH : sizeOf hd ≤ sz := by simp at hSz; omega
            have hSubT : sizeOf tl ≤ sz := by simp at hSz; omega
            rw [FirTalos.instructions, ih.1 hd hSubH labels w hi, ih.2 tl hSubT labels ws' his]; rfl⟩

private theorem adaptShlInstrs_sound {sm : FwModule} {f : FwFunction}
    {calls : List (Name × Nat)}
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (labels : FirTalos.LabelContext) (is : List Fir.Wasm.Instruction) (ws : Wasm.Program)
    (h : adaptShlInstrs (f.params.toList ++ f.locals.toList) calls labels is = some ws) :
    FirTalos.instructions sm f labels is = .ok ws :=
  (adaptShl_sound_aux hCalls (sizeOf is)).2 is (Nat.le_refl _) labels ws h

set_option maxRecDepth 4096 in
private theorem shiftLeftFunction_body_adapted {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : ShiftLeftCoreInstalled sm n g)
    {actual : FwFunction} {fn : Wasm.Function}
    (hSame : Same ResidentNatArithmetic.shiftLeftFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok fn) :
    fn.numParams = 2 ∧ fn.results.length = 1 ∧ fn.locals.length = 10 ∧
    fn.body = shiftLeftFullProg inst.core.validateNaturalIdx inst.core.naturalCountIdx
      inst.core.makeNaturalIdx inst.bigAllocIdx ++ FirTalos.functionTerminal sm actual := by
  have hProg : FirTalos.instructions sm ResidentNatArithmetic.shiftLeftFunction []
      ResidentNatArithmetic.shiftLeftFunction.body =
      .ok (shiftLeftFullProg inst.core.validateNaturalIdx inst.core.naturalCountIdx
        inst.core.makeNaturalIdx inst.bigAllocIdx) :=
    adaptShlInstrs_sound
      (calls := [(ResidentBigNumeric.validateNaturalName, inst.core.validateNaturalIdx),
        (ResidentBigNumeric.naturalCountName, inst.core.naturalCountIdx),
        (ResidentNumeric.makeNaturalName, inst.core.makeNaturalIdx),
        (ResidentBigNumeric.allocateName, inst.bigAllocIdx)])
      (by simp [inst.core.validateNaturalFound, inst.core.naturalCountFound,
        inst.core.makeNaturalFound, inst.bigAllocFound])
      [] _ _ rfl
  obtain ⟨hP, hL, hR, hB⟩ := LinkerNatArith.function_decomp_of_same hSame hAdapt hProg
  exact ⟨by simp [Wasm.Function.numParams, hP, ResidentNatArithmetic.shiftLeftFunction],
    by simp [hR, ResidentNatArithmetic.shiftLeftFunction],
    by simp [hL, ResidentNatArithmetic.shiftLeftFunction], hB⟩

private theorem wp_shiftLoadLimb {n : Wasm.Module}
    {b : Store Unit} {loc : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {t : MemoryState} {w : Word32} {v idx : Nat} {ptrIdx idxIdx destIdx : Nat}
    (hMem : ResidentMemoryRel t b.mem)
    (hRep : NaturalRep t w v)
    (hIdxLt : idx < (naturalLimbs v).length)
    (hPtr : loc.get ptrIdx = some (.i32 (UInt32.ofNat w.value)))
    (hIdx : loc.get idxIdx = some (.i32 (UInt32.ofNat idx)))
    (hDest : destIdx < loc.params.length + loc.locals.length)
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = loc.params.length → loc'.locals.length = loc.locals.length →
      loc'.get destIdx = some (.i64 (naturalLimbAt v idx)) →
      (∀ k, k ≠ destIdx → loc'.get k = loc.get k) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (shiftLoadLimbProg ptrIdx idxIdx destIdx ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ k vs, ({ loc with values := vs } : Wasm.Locals).get k = loc.get k := fun _ _ => rfl
  obtain ⟨loc', hSet⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { loc with values := [.i64 (naturalLimbAt v idx)] })
    (value := .i64 (naturalLimbAt v idx)) (index := destIdx) hDest
  have hLens := FirTalos.Correctness.locals_lengths_of_set? hSet; dsimp only at hLens
  have hUpd := FirTalos.Correctness.localUpdate_of_set? hSet
  simp only [shiftLoadLimbProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    hGetV, hPtr, Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases hRep with
  | immediate hFits hW =>
    have hLen1 : (naturalLimbs v).length = 1 := (naturalLimbs_length_eq_one_iff v).mpr (by
      unfold maxImmediatePayload at hFits; change v < 18446744073709551616; omega)
    have hIdx0 : idx = 0 := by omega
    subst hIdx0
    have hLimb0 : naturalLimbAt v 0 = UInt64.ofNat v := by
      have hLt64 : v < UInt64.size := by
        unfold maxImmediatePayload at hFits; change v < 18446744073709551616; omega
      have hL : naturalLimbs v = [UInt64.ofNat v] := by unfold naturalLimbs; rw [dite_eq_left hLt64]
      simp [naturalLimbAt, hL]
    have hLow : (1 : UInt32) &&& UInt32.ofNat w.value = 1 := NaturalRep.immediate_lowBit hFits hW
    have hShr : UInt32.ofNat w.value >>> (1 % 32 : UInt32) = UInt32.ofNat v := by
      rw [show (1 % 32 : UInt32) = 1 from rfl, hW]; exact NaturalRep.immediate_shr1 hFits
    have hToNat : (UInt32.ofNat v).toNat = v :=
      UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hFits; change v < 4294967296; omega)
    apply Wasm.wp_iff_cons rfl
    rw [hLow, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      hGetV, hPtr, Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr, Wasm.wp_extendUI32_cons,
      hToNat, ← hLimb0, Wasm.wp_localSet_cons, hSet, Wasm.wp_nil]
    exact hCont loc' hLens.1 hLens.2 hUpd.1 (fun k hNe => hUpd.2 hNe)
  | heap hdr hAdm =>
    have hEven : (1 : UInt32) &&& UInt32.ofNat w.value = 0 := by
      have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdm.headerRead).1
      exact ResidentBigNumeric.heapWord_selected w hHeap
    have hAt : (naturalLimbs v)[idx]? = some (naturalLimbAt v idx) := by
      unfold naturalLimbAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt, Option.getD_some]
    have hRd64 := hAdm.limbAt idx (naturalLimbAt v idx) hAt
    have hCountLt : (naturalLimbs v).length < 536870908 := naturalRep_limbCount_lt_max hMem (.heap hdr hAdm)
    have hIdxLt32 : idx < UInt32.size := by change idx < 4294967296; omega
    have hShl3 : UInt32.ofNat idx <<< (3 % 32 : UInt32) = UInt32.ofNat (8 * idx) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' hIdxLt32,
        UInt32.toNat_ofNat_of_lt' (by change 8 * idx < 4294967296; omega)]
      change (idx <<< 3) % 4294967296 = 8 * idx
      rw [Nat.shiftLeft_eq]; omega
    have hAddrEnd : w.value + headerBytes + 8 * idx + 8 ≤ t.memory.size := by
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      have hExt := (MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdm.headerRead).2.2.2.2.2
      have hAl := hAdm.allocationBytes
      rw [hB, hL] at hAl; rw [hB]; omega
    have hAddrLt32 : w.value + headerBytes + 8 * idx < UInt32.size := by
      have hSz := hMem.size_le; omega
    have hAddrEq : UInt32.ofNat (8 * idx) + (UInt32.ofNat headerBytes + UInt32.ofNat w.value) =
        UInt32.ofNat (w.value + headerBytes + 8 * idx) := by
      rw [UInt32.add_comm, UInt32.add_comm (UInt32.ofNat headerBytes),
        ← UInt32.ofNat_add, ← UInt32.ofNat_add]
    have hAddrToNat : (UInt32.ofNat (8 * idx) + (UInt32.ofNat headerBytes + UInt32.ofNat w.value)).toNat =
        w.value + headerBytes + 8 * idx := by
      rw [hAddrEq, UInt32.toNat_ofNat_of_lt' hAddrLt32]
    have hInPages : ¬ (b.mem.pages * 65536 <
        (UInt32.ofNat (8 * idx) + (UInt32.ofNat headerBytes + UInt32.ofNat w.value)).toNat + 8) := by
      rw [hAddrToNat, ← show wasmPageBytes = 65536 from rfl, ← hMem.size_eq]; omega
    have hLoadEq : b.mem.read64 (UInt32.ofNat (8 * idx) + (UInt32.ofNat headerBytes + UInt32.ofNat w.value)) =
        naturalLimbAt v idx := by
      have hRdB := hMem.readUInt64_eq_read64 (address := w.value + headerBytes + naturalLimbBytes * idx)
        (by unfold naturalLimbBytes; omega)
      rw [hRd64] at hRdB
      have hAddrMatch : UInt32.ofNat (8 * idx) + (UInt32.ofNat headerBytes + UInt32.ofNat w.value) =
          UInt32.ofNat (w.value + headerBytes + naturalLimbBytes * idx) := by
        rw [hAddrEq]; rfl
      rw [hAddrMatch]; exact (Except.ok.inj hRdB).symm
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [shiftLimbAddrProg, List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
      Wasm.wp_localGet_cons, hGetV, hPtr, hIdx, Wasm.wp_const_cons, Wasm.wp_add_cons,
      Wasm.wp_shl_cons, hShl3, Wasm.wp_load64_cons, UInt32.add_zero, UInt32.toNat_zero,
      Nat.add_zero, ite_eq_right hInPages, hLoadEq, Wasm.wp_localSet_cons, hSet, Wasm.wp_nil]
    exact hCont loc' hLens.1 hLens.2 hUpd.1 (fun k hNe => hUpd.2 hNe)

private theorem wp_shiftLeftCarry {n : Wasm.Module}
    {b : Store Unit} {loc : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {r : Nat} {u : UInt64}
    (hr : r < 64)
    (h9 : loc.get 9 = some (.i64 (UInt64.ofNat r)))
    (h10 : loc.get 10 = some (.i64 u))
    (h11 : 11 < loc.params.length + loc.locals.length)
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = loc.params.length → loc'.locals.length = loc.locals.length →
      loc'.get 11 = some (.i64 (shiftCarry64 r u)) →
      (∀ k, k ≠ 11 → loc'.get k = loc.get k) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (shiftLeftCarryProg ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ k vs, ({ loc with values := vs } : Wasm.Locals).get k = loc.get k := fun _ _ => rfl
  obtain ⟨loc', hSet⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { loc with values := [.i64 (shiftCarry64 r u)] })
    (value := .i64 (shiftCarry64 r u)) (index := 11) h11
  have hLens := FirTalos.Correctness.locals_lengths_of_set? hSet; dsimp only at hLens
  have hUpd := FirTalos.Correctness.localUpdate_of_set? hSet
  simp only [shiftLeftCarryProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    hGetV, h9, Wasm.wp_eqzI64_cons]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [show UInt64.ofNat 0 = 0 from rfl, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hC0 : shiftCarry64 0 u = 0 := rfl
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_constI64_cons,
      ← hC0, Wasm.wp_localSet_cons, hSet, Wasm.wp_nil]
    exact hCont loc' hLens.1 hLens.2 hUpd.1 (fun k hNe => hUpd.2 hNe)
  · have hNe0 : UInt64.ofNat r ≠ 0 := by
      intro hZ
      have h0 := congrArg UInt64.toNat hZ
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hr (by decide)), UInt64.toNat_zero] at h0
      exact hr0 h0
    rw [ite_eq_right hNe0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    have hSub : (64 : UInt64) - UInt64.ofNat r = UInt64.ofNat (64 - r) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le 64 (UInt64.ofNat r) (by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hr (by decide))]
        change r ≤ 64; omega),
        UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hr (by decide)),
        UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (by omega : 64 - r < 64) (by decide))]
      rfl
    have hShrMod : UInt64.ofNat (64 - r) % (64 : UInt64) = UInt64.ofNat (64 - r) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (by omega : 64 - r < 64) (by decide)),
        show (64 : UInt64).toNat = 64 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have hCarryEq : u >>> (UInt64.ofNat (64 - r) % 64) = shiftCarry64 r u := by
      rw [hShrMod]; simp [shiftCarry64, hr0]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      hGetV, h10, h9, Wasm.wp_constI64_cons, Wasm.wp_subI64_cons, hSub, Wasm.wp_shrUI64_cons,
      hCarryEq, Wasm.wp_localSet_cons, hSet, Wasm.wp_nil]
    exact hCont loc' hLens.1 hLens.2 hUpd.1 (fun k hNe => hUpd.2 hNe)

private theorem writeLimbsWasm_append (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat)
    (xs ys : List UInt64) :
    writeLimbsWasm mem addr startIdx (xs ++ ys) =
      writeLimbsWasm (writeLimbsWasm mem addr startIdx xs) addr (startIdx + xs.length) ys := by
  induction xs generalizing mem startIdx with
  | nil => simp [writeLimbsWasm]
  | cons x xs ih =>
    simp only [List.cons_append, writeLimbsWasm, List.length_cons]
    rw [ih, show startIdx + 1 + xs.length = startIdx + (xs.length + 1) by omega]

private theorem u64_wrap_eq_toUInt32 (a : UInt64) :
    UInt32.ofNat (a.toNat % 2 ^ 32) = a.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat_of_lt' (by change a.toNat % 2 ^ 32 < 2 ^ 32; exact Nat.mod_lt _ (by decide)),
    UInt64.toNat_toUInt32]

private theorem u64_extend_wrap_eq (u : UInt32) :
    UInt32.ofNat ((UInt64.ofNat u.toNat).toNat % 2 ^ 32) = u := by
  apply UInt32.toNat_inj.mp
  have hLt : u.toNat < 2 ^ 32 := u.toNat_lt
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hLt (by decide)),
    Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' hLt]

private theorem natRep_eq_one_iff {t : MemoryState} {w : Word32} {v : Nat}
    (hRep : NaturalRep t w v) : UInt32.ofNat w.value = 1 ↔ v = 0 := by
  cases hRep with
  | immediate hFits hW =>
    constructor
    · intro h1
      have hV := congrArg UInt32.toNat h1
      rw [UInt32.toNat_ofNat_of_lt' w.isLt, hW, Word32.encodeImmediate] at hV
      change v * 2 + 1 = 1 at hV; omega
    · intro hv; subst hv
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat_of_lt' w.isLt, hW, Word32.encodeImmediate]; rfl
  | heap hdr hAdm =>
    constructor
    · intro h1
      have hEven := ResidentBigNumeric.heapWord_selected w
        (MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdm.headerRead).1
      rw [h1] at hEven; exact absurd hEven (by decide)
    · intro hv; subst hv
      have hBig := hAdm.heapBacked; unfold Fir.LeanIR.Impure.maxTaggedPayload at hBig; omega

private theorem naturalLimbAt_eq_of_lt64 {v : Nat} (hv : v < UInt64.size) :
    naturalLimbAt v 0 = UInt64.ofNat v := by
  have hL : naturalLimbs v = [UInt64.ofNat v] := by unfold naturalLimbs; rw [dite_eq_left hv]
  simp [naturalLimbAt, hL]

private theorem naturalLimbs_drop_cons {v i : Nat} (hi : i < (naturalLimbs v).length) :
    (naturalLimbs v).drop i = naturalLimbAt v i :: (naturalLimbs v).drop (i + 1) := by
  have hAt : (naturalLimbs v)[i] = naturalLimbAt v i := by
    unfold naturalLimbAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [← hAt, List.drop_eq_getElem_cons hi]

private theorem wp_shiftZeroLoop {n : Wasm.Module}
    {b1 : Store Unit} {loc : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {hdrMem : Wasm.Mem} {addr : Word32} {q k : Nat}
    (hqLe : q ≤ k) (hkLt : k < 536870908)
    (hAddrFit : addr.value + (headerBytes + naturalLimbBytes * k) < UInt32.size)
    (hAddrIn : addr.value + (headerBytes + naturalLimbBytes * k) ≤ b1.mem.pages * wasmPageBytes)
    (hHdrPages : hdrMem.pages = b1.mem.pages)
    (hPL : loc.params.length = 2) (hLL : loc.locals.length = 10)
    (h5 : loc.get 5 = some (.i32 0))
    (h6 : loc.get 6 = some (.i32 (UInt32.ofNat q)))
    (h8 : loc.get 8 = some (.i32 (UInt32.ofNat addr.value)))
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = 2 → loc'.locals.length = 10 →
      loc'.get 5 = some (.i32 (UInt32.ofNat q)) →
      (∀ idx, idx ≠ 5 → loc'.get idx = loc.get idx) →
      Wasm.wp n rest Q
        { b1 with mem := writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0 (List.replicate q 0) }
        { loc' with values := [] } {}) :
    Wasm.wp n (.loop 0 0 [
      .localGet 5, .localGet 6, .ltU,
      .iff 0 0 (shiftLimbAddrProg 8 5 ++ [
        .constI64 0, .store64 0,
        .localGet 5, .const 1, .add, .localSet 5,
        .br 1]) []] :: rest) Q { b1 with mem := hdrMem } { loc with values := [] } {} := by
  let Inv : Wasm.AssertionF Unit := fun st s =>
    s.values = [] ∧ s.params.length = 2 ∧ s.locals.length = 10 ∧
    (∀ idx, idx ≠ 5 → s.get idx = loc.get idx) ∧
    ∃ i : Nat, i ≤ q ∧ s.get 5 = some (.i32 (UInt32.ofNat i)) ∧
      st = { b1 with mem := writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0 (List.replicate i 0) }
  let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.get 5 with
    | some (.i32 idx) => q - idx.toNat
    | _ => 0
  have hInv0 : Inv { b1 with mem := hdrMem } { loc with values := [] } :=
    ⟨rfl, hPL, hLL, fun _ _ => rfl, 0, Nat.zero_le q, h5, rfl⟩
  refine Wasm.wp_loop_cons Inv μ hInv0 ?_
  rintro cur s ⟨hVals, hPs, hLs, hOther, i, hiLe, hS5, rfl⟩
  have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
  rw [hSVal]
  have hS6 : s.get 6 = some (.i32 (UInt32.ofNat q)) := (hOther 6 (by decide)).trans h6
  have hS8 : s.get 8 = some (.i32 (UInt32.ofNat addr.value)) := (hOther 8 (by decide)).trans h8
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hILt32 : i < UInt32.size := by rw [hU]; omega
  have hQLt32 : q < UInt32.size := by rw [hU]; omega
  simp only [Wasm.wp_localGet_cons,
    show ({ s with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hS5,
    show ({ s with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 6 =
      some (.i32 (UInt32.ofNat q)) from hS6,
    Wasm.wp_ltU_cons]
  by_cases hiLt : i < q
  · have hLtU : UInt32.ofNat i < UInt32.ofNat q := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt32, UInt32.toNat_ofNat_of_lt' hQLt32]
      exact hiLt
    rw [ite_eq_left hLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hShl3 : UInt32.ofNat i <<< (3 % 32 : UInt32) = UInt32.ofNat (8 * i) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' hILt32,
        UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
      change (i <<< 3) % 4294967296 = 8 * i; rw [Nat.shiftLeft_eq]; omega
    have hAddrEq : UInt32.ofNat (8 * i) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
        UInt32.ofNat (addr.value + headerBytes + 8 * i) := by
      rw [UInt32.add_comm, UInt32.add_comm (UInt32.ofNat headerBytes),
        ← UInt32.ofNat_add, ← UInt32.ofNat_add]
    have hAddrToNat : (UInt32.ofNat (8 * i) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat =
        addr.value + headerBytes + 8 * i := by
      rw [hAddrEq, UInt32.toNat_ofNat_of_lt' (by rw [hB, hL] at hAddrFit; rw [hB]; omega)]
    have hInPages : ¬ ((writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0 (List.replicate i 0)).pages * 65536 <
        (UInt32.ofNat (8 * i) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat + 8) := by
      rw [writeLimbsWasm_pages, hHdrPages, hAddrToNat, ← show wasmPageBytes = 65536 from rfl]
      rw [hB, hL] at hAddrIn; rw [hB]; omega
    have hAddrLimb : UInt32.ofNat (8 * i) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
        UInt32.ofNat addr.value + UInt32.ofNat (headerBytes + naturalLimbBytes * i) := by
      rw [hAddrEq, ← UInt32.ofNat_add, Nat.add_assoc]; rfl
    have hMemNext : (writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0 (List.replicate i 0)).write64
        (UInt32.ofNat (8 * i) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)) 0 =
        writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0 (List.replicate (i + 1) 0) := by
      rw [List.replicate_succ', writeLimbsWasm_append, List.length_replicate, Nat.zero_add,
        writeLimbsWasm, writeLimbsWasm, hAddrLimb]
    have hAdd1 : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
      rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
    obtain ⟨s', hSet5⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { s with values := [.i32 (UInt32.ofNat (i + 1))] })
      (value := .i32 (UInt32.ofNat (i + 1))) (index := 5) (by dsimp only; omega)
    obtain ⟨hL5P, hL5L⟩ := FirTalos.Correctness.locals_lengths_of_set? hSet5; dsimp only at hL5P hL5L
    have hU5 := FirTalos.Correctness.localUpdate_of_set? hSet5
    simp only [shiftLimbAddrProg, List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
      Wasm.wp_localGet_cons,
      show ({ s with values := [] } : Wasm.Locals).get 8 = some (.i32 (UInt32.ofNat addr.value)) from hS8,
      show ({ s with values := [.i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)] } : Wasm.Locals).get 5 =
        some (.i32 (UInt32.ofNat i)) from hS5,
      show ({ s with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hS5,
      Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_shl_cons, hShl3, Wasm.wp_constI64_cons,
      Wasm.wp_store64_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hInPages,
      hMemNext, hAdd1, Wasm.wp_localSet_cons, hSet5, Wasm.wp_br_cons]
    refine ⟨⟨rfl, by simpa using hL5P.trans hPs, by simpa using hL5L.trans hLs,
      fun idx hNe => (hU5.2 hNe).trans (hOther idx hNe),
      i + 1, by omega, hU5.1, rfl⟩, ?_⟩
    simp only [μ, List.take_zero, List.drop_zero,
      show ({ s' with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat (i + 1))) from hU5.1,
      show ({ s with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hS5]
    rw [UInt32.toNat_ofNat_of_lt' hILt32, UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
    omega
  · have hEqQ : i = q := by omega
    subst hEqQ
    have hNotLtU : ¬ (UInt32.ofNat i < UInt32.ofNat i) := by
      rw [UInt32.lt_iff_toNat_lt]; exact Nat.lt_irrefl _
    rw [ite_eq_right hNotLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
    exact hCont s hPs hLs hS5 hOther

private theorem wp_shiftCopyLoop {n : Wasm.Module}
    {sHeap t : MemoryState} {b b1 : Store Unit} {loc : Wasm.Locals}
    {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {hdrMem : Wasm.Mem} {wL addr : Word32} {x q r k : Nat}
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x)
    (hBlkL : LiveNaturalBlock sHeap wL x)
    (hPagesLe : b.mem.pages ≤ b1.mem.pages)
    (hCapB1 : b1.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hLiveUnch : ∀ z, heapBase ≤ z → z < sHeap.heapCursor →
      (∀ rb ∈ sHeap.released, z < rb.address.value ∨ rb.address.value + rb.bytes ≤ z) →
      b1.mem.bytes z = b.mem.bytes z)
    (hAddrLoc : sHeap.heapCursor ≤ addr.value ∨
      ∃ rb ∈ sHeap.released, rb.address.value = addr.value ∧
        rb.bytes = headerBytes + naturalLimbBytes * k)
    (hHdrPages : hdrMem.pages = b1.mem.pages)
    (hHdrOut : ∀ z, z < addr.value ∨ addr.value + (headerBytes + naturalLimbBytes * k) ≤ z →
      hdrMem.bytes z = b1.mem.bytes z)
    (hr : r < 64)
    (hqxLe : q + (naturalLimbs x).length ≤ k)
    (hkLt : k < 536870908)
    (hAddrFit : addr.value + (headerBytes + naturalLimbBytes * k) < UInt32.size)
    (hAddrIn : addr.value + (headerBytes + naturalLimbBytes * k) ≤ b1.mem.pages * wasmPageBytes)
    (hPL : loc.params.length = 2) (hLL : loc.locals.length = 10)
    (h0 : loc.get 0 = some (.i32 (UInt32.ofNat wL.value)))
    (h2 : loc.get 2 = some (.i32 (UInt32.ofNat (naturalLimbs x).length)))
    (h4 : loc.get 4 = some (.i32 0))
    (h5 : loc.get 5 = some (.i32 (UInt32.ofNat q)))
    (h8 : loc.get 8 = some (.i32 (UInt32.ofNat addr.value)))
    (h9 : loc.get 9 = some (.i64 (UInt64.ofNat r)))
    (h11 : loc.get 11 = some (.i64 0))
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = 2 → loc'.locals.length = 10 →
      loc'.get 5 = some (.i32 (UInt32.ofNat (q + (naturalLimbs x).length))) →
      loc'.get 8 = some (.i32 (UInt32.ofNat addr.value)) →
      loc'.get 11 = some (.i64 (shiftCarry64 r (naturalLimbAt x ((naturalLimbs x).length - 1)))) →
      Wasm.wp n rest Q
        { b1 with mem := (writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0
            (List.replicate q 0 ++ shiftedLimbs r (naturalLimbs x))) }
        { loc' with values := [] } {}) :
    Wasm.wp n (.loop 0 0 (shiftLoadLimbProg 0 4 10 ++ shiftLimbAddrProg 8 5 ++ [
      .localGet 10, .localGet 9, .shlI64, .localGet 11, .orI64, .store64 0] ++
      shiftLeftCarryProg ++ [
      .localGet 5, .const 1, .add, .localSet 5,
      .localGet 4, .const 1, .add, .localSet 4,
      .localGet 4, .localGet 2, .ltU, .iff 0 0 [.br 1] []]) :: rest) Q
      { b1 with mem := writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0 (List.replicate q 0) }
      { loc with values := [] } {} := by
  set cx := (naturalLimbs x).length
  have hCxPos : 0 < cx := naturalLimbs_length_pos x
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  let carryBefore : Nat → UInt64 := fun i =>
    if i = 0 then 0 else shiftCarry64 r (naturalLimbAt x (i - 1))
  let Inv : Wasm.AssertionF Unit := fun st s =>
    s.values = [] ∧ s.params.length = 2 ∧ s.locals.length = 10 ∧
    s.get 0 = some (.i32 (UInt32.ofNat wL.value)) ∧
    s.get 2 = some (.i32 (UInt32.ofNat cx)) ∧
    s.get 8 = some (.i32 (UInt32.ofNat addr.value)) ∧
    s.get 9 = some (.i64 (UInt64.ofNat r)) ∧
    ∃ i : Nat, i < cx ∧
      s.get 4 = some (.i32 (UInt32.ofNat i)) ∧
      s.get 5 = some (.i32 (UInt32.ofNat (q + i))) ∧
      s.get 11 = some (.i64 (carryBefore i)) ∧
      st = { b1 with mem := (writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0
        (List.replicate q 0 ++ (shiftedLimbs r (naturalLimbs x)).take i)) }
  let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.get 4 with
    | some (.i32 idx) => cx - idx.toNat
    | _ => 0
  have hInv0 : Inv { b1 with mem := writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0 (List.replicate q 0) }
      { loc with values := [] } := by
    refine ⟨rfl, hPL, hLL, h0, h2, h8, h9, 0, hCxPos, h4, by simpa using h5, by simpa [carryBefore] using h11, ?_⟩
    simp
  refine Wasm.wp_loop_cons Inv μ hInv0 ?_
  rintro cur s ⟨hVals, hPs, hLs, hS0, hS2, hS8, hS9, i, hiLt, hS4, hS5, hS11, rfl⟩
  have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
  rw [hSVal]
  set curMem := writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0
    (List.replicate q 0 ++ (shiftedLimbs r (naturalLimbs x)).take i)
  have hCurPages : curMem.pages = b1.mem.pages := by rw [writeLimbsWasm_pages]; exact hHdrPages
  have hPrefLen : (List.replicate q 0 ++ (shiftedLimbs r (naturalLimbs x)).take i).length = q + i := by
    simp [shiftedLimbs_length]; omega
  have hCurOut : ∀ z, z < addr.value ∨ addr.value + (headerBytes + naturalLimbBytes * k) ≤ z →
      curMem.bytes z = b1.mem.bytes z := by
    intro z hz
    rw [writeLimbsWasm_outside hdrMem (by
      rw [UInt32.toNat_ofNat_of_lt' addr.isLt, hPrefLen, Nat.zero_add]
      rw [hB, hL] at hAddrFit ⊢; omega) (by
      rw [UInt32.toNat_ofNat_of_lt' addr.isLt, hPrefLen, Nat.zero_add]
      rw [hB, hL] at hz ⊢; omega)]
    exact hHdrOut z hz
  have hLiveFrame := liveNaturalBlock_frame_after_alloc
    (cur := { b1 with mem := curMem }) (bytes := headerBytes + naturalLimbBytes * k)
    hMem hRepL hBlkL hPagesLe (by simp [hCurPages]) (by simp [hCurPages]; exact hCapB1)
    hLiveUnch hAddrLoc hCurOut
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  refine wp_shiftLoadLimb hLiveFrame.1 hLiveFrame.2 hiLt hS0 hS4 (by omega) fun l10 hL10P hL10L hU10 h10Other => ?_
  have h10_0 : l10.get 0 = some (.i32 (UInt32.ofNat wL.value)) := (h10Other 0 (by decide)).trans hS0
  have h10_2 : l10.get 2 = some (.i32 (UInt32.ofNat cx)) := (h10Other 2 (by decide)).trans hS2
  have h10_4 : l10.get 4 = some (.i32 (UInt32.ofNat i)) := (h10Other 4 (by decide)).trans hS4
  have h10_5 : l10.get 5 = some (.i32 (UInt32.ofNat (q + i))) := (h10Other 5 (by decide)).trans hS5
  have h10_8 : l10.get 8 = some (.i32 (UInt32.ofNat addr.value)) := (h10Other 8 (by decide)).trans hS8
  have h10_9 : l10.get 9 = some (.i64 (UInt64.ofNat r)) := (h10Other 9 (by decide)).trans hS9
  have h10_11 : l10.get 11 = some (.i64 (carryBefore i)) := (h10Other 11 (by decide)).trans hS11
  have hQILt32 : q + i < UInt32.size := by rw [hU]; omega
  have hShl3 : UInt32.ofNat (q + i) <<< (3 % 32 : UInt32) = UInt32.ofNat (8 * (q + i)) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' hQILt32,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
    change ((q + i) <<< 3) % 4294967296 = 8 * (q + i); rw [Nat.shiftLeft_eq]; omega
  have hAddrEq : UInt32.ofNat (8 * (q + i)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
      UInt32.ofNat (addr.value + headerBytes + 8 * (q + i)) := by
    rw [UInt32.add_comm, UInt32.add_comm (UInt32.ofNat headerBytes),
      ← UInt32.ofNat_add, ← UInt32.ofNat_add]
  have hAddrToNat : (UInt32.ofNat (8 * (q + i)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat =
      addr.value + headerBytes + 8 * (q + i) := by
    rw [hAddrEq, UInt32.toNat_ofNat_of_lt' (by rw [hB, hL] at hAddrFit; rw [hB]; omega)]
  have hInPages : ¬ (curMem.pages * 65536 <
      (UInt32.ofNat (8 * (q + i)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat + 8) := by
    rw [hCurPages, hAddrToNat, ← show wasmPageBytes = 65536 from rfl]
    rw [hB, hL] at hAddrIn; rw [hB]; omega
  have hAddrLimb : UInt32.ofNat (8 * (q + i)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
      UInt32.ofNat addr.value + UInt32.ofNat (headerBytes + naturalLimbBytes * (q + i)) := by
    rw [hAddrEq, ← UInt32.ofNat_add, Nat.add_assoc]; rfl
  have hRMod : UInt64.ofNat r % (64 : UInt64) = UInt64.ofNat r := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hr (by decide)),
      show (64 : UInt64).toNat = 64 from rfl]
    exact Nat.mod_eq_of_lt hr
  have hTakeSucc : (shiftedLimbs r (naturalLimbs x)).take (i + 1) =
      (shiftedLimbs r (naturalLimbs x)).take i ++
        [((naturalLimbAt x i <<< UInt64.ofNat r) ||| carryBefore i)] := by
    have hStep := shiftedLimbsAux_getElem (r := r) 0 (naturalLimbs x) i hiLt
    have hAt : (naturalLimbs x)[i] = naturalLimbAt x i := by
      unfold naturalLimbAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
    have hPrev : (if _h0 : i = 0 then (0 : UInt64) else shiftCarry64 r ((naturalLimbs x)[i - 1]'(by omega))) =
        carryBefore i := by
      by_cases h0 : i = 0
      · simp [h0, carryBefore]
      · simp only [h0, ↓reduceDIte, ↓reduceIte, carryBefore]
        congr 1; unfold naturalLimbAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa only [shiftedLimbs, hAt, hPrev] using hStep
  have hMemNext : curMem.write64
      (UInt32.ofNat (8 * (q + i)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value))
      ((naturalLimbAt x i <<< UInt64.ofNat r) ||| carryBefore i) =
      writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0
        (List.replicate q 0 ++ (shiftedLimbs r (naturalLimbs x)).take (i + 1)) := by
    rw [hTakeSucc, ← List.append_assoc, writeLimbsWasm_append, hPrefLen, Nat.zero_add,
      writeLimbsWasm, writeLimbsWasm, hAddrLimb]
  simp only [shiftLimbAddrProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    show ({ l10 with values := [] } : Wasm.Locals).get 8 = some (.i32 (UInt32.ofNat addr.value)) from h10_8,
    show ({ l10 with values := [.i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)] } : Wasm.Locals).get 5 =
      some (.i32 (UInt32.ofNat (q + i))) from h10_5,
    show ({ l10 with values := [.i32 (UInt32.ofNat (8 * (q + i)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value))] } :
      Wasm.Locals).get 10 = some (.i64 (naturalLimbAt x i)) from hU10,
    show ({ l10 with values := [.i64 (naturalLimbAt x i),
        .i32 (UInt32.ofNat (8 * (q + i)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value))] } :
      Wasm.Locals).get 9 = some (.i64 (UInt64.ofNat r)) from h10_9,
    show ({ l10 with values := [.i64 (naturalLimbAt x i <<< UInt64.ofNat r),
        .i32 (UInt32.ofNat (8 * (q + i)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value))] } :
      Wasm.Locals).get 11 = some (.i64 (carryBefore i)) from h10_11,
    Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_shl_cons, hShl3, Wasm.wp_shlI64_cons, hRMod,
    Wasm.wp_orI64_cons, Wasm.wp_store64_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero,
    ite_eq_right hInPages, hMemNext]
  refine wp_shiftLeftCarry hr h10_9 hU10 (by omega) fun l11 hL11P hL11L hU11 h11Other => ?_
  have h11_0 : l11.get 0 = some (.i32 (UInt32.ofNat wL.value)) := (h11Other 0 (by decide)).trans h10_0
  have h11_2 : l11.get 2 = some (.i32 (UInt32.ofNat cx)) := (h11Other 2 (by decide)).trans h10_2
  have h11_4 : l11.get 4 = some (.i32 (UInt32.ofNat i)) := (h11Other 4 (by decide)).trans h10_4
  have h11_5 : l11.get 5 = some (.i32 (UInt32.ofNat (q + i))) := (h11Other 5 (by decide)).trans h10_5
  have h11_8 : l11.get 8 = some (.i32 (UInt32.ofNat addr.value)) := (h11Other 8 (by decide)).trans h10_8
  have h11_9 : l11.get 9 = some (.i64 (UInt64.ofNat r)) := (h11Other 9 (by decide)).trans h10_9
  have hAdd5 : (1 : UInt32) + UInt32.ofNat (q + i) = UInt32.ofNat (q + (i + 1)) := by
    rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add, Nat.add_assoc]
  have hAdd4 : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
    rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
  obtain ⟨l5, hSet5⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { l11 with values := [.i32 (UInt32.ofNat (q + (i + 1)))] })
    (value := .i32 (UInt32.ofNat (q + (i + 1)))) (index := 5) (by dsimp only; omega)
  obtain ⟨hL5P, hL5L⟩ := FirTalos.Correctness.locals_lengths_of_set? hSet5; dsimp only at hL5P hL5L
  have hU5 := FirTalos.Correctness.localUpdate_of_set? hSet5
  obtain ⟨l4, hSet4⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { l5 with values := [.i32 (UInt32.ofNat (i + 1))] })
    (value := .i32 (UInt32.ofNat (i + 1))) (index := 4) (by dsimp only; omega)
  obtain ⟨hL4P, hL4L⟩ := FirTalos.Correctness.locals_lengths_of_set? hSet4; dsimp only at hL4P hL4L
  have hU4 := FirTalos.Correctness.localUpdate_of_set? hSet4
  have h4_0 : l4.get 0 = some (.i32 (UInt32.ofNat wL.value)) :=
    (hU4.2 (by decide)).trans ((hU5.2 (by decide)).trans h11_0)
  have h4_2 : l4.get 2 = some (.i32 (UInt32.ofNat cx)) :=
    (hU4.2 (by decide)).trans ((hU5.2 (by decide)).trans h11_2)
  have h4_5 : l4.get 5 = some (.i32 (UInt32.ofNat (q + (i + 1)))) :=
    (hU4.2 (by decide)).trans hU5.1
  have h4_8 : l4.get 8 = some (.i32 (UInt32.ofNat addr.value)) :=
    (hU4.2 (by decide)).trans ((hU5.2 (by decide)).trans h11_8)
  have h4_9 : l4.get 9 = some (.i64 (UInt64.ofNat r)) :=
    (hU4.2 (by decide)).trans ((hU5.2 (by decide)).trans h11_9)
  have h4_11 : l4.get 11 = some (.i64 (shiftCarry64 r (naturalLimbAt x i))) :=
    (hU4.2 (by decide)).trans ((hU5.2 (by decide)).trans hU11)
  simp only [Wasm.wp_localGet_cons,
    show ({ l11 with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat (q + i))) from h11_5,
    show ({ l5 with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from
      (hU5.2 (by decide)).trans h11_4,
    show ({ l4 with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat (i + 1))) from hU4.1,
    show ({ l4 with values := [.i32 (UInt32.ofNat (i + 1))] } : Wasm.Locals).get 2 =
      some (.i32 (UInt32.ofNat cx)) from h4_2,
    Wasm.wp_const_cons, Wasm.wp_add_cons, hAdd5, hAdd4, Wasm.wp_localSet_cons, hSet5, hSet4,
    Wasm.wp_ltU_cons]
  by_cases hMore : i + 1 < cx
  · have hLtU : UInt32.ofNat (i + 1) < UInt32.ofNat cx := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega),
        UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
      exact hMore
    rw [ite_eq_left hLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_br_cons]
    refine ⟨⟨rfl, by simpa using hL4P.trans (hL5P.trans (hL11P.trans (hL10P.trans hPs))),
      by simpa using hL4L.trans (hL5L.trans (hL11L.trans (hL10L.trans hLs))), h4_0, h4_2, h4_8, h4_9,
      i + 1, hMore, hU4.1, h4_5, by simpa [carryBefore] using h4_11, rfl⟩, ?_⟩
    simp only [μ, List.take_zero, List.drop_zero, List.nil_append,
      show ({ l4 with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat (i + 1))) from hU4.1,
      show ({ s with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from hS4]
    rw [UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega), UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
    omega
  · have hEqCx : i + 1 = cx := by omega
    have hNotLtU : ¬ (UInt32.ofNat (i + 1) < UInt32.ofNat cx) := by
      rw [hEqCx, UInt32.lt_iff_toNat_lt]; exact Nat.lt_irrefl _
    rw [ite_eq_right hNotLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
    have hLenShl : (shiftedLimbs r (naturalLimbs x)).length = cx := shiftedLimbs_length r (naturalLimbs x)
    have hTakeAll : (shiftedLimbs r (naturalLimbs x)).take (i + 1) = shiftedLimbs r (naturalLimbs x) := by
      rw [hEqCx, ← hLenShl, List.take_length]
    rw [hTakeAll]
    rw [hEqCx] at h4_5
    have hIMinus : i = cx - 1 := by omega
    rw [hIMinus] at h4_11
    exact hCont l4 (by omega) (by omega) h4_5 h4_8 h4_11

/-- Complete allocating & OOM Wasm refinement for `ResidentNatArithmetic.shiftLeftFunction` on
ALL canonical `NaturalRep` inputs! -/
theorem shiftLeft_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g shlIdx : Nat}
    {shlActual : FwFunction} {shlFn : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (inst : ShiftLeftCoreInstalled sm n g)
    (hSame : Same ResidentNatArithmetic.shiftLeftFunction shlActual)
    (hAdapt : FirTalos.function sm shlActual = .ok shlFn)
    (hFound : n.funcs[shlIdx]? = some shlFn)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {wL wR : Word32} {x y : Nat}
    {tail : List Wasm.Value}
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x) (hRepR : NaturalRep t wR y)
    (hBlkL : LiveNaturalBlock a.host.runtime.heap wL x) :
    NatOpOutcome n R view full g a b (x <<< y)
      (fun b' res =>
        Wasm.TerminatesWith {} n shlIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun final vs => final = b' ∧ vs = .i32 (UInt32.ofNat res.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n shlIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  obtain ⟨hNP, hNR, hLL, hBody⟩ := shiftLeftFunction_body_adapted inst hSame hAdapt
  set entry := shlFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
    Wasm.Value.i32 (UInt32.ofNat wL.value)] ++ tail).take shlFn.numParams).reverse
  have hEP : entry.params.length = 2 := by simp [entry, Wasm.Function.toLocals, hNP]
  have hEL : entry.locals.length = 10 := by simp [entry, Wasm.Function.toLocals, hLL]
  have hEV : entry = { entry with values := [] } := by simp [entry, Wasm.Function.toLocals]
  have hE0 : entry.get 0 = some (.i32 (UInt32.ofNat wL.value)) := by
    simp [entry, Wasm.Function.toLocals, hNP]
  have hE1 : entry.get 1 = some (.i32 (UInt32.ofNat wR.value)) := by
    simp [entry, Wasm.Function.toLocals, hNP]
  have hValPrefix : ∀ (Q : Wasm.Assertion Unit),
      Wasm.wp n ([
        .localGet 0, .const 1, .eq,
        .iff 0 0 [.const 1, .ret] [
          .localGet 1, .const 1, .eq, .localGet 0, .and,
          .iff 0 0 [.localGet 0, .ret]
            (shiftLeftLimbsProg inst.core.naturalCountIdx inst.core.makeNaturalIdx inst.bigAllocIdx)]] ++
        FirTalos.functionTerminal sm shlActual) Q b { entry with values := [] } {} →
      Wasm.wp n shlFn.body Q b entry {} := by
    intro Q hCont
    rw [hBody, hEV]
    unfold shiftLeftFullProg
    simp only [List.cons_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 =
        some (.i32 (UInt32.ofNat wL.value)) from hE0]
    apply Wasm.wp_call_tw (shiftLeftCore_validateNatural inst hMem hRepL (tail := []))
    intro _ _ ⟨hf1, hvs1⟩; rw [hf1, hvs1]
    simp only [Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 1 =
        some (.i32 (UInt32.ofNat wR.value)) from hE1]
    apply Wasm.wp_call_tw (shiftLeftCore_validateNatural inst hMem hRepR (tail := []))
    intro _ _ ⟨hf2, hvs2⟩; rw [hf2, hvs2]
    exact hCont
  -- Case 1: `x = 0`
  by_cases hx0 : x = 0
  · subst hx0
    have hZero : 0 <<< y = 0 := by simp [Nat.shiftLeft_eq]
    have hFits0 : 0 <<< y ≤ maxImmediatePayload := by rw [hZero]; omega
    refine .immediate hFits0 (terminatesWith_of_wp_closed inst.closed hFound (hValPrefix _ ?_))
    have hW1 : UInt32.ofNat wL.value = 1 := (natRep_eq_one_iff hRepL).mpr rfl
    have hRes1 : UInt32.ofNat (Word32.encodeImmediate (0 <<< y) hFits0).value = 1 := by
      simp [hZero, Word32.encodeImmediate]
    simp only [List.cons_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 =
        some (.i32 (UInt32.ofNat wL.value)) from hE0,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, hW1, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
      Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, hRes1]
    exact ⟨trivial, rfl⟩
  have hxPos : 0 < x := Nat.pos_of_ne_zero hx0
  have hWNe1 : UInt32.ofNat wL.value ≠ 1 := mt (natRep_eq_one_iff hRepL).mp hx0
  -- Case 2: `y = 0 ∧ x ≤ maxImmediatePayload`
  by_cases hImmZero : y = 0 ∧ x ≤ maxImmediatePayload
  · obtain ⟨rfl, hFitsX⟩ := hImmZero
    have hShl0 : x <<< 0 = x := by simp [Nat.shiftLeft_eq]
    have hFits0 : x <<< 0 ≤ maxImmediatePayload := by rw [hShl0]; exact hFitsX
    refine .immediate hFits0 (terminatesWith_of_wp_closed inst.closed hFound (hValPrefix _ ?_))
    have hYR1 : UInt32.ofNat wR.value = 1 := (natRep_eq_one_iff hRepR).mpr rfl
    have hWLImm : wL = Word32.encodeImmediate x hFitsX := by
      cases hRepL with
      | immediate _ hW => exact hW
      | heap _ hAdm =>
        have hBig := hAdm.heapBacked; unfold Fir.LeanIR.Impure.maxTaggedPayload at hBig
        unfold maxImmediatePayload at hFitsX; omega
    have hLow : UInt32.ofNat wL.value &&& 1 = 1 := by
      rw [UInt32.and_comm]; exact NaturalRep.immediate_lowBit hFitsX hWLImm
    have hResEq : UInt32.ofNat (Word32.encodeImmediate (x <<< 0) hFits0).value =
        UInt32.ofNat wL.value := by
      simp [hShl0, hWLImm]
    simp only [List.cons_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 =
        some (.i32 (UInt32.ofNat wL.value)) from hE0,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hWNe1]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 1 =
        some (.i32 (UInt32.ofNat wR.value)) from hE1,
      show ({ entry with values := [.i32 1] } : Wasm.Locals).get 0 =
        some (.i32 (UInt32.ofNat wL.value)) from hE0,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, hYR1, ↓reduceIte, Wasm.wp_and_cons, hLow]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 =
        some (.i32 (UInt32.ofNat wL.value)) from hE0,
      Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, hResEq]
    exact ⟨trivial, rfl⟩
  -- Otherwise, enter `shiftLeftLimbsProg`!
  have hAndZero : (UInt32.ofNat wL.value &&&
      if UInt32.ofNat wR.value = 1 then (1 : UInt32) else 0) = 0 := by
    by_cases hy0 : y = 0
    · subst hy0
      have hYR1 : UInt32.ofNat wR.value = 1 := (natRep_eq_one_iff hRepR).mpr rfl
      have hNotFits : ¬ (x ≤ maxImmediatePayload) := fun h => hImmZero ⟨rfl, h⟩
      rw [ite_eq_left hYR1]
      cases hRepL with
      | immediate hF _ => exact absurd hF hNotFits
      | heap hdr hAdm =>
        rw [UInt32.and_comm]
        exact ResidentBigNumeric.heapWord_selected wL
          (MemoryState.PrefixExtension.readLiveHeader_facts t wL hdr hAdm.headerRead).1
    · have hYRNe1 : UInt32.ofNat wR.value ≠ 1 := mt (natRep_eq_one_iff hRepR).mp hy0
      rw [ite_eq_right hYRNe1]; exact UInt32.and_zero
  have hEnterLimbs : ∀ (Q : Wasm.Assertion Unit),
      Wasm.wp n (shiftLeftLimbsProg inst.core.naturalCountIdx inst.core.makeNaturalIdx inst.bigAllocIdx)
        (fun cont => match cont with
          | .Return st vs => Q (.Return st vs)
          | .Trap st msg => Q (.Trap st msg)
          | _ => False) b { entry with values := [] } {} →
      Wasm.wp n shlFn.body Q b entry {} := by
    intro Q hCont
    refine hValPrefix Q ?_
    simp only [List.cons_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 =
        some (.i32 (UInt32.ofNat wL.value)) from hE0,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hWNe1]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 1 =
        some (.i32 (UInt32.ofNat wR.value)) from hE1,
      show ({ entry with values := [.i32 (if UInt32.ofNat wR.value = 1 then 1 else 0)] } :
        Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat wL.value)) from hE0,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons, hAndZero]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    exact Wasm.wp.conseq (fun c hc => by
      cases c with
      | Return st vs => exact hc
      | Trap st msg => exact hc
      | _ => exact False.elim hc) hCont
  -- Common prefix of `shiftLeftLimbsProg` up to setting `countLocal` (local 7):
  set cx := (naturalLimbs x).length
  set cy := (naturalLimbs y).length
  have hCxPos : 0 < cx := naturalLimbs_length_pos x
  have hCxLt : cx < 536870908 := naturalRep_limbCount_lt_max hMem hRepL
  have hCyPos : 0 < cy := naturalLimbs_length_pos y
  have hCyLt : cy < 536870908 := naturalRep_limbCount_lt_max hMem hRepR
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hGlob : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (alloc.store rel).frontier).1
  have hLimbsPrefix :
      let rawShift : UInt64 := if cy = 1 then naturalLimbAt y 0 else 34359738368
      let qSat : Nat := if rawShift.toNat < 34359738368 then rawShift.toNat / 64 else 536870912
      let rSat : Nat := rawShift.toNat % 64
      let top := naturalLimbAt x (cx - 1)
      let topCarry := shiftCarry64 rSat top
      let cSat : Nat := cx + qSat + (if topCarry = 0 then 0 else 1)
      ∀ (Q : Wasm.Assertion Unit),
        (∀ loc : Wasm.Locals,
          loc.params.length = 2 → loc.locals.length = 10 →
          loc.get 0 = some (.i32 (UInt32.ofNat wL.value)) →
          loc.get 2 = some (.i32 (UInt32.ofNat cx)) →
          loc.get 6 = some (.i32 (UInt32.ofNat qSat)) →
          loc.get 7 = some (.i32 (UInt32.ofNat cSat)) →
          loc.get 9 = some (.i64 (UInt64.ofNat rSat)) →
          loc.get 10 = some (.i64 top) →
          loc.get 11 = some (.i64 topCarry) →
          Wasm.wp n [
            .localGet 7, .const 1, .eq,
            .iff 0 0 [
              .localGet 10, .localGet 9, .shlI64, .localSet 10,
              .localGet 10, .wrapI64,
              .localGet 10, .constI64 32, .shrUI64, .wrapI64,
              .call inst.core.makeNaturalIdx, .extendUI32, .wrapI64, .ret] [],
            .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
            .localGet 7, .call inst.bigAllocIdx, .localSet 8,
            .const 0, .localSet 5,
            .loop 0 0 [
              .localGet 5, .localGet 6, .ltU,
              .iff 0 0 (shiftLimbAddrProg 8 5 ++ [
                .constI64 0, .store64 0,
                .localGet 5, .const 1, .add, .localSet 5,
                .br 1]) []],
            .const 0, .localSet 4,
            .constI64 0, .localSet 11,
            .loop 0 0 (shiftLoadLimbProg 0 4 10 ++ shiftLimbAddrProg 8 5 ++ [
              .localGet 10, .localGet 9, .shlI64, .localGet 11, .orI64, .store64 0] ++
              shiftLeftCarryProg ++ [
              .localGet 5, .const 1, .add, .localSet 5,
              .localGet 4, .const 1, .add, .localSet 4,
              .localGet 4, .localGet 2, .ltU, .iff 0 0 [.br 1] []]),
            .localGet 11, .eqzI64,
            .iff 0 0 [] (shiftLimbAddrProg 8 5 ++ [.localGet 11, .store64 0]),
            .localGet 8, .extendUI32, .wrapI64, .ret]
            (fun cont => match cont with
              | .Return st vs => Q (.Return st vs)
              | .Trap st msg => Q (.Trap st msg)
              | _ => False) b { loc with values := [] } {}) →
        Wasm.wp n shlFn.body Q b entry {} := by
    intro rawShift qSat rSat top topCarry cSat Q hCont
    let Q' : Wasm.Assertion Unit := fun cont => match cont with
      | .Return st vs => Q (.Return st vs)
      | .Trap st msg => Q (.Trap st msg)
      | _ => False
    refine hEnterLimbs Q ?_
    change Wasm.wp n (shiftLeftLimbsProg inst.core.naturalCountIdx inst.core.makeNaturalIdx inst.bigAllocIdx)
      Q' b { entry with values := [] } {}
    unfold shiftLeftLimbsProg
    simp only [List.cons_append, List.append_assoc, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 1 =
        some (.i32 (UInt32.ofNat wR.value)) from hE1]
    apply Wasm.wp_call_tw (shiftLeftCore_naturalCount inst hMem hRepR (tail := []))
    rintro f1 _ ⟨hF1, rfl⟩; rw [hF1]
    have hCyDef : (naturalLimbs y).length = cy := rfl
    rw [hCyDef]
    obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { entry with values := [.i32 (UInt32.ofNat cy)] })
      (value := .i32 (UInt32.ofNat cy)) (index := 3) (by dsimp only; omega)
    obtain ⟨hL3P, hL3L⟩ := FirTalos.Correctness.locals_lengths_of_set? hS3; dsimp only at hL3P hL3L
    have hU3 := FirTalos.Correctness.localUpdate_of_set? hS3
    obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l3 with values := [.i32 0] }) (value := .i32 0) (index := 4) (by dsimp only; omega)
    obtain ⟨hL4P, hL4L⟩ := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4P hL4L
    have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
    have h4_0 : l4.get 0 = some (.i32 (UInt32.ofNat wL.value)) :=
      (hU4.2 (by decide)).trans ((hU3.2 (by decide)).trans hE0)
    have h4_1 : l4.get 1 = some (.i32 (UInt32.ofNat wR.value)) :=
      (hU4.2 (by decide)).trans ((hU3.2 (by decide)).trans hE1)
    have h4_3 : l4.get 3 = some (.i32 (UInt32.ofNat cy)) := (hU4.2 (by decide)).trans hU3.1
    simp only [Wasm.wp_localSet_cons, hS3, Wasm.wp_const_cons, hS4, Wasm.wp_localGet_cons,
      show ({ l4 with values := [] } : Wasm.Locals).get 3 = some (.i32 (UInt32.ofNat cy)) from h4_3,
      Wasm.wp_eq_cons]
    have hAfterRaw : ∀ l9 : Wasm.Locals,
        l9.params.length = 2 → l9.locals.length = 10 →
        l9.get 0 = some (.i32 (UInt32.ofNat wL.value)) →
        l9.get 9 = some (.i64 rawShift) →
        Wasm.wp n ([
          .localGet 9, .constI64 34359738368, .ltUI64,
          .iff 0 0 [.localGet 9, .constI64 6, .shrUI64, .wrapI64, .localSet 6]
            [.const 536870912, .localSet 6],
          .localGet 9, .constI64 63, .andI64, .localSet 9,
          .localGet 0, .call inst.core.naturalCountIdx, .localSet 2,
          .localGet 2, .const 1, .sub, .localSet 4] ++
          shiftLoadLimbProg 0 4 10 ++ shiftLeftCarryProg ++ [
          .localGet 2, .localGet 6, .add,
          .localGet 11, .eqzI64, .eqz, .add, .localSet 7,
          .localGet 7, .const 1, .eq,
          .iff 0 0 [
            .localGet 10, .localGet 9, .shlI64, .localSet 10,
            .localGet 10, .wrapI64,
            .localGet 10, .constI64 32, .shrUI64, .wrapI64,
            .call inst.core.makeNaturalIdx, .extendUI32, .wrapI64, .ret] [],
          .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
          .localGet 7, .call inst.bigAllocIdx, .localSet 8,
          .const 0, .localSet 5,
          .loop 0 0 [
            .localGet 5, .localGet 6, .ltU,
            .iff 0 0 (shiftLimbAddrProg 8 5 ++ [
              .constI64 0, .store64 0,
              .localGet 5, .const 1, .add, .localSet 5,
              .br 1]) []],
          .const 0, .localSet 4,
          .constI64 0, .localSet 11,
          .loop 0 0 (shiftLoadLimbProg 0 4 10 ++ shiftLimbAddrProg 8 5 ++ [
            .localGet 10, .localGet 9, .shlI64, .localGet 11, .orI64, .store64 0] ++
            shiftLeftCarryProg ++ [
            .localGet 5, .const 1, .add, .localSet 5,
            .localGet 4, .const 1, .add, .localSet 4,
            .localGet 4, .localGet 2, .ltU, .iff 0 0 [.br 1] []]),
          .localGet 11, .eqzI64,
          .iff 0 0 [] (shiftLimbAddrProg 8 5 ++ [.localGet 11, .store64 0]),
          .localGet 8, .extendUI32, .wrapI64, .ret]) Q' b { l9 with values := [] } {} := by
      intro l9 hP9 hL9 h9_0 h9_9
      have hAfterQ : ∀ l6 : Wasm.Locals,
          l6.params.length = 2 → l6.locals.length = 10 →
          l6.get 0 = some (.i32 (UInt32.ofNat wL.value)) →
          l6.get 6 = some (.i32 (UInt32.ofNat qSat)) →
          l6.get 9 = some (.i64 rawShift) →
          Wasm.wp n ([
            .localGet 9, .constI64 63, .andI64, .localSet 9,
            .localGet 0, .call inst.core.naturalCountIdx, .localSet 2,
            .localGet 2, .const 1, .sub, .localSet 4] ++
            shiftLoadLimbProg 0 4 10 ++ shiftLeftCarryProg ++ [
            .localGet 2, .localGet 6, .add,
            .localGet 11, .eqzI64, .eqz, .add, .localSet 7,
            .localGet 7, .const 1, .eq,
            .iff 0 0 [
              .localGet 10, .localGet 9, .shlI64, .localSet 10,
              .localGet 10, .wrapI64,
              .localGet 10, .constI64 32, .shrUI64, .wrapI64,
              .call inst.core.makeNaturalIdx, .extendUI32, .wrapI64, .ret] [],
            .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
            .localGet 7, .call inst.bigAllocIdx, .localSet 8,
            .const 0, .localSet 5,
            .loop 0 0 [
              .localGet 5, .localGet 6, .ltU,
              .iff 0 0 (shiftLimbAddrProg 8 5 ++ [
                .constI64 0, .store64 0,
                .localGet 5, .const 1, .add, .localSet 5,
                .br 1]) []],
            .const 0, .localSet 4,
            .constI64 0, .localSet 11,
            .loop 0 0 (shiftLoadLimbProg 0 4 10 ++ shiftLimbAddrProg 8 5 ++ [
              .localGet 10, .localGet 9, .shlI64, .localGet 11, .orI64, .store64 0] ++
              shiftLeftCarryProg ++ [
              .localGet 5, .const 1, .add, .localSet 5,
              .localGet 4, .const 1, .add, .localSet 4,
              .localGet 4, .localGet 2, .ltU, .iff 0 0 [.br 1] []]),
            .localGet 11, .eqzI64,
            .iff 0 0 [] (shiftLimbAddrProg 8 5 ++ [.localGet 11, .store64 0]),
            .localGet 8, .extendUI32, .wrapI64, .ret]) Q' b { l6 with values := [] } {} := by
        intro l6 hP6 hL6 h6_0 h6_6 h6_9
        have hAnd63 : rawShift &&& 63 = UInt64.ofNat rSat := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
            UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
        obtain ⟨l9', hS9'⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l6 with values := [.i64 (UInt64.ofNat rSat)] })
          (value := .i64 (UInt64.ofNat rSat)) (index := 9) (by dsimp only; omega)
        obtain ⟨hL9'P, hL9'L⟩ := FirTalos.Correctness.locals_lengths_of_set? hS9'; dsimp only at hL9'P hL9'L
        have hU9' := FirTalos.Correctness.localUpdate_of_set? hS9'
        have h9'_0 : l9'.get 0 = some (.i32 (UInt32.ofNat wL.value)) := (hU9'.2 (by decide)).trans h6_0
        have h9'_6 : l9'.get 6 = some (.i32 (UInt32.ofNat qSat)) := (hU9'.2 (by decide)).trans h6_6
        simp only [List.cons_append, List.append_assoc, Wasm.wp_localGet_cons,
          show ({ l6 with values := [] } : Wasm.Locals).get 9 = some (.i64 rawShift) from h6_9,
          Wasm.wp_constI64_cons, Wasm.wp_andI64_cons, hAnd63, Wasm.wp_localSet_cons, hS9',
          show ({ l9' with values := [] } : Wasm.Locals).get 0 =
            some (.i32 (UInt32.ofNat wL.value)) from h9'_0]
        apply Wasm.wp_call_tw (shiftLeftCore_naturalCount inst hMem hRepL (tail := []))
        rintro f2 _ ⟨hF2, rfl⟩; rw [hF2]
        have hCxDef : (naturalLimbs x).length = cx := rfl
        rw [hCxDef]
        obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l9' with values := [.i32 (UInt32.ofNat cx)] })
          (value := .i32 (UInt32.ofNat cx)) (index := 2) (by dsimp only; omega)
        obtain ⟨hL2P, hL2L⟩ := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2P hL2L
        have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
        have hSub1 : UInt32.ofNat cx - 1 = UInt32.ofNat (cx - 1) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub_of_le (UInt32.ofNat cx) 1 (by
            rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]; exact hCxPos),
            UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega),
            UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]; rfl
        obtain ⟨l4', hS4'⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l2 with values := [.i32 (UInt32.ofNat (cx - 1))] })
          (value := .i32 (UInt32.ofNat (cx - 1))) (index := 4) (by dsimp only; omega)
        obtain ⟨hL4'P, hL4'L⟩ := FirTalos.Correctness.locals_lengths_of_set? hS4'; dsimp only at hL4'P hL4'L
        have hU4' := FirTalos.Correctness.localUpdate_of_set? hS4'
        have h4'_0 : l4'.get 0 = some (.i32 (UInt32.ofNat wL.value)) :=
          (hU4'.2 (by decide)).trans ((hU2.2 (by decide)).trans h9'_0)
        have h4'_2 : l4'.get 2 = some (.i32 (UInt32.ofNat cx)) := (hU4'.2 (by decide)).trans hU2.1
        have h4'_6 : l4'.get 6 = some (.i32 (UInt32.ofNat qSat)) :=
          (hU4'.2 (by decide)).trans ((hU2.2 (by decide)).trans h9'_6)
        have h4'_9 : l4'.get 9 = some (.i64 (UInt64.ofNat rSat)) :=
          (hU4'.2 (by decide)).trans ((hU2.2 (by decide)).trans hU9'.1)
        simp only [Wasm.wp_localSet_cons, hS2, Wasm.wp_localGet_cons,
          show ({ l2 with values := [] } : Wasm.Locals).get 2 = some (.i32 (UInt32.ofNat cx)) from hU2.1,
          Wasm.wp_const_cons, Wasm.wp_sub_cons, hSub1, hS4']
        refine wp_shiftLoadLimb hMem hRepL (by omega) h4'_0 hU4'.1 (by omega) fun l10 hL10P hL10L hU10 h10Other => ?_
        have h10_0 : l10.get 0 = some (.i32 (UInt32.ofNat wL.value)) := (h10Other 0 (by decide)).trans h4'_0
        have h10_2 : l10.get 2 = some (.i32 (UInt32.ofNat cx)) := (h10Other 2 (by decide)).trans h4'_2
        have h10_6 : l10.get 6 = some (.i32 (UInt32.ofNat qSat)) := (h10Other 6 (by decide)).trans h4'_6
        have h10_9 : l10.get 9 = some (.i64 (UInt64.ofNat rSat)) := (h10Other 9 (by decide)).trans h4'_9
        refine wp_shiftLeftCarry (Nat.mod_lt _ (by decide)) h10_9 hU10 (by omega) fun l11 hL11P hL11L hU11 h11Other => ?_
        have h11_0 : l11.get 0 = some (.i32 (UInt32.ofNat wL.value)) := (h11Other 0 (by decide)).trans h10_0
        have h11_2 : l11.get 2 = some (.i32 (UInt32.ofNat cx)) := (h11Other 2 (by decide)).trans h10_2
        have h11_6 : l11.get 6 = some (.i32 (UInt32.ofNat qSat)) := (h11Other 6 (by decide)).trans h10_6
        have h11_9 : l11.get 9 = some (.i64 (UInt64.ofNat rSat)) := (h11Other 9 (by decide)).trans h10_9
        have h11_10 : l11.get 10 = some (.i64 top) := (h11Other 10 (by decide)).trans hU10
        have hEqzCarry : (if (if topCarry = 0 then (1 : UInt32) else 0) = 0 then (1 : UInt32) else 0) =
            UInt32.ofNat (if topCarry = 0 then 0 else 1) := by
          by_cases hC0 : topCarry = 0 <;> simp [hC0]
        have hCountAdd : UInt32.ofNat (if topCarry = 0 then 0 else 1) + (UInt32.ofNat qSat + UInt32.ofNat cx) =
            UInt32.ofNat cSat := by
          rw [UInt32.add_comm, UInt32.add_comm (UInt32.ofNat qSat),
            ← UInt32.ofNat_add, ← UInt32.ofNat_add]
        obtain ⟨l7, hS7⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l11 with values := [.i32 (UInt32.ofNat cSat)] })
          (value := .i32 (UInt32.ofNat cSat)) (index := 7) (by dsimp only; omega)
        obtain ⟨hL7P, hL7L⟩ := FirTalos.Correctness.locals_lengths_of_set? hS7; dsimp only at hL7P hL7L
        have hU7 := FirTalos.Correctness.localUpdate_of_set? hS7
        simp only [Wasm.wp_localGet_cons,
          show ({ l11 with values := [] } : Wasm.Locals).get 2 = some (.i32 (UInt32.ofNat cx)) from h11_2,
          show ({ l11 with values := [.i32 (UInt32.ofNat cx)] } : Wasm.Locals).get 6 =
            some (.i32 (UInt32.ofNat qSat)) from h11_6,
          Wasm.wp_add_cons,
          show ({ l11 with values := [.i32 (UInt32.ofNat qSat + UInt32.ofNat cx)] } : Wasm.Locals).get 11 =
            some (.i64 topCarry) from hU11,
          Wasm.wp_eqzI64_cons, Wasm.wp_eqz_cons, hEqzCarry, hCountAdd]
        rw [Wasm.wp_localSet_cons]
        dsimp only
        rw [hS7]
        dsimp only
        exact hCont l7 (by omega) (by omega)
          ((hU7.2 (by decide)).trans h11_0) ((hU7.2 (by decide)).trans h11_2)
          ((hU7.2 (by decide)).trans h11_6) hU7.1
          ((hU7.2 (by decide)).trans h11_9) ((hU7.2 (by decide)).trans h11_10)
          ((hU7.2 (by decide)).trans hU11)
      simp only [List.cons_append, Wasm.wp_localGet_cons,
        show ({ l9 with values := [] } : Wasm.Locals).get 9 = some (.i64 rawShift) from h9_9,
        Wasm.wp_constI64_cons, Wasm.wp_ltUI64_cons]
      by_cases hRawSmall : rawShift.toNat < 34359738368
      · have hLt64 : rawShift < 34359738368 := by
          rw [UInt64.lt_iff_toNat_lt]; exact hRawSmall
        rw [ite_eq_left hLt64]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        have hShrWrap : UInt32.ofNat ((rawShift >>> ((6 : UInt64) % 64)).toNat % 2 ^ 32) = UInt32.ofNat qSat := by
          apply UInt32.toNat_inj.mp
          have hQEq : qSat = rawShift.toNat / 64 := ite_eq_left hRawSmall
          rw [UInt64.toNat_shiftRight, show ((6 : UInt64) % 64).toNat = 6 from rfl,
            Nat.mod_eq_of_lt (by decide : 6 < 64), Nat.shiftRight_eq_div_pow, show 2 ^ 6 = 64 from rfl,
            hQEq, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨l6, hS6⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l9 with values := [.i32 (UInt32.ofNat qSat)] })
          (value := .i32 (UInt32.ofNat qSat)) (index := 6) (by dsimp only; omega)
        obtain ⟨hL6P, hL6L⟩ := FirTalos.Correctness.locals_lengths_of_set? hS6; dsimp only at hL6P hL6L
        have hU6 := FirTalos.Correctness.localUpdate_of_set? hS6
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        rw [Wasm.wp_localGet_cons,
          show ({ l9 with values := [] } : Wasm.Locals).get 9 = some (.i64 rawShift) from h9_9]
        dsimp only
        rw [Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons]
        dsimp only
        rw [Wasm.wp_wrapI64_cons]
        dsimp only
        rw [hShrWrap, Wasm.wp_localSet_cons]
        dsimp only
        rw [hS6]
        dsimp only
        rw [Wasm.wp_nil]
        dsimp only
        exact hAfterQ l6 (by omega) (by omega) ((hU6.2 (by decide)).trans h9_0) hU6.1
          ((hU6.2 (by decide)).trans h9_9)
      · have hNotLt64 : ¬ (rawShift < 34359738368) := by
          rw [UInt64.lt_iff_toNat_lt]; exact hRawSmall
        have hQEq : qSat = 536870912 := ite_eq_right hRawSmall
        rw [ite_eq_right hNotLt64]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        obtain ⟨l6, hS6⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l9 with values := [.i32 (UInt32.ofNat qSat)] })
          (value := .i32 (UInt32.ofNat qSat)) (index := 6) (by dsimp only; omega)
        obtain ⟨hL6P, hL6L⟩ := FirTalos.Correctness.locals_lengths_of_set? hS6; dsimp only at hL6P hL6L
        have hU6 := FirTalos.Correctness.localUpdate_of_set? hS6
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        rw [Wasm.wp_const_cons,
          show (536870912 : UInt32) = UInt32.ofNat qSat from by rw [hQEq]; rfl,
          Wasm.wp_localSet_cons]
        dsimp only
        rw [hS6]
        dsimp only
        rw [Wasm.wp_nil]
        dsimp only
        exact hAfterQ l6 (by omega) (by omega) ((hU6.2 (by decide)).trans h9_0) hU6.1
          ((hU6.2 (by decide)).trans h9_9)
    by_cases hCy1 : cy = 1
    · rw [ite_eq_left (by rw [hCy1]; rfl)]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [← List.append_nil (shiftLoadLimbProg 1 4 9)]
      refine wp_shiftLoadLimb hMem hRepR (by omega) h4_1 hU4.1 (by omega) fun l9 hL9P hL9L hU9 h9Other => ?_
      rw [Wasm.wp_nil]
      exact hAfterRaw l9 (by omega) (by omega) ((h9Other 0 (by decide)).trans h4_0)
        (by simpa [rawShift, hCy1] using hU9)
    · have hCyNe1 : UInt32.ofNat cy ≠ 1 := by
        intro hEq
        have h1 := congrArg UInt32.toNat hEq
        rw [UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)] at h1; exact hCy1 h1
      rw [ite_eq_right hCyNe1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      obtain ⟨l9, hS9⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l4 with values := [.i64 34359738368] })
        (value := .i64 34359738368) (index := 9) (by dsimp only; omega)
      obtain ⟨hL9P, hL9L⟩ := FirTalos.Correctness.locals_lengths_of_set? hS9; dsimp only at hL9P hL9L
      have hU9 := FirTalos.Correctness.localUpdate_of_set? hS9
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_constI64_cons]
      rw [Wasm.wp_localSet_cons]; dsimp only; rw [hS9]; dsimp only; rw [Wasm.wp_nil]
      exact hAfterRaw l9 (by omega) (by omega) ((hU9.2 (by decide)).trans h4_0)
        (by simpa [rawShift, hCy1] using hU9.1)
  -- Now split on `y < 34359738368` vs `34359738368 ≤ y`:
  by_cases hySmall : y < 34359738368
  · have hYLt64 : y < UInt64.size := by change y < 18446744073709551616; omega
    have hCy1 : cy = 1 := (naturalLimbs_length_eq_one_iff y).mpr hYLt64
    have hRawY : (if cy = 1 then naturalLimbAt y 0 else 34359738368) = UInt64.ofNat y := by
      rw [ite_eq_left hCy1, naturalLimbAt_eq_of_lt64 hYLt64]
    have hRawToNat : (UInt64.ofNat y).toNat = y := UInt64.toNat_ofNat_of_lt' hYLt64
    set q := y / 64
    set r := y % 64
    have hr : r < 64 := Nat.mod_lt y (by decide)
    set top := naturalLimbAt x (cx - 1)
    set topCarry := shiftCarry64 r top
    set k := (naturalLimbs (x <<< y)).length
    have hKEq : k = cx + q + (if topCarry = 0 then 0 else 1) := naturalLimbs_shiftLeft_length hxPos
    have hKLt32 : k < UInt32.size := by rw [hKEq, hU]; split <;> omega
    have hQSatEq : (if (if cy = 1 then naturalLimbAt y 0 else 34359738368).toNat < 34359738368
        then (if cy = 1 then naturalLimbAt y 0 else 34359738368).toNat / 64 else 536870912) = q := by
      rw [hRawY, hRawToNat, ite_eq_left hySmall]
    have hRSatEq : (if cy = 1 then naturalLimbAt y 0 else 34359738368).toNat % 64 = r := by
      rw [hRawY, hRawToNat]
    -- Case 3a: `k = 1` (single-limb result `x <<< y < 2^64`)
    by_cases hK1 : k = 1
    · have hShlLt64 : x <<< y < UInt64.size := (naturalLimbs_length_eq_one_iff (x <<< y)).mp hK1
      have hCx1 : cx = 1 := by omega
      have hQ0 : q = 0 := by omega
      have hYEqR : y = r := by omega
      have hXLt64 : x < UInt64.size := (naturalLimbs_length_eq_one_iff x).mp hCx1
      have hTopX : top = UInt64.ofNat x := by
        simp only [top, hCx1, Nat.sub_self]; exact naturalLimbAt_eq_of_lt64 hXLt64
      have hShl64 : top <<< (UInt64.ofNat r % 64) = UInt64.ofNat (x <<< y) := by
        apply UInt64.toNat_inj.mp
        rw [hTopX, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' hXLt64,
          UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hr (by decide)),
          show (64 : UInt64).toNat = 64 from rfl, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr,
          ← hYEqR, UInt64.toNat_ofNat_of_lt' hShlLt64, Nat.mod_eq_of_lt hShlLt64]
      have hShr32Mod : (32 : UInt64) % 64 = 32 := rfl
      by_cases hFits : x <<< y ≤ maxImmediatePayload
      · refine .immediate hFits (terminatesWith_of_wp_closed inst.closed hFound (hLimbsPrefix _ fun loc hPL hLocL _ _ _ h7 h9 h10 _ => ?_))
        rw [hQSatEq, hRSatEq, ← hKEq, hK1] at h7
        rw [hRSatEq] at h9
        obtain ⟨l10', hS10'⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i64 (UInt64.ofNat (x <<< y))] })
          (value := .i64 (UInt64.ofNat (x <<< y))) (index := 10) (by dsimp only; omega)
        have hU10' := FirTalos.Correctness.localUpdate_of_set? hS10'
        have hLoEq : (UInt64.ofNat (x <<< y)).toUInt32 = UInt32.ofNat (x <<< y) := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hShlLt64,
            Nat.mod_eq_of_lt (by unfold maxImmediatePayload at hFits; omega),
            UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hFits; rw [hU]; omega)]
        have hHiEq : ((UInt64.ofNat (x <<< y)) >>> (32 : UInt64)).toUInt32 = 0 := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hShlLt64,
            show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by decide : 32 < 64),
            Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by unfold maxImmediatePayload at hFits; omega)]
          rfl
        simp only [List.cons_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 7 = some (.i32 1) from h7,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 10 = some (.i64 top) from h10,
          show ({ loc with values := [.i64 top] } : Wasm.Locals).get 9 = some (.i64 (UInt64.ofNat r)) from h9,
          Wasm.wp_shlI64_cons, hShl64, Wasm.wp_localSet_cons, hS10',
          show ({ l10' with values := [] } : Wasm.Locals).get 10 =
            some (.i64 (UInt64.ofNat (x <<< y))) from hU10'.1,
          Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hLoEq,
          show ({ l10' with values := [.i32 (UInt32.ofNat (x <<< y))] } : Wasm.Locals).get 10 =
            some (.i64 (UInt64.ofNat (x <<< y))) from hU10'.1,
          Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hShr32Mod, hHiEq]
        apply Wasm.wp_call_tw (shiftLeftCore_makeNatural_immediate inst hFits (tail := []))
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_extend_wrap_eq,
          Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR]
        exact ⟨trivial, rfl⟩
      · have hLarge : maxImmediatePayload < x <<< y := Nat.lt_of_not_le hFits
        rcases natural_allocBlock_dispatch alloc rel inst.allocAdapted
            (by simp [inst.closed]) (by simpa [inst.closed] using inst.allocAt) inst.memory32
            hLarge (by omega) with
          ⟨s', rest, addr, b1, hAllocIn, hAddrFit, hAddrIn, _, _, _, _, _, hAllocRun, hRel'⟩ |
          ⟨hNoExact, hNoRoom, hAllocOom, hFullOom, hViewOom⟩
        · have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes := by
            rw [hK1]; decide
          rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
          have hMakeRun := makeNatural_oneLimb_runs inst.closed inst.oneLimbFound inst.allocFound
            inst.core.makeNaturalAdapted (by simpa [inst.closed] using inst.core.makeNaturalAt)
            inst.oneLimbAdapted inst.oneLimbAt
            hLarge hShlLt64 hAllocRun
            (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
            (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
          refine .allocated hLarge s' rest addr
            { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x <<< y) }
            hAllocIn hRel'
            (terminatesWith_of_wp_closed inst.closed hFound (hLimbsPrefix _ fun loc hPL hLocL _ _ _ h7 h9 h10 _ => ?_))
          rw [hQSatEq, hRSatEq, ← hKEq, hK1] at h7
          rw [hRSatEq] at h9
          obtain ⟨l10', hS10'⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { loc with values := [.i64 (UInt64.ofNat (x <<< y))] })
            (value := .i64 (UInt64.ofNat (x <<< y))) (index := 10) (by dsimp only; omega)
          have hU10' := FirTalos.Correctness.localUpdate_of_set? hS10'
          simp only [List.cons_append, Wasm.wp_localGet_cons,
            show ({ loc with values := [] } : Wasm.Locals).get 7 = some (.i32 1) from h7,
            Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
            show ({ loc with values := [] } : Wasm.Locals).get 10 = some (.i64 top) from h10,
            show ({ loc with values := [.i64 top] } : Wasm.Locals).get 9 = some (.i64 (UInt64.ofNat r)) from h9,
            Wasm.wp_shlI64_cons, hShl64, Wasm.wp_localSet_cons, hS10',
            show ({ l10' with values := [] } : Wasm.Locals).get 10 =
              some (.i64 (UInt64.ofNat (x <<< y))) from hU10'.1,
            Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32,
            show ({ l10' with values := [.i32 (UInt64.ofNat (x <<< y)).toUInt32] } : Wasm.Locals).get 10 =
              some (.i64 (UInt64.ofNat (x <<< y))) from hU10'.1,
            Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hShr32Mod]
          apply Wasm.wp_call_tw hMakeRun
          rintro _ _ ⟨rfl, rfl⟩
          simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_extend_wrap_eq,
            Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR]
          exact ⟨trivial, rfl⟩
        · have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes := by
            rw [hK1]; decide
          rw [hBytesEq] at hAllocOom
          have hMakeOom := makeNatural_oneLimb_oom_runs inst.closed inst.oneLimbFound inst.allocFound
            inst.core.makeNaturalAdapted (by simpa [inst.closed] using inst.core.makeNaturalAt)
            inst.oneLimbAdapted inst.oneLimbAt
            hLarge hShlLt64 hAllocOom (tail := [])
          refine .oom hLarge (.inr ⟨hNoExact, hNoRoom⟩) hFullOom hViewOom
            (run_trap_of_wp_closed inst.closed hFound (hLimbsPrefix _ fun loc hPL hLocL _ _ _ h7 h9 h10 _ => ?_))
          rw [hQSatEq, hRSatEq, ← hKEq, hK1] at h7
          rw [hRSatEq] at h9
          obtain ⟨l10', hS10'⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { loc with values := [.i64 (UInt64.ofNat (x <<< y))] })
            (value := .i64 (UInt64.ofNat (x <<< y))) (index := 10) (by dsimp only; omega)
          have hU10' := FirTalos.Correctness.localUpdate_of_set? hS10'
          simp only [List.cons_append, Wasm.wp_localGet_cons,
            show ({ loc with values := [] } : Wasm.Locals).get 7 = some (.i32 1) from h7,
            Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
            show ({ loc with values := [] } : Wasm.Locals).get 10 = some (.i64 top) from h10,
            show ({ loc with values := [.i64 top] } : Wasm.Locals).get 9 = some (.i64 (UInt64.ofNat r)) from h9,
            Wasm.wp_shlI64_cons, hShl64, Wasm.wp_localSet_cons, hS10',
            show ({ l10' with values := [] } : Wasm.Locals).get 10 =
              some (.i64 (UInt64.ofNat (x <<< y))) from hU10'.1,
            Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32,
            show ({ l10' with values := [.i32 (UInt64.ofNat (x <<< y)).toUInt32] } : Wasm.Locals).get 10 =
              some (.i64 (UInt64.ofNat (x <<< y))) from hU10'.1,
            Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hShr32Mod]
          exact wp_call_trap hMakeOom rfl
    -- Case 3b & 3c: `2 ≤ k` (`maxImmediatePayload < x <<< y`)
    have hKGe2 : 2 ≤ k := by have := naturalLimbs_length_pos (x <<< y); omega
    have hLarge : maxImmediatePayload < x <<< y := by
      have hGe64 := naturalLimbs_ge_pow_pred (x <<< y) hKGe2
      unfold maxImmediatePayload; change 2147483647 < _; change 18446744073709551616 ^ (k - 1) ≤ _ at hGe64
      have hPow1 : 18446744073709551616 ≤ 18446744073709551616 ^ (k - 1) :=
        Nat.le_self_pow (by omega) 18446744073709551616
      omega
    have hKNe1 : UInt32.ofNat k ≠ 1 := by
      intro hEq
      have h1 := congrArg UInt32.toNat hEq
      rw [UInt32.toNat_ofNat_of_lt' hKLt32] at h1
      change k = 1 at h1; omega
    by_cases hKBig : 536870908 ≤ k
    · -- Case 3b: `536870908 ≤ k` -> `bigAllocate_oom_cap_runs`
      have hOom := alloc.oom rel
      have hBigCap := bigAllocate_oom_cap_runs inst.closed inst.oomFound inst.allocFound
        inst.bigAllocAdapted inst.bigAllocAt inst.oomAdapted inst.oomAt hGlob hKBig hKLt32
        (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
      refine .oom hLarge (.inl hKBig) hOom.1 hOom.2
        (run_trap_of_wp_closed inst.closed hFound (hLimbsPrefix _ fun loc _ _ _ _ _ h7 _ _ _ => ?_))
      rw [hQSatEq, hRSatEq, ← hKEq] at h7
      simp only [List.cons_append, Wasm.wp_localGet_cons,
        show ({ loc with values := [] } : Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat k)) from h7,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hKNe1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons,
        show ({ loc with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
          Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat k)) from h7]
      exact wp_call_trap hBigCap rfl
    · -- Case 3c: `2 ≤ k < 536870908`
      have hKLt : k < 536870908 := Nat.lt_of_not_le hKBig
      rcases natural_allocBlock_dispatch alloc rel inst.allocAdapted
          (by simp [inst.closed]) (by simpa [inst.closed] using inst.allocAt) inst.memory32
          hLarge hKLt with
        ⟨s', rest, addr, b1, hAllocIn, hAddrFit, hAddrIn, hPagesLe, hCapB1,
          hLiveUnch, _, hAddrLoc, hAllocRun, hRel'⟩ |
        ⟨hNoExact, hNoRoom, hAllocOom, hFullOom, hViewOom⟩
      · have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes * k := by
          unfold align8 headerBytes naturalLimbBytes; omega
        rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
        have hAddrFit32 : (UInt32.ofNat addr.value).toNat + (headerBytes + naturalLimbBytes * k) ≤ UInt32.size := by
          rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega
        have hAddrIn32 : (UInt32.ofNat addr.value).toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
          rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega
        have hBigRun := bigAllocate_nat_runs inst.closed inst.oomFound inst.allocFound
          inst.bigAllocAdapted inst.bigAllocAt hKLt hAllocRun hAddrIn32 (tail := [])
        refine .allocated hLarge s' rest addr
          { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x <<< y) }
          hAllocIn hRel'
          (terminatesWith_of_wp_closed inst.closed hFound (hLimbsPrefix _ fun loc hPL hLocL h0 h2 h6 h7 h9 _ _ => ?_))
        rw [hQSatEq, hRSatEq, ← hKEq] at h7
        rw [hQSatEq] at h6
        rw [hRSatEq] at h9
        simp only [List.cons_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat k)) from h7,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hKNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localGet_cons,
          show ({ loc with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
            Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat k)) from h7]
        apply Wasm.wp_call_tw hBigRun
        rintro _ _ ⟨rfl, rfl⟩
        set hdrMem := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
          bigNaturalMarker (UInt32.ofNat k) (UInt32.ofNat (headerBytes + naturalLimbBytes * k))
        obtain ⟨l8, hS8⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 (UInt32.ofNat addr.value)] })
          (value := .i32 (UInt32.ofNat addr.value)) (index := 8) (by dsimp only; omega)
        have hL8 := FirTalos.Correctness.locals_lengths_of_set? hS8; dsimp only at hL8
        have hU8 := FirTalos.Correctness.localUpdate_of_set? hS8
        obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l8 with values := [.i32 0] })
          (value := .i32 0) (index := 5) (by dsimp only; omega)
        have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
        have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
        simp only [Wasm.wp_localSet_cons, hS8, Wasm.wp_const_cons, hS5]
        have h5_0 : l5.get 0 = some (.i32 (UInt32.ofNat wL.value)) :=
          (hU5.2 (by decide)).trans ((hU8.2 (by decide)).trans h0)
        have h5_2 : l5.get 2 = some (.i32 (UInt32.ofNat cx)) :=
          (hU5.2 (by decide)).trans ((hU8.2 (by decide)).trans h2)
        have h5_6 : l5.get 6 = some (.i32 (UInt32.ofNat q)) :=
          (hU5.2 (by decide)).trans ((hU8.2 (by decide)).trans h6)
        have h5_8 : l5.get 8 = some (.i32 (UInt32.ofNat addr.value)) := (hU5.2 (by decide)).trans hU8.1
        have h5_9 : l5.get 9 = some (.i64 (UInt64.ofNat r)) :=
          (hU5.2 (by decide)).trans ((hU8.2 (by decide)).trans h9)
        have hHdrPages : hdrMem.pages = b1.mem.pages := rfl
        have hHdrOut : ∀ z, z < addr.value ∨ addr.value + (headerBytes + naturalLimbBytes * k) ≤ z →
            hdrMem.bytes z = b1.mem.bytes z := fun z hz =>
          writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ z
            (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; rw [hB, hL] at hAddrFit; rw [hB]; omega)
            (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; rw [hB, hL] at hz; rw [hB]; omega)
        have hAddrLoc' : a.host.runtime.heap.heapCursor ≤ addr.value ∨
            ∃ rb ∈ a.host.runtime.heap.released,
              rb.address.value = addr.value ∧ rb.bytes = headerBytes + naturalLimbBytes * k :=
          hAddrLoc.elim .inl fun ⟨rb, hrb, hA, hB'⟩ => .inr ⟨rb, hrb, congrArg Word32.value hA, hB'.trans hBytesEq⟩
        have hLiveUnch' : ∀ z, heapBase ≤ z → z < a.host.runtime.heap.heapCursor →
            (∀ rb ∈ a.host.runtime.heap.released, z < rb.address.value ∨ rb.address.value + rb.bytes ≤ z) →
            b1.mem.bytes z = b.mem.bytes z := fun z hLo hHi hNR =>
          (hLiveUnch z).elim (fun hIn => absurd hIn (by
            rw [hBytesEq]
            rcases hAddrLoc' with hBump | ⟨rb, hrb, hEqA, hEqB⟩
            · omega
            · rcases hNR rb hrb with h1 | h2 <;> omega)) (fun hAll => hAll z hLo hHi hNR)
        refine wp_shiftZeroLoop (by omega) hKLt hAddrFit hAddrIn hHdrPages (by omega) (by omega)
          hU5.1 h5_6 h5_8 fun lZ hPZ hLZ hZ5 hZOther => ?_
        obtain ⟨l4z, hS4z⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { lZ with values := [.i32 0] })
          (value := .i32 0) (index := 4) (by dsimp only; omega)
        have hL4z := FirTalos.Correctness.locals_lengths_of_set? hS4z; dsimp only at hL4z
        have hU4z := FirTalos.Correctness.localUpdate_of_set? hS4z
        obtain ⟨l11z, hS11z⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l4z with values := [.i64 0] })
          (value := .i64 0) (index := 11) (by dsimp only; omega)
        have hL11z := FirTalos.Correctness.locals_lengths_of_set? hS11z; dsimp only at hL11z
        have hU11z := FirTalos.Correctness.localUpdate_of_set? hS11z
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, hS4z, Wasm.wp_constI64_cons, hS11z]
        refine wp_shiftCopyLoop hMem hRepL hBlkL hPagesLe hCapB1 hLiveUnch' hAddrLoc'
          hHdrPages hHdrOut hr (by omega) hKLt hAddrFit hAddrIn (by omega) (by omega)
          ((hU11z.2 (by decide)).trans ((hU4z.2 (by decide)).trans ((hZOther 0 (by decide)).trans h5_0)))
          ((hU11z.2 (by decide)).trans ((hU4z.2 (by decide)).trans ((hZOther 2 (by decide)).trans h5_2)))
          ((hU11z.2 (by decide)).trans hU4z.1)
          ((hU11z.2 (by decide)).trans ((hU4z.2 (by decide)).trans hZ5))
          ((hU11z.2 (by decide)).trans ((hU4z.2 (by decide)).trans ((hZOther 8 (by decide)).trans h5_8)))
          ((hU11z.2 (by decide)).trans ((hU4z.2 (by decide)).trans ((hZOther 9 (by decide)).trans h5_9)))
          hU11z.1 fun lC hPC hLC hC5 hC8 hC11 => ?_
        have hLimbsExact := naturalLimbs_shiftLeft_exact (y := y) hxPos
        have hWriteNatural := writeLimbsWasm_writeHeader32_eq_writeNaturalBytes b1.mem
          (UInt32.ofNat addr.value) (x <<< y) (by rw [hBytesEq]; exact hAddrFit32)
        simp only [Wasm.wp_localGet_cons,
          show ({ lC with values := [] } : Wasm.Locals).get 11 = some (.i64 topCarry) from hC11,
          Wasm.wp_eqzI64_cons]
        by_cases hC0 : topCarry = 0
        · rw [ite_eq_left hC0]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_nil]
          have hMemDone : writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0
              (List.replicate q 0 ++ shiftedLimbs r (naturalLimbs x)) =
              writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x <<< y) := by
            have hLE : naturalLimbs (x <<< y) = List.replicate q 0 ++ shiftedLimbs r (naturalLimbs x) := by
              simpa [q, r, top, topCarry, cx, hC0] using hLimbsExact
            have hWN := hWriteNatural
            dsimp only at hWN
            rw [show (naturalLimbs (x <<< y)).length = k from rfl, hBytesEq, hLE] at hWN
            exact hWN
          rw [hMemDone]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
            show ({ lC with values := [] } : Wasm.Locals).get 8 =
              some (.i32 (UInt32.ofNat addr.value)) from hC8,
            Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_extend_wrap_eq,
            Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR]
          exact ⟨trivial, rfl⟩
        · rw [ite_eq_right hC0]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
          have hQCLt32 : q + cx < UInt32.size := by rw [hU]; omega
          have hShl3 : UInt32.ofNat (q + cx) <<< (3 % 32 : UInt32) = UInt32.ofNat (8 * (q + cx)) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' hQCLt32,
              UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
            change ((q + cx) <<< 3) % 4294967296 = 8 * (q + cx); rw [Nat.shiftLeft_eq]; omega
          have hAddrEq : UInt32.ofNat (8 * (q + cx)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
              UInt32.ofNat (addr.value + headerBytes + 8 * (q + cx)) := by
            rw [UInt32.add_comm, UInt32.add_comm (UInt32.ofNat headerBytes),
              ← UInt32.ofNat_add, ← UInt32.ofNat_add]
          have hAddrToNat : (UInt32.ofNat (8 * (q + cx)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat =
              addr.value + headerBytes + 8 * (q + cx) := by
            rw [hAddrEq, UInt32.toNat_ofNat_of_lt' (by rw [hB, hL] at hAddrFit; rw [hB]; omega)]
          have hKCarry : k = cx + q + 1 := by simp [hKEq, hC0]
          have hInPages : ¬ ((writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0
              (List.replicate q 0 ++ shiftedLimbs r (naturalLimbs x))).pages * 65536 <
              (UInt32.ofNat (8 * (q + cx)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat + 8) := by
            rw [writeLimbsWasm_pages, hHdrPages, hAddrToNat, ← show wasmPageBytes = 65536 from rfl]
            rw [hB, hL] at hAddrIn; rw [hB]; omega
          have hAddrLimb : UInt32.ofNat (8 * (q + cx)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
              UInt32.ofNat addr.value + UInt32.ofNat (headerBytes + naturalLimbBytes * (q + cx)) := by
            rw [hAddrEq, ← UInt32.ofNat_add, Nat.add_assoc]; rfl
          have hMemDone : (writeLimbsWasm hdrMem (UInt32.ofNat addr.value) 0
              (List.replicate q 0 ++ shiftedLimbs r (naturalLimbs x))).write64
              (UInt32.ofNat (8 * (q + cx)) + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)) topCarry =
              writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x <<< y) := by
            have hLE : naturalLimbs (x <<< y) =
                (List.replicate q 0 ++ shiftedLimbs r (naturalLimbs x)) ++ [topCarry] := by
              have hE := hLimbsExact
              dsimp only at hE
              rw [show y / 64 = q from rfl, show y % 64 = r from rfl,
                show (naturalLimbs x).length = cx from rfl,
                show naturalLimbAt x (cx - 1) = top from rfl,
                show shiftCarry64 r top = topCarry from rfl, ite_eq_right hC0] at hE
              exact hE
            have hLen : (List.replicate q 0 ++ shiftedLimbs r (naturalLimbs x)).length = q + cx := by
              simp [shiftedLimbs_length, cx]
            have hWN := hWriteNatural
            dsimp only at hWN
            rw [show (naturalLimbs (x <<< y)).length = k from rfl, hBytesEq, hLE] at hWN
            rw [← hWN, writeLimbsWasm_append hdrMem (UInt32.ofNat addr.value) 0
              (List.replicate q 0 ++ shiftedLimbs r (naturalLimbs x)) [topCarry],
              hLen, Nat.zero_add, writeLimbsWasm, writeLimbsWasm, hAddrLimb]
          simp only [shiftLimbAddrProg, List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
            Wasm.wp_localGet_cons,
            show ({ lC with values := [] } : Wasm.Locals).get 8 =
              some (.i32 (UInt32.ofNat addr.value)) from hC8,
            show ({ lC with values := [.i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)] } :
              Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat (q + cx))) from hC5,
            show ({ lC with values := [.i32 (UInt32.ofNat (8 * (q + cx)) +
                (UInt32.ofNat headerBytes + UInt32.ofNat addr.value))] } : Wasm.Locals).get 11 =
              some (.i64 topCarry) from hC11,
            Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_shl_cons, hShl3, Wasm.wp_store64_cons,
            UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hInPages, hMemDone,
            Wasm.wp_nil, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_extend_wrap_eq,
            Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR]
          exact ⟨trivial, rfl⟩
      · have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes * k := by
          unfold align8 headerBytes naturalLimbBytes; omega
        rw [hBytesEq] at hAllocOom
        have hBigOom := bigAllocate_oom_alloc_runs inst.closed inst.oomFound inst.allocFound
          inst.bigAllocAdapted inst.bigAllocAt hKLt hAllocOom
          (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
        refine .oom hLarge (.inr ⟨hNoExact, hNoRoom⟩) hFullOom hViewOom
          (run_trap_of_wp_closed inst.closed hFound (hLimbsPrefix _ fun loc _ _ _ _ _ h7 _ _ _ => ?_))
        rw [hQSatEq, hRSatEq, ← hKEq] at h7
        simp only [List.cons_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat k)) from h7,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hKNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localGet_cons,
          show ({ loc with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
            Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat k)) from h7]
        exact wp_call_trap hBigOom rfl
  · -- Case 4: `34359738368 ≤ y` -> saturated `qSat = 536870912`, `bigAllocate_oom_cap_runs`
    have hyBig : 34359738368 ≤ y := Nat.le_of_not_lt hySmall
    have hKBig : 536870908 ≤ (naturalLimbs (x <<< y)).length := by
      rw [naturalLimbs_shiftLeft_length hxPos]; omega
    have hLarge : maxImmediatePayload < x <<< y := by
      have hGe64 := naturalLimbs_ge_pow_pred (x <<< y) (by omega)
      unfold maxImmediatePayload; change 2147483647 < _
      change 18446744073709551616 ^ ((naturalLimbs (x <<< y)).length - 1) ≤ _ at hGe64
      have hPow1 : 18446744073709551616 ≤ 18446744073709551616 ^ ((naturalLimbs (x <<< y)).length - 1) :=
        Nat.le_self_pow (by omega) 18446744073709551616
      omega
    have hRawGe : ¬ ((if cy = 1 then naturalLimbAt y 0 else 34359738368).toNat < 34359738368) := by
      by_cases hCy1 : cy = 1
      · have hYLt64 : y < UInt64.size := (naturalLimbs_length_eq_one_iff y).mp hCy1
        rw [ite_eq_left hCy1, naturalLimbAt_eq_of_lt64 hYLt64, UInt64.toNat_ofNat_of_lt' hYLt64]; omega
      · rw [ite_eq_right hCy1]; decide
    have hQSat512 : (if (if cy = 1 then naturalLimbAt y 0 else 34359738368).toNat < 34359738368
        then (if cy = 1 then naturalLimbAt y 0 else 34359738368).toNat / 64 else 536870912) = 536870912 :=
      ite_eq_right hRawGe
    set rawShift := if cy = 1 then naturalLimbAt y 0 else 34359738368
    set cSat := cx + 536870912 + (if shiftCarry64 (rawShift.toNat % 64) (naturalLimbAt x (cx - 1)) = 0 then 0 else 1)
    have hCSatBig : 536870908 ≤ cSat := by dsimp [cSat]; omega
    have hCSatLt32 : cSat < UInt32.size := by dsimp [cSat]; rw [hU]; split <;> omega
    have hCSatNe1 : UInt32.ofNat cSat ≠ 1 := by
      intro hEq
      have h1 := congrArg UInt32.toNat hEq
      rw [UInt32.toNat_ofNat_of_lt' hCSatLt32] at h1
      change cSat = 1 at h1; omega
    have hOom := alloc.oom rel
    have hBigCap := bigAllocate_oom_cap_runs inst.closed inst.oomFound inst.allocFound
      inst.bigAllocAdapted inst.bigAllocAt inst.oomAdapted inst.oomAt hGlob hCSatBig hCSatLt32
      (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
    refine .oom hLarge (.inl hKBig) hOom.1 hOom.2
      (run_trap_of_wp_closed inst.closed hFound (hLimbsPrefix _ fun loc _ _ _ _ _ h7 _ _ _ => ?_))
    rw [hQSat512] at h7
    simp only [List.cons_append, Wasm.wp_localGet_cons,
      show ({ loc with values := [] } : Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat cSat)) from h7,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hCSatNe1]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
      Wasm.wp_localGet_cons,
      show ({ loc with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
        Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat cSat)) from h7]
    exact wp_call_trap hBigCap rfl

end WasmRefinement

/-! ## Section 5: `Operation` and `HelperEntry tablePrimitives tableHostIn` -/

section Entry

private theorem operation_shiftLeft {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l shlIdx : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {shlActual : FwFunction} {shlFn : Wasm.Function}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Nat.shiftLeft)
    (hTwo : TwoObjects mod ``Nat.shiftLeft)
    (inst : ShiftLeftCoreInstalled art.linked (translated art.linked rows) g)
    (hSame : Same ResidentNatArithmetic.shiftLeftFunction shlActual)
    (hAdapt : FirTalos.function art.linked shlActual = .ok shlFn)
    (hFound : (translated art.linked rows).funcs[shlIdx]? = some shlFn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l [.call shlIdx] := by
  set n := translated art.linked rows
  set start := linkedReportFinish art.linked
  set tables := ClosureTables.ofModule hosted.symbolic
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have emitted : FirTalos.ExecSteps.Emitted n := translated_emitted site.bytes
  obtain ⟨op, hHostAt, hOpName, hNotPanic, hParams, hParamsLen, hResultsLen⟩ :=
    natPair_external_host site hOrig hAt hKey hTwo
  obtain ⟨hf', hAt', hReturns, hTraps⟩ := mode.row hHostAt
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCapOrCut⟩ := hReturns rel inv
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, _, hSilent, hOutcome⟩ :=
          unpack_natPair_return site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· <<< ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := shiftLeft_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRepL hRepR hBlkL (tail := tail)
        cases hRef with
        | immediate hFits hRun =>
          rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
          · obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut', hWordEq, hWordEq] at hRan
            let resW := Word32.encodeImmediate (x <<< y) hFits
            refine .inl ⟨b, { t with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x <<< y) hFits').value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail, resW]
              rw [hTakeOut]; exact more.withValues _
            · simp only [List.cons_append, List.nil_append] at hRan; rw [← hTvals] at hRan
              exact walk_call hClosed emitted hRan
          · omega
        | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
          rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
          · omega
          · cases hHostW.symm.trans hHost'
            obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut', hWordEq, hWordEq] at hRan
            refine .inl ⟨b', { t with values := .i32 (UInt32.ofNat addrW.value) :: tail },
              store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat addrW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail]
              rw [hTakeOut]; exact more.withValues _
            · simp only [List.cons_append, List.nil_append] at hRan; rw [← hTvals] at hRan
              exact walk_call hClosed emitted hRan
        | oom hLarge hNoRoom _ hViewOom hTrap =>
          rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
          · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · omega
            · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
          · obtain ⟨N, hTrap⟩ := hTrap
            have hT := hTrap N (Nat.le_refl _)
            simp only [List.cons_append, List.nil_append] at hT
            rw [hWordEq, hWordEq, ← hTvals] at hT
            exact .inr fun rest frames => exhausts_call_trap emitted hT hCut hViewOom
  · intro a a' b s t fuel msg rel more run ended
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCut⟩ := hTraps rel inv ended
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, _, hLarge, err, hAlErr⟩ :=
          unpack_natPair_trap site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· <<< ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
            (store.exhausted a' ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := shiftLeft_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRepL hRepR hBlkL (tail := tail)
        cases hRef with
        | immediate hFits _ => omega
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ _ hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)
          simp only [List.cons_append, List.nil_append] at hT
          rw [hWordEq, hWordEq, ← hTvals] at hT
          exact fun rest frames => exhausts_call_trap emitted hT hCut hViewOom

/-- Complete unconditional allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.shiftLeft`. -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ ShiftLeft.Typed mod n
  owns t := t = .declaration ``Nat.shiftLeft
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make _ _ p fs := p = [.call (.declaration ResidentNatArithmetic.shiftLeftFunction.name)] ∧
    fs = [ResidentNatArithmetic.shiftLeftFunction]
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; rintro ⟨_, h⟩; cases h
  ordinary := by
    rintro _ _ d attr ⟨_, eq, rfl, d', attr', found', ext', hNotPanic, _⟩ found ext
    cases eq; cases Option.some.inj (found.symm.trans found')
    cases (by injection ext.symm.trans ext' : attr = attr'); exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨_, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact natShiftLeft_invariants.free
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact ShiftLeft.served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact ShiftLeft.served.related p t }
  installed := shiftLeftInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.shiftLeft := by
      have eq' : targetOf art.source row = .declaration ``Nat.shiftLeft := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Nat.shiftLeft := eq
    rw [teq] at made
    obtain ⟨hCall, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hCall
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨actual, there, move⟩ := moved ResidentNatArithmetic.shiftLeftFunction (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move natShiftLeft_invariants.still) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have hBodyEq : k.body = ResidentNatArithmetic.shiftLeftFunction.body := same.body
    have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    obtain ⟨inst⟩ := shiftLeftCoreInstalled_of_mem site.compiled site.bytes site.frontier hVN hNC hMN hBA
    exact operation_shiftLeft site orig at_ key hTwo inst same adapt func store mode

end Entry

end FirTalos.Linking.Joint.NatShiftLeft
