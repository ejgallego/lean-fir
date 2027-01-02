import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.NatPowMath
import FirTalos.Binary.JointNatShiftLeft
import FirTalos.Binary.LinkerCacheSet
import FirTalos.Binary.CacheShips

/-!
# Subprogram Wasm Execution Proofs for Arbitrary-Precision `Nat.pow`

Provides reusable weakest-precondition (`Wasm.wp`) and store-preservation lemmas for
the components of `Fir.Wasm.Emit.ResidentNatArithmetic.powFunction`:

1. Local-slot adapter (`powAdaptInstrs`) covering `i64.clz`, `i64.div_u`, `i64.ge_u`,
   `memory.size`, `memory.grow`, and all instructions in `powFunction`.
2. Bit-level helpers (`clz64_eq_sub_log2`, `u64_power_of_two_iff`) and `setFrontier_runs`.
3. `Allocating.keep` store-relation bridges:
   - `store_preserve_dead_payload`: writing strictly inside the dead payload
     `[blk.address + 32 .. blk.address + blk.bytes)` of a released block `blk` preserves
     `R (clearFailure a) b'` (enabled by the relaxed `HostedView.Own` invariant).
   - `store_preserve_mode3_mid`: after Mode 3 bumps `F₀ → F₀ + s_k` and writes inside
     `[F₀ .. F₀ + s_k)`, `R` holds for a valid hosted heap at `F₀ + s_k`, enabling
     `Mode.cutOom` + `HelperStore.viewGrow` on Mode 3's `+8B` `memory.grow` OOM path.
4. Read-only free-list peek (`wp_powPeekFreeList`), 64-bit interval multiplication &
   limb-bound computation (`wp_powIntervalMul`, `wp_powInitBounds`,
   `wp_powComputeLimbBounds`), power-of-two fast path (`wp_powSingleBit`), and
   in-place Comba squaring & multiply-by-base (`wp_powShiftLoop`, `wp_powCombaSq`,
   `wp_powCombaMul`).
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatPow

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
open FirTalos.Linking.NatPowMath
open FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (oomTrapFunction oomTrapName oomFrontierMark
  frontierFunction frontierName setFrontierFunction setFrontierName
  bucketAddressBody freeListLinkOffset)

open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
open private adapted_body_eq from FirTalos.Binary.LinkerCacheSet
open private powDispatch powTryWord powSingleBit powGeneric
  powIntervalMul powInitBounds powComputeLimbBounds powPeekFreeList
  powSelectBuffer powPromote powCombaRun powFinalize
  powWordAddr powLimbAddr loadNaturalLimb limbAddress allocateNaturalLimbs
  returnNatural64 asNaturalObject validateInputs returnImmediate
  naturalCount naturalPart computePartCount
  leftParam rightParam leftCountLocal indexLocal wordLocal
  powBase64Local powLimit64Local powValue64Local
  partCountLocal partIndexLocal rawLocal rightCountLocal bitIndexLocal
  powBaseWordsLocal powLoLimbsLocal powHiLimbsLocal powCapLimbsLocal
  powCapWordsLocal powCurWordsLocal powModeLocal powBufLocal
  powShiftLocal powColLocal powColLimitLocal powInnerLocal powInnerEndLocal
  powAuxLocal powAux2Local powExp64Local
  powBaseLoMLocal powBaseLoBLocal powBaseHiMLocal powBaseHiBLocal
  powAccLoMLocal powAccLoBLocal powAccHiMLocal powAccHiBLocal
  powU0Local powU1Local powV0Local powV1Local
  powP00Local powP01Local powP10Local powMidLocal powLo64Local powHi64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic

/-! ## Section 1: Instruction Adapter for `powFunction` -/

section PowAdapt

mutual

def powAdaptInstr (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : LabelContext) (i : Fir.Wasm.Instruction) : Option Wasm.Instruction :=
  match i with
  | .i32Const _ v => some (.const v)
  | .i64Const _ v => some (.constI64 v)
  | .localGet fv | .localGetObject fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localSet fv => (FirTalos.findFVar? locals fv).map .localSet
  | .globalGet i _ => some (.globalGet i)
  | .globalSet i _ => some (.globalSet i)
  | .call (.declaration n) => (calls.lookup n).map .call
  | .i32Eqz => some .eqz
  | .i32Eq => some .eq
  | .i32Ne => some .ne
  | .i32LtU => some .ltU
  | .i32GtU => some .gtU
  | .i32LeU => some .leU
  | .i32GeU => some .geU
  | .i32Add => some .add
  | .i32Sub => some .sub
  | .i32Mul => some .mul
  | .i32And => some .and
  | .i32Or => some .or
  | .i32Xor => some .xor
  | .i32Shl => some .shl
  | .i32ShrU => some .shrU
  | .i64Eqz => some .eqzI64
  | .i64Eq => some .eqI64
  | .i64Ne => some .neI64
  | .i64LtU => some .ltUI64
  | .i64GtU => some .gtUI64
  | .i64LeU => some .leUI64
  | .i64GeU => some .geUI64
  | .i64Clz => some .clzI64
  | .i64Add => some .addI64
  | .i64Sub => some .subI64
  | .i64Mul => some .mulI64
  | .i64DivU => some .divUI64
  | .i64And => some .andI64
  | .i64Or => some .orI64
  | .i64Shl => some .shlI64
  | .i64ShrU => some .shrUI64
  | .i64ExtendI32U _ => some .extendUI32
  | .i32WrapI64 _ => some .wrapI64
  | .i32Load _ off => some (.load32 off)
  | .i64Load _ off => some (.load64 off)
  | .i32Store _ off => some (.store32 off)
  | .i64Store _ off => some (.store64 off)
  | .memorySize => some .memorySize
  | .memoryGrow => some .memoryGrow
  | .block l body => (powAdaptInstrs locals calls (some l :: labels) body).map (.block 0 0)
  | .loop l body => (powAdaptInstrs locals calls (some l :: labels) body).map (.loop 0 0)
  | .ifElse t e =>
      match powAdaptInstrs locals calls (none :: labels) t,
            powAdaptInstrs locals calls (none :: labels) e with
      | some a, some b => some (.iff 0 0 a b)
      | _, _ => none
  | .br l => (FirTalos.findLabel? labels l).map .br
  | .ret => some .ret
  | .unreachable => some .unreachable
  | _ => none

def powAdaptInstrs (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : LabelContext) : List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match powAdaptInstr locals calls labels i, powAdaptInstrs locals calls labels is with
      | some w, some ws => some (w :: ws)
      | _, _ => none

end

private theorem list_lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)} {k : α} {v : β}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.lookup] at h
    split at h
    · next hEq =>
      cases Option.some.inj h
      rw [beq_iff_eq.mp hEq]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

mutual

theorem powAdaptInstr_sound {sm : FwModule} {f : FwFunction} {calls : List (Name × Nat)}
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (labels : LabelContext) (i : Fir.Wasm.Instruction) (w : Wasm.Instruction)
    (h : powAdaptInstr (f.params.toList ++ f.locals.toList) calls labels i = some w) :
    FirTalos.instruction sm f labels i = .ok w := by
  cases i with
  | localGet fv | localGetObject fv | localSet fv =>
    simp only [powAdaptInstr, Option.map_eq_some_iff] at h
    obtain ⟨idx, hIdx, rfl⟩ := h
    simp [FirTalos.instruction, hIdx, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | br fv =>
    simp only [powAdaptInstr, Option.map_eq_some_iff] at h
    obtain ⟨idx, hIdx, rfl⟩ := h
    simp [FirTalos.instruction, hIdx, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | call t =>
    cases t with
    | runtime op => simp [powAdaptInstr] at h
    | declaration nm =>
      simp only [powAdaptInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hLu, rfl⟩ := h
      have hCall := hCalls (nm, idx) (list_lookup_mem hLu)
      simp [FirTalos.instruction, hCall, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | block l body =>
    simp only [powAdaptInstr, Option.map_eq_some_iff] at h
    obtain ⟨ws, hWs, rfl⟩ := h
    have hSub := powAdaptInstrs_sound hCalls (some l :: labels) body ws hWs
    simp [FirTalos.instruction, hSub, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | loop l body =>
    simp only [powAdaptInstr, Option.map_eq_some_iff] at h
    obtain ⟨ws, hWs, rfl⟩ := h
    have hSub := powAdaptInstrs_sound hCalls (some l :: labels) body ws hWs
    simp [FirTalos.instruction, hSub, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | ifElse t e =>
    simp only [powAdaptInstr] at h
    cases ht : powAdaptInstrs (f.params.toList ++ f.locals.toList) calls (none :: labels) t with
    | none => rw [ht] at h; cases h
    | some a =>
      cases he : powAdaptInstrs (f.params.toList ++ f.locals.toList) calls (none :: labels) e with
      | none => rw [ht, he] at h; cases h
      | some b =>
        rw [ht, he] at h; cases Option.some.inj h
        have hT := powAdaptInstrs_sound hCalls (none :: labels) t a ht
        have hE := powAdaptInstrs_sound hCalls (none :: labels) e b he
        simp [FirTalos.instruction, hT, hE, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | _ =>
    simp only [powAdaptInstr] at h
    cases h <;> simp [FirTalos.instruction, Pure.pure, Except.pure]

theorem powAdaptInstrs_sound {sm : FwModule} {f : FwFunction} {calls : List (Name × Nat)}
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (labels : LabelContext) (is : List Fir.Wasm.Instruction) (ws : Wasm.Program)
    (h : powAdaptInstrs (f.params.toList ++ f.locals.toList) calls labels is = some ws) :
    FirTalos.instructions sm f labels is = .ok ws := by
  cases is with
  | nil =>
    simp only [powAdaptInstrs, Option.some.injEq] at h
    subst h; simp [FirTalos.instructions, Pure.pure, Except.pure]
  | cons i rest =>
    simp only [powAdaptInstrs] at h
    cases hi : powAdaptInstr (f.params.toList ++ f.locals.toList) calls labels i with
    | none => rw [hi] at h; cases h
    | some w =>
      cases hr : powAdaptInstrs (f.params.toList ++ f.locals.toList) calls labels rest with
      | none => rw [hi, hr] at h; cases h
      | some ws' =>
        rw [hi, hr] at h; cases Option.some.inj h
        have h1 := powAdaptInstr_sound hCalls labels i w hi
        have h2 := powAdaptInstrs_sound hCalls labels rest ws' hr
        simp [FirTalos.instructions, h1, h2, Bind.bind, Except.bind, Pure.pure, Except.pure]

end

theorem powAdaptInstrs_append {locals : List (FVarId × AbiKind)} {calls : List (Name × Nat)}
    {labels : LabelContext} {xs ys : List Fir.Wasm.Instruction} {px py : Wasm.Program}
    (hx : powAdaptInstrs locals calls labels xs = some px)
    (hy : powAdaptInstrs locals calls labels ys = some py) :
    powAdaptInstrs locals calls labels (xs ++ ys) = some (px ++ py) := by
  induction xs generalizing px with
  | nil =>
    simp only [powAdaptInstrs, Option.some.injEq] at hx
    subst hx; simpa using hy
  | cons i rest ih =>
    simp only [powAdaptInstrs] at hx
    cases hi : powAdaptInstr locals calls labels i with
    | none => rw [hi] at hx; cases hx
    | some w =>
      cases hr : powAdaptInstrs locals calls labels rest with
      | none => rw [hi, hr] at hx; cases hx
      | some ws' =>
        rw [hi, hr] at hx; cases Option.some.inj hx
        simp only [List.cons_append, powAdaptInstrs, hi, ih hr]

end PowAdapt

/-! ## Section 2: Bit-Level Helpers (`clz64`, power-of-two) & `setFrontier_runs` -/

section BitAndFrontier

private theorem clz64_loop_spec : ∀ (k : Nat) (a : UInt64),
    k ≤ 64 → a ≠ 0 → 63 - a.toNat.log2 < k →
    Wasm.clz64 k a = 63 - a.toNat.log2 + (64 - k) := by
  intro k
  induction k with
  | zero => intro _ _ _ hLt; omega
  | succ k ih =>
    intro a hk hNe hLt
    have hPos : 1 ≤ a.toNat := by
      apply Classical.byContradiction; intro h0
      apply hNe; apply UInt64.toNat_inj.mp; change a.toNat = 0; omega
    have hTopBit : (a &&& 0x8000000000000000 ≠ 0) ↔ 2 ^ 63 ≤ a.toNat := by
      have hMask : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
      have hAnd : (a &&& 0x8000000000000000).toNat = if 2 ^ 63 ≤ a.toNat then 2 ^ 63 else 0 := by
        rw [UInt64.toNat_and, hMask]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        by_cases hi : i = 63
        · subst hi
          have hTb : a.toNat.testBit 63 = decide (2 ^ 63 ≤ a.toNat) := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hLt64 : a.toNat < 2 ^ 64 := a.toNat_lt
            by_cases hGe : 2 ^ 63 ≤ a.toNat
            · have hDiv : a.toNat / 2 ^ 63 = 1 := by
                have : 2 ^ 64 = 2 * 2 ^ 63 := by decide
                omega
              have hP : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
              rw [hP] at hGe hDiv
              simp [hGe, hDiv]
            · have hDiv : a.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
              have hP : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
              rw [hP] at hGe hDiv
              simp [hGe, hDiv]
          simp only [↓reduceIte, Bool.and_true, hTb]
          split
          · next hGe =>
            rw [decide_eq_true hGe]; exact (Nat.testBit_two_pow_self (n := 63)).symm
          · next hLt' =>
            rw [decide_eq_false hLt']; simp
        · have hNe63 : ¬ (63 = i) := fun h => hi h.symm
          simp only [hNe63, ↓reduceIte, Bool.and_false]
          split
          · exact (by rw [Nat.testBit_two_pow]; simp [hNe63])
          · simp
      constructor
      · intro hN
        apply Classical.byContradiction; intro hLt'
        apply hN; apply UInt64.toNat_inj.mp
        rw [hAnd, if_neg hLt']; rfl
      · intro hGe hZ
        have h0 := congrArg UInt64.toNat hZ
        rw [hAnd, if_pos hGe, UInt64.toNat_zero] at h0
        omega
    unfold Wasm.clz64
    by_cases hGe : 2 ^ 63 ≤ a.toNat
    · rw [if_pos (hTopBit.mpr hGe)]
      have hLog : a.toNat.log2 = 63 := by
        have hLo : 63 ≤ a.toNat.log2 := (Nat.le_log2 (by omega)).mpr hGe
        have hHi : a.toNat.log2 < 64 := (Nat.log2_lt (by omega)).mpr a.toNat_lt
        omega
      omega
    · rw [if_neg (fun h => hGe (hTopBit.mp h))]
      have hShlToNat : (a <<< 1).toNat = 2 * a.toNat := by
        rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by decide : 1 < 64), Nat.shiftLeft_eq]
        have h2 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hShlNe : a <<< 1 ≠ 0 := by
        intro h0
        have := congrArg UInt64.toNat h0
        rw [hShlToNat, UInt64.toNat_zero] at this; omega
      have hLogLt : a.toNat.log2 < 63 := (Nat.log2_lt (by omega)).mpr (by omega)
      have hLogShl : (a <<< 1).toNat.log2 = a.toNat.log2 + 1 := by
        rw [hShlToNat]
        have hLo : 2 ^ (a.toNat.log2 + 1) ≤ 2 * a.toNat := by
          rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
        have hHi : 2 * a.toNat < 2 ^ (a.toNat.log2 + 2) := by
          rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self Nat.zero_lt_two
        have h1 := (Nat.le_log2 (by omega)).mpr hLo
        have h2 := (Nat.log2_lt (by omega)).mpr hHi
        omega
      have hRec := ih (a <<< 1) (by omega) hShlNe (by rw [hLogShl]; omega)
      rw [hLogShl] at hRec
      omega

/-- Exact Wasm `i64.clz` specification: for any nonzero `a : UInt64`,
`Wasm.clz64 64 a = 63 - a.toNat.log2`. -/
theorem clz64_eq_sub_log2 {a : UInt64} (ha : a ≠ 0) :
    Wasm.clz64 64 a = 63 - a.toNat.log2 := by
  have h := clz64_loop_spec 64 a (Nat.le_refl _) ha (by omega)
  omega

/-- Power-of-two test on nonzero `UInt64`: `a &&& (a - 1) = 0 ↔ a.toNat = 2 ^ a.toNat.log2`. -/
theorem u64_power_of_two_iff {a : UInt64} (ha : a ≠ 0) :
    (a &&& (a - 1) = 0) ↔ a.toNat = 2 ^ a.toNat.log2 := by
  have hPos : 1 ≤ a.toNat := by
    apply Classical.byContradiction; intro h0
    apply ha; apply UInt64.toNat_inj.mp; change a.toNat = 0; omega
  have hSubToNat : (a - 1).toNat = a.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le a 1 (by rw [UInt64.le_iff_toNat_le]; exact hPos)]
    rfl
  set k := a.toNat.log2
  have hLo : 2 ^ k ≤ a.toNat := Nat.log2_self_le (by omega)
  have hHi : a.toNat < 2 ^ (k + 1) := Nat.lt_log2_self
  have hTbK : a.toNat.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hDiv : a.toNat / 2 ^ k = 1 := by
      have hPow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : 1 ≤ a.toNat / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by simpa using hLo)
      have h2 : a.toNat / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by omega)
      omega
    simp [hDiv]
  constructor
  · intro hZero
    have hAnd0 : a.toNat &&& (a.toNat - 1) = 0 := by
      have := congrArg UInt64.toNat hZero
      rw [UInt64.toNat_and, hSubToNat, UInt64.toNat_zero] at this
      exact this
    apply Classical.byContradiction; intro hNe
    have hGt : 2 ^ k < a.toNat := by omega
    have hSubGe : 2 ^ k ≤ a.toNat - 1 := by omega
    have hSubLt : a.toNat - 1 < 2 ^ (k + 1) := by omega
    have hSubTbK : (a.toNat - 1).testBit k = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hPow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hDiv : (a.toNat - 1) / 2 ^ k = 1 := by
        have h1 : 1 ≤ (a.toNat - 1) / 2 ^ k :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by simpa using hSubGe)
        have h2 : (a.toNat - 1) / 2 ^ k < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by omega)
        omega
      simp [hDiv]
    have hBit := congrArg (fun n => n.testBit k) hAnd0
    rw [Nat.testBit_and, hTbK, hSubTbK] at hBit
    simp at hBit
  · intro hPow
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, hSubToNat, UInt64.toNat_zero, hPow]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi
      simp only [↓reduceIte, Bool.true_and]
      exact Nat.testBit_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos k) (by decide))
    · simp [hi]

/-- Execution of `ResidentAllocator.setFrontierFunction g` on a valid monotonic aligned
frontier `newFront` fitting in current `b.mem.pages`. -/
theorem setFrontier_runs {sm : FwModule} {n : Wasm.Module} {g setIdx cur newFront : Nat}
    {gSet : Wasm.Function} {b : Store Unit} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hAdapt : FirTalos.function sm (setFrontierFunction g) = .ok gSet)
    (hFound : n.funcs[setIdx]? = some gSet)
    (hGlob : b.globals.globals[g]? = some (.i32 (UInt32.ofNat cur)))
    (hCurLt : cur < UInt32.size)
    (hMono : cur ≤ newFront)
    (hBase : heapBase ≤ newFront)
    (hAlign : newFront % 8 = 0)
    (hFit : newFront < UInt32.size)
    (hPagesLe : pagesFor newFront ≤ b.mem.pages)
    (hPagesCap : b.mem.pages ≤ 65536) :
    Wasm.TerminatesWith {} n setIdx b (.i32 (UInt32.ofNat newFront) :: tail)
      (fun final values => final = setFrontierStore b g (UInt32.ofNat newFront) ∧ values = tail) := by
  have hBodyEq : FirTalos.instructions sm (setFrontierFunction g) [] (setFrontierFunction g).body =
      .ok [
        .globalGet g, .localSet 1,
        .localGet 0, .localGet 1, .ltU, .iff 0 0 [.unreachable] [],
        .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
        .localGet 0, .const 7, .and, .iff 0 0 [.unreachable] [],
        .localGet 0, .const 1, .sub, .const 16, .shrU, .const 1, .add, .localSet 2,
        .memorySize, .localSet 3,
        .localGet 3, .localGet 2, .ltU, .iff 0 0 [.unreachable] [],
        .localGet 0, .globalSet g, .ret] :=
    powAdaptInstrs_sound (f := setFrontierFunction g) (calls := []) (fun _ h => nomatch h) [] _ _ rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hBody : gSet.body = [
      .globalGet g, .localSet 1,
      .localGet 0, .localGet 1, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
      .localGet 0, .const 7, .and, .iff 0 0 [.unreachable] [],
      .localGet 0, .const 1, .sub, .const 16, .shrU, .const 1, .add, .localSet 2,
      .memorySize, .localSet 3,
      .localGet 3, .localGet 2, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 0, .globalSet g, .ret] ++
      FirTalos.functionTerminal sm (setFrontierFunction g) :=
    adapted_body_eq hAdapt hBodyEq
  have hNP : gSet.numParams = 1 := by
    simp [Wasm.Function.numParams, hSig.1, setFrontierFunction]
  have hNR : gSet.results.length = 0 := by
    simp [hSig.2.2, setFrontierFunction]
  have hLoc : gSet.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, setFrontierFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hNotLtCur : ¬ (UInt32.ofNat newFront < UInt32.ofNat cur) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hFit, UInt32.toNat_ofNat_of_lt' hCurLt]
    omega
  have hNotLtBase : ¬ (UInt32.ofNat newFront < UInt32.ofNat heapBase) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hFit,
      UInt32.toNat_ofNat_of_lt' (by decide : heapBase < UInt32.size)]
    omega
  have hAligned : ((7 : UInt32) &&& UInt32.ofNat newFront) = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hFit, UInt32.toNat_zero]
    have h7 : (7 : UInt32).toNat = 2 ^ 3 - 1 := rfl
    rw [h7, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    exact hAlign
  have hNeedWord : (1 : UInt32) + (UInt32.ofNat newFront - 1) >>> (16 % 32) =
      UInt32.ofNat (pagesFor newFront) := by
    rw [UInt32.add_comm]
    apply UInt32.toNat_inj.mp
    have hP : pagesFor newFront < UInt32.size := by
      unfold pagesFor wasmPageBytes; change _ < 4294967296; change _ < 4294967296 at hFit; omega
    rw [UInt32.toNat_ofNat_of_lt' hP]
    exact ResidentAllocatorRel.pagesForEnd_word_toNat (by unfold heapBase at hBase; omega) hFit
  have hPagesLt32 : b.mem.pages < UInt32.size := by change _ < 4294967296; omega
  have hNeedLt32 : pagesFor newFront < UInt32.size := by
    unfold pagesFor wasmPageBytes; change _ < 4294967296; change _ < 4294967296 at hFit; omega
  have hNotLtPages : ¬ (UInt32.ofNat b.mem.pages < UInt32.ofNat (pagesFor newFront)) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hPagesLt32,
      UInt32.toNat_ofNat_of_lt' hNeedLt32]
    omega
  obtain ⟨hgLt, _⟩ := List.getElem?_eq_some_iff.mp hGlob
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gSet.toLocals ((.i32 (UInt32.ofNat newFront) :: tail).take gSet.numParams).reverse =
      { params := [.i32 (UInt32.ofNat newFront)], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_globalGet_cons, hGlob, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    Wasm.wp_and_cons, Wasm.wp_sub_cons, Wasm.wp_shrU_cons, Wasm.wp_add_cons,
    Wasm.wp_memorySize_cons, hMem32, Wasm.sizeValue_false,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero,
    List.getElem?_cons_succ, hNotLtCur, hNotLtBase, hAligned, hNeedWord,
    show b.mem.pages.toUInt32 = UInt32.ofNat b.mem.pages from rfl, hNotLtPages]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, hNotLtBase]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_and_cons, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, hAligned]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons,
    Wasm.wp_sub_cons, Wasm.wp_shrU_cons, Wasm.wp_add_cons, Wasm.wp_memorySize_cons,
    hMem32, Wasm.sizeValue_false, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero,
    List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, hNeedWord,
    show b.mem.pages.toUInt32 = UInt32.ofNat b.mem.pages from rfl, hNotLtPages]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_globalSet_cons, hGlob,
    Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, setFrontierStore]

theorem u64_wrap_eq_toUInt32 (x : UInt64) : UInt32.ofNat (x.toNat % 2 ^ 32) = x.toUInt32 :=
  UInt32.toNat_inj.mp (by
    rw [UInt32.toNat_ofNat_of_lt' (by change x.toNat % 4294967296 < 4294967296; exact Nat.mod_lt _ (by decide)),
      UInt64.toNat_toUInt32])

end BitAndFrontier

/-! ## Section 3: Master `Allocating.keep` Store-Preservation Lemmas -/

section StorePreservation

/-- Writing strictly inside the dead payload `[blk.address + 32 .. blk.address + blk.bytes)`
of a released block `blk ∈ a.host.runtime.heap.released` preserves `R (clearFailure a) b'`.
Enabled by the relaxed `HostedView.Own` invariant. -/
theorem store_preserve_dead_payload {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    {a : Store Host} {b : Store Unit} {mem' : Wasm.Mem} {blk : ReleasedBlock}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (hBlk : blk ∈ a.host.runtime.heap.released)
    (hPages : mem'.pages = b.mem.pages)
    (hFrame : ∀ p, p < blk.address.value + headerBytes ∨ blk.address.value + blk.bytes ≤ p →
      mem'.bytes p = b.mem.bytes p) :
    R (clearFailure a) { b with mem := mem' } := by
  set s := a.host.runtime.heap
  have sv := alloc.store rel
  obtain ⟨t, hRelMem, hMir⟩ := sv.memory
  have hDead := sv.lists.dead blk hBlk
  have hBlkLim : blk.address.value + blk.bytes ≤ s.heapCursor := hDead.limit
  have hBlkStart : start ≤ blk.address.value := alloc.releasedAbove rel blk hBlk
  have hStartBase : heapBase ≤ start := alloc.startBase
  have hCap : mem'.pages * wasmPageBytes ≤ UInt32.size := by
    rw [hPages, ← hRelMem.size_eq]; exact hRelMem.size_le
  have hLists' : FreeLists mem' s.heapCursor s.released := by
    have hHdrPres : ∀ (r : ReleasedBlock), r ∈ s.released → ∀ x,
        r.address.value ≤ x → x < r.address.value + headerBytes →
        mem'.bytes x = b.mem.bytes x := by
      intro r hr x hLo hHi
      by_cases hEq : r = blk
      · subst hEq; exact hFrame x (.inl hHi)
      · have hAp : Apart r blk := by
          have : ∀ ls : List ReleasedBlock, ls.Pairwise Apart → r ∈ ls → blk ∈ ls → r ≠ blk → Apart r blk := by
            intro ls hP
            induction hP with
            | nil => intro h; cases h
            | cons hHd _ ih =>
              intro hrM hbM hNe'
              rcases List.mem_cons.mp hrM with rfl | hrTl
              · rcases List.mem_cons.mp hbM with rfl | hbTl
                · exact absurd rfl hNe'
                · exact hHd blk hbTl
              · rcases List.mem_cons.mp hbM with rfl | hbTl
                · exact (hHd r hrTl).symm
                · exact ih hrTl hbTl hNe'
          exact this s.released sv.lists.apart hr hBlk hEq
        have hRL := sv.lists.least r hr
        unfold Apart at hAp
        unfold leastReusable at hRL
        unfold headerBytes at *
        rcases hAp with h1 | h2
        · exact hFrame x (.inl (by omega))
        · exact hFrame x (.inr (by omega))
    have hChainPres : ∀ (hd : UInt32) (ls : ReleasedBlockIndex),
        (∀ r ∈ ls, r ∈ s.released) →
        Chain b.mem hd ls → Chain mem' hd ls := by
      intro hd ls
      induction ls generalizing hd with
      | nil => intro _ h; exact h
      | cons r tl ih =>
        intro hSub ⟨hHd, hRest⟩
        have hrM : r ∈ s.released := hSub r (List.mem_cons_self ..)
        have hDeadR := sv.lists.dead r hrM
        have hLimR := hDeadR.limit
        have hCompR := hDeadR.complete
        have hFitsR := sv.lists.fits
        have hLinkEq : mem'.read32 (linkAt r) = b.mem.read32 (linkAt r) :=
          read32_congr (by unfold linkAt headerAux3Offset headerBytes at *; omega) fun k hkLo hkHi =>
            hHdrPres r hrM k (by unfold headerAux3Offset at *; omega) (by unfold headerAux3Offset headerBytes at *; omega)
        exact ⟨hHd, ih _ (fun q hq => hSub q (List.mem_cons_of_mem _ hq)) (hLinkEq ▸ hRest)⟩
    refine {
      fits := sv.lists.fits
      dead := fun r hr =>
        have hD := sv.lists.dead r hr
        { base := hD.base
          aligned := hD.aligned
          complete := hD.complete
          bytesAligned := hD.bytesAligned
          limit := hD.limit
          header := fun i w hAt => by
            have hiLt : i < 7 := by
              have hLen : (deadWords r.bytes).length = 7 := rfl
              exact hLen ▸ (List.getElem?_eq_some_iff.mp hAt).1
            have hLimR := hD.limit; have hCompR := hD.complete; have hFitsR := sv.lists.fits
            rw [read32_congr (by unfold headerBytes at *; omega) fun k hkLo hkHi =>
              hHdrPres r hr k (by omega) (by unfold headerBytes at *; omega)]
            exact hD.header i w hAt }
      least := sv.lists.least
      apart := sv.lists.apart
      chain := fun i hi => by
        have hEntEq : mem'.read32 (entryAt i) = b.mem.read32 (entryAt i) :=
          read32_congr (by unfold UInt32.size; omega) fun k hkLo hkHi =>
            hFrame k (.inl (by unfold heapBase headerBytes at *; omega))
        rw [hEntEq]
        exact hChainPres _ _ (fun r hr => (List.mem_filter.mp hr).1) (sv.lists.chain i hi) }
  have hMir' : Mirrors start s (memStateOfWasm mem' s.heapCursor s.released) := by
    have hSizeEq : (memStateOfWasm mem' s.heapCursor s.released).memory.size = t.memory.size := by
      simp [memStateOfWasm, hPages, hRelMem.size_eq]
    refine {
      bytes := fun x hOwn hLt => by
        have hLtT : x < t.memory.size := Nat.lt_of_lt_of_le hLt hMir.size
        have hLtM : x < mem'.pages * wasmPageBytes := by rw [hPages, ← hRelMem.size_eq]; exact hLtT
        simp only [memStateOfWasm, Array.getElem?_ofFn, hLtM, ↓reduceDIte]
        have hOut : x < blk.address.value + headerBytes ∨ blk.address.value + blk.bytes ≤ x := by
          rcases hOwn.2 blk hBlk with h1 | h2
          · exact .inl (by unfold headerAux3Offset headerBytes at *; omega)
          · exact .inr h2
        rw [hFrame x hOut, hRelMem.byte_eq x hLtT, ← Array.getElem?_eq_getElem hLtT]
        exact hMir.bytes x hOwn hLt
      size := by rw [hSizeEq]; exact hMir.size
      cursor := rfl
      frontier := {
        cursorAligned := hMir.cursor ▸ hMir.frontier.cursorAligned
        cursorInBounds := by
          simp only [memStateOfWasm, Array.size_ofFn, hPages, ← hRelMem.size_eq]
          exact hMir.cursor ▸ hMir.frontier.cursorInBounds
        unusedZero := fun x hGe hLt => by
          simp only [memStateOfWasm, Array.size_ofFn] at hLt
          simp only [memStateOfWasm, Array.getElem?_ofFn, hLt, ↓reduceDIte]
          have hGeCur : s.heapCursor ≤ x := hGe
          have hLtT : x < t.memory.size := by rwa [hRelMem.size_eq, ← hPages]
          rw [hFrame x (.inr (by omega)), hRelMem.byte_eq x hLtT]
          have hZ := hMir.frontier.unusedZero x (hMir.cursor.symm ▸ hGeCur) hLtT
          rw [Array.getElem?_eq_getElem hLtT] at hZ
          exact hZ }
      low := hMir.low
      aligned := hMir.aligned
      least := hMir.least }
  have hSv' : StoreView start g (setHeap (clearFailure a) s s.released) { b with mem := mem' } := {
    memory := ⟨memStateOfWasm mem' s.heapCursor s.released,
      memStateOfWasm_rel mem' s.heapCursor s.released hCap, by simpa [setHeap, replaceHeap, clearFailure] using hMir'⟩
    lists := by simpa [setHeap, replaceHeap, clearFailure] using hLists'
    frontier := by simpa [setHeap, replaceHeap, clearFailure] using sv.frontier }
  have hZero' : ZeroTail { b with mem := mem' } := fun x hx => by
    have hGe : b.mem.pages * wasmPageBytes ≤ x := hPages ▸ hx
    have hCurLe : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRelMem.size_eq]; exact hMir.cursor ▸ hMir.frontier.cursorInBounds
    rw [hFrame x (.inr (by omega))]
    exact alloc.zeroTail rel x hGe
  have hCap' : ({ b with mem := mem' } : Store Unit).mem.pages ≤
      ({ b with mem := mem' } : Store Unit).memoryCap n 0 := by
    simpa only [hPages, Wasm.Store.memoryCap] using alloc.cap rel
  have hReport' : ∀ x, heapBase ≤ x → x < start → mem'.bytes x = b.mem.bytes x := fun x _ hHi =>
    hFrame x (.inl (by omega))
  have hKeep := alloc.keep rel hSv' (alloc.startLe rel) (alloc.releasedAbove rel)
    (by simpa [s] using alloc.frontier rel) (alloc.pageAlign rel) hZero' hCap'
    rfl rfl (fun _ _ => rfl) hReport'
  have hSetEq : setHeap (clearFailure a) s s.released = clearFailure a := by
    simp [setHeap, replaceHeap, clearFailure, s]
  rwa [hSetEq] at hKeep

/-- After Mode 3 bumps the frontier `F₀ → F₀ + s_k` (possibly growing pages) and writes
arbitrary scratch bytes inside `[F₀ .. F₀ + s_k)`, there exists a valid hosted state `aMid`
such that `R aMid bMid` holds. Used to transport `Mode.cutOom` and `HelperStore.viewGrow`
when Mode 3's subsequent `+8B` extension hits OOM. -/
theorem store_preserve_mode3_mid {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g sk : Nat}
    {a : Store Host} {b bMid : Store Unit}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (hSkAlign : sk % 8 = 0)
    (hFit : a.host.runtime.heap.heapCursor + sk < UInt32.size)
    (hPagesGe : b.mem.pages ≤ bMid.mem.pages)
    (hPagesCap : bMid.mem.pages ≤ bMid.memoryCap n 0)
    (hPages64k : bMid.mem.pages ≤ 65536)
    (hEndIn : a.host.runtime.heap.heapCursor + sk ≤ bMid.mem.pages * wasmPageBytes)
    (hGlobals : bMid.globals = (setFrontierStore b g (UInt32.ofNat (a.host.runtime.heap.heapCursor + sk))).globals)
    (hEq : bMid = { b with mem := bMid.mem, globals := bMid.globals })
    (hFrame : ∀ p, p < a.host.runtime.heap.heapCursor ∨ a.host.runtime.heap.heapCursor + sk ≤ p →
      bMid.mem.bytes p = b.mem.bytes p) :
    ∃ aMid : Store Host, R aMid bMid := by
  set s := a.host.runtime.heap
  set cur' := s.heapCursor + sk
  have sv := alloc.store rel
  obtain ⟨t, hRelMem, hMir⟩ := sv.memory
  have hStartLe : start ≤ s.heapCursor := alloc.startLe rel
  have hStartBase : heapBase ≤ start := alloc.startBase
  have hCapMid : bMid.mem.pages * wasmPageBytes ≤ UInt32.size := by
    unfold wasmPageBytes; change _ ≤ 4294967296; omega
  have hOldCapLe : b.mem.pages * wasmPageBytes ≤ bMid.mem.pages * wasmPageBytes :=
    Nat.mul_le_mul_right wasmPageBytes hPagesGe
  -- Build hosted `heapMid` matching `s` below `s.heapCursor`, `bMid.mem` on `[s.heapCursor .. cur')`, and `0` above `cur'`.
  let heapMem : Array UInt8 := Array.ofFn fun (i : Fin (bMid.mem.pages * wasmPageBytes)) =>
    if i.val < start then 0
    else if i.val < s.heapCursor then
      match s.memory[i.val]? with
      | some v => v
      | none => 0
    else if i.val < cur' then bMid.mem.bytes i.val
    else 0
  let heapMid : MemoryState := {
    memory := heapMem
    heapCursor := cur'
    released := s.released }
  have hCurAligned : cur' % 8 = 0 := by
    have hCA : s.heapCursor % 8 = 0 := (alloc.frontier rel).cursorAligned
    dsimp only [cur']; omega
  have hCurInBounds : cur' ≤ heapMem.size := by
    simp only [heapMem, Array.size_ofFn]; exact hEndIn
  have hUnusedZeroB : ∀ x, cur' ≤ x → x < bMid.mem.pages * wasmPageBytes → bMid.mem.bytes x = 0 := by
    intro x hGe hLt
    rw [hFrame x (.inr hGe)]
    by_cases hLtB : x < b.mem.pages * wasmPageBytes
    · have hLtT : x < t.memory.size := by rwa [hRelMem.size_eq]
      rw [hRelMem.byte_eq x hLtT]
      have hGeT : t.heapCursor ≤ x := by
        have hC := hMir.cursor
        dsimp only [cur', s] at hGe ⊢; omega
      have hZ := hMir.frontier.unusedZero x hGeT hLtT
      rw [Array.getElem?_eq_getElem hLtT] at hZ
      exact Option.some.inj hZ
    · exact alloc.zeroTail rel x (Nat.le_of_not_lt hLtB)
  have hListsMid : FreeLists bMid.mem cur' s.released :=
    free_lists_frame sv.lists (Nat.le_add_right s.heapCursor sk) hFit fun x hx => by
      rcases hx with hLow | ⟨r, hr, _, hHi⟩
      · exact hFrame x (.inl (Nat.lt_of_lt_of_le hLow (Nat.le_trans hStartBase hStartLe)))
      · have hLim := (sv.lists.dead r hr).limit
        have hRL := hMir.least r hr
        unfold leastReusable at hRL hHi
        dsimp only [s] at *
        exact hFrame x (.inl (by omega))
  have hMirMid : Mirrors start heapMid (memStateOfWasm bMid.mem cur' s.released) := {
    bytes := fun x hOwn hLt => by
      simp only [heapMid, heapMem, Array.size_ofFn] at hLt
      simp only [memStateOfWasm, heapMid, heapMem, Array.getElem?_ofFn, hLt, ↓reduceDIte]
      have hNotLow : ¬ (x < start) := Nat.not_lt.mpr hOwn.1
      rw [if_neg hNotLow]
      by_cases hLtCur : x < s.heapCursor
      · rw [if_pos hLtCur]
        have hLtS : x < s.memory.size := Nat.lt_of_lt_of_le hLtCur (alloc.frontier rel).cursorInBounds
        have hLtT : x < t.memory.size := Nat.lt_of_lt_of_le hLtS hMir.size
        have hMirX := hMir.bytes x hOwn hLtS
        rw [Array.getElem?_eq_getElem hLtS, Array.getElem?_eq_getElem hLtT] at hMirX
        rw [Array.getElem?_eq_getElem hLtS, hFrame x (.inl hLtCur), hRelMem.byte_eq x hLtT]
        exact hMirX
      · rw [if_neg hLtCur]
        by_cases hLtCur' : x < cur'
        · rw [if_pos hLtCur']
        · rw [if_neg hLtCur', hUnusedZeroB x (Nat.le_of_not_lt hLtCur') hLt]
    size := by simp [heapMid, heapMem, memStateOfWasm]
    cursor := rfl
    frontier := {
      cursorAligned := hCurAligned
      cursorInBounds := by simp [memStateOfWasm, hEndIn]
      unusedZero := fun x hGe hLt => by
        simp only [memStateOfWasm, Array.size_ofFn] at hLt
        simp only [memStateOfWasm, Array.getElem?_ofFn, hLt, ↓reduceDIte]
        exact congrArg some (hUnusedZeroB x hGe hLt) }
    low := fun x hLt v hAt => by
      simp only [heapMid, heapMem, Array.getElem?_ofFn] at hAt
      split at hAt
      · simp only [hLt, ↓reduceIte, Option.some.injEq] at hAt; exact hAt.symm
      · cases hAt
    aligned := hMir.aligned
    least := hMir.least }
  have hGlobAt : bMid.globals.globals[g]? = some (.i32 (UInt32.ofNat cur')) := by
    obtain ⟨hgLt, _⟩ := List.getElem?_eq_some_iff.mp sv.frontier
    rw [hGlobals]; simp [setFrontierStore, hgLt]
  have hSvMid : StoreView start g (setHeap (clearFailure a) heapMid s.released) bMid := {
    memory := ⟨memStateOfWasm bMid.mem cur' s.released,
      memStateOfWasm_rel bMid.mem cur' s.released hCapMid,
      by simpa [setHeap, replaceHeap, clearFailure] using hMirMid⟩
    lists := by simpa [setHeap, replaceHeap, clearFailure] using hListsMid
    frontier := hGlobAt }
  have hFrontMid : ({ heapMid with released := s.released } : MemoryState).FrontierInvariant := {
    cursorAligned := hCurAligned
    cursorInBounds := hCurInBounds
    unusedZero := fun x hGe hLt => by
      simp only [heapMid, heapMem, Array.size_ofFn] at hLt
      simp only [heapMid, heapMem, Array.getElem?_ofFn, hLt, ↓reduceDIte]
      have h1 : ¬ (x < start) := by change s.heapCursor + sk ≤ x at hGe; omega
      have h2 : ¬ (x < s.heapCursor) := by change s.heapCursor + sk ≤ x at hGe; omega
      have h3 : ¬ (x < cur') := Nat.not_lt.mpr hGe
      simp [h1, h2, h3] }
  have hPageAlignMid : heapMid.memory.size % wasmPageBytes = 0 := by
    simp [heapMid, heapMem, Nat.mul_mod_left]
  have hZeroMid : ZeroTail bMid := fun x hx => by
    have hGeCur' : cur' ≤ x := Nat.le_trans hEndIn hx
    rw [hFrame x (.inr hGeCur')]
    exact alloc.zeroTail rel x (Nat.le_trans hOldCapLe hx)
  have hGlobLen : bMid.globals.globals.length = b.globals.globals.length := by
    rw [hGlobals]; simp [setFrontierStore]
  have hGlobOther : ∀ j, j ≠ g → bMid.globals.globals[j]? = b.globals.globals[j]? := fun j hNe => by
    rw [hGlobals]; simp [setFrontierStore, List.getElem?_set_ne hNe.symm]
  have hReportMid : ∀ x, heapBase ≤ x → x < start → bMid.mem.bytes x = b.mem.bytes x := fun x _ hHi =>
    hFrame x (.inl (by omega))
  exact ⟨setHeap (clearFailure a) heapMid s.released,
    alloc.keep rel hSvMid (by show start ≤ cur'; omega) (alloc.releasedAbove rel)
      hFrontMid hPageAlignMid hZeroMid hPagesCap hEq hGlobLen hGlobOther hReportMid⟩

end StorePreservation

/-! ## Section 4: Local-Slot Constants, Read-Only Free-List Peek, and 64-Bit Interval Bounds -/

section PeekAndInterval

/-- Exact local-slot indices of `ResidentNatArithmetic.powFunction` (2 params + 45 locals = 47 slots). -/
abbrev pLeft : Nat := 0
abbrev pRight : Nat := 1
abbrev pLeftCnt : Nat := 2
abbrev pIndex : Nat := 3
abbrev pWord : Nat := 4
abbrev pBase64 : Nat := 5
abbrev pLimit64 : Nat := 6
abbrev pValue64 : Nat := 7
abbrev pPartCnt : Nat := 8
abbrev pPartIdx : Nat := 9
abbrev pRaw : Nat := 10
abbrev pRightCnt : Nat := 11
abbrev pBitIdx : Nat := 12
abbrev pBaseWords : Nat := 13
abbrev pLoLimbs : Nat := 14
abbrev pHiLimbs : Nat := 15
abbrev pCapLimbs : Nat := 16
abbrev pCapWords : Nat := 17
abbrev pCurWords : Nat := 18
abbrev pMode : Nat := 19
abbrev pBuf : Nat := 20
abbrev pShift : Nat := 21
abbrev pCol : Nat := 22
abbrev pColLimit : Nat := 23
abbrev pInner : Nat := 24
abbrev pInnerEnd : Nat := 25
abbrev pAux : Nat := 26
abbrev pAux2 : Nat := 27
abbrev pExp64 : Nat := 28
abbrev pBaseLoM : Nat := 29
abbrev pBaseLoB : Nat := 30
abbrev pBaseHiM : Nat := 31
abbrev pBaseHiB : Nat := 32
abbrev pAccLoM : Nat := 33
abbrev pAccLoB : Nat := 34
abbrev pAccHiM : Nat := 35
abbrev pAccHiB : Nat := 36
abbrev pU0 : Nat := 37
abbrev pU1 : Nat := 38
abbrev pV0 : Nat := 39
abbrev pV1 : Nat := 40
abbrev pP00 : Nat := 41
abbrev pP01 : Nat := 42
abbrev pP10 : Nat := 43
abbrev pMid : Nat := 44
abbrev pLo64 : Nat := 45
abbrev pHi64 : Nat := 46

/-- Local-shape invariant for `powFunction` frames (`2` params, `45` locals). -/
abbrev PowShape (loc : Wasm.Locals) : Prop :=
  loc.params.length = 2 ∧ loc.locals.length = 45

/-- O(1) symbolic `local.set` step preserving `PowShape`. -/
theorem wp_set_pow {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {st : Store Unit} {loc : Wasm.Locals} {idx : Nat} {v : Wasm.Value} {vs : List Wasm.Value}
    (hSh : PowShape loc) (hIdx : idx < 47)
    (hNext : ∀ loc' : Wasm.Locals, PowShape loc' →
      loc'.get idx = some v → (∀ k, k ≠ idx → loc'.get k = loc.get k) →
      Wasm.wp n rest Q st { loc' with values := vs } {}) :
    Wasm.wp n (.localSet idx :: rest) Q st { loc with values := v :: vs } {} := by
  obtain ⟨loc', hSet⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { loc with values := v :: vs }) (value := v) (index := idx)
    (by dsimp only; omega)
  have hLen := FirTalos.Correctness.locals_lengths_of_set? hSet; dsimp only at hLen
  have hUpd := FirTalos.Correctness.localUpdate_of_set? hSet
  rw [Wasm.wp_localSet_cons]; dsimp only; rw [hSet]
  exact hNext loc' ⟨by omega, by omega⟩ hUpd.1 (fun k hNe => hUpd.2 hNe)

/-- Adapted Wasm program for `powWordAddr base idx`. -/
def powWordAddrProg (base idx : Nat) : Wasm.Program :=
  [.localGet base, .const (UInt32.ofNat headerBytes), .add,
   .localGet idx, .const 2, .shl, .add]

/-- Adapted Wasm program for `powLimbAddr base idx` (same as `limbAddress base idx 3`). -/
def powLimbAddrProg (base idx : Nat) : Wasm.Program :=
  [.localGet base, .const (UInt32.ofNat headerBytes), .add,
   .localGet idx, .const 3, .shl, .add]

/-- Adapted Wasm program for `powPeekFreeList reqIdx destIdx`. -/
def powPeekFreeListProg (reqIdx destIdx : Nat) : Wasm.Program := [
  .localGet reqIdx, .const 3, .shrU, .const 1, .sub, .const 255, .and, .const 4, .mul,
  .localSet pAux,
  .localGet pAux, .load32 0, .localSet destIdx,
  .block 0 0 [
    .loop 0 0 [
      .localGet destIdx,
      .iff 0 0 [
        .localGet destIdx, .load32 (UInt32.ofNat headerAllocationBytesOffset),
        .localGet reqIdx, .eq,
        .iff 0 0 [.br 3] [
          .localGet destIdx, .load32 (UInt32.ofNat freeListLinkOffset),
          .localSet destIdx,
          .br 2]] []]]]

/-- Match a block in `inSlot blocks (slot bytes)` against `blocks.takeExact bytes`. -/
private theorem inSlot_find?_eq_takeExact (blocks : ReleasedBlockIndex) (bytes : Nat) :
    ((inSlot blocks (slot bytes)).find? (·.bytes == bytes)) =
      (blocks.takeExact bytes).map Prod.fst := by
  cases hT : blocks.takeExact bytes with
  | none =>
    simp only [Option.map_none]
    have hNone : ∀ z ∈ inSlot blocks (slot bytes), (z.bytes == bytes) = false := fun z hz => by
      have hNe := takeExact_none hT z (List.mem_filter.mp hz).1
      exact beq_false_of_ne hNe
    exact List.find?_eq_none.mpr fun z hz => by rw [hNone z hz]; decide
  | some p =>
    rcases p with ⟨blk, rest⟩
    simp only [Option.map_some]
    obtain ⟨before, after, hEq, _, hMiss, hSz⟩ := takeExact_split hT
    have hSplit : inSlot blocks (slot bytes) =
        inSlot before (slot bytes) ++ blk :: inSlot after (slot bytes) := by
      simp [hEq, inSlot, hSz]
    rw [hSplit, List.find?_append]
    have hNoneBefore : (inSlot before (slot bytes)).find? (·.bytes == bytes) = none :=
      List.find?_eq_none.mpr fun z hz => by
        have hNe := hMiss z (List.mem_filter.mp hz).1
        rw [beq_false_of_ne hNe]; decide
    rw [hNoneBefore, Option.none_or]
    simp [hSz]

/-- Read-only free-list peek (`powPeekFreeListProg`): walks the allocator's bucket chain
without modifying memory or globals, writing `UInt32.ofNat blk.address.value` into `destIdx`
when `blocks.takeExact bytes = some (blk, rest)`, or `0` when `none`. -/
theorem wp_powPeekFreeList {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {b : Store Unit} {loc : Wasm.Locals} {frontier bytes reqIdx destIdx : Nat}
    {blocks : ReleasedBlockIndex}
    (hSh : PowShape loc) (hReqNe : reqIdx ≠ pAux) (hReqNeD : reqIdx ≠ destIdx)
    (hDestNeA : destIdx ≠ pAux) (hDestLt : destIdx < 47)
    (hReq : loc.get reqIdx = some (.i32 (UInt32.ofNat bytes)))
    (hLists : FreeLists b.mem frontier blocks)
    (hFrontIn : frontier ≤ b.mem.pages * wasmPageBytes)
    (hBase : heapBase ≤ frontier)
    (hBytesLo : headerBytes ≤ bytes) (hBytesLt : bytes < UInt32.size)
    (hCont : ∀ loc' : Wasm.Locals, PowShape loc' →
      loc'.get destIdx = some (.i32 (match blocks.takeExact bytes with
        | some (blk, _) => UInt32.ofNat blk.address.value
        | none => 0)) →
      (∀ k, k ≠ pAux → k ≠ destIdx → loc'.get k = loc.get k) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (powPeekFreeListProg reqIdx destIdx ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hSlotLt : slot bytes < 256 := slot_lt bytes
  have hEntNat : (entryAt (slot bytes)).toNat = 4 * slot bytes := entry_toNat hSlotLt
  have hBucket : (4 : UInt32) * ((255 : UInt32) &&& (UInt32.ofNat bytes >>> (3 % 32) - 1)) =
      entryAt (slot bytes) := by
    apply UInt32.toNat_inj.mp
    rw [hEntNat]
    have hShr : (UInt32.ofNat bytes >>> (3 % 32 : UInt32)).toNat = bytes / 8 := by
      change (UInt32.ofNat bytes >>> (3 : UInt32)).toNat = bytes / 8
      rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' hBytesLt]
      simp [Nat.shiftRight_eq_div_pow]
    have hSub : (UInt32.ofNat bytes >>> (3 % 32 : UInt32) - 1).toNat = bytes / 8 - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hShr]; unfold headerBytes at hBytesLo; simp; omega), hShr]
      rfl
    have hAnd : ((255 : UInt32) &&& (UInt32.ofNat bytes >>> (3 % 32 : UInt32) - 1)).toNat = slot bytes := by
      rw [UInt32.toNat_and, hSub, show (255 : UInt32).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
      rfl
    rw [UInt32.toNat_mul, hAnd, show (4 : UInt32).toNat = 4 from rfl]
    exact Nat.mod_eq_of_lt (by change _ < 4294967296; omega)
  have hEntIn : ¬ (b.mem.pages * 65536 < (entryAt (slot bytes)).toNat + 4) := by
    rw [hEntNat, ← show wasmPageBytes = 65536 from rfl]
    unfold heapBase at hBase; omega
  simp only [powPeekFreeListProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    hGetV, hReq, Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_sub_cons, Wasm.wp_and_cons,
    Wasm.wp_mul_cons, hBucket]
  refine wp_set_pow hSh (by decide) fun l1 hSh1 hL1A hL1O => ?_
  simp only [Wasm.wp_localGet_cons, hGetV, hL1A, Wasm.wp_load32_cons, UInt32.add_zero,
    UInt32.toNat_zero, Nat.add_zero, ite_eq_right hEntIn]
  refine wp_set_pow hSh1 hDestLt fun l2 hSh2 hL2D hL2O => ?_
  -- Expected output word
  let target : UInt32 := match (inSlot blocks (slot bytes)).find? (·.bytes == bytes) with
    | some blk => UInt32.ofNat blk.address.value
    | none => 0
  have hTargetEq : target = match blocks.takeExact bytes with
      | some (blk, _) => UInt32.ofNat blk.address.value
      | none => 0 := by
    simp only [target, inSlot_find?_eq_takeExact]
    cases blocks.takeExact bytes <;> rfl
  have hCont' : ∀ l' : Wasm.Locals, PowShape l' → l'.get destIdx = some (.i32 target) →
      (∀ k, k ≠ pAux → k ≠ destIdx → l'.get k = loc.get k) →
      Wasm.wp n rest Q b { l' with values := [] } {} := by
    intro l' hS hD hO; rw [hTargetEq] at hD; exact hCont l' hS hD hO
  apply Wasm.wp_block_cons
  let fullChain := inSlot blocks (slot bytes)
  let Inv2 : Wasm.AssertionF Unit := fun st s =>
    st = b ∧ s.values = [] ∧ PowShape s ∧
    (∀ k, k ≠ pAux → k ≠ destIdx → s.get k = loc.get k) ∧
    ∃ i : Nat, i ≤ fullChain.length ∧
      (∃ head, s.get destIdx = some (.i32 head) ∧ Chain b.mem head (fullChain.drop i)) ∧
      ((fullChain.drop i).find? (·.bytes == bytes) = fullChain.find? (·.bytes == bytes))
  -- Wait: `s` alone must determine `μ st s`! Since all addresses in `fullChain` are distinct
  -- (`blocks.Pairwise Apart`!), `head` uniquely determines `i` via `fullChain.findIdx (fun r => word r == head)`!
  let μ2 : Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.get destIdx with
    | some (.i32 head) =>
      if head = 0 then 0 else fullChain.length - fullChain.findIdx (fun r => word r == head)
    | _ => 0
  have hFullNodup : fullChain.Pairwise Apart := by
    unfold fullChain inSlot
    exact hLists.apart.filter _
  have hWordInj : ∀ {r1 r2 : ReleasedBlock}, r1 ∈ blocks → r2 ∈ blocks → Apart r1 r2 → word r1 ≠ word r2 := by
    intro r1 r2 hr1 hr2 hAp hEq
    have hD1 := (hLists.dead r1 hr1).complete
    have hD2 := (hLists.dead r2 hr2).complete
    unfold word at hEq
    have hNat := congrArg UInt32.toNat hEq
    rw [UInt32.toNat_ofNat_of_lt' (show r1.address.value < UInt32.size from r1.address.isLt),
      UInt32.toNat_ofNat_of_lt' (show r2.address.value < UInt32.size from r2.address.isLt)] at hNat
    rcases hAp with h1 | h2 <;> (unfold headerBytes at hD1 hD2; omega)
  have hFindIdx : ∀ (i : Nat) (hi : i < fullChain.length),
      fullChain.findIdx (fun r => word r == word fullChain[i]) = i := by
    intro i hi
    have hHelper : ∀ (ls : ReleasedBlockIndex) (j : Nat) (hj : j < ls.length),
        (∀ r ∈ ls, r ∈ blocks) →
        ls.Pairwise Apart → ls.findIdx (fun r => word r == word ls[j]) = j := by
      intro ls
      induction ls with
      | nil => intro j hj; simp at hj
      | cons a tl ih =>
        intro j hj hSub hPw
        cases j with
        | zero => simp [List.findIdx, List.findIdx.go]
        | succ j' =>
          have hJ' : j' < tl.length := by simpa using hj
          have hAp : Apart a tl[j'] := (List.pairwise_cons.mp hPw).1 _ (List.getElem_mem hJ')
          have hNe : (word a == word tl[j']) = false := beq_false_of_ne (hWordInj
            (hSub a (List.mem_cons_self ..)) (hSub _ (List.mem_cons_of_mem _ (List.getElem_mem hJ'))) hAp)
          simp only [List.findIdx_cons, List.getElem_cons_succ, hNe, Bool.cond_false]
          exact congrArg (· + 1) (ih j' hJ' (fun r hr => hSub r (List.mem_cons_of_mem _ hr))
            (List.pairwise_cons.mp hPw).2)
    exact hHelper fullChain i hi (fun r hr => (List.mem_filter.mp hr).1) hFullNodup
  have hInv0 : Inv2 b { l2 with values := [] } :=
    ⟨rfl, rfl, hSh2, fun k h1 h2 => (hL2O k h2).trans (hL1O k h1),
      0, Nat.zero_le _, ⟨b.mem.read32 (entryAt (slot bytes)), hL2D, by simpa [fullChain] using hLists.chain (slot bytes) hSlotLt⟩, rfl⟩
  refine Wasm.wp_loop_cons Inv2 μ2 hInv0 ?_
  rintro st s ⟨hStEq, hVals, hShS, hOther, i, hiLe, ⟨head, hSD, hCh⟩, hFindEq⟩
  subst st
  have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
  rw [hSVal]
  have hSReq : s.get reqIdx = some (.i32 (UInt32.ofNat bytes)) :=
    (hOther reqIdx hReqNe hReqNeD).trans hReq
  simp only [Wasm.wp_localGet_cons, hGetV, hSD]
  by_cases hiLt : i < fullChain.length
  · have hDrop : fullChain.drop i = fullChain[i] :: fullChain.drop (i + 1) :=
      List.drop_eq_getElem_cons hiLt
    rw [hDrop] at hCh hFindEq
    obtain ⟨rfl, hChNext⟩ := hCh
    set blk := fullChain[i]
    have hBlkMem : blk ∈ blocks := (List.mem_filter.mp (List.getElem_mem hiLt)).1
    have hDead := hLists.dead blk hBlkMem
    have hWordPos : word blk ≠ 0 := by
      intro hZ
      have h0 := congrArg UInt32.toNat hZ
      rw [word, UInt32.toNat_ofNat_of_lt' (show blk.address.value < UInt32.size from blk.address.isLt), UInt32.toNat_zero] at h0
      have := hDead.base; unfold heapBase at this; omega
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left hWordPos]
    have hAllocOff : headerAllocationBytesOffset = 12 := rfl
    have hLinkOff : freeListLinkOffset = 28 := rfl
    have hHdrBytes : headerBytes = 32 := rfl
    have hLim := hDead.limit; have hComp := hDead.complete; have hFits := hLists.fits
    have hWordNat : (word blk).toNat = blk.address.value :=
      UInt32.toNat_ofNat_of_lt' (show blk.address.value < UInt32.size from blk.address.isLt)
    have hAllocIn : ¬ (b.mem.pages * 65536 < (word blk).toNat + (UInt32.ofNat headerAllocationBytesOffset).toNat + 4) := by
      rw [hWordNat, hAllocOff, UInt32.toNat_ofNat_of_lt' (by decide : 12 < UInt32.size),
        ← show wasmPageBytes = 65536 from rfl]; omega
    have hAllocAddr : word blk + UInt32.ofNat headerAllocationBytesOffset =
        UInt32.ofNat (blk.address.value + 4 * 3) := by
      rw [word, ← UInt32.ofNat_add]; rfl
    have hAllocRd : b.mem.read32 (word blk + UInt32.ofNat headerAllocationBytesOffset) =
        UInt32.ofNat blk.bytes := by
      rw [hAllocAddr]; exact hDead.header 3 (UInt32.ofNat blk.bytes) rfl
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      hGetV, hSD, hSReq, Wasm.wp_load32_cons, ite_eq_right hAllocIn, hAllocRd, Wasm.wp_eq_cons]
    by_cases hEqB : blk.bytes = bytes
    · rw [ite_eq_left (by rw [hEqB])]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_br_cons]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      have hTgt : target = word blk := by
        simp only [target, show inSlot blocks (slot bytes) = fullChain from rfl, ← hFindEq,
          List.find?_cons, hEqB, beq_self_eq_true]; rfl
      exact hCont' s hShS (hTgt ▸ hSD) hOther
    · have hNeU : UInt32.ofNat blk.bytes ≠ UInt32.ofNat bytes := by
        intro hEq
        have := congrArg UInt32.toNat hEq
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hBytesLt] at this
        exact hEqB this
      rw [ite_eq_right hNeU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hLinkIn : ¬ (b.mem.pages * 65536 < (word blk).toNat + (UInt32.ofNat freeListLinkOffset).toNat + 4) := by
        rw [hWordNat, hLinkOff, UInt32.toNat_ofNat_of_lt' (by decide : 28 < UInt32.size),
          ← show wasmPageBytes = 65536 from rfl]; omega
      have hLinkAddr : word blk + UInt32.ofNat freeListLinkOffset = linkAt blk := by
        rw [word, linkAt, ← UInt32.ofNat_add]; rfl
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        hGetV, hSD, Wasm.wp_load32_cons, ite_eq_right hLinkIn, hLinkAddr]
      refine wp_set_pow hShS hDestLt fun s' hShS' hS'D hS'O => ?_
      simp only [Wasm.wp_br_cons, List.take_zero, List.drop_zero, List.nil_append]
      have hFindNext : (fullChain.drop (i + 1)).find? (·.bytes == bytes) =
          fullChain.find? (·.bytes == bytes) := by
        rw [← hFindEq, List.find?_cons, beq_false_of_ne hEqB]
      refine ⟨⟨rfl, rfl, hShS', fun k h1 h2 => (hS'O k h2).trans (hOther k h1 h2),
        i + 1, by omega, ⟨b.mem.read32 (linkAt blk), hS'D, hChNext⟩, hFindNext⟩, ?_⟩
      -- Measure strictly decreases!
      have hFindBlk : fullChain.findIdx (fun r => word r == word blk) = i := hFindIdx i hiLt
      simp only [μ2, hGetV, hSD, hS'D, ite_eq_right hWordPos, hFindBlk]
      by_cases hi1 : i + 1 < fullChain.length
      · have hDrop1 : fullChain.drop (i + 1) = fullChain[i + 1] :: fullChain.drop (i + 2) :=
          List.drop_eq_getElem_cons hi1
        rw [hDrop1] at hChNext
        obtain ⟨hHeadNext, _⟩ := hChNext
        have hBlk1Mem : fullChain[i + 1] ∈ blocks := (List.mem_filter.mp (List.getElem_mem hi1)).1
        have hNextPos : word fullChain[i + 1] ≠ 0 := by
          intro hZ
          have h0 := congrArg UInt32.toNat hZ
          rw [word, UInt32.toNat_ofNat_of_lt' (show fullChain[i + 1].address.value < UInt32.size from fullChain[i + 1].address.isLt), UInt32.toNat_zero] at h0
          have := (hLists.dead _ hBlk1Mem).base; unfold heapBase at this; omega
        rw [hHeadNext, ite_eq_right hNextPos, hFindIdx (i + 1) hi1]
        omega
      · have hEqEnd : fullChain.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hEqEnd] at hChNext
        have hHead0 : b.mem.read32 (linkAt blk) = 0 := hChNext
        rw [hHead0, ite_eq_left rfl]
        omega
  · have hEqEnd : fullChain.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [hEqEnd] at hCh hFindEq
    have hH0 : head = 0 := hCh
    subst hH0
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
    have hTgt : target = 0 := by
      simp [target, show inSlot blocks (slot bytes) = fullChain from rfl, ← hFindEq]
    exact hCont' s hShS (hTgt ▸ hSD) hOther

/-- Adapted Wasm program for `powIntervalMul m1 b1 m2 b2 mDst bDst roundUp`. -/
def powIntervalMulProg (m1 b1 m2 b2 mDst bDst : Nat) (roundUp : Bool) : Wasm.Program :=
  [ .localGet m1, .constI64 0xffffffff, .andI64, .localSet pU0,
    .localGet m1, .constI64 32, .shrUI64, .localSet pU1,
    .localGet m2, .constI64 0xffffffff, .andI64, .localSet pV0,
    .localGet m2, .constI64 32, .shrUI64, .localSet pV1,
    .localGet pU0, .localGet pV0, .mulI64, .localSet pP00,
    .localGet pU0, .localGet pV1, .mulI64, .localSet pP01,
    .localGet pU1, .localGet pV0, .mulI64, .localSet pP10,
    .localGet pP00, .constI64 32, .shrUI64,
    .localGet pP01, .constI64 0xffffffff, .andI64, .addI64,
    .localGet pP10, .constI64 0xffffffff, .andI64, .addI64,
    .localSet pMid,
    .localGet pP00, .constI64 0xffffffff, .andI64,
    .localGet pMid, .constI64 32, .shlI64, .orI64,
    .localSet pLo64,
    .localGet pU1, .localGet pV1, .mulI64,
    .localGet pP01, .constI64 32, .shrUI64, .addI64,
    .localGet pP10, .constI64 32, .shrUI64, .addI64,
    .localGet pMid, .constI64 32, .shrUI64, .addI64,
    .localSet pHi64,
    .localGet b1, .localGet b2, .addI64, .localSet bDst ] ++
  if !roundUp then [
    .localGet pHi64, .constI64 0x8000000000000000, .geUI64,
    .iff 0 0
      [.localGet pHi64, .localSet mDst]
      [ .localGet pHi64, .constI64 1, .shlI64,
        .localGet pLo64, .constI64 63, .shrUI64, .orI64,
        .localSet mDst,
        .localGet bDst, .constI64 1, .subI64, .localSet bDst ] ]
  else [
    .localGet pHi64, .constI64 0x8000000000000000, .geUI64,
    .iff 0 0
      [ .localGet pHi64, .localSet mDst,
        .localGet pLo64, .localSet pP00 ]
      [ .localGet pHi64, .constI64 1, .shlI64,
        .localGet pLo64, .constI64 63, .shrUI64, .orI64,
        .localSet mDst,
        .localGet bDst, .constI64 1, .subI64, .localSet bDst,
        .localGet pLo64, .constI64 1, .shlI64, .localSet pP00 ],
    .localGet pP00, .constI64 0, .neI64,
    .iff 0 0 [
      .localGet mDst, .constI64 0xffffffffffffffff, .eqI64,
      .iff 0 0
        [ .constI64 0x8000000000000000, .localSet mDst,
          .localGet bDst, .constI64 1, .addI64, .localSet bDst ]
        [ .localGet mDst, .constI64 1, .addI64, .localSet mDst ] ] [] ]

/-- Execution of `powIntervalMulProg` (both `roundUp = false` and `roundUp = true`)
matches `NatPowMath.intervalMulLo` / `NatPowMath.intervalMulHi` exactly, modifying
only `{mDst, bDst}` and scratch slots `37..46` (`pU0..pHi64`). -/
theorem wp_powIntervalMul {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {b : Store Unit} {loc : Wasm.Locals} {m1 b1 m2 b2 mDst bDst : Nat}
    {vm1 vm2 : UInt64} {vb1 vb2 : Nat} {roundUp : Bool}
    (hSh : PowShape loc)
    (hm1Lt : m1 < 37) (hb1Lt : b1 < 37) (hm2Lt : m2 < 37) (hb2Lt : b2 < 37)
    (hmDstLt : mDst < 37) (hbDstLt : bDst < 37) (hDstNe : mDst ≠ bDst)
    (hM1 : loc.get m1 = some (.i64 vm1)) (hB1 : loc.get b1 = some (.i64 (UInt64.ofNat vb1)))
    (hM2 : loc.get m2 = some (.i64 vm2)) (hB2 : loc.get b2 = some (.i64 (UInt64.ofNat vb2)))
    (hSumB : 1 ≤ vb1 + vb2) (hSumLt : vb1 + vb2 + 1 < UInt64.size)
    (hCont : ∀ loc' : Wasm.Locals, PowShape loc' →
      let res := if !roundUp then intervalMulLo vm1 vb1 vm2 vb2 else intervalMulHi vm1 vb1 vm2 vb2
      loc'.get mDst = some (.i64 res.1) →
      loc'.get bDst = some (.i64 (UInt64.ofNat res.2)) →
      (∀ k, k < 37 → k ≠ mDst → k ≠ bDst → loc'.get k = loc.get k) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (powIntervalMulProg m1 b1 m2 b2 mDst bDst roundUp ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hMod32 : (32 : UInt64) % 64 = 32 := rfl
  have hMod1 : (1 : UInt64) % 64 = 1 := rfl
  have hMod63 : (63 : UInt64) % 64 = 63 := rfl
  set u0 : UInt64 := vm1 &&& 0xffffffff
  set u1 : UInt64 := vm1 >>> 32
  set v0 : UInt64 := vm2 &&& 0xffffffff
  set v1 : UInt64 := vm2 >>> 32
  set p00 : UInt64 := u0 * v0
  set p01 : UInt64 := u0 * v1
  set p10 : UInt64 := u1 * v0
  set mid : UInt64 := (p00 >>> 32) + (p01 &&& (0xffffffff : UInt64)) + (p10 &&& (0xffffffff : UInt64))
  set lo64 : UInt64 := (p00 &&& (0xffffffff : UInt64)) ||| (mid <<< 32)
  set hi64 : UInt64 := (u1 * v1) + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
  have hMulEq : mul128Parts vm1 vm2 = (hi64, lo64) := rfl
  have hBAdd : UInt64.ofNat vb1 + UInt64.ofNat vb2 = UInt64.ofNat (vb1 + vb2) :=
    (UInt64.ofNat_add vb1 vb2).symm
  have hBSub : UInt64.ofNat (vb1 + vb2) - 1 = UInt64.ofNat (vb1 + vb2 - 1) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by omega)]; exact hSumB),
      UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]; rfl
  have hBAdd1 : UInt64.ofNat (vb1 + vb2) + 1 = UInt64.ofNat (vb1 + vb2 + 1) :=
    (UInt64.ofNat_add (vb1 + vb2) 1).symm
  have hBSubAdd1 : UInt64.ofNat (vb1 + vb2 - 1) + 1 = UInt64.ofNat (vb1 + vb2 - 1 + 1) :=
    (UInt64.ofNat_add (vb1 + vb2 - 1) 1).symm
  have hNe37 : ∀ {k s : Nat}, k < 37 → 37 ≤ s → k ≠ s := fun h1 h2 => by omega
  have hNe37' : ∀ {k s : Nat}, k < 37 → 37 ≤ s → s ≠ k := fun h1 h2 => by omega
  -- Step the shared 128-bit multiply + bDst := b1 + b2 prefix
  simp only [powIntervalMulProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    hGetV, hM1, Wasm.wp_constI64_cons, Wasm.wp_andI64_cons, Wasm.wp_shrUI64_cons, hMod32]
  refine wp_set_pow hSh (by decide) fun l1 hSh1 h1 h1O => ?_
  have hL1M1 := (h1O m1 (hNe37 hm1Lt (by decide))).trans hM1
  simp only [Wasm.wp_localGet_cons, hGetV, hL1M1, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hMod32]
  refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2 h2O => ?_
  have hL2M2 := (h2O m2 (hNe37 hm2Lt (by decide))).trans ((h1O m2 (hNe37 hm2Lt (by decide))).trans hM2)
  simp only [Wasm.wp_localGet_cons, hGetV, hL2M2, Wasm.wp_constI64_cons, Wasm.wp_andI64_cons]
  refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3 h3O => ?_
  have hL3M2 := (h3O m2 (hNe37 hm2Lt (by decide))).trans hL2M2
  simp only [Wasm.wp_localGet_cons, hGetV, hL3M2, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hMod32]
  refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4 h4O => ?_
  have hL4U0 := (h4O pU0 (by decide)).trans ((h3O pU0 (by decide)).trans ((h2O pU0 (by decide)).trans h1))
  have hL4U1 := (h4O pU1 (by decide)).trans ((h3O pU1 (by decide)).trans h2)
  have hL4V0 := (h4O pV0 (by decide)).trans h3
  simp only [Wasm.wp_localGet_cons, hGetV, hL4U0, hL4V0, Wasm.wp_mulI64_cons]
  refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5 h5O => ?_
  have hL5U0 := (h5O pU0 (by decide)).trans hL4U0
  have hL5V1 := (h5O pV1 (by decide)).trans h4
  simp only [Wasm.wp_localGet_cons, hGetV, hL5U0, hL5V1, Wasm.wp_mulI64_cons]
  refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6 h6O => ?_
  have hL6U1 := (h6O pU1 (by decide)).trans ((h5O pU1 (by decide)).trans hL4U1)
  have hL6V0 := (h6O pV0 (by decide)).trans ((h5O pV0 (by decide)).trans hL4V0)
  simp only [Wasm.wp_localGet_cons, hGetV, hL6U1, hL6V0, Wasm.wp_mulI64_cons]
  refine wp_set_pow hSh6 (by decide) fun l7 hSh7 h7 h7O => ?_
  have hL7P00 := (h7O pP00 (by decide)).trans ((h6O pP00 (by decide)).trans h5)
  have hL7P01 := (h7O pP01 (by decide)).trans h6
  simp only [Wasm.wp_localGet_cons, hGetV, hL7P00, hL7P01, h7, Wasm.wp_constI64_cons,
    Wasm.wp_shrUI64_cons, Wasm.wp_andI64_cons, Wasm.wp_addI64_cons, hMod32]
  refine wp_set_pow hSh7 (by decide) fun l8 hSh8 h8 h8O => ?_
  have hL8P00 := (h8O pP00 (by decide)).trans hL7P00
  simp only [Wasm.wp_localGet_cons, hGetV, hL8P00, h8, Wasm.wp_constI64_cons,
    Wasm.wp_andI64_cons, Wasm.wp_shlI64_cons, Wasm.wp_orI64_cons, hMod32]
  refine wp_set_pow hSh8 (by decide) fun l9 hSh9 h9 h9O => ?_
  have hL9U1 := (h9O pU1 (by decide)).trans ((h8O pU1 (by decide)).trans ((h7O pU1 (by decide)).trans hL6U1))
  have hL9V1 := (h9O pV1 (by decide)).trans ((h8O pV1 (by decide)).trans ((h7O pV1 (by decide)).trans ((h6O pV1 (by decide)).trans hL5V1)))
  have hL9P01 := (h9O pP01 (by decide)).trans ((h8O pP01 (by decide)).trans hL7P01)
  have hL9P10 := (h9O pP10 (by decide)).trans ((h8O pP10 (by decide)).trans h7)
  have hL9Mid := (h9O pMid (by decide)).trans h8
  simp only [Wasm.wp_localGet_cons, hGetV, hL9U1, hL9V1, hL9P01, hL9P10, hL9Mid,
    Wasm.wp_mulI64_cons, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, Wasm.wp_addI64_cons, hMod32]
  refine wp_set_pow hSh9 (by decide) fun l10 hSh10 h10 h10O => ?_
  have hKeep37 : ∀ k, k < 37 → l10.get k = loc.get k := fun k hk =>
    (h10O k (hNe37 hk (by decide))).trans ((h9O k (hNe37 hk (by decide))).trans ((h8O k (hNe37 hk (by decide))).trans
      ((h7O k (hNe37 hk (by decide))).trans ((h6O k (hNe37 hk (by decide))).trans ((h5O k (hNe37 hk (by decide))).trans
        ((h4O k (hNe37 hk (by decide))).trans ((h3O k (hNe37 hk (by decide))).trans ((h2O k (hNe37 hk (by decide))).trans
          (h1O k (hNe37 hk (by decide)))))))))))
  have hL10B1 := (hKeep37 b1 hb1Lt).trans hB1
  have hL10B2 := (hKeep37 b2 hb2Lt).trans hB2
  have hL10Lo := (h10O pLo64 (by decide)).trans h9
  simp only [Wasm.wp_localGet_cons, hGetV, hL10B1, hL10B2, Wasm.wp_addI64_cons, hBAdd]
  refine wp_set_pow hSh10 (by omega) fun l11 hSh11 h11 h11O => ?_
  have hL11Hi := (h11O pHi64 (hNe37' hbDstLt (by decide))).trans h10
  have hL11Lo := (h11O pLo64 (hNe37' hbDstLt (by decide))).trans hL10Lo
  have hL11Keep : ∀ k, k < 37 → k ≠ bDst → l11.get k = loc.get k := fun k hk hNe =>
    (h11O k hNe).trans (hKeep37 k hk)
  cases roundUp with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, hGetV, hL11Hi, Wasm.wp_constI64_cons, Wasm.wp_geUI64_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hGe : (0x8000000000000000 : UInt64) ≤ hi64
    · rw [ite_eq_left hGe, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        hGetV, hL11Hi]
      refine wp_set_pow hSh11 (by omega) fun l12 hSh12 h12 h12O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      have hRes : intervalMulLo vm1 vb1 vm2 vb2 = (hi64, vb1 + vb2) := by
        unfold intervalMulLo; rw [hMulEq]; dsimp only
        rw [if_pos (by exact UInt64.le_iff_toNat_le.mp hGe)]
      have hCont' := hCont l12 hSh12
      simp only [Bool.not_false, ↓reduceIte, hRes] at hCont'
      exact hCont' h12 ((h12O bDst hDstNe.symm).trans h11)
        (fun k hk hNm hNb => (h12O k hNm).trans (hL11Keep k hk hNb))
    · rw [ite_eq_right hGe, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        hGetV, hL11Hi, hL11Lo, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons, Wasm.wp_shrUI64_cons,
        Wasm.wp_orI64_cons, hMod1, hMod63]
      refine wp_set_pow hSh11 (by omega) fun l12 hSh12 h12 h12O => ?_
      have hL12B := (h12O bDst hDstNe.symm).trans h11
      simp only [Wasm.wp_localGet_cons, hGetV, hL12B, Wasm.wp_constI64_cons, Wasm.wp_subI64_cons, hBSub]
      refine wp_set_pow hSh12 (by omega) fun l13 hSh13 h13 h13O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      have hNotGe : ¬ ((0x8000000000000000 : UInt64) ≤ hi64) := hGe
      have hRes : intervalMulLo vm1 vb1 vm2 vb2 = ((hi64 <<< 1) ||| (lo64 >>> 63), vb1 + vb2 - 1) := by
        unfold intervalMulLo; rw [hMulEq]; dsimp only
        rw [if_neg (by intro h; exact hNotGe (UInt64.le_iff_toNat_le.mpr h))]
      have hCont' := hCont l13 hSh13
      simp only [Bool.not_false, ↓reduceIte, hRes] at hCont'
      exact hCont' ((h13O mDst hDstNe).trans h12) h13
        (fun k hk hNm hNb => (h13O k hNb).trans ((h12O k hNm).trans (hL11Keep k hk hNb)))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, hGetV, hL11Hi, Wasm.wp_constI64_cons, Wasm.wp_geUI64_cons]
    -- Factor the post-normalize rounding step cleanly over `(mRaw, bRaw, rem)`!
    let mRaw : UInt64 := if (0x8000000000000000 : UInt64) ≤ hi64 then hi64 else (hi64 <<< 1) ||| (lo64 >>> 63)
    let bRaw : Nat := if (0x8000000000000000 : UInt64) ≤ hi64 then vb1 + vb2 else vb1 + vb2 - 1
    let rem : UInt64 := if (0x8000000000000000 : UInt64) ≤ hi64 then lo64 else lo64 <<< 1
    have hAfterNorm : ∀ (lN : Wasm.Locals), PowShape lN →
        lN.get mDst = some (.i64 mRaw) →
        lN.get bDst = some (.i64 (UInt64.ofNat bRaw)) →
        lN.get pP00 = some (.i64 rem) →
        (∀ k, k < 37 → k ≠ mDst → k ≠ bDst → lN.get k = loc.get k) →
        Wasm.wp n ([.localGet pP00, .constI64 0, .neI64,
          .iff 0 0 [
            .localGet mDst, .constI64 0xffffffffffffffff, .eqI64,
            .iff 0 0
              [.constI64 0x8000000000000000, .localSet mDst,
               .localGet bDst, .constI64 1, .addI64, .localSet bDst]
              [.localGet mDst, .constI64 1, .addI64, .localSet mDst]] []] ++ rest)
          Q b { lN with values := [] } {} := by
      intro lN hShN hNM hNB hNR hNO
      have hResEq : intervalMulHi vm1 vb1 vm2 vb2 =
          if rem ≠ 0 then
            if mRaw = 0xffffffffffffffff then (0x8000000000000000, bRaw + 1) else (mRaw + 1, bRaw)
          else (mRaw, bRaw) := by
        unfold intervalMulHi; rw [hMulEq]; dsimp only [mRaw, bRaw, rem]
        by_cases hG : (0x8000000000000000 : UInt64) ≤ hi64
        · have hGNat : 2 ^ 63 ≤ hi64.toNat := UInt64.le_iff_toNat_le.mp hG
          simp only [hG, hGNat, ↓reduceIte, beq_iff_eq]
        · have hGNat : ¬ (2 ^ 63 ≤ hi64.toNat) := fun h => hG (UInt64.le_iff_toNat_le.mpr h)
          simp only [hG, hGNat, ↓reduceIte, beq_iff_eq]
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hNR,
        Wasm.wp_constI64_cons, Wasm.wp_neI64_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hRemNe : rem ≠ 0
      · rw [ite_eq_left hRemNe, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          hGetV, hNM, Wasm.wp_constI64_cons, Wasm.wp_eqI64_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hMax : mRaw = 0xffffffffffffffff
        · rw [ite_eq_left hMax, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_constI64_cons]
          refine wp_set_pow hShN (by omega) fun lA hShA hAM hAO => ?_
          have hAB := (hAO bDst hDstNe.symm).trans hNB
          have hBPlus : UInt64.ofNat bRaw + 1 = UInt64.ofNat (bRaw + 1) :=
            (UInt64.ofNat_add bRaw 1).symm
          simp only [Wasm.wp_localGet_cons, hGetV, hAB, Wasm.wp_constI64_cons,
            Wasm.wp_addI64_cons, hBPlus]
          refine wp_set_pow hShA (by omega) fun lB hShB hBB hBO => ?_
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          have hCont' := hCont lB hShB
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hResEq, if_pos hRemNe, if_pos hMax] at hCont'
          exact hCont' ((hBO mDst hDstNe).trans hAM) hBB
            (fun k hk hNm hNb => (hBO k hNb).trans ((hAO k hNm).trans (hNO k hk hNm hNb)))
        · rw [ite_eq_right hMax, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
            hGetV, hNM, Wasm.wp_constI64_cons, Wasm.wp_addI64_cons]
          refine wp_set_pow hShN (by omega) fun lA hShA hAM hAO => ?_
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          have hCont' := hCont lA hShA
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hResEq, if_pos hRemNe, if_neg hMax] at hCont'
          exact hCont' hAM ((hAO bDst hDstNe.symm).trans hNB)
            (fun k hk hNm hNb => (hAO k hNm).trans (hNO k hk hNm hNb))
      · rw [ite_eq_right hRemNe, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        have hCont' := hCont lN hShN
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hResEq, if_neg hRemNe] at hCont'
        exact hCont' hNM hNB hNO
    apply Wasm.wp_iff_cons rfl
    by_cases hGe : (0x8000000000000000 : UInt64) ≤ hi64
    · rw [ite_eq_left hGe, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        hGetV, hL11Hi]
      refine wp_set_pow hSh11 (by omega) fun l12 hSh12 h12 h12O => ?_
      have hL12Lo := (h12O pLo64 (hNe37' hmDstLt (by decide))).trans hL11Lo
      simp only [Wasm.wp_localGet_cons, hGetV, hL12Lo]
      refine wp_set_pow hSh12 (by decide) fun l13 hSh13 h13 h13O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      have hG := hAfterNorm l13 hSh13
        (by dsimp only [mRaw]; rw [ite_eq_left hGe]; exact (h13O mDst (hNe37 hmDstLt (by decide))).trans h12)
        (by dsimp only [bRaw]; rw [ite_eq_left hGe]; exact (h13O bDst (hNe37 hbDstLt (by decide))).trans ((h12O bDst hDstNe.symm).trans h11))
        (by dsimp only [rem]; rw [ite_eq_left hGe]; exact h13)
        (fun k hk hNm hNb => (h13O k (hNe37 hk (by decide))).trans ((h12O k hNm).trans (hL11Keep k hk hNb)))
      simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons] using hG
    · rw [ite_eq_right hGe, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        hGetV, hL11Hi, hL11Lo, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons, Wasm.wp_shrUI64_cons,
        Wasm.wp_orI64_cons, hMod1, hMod63]
      refine wp_set_pow hSh11 (by omega) fun l12 hSh12 h12 h12O => ?_
      have hL12B := (h12O bDst hDstNe.symm).trans h11
      simp only [Wasm.wp_localGet_cons, hGetV, hL12B, Wasm.wp_constI64_cons, Wasm.wp_subI64_cons, hBSub]
      refine wp_set_pow hSh12 (by omega) fun l13 hSh13 h13 h13O => ?_
      have hL13Lo := (h13O pLo64 (hNe37' hbDstLt (by decide))).trans ((h12O pLo64 (hNe37' hmDstLt (by decide))).trans hL11Lo)
      simp only [Wasm.wp_localGet_cons, hGetV, hL13Lo, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons, hMod1]
      refine wp_set_pow hSh13 (by decide) fun l14 hSh14 h14 h14O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      have hG := hAfterNorm l14 hSh14
        (by dsimp only [mRaw]; rw [ite_eq_right hGe]
            exact (h14O mDst (hNe37 hmDstLt (by decide))).trans ((h13O mDst hDstNe).trans h12))
        (by dsimp only [bRaw]; rw [ite_eq_right hGe]; exact (h14O bDst (hNe37 hbDstLt (by decide))).trans h13)
        (by dsimp only [rem]; rw [ite_eq_right hGe]; exact h14)
        (fun k hk hNm hNb => (h14O k (hNe37 hk (by decide))).trans ((h13O k hNb).trans ((h12O k hNm).trans (hL11Keep k hk hNb))))
      simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.wp_constI64_cons] using hG

/-- Adapted Wasm program for `powInitBounds`. -/
def powInitBoundsProg : Wasm.Program :=
  [ .localGet pBase64, .clzI64, .localSet pU0,
    .localGet pLeftCnt, .extendUI32, .constI64 6, .shlI64,
    .localGet pU0, .subI64, .localSet pBaseLoB,
    .const 0, .localSet pAux2,
    .localGet pLeftCnt, .const 1, .eq,
    .iff 0 0
      [ .localGet pBase64, .localGet pU0, .shlI64, .localSet pBaseLoM ]
      ([ .localGet pLeftCnt, .const 2, .sub, .localSet pPartIdx ] ++
        powLimbAddrProg pLeft pPartIdx ++ [
          .load64 0, .localSet pV0,
          .localGet pU0, .eqzI64,
          .iff 0 0
            [ .localGet pBase64, .localSet pBaseLoM,
              .localGet pV0, .constI64 0, .neI64,
              .iff 0 0 [.const 1, .localSet pAux2] [] ]
            [ .localGet pBase64, .localGet pU0, .shlI64,
              .localGet pV0, .constI64 64, .localGet pU0, .subI64, .shrUI64, .orI64,
              .localSet pBaseLoM,
              .localGet pV0, .localGet pU0, .shlI64, .constI64 0, .neI64,
              .iff 0 0 [.const 1, .localSet pAux2] [] ],
          .const 0, .localSet pAux,
          .loop 0 0 [
            .localGet pAux, .localGet pPartIdx, .ltU,
            .iff 0 0 [
              .localGet pAux2, .eqz,
              .iff 0 0 (powLimbAddrProg pLeft pAux ++ [
                .load64 0, .constI64 0, .neI64,
                .iff 0 0 [.const 1, .localSet pAux2] [],
                .localGet pAux, .const 1, .add, .localSet pAux,
                .br 2]) []] []]]),
    .localGet pAux2, .eqz,
    .iff 0 0
      [ .localGet pBaseLoM, .localSet pBaseHiM,
        .localGet pBaseLoB, .localSet pBaseHiB ]
      [ .localGet pBaseLoM, .constI64 0xffffffffffffffff, .eqI64,
        .iff 0 0
          [ .constI64 0x8000000000000000, .localSet pBaseHiM,
            .localGet pBaseLoB, .constI64 1, .addI64, .localSet pBaseHiB ]
          [ .localGet pBaseLoM, .constI64 1, .addI64, .localSet pBaseHiM,
            .localGet pBaseLoB, .localSet pBaseHiB ] ] ]

/-- Adapted Wasm program for `powComputeLimbBounds` with `oomIdx`. -/
def powComputeLimbBoundsProg (oomIdx : Nat) : Wasm.Program :=
  powInitBoundsProg ++ [
    .localGet pBaseLoM, .localSet pAccLoM,
    .localGet pBaseLoB, .localSet pAccLoB,
    .localGet pBaseHiM, .localSet pAccHiM,
    .localGet pBaseHiB, .localSet pAccHiB,
    .const 63, .localGet pExp64, .clzI64, .wrapI64, .sub, .localSet pBitIdx,
    .loop 0 0 [
      .localGet pBitIdx,
      .iff 0 0 ([
        .localGet pBitIdx, .const 1, .sub, .localSet pBitIdx] ++
        powIntervalMulProg pAccLoM pAccLoB pAccLoM pAccLoB pAccLoM pAccLoB false ++
        powIntervalMulProg pAccHiM pAccHiB pAccHiM pAccHiB pAccHiM pAccHiB true ++ [
        .localGet pExp64, .localGet pBitIdx, .extendUI32, .shrUI64,
        .constI64 1, .andI64, .wrapI64,
        .iff 0 0
          (powIntervalMulProg pAccLoM pAccLoB pBaseLoM pBaseLoB pAccLoM pAccLoB false ++
           powIntervalMulProg pAccHiM pAccHiB pBaseHiM pBaseHiB pAccHiM pAccHiB true) [],
        .localGet pAccLoB, .constI64 34359738368, .gtUI64,
        .iff 0 0 [.call oomIdx] [],
        .br 1]) []],
    .localGet pAccLoB, .constI64 1, .subI64, .constI64 6, .shrUI64, .constI64 1, .addI64,
    .localSet pAccLoB,
    .localGet pAccHiB, .constI64 1, .subI64, .constI64 6, .shrUI64, .constI64 1, .addI64,
    .localSet pAccHiB,
    .localGet pAccLoB, .constI64 536870907, .geUI64,
    .iff 0 0 [.call oomIdx] [],
    .localGet pAccLoB, .wrapI64, .localSet pLoLimbs,
    .localGet pAccHiB, .wrapI64, .localSet pHiLimbs]

/-- Split a natural `x` into its top two limbs and lower tail:
`x = naturalLimbsValue (limbs.take (cx - 2)) + (v0 + 2^64 * top) * 2^(64 * (cx - 2))`. -/
private theorem natural_top_two_limbs {x : Nat} (hCx : 2 ≤ (naturalLimbs x).length) :
    let cx := (naturalLimbs x).length
    let top := naturalLimbAt x (cx - 1)
    let v0 := naturalLimbAt x (cx - 2)
    let tail := naturalLimbsValue ((naturalLimbs x).take (cx - 2))
    x = tail + (v0.toNat + 2 ^ 64 * top.toNat) * 2 ^ (64 * (cx - 2)) ∧
    tail < 2 ^ (64 * (cx - 2)) ∧
    (tail = 0 ↔ ∀ i < cx - 2, naturalLimbAt x i = 0) := by
  intro cx top v0 tail
  have hTake : naturalLimbs x = (naturalLimbs x).take (cx - 2) ++ [v0, top] := by
    have hSplit := (List.take_append_drop (cx - 2) (naturalLimbs x)).symm
    have hDrop : (naturalLimbs x).drop (cx - 2) = [v0, top] := by
      have h1 : cx - 2 < (naturalLimbs x).length := by omega
      have h2 : cx - 1 < (naturalLimbs x).length := by omega
      have hD1 := List.drop_eq_getElem_cons h1
      have hD2 := List.drop_eq_getElem_cons h2
      have hD3 : (naturalLimbs x).drop cx = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
      rw [show cx - 2 + 1 = cx - 1 by omega] at hD1
      rw [show cx - 1 + 1 = cx by omega] at hD2
      rw [hD1, hD2, hD3]
      have hV0 : (naturalLimbs x)[cx - 2] = v0 := by
        simp [v0, naturalLimbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      have hTop : (naturalLimbs x)[cx - 1] = top := by
        simp [top, naturalLimbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rw [hV0, hTop]
    rw [hDrop] at hSplit; exact hSplit
  have hValApp : ∀ (xs ys : List UInt64),
      naturalLimbsValue (xs ++ ys) = naturalLimbsValue xs + naturalLimbsValue ys * (2 ^ 64) ^ xs.length := by
    intro xs ys
    induction xs with
    | nil => simp [naturalLimbsValue]
    | cons a rest ih =>
      simp only [List.cons_append, naturalLimbsValue, List.length_cons, ih]
      change a.toNat + 2 ^ 64 * (naturalLimbsValue rest + naturalLimbsValue ys * (2 ^ 64) ^ rest.length) =
        a.toNat + 2 ^ 64 * naturalLimbsValue rest + naturalLimbsValue ys * (2 ^ 64) ^ (rest.length + 1)
      rw [Nat.mul_add, ← Nat.add_assoc]; congr 1
      rw [Nat.pow_succ]; exact (Nat.mul_left_comm _ _ _).trans (congrArg _ (Nat.mul_comm _ _))
  have hLenTake : ((naturalLimbs x).take (cx - 2)).length = cx - 2 := by
    rw [List.length_take]; omega
  have hEq : x = tail + (v0.toNat + 2 ^ 64 * top.toNat) * 2 ^ (64 * (cx - 2)) := by
    have hRound := naturalLimbs_value x
    rw [← hRound, hTake, hValApp, hLenTake, ← Nat.pow_mul]
    simp only [tail, naturalLimbsValue, Nat.mul_zero, Nat.add_zero]
    rfl
  have hValLt : ∀ (ls : List UInt64), naturalLimbsValue ls < (2 ^ 64) ^ ls.length := by
    intro ls
    induction ls with
    | nil => simp [naturalLimbsValue]
    | cons a rest ih =>
      simp only [naturalLimbsValue, List.length_cons, Nat.pow_succ]
      have ha : a.toNat < 2 ^ 64 := a.toNat_lt
      change a.toNat + 2 ^ 64 * naturalLimbsValue rest < (2 ^ 64) ^ rest.length * 2 ^ 64
      rw [Nat.mul_comm ((2 ^ 64) ^ rest.length) (2 ^ 64)]
      have h1 : 2 ^ 64 * (naturalLimbsValue rest + 1) ≤ 2 ^ 64 * (2 ^ 64) ^ rest.length :=
        Nat.mul_le_mul_left _ ih
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
  have hTailLt : tail < 2 ^ (64 * (cx - 2)) := by
    have h := hValLt ((naturalLimbs x).take (cx - 2))
    rw [hLenTake, ← Nat.pow_mul] at h; exact h
  have hValZeroIff : ∀ (ls : List UInt64),
      naturalLimbsValue ls = 0 ↔ ∀ i (hi : i < ls.length), ls[i] = 0 := by
    intro ls
    induction ls with
    | nil => simp [naturalLimbsValue]
    | cons a rest ih =>
      constructor
      · intro hZ i hi
        simp only [naturalLimbsValue] at hZ
        change a.toNat + 18446744073709551616 * naturalLimbsValue rest = 0 at hZ
        have ha0 : a = 0 := UInt64.toNat_inj.mp (by change a.toNat = 0; omega)
        have hR0 : naturalLimbsValue rest = 0 := by omega
        cases i with
        | zero => simpa using ha0
        | succ i' => exact (ih.mp hR0) i' (by simpa using hi)
      · intro hAll
        have ha0 : a = 0 := hAll 0 (by simp)
        have hR0 : naturalLimbsValue rest = 0 := ih.mpr fun i' hi' => hAll (i' + 1) (by simpa using hi')
        simp [naturalLimbsValue, ha0, hR0]
  refine ⟨hEq, hTailLt, ?_⟩
  rw [show tail = naturalLimbsValue ((naturalLimbs x).take (cx - 2)) from rfl, hValZeroIff]
  constructor
  · intro hAll i hi
    have hTakeI := hAll i (by rw [hLenTake]; exact hi)
    rw [List.getElem_take] at hTakeI
    have hiLt : i < (naturalLimbs x).length := by omega
    simp [naturalLimbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, hTakeI]
  · intro hAll i hi
    rw [hLenTake] at hi
    rw [List.getElem_take]
    have hiLt : i < (naturalLimbs x).length := by omega
    have hAt := hAll i hi
    simp [naturalLimbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt] at hAt
    exact hAt

/-- Execution of `powInitBoundsProg`: initializes `(baseLoM, baseLoB)` and `(baseHiM, baseHiB)`
satisfying `NatPowMath.LoBound`, `NatPowMath.HiBound`, `NatPowMath.RatioBound 4`, with zero
memory writes and preserving `pLeft`, `pRight`, `pLeftCnt`, `pIndex`, `pBase64`, `pRightCnt`,
`pExp64`. -/
theorem wp_powInitBounds {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {t : MemoryState} {b : Store Unit} {loc : Wasm.Locals} {wL : Word32} {a : Nat}
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL a)
    (ha : 2 ≤ a)
    (hSh : PowShape loc)
    (hLeft : loc.get pLeft = some (.i32 (UInt32.ofNat wL.value)))
    (hCnt : loc.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs a).length)))
    (hBase64 : loc.get pBase64 = some (.i64 (naturalLimbAt a ((naturalLimbs a).length - 1))))
    (hCont : ∀ (loc' : Wasm.Locals) (mLo mHi : UInt64) (bLo bHi : Nat),
      PowShape loc' →
      loc'.get pBaseLoM = some (.i64 mLo) →
      loc'.get pBaseLoB = some (.i64 (UInt64.ofNat bLo)) →
      loc'.get pBaseHiM = some (.i64 mHi) →
      loc'.get pBaseHiB = some (.i64 (UInt64.ofNat bHi)) →
      2 ^ 63 ≤ mLo.toNat → 2 ^ 63 ≤ mHi.toNat →
      1 ≤ bLo → 1 ≤ bHi → bLo ≤ bHi → bHi ≤ 64 * (naturalLimbs a).length + 1 →
      LoBound mLo.toNat bLo a → HiBound mHi.toNat bHi a →
      RatioBound 4 (mLo.toNat * 2 ^ bLo) (mHi.toNat * 2 ^ bHi) →
      (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] →
        loc'.get k = loc.get k) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (powInitBoundsProg ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  set cx := (naturalLimbs a).length
  set top := naturalLimbAt a (cx - 1)
  have hCxPos : 1 ≤ cx := NatPowMath.naturalLimbs_length_pos a
  have hCxLt : cx < 536870908 := naturalRep_limbCount_lt_max hMem hRepL
  have hTopNe : top ≠ 0 := by
    have hTopPos : 0 < top.toNat := by
      by_cases h1 : cx = 1
      · have hLt64 : a < UInt64.size := (naturalLimbs_length_eq_one_iff a).mp h1
        have hEq : top = UInt64.ofNat a := by
          simp only [top, h1, Nat.sub_self]; unfold naturalLimbAt naturalLimbs
          rw [dite_eq_left hLt64]; rfl
        rw [hEq, UInt64.toNat_ofNat_of_lt' hLt64]; omega
      · have hGe := naturalLimbs_ge_pow a (by omega)
        have hCx2 : 2 ≤ cx := by omega
        obtain ⟨hEq, hTailLt, _⟩ := natural_top_two_limbs hCx2
        apply Classical.byContradiction; intro hZ
        have hT0 : top.toNat = 0 := by omega
        rw [hT0, Nat.mul_zero, Nat.add_zero] at hEq
        have hv0 : (naturalLimbAt a (cx - 2)).toNat < 2 ^ 64 := (naturalLimbAt a (cx - 2)).toNat_lt
        have hPow : 2 ^ (64 * (cx - 1)) = 2 ^ 64 * 2 ^ (64 * (cx - 2)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hMul : ((naturalLimbAt a (cx - 2)).toNat + 1) * 2 ^ (64 * (cx - 2)) ≤
            2 ^ 64 * 2 ^ (64 * (cx - 2)) := Nat.mul_le_mul_right _ hv0
        rw [Nat.add_mul, Nat.one_mul] at hMul
        dsimp only [cx] at hEq hTailLt hPow hMul; omega
    intro h0; rw [h0] at hTopPos; simp at hTopPos
  have hClz : Wasm.clz64 64 top = 63 - top.toNat.log2 := clz64_eq_sub_log2 hTopNe
  set u0 : Nat := 63 - top.toNat.log2
  have hu0Lt : u0 < 64 := by omega
  have hTopLogLt : top.toNat.log2 < 64 := (Nat.log2_lt (by
    apply Classical.byContradiction; intro h0
    apply hTopNe; apply UInt64.toNat_inj.mp; change top.toNat = 0; omega)).mpr top.toNat_lt
  set bLo : Nat := 64 * cx - u0
  have hbLoGe2 : 2 ≤ bLo := by
    by_cases h1 : cx = 1
    · have hLt64 : a < UInt64.size := (naturalLimbs_length_eq_one_iff a).mp h1
      have hTopEq : top.toNat = a := by
        have hT : top = UInt64.ofNat a := by
          simp only [top, h1, Nat.sub_self]; unfold naturalLimbAt naturalLimbs
          rw [dite_eq_left hLt64]; rfl
        rw [hT, UInt64.toNat_ofNat_of_lt' hLt64]
      have hLogGe1 : 1 ≤ top.toNat.log2 := (Nat.le_log2 (by omega)).mpr (by rw [hTopEq]; exact ha)
      omega
    · omega
  have hbLoPos : 1 ≤ bLo := by omega
  have hbLoLe : bLo ≤ 64 * cx := by omega
  have hCxLt32 : cx < UInt32.size := by change cx < 4294967296; omega
  have hCxExt : (UInt32.ofNat cx).toNat = cx := UInt32.toNat_ofNat_of_lt' hCxLt32
  have hShl6 : UInt64.ofNat cx <<< ((6 : UInt64) % 64) = UInt64.ofNat (64 * cx) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, show ((6 : UInt64) % 64).toNat % 64 = 6 from rfl,
      Nat.shiftLeft_eq, UInt64.toNat_ofNat_of_lt' (by change cx < 18446744073709551616; omega),
      UInt64.toNat_ofNat_of_lt' (by change 64 * cx < 18446744073709551616; omega)]
    rw [Nat.mod_eq_of_lt (by change cx * 64 < 18446744073709551616; omega)]; omega
  have hSubB : UInt64.ofNat (64 * cx) - UInt64.ofNat u0 = UInt64.ofNat bLo := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le,
        UInt64.toNat_ofNat_of_lt' (by change u0 < 18446744073709551616; omega),
        UInt64.toNat_ofNat_of_lt' (by change 64 * cx < 18446744073709551616; omega)]; omega),
      UInt64.toNat_ofNat_of_lt' (by change 64 * cx < 18446744073709551616; omega),
      UInt64.toNat_ofNat_of_lt' (by change u0 < 18446744073709551616; omega),
      UInt64.toNat_ofNat_of_lt' (by change bLo < 18446744073709551616; omega)]
  -- Step the shared suffix (computing baseHiM, baseHiB from baseLoM, baseLoB, hasRem)
  have hFinish : ∀ (l : Wasm.Locals) (mLo : UInt64) (hasRem : Bool),
      PowShape l →
      l.get pBaseLoM = some (.i64 mLo) →
      l.get pBaseLoB = some (.i64 (UInt64.ofNat bLo)) →
      l.get pAux2 = some (.i32 (if hasRem then 1 else 0)) →
      2 ^ 63 ≤ mLo.toNat →
      mLo.toNat * 2 ^ bLo ≤ a * 2 ^ 64 →
      (if hasRem then a * 2 ^ 64 < (mLo.toNat + 1) * 2 ^ bLo else a * 2 ^ 64 = mLo.toNat * 2 ^ bLo) →
      (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → l.get k = loc.get k) →
      Wasm.wp n ([
        .localGet pAux2, .eqz,
        .iff 0 0
          [.localGet pBaseLoM, .localSet pBaseHiM, .localGet pBaseLoB, .localSet pBaseHiB]
          [.localGet pBaseLoM, .constI64 0xffffffffffffffff, .eqI64,
            .iff 0 0
              [.constI64 0x8000000000000000, .localSet pBaseHiM,
               .localGet pBaseLoB, .constI64 1, .addI64, .localSet pBaseHiB]
              [.localGet pBaseLoM, .constI64 1, .addI64, .localSet pBaseHiM,
               .localGet pBaseLoB, .localSet pBaseHiB]]] ++ rest) Q b { l with values := [] } {} := by
    intro l mLo hasRem hShL hLM hLB hLR hmLo hLoLe hRemBound hKeep
    have hRemBound' : if !hasRem then a * 2 ^ 64 = mLo.toNat * 2 ^ bLo
        else a * 2 ^ 64 < (mLo.toNat + 1) * 2 ^ bLo := by
      cases hasRem <;> simpa using hRemBound
    have hSound := initBase_sound hmLo hbLoGe2 hLoLe hRemBound'
    set hi := initBaseHi mLo bLo hasRem
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hLR, Wasm.wp_eqz_cons]
    cases hasRem with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV, hLM]
      refine wp_set_pow hShL (by decide) fun l1 hSh1 h1 h1O => ?_
      have hL1B := (h1O pBaseLoB (by decide)).trans hLB
      simp only [Wasm.wp_localGet_cons, hGetV, hL1B]
      refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2 h2O => ?_
      rw [Wasm.wp_nil]
      have hHiEq : hi = (mLo, bLo) := rfl
      rw [hHiEq] at hSound
      exact hCont l2 mLo mLo bLo bLo hSh2
        ((h2O pBaseLoM (by decide)).trans ((h1O pBaseLoM (by decide)).trans hLM))
        ((h2O pBaseLoB (by decide)).trans hL1B)
        ((h2O pBaseHiM (by decide)).trans h1) h2
        hSound.1 hSound.2.1 hSound.2.2.1 hSound.2.2.2.1 (Nat.le_refl _) (by omega)
        hSound.2.2.2.2.1 hSound.2.2.2.2.2.1 hSound.2.2.2.2.2.2
        (fun k hk => by
          have hkNe1 : k ≠ pBaseHiB := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hkNe2 : k ≠ pBaseHiM := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (h2O k hkNe1).trans ((h1O k hkNe2).trans (hKeep k hk)))
    | true =>
      simp only [↓reduceIte, show (if (1 : UInt32) = 0 then (1 : UInt32) else 0) = 0 from rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        hGetV, hLM, Wasm.wp_constI64_cons, Wasm.wp_eqI64_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hMax : mLo = 0xffffffffffffffff
      · rw [ite_eq_left hMax, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_constI64_cons]
        refine wp_set_pow hShL (by decide) fun l1 hSh1 h1 h1O => ?_
        have hL1B := (h1O pBaseLoB (by decide)).trans hLB
        have hBAdd : UInt64.ofNat bLo + 1 = UInt64.ofNat (bLo + 1) := (UInt64.ofNat_add bLo 1).symm
        simp only [Wasm.wp_localGet_cons, hGetV, hL1B, Wasm.wp_constI64_cons, Wasm.wp_addI64_cons, hBAdd]
        refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2 h2O => ?_
        rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
        have hHiEq : hi = (0x8000000000000000, bLo + 1) := by
          simp [hi, initBaseHi, hMax]
        rw [hHiEq] at hSound
        exact hCont l2 mLo 0x8000000000000000 bLo (bLo + 1) hSh2
          ((h2O pBaseLoM (by decide)).trans ((h1O pBaseLoM (by decide)).trans hLM))
          ((h2O pBaseLoB (by decide)).trans hL1B)
          ((h2O pBaseHiM (by decide)).trans h1) h2
          hSound.1 hSound.2.1 hSound.2.2.1 hSound.2.2.2.1 (by omega) (by omega)
          hSound.2.2.2.2.1 hSound.2.2.2.2.2.1 hSound.2.2.2.2.2.2
          (fun k hk => by
            have hkNe1 : k ≠ pBaseHiB := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hkNe2 : k ≠ pBaseHiM := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact (h2O k hkNe1).trans ((h1O k hkNe2).trans (hKeep k hk)))
      · rw [ite_eq_right hMax, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          hGetV, hLM, Wasm.wp_constI64_cons, Wasm.wp_addI64_cons]
        refine wp_set_pow hShL (by decide) fun l1 hSh1 h1 h1O => ?_
        have hL1B := (h1O pBaseLoB (by decide)).trans hLB
        simp only [Wasm.wp_localGet_cons, hGetV, hL1B]
        refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2 h2O => ?_
        rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
        have hHiEq : hi = (mLo + 1, bLo) := by
          simp [hi, initBaseHi, beq_false_of_ne hMax]
        rw [hHiEq] at hSound
        exact hCont l2 mLo (mLo + 1) bLo bLo hSh2
          ((h2O pBaseLoM (by decide)).trans ((h1O pBaseLoM (by decide)).trans hLM))
          ((h2O pBaseLoB (by decide)).trans hL1B)
          ((h2O pBaseHiM (by decide)).trans h1) h2
          hSound.1 hSound.2.1 hSound.2.2.1 hSound.2.2.2.1 (Nat.le_refl _) (by omega)
          hSound.2.2.2.2.1 hSound.2.2.2.2.2.1 hSound.2.2.2.2.2.2
          (fun k hk => by
            have hkNe1 : k ≠ pBaseHiB := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hkNe2 : k ≠ pBaseHiM := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact (h2O k hkNe1).trans ((h1O k hkNe2).trans (hKeep k hk)))
  -- Step the prefix (`u0`, `baseLoB`, `aux2 := 0`)
  simp only [powInitBoundsProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    hGetV, hBase64, Wasm.wp_clzI64_cons, hClz]
  refine wp_set_pow hSh (by decide) fun l1 hSh1 h1 h1O => ?_
  have hL1Cnt := (h1O pLeftCnt (by decide)).trans hCnt
  simp only [Wasm.wp_localGet_cons, hGetV, hL1Cnt, Wasm.wp_extendUI32_cons, hCxExt,
    Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons, hShl6, h1, Wasm.wp_subI64_cons, hSubB]
  refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2 h2O => ?_
  simp only [Wasm.wp_const_cons]
  refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3 h3O => ?_
  have hL3Cnt := (h3O pLeftCnt (by decide)).trans ((h2O pLeftCnt (by decide)).trans hL1Cnt)
  have hL3Base := (h3O pBase64 (by decide)).trans ((h2O pBase64 (by decide)).trans ((h1O pBase64 (by decide)).trans hBase64))
  have hL3U0 := (h3O pU0 (by decide)).trans ((h2O pU0 (by decide)).trans h1)
  have hL3B := (h3O pBaseLoB (by decide)).trans h2
  have hL3Left := (h3O pLeft (by decide)).trans ((h2O pLeft (by decide)).trans ((h1O pLeft (by decide)).trans hLeft))
  have hL3Keep : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → l3.get k = loc.get k := by
    intro k hk
    have hNe3 : k ≠ pAux2 := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hNe2 : k ≠ pBaseLoB := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hNe1 : k ≠ pU0 := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (h3O k hNe3).trans ((h2O k hNe2).trans (h1O k hNe1))
  have hTopShl : (top <<< (UInt64.ofNat u0 % 64)).toNat = top.toNat * 2 ^ u0 := by
    have hU0Mod : (UInt64.ofNat u0 % (64 : UInt64)).toNat % 64 = u0 := by
      rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (by change u0 < 18446744073709551616; omega),
        show (64 : UInt64).toNat = 64 from rfl, Nat.mod_eq_of_lt hu0Lt, Nat.mod_eq_of_lt hu0Lt]
    rw [UInt64.toNat_shiftLeft, hU0Mod, Nat.shiftLeft_eq]
    have hTopLtPow : top.toNat < 2 ^ (top.toNat.log2 + 1) := Nat.lt_log2_self
    have hProdLt : top.toNat * 2 ^ u0 < 2 ^ 64 := by
      have h1 : top.toNat * 2 ^ u0 < 2 ^ (top.toNat.log2 + 1) * 2 ^ u0 :=
        Nat.mul_lt_mul_of_pos_right hTopLtPow (Nat.two_pow_pos u0)
      rw [← Nat.pow_add, show top.toNat.log2 + 1 + u0 = 64 by omega] at h1; exact h1
    exact Nat.mod_eq_of_lt hProdLt
  have hTopShlGe : 2 ^ 63 ≤ (top <<< (UInt64.ofNat u0 % 64)).toNat := by
    rw [hTopShl]
    have hLo : 2 ^ top.toNat.log2 ≤ top.toNat := Nat.log2_self_le (by
      apply Classical.byContradiction; intro h0
      apply hTopNe; apply UInt64.toNat_inj.mp; change top.toNat = 0; omega)
    have h1 := Nat.mul_le_mul_right (2 ^ u0) hLo
    rw [← Nat.pow_add, show top.toNat.log2 + u0 = 63 by omega] at h1; exact h1
  simp only [Wasm.wp_localGet_cons, hGetV, hL3Cnt, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hCx1 : cx = 1
  · rw [ite_eq_left (by rw [hCx1]; decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      hGetV, hL3Base, hL3U0, Wasm.wp_shlI64_cons]
    refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4 h4O => ?_
    rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hALt64 : a < UInt64.size := (naturalLimbs_length_eq_one_iff a).mp hCx1
    have hTopEqA : top.toNat = a := by
      have hT : top = UInt64.ofNat a := by
        simp only [top, hCx1, Nat.sub_self]; unfold naturalLimbAt naturalLimbs
        rw [dite_eq_left hALt64]; rfl
      rw [hT, UInt64.toNat_ofNat_of_lt' hALt64]
    have hExact : (top <<< (UInt64.ofNat u0 % 64)).toNat * 2 ^ bLo = a * 2 ^ 64 := by
      rw [hTopShl, hTopEqA, Nat.mul_assoc, ← Nat.pow_add]
      congr 1; congr 1; omega
    have hG := hFinish l4 (top <<< (UInt64.ofNat u0 % 64)) false hSh4 h4
      ((h4O pBaseLoB (by decide)).trans hL3B)
      ((h4O pAux2 (by decide)).trans h3)
      hTopShlGe (Nat.le_of_eq hExact) hExact.symm
      (fun k hk => (h4O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hL3Keep k hk))
    simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons] using hG
  · have hCx2 : 2 ≤ cx := by omega
    have hCxNe1 : UInt32.ofNat cx ≠ 1 := by
      intro hEq
      have h1 := congrArg UInt32.toNat hEq
      rw [UInt32.toNat_ofNat_of_lt' hCxLt32] at h1; exact hCx1 h1
    rw [ite_eq_right hCxNe1, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    -- Heap-backed multi-limb base `a` (`cx ≥ 2`)
    have hHeapL : ∃ hdr, NaturalValidatorAdmission t wL a hdr ∧ t.readLiveHeader wL = .ok hdr ∧
        hdr.allocationBytes.toNat = headerBytes + naturalLimbBytes * cx := by
      cases hRepL with
      | immediate hFits _ =>
        have : cx = 1 := (naturalLimbs_length_eq_one_iff a).mpr (by
          unfold maxImmediatePayload at hFits; change a < 18446744073709551616; omega)
        omega
      | heap hdr hAdm => exact ⟨hdr, hAdm, hAdm.headerRead, hAdm.allocationBytes⟩
    obtain ⟨hdrL, hAdmL, hReadL, hAllocL⟩ := hHeapL
    have hExtL := (MemoryState.PrefixExtension.readLiveHeader_facts t wL hdrL hReadL).2.2.2.2.2
    -- Helper: loading limb `i < cx` of `leftParam` at `powLimbAddr` returns `naturalLimbAt a i`
    have hLoadLimb : ∀ i < cx,
        let addr := UInt32.ofNat (8 * i) + (UInt32.ofNat headerBytes + UInt32.ofNat wL.value)
        ¬ (b.mem.pages * 65536 < addr.toNat + 8) ∧ b.mem.read64 addr = naturalLimbAt a i := by
      intro i hi
      have hAt : (naturalLimbs a)[i]? = some (naturalLimbAt a i) := by
        unfold naturalLimbAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hRd64 := hAdmL.limbAt i (naturalLimbAt a i) hAt
      have hEnd : wL.value + headerBytes + 8 * i + 8 ≤ t.memory.size := by
        have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
        rw [hB, hL] at hAllocL; rw [hB]; omega
      have hAddrLt32 : wL.value + headerBytes + 8 * i < UInt32.size := by
        have hSz := hMem.size_le; omega
      have hAddrEq : UInt32.ofNat (8 * i) + (UInt32.ofNat headerBytes + UInt32.ofNat wL.value) =
          UInt32.ofNat (wL.value + headerBytes + 8 * i) := by
        rw [UInt32.add_comm, UInt32.add_comm (UInt32.ofNat headerBytes),
          ← UInt32.ofNat_add, ← UInt32.ofNat_add]
      have hAddrNat : (UInt32.ofNat (8 * i) + (UInt32.ofNat headerBytes + UInt32.ofNat wL.value)).toNat =
          wL.value + headerBytes + 8 * i := by
        rw [hAddrEq, UInt32.toNat_ofNat_of_lt' hAddrLt32]
      refine ⟨?_, ?_⟩
      · rw [hAddrNat, ← show wasmPageBytes = 65536 from rfl, ← hMem.size_eq]; omega
      · have hRdB := hMem.readUInt64_eq_read64 (address := wL.value + headerBytes + naturalLimbBytes * i)
          (by unfold naturalLimbBytes; omega)
        rw [hRd64] at hRdB
        have hAM : UInt32.ofNat (8 * i) + (UInt32.ofNat headerBytes + UInt32.ofNat wL.value) =
            UInt32.ofNat (wL.value + headerBytes + naturalLimbBytes * i) := by rw [hAddrEq]; rfl
        rw [hAM]; exact (Except.ok.inj hRdB).symm
    have hShl3 : ∀ i < cx, UInt32.ofNat i <<< (3 % 32 : UInt32) = UInt32.ofNat (8 * i) := by
      intro i hi
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
        UInt32.toNat_ofNat_of_lt' (by change 8 * i < 4294967296; omega)]
      change (i <<< 3) % 4294967296 = 8 * i; rw [Nat.shiftLeft_eq]; omega
    have hSub2 : UInt32.ofNat cx - 2 = UInt32.ofNat (cx - 2) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hCxLt32]; exact hCx2),
        UInt32.toNat_ofNat_of_lt' hCxLt32, UInt32.toNat_ofNat_of_lt' (by change _ < 4294967296; omega)]
      rfl
    set v0 := naturalLimbAt a (cx - 2)
    obtain ⟨hSplitA, hTailLt, hTailZeroIff⟩ := natural_top_two_limbs hCx2
    set tailVal := naturalLimbsValue ((naturalLimbs a).take (cx - 2))
    simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
      Wasm.wp_localGet_cons, hGetV, hL3Cnt, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSub2]
    refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4 h4O => ?_
    have hL4Left := (h4O pLeft (by decide)).trans hL3Left
    have hL4U0 := (h4O pU0 (by decide)).trans hL3U0
    have hL4Base := (h4O pBase64 (by decide)).trans hL3Base
    have hL4B := (h4O pBaseLoB (by decide)).trans hL3B
    have hL4Aux2 := (h4O pAux2 (by decide)).trans h3
    obtain ⟨hInV0, hRdV0⟩ := hLoadLimb (cx - 2) (by omega)
    simp only [powLimbAddrProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      hGetV, hL4Left, h4, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_shl_cons,
      hShl3 (cx - 2) (by omega), Wasm.wp_load64_cons, UInt32.add_zero, UInt32.toNat_zero,
      Nat.add_zero, ite_eq_right hInV0, hRdV0]
    refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5 h5O => ?_
    -- Compute `mLo` and `rem0` (whether truncated bits of `v0` are nonzero)
    let mLo : UInt64 := if u0 = 0 then top else (top <<< (UInt64.ofNat u0 % 64)) ||| (v0 >>> (UInt64.ofNat (64 - u0) % 64))
    let rem0 : Bool := if u0 = 0 then decide (v0 ≠ 0) else decide (v0 <<< (UInt64.ofNat u0 % 64) ≠ 0)
    -- Pure math for `(mLo, rem0)` vs `a`!
    have hMLoFacts : 2 ^ 63 ≤ mLo.toNat ∧
        (v0.toNat + 2 ^ 64 * top.toNat) * 2 ^ u0 =
          mLo.toNat * 2 ^ 64 + ((v0.toNat * 2 ^ u0) % 2 ^ 64) ∧
        (rem0 = true ↔ (v0.toNat * 2 ^ u0) % 2 ^ 64 ≠ 0) := by
      by_cases hu0 : u0 = 0
      · simp only [mLo, rem0, hu0, ↓reduceIte, Nat.pow_zero, Nat.mul_one, decide_eq_true_eq]
        have hTopGe63 : 2 ^ 63 ≤ top.toNat := by
          have := Nat.log2_self_le (n := top.toNat) (by
            apply Classical.byContradiction; intro h0
            apply hTopNe; apply UInt64.toNat_inj.mp; change top.toNat = 0; omega)
          have hL63 : top.toNat.log2 = 63 := by omega
          rwa [hL63] at this
        have hV0Mod : v0.toNat % 2 ^ 64 = v0.toNat := Nat.mod_eq_of_lt v0.toNat_lt
        refine ⟨hTopGe63, by rw [hV0Mod]; ring, ?_⟩
        rw [hV0Mod]
        constructor
        · intro hNe hZ; apply hNe; apply UInt64.toNat_inj.mp; simpa using hZ
        · intro hNe hZ; rw [hZ] at hNe; exact hNe rfl
      · simp only [mLo, rem0, hu0, ↓reduceIte, decide_eq_true_eq]
        have hU0Pos : 1 ≤ u0 := by omega
        have h64SubLt : 64 - u0 < 64 := by omega
        have hMod64Sub : (UInt64.ofNat (64 - u0) % (64 : UInt64)).toNat % 64 = 64 - u0 := by
          rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (by change _ < 18446744073709551616; omega),
            show (64 : UInt64).toNat = 64 from rfl, Nat.mod_eq_of_lt h64SubLt, Nat.mod_eq_of_lt h64SubLt]
        have hModU0 : (UInt64.ofNat u0 % (64 : UInt64)).toNat % 64 = u0 := by
          rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (by change _ < 18446744073709551616; omega),
            show (64 : UInt64).toNat = 64 from rfl, Nat.mod_eq_of_lt hu0Lt, Nat.mod_eq_of_lt hu0Lt]
        have hV0Shr : (v0 >>> (UInt64.ofNat (64 - u0) % 64)).toNat = v0.toNat / 2 ^ (64 - u0) := by
          rw [UInt64.toNat_shiftRight, hMod64Sub, Nat.shiftRight_eq_div_pow]
        have hV0ShrLt : (v0 >>> (UInt64.ofNat (64 - u0) % 64)).toNat < 2 ^ u0 := by
          rw [hV0Shr]
          have hPow : 2 ^ 64 = 2 ^ u0 * 2 ^ (64 - u0) := by rw [← Nat.pow_add]; congr 1; omega
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (64 - u0))).mpr (by rw [← hPow]; exact v0.toNat_lt)
        have hOrAdd : ((top <<< (UInt64.ofNat u0 % 64)) ||| (v0 >>> (UInt64.ofNat (64 - u0) % 64))).toNat =
            top.toNat * 2 ^ u0 + v0.toNat / 2 ^ (64 - u0) := by
          rw [UInt64.toNat_or, hTopShl, Nat.or_comm]
          have hEq : ((v0 >>> (UInt64.ofNat (64 - u0) % 64)).toNat ||| top.toNat * 2 ^ u0) =
              (v0 >>> (UInt64.ofNat (64 - u0) % 64)).toNat + top.toNat * 2 ^ u0 := by
            apply Nat.eq_of_testBit_eq
            intro i
            rw [Nat.testBit_or, Nat.mul_comm top.toNat (2 ^ u0), Nat.testBit_two_pow_mul,
              Nat.add_comm (v0 >>> (UInt64.ofNat (64 - u0) % 64)).toNat (2 ^ u0 * top.toNat),
              Nat.testBit_two_pow_mul_add _ hV0ShrLt]
            by_cases hi : u0 ≤ i
            · have hB : (v0 >>> (UInt64.ofNat (64 - u0) % 64)).toNat.testBit i = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hV0ShrLt (Nat.pow_le_pow_right (by omega) hi))
              rw [hB, ite_eq_right (Nat.not_lt.mpr hi)]
              simp [hi]
            · simp [hi]
          rw [hEq, hV0Shr, Nat.add_comm]
        have hDivMod : v0.toNat * 2 ^ u0 = (v0.toNat / 2 ^ (64 - u0)) * 2 ^ 64 + (v0.toNat * 2 ^ u0) % 2 ^ 64 := by
          have hPow : 2 ^ 64 = 2 ^ (64 - u0) * 2 ^ u0 := by rw [← Nat.pow_add]; congr 1; omega
          have hDivEq : (v0.toNat * 2 ^ u0) / 2 ^ 64 = v0.toNat / 2 ^ (64 - u0) := by
            rw [hPow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos u0)]
          have hDM := Nat.div_add_mod (v0.toNat * 2 ^ u0) (2 ^ 64)
          rw [hDivEq, Nat.mul_comm (2 ^ 64)] at hDM; exact hDM.symm
        have hV0Shl : (v0 <<< (UInt64.ofNat u0 % 64)).toNat = (v0.toNat * 2 ^ u0) % 2 ^ 64 := by
          rw [UInt64.toNat_shiftLeft, hModU0, Nat.shiftLeft_eq]
        refine ⟨by rw [hOrAdd]; rw [hTopShl] at hTopShlGe; omega, ?_, ?_⟩
        · rw [hOrAdd, Nat.add_mul, Nat.add_mul, Nat.add_assoc, ← hDivMod]
          have h1 : 2 ^ 64 * top.toNat * 2 ^ u0 = top.toNat * 2 ^ u0 * 2 ^ 64 := by ac_rfl
          omega
        · constructor
          · intro hNe hZ; apply hNe; apply UInt64.toNat_inj.mp; rw [hV0Shl, hZ]; rfl
          · intro hNe hZ; apply hNe; rw [← hV0Shl, hZ]; rfl
    -- Combine `(rem0, tailVal)` into final `hasRem` bounds once for all 4 branches!
    let hasRem : Bool := rem0 || decide (tailVal ≠ 0)
    -- Step the `tailLoop` scanning limbs `0 .. cx - 3`
    have hAfterV0 : ∀ (Q_tail : Wasm.Assertion Unit) (l6 : Wasm.Locals), PowShape l6 →
        l6.get pBaseLoM = some (.i64 mLo) →
        l6.get pBaseLoB = some (.i64 (UInt64.ofNat bLo)) →
        l6.get pPartIdx = some (.i32 (UInt32.ofNat (cx - 2))) →
        l6.get pAux2 = some (.i32 (if rem0 then 1 else 0)) →
        (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → l6.get k = loc.get k) →
        (∀ s', PowShape s' →
          s'.get pBaseLoM = some (.i64 mLo) →
          s'.get pBaseLoB = some (.i64 (UInt64.ofNat bLo)) →
          s'.get pAux2 = some (.i32 (if hasRem then 1 else 0)) →
          (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → s'.get k = loc.get k) →
          Q_tail (.Fallthrough b { s' with values := [] })) →
        Wasm.wp n [.localSet pAux,
          .loop 0 0 [
            .localGet pAux, .localGet pPartIdx, .ltU,
            .iff 0 0 [
              .localGet pAux2, .eqz,
              .iff 0 0 [
                .localGet pLeft, .const (UInt32.ofNat headerBytes), .add,
                .localGet pAux, .const 3, .shl, .add,
                .load64 0, .constI64 0, .neI64,
                .iff 0 0 [.const 1, .localSet pAux2] [],
                .localGet pAux, .const 1, .add, .localSet pAux,
                .br 2] []] []]] Q_tail b { l6 with values := [.i32 0] } {} := by
      intro Q_tail l6 hSh6 h6M h6B h6PI h6A2 h6Keep hQTail
      refine wp_set_pow hSh6 (by decide) fun l7 hSh7 h7 h7O => ?_
      let Inv : Wasm.AssertionF Unit := fun st s =>
        st = b ∧ s.values = [] ∧ PowShape s ∧
        s.get pBaseLoM = some (.i64 mLo) ∧
        s.get pBaseLoB = some (.i64 (UInt64.ofNat bLo)) ∧
        s.get pPartIdx = some (.i32 (UInt32.ofNat (cx - 2))) ∧
        (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → s.get k = loc.get k) ∧
        ∃ i : Nat, i ≤ cx - 2 ∧ s.get pAux = some (.i32 (UInt32.ofNat i)) ∧
          ∃ fl : Bool, s.get pAux2 = some (.i32 (if fl then 1 else 0)) ∧
            (fl = true → hasRem = true) ∧
            (fl = false → rem0 = false ∧ ∀ j < i, naturalLimbAt a j = 0)
      let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
        match s.get pAux with
        | some (.i32 i) => (cx - 2) - i.toNat
        | _ => 0
      have hInv0 : Inv b { l7 with values := [] } :=
        ⟨rfl, rfl, hSh7,
          (h7O pBaseLoM (by decide)).trans h6M,
          (h7O pBaseLoB (by decide)).trans h6B,
          (h7O pPartIdx (by decide)).trans h6PI,
          fun k hk => (h7O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (h6Keep k hk),
          0, Nat.zero_le _, h7, rem0, (h7O pAux2 (by decide)).trans h6A2,
          fun h => by simp [hasRem, h],
          fun h => ⟨h, fun _ hj => by omega⟩⟩
      refine Wasm.wp_loop_cons Inv μ hInv0 ?_
      rintro st s ⟨hStEq, hVals, hShS, hSM, hSB, hSPI, hSKeep, i, hiLe, hSI, fl, hSF, hFlT, hFlF⟩
      subst st
      have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
      rw [hSVal]
      have hILt32 : i < UInt32.size := by change i < 4294967296; omega
      have hCx2Lt32 : cx - 2 < UInt32.size := by change _ < 4294967296; omega
      simp only [Wasm.wp_localGet_cons, hGetV, hSI, hSPI, Wasm.wp_ltU_cons]
      by_cases hiLt : i < cx - 2
      · have hLtU : UInt32.ofNat i < UInt32.ofNat (cx - 2) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt32,
            UInt32.toNat_ofNat_of_lt' hCx2Lt32]; exact hiLt
        rw [ite_eq_left hLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          hGetV, hSF, Wasm.wp_eqz_cons]
        cases fl with
        | true =>
          simp only [↓reduceIte, show (if (1 : UInt32) = 0 then (1 : UInt32) else 0) = 0 from rfl]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
          have hHRTrue : hasRem = true := hFlT rfl
          exact hQTail s hShS hSM hSB (by rw [hHRTrue]; exact hSF) hSKeep
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          have hSLeft : s.get pLeft = some (.i32 (UInt32.ofNat wL.value)) :=
            (hSKeep pLeft (by simp)).trans hLeft
          obtain ⟨hInI, hRdI⟩ := hLoadLimb i (by omega)
          obtain ⟨hR0F, hPrevZ⟩ := hFlF rfl
          simp only [powLimbAddrProg, List.take_zero, List.drop_zero, List.nil_append,
            List.cons_append, Wasm.wp_localGet_cons, hGetV, hSLeft, hSI, Wasm.wp_const_cons,
            Wasm.wp_add_cons, Wasm.wp_shl_cons, hShl3 i (by omega), Wasm.wp_load64_cons,
            UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hInI, hRdI,
            Wasm.wp_constI64_cons, Wasm.wp_neI64_cons]
          have hAdd1 : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
            rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
          apply Wasm.wp_iff_cons rfl
          by_cases hLimbNe : naturalLimbAt a i ≠ 0
          · rw [ite_eq_left hLimbNe, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
            simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
            refine wp_set_pow hShS (by decide) fun s1 hSh1 h1 h1O => ?_
            rw [Wasm.wp_nil]
            have hS1I := (h1O pAux (by decide)).trans hSI
            simp only [Wasm.wp_localGet_cons, hGetV, hS1I, Wasm.wp_const_cons, Wasm.wp_add_cons, hAdd1]
            refine wp_set_pow hSh1 (by decide) fun s2 hSh2 h2 h2O => ?_
            simp only [Wasm.wp_br_cons, List.take_zero, List.drop_zero, List.nil_append]
            have hTailNe : tailVal ≠ 0 := fun hZ => hLimbNe ((hTailZeroIff.mp hZ) i hiLt)
            refine ⟨⟨rfl, rfl, hSh2,
              (h2O pBaseLoM (by decide)).trans ((h1O pBaseLoM (by decide)).trans hSM),
              (h2O pBaseLoB (by decide)).trans ((h1O pBaseLoB (by decide)).trans hSB),
              (h2O pPartIdx (by decide)).trans ((h1O pPartIdx (by decide)).trans hSPI),
              fun k hk => (h2O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                ((h1O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hSKeep k hk)),
              i + 1, by omega, h2, true, (h2O pAux2 (by decide)).trans h1,
              fun _ => by simp [hasRem, hTailNe], fun h => by cases h⟩, ?_⟩
            simp only [μ, hGetV, hSI, h2, UInt32.toNat_ofNat_of_lt' hILt32,
              UInt32.toNat_ofNat_of_lt' (by change i + 1 < 4294967296; omega)]; omega
          · rw [ite_eq_right hLimbNe, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
            simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
              hGetV, hSI, Wasm.wp_const_cons, Wasm.wp_add_cons, hAdd1]
            refine wp_set_pow hShS (by decide) fun s2 hSh2 h2 h2O => ?_
            simp only [Wasm.wp_br_cons, List.take_zero, List.drop_zero, List.nil_append]
            have hLimbEq0 : naturalLimbAt a i = 0 := Classical.not_not.mp hLimbNe
            refine ⟨⟨rfl, rfl, hSh2,
              (h2O pBaseLoM (by decide)).trans hSM,
              (h2O pBaseLoB (by decide)).trans hSB,
              (h2O pPartIdx (by decide)).trans hSPI,
              fun k hk => (h2O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hSKeep k hk),
              i + 1, by omega, h2, false, (h2O pAux2 (by decide)).trans hSF,
              (fun h => by cases h),
              (fun _ => ⟨hR0F, fun j hj => by
                by_cases hjEq : j = i
                · subst hjEq; exact hLimbEq0
                · exact hPrevZ j (by omega)⟩)⟩, ?_⟩
            simp only [μ, hGetV, hSI, h2, UInt32.toNat_ofNat_of_lt' hILt32,
              UInt32.toNat_ofNat_of_lt' (by change i + 1 < 4294967296; omega)]; omega
      · have hNotLtU : ¬ (UInt32.ofNat i < UInt32.ofNat (cx - 2)) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt32,
            UInt32.toNat_ofNat_of_lt' hCx2Lt32]; omega
        rw [ite_eq_right hNotLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
        have hFlEqHR : fl = hasRem := by
          cases fl with
          | true => exact (hFlT rfl).symm
          | false =>
            obtain ⟨hR0F, hAllZ⟩ := hFlF rfl
            have hT0 : tailVal = 0 := hTailZeroIff.mpr fun j hj => hAllZ j (by omega)
            simp [hasRem, hR0F, hT0]
        exact hQTail s hShS hSM hSB (hFlEqHR ▸ hSF) hSKeep
    have hFinalBounds : mLo.toNat * 2 ^ bLo ≤ a * 2 ^ 64 ∧
        (if hasRem then a * 2 ^ 64 < (mLo.toNat + 1) * 2 ^ bLo
         else a * 2 ^ 64 = mLo.toNat * 2 ^ bLo) := by
      obtain ⟨_, hSplitM, hRem0Iff⟩ := hMLoFacts
      have hScale : a * 2 ^ 64 * 2 ^ u0 =
          mLo.toNat * 2 ^ bLo * 2 ^ u0 +
            (tailVal * 2 ^ (64 + u0) + ((v0.toNat * 2 ^ u0) % 2 ^ 64) * 2 ^ (64 * (cx - 2)) * 2 ^ 64) := by
        have h1 : a * 2 ^ u0 = tailVal * 2 ^ u0 + (v0.toNat + 2 ^ 64 * top.toNat) * 2 ^ u0 * 2 ^ (64 * (cx - 2)) := by
          rw [hSplitA, Nat.add_mul]; congr 1; ring
        have h2 : a * 2 ^ 64 * 2 ^ u0 = (a * 2 ^ u0) * 2 ^ 64 := by ring
        rw [h2, h1, hSplitM, Nat.add_mul, Nat.add_mul, Nat.add_mul]
        have hP1 : 2 ^ 64 * 2 ^ (64 * (cx - 2)) * 2 ^ 64 = 2 ^ bLo * 2 ^ u0 := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hP2 : tailVal * 2 ^ u0 * 2 ^ 64 = tailVal * 2 ^ (64 + u0) := by
          rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm u0 64]
        have hT1 : mLo.toNat * 2 ^ 64 * 2 ^ (64 * (cx - 2)) * 2 ^ 64 = mLo.toNat * 2 ^ bLo * 2 ^ u0 := by
          rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (2 ^ 64), hP1, ← Nat.mul_assoc]
        rw [hT1, hP2]; omega
      have hRemLt : tailVal * 2 ^ (64 + u0) + ((v0.toNat * 2 ^ u0) % 2 ^ 64) * 2 ^ (64 * (cx - 2)) * 2 ^ 64 <
          2 ^ bLo * 2 ^ u0 := by
        have hR1 : tailVal * 2 ^ (64 + u0) < 2 ^ (64 * (cx - 2)) * 2 ^ (64 + u0) :=
          Nat.mul_lt_mul_of_pos_right hTailLt (Nat.two_pow_pos _)
        have hModLe : (v0.toNat * 2 ^ u0) % 2 ^ 64 ≤ 2 ^ 64 - 2 ^ u0 := by
          have hDvd : 2 ^ u0 ∣ (v0.toNat * 2 ^ u0) % 2 ^ 64 := by
            have hP : 2 ^ 64 = 2 ^ (64 - u0) * 2 ^ u0 := by rw [← Nat.pow_add]; congr 1; omega
            rw [hP]
            exact (Nat.dvd_mod_iff (Nat.dvd_mul_left (2 ^ u0) _)).mpr (Nat.dvd_mul_left (2 ^ u0) _)
          obtain ⟨q, hq⟩ := hDvd
          have hLt := Nat.mod_lt (v0.toNat * 2 ^ u0) (Nat.two_pow_pos 64)
          rw [hq] at hLt
          have hP : 2 ^ 64 = 2 ^ u0 * 2 ^ (64 - u0) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hP] at hLt
          have hQLt : q < 2 ^ (64 - u0) := Nat.lt_of_mul_lt_mul_left hLt
          have hQLe : q + 1 ≤ 2 ^ (64 - u0) := hQLt
          have hM := Nat.mul_le_mul_left (2 ^ u0) hQLe
          rw [Nat.mul_add, Nat.mul_one, ← hP] at hM; omega
        have hR2 : ((v0.toNat * 2 ^ u0) % 2 ^ 64) * 2 ^ (64 * (cx - 2)) * 2 ^ 64 ≤
            (2 ^ 64 - 2 ^ u0) * 2 ^ (64 * (cx - 2)) * 2 ^ 64 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hModLe)
        have hSumEq : 2 ^ (64 * (cx - 2)) * 2 ^ (64 + u0) +
            (2 ^ 64 - 2 ^ u0) * 2 ^ (64 * (cx - 2)) * 2 ^ 64 = 2 ^ bLo * 2 ^ u0 := by
          have hA : 2 ^ (64 * (cx - 2)) * 2 ^ (64 + u0) =
              2 ^ u0 * 2 ^ (64 * (cx - 2)) * 2 ^ 64 := by
            rw [Nat.pow_add]; ring
          have hB : 2 ^ u0 * 2 ^ (64 * (cx - 2)) * 2 ^ 64 +
              (2 ^ 64 - 2 ^ u0) * 2 ^ (64 * (cx - 2)) * 2 ^ 64 =
              2 ^ 64 * 2 ^ (64 * (cx - 2)) * 2 ^ 64 := by
            rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (by omega))]
          have hC : 2 ^ 64 * 2 ^ (64 * (cx - 2)) * 2 ^ 64 = 2 ^ bLo * 2 ^ u0 := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
          rw [hA, hB, hC]
        omega
      refine ⟨Nat.le_of_mul_le_mul_right (by omega) (Nat.two_pow_pos u0), ?_⟩
      cases hHR : hasRem with
      | true =>
        simp only [↓reduceIte]
        have hLt : a * 2 ^ 64 * 2 ^ u0 < (mLo.toNat + 1) * 2 ^ bLo * 2 ^ u0 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
        exact Nat.lt_of_mul_lt_mul_right hLt
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hR0F : rem0 = false := by
          cases hr : rem0 with
          | false => rfl
          | true => simp [hasRem, hr] at hHR
        have hTF : tailVal = 0 := by
          have hD : decide (tailVal ≠ 0) = false := by
            cases hd : decide (tailVal ≠ 0) with
            | false => rfl
            | true => simp [hasRem, hR0F, hd] at hHR
          exact Classical.byContradiction fun hNe => by simp [hNe] at hD
        have hMod0 : (v0.toNat * 2 ^ u0) % 2 ^ 64 = 0 :=
          Classical.byContradiction fun hNe => by
            have := hRem0Iff.mpr hNe; rw [hR0F] at this; cases this
        rw [hTF, hMod0] at hScale; simp only [Nat.zero_mul, Nat.add_zero] at hScale
        exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos u0) hScale
    -- Now step the `u0 == 0` branch computing `(baseLoM, aux2)` and invoke `hAfterV0`
    have hL5U0 := (h5O pU0 (by decide)).trans hL4U0
    have hL5Base := (h5O pBase64 (by decide)).trans hL4Base
    have hL5B := (h5O pBaseLoB (by decide)).trans hL4B
    have hL5PI := (h5O pPartIdx (by decide)).trans h4
    have hL5A2 := (h5O pAux2 (by decide)).trans hL4Aux2
    have hL5Keep : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → l5.get k = loc.get k :=
      fun k hk => (h5O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((h4O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hL3Keep k hk))
    simp only [Wasm.wp_localGet_cons, hGetV, hL5U0, Wasm.wp_eqzI64_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hu0 : u0 = 0
    · rw [ite_eq_left (by simp [hu0] : UInt64.ofNat u0 = 0), ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV, hL5Base]
      refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6 h6O => ?_
      have hL6V0 := (h6O pV0 (by decide)).trans h5
      have hL6B := (h6O pBaseLoB (by decide)).trans hL5B
      have hL6PI := (h6O pPartIdx (by decide)).trans hL5PI
      have hL6A2 := (h6O pAux2 (by decide)).trans hL5A2
      have hL6Keep : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → l6.get k = loc.get k :=
        fun k hk => (h6O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hL5Keep k hk)
      simp only [Wasm.wp_localGet_cons, hGetV, hL6V0, Wasm.wp_constI64_cons, Wasm.wp_neI64_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hv0 : v0 ≠ 0
      · rw [ite_eq_left hv0, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
        refine wp_set_pow hSh6 (by decide) fun l7 hSh7 h7 h7O => ?_
        rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
        exact hAfterV0 _ l7 hSh7
          (by dsimp only [mLo]; rw [ite_eq_left hu0]; exact (h7O pBaseLoM (by decide)).trans h6)
          ((h7O pBaseLoB (by decide)).trans hL6B)
          ((h7O pPartIdx (by decide)).trans hL6PI)
          (by dsimp only [rem0]; simp only [hu0, ↓reduceIte, decide_eq_true hv0]; exact h7)
          (fun k hk => (h7O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hL6Keep k hk))
          (fun s' hSh' hM' hB' hA2' hK' => by
            simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons] using
              hFinish s' mLo hasRem hSh' hM' hB' hA2' hMLoFacts.1 hFinalBounds.1 hFinalBounds.2 hK')
      · rw [ite_eq_right hv0, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil, Wasm.wp_const_cons]
        exact hAfterV0 _ l6 hSh6
          (by dsimp only [mLo]; rw [ite_eq_left hu0]; exact h6)
          hL6B hL6PI
          (by dsimp only [rem0]; simp only [hu0, ↓reduceIte, decide_eq_false hv0]; exact hL6A2) hL6Keep
          (fun s' hSh' hM' hB' hA2' hK' => by
            simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons] using
              hFinish s' mLo hasRem hSh' hM' hB' hA2' hMLoFacts.1 hFinalBounds.1 hFinalBounds.2 hK')
    · have hu0Ne : UInt64.ofNat u0 ≠ 0 := by
        intro hZ
        have := congrArg UInt64.toNat hZ
        rw [UInt64.toNat_ofNat_of_lt' (by change u0 < 18446744073709551616; omega), UInt64.toNat_zero] at this
        exact hu0 this
      have hSub64 : (64 : UInt64) - UInt64.ofNat u0 = UInt64.ofNat (64 - u0) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (by
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by change u0 < 18446744073709551616; omega)]
          change u0 ≤ 64; omega),
          UInt64.toNat_ofNat_of_lt' (by change u0 < 18446744073709551616; omega),
          UInt64.toNat_ofNat_of_lt' (by change 64 - u0 < 18446744073709551616; omega)]
        rfl
      rw [ite_eq_right hu0Ne, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        hGetV, hL5Base, hL5U0, h5, Wasm.wp_shlI64_cons, Wasm.wp_constI64_cons,
        Wasm.wp_subI64_cons, hSub64, Wasm.wp_shrUI64_cons, Wasm.wp_orI64_cons]
      refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6 h6O => ?_
      have hL6V0 := (h6O pV0 (by decide)).trans h5
      have hL6U0 := (h6O pU0 (by decide)).trans hL5U0
      have hL6B := (h6O pBaseLoB (by decide)).trans hL5B
      have hL6PI := (h6O pPartIdx (by decide)).trans hL5PI
      have hL6A2 := (h6O pAux2 (by decide)).trans hL5A2
      have hL6Keep : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → l6.get k = loc.get k :=
        fun k hk => (h6O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hL5Keep k hk)
      simp only [Wasm.wp_localGet_cons, hGetV, hL6V0, hL6U0, Wasm.wp_shlI64_cons,
        Wasm.wp_constI64_cons, Wasm.wp_neI64_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hv0Shl : v0 <<< (UInt64.ofNat u0 % 64) ≠ 0
      · rw [ite_eq_left hv0Shl, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
        refine wp_set_pow hSh6 (by decide) fun l7 hSh7 h7 h7O => ?_
        rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
        exact hAfterV0 _ l7 hSh7
          (by dsimp only [mLo]; rw [ite_eq_right hu0]; exact (h7O pBaseLoM (by decide)).trans h6)
          ((h7O pBaseLoB (by decide)).trans hL6B)
          ((h7O pPartIdx (by decide)).trans hL6PI)
          (by dsimp only [rem0]; simp only [hu0, ↓reduceIte, decide_eq_true hv0Shl]; exact h7)
          (fun k hk => (h7O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hL6Keep k hk))
          (fun s' hSh' hM' hB' hA2' hK' => by
            simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons] using
              hFinish s' mLo hasRem hSh' hM' hB' hA2' hMLoFacts.1 hFinalBounds.1 hFinalBounds.2 hK')
      · rw [ite_eq_right hv0Shl, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil, Wasm.wp_const_cons]
        exact hAfterV0 _ l6 hSh6
          (by dsimp only [mLo]; rw [ite_eq_right hu0]; exact h6)
          hL6B hL6PI
          (by dsimp only [rem0]; simp only [hu0, ↓reduceIte, decide_eq_false hv0Shl]; exact hL6A2) hL6Keep
          (fun s' hSh' hM' hB' hA2' hK' => by
            simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons] using
              hFinish s' mLo hasRem hSh' hM' hB' hA2' hMLoFacts.1 hFinalBounds.1 hFinalBounds.2 hK')

/-- Helper: from `RatioBound u (mLo * 2^bLo) (mHi * 2^bHi)` with `u < errScale / 2` and
`2^63 ≤ mLo, mHi < 2^64`, we have `bHi ≤ bLo + 2` (so `bHi` never overflows 64 bits when
`bLo ≤ 2^35`). -/
private theorem bitlen_hi_le_lo_add_two {u mLo bLo mHi bHi : Nat}
    (hmLo : 2 ^ 63 ≤ mLo) (hmLoLt : mLo < 2 ^ 64) (hmHi : 2 ^ 63 ≤ mHi)
    (hRatio : RatioBound u (mLo * 2 ^ bLo) (mHi * 2 ^ bHi))
    (hu : 3 * u ≤ errScale) :
    bHi ≤ bLo + 2 := by
  apply Classical.byContradiction; intro hGt
  have hGe3 : bLo + 3 ≤ bHi := by omega
  have h1 : 2 ^ 63 * 2 ^ (bLo + 3) * (errScale - u) ≤ mHi * 2 ^ bHi * (errScale - u) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hmHi (Nat.pow_le_pow_right (by decide) hGe3))
  have h2 : mLo * 2 ^ bLo * (errScale + u) < 2 ^ 64 * 2 ^ bLo * (errScale + u) :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hmLoLt (Nat.two_pow_pos bLo))
      (by unfold errScale; omega)
  have hL : 2 ^ 63 * 2 ^ (bLo + 3) * (errScale - u) = 2 ^ 64 * 2 ^ bLo * (4 * (errScale - u)) := by
    have hP : 2 ^ 63 * 2 ^ (bLo + 3) = 2 ^ 64 * 2 ^ bLo * 4 := by
      rw [Nat.pow_add, show 2 ^ 3 = 2 * 4 by decide, show 2 ^ 64 = 2 ^ 63 * 2 by decide]
      ring
    rw [hP]; ring
  have hCmp : errScale + u ≤ 4 * (errScale - u) := by omega
  have h3 : 2 ^ 64 * 2 ^ bLo * (errScale + u) ≤ 2 ^ 63 * 2 ^ (bLo + 3) * (errScale - u) := by
    rw [hL]; exact Nat.mul_le_mul_left _ hCmp
  have h4 := hRatio.2
  omega

/-- Execution of `powComputeLimbBoundsProg`: computes tight limb bounds
`L_lo ≤ (naturalLimbs (a ^ e)).length ≤ L_hi ≤ L_lo + 1` in registers (zero memory writes),
either trapping via `oomIdx` with `536870907 ≤ (naturalLimbs (a ^ e)).length` or continuing
with `pLoLimbs = L_lo`, `pHiLimbs = L_hi`, `L_lo < 536870907`, `L_hi ≤ 536870907`. -/
theorem wp_powComputeLimbBounds {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {t : MemoryState} {b : Store Unit} {loc : Wasm.Locals} {wL : Word32} {a e oomIdx : Nat}
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL a)
    (ha : 2 ≤ a) (heLo : 2 ≤ e) (heHi : e < 34359738368)
    (hSh : PowShape loc)
    (hLeft : loc.get pLeft = some (.i32 (UInt32.ofNat wL.value)))
    (hCnt : loc.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs a).length)))
    (hBase64 : loc.get pBase64 = some (.i64 (naturalLimbAt a ((naturalLimbs a).length - 1))))
    (hExp64 : loc.get pExp64 = some (.i64 (UInt64.ofNat e)))
    (hOom : ∀ (Q' : Wasm.Assertion Unit) (l' : Wasm.Locals),
      (∀ st msg, Q (.Trap st msg) → Q' (.Trap st msg)) →
      536870907 ≤ (naturalLimbs (a ^ e)).length →
      Wasm.wp n [.call oomIdx] Q' b { l' with values := [] } {})
    (hCont : ∀ (loc' : Wasm.Locals) (Llo Lhi : Nat),
      PowShape loc' →
      loc'.get pLoLimbs = some (.i32 (UInt32.ofNat Llo)) →
      loc'.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)) →
      1 ≤ Llo →
      Llo ≤ (naturalLimbs (a ^ e)).length →
      (naturalLimbs (a ^ e)).length ≤ Lhi →
      Lhi ≤ Llo + 1 →
      Llo < 536870907 → Lhi ≤ 536870907 →
      (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] →
        loc'.get k = loc.get k) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (powComputeLimbBoundsProg oomIdx ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  unfold powComputeLimbBoundsProg
  rw [List.append_assoc]
  refine wp_powInitBounds hMem hRepL ha hSh hLeft hCnt hBase64 fun l0 mBaseLo mBaseHi bBaseLo bBaseHi
      hSh0 h0BLM h0BLB h0BHM h0BHB hmBLo hmBHi hbBLo hbBHi hBLe hBHiBound hLo0 hHi0 hRat0 h0Keep => ?_
  have hCxLt : (naturalLimbs a).length < 536870908 := naturalRep_limbCount_lt_max hMem hRepL
  have hE64Lt : e < UInt64.size := by change e < 18446744073709551616; omega
  have hENe0 : UInt64.ofNat e ≠ 0 := by
    intro hZ
    have := congrArg UInt64.toNat hZ
    rw [UInt64.toNat_ofNat_of_lt' hE64Lt, UInt64.toNat_zero] at this; omega
  have hClzE : Wasm.clz64 64 (UInt64.ofNat e) = 63 - e.log2 := by
    rw [clz64_eq_sub_log2 hENe0, UInt64.toNat_ofNat_of_lt' hE64Lt]
  have hLogELt : e.log2 < 35 := (Nat.log2_lt (by omega)).mpr (by change e < 34359738368; exact heHi)
  have hLogEPos : 1 ≤ e.log2 := (Nat.le_log2 (by omega)).mpr (by change 2 ≤ e; exact heLo)
  have hBitInit : (63 : UInt32) - (UInt64.ofNat (63 - e.log2)).toUInt32 = UInt32.ofNat e.log2 := by
    apply UInt32.toNat_inj.mp
    have hW : (UInt64.ofNat (63 - e.log2)).toUInt32.toNat = 63 - e.log2 := by
      rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by change _ < 18446744073709551616; omega),
        Nat.mod_eq_of_lt (by change _ < 4294967296; omega)]
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hW]; change 63 - e.log2 ≤ 63; omega),
      hW, UInt32.toNat_ofNat_of_lt' (by change e.log2 < 4294967296; omega)]
    change 63 - (63 - e.log2) = e.log2; omega
  have h0Exp := (h0Keep pExp64 (by simp)).trans hExp64
  -- Step initialization of `accLo/accHi` and `bitIndex`
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, h0BLM]
  refine wp_set_pow hSh0 (by decide) fun l1 hSh1 h1 h1O => ?_
  have h1BLB := (h1O pBaseLoB (by decide)).trans h0BLB
  simp only [Wasm.wp_localGet_cons, hGetV, h1BLB]
  refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2 h2O => ?_
  have h2BHM := (h2O pBaseHiM (by decide)).trans ((h1O pBaseHiM (by decide)).trans h0BHM)
  simp only [Wasm.wp_localGet_cons, hGetV, h2BHM]
  refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3 h3O => ?_
  have h3BHB := (h3O pBaseHiB (by decide)).trans ((h2O pBaseHiB (by decide)).trans ((h1O pBaseHiB (by decide)).trans h0BHB))
  simp only [Wasm.wp_localGet_cons, hGetV, h3BHB]
  refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4 h4O => ?_
  have h4Exp := (h4O pExp64 (by decide)).trans ((h3O pExp64 (by decide)).trans
    ((h2O pExp64 (by decide)).trans ((h1O pExp64 (by decide)).trans h0Exp)))
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, h4Exp, Wasm.wp_clzI64_cons,
    hClzE, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, Wasm.wp_sub_cons, hBitInit]
  refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5 h5O => ?_
  let base : UInt64 × Nat × UInt64 × Nat := (mBaseLo, bBaseLo, mBaseHi, bBaseHi)
  -- Track the exact `intervalLoop` state as `j` counts down from `e.log2` to `0`!
  -- Specifically, after `e.log2 - j` iterations, `acc = intervalLoop base e (e.log2 - j)`?
  -- Even cleaner: track `j ≤ e.log2` with invariant `LoBound`/`HiBound`/`RatioBound` directly!
  let errAt : Nat → Nat := fun done => 4 * 2 ^ (done + 1) - 4 + 4 * 2 ^ done
  -- Even simpler: `NatPowMath.intervalLoop_sound` ALREADY proves the exact bound on
  -- `(mLo, bLo, mHi, bHi) := intervalLoop base e k`! Let's track `j` down from `e.log2` to `0`
  -- with the exact `intervalLoop` invariant: `done = e.log2 - j`, and at each step we maintain
  -- `LoBound mLo bLo (a ^ partialExp e j)`, `HiBound mHi bHi (a ^ partialExp e j)`,
  -- `RatioBound (4 * (2 ^ (e.log2 - j) * 2 - 1) ... )`, `bLo ≤ 34359738368` (for `j < e.log2`),
  -- and `bHi ≤ 64 * 536870908 + 1` (for `j = e.log2`)!
  let uBound : Nat → Nat := fun done => 20 * 2 ^ done - 6
  have hUBoundMax : ∀ d ≤ 34, 3 * uBound d ≤ errScale ∧ 8 * uBound d < errScale := by
    intro d hd
    have hPow : 2 ^ d ≤ 2 ^ 34 := Nat.pow_le_pow_right (by decide) hd
    unfold uBound errScale
    have : 2 ^ 34 = 17179869184 := by decide
    have : 2 ^ 60 = 1152921504606846976 := by decide
    omega
  let Inv : Wasm.AssertionF Unit := fun st s =>
    st = b ∧ s.values = [] ∧ PowShape s ∧
    s.get pBaseLoM = some (.i64 mBaseLo) ∧
    s.get pBaseLoB = some (.i64 (UInt64.ofNat bBaseLo)) ∧
    s.get pBaseHiM = some (.i64 mBaseHi) ∧
    s.get pBaseHiB = some (.i64 (UInt64.ofNat bBaseHi)) ∧
    (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → s.get k = loc.get k) ∧
    ∃ (j : Nat) (mLo mHi : UInt64) (bLo bHi : Nat),
      j ≤ e.log2 ∧
      s.get pBitIdx = some (.i32 (UInt32.ofNat j)) ∧
      s.get pAccLoM = some (.i64 mLo) ∧
      s.get pAccLoB = some (.i64 (UInt64.ofNat bLo)) ∧
      s.get pAccHiM = some (.i64 mHi) ∧
      s.get pAccHiB = some (.i64 (UInt64.ofNat bHi)) ∧
      2 ^ 63 ≤ mLo.toNat ∧ 2 ^ 63 ≤ mHi.toNat ∧
      1 ≤ bLo ∧ 1 ≤ bHi ∧
      bLo ≤ 34359738368 + 64 ∧
      LoBound mLo.toNat bLo (a ^ partialExp e j) ∧
      HiBound mHi.toNat bHi (a ^ partialExp e j) ∧
      RatioBound (uBound (e.log2 - j)) (mLo.toNat * 2 ^ bLo) (mHi.toNat * 2 ^ bHi)
  let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.get pBitIdx with
    | some (.i32 j) => j.toNat
    | _ => 0
  have hBBaseLoLe : bBaseLo ≤ 34359738368 + 64 := by omega
  have hInv0 : Inv b { l5 with values := [] } := by
    have hKeep5 : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → l5.get k = loc.get k := by
      intro k hk
      have hNe : k ≠ pBitIdx ∧ k ≠ pAccHiB ∧ k ≠ pAccHiM ∧ k ≠ pAccLoB ∧ k ≠ pAccLoM := by
        simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (h5O k hNe.1).trans ((h4O k hNe.2.1).trans ((h3O k hNe.2.2.1).trans
        ((h2O k hNe.2.2.2.1).trans ((h1O k hNe.2.2.2.2).trans (h0Keep k hk)))))
    refine ⟨rfl, rfl, hSh5,
      (h5O pBaseLoM (by decide)).trans ((h4O pBaseLoM (by decide)).trans ((h3O pBaseLoM (by decide)).trans
        ((h2O pBaseLoM (by decide)).trans ((h1O pBaseLoM (by decide)).trans h0BLM)))),
      (h5O pBaseLoB (by decide)).trans ((h4O pBaseLoB (by decide)).trans ((h3O pBaseLoB (by decide)).trans
        ((h2O pBaseLoB (by decide)).trans h1BLB))),
      (h5O pBaseHiM (by decide)).trans ((h4O pBaseHiM (by decide)).trans ((h3O pBaseHiM (by decide)).trans h2BHM)),
      (h5O pBaseHiB (by decide)).trans ((h4O pBaseHiB (by decide)).trans h3BHB),
      hKeep5, e.log2, mBaseLo, mBaseHi, bBaseLo, bBaseHi, Nat.le_refl _, h5,
      (h5O pAccLoM (by decide)).trans ((h4O pAccLoM (by decide)).trans ((h3O pAccLoM (by decide)).trans
        ((h2O pAccLoM (by decide)).trans h1))),
      (h5O pAccLoB (by decide)).trans ((h4O pAccLoB (by decide)).trans ((h3O pAccLoB (by decide)).trans h2)),
      (h5O pAccHiM (by decide)).trans ((h4O pAccHiM (by decide)).trans h3),
      (h5O pAccHiB (by decide)).trans h4,
      hmBLo, hmBHi, hbBLo, hbBHi, hBBaseLoLe,
      by rw [partialExp_top (by omega), Nat.pow_one]; exact hLo0,
      by rw [partialExp_top (by omega), Nat.pow_one]; exact hHi0,
      by rw [Nat.sub_self]; exact ratioBound_mono hRat0 (by unfold uBound; decide) (by unfold uBound errScale; decide)⟩
  refine Wasm.wp_loop_cons Inv μ hInv0 ?_
  rintro st s ⟨hStEq, hVals, hShS, hSBLM, hSBLB, hSBHM, hSBHB, hSKeep,
    j, mLo, mHi, bLo, bHi, hjLe, hSBit, hSALM, hSALB, hSAHM, hSAHB,
    hmLo, hmHi, hbLo, hbHi, hbLoLe, hLoS, hHiS, hRatS⟩
  subst st
  have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
  rw [hSVal]
  simp only [Wasm.wp_localGet_cons, hGetV, hSBit]
  cases j with
  | zero =>
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ UInt32.ofNat 0 ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
    -- Loop finished! Convert `(bLo, bHi)` to `(L_lo, L_hi)` and check `< 536870907`!
    have hRatEnd := hUBoundMax (e.log2 - 0) (by omega)
    have hBHiLe2 := bitlen_hi_le_lo_add_two hmLo mLo.toNat_lt hmHi hRatS hRatEnd.1
    have hPart0 : partialExp e 0 = e := by simp [partialExp]
    rw [hPart0] at hLoS hHiS
    have hLoLt64 : bLo < UInt64.size := by change bLo < 18446744073709551616; omega
    have hHiLt64 : bHi < UInt64.size := by change bHi < 18446744073709551616; omega
    have hLimbFormula : ∀ bb : Nat, 1 ≤ bb → bb < UInt64.size →
        (1 : UInt64) + ((UInt64.ofNat bb - 1) >>> ((6 : UInt64) % 64)) = UInt64.ofNat ((bb - 1) / 64 + 1) := by
      intro bb hbb1 hbbLt
      apply UInt64.toNat_inj.mp
      have hSub1 : (UInt64.ofNat bb - 1).toNat = bb - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hbbLt]; exact hbb1),
          UInt64.toNat_ofNat_of_lt' hbbLt]; rfl
      have hShr : ((UInt64.ofNat bb - 1) >>> ((6 : UInt64) % 64)).toNat = (bb - 1) / 64 := by
        rw [UInt64.toNat_shiftRight, show ((6 : UInt64) % 64).toNat % 64 = 6 from rfl,
          hSub1, Nat.shiftRight_eq_div_pow]
      have hbbLt' : bb < 18446744073709551616 := hbbLt
      rw [UInt64.toNat_add, UInt64.toNat_one, hShr,
        UInt64.toNat_ofNat_of_lt' (by change _ < 18446744073709551616; omega),
        Nat.mod_eq_of_lt (by change _ < 18446744073709551616; omega)]
      omega
    set Llo : Nat := (bLo - 1) / 64 + 1
    set Lhi : Nat := (bHi - 1) / 64 + 1
    -- Prove `Llo ≤ (naturalLimbs (a ^ e)).length ≤ Lhi ≤ Llo + 1`!
    have hLloLe : Llo ≤ (naturalLimbs (a ^ e)).length := by
      have hPowGe : 2 ^ (bLo - 1) ≤ a ^ e := by
        unfold LoBound at hLoS
        have h1 : 2 ^ 63 * 2 ^ bLo ≤ a ^ e * 2 ^ 64 :=
          Nat.le_trans (Nat.mul_le_mul_right (2 ^ bLo) hmLo) hLoS
        have h2 : 2 ^ (bLo - 1) * 2 ^ 64 = 2 ^ 63 * 2 ^ bLo := by
          rw [← Nat.pow_add, ← Nat.pow_add, show bLo - 1 + 64 = 63 + bLo by omega]
        rw [← h2] at h1
        exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 64)
      exact limbs_ge_of_pow_le hbLo hPowGe
    have hLeLhi : (naturalLimbs (a ^ e)).length ≤ Lhi := by
      have hPowLt : a ^ e < 2 ^ bHi := by
        unfold HiBound at hHiS
        have h1 : a ^ e * 2 ^ 64 < 2 ^ 64 * 2 ^ bHi :=
          Nat.lt_of_le_of_lt hHiS (Nat.mul_lt_mul_of_pos_right mHi.toNat_lt (Nat.two_pow_pos bHi))
        rw [Nat.mul_comm (2 ^ 64) (2 ^ bHi)] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      exact limbs_le_of_lt_pow hbHi hPowLt
    have hGap : Lhi ≤ Llo + 1 := by
      have hBGap : bHi ≤ bLo + 1 := bitlen_gap_le_one hmLo hmHi
        hRatS (by have := hRatEnd.2; unfold errScale at *; omega)
      dsimp only [Llo, Lhi]; omega
    simp only [hGetV, hSALB, Wasm.wp_constI64_cons, Wasm.wp_subI64_cons,
      Wasm.wp_shrUI64_cons, Wasm.wp_addI64_cons, UInt64.add_comm _ 1, hLimbFormula bLo hbLo hLoLt64]
    refine wp_set_pow hShS (by decide) fun lA hShA hA hAO => ?_
    have hAHB := (hAO pAccHiB (by decide)).trans hSAHB
    simp only [Wasm.wp_localGet_cons, hGetV, hAHB, Wasm.wp_constI64_cons, Wasm.wp_subI64_cons,
      Wasm.wp_shrUI64_cons, Wasm.wp_addI64_cons, UInt64.add_comm _ 1, hLimbFormula bHi hbHi hHiLt64]
    refine wp_set_pow hShA (by decide) fun lB hShB hB hBO => ?_
    have hBLO := (hBO pAccLoB (by decide)).trans hA
    simp only [Wasm.wp_localGet_cons, hGetV, hBLO, Wasm.wp_constI64_cons, Wasm.wp_geUI64_cons]
    have hLloLt64 : Llo < UInt64.size := by change Llo < 18446744073709551616; omega
    apply Wasm.wp_iff_cons rfl
    by_cases hCut : 536870907 ≤ Llo
    · have hGeU : (536870907 : UInt64) ≤ UInt64.ofNat Llo := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hLloLt64]; exact hCut
      rw [ite_eq_left hGeU, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact hOom _ lB (fun _ _ h => h) (by omega)
    · have hNotGeU : ¬ ((536870907 : UInt64) ≤ UInt64.ofNat Llo) := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hLloLt64]; exact hCut
      rw [ite_eq_right hNotGeU, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      have hWrapLo : (UInt64.ofNat ((bLo - 1) / 64 + 1)).toUInt32 = UInt32.ofNat Llo := by
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hLloLt64,
          Nat.mod_eq_of_lt (by change Llo < 4294967296; omega),
          UInt32.toNat_ofNat_of_lt' (by change Llo < 4294967296; omega)]
      have hWrapHi : (UInt64.ofNat ((bHi - 1) / 64 + 1)).toUInt32 = UInt32.ofNat Lhi := by
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by change Lhi < 18446744073709551616; omega),
          Nat.mod_eq_of_lt (by change Lhi < 4294967296; omega),
          UInt32.toNat_ofNat_of_lt' (by change Lhi < 4294967296; omega)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
        hBLO, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hWrapLo]
      refine wp_set_pow hShB (by decide) fun lC hShC hC hCO => ?_
      have hCHB := (hCO pAccHiB (by decide)).trans hB
      simp only [Wasm.wp_localGet_cons, hGetV, hCHB, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hWrapHi]
      refine wp_set_pow hShC (by decide) fun lD hShD hD hDO => ?_
      exact hCont lD Llo Lhi hShD ((hDO pLoLimbs (by decide)).trans hC) hD
        (by unfold Llo; omega) hLloLe hLeLhi hGap (by omega) (by omega)
        (fun k hk => by
          have hNe : k ≠ pHiLimbs ∧ k ≠ pLoLimbs ∧ k ≠ pAccHiB ∧ k ≠ pAccLoB := by
            simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hDO k hNe.1).trans ((hCO k hNe.2.1).trans ((hBO k hNe.2.2.1).trans
            ((hAO k hNe.2.2.2).trans (hSKeep k hk)))))
  | succ j' =>
    have hjSuccNe0 : UInt32.ofNat (j' + 1) ≠ 0 := by
      intro hZ
      have := congrArg UInt32.toNat hZ
      rw [UInt32.toNat_ofNat_of_lt' (by change j' + 1 < 4294967296; omega), UInt32.toNat_zero] at this
      omega
    have hSubJ : UInt32.ofNat (j' + 1) - 1 = UInt32.ofNat j' := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by change j' + 1 < 4294967296; omega),
          UInt32.toNat_one]; omega),
        UInt32.toNat_ofNat_of_lt' (by change j' + 1 < 4294967296; omega),
        UInt32.toNat_ofNat_of_lt' (by change j' < 4294967296; omega)]; rfl
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left hjSuccNe0]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, hGetV, hSBit, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubJ]
    refine wp_set_pow hShS (by decide) fun l1 hSh1 h1 h1O => ?_
    have hDoneLt : e.log2 - (j' + 1) ≤ 34 := by omega
    have hRatBnd := hUBoundMax (e.log2 - (j' + 1)) hDoneLt
    have hBHiLe2 := bitlen_hi_le_lo_add_two hmLo mLo.toNat_lt hmHi hRatS hRatBnd.1
    -- Square `(mLo, bLo)` and `(mHi, bHi)` via `wp_powIntervalMul`!
    rw [List.append_assoc]
    refine wp_powIntervalMul hSh1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ((h1O pAccLoM (by decide)).trans hSALM) ((h1O pAccLoB (by decide)).trans hSALB)
      ((h1O pAccLoM (by decide)).trans hSALM) ((h1O pAccLoB (by decide)).trans hSALB)
      (by omega) (by change _ < 18446744073709551616; omega) fun l2 hSh2 h2M h2B h2O => ?_
    simp only [Bool.not_false, ↓reduceIte] at h2M h2B
    set sqLo := intervalMulLo mLo bLo mLo bLo
    refine wp_powIntervalMul hSh2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
      ((h2O pAccHiM (by decide) (by decide) (by decide)).trans ((h1O pAccHiM (by decide)).trans hSAHM))
      ((h2O pAccHiB (by decide) (by decide) (by decide)).trans ((h1O pAccHiB (by decide)).trans hSAHB))
      ((h2O pAccHiM (by decide) (by decide) (by decide)).trans ((h1O pAccHiM (by decide)).trans hSAHM))
      ((h2O pAccHiB (by decide) (by decide) (by decide)).trans ((h1O pAccHiB (by decide)).trans hSAHB))
      (by omega) (by change _ < 18446744073709551616; omega) fun l3 hSh3 h3M h3B h3O => ?_
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3M h3B
    set sqHi := intervalMulHi mHi bHi mHi bHi
    have hSqLoF := intervalMulLo_facts hmLo hmLo hbLo hbLo
    have hSqHiF := intervalMulHi_facts hmHi hmHi hbHi hbHi
    have hSqLoS := intervalMulLo_sound hmLo hmLo hbLo hbLo hLoS hLoS
    have hSqHiS := intervalMulHi_sound hmHi hmHi hbHi hbHi hHiS hHiS
    have hSqRat := intervalMul_ratioBound hmLo hmHi hmLo hmHi hbLo hbHi hbLo hbHi hRatS hRatS
      (by have := hRatBnd.2; unfold errScale at *; omega)
    -- Factor post-bit-test OOM check + loop-back!
    have hAfterBit : ∀ (Q_after : Wasm.Assertion Unit) (lF : Wasm.Locals) (mLo' mHi' : UInt64) (bLo' bHi' : Nat),
        PowShape lF →
        lF.get pBitIdx = some (.i32 (UInt32.ofNat j')) →
        lF.get pBaseLoM = some (.i64 mBaseLo) →
        lF.get pBaseLoB = some (.i64 (UInt64.ofNat bBaseLo)) →
        lF.get pBaseHiM = some (.i64 mBaseHi) →
        lF.get pBaseHiB = some (.i64 (UInt64.ofNat bBaseHi)) →
        lF.get pAccLoM = some (.i64 mLo') →
        lF.get pAccLoB = some (.i64 (UInt64.ofNat bLo')) →
        lF.get pAccHiM = some (.i64 mHi') →
        lF.get pAccHiB = some (.i64 (UInt64.ofNat bHi')) →
        (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → lF.get k = loc.get k) →
        2 ^ 63 ≤ mLo'.toNat → 2 ^ 63 ≤ mHi'.toNat →
        1 ≤ bLo' → 1 ≤ bHi' → bLo' < UInt64.size →
        LoBound mLo'.toNat bLo' (a ^ partialExp e j') →
        HiBound mHi'.toNat bHi' (a ^ partialExp e j') →
        RatioBound (uBound (e.log2 - j')) (mLo'.toNat * 2 ^ bLo') (mHi'.toNat * 2 ^ bHi') →
        (∀ (st' : Store Unit) (s' : Wasm.Locals), Inv st' { s' with values := [] } →
          μ st' { s' with values := [] } < μ b { s with values := [] } →
          Q_after (.Break 1 st' { s' with values := [] })) →
        (∀ st' msg, Q (.Trap st' msg) → Q_after (.Trap st' msg)) →
        Wasm.wp n [.localGet pAccLoB, .constI64 34359738368, .gtUI64,
          .iff 0 0 [.call oomIdx] [], .br 1]
          Q_after b { lF with values := [] } {} := by
      intro Q_after lF mLo' mHi' bLo' bHi' hShF hFJ hFBLM hFBLB hFBHM hFBHB hFALM hFALB hFAHM hFAHB
        hFKeep hmLo' hmHi' hbLo' hbHi' hbLo'Lt hLo' hHi' hRat' hQBr hQTr
      simp only [Wasm.wp_localGet_cons, hGetV, hFALB, Wasm.wp_constI64_cons, Wasm.wp_gtUI64_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hGt : 34359738368 < bLo'
      · have hGtU : (34359738368 : UInt64) < UInt64.ofNat bLo' := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hbLo'Lt]; exact hGt
        rw [ite_eq_left hGtU, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        have hOomG := pow_oom_of_bitlen_gt ha hmLo' hGt hLo'
        exact hOom _ lF (fun st' msg h => hQTr st' msg h) (by omega)
      · have hNotGtU : ¬ ((34359738368 : UInt64) < UInt64.ofNat bLo') := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hbLo'Lt]; exact hGt
        rw [ite_eq_right hNotGtU, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_br_cons]
        refine hQBr b { lF with values := [] } ⟨rfl, rfl, hShF, hFBLM, hFBLB, hFBHM, hFBHB, hFKeep,
          j', mLo', mHi', bLo', bHi', by omega, hFJ, hFALM, hFALB, hFAHM, hFAHB,
          hmLo', hmHi', hbLo', hbHi', by omega, hLo', hHi', hRat'⟩ ?_
        simp only [μ, hGetV, hSBit, hFJ, UInt32.toNat_ofNat_of_lt' (by change j' + 1 < 4294967296; omega),
          UInt32.toNat_ofNat_of_lt' (by change j' < 4294967296; omega)]
        omega
    -- Evaluate the exponent bit `(e >>> j') &&& 1`
    have hL3Keep : ∀ k, k < 37 → k ≠ pAccLoM → k ≠ pAccLoB → k ≠ pAccHiM → k ≠ pAccHiB → k ≠ pBitIdx →
        l3.get k = s.get k := fun k hk h1' h2' h3' h4' h5' =>
      (h3O k hk h3' h4').trans ((h2O k hk h1' h2').trans (h1O k h5'))
    have hL3Exp := (hL3Keep pExp64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hSKeep pExp64 (by simp)).trans hExp64)
    have hL3Bit := (h3O pBitIdx (by decide) (by decide) (by decide)).trans
      ((h2O pBitIdx (by decide) (by decide) (by decide)).trans h1)
    have hL3BLM := (hL3Keep pBaseLoM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSBLM
    have hL3BLB := (hL3Keep pBaseLoB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSBLB
    have hL3BHM := (hL3Keep pBaseHiM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSBHM
    have hL3BHB := (hL3Keep pBaseHiB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSBHB
    have hL3ALM := (h3O pAccLoM (by decide) (by decide) (by decide)).trans h2M
    have hL3ALB := (h3O pAccLoB (by decide) (by decide) (by decide)).trans h2B
    have hL3KeepList : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64] → l3.get k = loc.get k := by
      intro k hk
      have hLt : k < 37 ∧ k ≠ pAccLoM ∧ k ≠ pAccLoB ∧ k ≠ pAccHiM ∧ k ≠ pAccHiB ∧ k ≠ pBitIdx := by
        simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hL3Keep k hLt.1 hLt.2.1 hLt.2.2.1 hLt.2.2.2.1 hLt.2.2.2.2.1 hLt.2.2.2.2.2).trans (hSKeep k hk)
    have hJ'Ext : (UInt32.ofNat j').toNat = j' := UInt32.toNat_ofNat_of_lt' (by change j' < 4294967296; omega)
    have hBitVal : (((UInt64.ofNat e >>> (UInt64.ofNat j' % 64)) &&& (1 : UInt64))).toUInt32 =
        if e.testBit j' then 1 else 0 := by
      have hModJ : (UInt64.ofNat j' % (64 : UInt64)).toNat % 64 = j' := by
        rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (by change j' < 18446744073709551616; omega),
          show (64 : UInt64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hToNat : ((UInt64.ofNat e >>> (UInt64.ofNat j' % 64)) &&& (1 : UInt64)).toNat = (e / 2 ^ j') % 2 := by
        rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hModJ, UInt64.toNat_ofNat_of_lt' hE64Lt,
          Nat.shiftRight_eq_div_pow, UInt64.toNat_one]
        exact Nat.and_two_pow_sub_one_eq_mod (e / 2 ^ j') 1
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, hToNat, Nat.testBit_eq_decide_div_mod_eq]
      have hModLt : (e / 2 ^ j') % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hEq1 : (e / 2 ^ j') % 2 = 1
      · simp only [hEq1, decide_true, ↓reduceIte, UInt32.toNat_one]
      · have hEq0 : (e / 2 ^ j') % 2 = 0 := by omega
        simp only [hEq0, show ¬ (0 = 1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_zero]
    have hStepExp := partialExp_step e j'
    have hDoneStep : e.log2 - j' = (e.log2 - (j' + 1)) + 1 := by omega
    simp only [Wasm.wp_localGet_cons, hGetV, hL3Exp, hL3Bit, Wasm.wp_extendUI32_cons, hJ'Ext,
      Wasm.wp_shrUI64_cons, Wasm.wp_constI64_cons, Wasm.wp_andI64_cons, Wasm.wp_wrapI64_cons,
      u64_wrap_eq_toUInt32, hBitVal]
    apply Wasm.wp_iff_cons rfl
    cases hBit : e.testBit j' with
    | true =>
      simp only [↓reduceIte]
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      have hExpEq : partialExp e j' = 2 * partialExp e (j' + 1) + 1 := by rw [hStepExp, hBit]; simp
      have hPowEq : a ^ partialExp e (j' + 1) * a ^ partialExp e (j' + 1) * a = a ^ partialExp e j' := by
        rw [hExpEq, Nat.pow_succ, ← Nat.pow_add, Nat.two_mul]
      have hSqLoBLe : sqLo.2 ≤ 2 * bLo := by
        unfold sqLo intervalMulLo; dsimp only; split <;> omega
      have hSqHiBLe : sqHi.2 ≤ 2 * bHi + 1 := by
        unfold sqHi intervalMulHi
        dsimp only
        split
        · dsimp only; split
          · split <;> dsimp only <;> omega
          · dsimp only; omega
        · dsimp only; split
          · split <;> dsimp only <;> omega
          · dsimp only; omega
      refine wp_powIntervalMul hSh3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) hL3ALM hL3ALB hL3BLM hL3BLB (by omega) (by change _ < 18446744073709551616; omega)
        fun l4 hSh4 h4M h4B h4O => ?_
      simp only [Bool.not_false, ↓reduceIte] at h4M h4B
      set mulLo := intervalMulLo sqLo.1 sqLo.2 mBaseLo bBaseLo
      rw [← List.append_nil (powIntervalMulProg pAccHiM pAccHiB pBaseHiM pBaseHiB pAccHiM pAccHiB true)]
      refine wp_powIntervalMul hSh4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
        ((h4O pAccHiM (by decide) (by decide) (by decide)).trans h3M)
        ((h4O pAccHiB (by decide) (by decide) (by decide)).trans h3B)
        ((h4O pBaseHiM (by decide) (by decide) (by decide)).trans hL3BHM)
        ((h4O pBaseHiB (by decide) (by decide) (by decide)).trans hL3BHB)
        (by omega) (by change _ < 18446744073709551616; omega)
        fun l5 hSh5 h5M h5B h5O => ?_
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h5M h5B
      set mulHi := intervalMulHi sqHi.1 sqHi.2 mBaseHi bBaseHi
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      have hMulLoF := intervalMulLo_facts hSqLoF.1 hmBLo hSqLoF.2.1 hbBLo
      have hMulHiF := intervalMulHi_facts hSqHiF.1 hmBHi hSqHiF.2.1 hbBHi
      have hMulLoS := intervalMulLo_sound hSqLoF.1 hmBLo hSqLoF.2.1 hbBLo hSqLoS hLo0
      have hMulHiS := intervalMulHi_sound hSqHiF.1 hmBHi hSqHiF.2.1 hbBHi hSqHiS hHi0
      rw [hPowEq] at hMulLoS hMulHiS
      have hMulRat0 := intervalMul_ratioBound hSqLoF.1 hSqHiF.1 hmBLo hmBHi hSqLoF.2.1 hSqHiF.2.1 hbBLo hbBHi
        hSqRat hRat0 (by have := hRatBnd.2; unfold errScale at *; omega)
      have hMulRat : RatioBound (uBound (e.log2 - j')) (mulLo.1.toNat * 2 ^ mulLo.2) (mulHi.1.toNat * 2 ^ mulHi.2) := by
        refine ratioBound_mono hMulRat0 ?_ (by have := (hUBoundMax (e.log2 - j') (by omega)).2; omega)
        rw [hDoneStep]; unfold uBound; rw [Nat.pow_succ]; have := Nat.two_pow_pos (e.log2 - (j' + 1)); omega
      have hMulLoBLt : mulLo.2 < UInt64.size := by
        have hLe : mulLo.2 ≤ sqLo.2 + bBaseLo := by unfold mulLo intervalMulLo; dsimp only; split <;> omega
        change mulLo.2 < 18446744073709551616; omega
      exact hAfterBit _ l5 mulLo.1 mulHi.1 mulLo.2 mulHi.2 hSh5
        ((h5O pBitIdx (by decide) (by decide) (by decide)).trans ((h4O pBitIdx (by decide) (by decide) (by decide)).trans hL3Bit))
        ((h5O pBaseLoM (by decide) (by decide) (by decide)).trans ((h4O pBaseLoM (by decide) (by decide) (by decide)).trans hL3BLM))
        ((h5O pBaseLoB (by decide) (by decide) (by decide)).trans ((h4O pBaseLoB (by decide) (by decide) (by decide)).trans hL3BLB))
        ((h5O pBaseHiM (by decide) (by decide) (by decide)).trans ((h4O pBaseHiM (by decide) (by decide) (by decide)).trans hL3BHM))
        ((h5O pBaseHiB (by decide) (by decide) (by decide)).trans ((h4O pBaseHiB (by decide) (by decide) (by decide)).trans hL3BHB))
        ((h5O pAccLoM (by decide) (by decide) (by decide)).trans h4M)
        ((h5O pAccLoB (by decide) (by decide) (by decide)).trans h4B)
        h5M h5B
        (fun k hk => by
          have hLt : k < 37 ∧ k ≠ pAccLoM ∧ k ≠ pAccLoB ∧ k ≠ pAccHiM ∧ k ≠ pAccHiB := by
            simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (h5O k hLt.1 hLt.2.2.2.1 hLt.2.2.2.2).trans
            ((h4O k hLt.1 hLt.2.1 hLt.2.2.1).trans (hL3KeepList k hk)))
        hMulLoF.1 hMulHiF.1 hMulLoF.2.1 hMulHiF.2.1 hMulLoBLt hMulLoS hMulHiS hMulRat
        (fun _ _ hI hM => ⟨hI, hM⟩) (fun _ _ h => h)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      have hExpEq : partialExp e j' = 2 * partialExp e (j' + 1) := by rw [hStepExp, hBit]; simp
      have hPowEq : a ^ partialExp e (j' + 1) * a ^ partialExp e (j' + 1) = a ^ partialExp e j' := by
        rw [hExpEq, ← Nat.pow_add, Nat.two_mul]
      rw [hPowEq] at hSqLoS hSqHiS
      have hSqRat' : RatioBound (uBound (e.log2 - j')) (sqLo.1.toNat * 2 ^ sqLo.2) (sqHi.1.toNat * 2 ^ sqHi.2) := by
        refine ratioBound_mono hSqRat ?_ (by have := (hUBoundMax (e.log2 - j') (by omega)).2; omega)
        rw [hDoneStep]; unfold uBound; rw [Nat.pow_succ]; have := Nat.two_pow_pos (e.log2 - (j' + 1)); omega
      have hSqLoBLt : sqLo.2 < UInt64.size := by
        have hLe : sqLo.2 ≤ 2 * bLo := by unfold sqLo intervalMulLo; dsimp only; split <;> omega
        change sqLo.2 < 18446744073709551616; omega
      exact hAfterBit _ l3 sqLo.1 sqHi.1 sqLo.2 sqHi.2 hSh3
        hL3Bit hL3BLM hL3BLB hL3BHM hL3BHB hL3ALM hL3ALB h3M h3B hL3KeepList
        hSqLoF.1 hSqHiF.1 hSqLoF.2.1 hSqHiF.2.1 hSqLoBLt hSqLoS hSqHiS hSqRat'
        (fun _ _ hI hM => ⟨hI, hM⟩) (fun _ _ h => h)

end PeekAndInterval

end FirTalos.Linking.Joint.NatPow


