import Fir.Validation.LCNF
import FirTalos.ConcreteResidentMemory
import FirBlueprint.Targets.ResidentArrayWasmBytes

/-! Bounded preservation for both exports of the decoded resident Array binary. -/

namespace FirBlueprint.Targets.ResidentArrayWasmBytes

open Fir.LeanIR.Impure Fir.Wasm.Concrete
open private validationExternals from Fir.Validation.LCNF

/-- The immediate source value represented by the given payload. -/
def immediateValue (n : Nat) : Value := .object (.tagged (UInt64.ofNat n))

/-- The low-bit-tagged wasm32 representation of an immediate payload. -/
def immediateWord (n : Nat) : UInt32 := UInt32.ofNat (2 * n + 1)

/-- The retained capacity after allocating the empty Array and pushing twice. -/
def finalCapacity (capacity : Nat) : Nat :=
  if capacity < 2 then 2 * (capacity + 1) else capacity

/-- The source heap location of the live Array after both pushes. -/
def finalLocation (capacity : Nat) : Nat :=
  if capacity < 2 then 1 else 0

/-- The result of reading the two-element Array with a default value. -/
def readResult (left right index fallback : Nat) : Nat :=
  if index = 0 then left else if index = 1 then right else fallback

set_option maxRecDepth 8192
set_option pp.maxSteps 650
set_option cbv.maxSteps 5000000
set_option maxHeartbeats 16000000

-- Discharge symbolic branch and bounds checks with kernel-checked arithmetic proofs.
open Lean Meta in
private def proveArithmetic (p : Expr) : MetaM (Option Expr) :=
  observing? do
    let g ← mkFreshExprSyntheticOpaqueMVar p
    if let some goal ← g.mvarId!.falseOrByContra then
      goal.withContext do
        Elab.Tactic.Omega.omega (← getLocalHyps).toList goal
    instantiateMVars g

open Lean Meta Sym Sym.Simp in
private def dischargeArithmetic (e : Expr) : Sym.Simp.SimpM Sym.Simp.Result := do
  unless e.hasFVar do return .rfl
  if let some h ← proveArithmetic e then
    return .step (← getTrueExpr) (← mkAppM ``eq_true #[h]) (contextDependent := true)
  let neg := mkApp (mkConst ``Not) e
  if let some h ← proveArithmetic neg then
    return .step (← getFalseExpr) (← mkAppM ``eq_false #[h]) (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc cbv_eval reduceMod ((_ : Nat) % _) := fun e => do
  unless e.hasFVar do return .rfl
  let_expr HMod.hMod _ _ _ _ n m := e | return .rfl
  let p ← mkAppM ``LT.lt #[n, m]
  let some h ← proveArithmetic p | return .rfl
  return .step n (← mkAppM ``Nat.mod_eq_of_lt #[h]) (contextDependent := true)

local cbv_simproc cbv_eval reduceNatLt ((_ : Nat) < _) := dischargeArithmetic
local cbv_simproc cbv_eval reduceNatGt ((_ : Nat) > _) := dischargeArithmetic
local cbv_simproc cbv_eval reduceNatLtDirect (Nat.lt _ _) := dischargeArithmetic
local cbv_simproc cbv_eval reduceNatLeDirect (Nat.le _ _) := dischargeArithmetic
local cbv_simproc cbv_eval reduceNatLe ((_ : Nat) ≤ _) := dischargeArithmetic
local cbv_simproc cbv_eval reduceNatEq ((_ : Nat) = _) := dischargeArithmetic

attribute [local cbv_opaque] UInt64.ofNat UInt64.toNat Nat.mod
attribute [local cbv_eval] UInt64.toNat_ofNat'

local macro "evalRead" index:ident " using " step:tacticSeq : tactic =>
  `(tactic|
    (by_cases inside : $index < 2
     · have small : $index = 0 ∨ $index = 1 := by omega
       rcases small with zero | one <;> subst $index <;> ($step)
     · $step))

private theorem sourceSize (capacity left right : Nat)
    (bounds : capacity < 4294967296) :
    ∃ observation, ExecEvaluates validationExternals
      (initialState program sizeEntry #[immediateValue capacity, immediateValue left, immediateValue right])
      observation ∧ observation.outcome = .returned (immediateValue 2) ∧
      findCell? observation.heap (finalLocation capacity) =
        some (semanticArrayCell #[immediateValue left, immediateValue right] (finalCapacity capacity)) := by
  let initial := initialState program sizeEntry #[immediateValue capacity, immediateValue left, immediateValue right]
  let observation := match run 32 validationExternals initial with
    | .done observation => observation
    | .outOfFuel _ => default
  refine ⟨observation, run_done_sound _ _ 32 initial ?_, ?_, ?_⟩ <;>
    dsimp only [observation, initial] <;>
    (by_cases room : 2 ≤ capacity
     · cbv
     · have small : capacity = 0 ∨ capacity = 1 := by omega
       rcases small with rfl | rfl <;> cbv)

private theorem sourceRead (capacity left right index fallback : Nat)
    (bounds : capacity < 4294967296) (indexBound : index ≤ 2147483647) :
    ∃ observation, ExecEvaluates validationExternals
      (initialState program readEntry
        #[immediateValue capacity, immediateValue left, immediateValue right, immediateValue index, immediateValue fallback])
      observation ∧ observation.outcome = .returned (immediateValue (readResult left right index fallback)) ∧
      findCell? observation.heap (finalLocation capacity) =
        some (semanticArrayCell #[immediateValue left, immediateValue right] (finalCapacity capacity)) := by
  let initial := initialState program readEntry
    #[immediateValue capacity, immediateValue left, immediateValue right, immediateValue index, immediateValue fallback]
  let observation := match run 32 validationExternals initial with
    | .done observation => observation
    | .outOfFuel _ => default
  refine ⟨observation, run_done_sound _ _ 32 initial ?_, ?_, ?_⟩ <;>
    dsimp only [observation, initial] <;>
    (by_cases room : 2 ≤ capacity
     · evalRead index using cbv
     · have small : capacity = 0 ∨ capacity = 1 := by omega
       rcases small with rfl | rfl <;> evalRead index using cbv)

attribute [local cbv_eval] Wasm.execOne.eq_def

attribute [local cbv_opaque] immediateWord

@[local cbv_eval] private theorem wordTag (n : Nat) : 1 &&& immediateWord n = 1 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_and, immediateWord, UInt32.toNat_ofNat']
  change 1 &&& ((2 * n + 1) % 4294967296) = 1
  rw [Nat.and_comm, Nat.and_one_is_mod]
  omega

@[local cbv_eval] private theorem wordDecode (n : Nat) :
    immediateWord n >>> 1 = UInt32.ofNat (n % 2147483648) := by
  apply UInt32.toNat_inj.mp
  simp only [immediateWord, UInt32.toNat_shiftRight, UInt32.toNat_ofNat']
  change ((2 * n + 1) % 4294967296) >>> 1 = (n % 2147483648) % 4294967296
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- The final resident array's address after the two pushes. -/
def finalAddress (capacity : Nat) : Nat :=
  if capacity < 2 then heapBase + residentArrayAllocationBytes capacity else heapBase

/-- The first unused byte after the initial allocation and any replacement. -/
def finalFrontier (capacity : Nat) : Nat :=
  finalAddress capacity + residentArrayAllocationBytes (finalCapacity capacity)

/-- The allocator frontier fits in wasm32. Its rounded-up extent therefore
fits the decoded memory's 65,536-page growth limit. -/
def FitsResidentArrayBudget (capacity : Nat) : Prop :=
  finalFrontier capacity < UInt32.size

/-- The decoded execution returns the encoded source value and exposes the
live Array header, the two immediate payload slots, and the final frontier. -/
def ArrayResult (expected : Nat) (capacity left right : Nat)
    (final : Wasm.Store Unit) (values : List Wasm.Value) : Prop :=
  values = [.i32 (immediateWord expected)] ∧
  ArrayImage final (UInt32.ofNat (finalAddress capacity))
    (UInt32.ofNat (finalCapacity capacity)) (immediateWord left) (immediateWord right) ∧
  final.globals.globals[0]? = some (.i32 (UInt32.ofNat (finalFrontier capacity)))

private def CheckResult (expected : Nat) (capacity left right : Nat) :
    Wasm.Result Unit → Prop
  | .Success values final => ArrayResult expected capacity left right final values
  | _ => False

@[local cbv_eval] private theorem wordTwo : immediateWord 2 = 5 := rfl

@[local cbv_eval] private theorem allocationBytes (capacity : Nat) :
    residentArrayAllocationBytes capacity = 32 + 8 * capacity := by
  change ((32 + 8 * capacity + 7) / 8) * 8 = _
  omega

@[local cbv_eval] private theorem wordAdd (a b : UInt32) :
    a + b = UInt32.ofNat (a.toNat + b.toNat) := by
  rw [UInt32.ofNat_add, UInt32.ofNat_toNat, UInt32.ofNat_toNat]

@[local cbv_eval] private theorem wordMul (a b : UInt32) :
    a * b = UInt32.ofNat (a.toNat * b.toNat) := by
  rw [UInt32.ofNat_mul, UInt32.ofNat_toNat, UInt32.ofNat_toNat]

@[local cbv_eval] private theorem wordSub (a b : UInt32) :
    a - b = UInt32.ofNat (4294967296 - b.toNat + a.toNat) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat']

@[local cbv_eval] private theorem wordLess (a b : UInt32) :
    UInt32.lt a b = (a.toNat < b.toNat) := rfl

open Lean Meta Sym in
local cbv_simproc cbv_eval reduceWordLt ((_ : UInt32) < _) := fun e => do
  let_expr LT.lt _ _ a b := e | return .rfl
  let h ← mkAppM ``wordLess #[a, b]
  let a' := mkApp (mkConst ``UInt32.toNat) a
  let b' := mkApp (mkConst ``UInt32.toNat) b
  return .step (← share (← mkAppM ``LT.lt #[a', b'])) h

@[local cbv_eval] private theorem wordEq (a b : UInt32) :
    (a = b) = (a.toNat = b.toNat) :=
  propext UInt32.toNat_inj.symm

@[local cbv_eval] private theorem wordShift3 (a : UInt32) :
    a >>> 3 = UInt32.ofNat (a.toNat / 8) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  have h := a.toNat_lt
  change a.toNat / 8 = a.toNat / 8 % 4294967296
  change a.toNat < 4294967296 at h
  omega

@[local cbv_eval] private theorem wordShift16 (a : UInt32) :
    a >>> 16 = UInt32.ofNat (a.toNat / 65536) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  have h := a.toNat_lt
  change a.toNat / 65536 = a.toNat / 65536 % 4294967296
  change a.toNat < 4294967296 at h
  omega

@[local cbv_eval] private theorem wordMask7 (a : UInt32) :
    7 &&& a = UInt32.ofNat (a.toNat % 8) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat']
  change 7 &&& a.toNat = a.toNat % 8 % 4294967296
  rw [Nat.and_comm, show (7 : Nat) = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

@[local cbv_eval] private theorem wordMask255 (a : UInt32) :
    255 &&& a = UInt32.ofNat (a.toNat % 256) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat']
  change 255 &&& a.toNat = a.toNat % 256 % 4294967296
  rw [Nat.and_comm, show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

open Lean Meta Sym in
local cbv_simproc cbv_eval reduceWordLiteral (UInt32.ofNat _) := fun e => do
  let some n := (Sym.getNatValue? e.appArg!).run | return .rfl
  return .step (← share (toExpr (UInt32.ofNat n))) (← Sym.mkEqRefl e)

attribute [local cbv_opaque] UInt32.ofNat UInt32.toNat HAdd.hAdd HSub.hSub HMul.hMul HDiv.hDiv HMod.hMod
attribute [local cbv_eval] UInt32.toNat_ofNat'

-- Preserve the memory writes as terms so reads can use the word-level memory lemmas.
open FirTalos.Concrete.ResidentMemoryRel
open private read32_bits read64_bits from FirTalos.ConcreteResidentMemory

private theorem readLowWord (memory : Wasm.Mem) (address : UInt32) :
    memory.read32 address = (memory.read64 address).toUInt32 := by
  apply UInt32.toBitVec_inj.mp
  rw [UInt64.toBitVec_toUInt32, read64_bits, read32_bits,
    BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64),
    BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_eq_self]

@[local cbv_eval] private theorem read32_write64_self
    (memory : Wasm.Mem) (address : UInt32) (value : UInt64) :
    (memory.write64 address value).read32 address = value.toUInt32 := by
  rw [readLowWord, read64_write64_self]

private theorem read32_write64_disjoint
    (memory : Wasm.Mem) (written read : UInt32) (value : UInt64)
    (disjoint : written.toNat + 7 < read.toNat ∨ read.toNat + 3 < written.toNat) :
    (memory.write64 written value).read32 read = memory.read32 read := by
  simp (disch := omega) only [Wasm.Mem.read32, Wasm.Mem.write64, ite_eq_right]

private theorem read64_write32_disjoint
    (memory : Wasm.Mem) (written read : UInt32) (value : UInt32)
    (disjoint : written.toNat + 3 < read.toNat ∨ read.toNat + 7 < written.toNat) :
    (memory.write32 written value).read64 read = memory.read64 read := by
  simp (disch := omega) only [Wasm.Mem.read64, Wasm.Mem.write32, ite_eq_right]

private theorem read64_write64_disjoint
    (memory : Wasm.Mem) (written read : UInt32) (value : UInt64)
    (disjoint : written.toNat + 7 < read.toNat ∨ read.toNat + 7 < written.toNat) :
    (memory.write64 written value).read64 read = memory.read64 read := by
  simp (disch := omega) only [Wasm.Mem.read64, Wasm.Mem.write64, ite_eq_right]

@[local cbv_eval] private theorem write64_pages (memory : Wasm.Mem) (address : UInt32)
    (value : UInt64) : (memory.write64 address value).pages = memory.pages := rfl

attribute [local cbv_opaque] Wasm.Mem.write32 Wasm.Mem.write64
attribute [local cbv_eval] read32_write32_self read64_write64_self write32_pages
  write32_restore write64_restore_after_write32

open Lean Meta Sym in
private def skipDisjointWrite (wideRead : Bool) (e : Expr) : Sym.Simp.SimpM Sym.Simp.Result := do
  let address := e.appArg!
  let write := e.appFn!.appArg!
  let some (wideWrite, memory, written, value) :=
    (match_expr write with
    | Wasm.Mem.write32 m w v => some (false, m, w, v)
    | Wasm.Mem.write64 m w v => some (true, m, w, v)
    | _ => none) | return .rfl
  let some r := (Sym.getUInt32Value? address).run | return .rfl
  let some w := (Sym.getUInt32Value? written).run | return .rfl
  let readTail := if wideRead then 7 else 3
  let writeTail := if wideWrite then 7 else 3
  unless w.toNat + writeTail < r.toNat || r.toNat + readTail < w.toNat do
    return .rfl
  let readNat := mkApp (mkConst ``UInt32.toNat) address
  let writtenNat := mkApp (mkConst ``UInt32.toNat) written
  let before ← mkLt (mkApp2 (mkConst ``Nat.add) writtenNat (mkNatLit writeTail)) readNat
  let after ← mkLt (mkApp2 (mkConst ``Nat.add) readNat (mkNatLit readTail)) writtenNat
  let disjoint ← mkDecideProof (mkApp2 (mkConst ``Or) before after)
  let lemmaName := match wideRead, wideWrite with
    | false, false => ``read32_write32_disjoint
    | false, true => ``read32_write64_disjoint
    | true, false => ``read64_write32_disjoint
    | true, true => ``read64_write64_disjoint
  let proof ← mkAppM lemmaName #[memory, written, address, value, disjoint]
  return .step (← share (mkApp2 e.getAppFn memory address)) proof

local cbv_simproc cbv_eval reduceRead32 (Wasm.Mem.read32 _ _) := skipDisjointWrite false
local cbv_simproc cbv_eval reduceRead64 (Wasm.Mem.read64 _ _) := skipDisjointWrite true

attribute [local cbv_opaque] UInt32.toUInt64 UInt64.toUInt32
attribute [local cbv_eval] UInt32.toUInt32_toUInt64

private theorem inPlaceBudget (capacity : Nat) (room : 2 ≤ capacity)
    (budget : FitsResidentArrayBudget capacity) :
    1056 + 8 * capacity < 4294967296 := by
  simp only [FitsResidentArrayBudget, finalFrontier, finalAddress, finalCapacity,
    Nat.not_lt_of_ge room, ite_false, allocationBytes] at budget
  change 1024 + (32 + 8 * capacity) < 4294967296 at budget
  omega

private theorem capacityBound (capacity : Nat) (budget : FitsResidentArrayBudget capacity) :
    capacity < 4294967296 := by
  by_cases room : 2 ≤ capacity
  · have := inPlaceBudget capacity room budget
    omega
  · omega

@[local cbv_eval] private theorem widenWord (x : UInt32) :
    UInt64.ofNat x.toNat = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt32.toNat_toUInt64]
  have h := x.toNat_lt_size
  change x.toNat < 4294967296 at h
  omega

attribute [local cbv_eval] UInt32.ofNat_toNat

local macro "evalArray" : tactic =>
  `(tactic|
    (cbv <;>
      simp only [Option.some.injEq, Wasm.Value.i32.injEq, List.cons.injEq, eq_self, true_and,
        and_true, widenWord, UInt32.ofNat_toNat] <;> congr 1 <;> omega))

private theorem wasmSize (capacity left right : Nat) (budget : FitsResidentArrayBudget capacity) :
    CheckResult 2 capacity left right
      (Wasm.run 64 decoded 0 (decoded.initialStore (α := Unit))
        [.i32 (immediateWord right), .i32 (immediateWord left), .i32 (immediateWord capacity)] .empty) := by
  by_cases room : 2 ≤ capacity
  · have fits := inPlaceBudget capacity room budget
    by_cases needsGrow : 65536 < 1056 + 8 * capacity <;> evalArray
  · have small : capacity = 0 ∨ capacity = 1 := by omega
    rcases small with rfl | rfl <;> evalArray

private theorem wasmRead (capacity left right index fallback : Nat)
    (budget : FitsResidentArrayBudget capacity) (indexBound : index ≤ 2147483647) :
    CheckResult (readResult left right index fallback) capacity left right
      (Wasm.run 64 decoded 1 (decoded.initialStore (α := Unit))
        [.i32 (immediateWord fallback), .i32 (immediateWord index), .i32 (immediateWord right), .i32 (immediateWord left),
          .i32 (immediateWord capacity)] .empty) := by
  by_cases room : 2 ≤ capacity
  · have fits := inPlaceBudget capacity room budget
    by_cases needsGrow : 65536 < 1056 + 8 * capacity <;> evalRead index using evalArray
  · have small : capacity = 0 ∨ capacity = 1 := by omega
    rcases small with rfl | rfl <;> evalRead index using evalArray

private theorem checkedTerminates (entry : Nat) (arguments : List Wasm.Value)
    (expected capacity left right : Nat)
    (check : CheckResult expected capacity left right
      (Wasm.run 64 decoded entry (decoded.initialStore (α := Unit)) arguments .empty)) :
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) decoded entry
      decoded.initialStore arguments (ArrayResult expected capacity left right) := by
  generalize equation : Wasm.run 64 decoded entry (decoded.initialStore (α := Unit))
    arguments .empty = result at check
  cases result <;> simp only [CheckResult] at check
  exact .of_run 64 _ _ equation check

/-- Both production Array exports preserve source execution for every
immediate input in the resident allocator's wasm32 budget. -/
theorem residentArrayBoundedUniversalWasmBytes
    (capacity left right index fallback : Nat)
    (budget : FitsResidentArrayBudget capacity)
    (_leftBound : left ≤ maxImmediatePayload) (_rightBound : right ≤ maxImmediatePayload)
    (indexBound : index ≤ maxImmediatePayload) (_fallbackBound : fallback ≤ maxImmediatePayload) :
    WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] ∧
    decoded.findExport sizeEntry.toString = some 0 ∧
    decoded.findExport readEntry.toString = some 1 ∧
    (∃ observation, ExecEvaluates validationExternals
      (initialState program sizeEntry #[immediateValue capacity, immediateValue left, immediateValue right])
      observation ∧ observation.outcome = .returned (immediateValue 2) ∧
      findCell? observation.heap (finalLocation capacity) =
        some (semanticArrayCell #[immediateValue left, immediateValue right] (finalCapacity capacity))) ∧
    (∃ observation, ExecEvaluates validationExternals
      (initialState program readEntry
        #[immediateValue capacity, immediateValue left, immediateValue right, immediateValue index, immediateValue fallback])
      observation ∧ observation.outcome = .returned (immediateValue (readResult left right index fallback)) ∧
      findCell? observation.heap (finalLocation capacity) =
        some (semanticArrayCell #[immediateValue left, immediateValue right] (finalCapacity capacity))) ∧
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) decoded 0
      decoded.initialStore [.i32 (immediateWord right), .i32 (immediateWord left), .i32 (immediateWord capacity)]
      (ArrayResult 2 capacity left right) ∧
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) decoded 1
      decoded.initialStore
      [.i32 (immediateWord fallback), .i32 (immediateWord index), .i32 (immediateWord right), .i32 (immediateWord left),
        .i32 (immediateWord capacity)] (ArrayResult (readResult left right index fallback) capacity left right) := by
  have cap := capacityBound capacity budget
  exact ⟨decodedFromProduction, zeroImports, exported.1, exported.2,
    sourceSize capacity left right cap, sourceRead capacity left right index fallback cap indexBound,
    checkedTerminates _ _ _ _ _ _ (wasmSize capacity left right budget),
    checkedTerminates _ _ _ _ _ _ (wasmRead capacity left right index fallback budget indexBound)⟩

end FirBlueprint.Targets.ResidentArrayWasmBytes
