import Batteries.Tactic.OpenPrivate
import Fir.Compiler.PrimitiveHost
import Fir.Compiler.PrimitiveTable
import Fir.Wasm.Concrete.IntegerAllocationCorrectness
import Fir.Wasm.Emit.ResidentBigNumeric
import FirTalos.Binary.HelperStays
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.LinkerSameMemory
import FirTalos.Binary.LinkerNumericWords
import FirTalos.ConcreteResidentBigNumeric
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResidentNatDecision
import FirTalos.HostedExternalServiceBridge

/-!
# Resident `Nat`/`Int` decision external linking

Audits and proves end-to-end Talos Wasm execution refinement (`Wasm.TerminatesWith`
and `Linking.Operation`) plus `ResidentLinker` shipping/placement (`Kept`, `Group`,
`Still`, `Free`) for all six non-allocating `Nat`/`Int` comparison externals in
`ResidentNumeric` / `ResidentBigNumeric`:

- `Nat.decEq`, `Nat.decLt`, `Nat.decLe` (both direct `fir_big_ext_Nat_dec*` helper
  calls AND `ResidentBigNumeric.callSiteRewrites` inline call-site rewrites)
- `Int.decEq`, `Int.decLt`, `Int.decLe` (direct `fir_big_ext_Int_dec*` helper calls)

over BOTH canonical immediate tagged values AND canonical arbitrary-limb heap
`BigNat`/`BigInt` objects, matching `Fir.Compiler.Primitives.natTable` and
`Fir.Compiler.Primitives.intTable` with zero traps and unchanged memory/globals.

## Audit summary (`natTable` / `intTable` non-allocating boundary)

1. All 6 decision externals (`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`,
   `Int.decLt`, `Int.decLe`) are non-allocating and semantically exact on every
   canonical immediate and arbitrary-limb heap operand (including the `-2^30`
   small-`Int` boundary `2147483649`, zero, multi-limb magnitudes, and both
   ordinary counted and persistent heap headers). Zero semantic discrepancies
   were found against `natTable` / `intTable`.
2. `Int.decEq`, `Int.decLt`, `Int.decLe` use `retypeRawResult` (temporary
   save/store/load/restore at linear-memory scratch word `0`), requiring only
   `0 < store.mem.pages` (automatic from `ResidentMemoryRel` + `FrontierInvariant`
   + `0 < heapCursor`) and restoring `store.mem` byte-for-byte on return.
3. Other `natTable`/`intTable` operations are allocating in general:
   - `Int.natAbs` allocates a heap `Natural` for every `|i| > 2^31 - 1`.
   - `Nat.log2` (`ResidentNatShift.log2Function`) calls `makeNatural` and allocates
     a 1-limb `Natural` whenever `limbCount > 2^25` (`log2 n ≥ 2^31`, which fits
     in ~268 MB of Wasm32 linear memory).
-/

set_option autoImplicit false

namespace FirTalos.Linking.NatDecision

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.LeanIR Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps

open private u32 valueParam leftParam rightParam flavorParam leftFlavorParam rightFlavorParam
  indexParam countLocal leftCountLocal rightCountLocal scaledLocal rawLocal savedScratchLocal
  decisionResultLocal leftLowLocal leftHighLocal rightLowLocal rightHighLocal
  compareLocal leftSignLocal rightSignLocal compareAtLoop
  equalsConst trapWhenTrue trapUnlessTrue load32 requireHeapAddress scale8 limbAddress
  dynamicLimbLoad requireOrdinaryOrPersistent requireReservedZero loadTopLow loadTopHigh
  requireTopNonzero requireCanonicalIntegerOneLimb integerHeapValidation integerLimbFunction
  loadMagnitude retypeRawResult retypeDecisionResult immediateNaturalDecision
  checkedNaturalDecision naturalDecisionBody naturalDecisionLocals decisionResultLocals
  from Fir.Wasm.Emit.ResidentBigNumeric

open private equalsConstProgram loadHeaderProgram requireOrdinaryOrPersistentProgram
  from FirTalos.ConcreteResidentBigNumeric

private theorem ifTrue {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem ifFalse {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

export FirTalos.Linking.NumericWords
  (DecisionKind IntegerValidatorAdmission IntegerValidatorAdmission.headerOwned
   NaturalValidatorAdmission.of_mirrors IntegerValidatorAdmission.of_mirrors
   IntegerValidatorAdmission.topLimb IntegerValidatorAdmission.oneLimb_exceeds_smallInt
   NatWordRel NatWordRel.immediate NatWordRel.heap NatWordRel.rec NatWordRel.casesOn
   IntWordRel IntWordRel.immediate IntWordRel.heap IntWordRel.rec IntWordRel.casesOn
   integerSign_lt_two cmpCode limbLow limbHigh limb_toNat_decomp limb_lt_iff_parts limb_eq_iff_parts
   naturalLimbsValue_lt_pow naturalLimbsValue_ge_of_last_ne_zero naturalLimbs_length_lt_imp_lt
   prefixValue prefixValue_full naturalLimbsValue_append prefixValue_succ cmpCode_prefix_step
   cmpCode_prefix_zero immediate_word_odd immediate_word_shr1 immediate_nat_limbs immediate_int_limbs
   immediate_int_sign immediate_int_magnitude pages_pos_of_frontier readUInt64_to_parts
   CompareCoreInstalled NatDecisionCoreInstalled IntDecisionCoreInstalled DecisionCoreInstalled
   DecisionCoreInstalled.toIntDecisionCoreInstalled terminatesWith_validateNatural_immediate
   terminatesWith_validateNatural terminatesWith_naturalCount terminatesWith_naturalLimb_immediate
   terminatesWith_naturalLimb terminatesWith_integerCount terminatesWith_integerSign
   terminatesWith_integerLimb terminatesWith_validateInteger MagWordRel MagWordRel.ofNat MagWordRel.ofInt
   MagWordRel.limbs_length_lt_u32 terminatesWith_magnitudeCount terminatesWith_magnitudeLimb
   terminatesWith_compareAt terminatesWith_compare)

/-- Exact boolean result of a `Nat` decision operation. -/
def natDecisionBool : DecisionKind → Nat → Nat → Bool
  | .eq, x, y => decide (x = y)
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)

/-- Exact boolean result of an `Int` decision operation. -/
def intDecisionBool : DecisionKind → Int → Int → Bool
  | .eq, x, y => decide (x = y)
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)

/-- Exact Wasm `i32` return lane (`1` for `true`, `0` for `false`). -/
def boolWord (b : Bool) : UInt32 := if b then 1 else 0

/-- Source declaration name for each `Nat` decision kind. -/
def natDecisionDecl : DecisionKind → Name
  | .eq => ``Nat.decEq
  | .lt => ``Nat.decLt
  | .le => ``Nat.decLe

/-- Source declaration name for each `Int` decision kind. -/
def intDecisionDecl : DecisionKind → Name
  | .eq => ``Int.decEq
  | .lt => ``Int.decLt
  | .le => ``Int.decLe

/-- Generated `ResidentBigNumeric` function for each `Nat` decision kind. -/
def natDecisionFunction : DecisionKind → Fir.Wasm.Function
  | .eq => ResidentBigNumeric.natDecEqFunction
  | .lt => ResidentBigNumeric.natDecLtFunction
  | .le => ResidentBigNumeric.natDecLeFunction

/-- Generated `ResidentBigNumeric` function for each `Int` decision kind. -/
def intDecisionFunction : DecisionKind → Fir.Wasm.Function
  | .eq => ResidentBigNumeric.intDecEqFunction
  | .lt => ResidentBigNumeric.intDecLtFunction
  | .le => ResidentBigNumeric.intDecLeFunction

/-- `natTable` agrees identically with `natDecisionBool` on canonical `Leaf.give` inputs. -/
theorem natTable_decision (kind : DecisionKind) (x y : Nat) :
    (natTable (natDecisionDecl kind)).bind (· [Leaf.give x, Leaf.give y]) =
      some (.scalar (.uint8 (if natDecisionBool kind x y then 1 else 0))) := by
  cases kind <;>
    simp only [natTable, natDecisionDecl, natDecisionBool, Option.bind_some] <;>
    rw [fn2_give] <;>
    rfl

/-- `intTable` agrees identically with `intDecisionBool` on canonical `Leaf.give` inputs. -/
theorem intTable_decision (kind : DecisionKind) (x y : Int) :
    (intTable (intDecisionDecl kind)).bind (· [Leaf.give x, Leaf.give y]) =
      some (.scalar (.uint8 (if intDecisionBool kind x y then 1 else 0))) := by
  cases kind <;>
    simp only [intTable, intDecisionDecl, intDecisionBool, Option.bind_some] <;>
    rw [fn2_give] <;>
    rfl

/-! ### 1a. Pure arithmetic & limb-comparison lemmas -/

theorem cmpCode_natDecision (kind : DecisionKind) (a b : Nat) :
    (match kind with
     | .eq => if cmpCode a b = 0 then (1 : UInt32) else 0
     | .lt => if cmpCode a b = 1 then 1 else 0
     | .le => if cmpCode a b < 2 then 1 else 0) =
      boolWord (natDecisionBool kind a b) := by
  cases kind <;> unfold cmpCode natDecisionBool boolWord
  · by_cases hEq : a = b
    · simp [hEq]
    · by_cases hLt : a < b <;> simp [hEq, hLt]
  · by_cases hEq : a = b
    · subst hEq; simp
    · by_cases hLt : a < b <;> simp [hEq, hLt]
  · by_cases hEq : a = b
    · subst hEq; simp
    · by_cases hLt : a < b
      · simp [hEq, hLt, Nat.le_of_lt hLt]
      · have hNotLe : ¬ a ≤ b := by omega
        simp [hEq, hLt, hNotLe]

theorem int_eq_decision_word (x y : Int) :
    ((if cmpCode (integerMagnitude x) (integerMagnitude y) = 0 then (1 : UInt32) else 0) &&&
      (if integerSign x = integerSign y then 1 else 0)) =
      boolWord (intDecisionBool .eq x y) := by
  unfold cmpCode intDecisionBool boolWord
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      by_cases h : a = b
      · subst h; simp [integerSign, integerMagnitude]
      · by_cases hLt : a < b <;> simp [integerSign, integerMagnitude, h, hLt]
    | negSucc b =>
      simp only [integerSign, integerMagnitude]
      have hNe : (0 : UInt32) ≠ 1 := by decide
      simp [hNe]
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [integerSign, integerMagnitude]
      have hNe : (1 : UInt32) ≠ 0 := by decide
      simp [hNe]
    | negSucc b =>
      by_cases h : a = b
      · subst h; simp [integerSign, integerMagnitude]
      · have hNe1 : a + 1 ≠ b + 1 := by omega
        by_cases hLt : a + 1 < b + 1 <;> simp [integerSign, integerMagnitude, h,hLt]

theorem int_lt_decision_word (x y : Int) :
    (if integerSign x = integerSign y then
       if integerSign x ≠ 0 then
         if cmpCode (integerMagnitude x) (integerMagnitude y) = 2 then (1 : UInt32) else 0
       else
         if cmpCode (integerMagnitude x) (integerMagnitude y) = 1 then 1 else 0
     else integerSign x) =
      boolWord (intDecisionBool .lt x y) := by
  unfold cmpCode intDecisionBool boolWord
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      by_cases hEq : a = b
      · subst hEq; simp [integerSign, integerMagnitude]
      · by_cases hLt : a < b <;> simp [integerSign, integerMagnitude, hEq, hLt]
    | negSucc b =>
      have hNot : ¬ Int.ofNat a < Int.negSucc b := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      simp only [integerSign, decide_eq_false hNot]; rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have hLt : Int.negSucc a < Int.ofNat b := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      simp only [integerSign, decide_eq_true hLt]; rfl
    | negSucc b =>
      by_cases hEq : a = b
      · subst hEq; simp [integerSign, integerMagnitude]
      · have hNe1 : a + 1 ≠ b + 1 := by omega
        by_cases hLt : a + 1 < b + 1
        · have hNot : ¬ Int.negSucc a < Int.negSucc b := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          simp only [integerSign, integerMagnitude, hNe1, hLt, decide_eq_false hNot, ↓reduceIte]; rfl
        · have hYes : Int.negSucc a < Int.negSucc b := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          simp only [integerSign, integerMagnitude, hNe1, hLt, decide_eq_true hYes, ↓reduceIte]; rfl

theorem int_le_decision_word (x y : Int) :
    (if integerSign x = integerSign y then
       if integerSign x ≠ 0 then
         if (if cmpCode (integerMagnitude x) (integerMagnitude y) = 1 then (1 : UInt32) else 0) = 0 then 1 else 0
       else
         if cmpCode (integerMagnitude x) (integerMagnitude y) < 2 then 1 else 0
     else integerSign x) =
      boolWord (intDecisionBool .le x y) := by
  unfold cmpCode intDecisionBool boolWord
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      by_cases hEq : a = b
      · subst hEq; simp [integerSign, integerMagnitude]
      · by_cases hLt : a < b
        · have hLe : Int.ofNat a ≤ Int.ofNat b := by
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          simp only [integerSign, integerMagnitude, hEq, hLt, decide_eq_true hLe, ↓reduceIte]; rfl
        · have hNotLe : ¬ Int.ofNat a ≤ Int.ofNat b := by
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          simp only [integerSign, integerMagnitude, hEq, hLt, decide_eq_false hNotLe, ↓reduceIte]; rfl
    | negSucc b =>
      have hNot : ¬ Int.ofNat a ≤ Int.negSucc b := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      simp only [integerSign, decide_eq_false hNot]; rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have hLe : Int.negSucc a ≤ Int.ofNat b := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      simp only [integerSign, decide_eq_true hLe]; rfl
    | negSucc b =>
      by_cases hEq : a = b
      · subst hEq; simp [integerSign, integerMagnitude]
      · have hNe1 : a + 1 ≠ b + 1 := by omega
        by_cases hLt : a + 1 < b + 1
        · have hNot : ¬ Int.negSucc a ≤ Int.negSucc b := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          simp only [integerSign, integerMagnitude, hNe1, hLt, decide_eq_false hNot, ↓reduceIte]; rfl
        · have hYes : Int.negSucc a ≤ Int.negSucc b := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          simp only [integerSign, integerMagnitude, hNe1, hLt, decide_eq_true hYes, ↓reduceIte]; rfl

theorem immediate_nat_decision_eq_semantic (kind : DecisionKind) (a b : Nat)
    (ha : a ≤ Fir.LeanIR.Impure.maxTaggedPayload)
    (hb : b ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    let wa := UInt32.ofNat (Word32.encodeImmediate a ha).value
    let wb := UInt32.ofNat (Word32.encodeImmediate b hb).value
    (match kind with
     | .eq => if wa = wb then (1 : UInt32) else 0
     | .lt => if wa < wb then 1 else 0
     | .le => if wa ≤ wb then 1 else 0) = boolWord (natDecisionBool kind a b) := by
  intro wa wb
  have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have hWaV : (Word32.encodeImmediate a ha).value = a * 2 + 1 := rfl
  have hWbV : (Word32.encodeImmediate b hb).value = b * 2 + 1 := rfl
  have hWa : wa.toNat = a * 2 + 1 := by
    simp only [wa, hWaV]; exact UInt32.toNat_ofNat_of_lt' (by omega)
  have hWb : wb.toNat = b * 2 + 1 := by
    simp only [wb, hWbV]; exact UInt32.toNat_ofNat_of_lt' (by omega)
  cases kind <;> simp only [natDecisionBool, boolWord, UInt32.ext_iff, UInt32.lt_iff_toNat_lt,
    UInt32.le_iff_toNat_le, hWa, hWb]
  · by_cases h : a = b <;> simp [h]
  · by_cases h : a < b <;> simp [h]
  · by_cases h : a ≤ b <;> simp [h]

/-! ## 3. Top-level `*_runs` and `Linking.Operation` for all 6 `Nat`/`Int` decisions -/

/-! ### 3a. `Nat.decEq`, `Nat.decLt`, `Nat.decLe` (`natDecision_runs`) -/

private def natDecisionFallbackProgram (validateNatIdx compareIdx : Nat) (kind : DecisionKind) :
    Wasm.Program :=
  [.localGet 0, .call validateNatIdx,
   .localGet 1, .call validateNatIdx,
   .localGet 0, .const 0, .localGet 1, .const 0, .call compareIdx, .localSet 3] ++
  (match kind with
   | .eq => [.localGet 3, .const 0, .eq]
   | .lt => [.localGet 3, .const 1, .eq]
   | .le => [.localGet 3, .const 2, .ltU]) ++
  [.localSet 2]

private def natDecisionProgram (validateNatIdx compareIdx : Nat) (kind : DecisionKind) :
    Wasm.Program :=
  ResidentPrimitives.immediateNaturalPairDispatch 0 1
    (ResidentNatDecision.immediateDecisionProgram kind 0 1 2)
    (natDecisionFallbackProgram validateNatIdx compareIdx kind) ++
  ResidentNatDecision.decisionResultProgram 2

set_option maxRecDepth 12000 in
private theorem instructions_natDecision {sm : Fir.Wasm.Module}
    {validateNatIdx compareIdx : Nat} (kind : DecisionKind)
    (hVN : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some validateNatIdx)
    (hCmp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareName) = some compareIdx) :
    FirTalos.instructions sm (natDecisionFunction kind) [] (natDecisionFunction kind).body =
      .ok (natDecisionProgram validateNatIdx compareIdx kind) := by
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rawLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] compareLocal = some 3 := by decide
  cases kind <;>
    simp [natDecisionFunction, ResidentBigNumeric.natDecEqFunction,
      ResidentBigNumeric.natDecLtFunction, ResidentBigNumeric.natDecLeFunction,
      naturalDecisionBody, naturalDecisionLocals, ResidentBigNumeric.withImmediateNaturalPair,
      ResidentBigNumeric.bothImmediateNaturals, immediateNaturalDecision,
      checkedNaturalDecision, retypeDecisionResult, natDecisionProgram,
      natDecisionFallbackProgram, ResidentPrimitives.immediateNaturalPairDispatch,
      ResidentPrimitives.immediateNaturalPairTest,
      ResidentNatDecision.immediateDecisionProgram, ResidentPrimitives.immediateNaturalDecision,
      ResidentNatDecision.decisionResultProgram,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, hVN, hCmp,
      Bind.bind, Except.bind, pure, Except.pure]

/-- Executing any of `ResidentBigNumeric.natDecEqFunction`, `natDecLtFunction`,
`natDecLeFunction` on canonical `NatWordRel`-related operands (immediate or
arbitrary-limb heap `BigNat`) terminates deterministically, preserves memory and
globals (`final = store`), and returns `boolWord (natDecisionBool kind x y)`. -/
theorem natDecision_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatDecisionCoreInstalled sm n) {kind : DecisionKind}
    {g : Wasm.Function} {i : Nat} {s : MemoryState} {store : Wasm.Store host}
    {lw rw : UInt32} {x y : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (lRel : NatWordRel s lw x) (rRel : NatWordRel s rw y) :
    TerminatesWith env n i store (.i32 rw :: .i32 lw :: tail)
      (fun final values =>
        final = store ∧ values = .i32 (boolWord (natDecisionBool kind x y)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact adapted
    (instructions_natDecision kind core.validateNaturalAt core.compareAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  have hP : g.params.length = 2 := by rw [paramsEq]; cases kind <;> rfl
  have hL : g.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [localsEq]; cases kind <;> rfl
  have hR : g.results.length = 1 := by rw [resultsEq]; cases kind <;> rfl
  have hSuffix : ∀ (c : UInt32) (res : UInt32), res = boolWord (natDecisionBool kind x y) →
      Wasm.wp n (ResidentNatDecision.decisionResultProgram 2 ++
          FirTalos.functionTerminal sm (natDecisionFunction kind))
        (FirTalos.Correctness.FunctionBodyPost g (.i32 rw :: .i32 lw :: tail)
          (fun final values =>
            final = store ∧ values = .i32 (boolWord (natDecisionBool kind x y)) :: tail))
        store ⟨[.i32 lw, .i32 rw], [.i32 res, .i32 c], []⟩ env := by
    rintro c res rfl
    simp only [ResidentNatDecision.decisionResultProgram, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons]
    change Wasm.wp n (ResidentPrimitives.unsignedI32RoundTrip ++
        (.ret :: FirTalos.functionTerminal sm (natDecisionFunction kind))) _ store _ env
    apply ResidentPrimitives.wp_unsignedI32RoundTrip
      (locals := ⟨[.i32 lw, .i32 rw], [.i32 (boolWord (natDecisionBool kind x y)), .i32 c], []⟩)
      (tail := [])
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  unfold natDecisionProgram ResidentPrimitives.immediateNaturalPairDispatch
    ResidentPrimitives.immediateNaturalPairTest
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons,
   List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hBoth : ((1 &&& rw) &&& (1 &&& lw)) ≠ 0
  · rw [ifTrue hBoth]
    cases lRel with
    | heap addr _ hdr adm =>
      have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead).1
      rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth
      simp at hBoth
    | immediate x hx =>
      cases rRel with
      | heap addr _ hdr adm =>
        have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead).1
        rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth
        simp at hBoth
      | immediate y hy =>
        have hImm := immediate_nat_decision_eq_semantic kind x y hx hy
        dsimp only at hImm
        cases kind <;>
          simp only [ResidentNatDecision.immediateDecisionProgram,
            ResidentPrimitives.immediateNaturalDecision, List.cons_append, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eq_cons, Wasm.wp_ltU_cons,
            Wasm.wp_leU_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,

           Wasm.wp_nil, List.take_zero, List.drop_zero]
        · exact hSuffix 0 _ hImm
        · exact hSuffix 0 _ hImm
        · exact hSuffix 0 _ hImm
  · rw [ifFalse hBoth]
    unfold natDecisionFallbackProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

      List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons]
    apply Wasm.wp_call_tw (terminatesWith_compare core.toCompareCoreInstalled memRel (MagWordRel.ofNat lRel) (MagWordRel.ofNat rRel))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    have hCmpDec := cmpCode_natDecision kind x y
    cases kind <;>
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,


       Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_ltU_cons,
        Wasm.wp_localSet_cons, Wasm.Locals.set?,

        Wasm.wp_nil, List.take_zero, List.drop_zero]
    · exact hSuffix _ _ hCmpDec
    · exact hSuffix _ _ hCmpDec
    · exact hSuffix _ _ hCmpDec

private theorem wp_retypeRaw_append
    {α : Type} {module : Wasm.Module} {env : Wasm.HostEnv α}
    {Q : Wasm.Assertion α} {store : Wasm.Store α}
    {initial afterRaw afterSaved afterResult : Wasm.Locals}
    {rawIndex savedIndex resultIndex : Nat} {rawValue : UInt32}
    {tail : List Value} {rest : Wasm.Program}
    (pagesPositive : 0 < store.mem.pages)
    (rawNeSaved : rawIndex ≠ savedIndex)
    (savedNeResult : savedIndex ≠ resultIndex)
    (rawSet :
      ({ initial with values := .i32 rawValue :: tail }).set?
          rawIndex (.i32 rawValue) = some afterRaw)
    (savedSet :
      ({ afterRaw with values := .i32 (store.mem.read32 0) :: tail }).set?
          savedIndex (.i32 (store.mem.read32 0)) = some afterSaved)
    (resultSet :
      ({ afterSaved with values := .i32 rawValue :: tail }).set?
          resultIndex (.i32 rawValue) = some afterResult)
    (returned : Q (.Return store (.i32 rawValue :: tail))) :
    Wasm.wp module
      (ResidentNat.retypeRawObjectResultProgram rawIndex savedIndex resultIndex ++ rest) Q store
      { initial with values := .i32 rawValue :: tail } env := by
  have scratchInBounds :
      ¬((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > store.mem.pages * 65536) := by
    simp; omega
  have scratchAfterWriteInBounds :
      ¬((0 : UInt32).toNat + (0 : UInt32).toNat + 4 >
        (store.mem.write32 0 rawValue).pages * 65536) := by
    simpa [Wasm.Mem.write32] using scratchInBounds
  have rawUpdate := FirTalos.Correctness.localUpdate_of_set? rawSet
  have savedUpdate := FirTalos.Correctness.localUpdate_of_set? savedSet
  have resultUpdate := FirTalos.Correctness.localUpdate_of_set? resultSet
  have rawGet : ({ afterSaved with values := .i32 0 :: tail }).get rawIndex =
      some (.i32 rawValue) := by
    simpa using (savedUpdate.2 rawNeSaved).trans rawUpdate.1
  have savedGet : ({ afterResult with values := .i32 0 :: tail }).get savedIndex =
      some (.i32 (store.mem.read32 0)) := by
    simpa using (resultUpdate.2 savedNeResult).trans savedUpdate.1
  have resultGet : ({ afterResult with values := tail }).get resultIndex =
      some (.i32 rawValue) := by
    simpa using resultUpdate.1
  unfold ResidentNat.retypeRawObjectResultProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localSet_cons, rawSet,
    Wasm.wp_const_cons, Wasm.wp_load32_cons, UInt32.add_zero, scratchInBounds, ↓reduceIte,
    Wasm.wp_localGet_cons, savedSet, rawGet, Wasm.wp_store32_cons, scratchAfterWriteInBounds,
    ResidentMemoryRel.read32_write32_self, resultSet, savedGet, resultGet, Wasm.wp_ret_cons]
  simpa only [ResidentMemoryRel.write32_restore] using returned

/-! ### 3b. `Int.decEq`, `Int.decLt`, `Int.decLe` (`intDecision_runs`) -/

private def intDecEqProgram (validateIntIdx intSignIdx compareIdx : Nat) : Wasm.Program := [
  .localGet 0, .call validateIntIdx,
  .localGet 1, .call validateIntIdx,
  .localGet 0, .call intSignIdx, .localSet 5,
  .localGet 1, .call intSignIdx, .localSet 6,
  .localGet 0, .const 1, .localGet 1, .const 1, .call compareIdx, .localSet 7,
  .localGet 5, .localGet 6, .eq,
  .localGet 7, .eqz, .and] ++
  ResidentNat.retypeRawObjectResultProgram 2 3 4

private def intDecLtProgram (validateIntIdx intSignIdx compareIdx : Nat) : Wasm.Program := [
  .localGet 0, .call validateIntIdx,
  .localGet 1, .call validateIntIdx,
  .localGet 0, .call intSignIdx, .localSet 5,
  .localGet 1, .call intSignIdx, .localSet 6,
  .localGet 5, .localGet 6, .eq,
  .iff 0 0
    [.localGet 0, .const 1, .localGet 1, .const 1, .call compareIdx, .localSet 7,
      .localGet 5,
      .iff 0 0
        [.localGet 7, .const 2, .eq, .localSet 2]
        [.localGet 7, .const 1, .eq, .localSet 2]]
    [.localGet 5, .localSet 2],
  .localGet 2] ++
  ResidentNat.retypeRawObjectResultProgram 2 3 4

private def intDecLeProgram (validateIntIdx intSignIdx compareIdx : Nat) : Wasm.Program := [
  .localGet 0, .call validateIntIdx,
  .localGet 1, .call validateIntIdx,
  .localGet 0, .call intSignIdx, .localSet 5,
  .localGet 1, .call intSignIdx, .localSet 6,
  .localGet 5, .localGet 6, .eq,
  .iff 0 0
    [.localGet 0, .const 1, .localGet 1, .const 1, .call compareIdx, .localSet 7,
      .localGet 5,
      .iff 0 0
        [.localGet 7, .const 1, .eq, .eqz, .localSet 2]
        [.localGet 7, .const 2, .ltU, .localSet 2]]
    [.localGet 5, .localSet 2],
  .localGet 2] ++
  ResidentNat.retypeRawObjectResultProgram 2 3 4

private def intDecisionProgram (validateIntIdx intSignIdx compareIdx : Nat) :
    DecisionKind → Wasm.Program
  | .eq => intDecEqProgram validateIntIdx intSignIdx compareIdx
  | .lt => intDecLtProgram validateIntIdx intSignIdx compareIdx
  | .le => intDecLeProgram validateIntIdx intSignIdx compareIdx

set_option maxRecDepth 16000 in
private theorem instructions_intDecision {sm : Fir.Wasm.Module}
    {validateIntIdx intSignIdx compareIdx : Nat} (kind : DecisionKind)
    (hVI : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateIntegerName) = some validateIntIdx)
    (hIS : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerSignName) = some intSignIdx)
    (hCmp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareName) = some compareIdx) :
    FirTalos.instructions sm (intDecisionFunction kind) [] (intDecisionFunction kind).body =
      .ok (intDecisionProgram validateIntIdx intSignIdx compareIdx kind) := by
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rawLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] savedScratchLocal = some 3 := by decide
  have h4 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] decisionResultLocal = some 4 := by decide
  have h5 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] leftSignLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rightSignLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] compareLocal = some 7 := by decide
  cases kind <;>
    simp [intDecisionFunction, ResidentBigNumeric.intDecEqFunction,
      ResidentBigNumeric.intDecLtFunction, ResidentBigNumeric.intDecLeFunction,
      retypeRawResult, decisionResultLocals, intDecisionProgram,
      intDecEqProgram, intDecLtProgram, intDecLeProgram,
      ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, h4, h5, h6, h7,
      hVI, hIS, hCmp, Bind.bind, Except.bind, pure, Except.pure]

/-- Executing any of `ResidentBigNumeric.intDecEqFunction`, `intDecLtFunction`,
`intDecLeFunction` on canonical `IntWordRel`-related operands (immediate or
arbitrary-limb heap `BigInt`, with `0 < store.mem.pages` for scratch retype)
terminates deterministically, restores linear memory byte-for-byte (`final = store`),
and returns `boolWord (intDecisionBool kind x y)`. -/
theorem intDecision_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntDecisionCoreInstalled sm n) {kind : DecisionKind}
    {g : Wasm.Function} {i : Nat} {s : MemoryState} {store : Wasm.Store host}
    {lw rw : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (pagesPos : 0 < store.mem.pages)
    (adapted : FirTalos.function sm (intDecisionFunction kind) = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y) :
    TerminatesWith env n i store (.i32 rw :: .i32 lw :: tail)
      (fun final values =>
        final = store ∧ values = .i32 (boolWord (intDecisionBool kind x y)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact adapted
    (instructions_intDecision kind core.validateIntegerAt core.integerSignAt core.compareAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  have hP : g.params.length = 2 := by rw [paramsEq]; cases kind <;> rfl
  have hL : g.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; cases kind <;> rfl
  have hR : g.results.length = 1 := by rw [resultsEq]; cases kind <;> rfl
  have hRetype : ∀ (l2 l3 l4 l5 l6 l7 rawVal : UInt32),
      rawVal = boolWord (intDecisionBool kind x y) →
      Wasm.wp n (ResidentNat.retypeRawObjectResultProgram 2 3 4 ++
          FirTalos.functionTerminal sm (intDecisionFunction kind))
        (FirTalos.Correctness.FunctionBodyPost g (.i32 rw :: .i32 lw :: tail)
          (fun final values =>
            final = store ∧ values = .i32 (boolWord (intDecisionBool kind x y)) :: tail))
        store ⟨[.i32 lw, .i32 rw], [.i32 l2, .i32 l3, .i32 l4, .i32 l5, .i32 l6, .i32 l7], [.i32 rawVal]⟩ env := by
    rintro l2 l3 l4 l5 l6 l7 rawVal rfl
    apply wp_retypeRaw_append
      (module := n) (env := env) (store := store)
      (initial := ⟨[.i32 lw, .i32 rw], [.i32 l2, .i32 l3, .i32 l4, .i32 l5, .i32 l6, .i32 l7], []⟩)
      (rawIndex := 2) (savedIndex := 3) (resultIndex := 4)
      (rawValue := boolWord (intDecisionBool kind x y)) (tail := [])
      pagesPos (by decide) (by decide)
      (by simp [Wasm.Locals.set?]; rfl) (by simp [Wasm.Locals.set?]; rfl) (by simp [Wasm.Locals.set?]; rfl)
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  cases kind with
  | eq =>
    unfold intDecisionProgram intDecEqProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,

     Wasm.wp_const_cons]
    apply Wasm.wp_call_tw (terminatesWith_compare core.toCompareCoreInstalled memRel (MagWordRel.ofInt lRel) (MagWordRel.ofInt rRel))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,



      Wasm.wp_eq_cons, Wasm.wp_eqz_cons, Wasm.wp_and_cons]
    exact hRetype _ _ _ _ _ _ _ (int_eq_decision_word x y)
  | lt =>
    unfold intDecisionProgram intDecLtProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,


     Wasm.wp_eq_cons]
    have hDec := int_lt_decision_word x y
    apply Wasm.wp_iff_cons rfl
    by_cases hSign : integerSign x = integerSign y
    · rw [ifTrue hSign] at hDec ⊢
      rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (terminatesWith_compare core.toCompareCoreInstalled memRel (MagWordRel.ofInt lRel) (MagWordRel.ofInt rRel))
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

       List.set_cons_succ]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
      apply Wasm.wp_iff_cons rfl
      by_cases hNeg : integerSign x ≠ 0
      · rw [ifTrue hNeg] at hDec ⊢
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

          List.getElem?_cons_succ,Wasm.wp_const_cons, Wasm.wp_eq_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?,
         Wasm.wp_nil]
        exact hRetype _ _ _ _ _ _ _ hDec
      · rw [ifFalse hNeg] at hDec ⊢
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

          List.getElem?_cons_succ,Wasm.wp_const_cons, Wasm.wp_eq_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?,
         Wasm.wp_nil]
        exact hRetype _ _ _ _ _ _ _ hDec
    · rw [ifFalse hSign] at hDec ⊢
      rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

        List.getElem?_cons_succ,
        Wasm.wp_localSet_cons, Wasm.Locals.set?,
       Wasm.wp_nil]
      exact hRetype _ _ _ _ _ _ _ hDec
  | le =>
    unfold intDecisionProgram intDecLeProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,


     Wasm.wp_eq_cons]
    have hDec := int_le_decision_word x y
    apply Wasm.wp_iff_cons rfl
    by_cases hSign : integerSign x = integerSign y
    · rw [ifTrue hSign] at hDec ⊢
      rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (terminatesWith_compare core.toCompareCoreInstalled memRel (MagWordRel.ofInt lRel) (MagWordRel.ofInt rRel))
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

       List.set_cons_succ]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
      apply Wasm.wp_iff_cons rfl
      by_cases hNeg : integerSign x ≠ 0
      · rw [ifTrue hNeg] at hDec ⊢
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

          List.getElem?_cons_succ,Wasm.wp_const_cons, Wasm.wp_eq_cons,
          Wasm.wp_eqz_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,

         Wasm.wp_nil]
        exact hRetype _ _ _ _ _ _ _ hDec
      · rw [ifFalse hNeg] at hDec ⊢
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

          List.getElem?_cons_succ,Wasm.wp_const_cons, Wasm.wp_ltU_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?,
         Wasm.wp_nil]
        exact hRetype _ _ _ _ _ _ _ hDec
    · rw [ifFalse hSign] at hDec ⊢
      rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

        List.getElem?_cons_succ,
        Wasm.wp_localSet_cons, Wasm.Locals.set?,
       Wasm.wp_nil]
      exact hRetype _ _ _ _ _ _ _ hDec

/-! ### 3c. `Linking.Operation` for all 6 decisions (direct call + inline Nat call-site rewrite) -/

/-- Specification of a hosted external `HostFn Host` implementing `natTable (natDecisionDecl kind)`
on canonical `NatWordRel` arguments (preserving store up to `clearFailure` or any `R`-preserving
metadata step). -/
def NatDecisionHostSpec (R : Store Host → Store Unit → Prop)
    (kind : DecisionKind) (hf : HostFn Host) : Prop :=
  ∀ {a a' : Store Host} {b : Store Unit} {args vs : List Value},
    R a b → hf.invoke a args = .Return vs a' →
    ∃ lw rw x y,
      args = [.i32 lw, .i32 rw] ∧
      NatWordRel a.host.runtime.heap lw x ∧
      NatWordRel a.host.runtime.heap rw y ∧
      vs = [.i32 (boolWord (natDecisionBool kind x y))] ∧
      R a' b

/-- Specification of a hosted external `HostFn Host` implementing `intTable (intDecisionDecl kind)`
on canonical `IntWordRel` arguments. -/
def IntDecisionHostSpec (R : Store Host → Store Unit → Prop)
    (kind : DecisionKind) (hf : HostFn Host) : Prop :=
  ∀ {a a' : Store Host} {b : Store Unit} {args vs : List Value},
    R a b → hf.invoke a args = .Return vs a' →
    ∃ lw rw x y,
      args = [.i32 lw, .i32 rw] ∧
      IntWordRel a.host.runtime.heap lw x ∧
      IntWordRel a.host.runtime.heap rw y ∧
      vs = [.i32 (boolWord (intDecisionBool kind x y))] ∧
      R a' b

/-- Direct-call `Linking.Operation` for `Nat.decEq`, `Nat.decLt`, and `Nat.decLe`
(`ResidentBigNumeric.natDecEqFunction` / `natDecLtFunction` / `natDecLeFunction`). -/
theorem operation_natDecision {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i : Nat} {kind : DecisionKind} {imp : ImportDecl} {hf : HostFn Host}
    {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (spec : NatDecisionHostSpec R kind hf)
    (fault : ReadFault R ends hf)
    (closed : n.imports = []) (emitted : Emitted n)
    (core : NatDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some hf) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  obtain ⟨lw, rw, x, y, rfl, hL, hR, rfl, rel'⟩ := spec rel ran
  refine .inl ?_
  have hRuns := natDecision_runs (env := {}) core (kind := kind) (g := g) (i := i) (tail := tail)
    (memory rel) adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, rel'⟩
  simp [hOut, resultsLen]

/-- Direct-call `Linking.Operation` for `Int.decEq`, `Int.decLt`, and `Int.decLe`
(`ResidentBigNumeric.intDecEqFunction` / `intDecLtFunction` / `intDecLeFunction`). -/
theorem operation_intDecision {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i : Nat} {kind : DecisionKind} {imp : ImportDecl} {hf : HostFn Host}
    {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (pages : ∀ {a b}, R a b → 0 < b.mem.pages)
    (spec : IntDecisionHostSpec R kind hf)
    (fault : ReadFault R ends hf)
    (closed : n.imports = []) (emitted : Emitted n)
    (core : IntDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (intDecisionFunction kind) = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some hf) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  obtain ⟨lw, rw, x, y, rfl, hL, hR, rfl, rel'⟩ := spec rel ran
  refine .inl ?_
  have hRuns := intDecision_runs (env := {}) core (kind := kind) (g := g) (i := i) (tail := tail)
    (memory rel) (pages rel) adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, rel'⟩
  simp [hOut, resultsLen]

/-- Adapted Talos program for `ResidentBigNumeric.natDecisionCallSiteBody` in a caller
with 3 scratch locals `(leftIdx, rightIdx, resIdx)` and fallback helper index `fallbackIdx`. -/
def natDecisionCallSiteProgram (fallbackIdx leftIdx rightIdx resIdx : Nat)
    (kind : DecisionKind) : Wasm.Program := [
  .localSet rightIdx,
  .localSet leftIdx,
  .localGet leftIdx, .const 1, .and,
  .localGet rightIdx, .const 1, .and,
  .and,
  .iff 0 0
    [.localGet leftIdx, .localGet rightIdx,
      (match kind with | .eq => .eq | .lt => .ltU | .le => .leU),
      .extendUI32, .wrapI64, .localSet resIdx]
    [.localGet leftIdx, .localGet rightIdx, .call fallbackIdx, .localSet resIdx],
  .localGet resIdx]

private theorem walk_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {depth : Nat} {b : Store Unit} {x y z : StructuredWasmState Unit}
    (step : StructuredWasmStep n {} x y) (hStore : y.store = b)
    (rest : Walk n (Quiet view depth b) (Quiet view depth b) y z) :
    Walk n (Quiet view depth b) (Quiet view depth b) x z :=
  .before step (.inr (congrArg view hStore)) rest

private theorem walk_call_same {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b : Store Unit} {i fuel : Nat} {s : Locals} {vs' : List Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (closed : n.imports = []) (emitted : Emitted n)
    (ran : Wasm.run fuel n i b s.values {} = .Success vs' b) :
    Walk n (Quiet view (Binary.Endless.callDepth frames) b)
      (Quiet view (Binary.Endless.callDepth frames) b)
      ⟨b, .running s (.call i :: rest), frames⟩
      ⟨b, .running { s with values := vs' } rest, frames⟩ := by
  obtain ⟨count, path⟩ := run_steps (rest := []) (frames := []) emitted ran
  generalize e : (⟨b, .running { s with values := vs' } [], []⟩ : StructuredWasmState Unit) = y at path
  have store : y.store = b := by rw [← e]
  cases path with
  | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
  | cons first tail =>
    cases first with
    | atomic atom => exact atom.elim
    | importedCall imp => rw [closed] at imp; simp at imp
    | enterCall none' found' =>
      have := lift_path tail (by rw [← e]) rest frames
        (old := Quiet view (Binary.Endless.callDepth frames) b)
        (new := Quiet view (Binary.Endless.callDepth frames) b)
        (fun z h => .inl h) (fs := []) rfl
      rw [store] at this
      exact .before (.enterCall none' found') (.inl (by simp [Binary.Endless.callDepth])) this

/-- Inline call-site `Linking.Operation` for `ResidentBigNumeric.callSiteRewrites`
(`Nat.decEq`, `Nat.decLt`, `Nat.decLe`): handles the fast two-immediate branch inline
and falls back to `.call i` (`natDecisionFunction kind`) for any heap operand. -/
theorem operation_natDecision_inline {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i leftIdx rightIdx resIdx : Nat} {kind : DecisionKind}
    {imp : ImportDecl} {hf : HostFn Host} {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (spec : NatDecisionHostSpec R kind hf)
    (fault : ReadFault R ends hf)
    (closed : n.imports = []) (emitted : Emitted n)
    (core : NatDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 2)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some hf)
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hLeftNeRight : leftIdx ≠ rightIdx) :
    Operation m n env R view full ends z k
      (natDecisionCallSiteProgram i leftIdx rightIdx resIdx kind) where
  returns {a a' b s s' t fuel} rel more done := by
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [execOne_call_eq] at done
      split at done
      case h_1 vs' st ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        · next out st0 invoked =>
          cases ran
          obtain ⟨lw, rw, x, y, hArgs, hL, hR, hOutEq, rel'⟩ := spec rel invoked
          let tail := s.values.drop 2
          have hVals : s.values = .i32 rw :: .i32 lw :: tail := by
            have hRev := congrArg List.reverse hArgs
            simp only [List.reverse_reverse, List.reverse_cons, List.reverse_nil,
              List.nil_append, paramsLen] at hRev
            rw [← List.take_append_drop 2 s.values, hRev]
            rfl
          have hTvals : t.values = .i32 rw :: .i32 lw :: tail := more.values.trans hVals
          let res := boolWord (natDecisionBool kind x y)
          obtain ⟨t1, hSetRight, hGetRight1, _, hMore1⟩ :=
            more.setExtra (v := .i32 rw) hRightLo hRightHi
          obtain ⟨t2, hSetLeft, hGetLeft, hOtherLeft, hMore2⟩ :=
            hMore1.setExtra (v := .i32 lw) hLeftLo hLeftHi
          obtain ⟨t3, hSetRes, hGetRes, _, hMore3⟩ :=
            hMore2.setExtra (v := .i32 res) hResLo hResHi
          have hGetRight : t2.get rightIdx = some (.i32 rw) :=
            (hOtherLeft rightIdx hLeftNeRight.symm).trans hGetRight1
          have hSetWith : ∀ {u u' : Locals} {idx : Nat} {v : Value} (vs : List Value),
              u.set? idx v = some u' →
              ({ u with values := vs } : Locals).set? idx v = some { u' with values := vs } := by
            intro u u' idx v vs hSet
            unfold Wasm.Locals.set? at hSet ⊢
            split at hSet
            · cases hSet; simp_all
            · split at hSet
              · cases hSet; simp_all
              · cases hSet
          have hSetLeft' := hSetWith (.i32 lw :: tail) hSetLeft
          have hSetRes' := hSetWith (.i32 res :: tail) hSetRes
          refine .inl ⟨b, { t3 with values := .i32 res :: tail }, rel', ?_, fun rest frames => ?_⟩
          · have hTakeOut : out.take imp.results.length ++ s.values.drop imp.params.length =
                .i32 res :: tail := by
              rw [hOutEq]; simp [resultsLen, paramsLen, tail, res]
            rw [hTakeOut]
            exact hMore3.withValues (.i32 res :: tail)
          · unfold natDecisionCallSiteProgram
            simp only [List.cons_append, List.nil_append]
            have hStepSetR : execOne 1 n b t (.localSet rightIdx) {} =
                .Fallthrough b { t1 with values := .i32 lw :: tail } := by
              rw [execOne.eq_def]; simp only [hTvals]; rw [hSetRight]
            have hStepSetL : execOne 1 n b { t1 with values := .i32 lw :: tail } (.localSet leftIdx) {} =
                .Fallthrough b { t2 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetLeft']
            have hStepGetL : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet leftIdx) {} =
                .Fallthrough b { t2 with values := .i32 lw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Locals).get leftIdx = some (.i32 lw) from hGetLeft]
            have hStepGetR : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet rightIdx) {} =
                .Fallthrough b { t2 with values := .i32 rw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Locals).get rightIdx = some (.i32 rw) from hGetRight]
            have hStepConst : ∀ c vs, execOne 1 n b { t2 with values := vs } (.const c) {} =
                .Fallthrough b { t2 with values := .i32 c :: vs } := fun c vs => by
              rw [execOne.eq_def]
            have hStepAnd : ∀ u v vs, execOne 1 n b { t2 with values := .i32 v :: .i32 u :: vs } .and {} =
                .Fallthrough b { t2 with values := .i32 (v &&& u) :: vs } := fun u v vs => by
              rw [execOne.eq_def]
            have hStepSetRes : execOne 1 n b { t2 with values := .i32 res :: tail } (.localSet resIdx) {} =
                .Fallthrough b { t3 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetRes']
            have hStepGetRes : execOne 1 n b { t3 with values := tail } (.localGet resIdx) {} =
                .Fallthrough b { t3 with values := .i32 res :: tail } := by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t3 with values := tail } : Locals).get resIdx = some (.i32 res) from hGetRes]
            have hAfterIf :
                Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running { t3 with values := tail } [],
                    .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                  ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
              apply walk_step .leaveLabel rfl
              exact .one (.atomic (by trivial) hStepGetRes)
            apply walk_step (.atomic (by trivial) hStepSetR) rfl
            apply walk_step (.atomic (by trivial) hStepSetL) rfl
            apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 lw :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd lw 1 tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepGetR (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 rw :: .i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd rw 1 (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd (1 &&& lw) (1 &&& rw) tail)) rfl
            by_cases hBoth : ((1 &&& rw) &&& (1 &&& lw)) ≠ 0
            · apply walk_step (.enterIffThen hBoth) rfl
              simp only [List.drop_zero]
              cases hL with
              | heap addr _ hdr adm =>
                have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
              | immediate x hx =>
                cases hR with
                | heap addr _ hdr adm =>
                  have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                  rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
                | immediate y hy =>
                  have hImm := immediate_nat_decision_eq_semantic kind x y hx hy
                  dsimp only at hImm
                  apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
                  apply walk_step (.atomic (by trivial)
                    (hStepGetR (.i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail))) rfl
                  have hAfterCmp :
                      Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                        (Quiet view (Binary.Endless.callDepth frames) b)
                        ⟨b, .running { t2 with values := .i32 res :: tail }
                          [.extendUI32, .wrapI64, .localSet resIdx],
                          .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                        ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
                    have hExtStep : execOne 1 n b { t2 with values := .i32 res :: tail } .extendUI32 {} =
                        .Fallthrough b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } := by
                      rw [execOne.eq_def]
                    have hWrapStep : execOne 1 n b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } .wrapI64 {} =
                        .Fallthrough b { t2 with values := .i32 res :: tail } := by
                      rw [execOne.eq_def]; dsimp only
                      have hEq : UInt32.ofNat ((UInt64.ofNat res.toNat).toNat % 2 ^ 32) = res := by
                        apply UInt32.toNat_inj.mp
                        have hLt : res.toNat < 2 ^ 32 := res.toBitVec.isLt
                        rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega),
                          Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hLt)]
                      rw [hEq]
                    apply walk_step (.atomic (by trivial) hExtStep) rfl
                    apply walk_step (.atomic (by trivial) hWrapStep) rfl
                    apply walk_step (.atomic (by trivial) hStepSetRes) rfl
                    exact hAfterIf
                  cases kind with
                  | eq =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .eq {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .eq x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | lt =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .ltU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .lt x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | le =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .leU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .le x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
            · have hZero : ((1 &&& rw) &&& (1 &&& lw)) = 0 := Classical.byContradiction hBoth
              rw [hZero]
              apply walk_step .enterIffElse rfl
              simp only [List.drop_zero]
              apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
              apply walk_step (.atomic (by trivial) (hStepGetR (.i32 lw :: tail))) rfl
              have hRuns := natDecision_runs (env := {}) core (kind := kind) (g := g) (i := i) (tail := tail)
                (memory rel) adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
              obtain ⟨N, hRuns⟩ := hRuns
              obtain ⟨out', st', hRun, rfl, hOut'⟩ := hRuns N (Nat.le_refl _)
              rw [hOut'] at hRun
              have hCallWalk := walk_call_same (view := view)
                (s := { t2 with values := .i32 rw :: .i32 lw :: tail })
                (rest := [.localSet resIdx])
                (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                closed emitted hRun
              refine Walk.trans_same hCallWalk (.inr rfl) ?_
              apply walk_step (.atomic (by trivial) hStepSetRes) rfl
              exact hAfterIf
        all_goals cases ran
      all_goals cases done
  traps {a a' b s t fuel msg} rel more done ended rest frames := by
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [execOne_call_eq] at done
      split at done
      case h_2 st msg' ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        case h_2 st0 msg0 invoked =>
          cases ran
          exact absurd ended (fault rel invoked)
        all_goals cases ran
      all_goals cases done

/-! ### 3d. `Pinned` `HostedStoreRel` + `hostedServices.externals` interface (Astra consumer) -/

section PinnedHostedStore

open FirTalos.HostedSteps (hostedServices ExternalOracleReply)
open Fir.Compiler.Contract (TargetOracle Observed)
open Fir.Wasm.Concrete.SpecHeap (exactWords_of_bytes_eq)

/-- Pin the hosted store's external implementation (`a.host.externals = ext`)
on top of any store relation `R`. -/
def Pinned (ext : ConcreteExternalImpl) (R : Store Host → Store Unit → Prop)
    (a : Store Host) (b : Store Unit) : Prop :=
  R a b ∧ a.host.externals = ext

/-- The concrete target oracle for private `scalarTable` primitives with no public host. -/
def scalarTargetOracle (mod : Spec.Module) : TargetOracle :=
  withPublicHost mod scalarTable (fun _ _ _ _ => .refuse "no public host")

/-- A hosted heap word readable by `readNatural` is canonically admitted in `s`
and lies in the mirrored (`Own start s.released`) portion of memory.
Immediate words satisfy this trivially. -/
def CanonicalNatOperand (start : Nat) (s : MemoryState) (w : Word32) : Prop :=
  ∀ n, readNatural s w = .ok n →
    ∃ hdr, NaturalValidatorAdmission s w n hdr ∧
      ∀ p, w.value ≤ p → p < w.value + hdr.allocationBytes.toNat → Own start s.released p

/-- Symmetric canonicality predicate for `readInteger`. Immediate words satisfy this trivially. -/
def CanonicalIntOperand (start : Nat) (s : MemoryState) (w : Word32) : Prop :=
  ∀ i, readInteger s w = .ok i →
    ∃ hdr, IntegerValidatorAdmission s w i hdr ∧
      ∀ p, w.value ≤ p → p < w.value + hdr.allocationBytes.toNat → Own start s.released p

/-- Every heap `Natural`/`Integer` readable in `s` is canonically admitted and
disjoint from `s.released` link words. Preserved automatically across every
non-allocating call (heap unchanged). -/
def CanonicalBigNums (start : Nat) (s : MemoryState) : Prop :=
  (∀ w, CanonicalNatOperand start s w) ∧ (∀ w, CanonicalIntOperand start s w)

/-- `HostedStoreRel` with `ReportImage` is preserved when a private external call
appends a hidden event (`observe e = none`) without changing heap, world, or globals. -/
theorem hostedStoreRel_silent_event
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed}
    {a : Store Host} {b : Store Unit} {e : ConcreteExternalEvent}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe) a b)
    (hSilent : observe e = none) :
    HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
      (replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e }) b where
  store := ⟨rel.store.memory, rel.store.lists, rel.store.frontier⟩
  startBase := rel.startBase
  startLe := rel.startLe
  releasedAbove := rel.releasedAbove
  frontier := rel.frontier
  pageAlign := rel.pageAlign
  zeroTail := rel.zeroTail
  cap := rel.cap
  separate := rel.separate
  distinct := rel.distinct
  globals := rel.globals
  world := rel.world
  low := rel.low.silent hSilent
  dispatchEq := rel.dispatchEq
  descriptorsEq := rel.descriptorsEq
  noFailure := rfl

theorem pinned_hostedStoreRel_silent_event
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {ext : ConcreteExternalImpl} {observe : ConcreteExternalEvent → Option Observed}
    {a : Store Host} {b : Store Unit} {e : ConcreteExternalEvent}
    (rel : Pinned ext (HostedStoreRel n T start g world0 dispatch descriptors
      (ReportImage n observe)) a b)
    (hSilent : observe e = none) :
    Pinned ext (HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe))
      (replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e }) b :=
  ⟨hostedStoreRel_silent_event rel.1 hSilent, rel.2⟩

private theorem decodeWord_tagged_eq {s : MemoryState} {w : Word32} {n : Nat}
    {hBnd : n ≤ WordSize.bits32.maxTaggedPayload}
    (hDec : decodeWord s w = some (.tagged n hBnd)) :
    UInt32.ofNat w.value = UInt32.ofNat (Word32.encodeImmediate n hBnd).value := by
  unfold decodeWord at hDec
  cases hC : w.classify with
  | immediate =>
    rw [hC] at hDec
    unfold Word32.decodeImmediate? at hDec
    rw [hC] at hDec
    simp only [↓reduceIte, Option.bind_some] at hDec
    by_cases hIn : w.value / 2 ≤ WordSize.bits32.maxTaggedPayload
    · rw [dite_eq_left hIn] at hDec
      have hN : w.value / 2 = n := Content.tagged.inj (Option.some.inj hDec)
      have hOdd : w.value % 2 = 1 := by
        unfold Word32.classify at hC
        by_contra hNot
        have hEven : w.value % 2 = 0 := by omega
        simp only [hEven] at hC
        by_cases hZ : w.value = 0 <;> by_cases hA : w.value % target.heapAlignment = 0 <;>
          simp [hZ, hA] at hC
      have hEq : w.value = n * 2 + 1 := by omega
      change UInt32.ofNat w.value = UInt32.ofNat (n * 2 + 1)
      rw [← hEq]
    · rw [dite_eq_right hIn] at hDec; cases hDec
  | heap => rw [hC] at hDec; cases hR : readObject s w <;> simp [hR] at hDec
  | sentinel => rw [hC] at hDec; cases hDec
  | invalid => rw [hC] at hDec; cases hDec

private theorem decodeSmallInt_small {n : Nat} (hBnd : n ≤ WordSize.bits32.maxTaggedPayload) :
    WordSize.bits32.isSmallInt (WordSize.bits32.decodeSmallIntPayload n) = true := by
  have hMax : WordSize.bits32.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  simp only [WordSize.decodeSmallIntPayload, WordSize.isSmallInt,
    WordSize.smallIntMin, WordSize.smallIntMax]
  split <;> simp only [Int.ofNat_eq_natCast, decide_eq_true_eq] <;> omega

private theorem encodeSmallInt_decodeSmallInt {n : Nat}
    (hBnd : n ≤ WordSize.bits32.maxTaggedPayload) :
    WordSize.bits32.encodeSmallIntPayload (WordSize.bits32.decodeSmallIntPayload n) = n := by
  have hMax : WordSize.bits32.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  simp only [WordSize.decodeSmallIntPayload, WordSize.encodeSmallIntPayload]
  split
  · simp only [Int.ofNat_eq_natCast]; omega
  · simp only [Int.ofNat_eq_natCast]; omega

private theorem decode_natWordRel {start : Nat} {s t : MemoryState} {ty : ImpureType}
    {w : Word32} {c : Content} {x : Nat}
    (mir : Mirrors start s t) (hCanon : CanonicalNatOperand start s w)
    (hDec : decode s ty (.word32 w) = some c)
    (hRead : Leaf.read (α := Nat) c = some x) :
    NatWordRel t (UInt32.ofNat w.value) x := by
  have hWord : decodeWord s w = some c := by
    cases ty with
    | scalar sc => cases sc <;> simp [decode] at hDec <;> subst c <;> simp [Leaf.read] at hRead
    | _ => simpa [decode] using hDec
  cases c with
  | tagged n hBnd =>
    simp only [Leaf.read, Option.some.injEq] at hRead; subst x
    rw [decodeWord_tagged_eq hWord]
    exact .immediate n hBnd
  | leaf o =>
    cases o with
    | natural m =>
      simp only [Leaf.read, Option.some.injEq] at hRead; subst x
      unfold decodeWord at hWord
      cases hC : w.classify with
      | heap =>
        rw [hC] at hWord
        cases hObj : readObject s w with
        | none => simp [hObj] at hWord
        | some obj =>
          simp only [hObj, Option.map_some, Option.some.injEq, Content.leaf.injEq] at hWord
          subst obj
          unfold readObject at hObj
          cases hHdr : s.readLiveHeader w with
          | error => simp [hHdr] at hObj
          | ok hdr =>
            rw [hHdr] at hObj
            dsimp only at hObj
            cases hK : hdr.kind with
            | natural =>
              rw [hK] at hObj
              cases hRN : readNatural s w with
              | error => simp [hRN, Except.toOption] at hObj
              | ok val =>
                simp only [hRN, Except.toOption, Option.map_some, Option.some.injEq,
                  Spec.HeapObject.natural.injEq] at hObj
                rw [hObj] at hRN
                obtain ⟨hdr', hAdm, hOwn⟩ := hCanon m hRN
                exact .heap w m hdr' (NaturalValidatorAdmission.of_mirrors mir hAdm hOwn)
            | _ =>
              rw [hK] at hObj
              simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hObj
      | immediate =>
        rw [hC] at hWord
        cases hI : w.decodeImmediate? with
        | none => simp [hI] at hWord
        | some n => simp only [hI, Option.bind_some] at hWord; split at hWord <;> cases hWord
      | sentinel => rw [hC] at hWord; cases hWord
      | invalid => rw [hC] at hWord; cases hWord
    | _ => simp [Leaf.read] at hRead
  | _ => simp [Leaf.read] at hRead

private theorem decode_intWordRel {start : Nat} {s t : MemoryState} {ty : ImpureType}
    {w : Word32} {c : Content} {i : Int}
    (mir : Mirrors start s t) (hCanon : CanonicalIntOperand start s w)
    (hDec : decode s ty (.word32 w) = some c)
    (hRead : Leaf.read (α := Int) c = some i) :
    IntWordRel t (UInt32.ofNat w.value) i := by
  have hWord : decodeWord s w = some c := by
    cases ty with
    | scalar sc => cases sc <;> simp [decode] at hDec <;> subst c <;> simp [Leaf.read] at hRead
    | _ => simpa [decode] using hDec
  cases c with
  | tagged n hBnd =>
    simp only [Leaf.read, Option.some.injEq] at hRead; subst i
    rw [decodeWord_tagged_eq hWord]
    have hSmall := decodeSmallInt_small hBnd
    have hEnc := encodeSmallInt_decodeSmallInt hBnd
    have hValEq : (Word32.encodeImmediate n hBnd).value =
        (Word32.encodeImmediate
          (WordSize.bits32.encodeSmallIntPayload (WordSize.bits32.decodeSmallIntPayload n))
          (smallInt_bound (WordSize.bits32.decodeSmallIntPayload n))).value := by
      simp only [Word32.encodeImmediate, hEnc]
    rw [hValEq]
    exact .immediate (WordSize.bits32.decodeSmallIntPayload n) hSmall
  | leaf o =>
    cases o with
    | integer val =>
      simp only [Leaf.read, Option.some.injEq] at hRead; subst i
      unfold decodeWord at hWord
      cases hC : w.classify with
      | heap =>
        rw [hC] at hWord
        cases hObj : readObject s w with
        | none => simp [hObj] at hWord
        | some obj =>
          simp only [hObj, Option.map_some, Option.some.injEq, Content.leaf.injEq] at hWord
          subst obj
          unfold readObject at hObj
          cases hHdr : s.readLiveHeader w with
          | error => simp [hHdr] at hObj
          | ok hdr =>
            rw [hHdr] at hObj
            dsimp only at hObj
            cases hK : hdr.kind with
            | integer =>
              rw [hK] at hObj
              cases hRI : readInteger s w with
              | error => simp [hRI, Except.toOption] at hObj
              | ok val' =>
                simp only [hRI, Except.toOption, Option.map_some, Option.some.injEq,
                  Spec.HeapObject.integer.injEq] at hObj
                rw [hObj] at hRI
                obtain ⟨hdr', hAdm, hOwn⟩ := hCanon val hRI
                exact .heap w val hdr' (hAdm.of_mirrors mir hOwn)
            | _ =>
              rw [hK] at hObj
              simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hObj
      | immediate =>
        rw [hC] at hWord
        cases hI : w.decodeImmediate? with
        | none => simp [hI] at hWord
        | some n => simp only [hI, Option.bind_some] at hWord; split at hWord <;> cases hWord
      | sentinel => rw [hC] at hWord; cases hWord
      | invalid => rw [hC] at hWord; cases hWord
    | _ => simp [Leaf.read] at hRead
  | _ => simp [Leaf.read] at hRead

private theorem scalarTable_natDecision_some {kind : DecisionKind} {cs : List Content} {c : Content}
    (hTab : scalarTable (natDecisionDecl kind) cs = some c) :
    ∃ cL cR x y, cs = [cL, cR] ∧
      Leaf.read (α := Nat) cL = some x ∧ Leaf.read (α := Nat) cR = some y ∧
      c = .scalar (.uint8 (if natDecisionBool kind x y then 1 else 0)) := by
  have hLT : leafTable (natDecisionDecl kind) = natTable (natDecisionDecl kind) := by
    cases kind <;> rfl
  simp only [scalarTable, hLT, Option.bind_eq_bind] at hTab
  cases kind <;>
    (simp only [natDecisionDecl, natTable, fn2, fn2?, Option.bind_some] at hTab
     rcases cs with _ | ⟨cL, _ | ⟨cR, _ | _⟩⟩ <;> try cases hTab
     cases hL : Leaf.read (α := Nat) cL with
     | none => simp [hL] at hTab
     | some x =>
       cases hR : Leaf.read (α := Nat) cR with
       | none => simp [hL, hR] at hTab
       | some y =>
         simp only [hL, hR, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTab
         exact ⟨cL, cR, x, y, rfl, hL, hR, by rw [← hTab]; rfl⟩)

private theorem scalarTable_intDecision_some {kind : DecisionKind} {cs : List Content} {c : Content}
    (hTab : scalarTable (intDecisionDecl kind) cs = some c) :
    ∃ cL cR x y, cs = [cL, cR] ∧
      Leaf.read (α := Int) cL = some x ∧ Leaf.read (α := Int) cR = some y ∧
      c = .scalar (.uint8 (if intDecisionBool kind x y then 1 else 0)) := by
  have hLT : leafTable (intDecisionDecl kind) = intTable (intDecisionDecl kind) := by
    cases kind <;> rfl
  simp only [scalarTable, hLT, Option.bind_eq_bind] at hTab
  cases kind <;>
    (simp only [intDecisionDecl, intTable, fn2, fn2?, Option.bind_some] at hTab
     rcases cs with _ | ⟨cL, _ | ⟨cR, _ | _⟩⟩ <;> try cases hTab
     cases hL : Leaf.read (α := Int) cL with
     | none => simp [hL] at hTab
     | some x =>
       cases hR : Leaf.read (α := Int) cR with
       | none => simp [hL, hR] at hTab
       | some y =>
         simp only [hL, hR, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTab
         exact ⟨cL, cR, x, y, rfl, hL, hR, by rw [← hTab]; rfl⟩)

private theorem contentsAt_two_eq {s : MemoryState} {ps : Array Spec.Param}
    {a0 a1 : ConcreteValue} {c0 c1 : Content}
    (h : contentsAt s ps #[a0, a1] = some [c0, c1]) :
    ∃ p0 p1, decode s (paramType p0) a0 = some c0 ∧ decode s (paramType p1) a1 = some c1 := by
  unfold contentsAt at h
  rcases hPs : ps.toList with _ | ⟨p0, _ | ⟨p1, _⟩⟩
  · simp [hPs] at h
  · simp [hPs] at h
    cases hd0 : decode s (paramType p0) a0 <;> simp [hd0] at h
  · simp only [hPs, List.zip_cons_cons, List.zip_nil_right,
      List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind, Pure.pure] at h
    cases hd0 : decode s (paramType p0) a0 with
    | none => simp [hd0] at h
    | some x0 =>
      rw [hd0] at h
      cases hd1 : decode s (paramType p1) a1 with
      | none => simp [hd1] at h
      | some x1 =>
        simp only [hd1, Option.some.injEq, List.cons.injEq] at h
        exact ⟨p0, p1, by rw [hd0, h.1], by rw [hd1, h.2.1]⟩

private theorem decodePhysicalLanes_two_i32 {k0 k1 : AbiKind}
    {args : List Value} {lanes : List LaneValue}
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hOk : decodePhysicalLanes 0 [k0, k1] args = .ok lanes) :
    ∃ lw rw : UInt32, args = [.i32 lw, .i32 rw] ∧
      lanes = [.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] := by
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · simp [decodePhysicalLanes] at hOk
  · simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hOk
    cases h0 : decodePhysicalLane k0 v0 with
    | error e => cases e <;> simp [h0] at hOk
    | ok l0 => simp [h0] at hOk
  · cases v0 <;> cases v1 <;>
      simp [decodePhysicalLanes, decodePhysicalLane, hK0, hK1,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
    exact ⟨_, _, rfl, hOk.symm⟩
  · simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hOk
    cases h0 : decodePhysicalLane k0 v0 with
    | error e => cases e <;> simp [h0] at hOk
    | ok l0 =>
      rw [h0] at hOk
      cases h1 : decodePhysicalLane k1 v1 with
      | error e => cases e <;> simp [h1] at hOk
      | ok l1 => simp [h1] at hOk

private theorem leafHost_decision_reply
    {mod : Spec.Module} {opName : Name} {args : Array ConcreteValue} {s : MemoryState} {w : Nat}
    (hIsDec : (∃ kind, opName = natDecisionDecl kind) ∨ (∃ kind, opName = intDecisionDecl kind)) :
    (∃ r, leafHost mod scalarTable opName args s w = .refuse r) ∨
    (∃ b : UInt8, leafHost mod scalarTable opName args s w = .ok (.word32 (.ofUInt8 b)) s w none) := by
  unfold leafHost
  cases hFind : mod.program.findDecl? opName with
  | none => exact .inl ⟨_, rfl⟩
  | some d =>
    dsimp only
    split
    swap
    · exact .inl ⟨_, rfl⟩
    cases hCs : contentsAt s d.params args with
    | none => exact .inl ⟨_, rfl⟩
    | some cs =>
      simp only [Option.bind_some]
      cases hTab : scalarTable opName cs with
      | none => exact .inl ⟨_, rfl⟩
      | some c =>
        dsimp only
        split
        swap
        · exact .inl ⟨_, rfl⟩
        have hScalar : ∃ b : UInt8, c = .scalar (.uint8 b) := by
          rcases hIsDec with ⟨kind, hName⟩ | ⟨kind, hName⟩
          · rw [hName] at hTab
            obtain ⟨_, _, _, _, _, _, _, rfl⟩ := scalarTable_natDecision_some hTab
            exact ⟨_, rfl⟩
          · rw [hName] at hTab
            obtain ⟨_, _, _, _, _, _, _, rfl⟩ := scalarTable_intDecision_some hTab
            exact ⟨_, rfl⟩
        obtain ⟨b, rfl⟩ := hScalar
        exact .inr ⟨b, rfl⟩

/-- Exact return characterization of `externalStep` for any `Nat` decision external
under `Pinned (hostedServices.externals (scalarTargetOracle mod))`: returns
`[.i32 (boolWord (natDecisionBool kind x y))]`, keeps heap/world/globals unchanged,
appends a single silent (`observe = none`) event, and produces `NatWordRel` in the
mirrored linked memory `t`. -/
theorem externalStep_pinned_natDecision
    {mod : Spec.Module} {start : Nat} {t : MemoryState}
    {op : ExternalOperation} {resultKind k0 k1 : AbiKind} {kind : DecisionKind}
    {a a' : Store Host} {args out : List Value}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hMir : Mirrors start a.host.runtime.heap t)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hName : op.name = natDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a') :
    ∃ (lw rw : UInt32) (x y : Nat) (e : ConcreteExternalEvent),
      args = [.i32 lw, .i32 rw] ∧
      NatWordRel t lw x ∧ NatWordRel t rw y ∧
      out = [.i32 (boolWord (natDecisionBool kind x y))] ∧
      a' = replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e } ∧
      hostedServices.observe (scalarTargetOracle mod) e = none := by
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0, k1] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨lw, rw, rfl, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    rw [hDec] at hRet
    dsimp only at hRet
    rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest op resultKind
      #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with hReqDef
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable op.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
          a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req,
        concreteExternalRequest, ConcreteValue.ofLaneValue]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hRet
    unfold leafHost at hRet
    cases hFind : mod.program.findDecl? op.name with
    | none => rw [hFind] at hRet; simp [trap] at hRet
    | some d =>
      rw [hFind] at hRet
      dsimp only at hRet
      cases hLent : (allLentAt d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] &&
          ((mod.metaOf op.name).resultMode == .owned)) with
      | false => rw [hLent] at hRet; simp [trap] at hRet
      | true =>
        rw [hLent] at hRet
        simp only [↓reduceIte] at hRet
        cases hCs : contentsAt a.host.runtime.heap d.params
            #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with
        | none => rw [hCs] at hRet; simp [trap] at hRet
        | some cs =>
          rw [hCs] at hRet
          simp only [Option.bind_some] at hRet
          cases hTab : scalarTable op.name cs with
          | none => rw [hTab] at hRet; simp [trap] at hRet
          | some c =>
            rw [hTab] at hRet
            dsimp only at hRet
            cases hAnsOk : (answerable c && (ImpureType.ofExpr? d.type).any (hasType c)) with
            | false => rw [hAnsOk] at hRet; simp [trap] at hRet
            | true =>
              rw [hAnsOk] at hRet
              rw [hName] at hTab
              obtain ⟨cL, cR, x, y, rfl, hRL, hRR, rfl⟩ := scalarTable_natDecision_some hTab
              obtain ⟨p0, p1, hDecL, hDecR⟩ := contentsAt_two_eq hCs
              have hLW : NatWordRel t lw x := by
                have h := decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 lw)) hDecL hRL
                simpa [Word32.ofUInt32] using h
              have hRW : NatWordRel t rw y := by
                have h := decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 rw)) hDecR hRR
                simpa [Word32.ofUInt32] using h
              simp only [answer, lane, ConcreteValue.toLaneValue, ↓reduceIte] at hRet
              cases hTy : ((LaneValue.word32 (Word32.ofUInt8
                  (if natDecisionBool kind x y then 1 else 0))).valueType ==
                  resultKind.valueType) with
              | false => rw [hTy] at hRet; simp [trap] at hRet
              | true =>
                rw [hTy] at hRet
                simp only [↓reduceIte, Wasm.HostResult.Return.injEq] at hRet
                obtain ⟨rfl, rfl⟩ := hRet
                refine ⟨lw, rw, x, y,
                  req.event a.host.runtime.heap a.host.runtime.world
                    (.word32 (.ofUInt8 (if natDecisionBool kind x y then 1 else 0))) a.host.runtime.world,
                  rfl, hLW, hRW, ?_, ?_, ?_⟩
                · simp only [physicalOfLane, List.cons.injEq, and_true, Value.i32.injEq]
                  cases natDecisionBool kind x y <;> rfl
                · simp [ConcreteRuntimeState.applyExternalResponse]
                · simp only [hostedServices, ConcreteExternalRequest.event, req, concreteExternalRequest,
                    hNotPanic, Bool.false_eq_true, ↓reduceIte, scalarTargetOracle, withPublicHost, hPriv]
                  rcases leafHost_decision_reply (mod := mod)
                      (args := Array.map ConcreteValue.ofLaneValue
                        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)])
                      (s := a.host.runtime.heap) (w := a.host.runtime.world) (.inl ⟨kind, hName⟩)
                    with ⟨_, hRef⟩ | ⟨_, hOk⟩
                  · rw [hRef]
                  · rw [hOk]

/-- Exact return characterization of `externalStep` for any `Int` decision external
under `Pinned (hostedServices.externals (scalarTargetOracle mod))`. -/
theorem externalStep_pinned_intDecision
    {mod : Spec.Module} {start : Nat} {t : MemoryState}
    {op : ExternalOperation} {resultKind k0 k1 : AbiKind} {kind : DecisionKind}
    {a a' : Store Host} {args out : List Value}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hMir : Mirrors start a.host.runtime.heap t)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hName : op.name = intDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a') :
    ∃ (lw rw : UInt32) (x y : Int) (e : ConcreteExternalEvent),
      args = [.i32 lw, .i32 rw] ∧
      IntWordRel t lw x ∧ IntWordRel t rw y ∧
      out = [.i32 (boolWord (intDecisionBool kind x y))] ∧
      a' = replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e } ∧
      hostedServices.observe (scalarTargetOracle mod) e = none := by
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0, k1] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨lw, rw, rfl, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    rw [hDec] at hRet
    dsimp only at hRet
    rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest op resultKind
      #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with hReqDef
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable op.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
          a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req,
        concreteExternalRequest, ConcreteValue.ofLaneValue]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hRet
    unfold leafHost at hRet
    cases hFind : mod.program.findDecl? op.name with
    | none => rw [hFind] at hRet; simp [trap] at hRet
    | some d =>
      rw [hFind] at hRet
      dsimp only at hRet
      cases hLent : (allLentAt d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] &&
          ((mod.metaOf op.name).resultMode == .owned)) with
      | false => rw [hLent] at hRet; simp [trap] at hRet
      | true =>
        rw [hLent] at hRet
        simp only [↓reduceIte] at hRet
        cases hCs : contentsAt a.host.runtime.heap d.params
            #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with
        | none => rw [hCs] at hRet; simp [trap] at hRet
        | some cs =>
          rw [hCs] at hRet
          simp only [Option.bind_some] at hRet
          cases hTab : scalarTable op.name cs with
          | none => rw [hTab] at hRet; simp [trap] at hRet
          | some c =>
            rw [hTab] at hRet
            dsimp only at hRet
            cases hAnsOk : (answerable c && (ImpureType.ofExpr? d.type).any (hasType c)) with
            | false => rw [hAnsOk] at hRet; simp [trap] at hRet
            | true =>
              rw [hAnsOk] at hRet
              rw [hName] at hTab
              obtain ⟨cL, cR, x, y, rfl, hRL, hRR, rfl⟩ := scalarTable_intDecision_some hTab
              obtain ⟨p0, p1, hDecL, hDecR⟩ := contentsAt_two_eq hCs
              have hLW : IntWordRel t lw x := by
                have h := decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 lw)) hDecL hRL
                simpa [Word32.ofUInt32] using h
              have hRW : IntWordRel t rw y := by
                have h := decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 rw)) hDecR hRR
                simpa [Word32.ofUInt32] using h
              simp only [answer, lane, ConcreteValue.toLaneValue, ↓reduceIte] at hRet
              cases hTy : ((LaneValue.word32 (Word32.ofUInt8
                  (if intDecisionBool kind x y then 1 else 0))).valueType ==
                  resultKind.valueType) with
              | false => rw [hTy] at hRet; simp [trap] at hRet
              | true =>
                rw [hTy] at hRet
                simp only [↓reduceIte, Wasm.HostResult.Return.injEq] at hRet
                obtain ⟨rfl, rfl⟩ := hRet
                refine ⟨lw, rw, x, y,
                  req.event a.host.runtime.heap a.host.runtime.world
                    (.word32 (.ofUInt8 (if intDecisionBool kind x y then 1 else 0))) a.host.runtime.world,
                  rfl, hLW, hRW, ?_, ?_, ?_⟩
                · simp only [physicalOfLane, List.cons.injEq, and_true, Value.i32.injEq]
                  cases intDecisionBool kind x y <;> rfl
                · simp [ConcreteRuntimeState.applyExternalResponse]
                · simp only [hostedServices, ConcreteExternalRequest.event, req, concreteExternalRequest,
                    hNotPanic, Bool.false_eq_true, ↓reduceIte, scalarTargetOracle, withPublicHost, hPriv]
                  rcases leafHost_decision_reply (mod := mod)
                      (args := Array.map ConcreteValue.ofLaneValue
                        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)])
                      (s := a.host.runtime.heap) (w := a.host.runtime.world) (.inr ⟨kind, hName⟩)
                    with ⟨_, hRef⟩ | ⟨_, hOk⟩
                  · rw [hRef]
                  · rw [hOk]

private theorem trap_not_hostedExhausted_of_decode {a a' : Store Host} {f : HostFailure} {msg : String}
    (hTrap : trap (clearFailure a) f = .Trap a' msg)
    (hNotEx : ∀ r, f ≠ .runtime (.target (.memory (.addressSpaceExhausted r))))
    (hNotHost : ∀ w, f ≠ .runtime (.target (.hostExhausted w))) :
    ¬ HostedExhausted a' := by
  simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
  obtain ⟨rfl, _⟩ := hTrap
  rintro (⟨r, hEq⟩ | ⟨w, hEq⟩)
  · simp only [Option.some.injEq] at hEq
    exact hNotEx r hEq
  · simp only [Option.some.injEq] at hEq
    exact hNotHost w hEq

private theorem decodePhysicalLane_not_runtime {k : AbiKind} {v : Value} {f : HostFailure}
    (hErr : decodePhysicalLane k v = .error f) :
    ∀ t, f ≠ .runtime t := by
  unfold decodePhysicalLane at hErr
  split at hErr <;> cases hErr
  intro _ h; cases h

private theorem decodePhysicalLanes_not_runtime :
    ∀ {idx : Nat} {ks : List AbiKind} {vs : List Value} {f : HostFailure},
    decodePhysicalLanes idx ks vs = .error f → ∀ t, f ≠ .runtime t
  | _, [], [], _, hErr, _ => by simp [decodePhysicalLanes] at hErr
  | _, [], _ :: _, _, hErr, _ => by
      simp [decodePhysicalLanes] at hErr; subst hErr; intro h; cases h
  | _, _ :: _, [], _, hErr, _ => by
      simp [decodePhysicalLanes] at hErr; subst hErr; intro h; cases h
  | idx, k :: ks, v :: vs, f, hErr, t => by
      simp only [decodePhysicalLanes, Bind.bind, Except.bind, Pure.pure, Except.pure] at hErr
      cases hOne : decodePhysicalLane k v with
      | error e =>
        rw [hOne] at hErr
        have hNotRt := decodePhysicalLane_not_runtime hOne
        cases e with
        | laneMismatch _ _ => cases hErr; intro h; cases h
        | _ => cases hErr; exact hNotRt t
      | ok l =>
        rw [hOne] at hErr
        cases hRest : decodePhysicalLanes (idx + 1) ks vs with
        | error e => rw [hRest] at hErr; cases hErr; exact decodePhysicalLanes_not_runtime hRest t
        | ok ls => rw [hRest] at hErr; cases hErr

/-- A pinned private `Nat`/`Int` decision external NEVER traps with `HostedExhausted`:
`scalarTable` produces only scalar `.uint8` booleans, so `answer` never exhausts. -/
theorem externalStep_pinned_decision_not_exhausted
    {mod : Spec.Module} {op : ExternalOperation} {resultKind : AbiKind}
    {a a' : Store Host} {args : List Value} {msg : String}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hIsDec : (∃ kind, op.name = natDecisionDecl kind) ∨ (∃ kind, op.name = intDecisionDecl kind))
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hTrap : externalStep op resultKind a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  unfold externalStep at hTrap
  cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
  | error f =>
    rw [hDec] at hTrap
    have hNotRt := decodePhysicalLanes_not_runtime hDec
    exact trap_not_hostedExhausted_of_decode hTrap (fun _ => hNotRt _) (fun _ => hNotRt _)
  | ok lanes =>
    rw [hDec] at hTrap
    dsimp only at hTrap
    rw [hPin] at hTrap
    unfold ConcreteExternalImpl.invoke at hTrap
    set req := concreteExternalRequest op resultKind lanes.toArray
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable op.name
          (req.args.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req,
        concreteExternalRequest]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hTrap
    rcases leafHost_decision_reply (mod := mod) (args := req.args.map ConcreteValue.ofLaneValue)
        (s := a.host.runtime.heap) (w := a.host.runtime.world) hIsDec with ⟨r, hRef⟩ | ⟨b, hOk⟩
    · rw [hRef] at hTrap
      exact trap_not_hostedExhausted_of_decode hTrap
        (fun _ h => by simp [ConcreteError.toTrap] at h)
        (fun _ h => by simp [ConcreteError.toTrap] at h)
    · rw [hOk] at hTrap
      dsimp only at hTrap
      split at hTrap
      · cases hTrap
      · exact trap_not_hostedExhausted_of_decode hTrap
          (fun _ h => by cases h) (fun _ h => by cases h)

/-- `Linking.Operation` for direct `Nat.decEq` / `Nat.decLt` / `Nat.decLe` calls
on Astra's exact `Pinned (hostedServices.externals (scalarTargetOracle mod))`
`HostedStoreRel` (preserving `ReportImage` across the hidden private event and
transporting canonical heap `BigNat`s across `Mirrors`). -/
theorem operation_natDecision_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {kind : DecisionKind}
    {imp : ImportDecl} {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    (closed : n.imports = [])
    (emitted : Emitted n)
    (core : NatDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = natDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended
      (externalStep_pinned_decision_not_exhausted rel.1.2 (.inl ⟨kind, hName⟩)
        hNotPanic hPriv trap))
  intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
  obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
  obtain ⟨lw, rw, x, y, e, rfl, hL, hR, rfl, rfl, hSilent⟩ :=
    externalStep_pinned_natDecision hPin hMir hCanon hName hNotPanic hPriv
      hParams hK0 hK1 ran
  refine .inl ?_
  have hRuns := natDecision_runs (env := {}) core (kind := kind) (g := fn) (i := i) (tail := tail)
    hMemRel adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  simp [hOut, resultsLen]

/-- `Linking.Operation` for inline `ResidentBigNumeric.callSiteRewrites` of
`Nat.decEq` / `Nat.decLt` / `Nat.decLe` on Astra's exact `Pinned` `HostedStoreRel`. -/
theorem operation_natDecision_inline_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i leftIdx rightIdx resIdx : Nat} {kind : DecisionKind}
    {imp : ImportDecl} {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    (closed : n.imports = [])
    (emitted : Emitted n)
    (core : NatDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 2)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = natDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hLeftNeRight : leftIdx ≠ rightIdx) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k
      (natDecisionCallSiteProgram i leftIdx rightIdx resIdx kind) where
  returns {a a' b s s' t fuel} rel more done := by
    obtain ⟨⟨hRel, hPin⟩, hCanon⟩ := rel
    obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [execOne_call_eq] at done
      split at done
      case h_1 out st ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        case h_1 out0 st0 invoked =>
          cases ran
          obtain ⟨lw, rw, x, y, e, hArgs, hL, hR, hOutEq, rfl, hSilent⟩ :=
            externalStep_pinned_natDecision hPin hMir hCanon hName hNotPanic hPriv
              hParams hK0 hK1 invoked
          let tail := s.values.drop 2
          let res := boolWord (natDecisionBool kind x y)
          have hVals : s.values = .i32 rw :: .i32 lw :: tail := by
            have hTake : s.values.take 2 = [.i32 rw, .i32 lw] := by
              rw [paramsLen] at hArgs
              have := congrArg List.reverse hArgs
              simpa using this
            have hSplit := (List.take_append_drop 2 s.values).symm
            rw [hTake] at hSplit
            simpa [tail] using hSplit
          have hTvals : t.values = .i32 rw :: .i32 lw :: tail := by
            rw [more.values, hVals]
          obtain ⟨t1, hSetRight, hGetRight1, _, hMore1⟩ :=
            more.setExtra (v := .i32 rw) hRightLo hRightHi
          obtain ⟨t2, hSetLeft, hGetLeft, hOtherLeft, hMore2⟩ :=
            hMore1.setExtra (v := .i32 lw) hLeftLo hLeftHi
          obtain ⟨t3, hSetRes, hGetRes, _, hMore3⟩ :=
            hMore2.setExtra (v := .i32 res) hResLo hResHi
          have hGetRight : t2.get rightIdx = some (.i32 rw) :=
            (hOtherLeft rightIdx hLeftNeRight.symm).trans hGetRight1
          have hSetWith : ∀ {u u' : Locals} {idx : Nat} {v : Value} (vs : List Value),
              u.set? idx v = some u' →
              ({ u with values := vs } : Locals).set? idx v = some { u' with values := vs } := by
            intro u u' idx v vs hSet
            unfold Wasm.Locals.set? at hSet ⊢
            split at hSet
            · cases hSet; simp_all
            · split at hSet
              · cases hSet; simp_all
              · cases hSet
          have hSetLeft' := hSetWith (.i32 lw :: tail) hSetLeft
          have hSetRes' := hSetWith (.i32 res :: tail) hSetRes
          refine .inl ⟨b, { t3 with values := .i32 res :: tail },
            ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩,
            ?_, fun rest frames => ?_⟩
          · have hTakeOut : out0.take imp.results.length ++ s.values.drop imp.params.length =
                .i32 res :: tail := by
              rw [hOutEq]; simp [resultsLen, paramsLen, tail, res]
            rw [hTakeOut]
            exact hMore3.withValues (.i32 res :: tail)
          · unfold natDecisionCallSiteProgram
            simp only [List.cons_append, List.nil_append]
            have hStepSetR : execOne 1 n b t (.localSet rightIdx) {} =
                .Fallthrough b { t1 with values := .i32 lw :: tail } := by
              rw [execOne.eq_def]; simp only [hTvals]; rw [hSetRight]
            have hStepSetL : execOne 1 n b { t1 with values := .i32 lw :: tail } (.localSet leftIdx) {} =
                .Fallthrough b { t2 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetLeft']
            have hStepGetL : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet leftIdx) {} =
                .Fallthrough b { t2 with values := .i32 lw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Locals).get leftIdx = some (.i32 lw) from hGetLeft]
            have hStepGetR : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet rightIdx) {} =
                .Fallthrough b { t2 with values := .i32 rw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Locals).get rightIdx = some (.i32 rw) from hGetRight]
            have hStepConst : ∀ c vs, execOne 1 n b { t2 with values := vs } (.const c) {} =
                .Fallthrough b { t2 with values := .i32 c :: vs } := fun c vs => by
              rw [execOne.eq_def]
            have hStepAnd : ∀ u v vs, execOne 1 n b { t2 with values := .i32 v :: .i32 u :: vs } .and {} =
                .Fallthrough b { t2 with values := .i32 (v &&& u) :: vs } := fun u v vs => by
              rw [execOne.eq_def]
            have hStepSetRes : execOne 1 n b { t2 with values := .i32 res :: tail } (.localSet resIdx) {} =
                .Fallthrough b { t3 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetRes']
            have hStepGetRes : execOne 1 n b { t3 with values := tail } (.localGet resIdx) {} =
                .Fallthrough b { t3 with values := .i32 res :: tail } := by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t3 with values := tail } : Locals).get resIdx = some (.i32 res) from hGetRes]
            have hAfterIf :
                Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running { t3 with values := tail } [],
                    .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                  ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
              apply walk_step .leaveLabel rfl
              exact .one (.atomic (by trivial) hStepGetRes)
            apply walk_step (.atomic (by trivial) hStepSetR) rfl
            apply walk_step (.atomic (by trivial) hStepSetL) rfl
            apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 lw :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd lw 1 tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepGetR (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 rw :: .i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd rw 1 (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd (1 &&& lw) (1 &&& rw) tail)) rfl
            by_cases hBoth : ((1 &&& rw) &&& (1 &&& lw)) ≠ 0
            · apply walk_step (.enterIffThen hBoth) rfl
              simp only [List.drop_zero]
              cases hL with
              | heap addr _ hdr adm =>
                have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
              | immediate x hx =>
                cases hR with
                | heap addr _ hdr adm =>
                  have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                  rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
                | immediate y hy =>
                  have hImm := immediate_nat_decision_eq_semantic kind x y hx hy
                  dsimp only at hImm
                  apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
                  apply walk_step (.atomic (by trivial)
                    (hStepGetR (.i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail))) rfl
                  have hAfterCmp :
                      Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                        (Quiet view (Binary.Endless.callDepth frames) b)
                        ⟨b, .running { t2 with values := .i32 res :: tail }
                          [.extendUI32, .wrapI64, .localSet resIdx],
                          .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                        ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
                    have hExtStep : execOne 1 n b { t2 with values := .i32 res :: tail } .extendUI32 {} =
                        .Fallthrough b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } := by
                      rw [execOne.eq_def]
                    have hWrapStep : execOne 1 n b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } .wrapI64 {} =
                        .Fallthrough b { t2 with values := .i32 res :: tail } := by
                      rw [execOne.eq_def]; dsimp only
                      have hEq : UInt32.ofNat ((UInt64.ofNat res.toNat).toNat % 2 ^ 32) = res := by
                        apply UInt32.toNat_inj.mp
                        have hLt : res.toNat < 2 ^ 32 := res.toBitVec.isLt
                        rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega),
                          Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hLt)]
                      rw [hEq]
                    apply walk_step (.atomic (by trivial) hExtStep) rfl
                    apply walk_step (.atomic (by trivial) hWrapStep) rfl
                    apply walk_step (.atomic (by trivial) hStepSetRes) rfl
                    exact hAfterIf
                  cases kind with
                  | eq =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .eq {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .eq x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | lt =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .ltU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .lt x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | le =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .leU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .le x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
            · have hZero : ((1 &&& rw) &&& (1 &&& lw)) = 0 := Classical.byContradiction hBoth
              rw [hZero]
              apply walk_step .enterIffElse rfl
              simp only [List.drop_zero]
              apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
              apply walk_step (.atomic (by trivial) (hStepGetR (.i32 lw :: tail))) rfl
              have hRuns := natDecision_runs (env := {}) core (kind := kind) (g := fn) (i := i)
                (tail := tail) hMemRel adapted
                (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
              obtain ⟨N, hRuns⟩ := hRuns
              obtain ⟨out', st', hRun, rfl, hOut'⟩ := hRuns N (Nat.le_refl _)
              rw [hOut'] at hRun
              have hCallWalk := walk_call_same (view := view)
                (s := { t2 with values := .i32 rw :: .i32 lw :: tail })
                (rest := [.localSet resIdx])
                (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                closed emitted hRun
              refine Walk.trans_same hCallWalk (.inr rfl) ?_
              apply walk_step (.atomic (by trivial) hStepSetRes) rfl
              exact hAfterIf
        all_goals cases ran
      all_goals cases done
  traps {a a' b s t fuel msg} rel more done ended rest frames := by
    obtain ⟨⟨_, hPin⟩, _⟩ := rel
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [execOne_call_eq] at done
      split at done
      case h_2 st msg' ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        case h_2 st0 msg0 invoked =>
          cases ran
          exact absurd ended
            (externalStep_pinned_decision_not_exhausted hPin (.inl ⟨kind, hName⟩)
              hNotPanic hPriv invoked)
        all_goals cases ran
      all_goals cases done

/-- `Linking.Operation` for `Int.decEq` / `Int.decLt` / `Int.decLe` on Astra's exact
`Pinned (hostedServices.externals (scalarTargetOracle mod))` `HostedStoreRel`
(deriving `0 < b.mem.pages` automatically from `rel.store`, `rel.startBase`, and
`rel.startLe`, preserving `ReportImage` across the hidden private event, and
transporting canonical heap `BigInt`s across `Mirrors`). -/
theorem operation_intDecision_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {kind : DecisionKind}
    {imp : ImportDecl} {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    (closed : n.imports = [])
    (emitted : Emitted n)
    (core : IntDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (intDecisionFunction kind) = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = intDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended
      (externalStep_pinned_decision_not_exhausted rel.1.2 (.inr ⟨kind, hName⟩)
        hNotPanic hPriv trap))
  intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
  obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
  have hPagesPos : 0 < b.mem.pages := by
    have hCurPos : 0 < tMem.heapCursor := by
      rw [hMir.cursor]
      have hHB : 0 < heapBase := by decide
      have := hRel.startBase; have := hRel.startLe; omega
    exact pages_pos_of_frontier hMemRel hMir.frontier hCurPos
  obtain ⟨lw, rw, x, y, e, rfl, hL, hR, rfl, rfl, hSilent⟩ :=
    externalStep_pinned_intDecision hPin hMir hCanon hName hNotPanic hPriv
      hParams hK0 hK1 ran
  refine .inl ?_
  have hRuns := intDecision_runs (env := {}) core (kind := kind) (g := fn) (i := i) (tail := tail)
    hMemRel hPagesPos adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  simp [hOut, resultsLen]

end PinnedHostedStore

/-! ## 4. Helper Shipping, `Still`, `Free`, `Group`, and Placement (Step 3) -/

section Shipping

open FirTalos.Binary.HelperStays
open FirTalos.Linker (Free bind_ok prune_shape place regl reglOne
  installBounds_keeps installBounds_names reserveRange_keeps reserveRange_names)
open private applyStep applySteps applyStepsPlanned applyPersistentPlan
  sourceTailCalls helperTailCalls isTailCallStep requiresMaterializedBodies
  availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

/-- All 15 internal comparison/validation/accessor helpers from `ResidentBigNumeric`. -/
def decisionInternalHelpers : List Fir.Wasm.Function := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.integerCountFunction,
  ResidentBigNumeric.integerSignFunction,
  ResidentBigNumeric.integerLowFunction,
  ResidentBigNumeric.integerHighFunction,
  ResidentBigNumeric.validateIntegerFunction,
  ResidentBigNumeric.magnitudeCountFunction,
  ResidentBigNumeric.magnitudeLowFunction,
  ResidentBigNumeric.magnitudeHighFunction,
  ResidentBigNumeric.compareAtFunction,
  ResidentBigNumeric.compareFunction]

/-- All 6 external decision helpers from `ResidentBigNumeric`. -/
def decisionExternalHelpers : List Fir.Wasm.Function := [
  ResidentBigNumeric.natDecEqFunction,
  ResidentBigNumeric.natDecLtFunction,
  ResidentBigNumeric.natDecLeFunction,
  ResidentBigNumeric.intDecEqFunction,
  ResidentBigNumeric.intDecLtFunction,
  ResidentBigNumeric.intDecLeFunction]

/-- The complete self-contained 21-function group of `Nat`/`Int` comparison & decision helpers. -/
def decisionHelpers : List Fir.Wasm.Function :=
  decisionInternalHelpers ++ decisionExternalHelpers

/-- Every one of the 21 decision helpers is a linker helper (`isHelper f.name = true`). -/
theorem decisionHelpers_isHelper : ∀ f ∈ decisionHelpers, isHelper f.name = true := by
  have hAll : decisionHelpers.all (fun f => isHelper f.name) = true := by decide +kernel
  intro f hf
  exact List.all_eq_true.mp hAll f hf

/-- Every one of the 21 decision helpers has a non-empty body. -/
theorem decisionHelpers_nonempty : ∀ f ∈ decisionHelpers, f.body ≠ [] := by
  have hAll : decisionHelpers.all (fun f => !f.body.isEmpty) = true := by decide
  intro f hf
  have h := List.all_eq_true.mp hAll f hf
  cases hb : f.body <;> simp [hb] at h ⊢

/-- Every one of the 21 decision helpers has a name untouched by `ResidentPanicReport` (`Free`). -/
theorem decisionHelpers_free : ∀ f ∈ decisionHelpers, Free f.name := by
  have h1 : decisionHelpers.all (fun f => f.name != ResidentAllocator.rewindName) = true := by decide +kernel
  have h2 : decisionHelpers.all (fun f => f.name != ResidentPanicReport.appendBoundsName) = true := by decide +kernel
  have h3 : decisionHelpers.all (fun f => ResidentArray.boundsFunctions.toList.all (·.name != f.name)) = true := by decide +kernel
  intro f hf
  refine ⟨bne_iff_ne.mp (List.all_eq_true.mp h1 f hf),
    bne_iff_ne.mp (List.all_eq_true.mp h2 f hf), fun h mh eq => ?_⟩
  have hB := List.all_eq_true.mp (List.all_eq_true.mp h3 f hf) h (Array.mem_def.mp mh)
  simp [eq] at hB

private def isStillList : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => isStillOne i && isStillList is
where
  isStillOne : Fir.Wasm.Instruction → Bool
    | .globalGet .. | .globalSet .. => false
    | .block _ b | .loop _ b => isStillList b
    | .ifElse a b => isStillList a && isStillList b
    | _ => true

private theorem still_of_isStillList : ∀ p, isStillList p = true → Still p
  | [], _ => Still.nil
  | i :: is, h => by
    simp only [isStillList, Bool.and_eq_true] at h
    exact Still.cons (still_of_isStillOne i h.1) (still_of_isStillList is h.2)
where
  still_of_isStillOne (i : Fir.Wasm.Instruction) (h : isStillList.isStillOne i = true) :
      ∀ ρ, reglOne ρ i = i := by
    cases i <;> first
      | (simp [isStillList.isStillOne] at h; done)
      | (intro ρ; unfold reglOne; rfl)
      | (rename_i l b; intro ρ; rw [reglOne, still_of_isStillList b h])
      | (rename_i a b; simp only [isStillList.isStillOne, Bool.and_eq_true] at h;
          exact Still.ifElse (still_of_isStillList a h.1) (still_of_isStillList b h.2))

/-- Every one of the 21 decision helpers touches ZERO globals (`Still f.body`). -/
theorem decisionHelpers_still : ∀ f ∈ decisionHelpers, Still f.body := by
  have hAll : decisionHelpers.all (fun f => isStillList f.body) = true := by decide +kernel
  intro f hf
  exact still_of_isStillList f.body (List.all_eq_true.mp hAll f hf)

private def callsWithinNames (allowed : List Name) : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => callsWithinOne allowed i && callsWithinNames allowed is
where
  callsWithinOne (allowed : List Name) : Fir.Wasm.Instruction → Bool
    | .call (.declaration n) => allowed.contains n
    | .call (.runtime _) => false
    | .block _ b | .loop _ b => callsWithinNames allowed b
    | .ifElse a b => callsWithinNames allowed a && callsWithinNames allowed b
    | _ => true

private theorem calls_of_callsWithinNames (allowed : List Name) :
    ∀ p, callsWithinNames allowed p = true → Calls (fun n => n ∈ allowed) p
  | [], _ => by rw [Calls]; trivial
  | i :: is, h => by
    simp only [callsWithinNames, Bool.and_eq_true] at h
    rw [Calls]
    exact ⟨callsOne_of_callsWithinOne allowed i h.1, calls_of_callsWithinNames allowed is h.2⟩
where
  callsOne_of_callsWithinOne (allowed : List Name) (i : Fir.Wasm.Instruction)
      (h : callsWithinNames.callsWithinOne allowed i = true) :
      CallsOne (fun n => n ∈ allowed) i := by
    cases i <;> first
      | (rename_i t; cases t with
          | declaration n => unfold CallsOne; simp only [callsWithinNames.callsWithinOne] at h; exact List.mem_of_elem_eq_true h
          | runtime _ => simp [callsWithinNames.callsWithinOne] at h)
      | (rename_i l b; unfold CallsOne; exact calls_of_callsWithinNames allowed b h)
      | (rename_i a b; simp only [callsWithinNames.callsWithinOne, Bool.and_eq_true] at h; unfold CallsOne;
          exact ⟨calls_of_callsWithinNames allowed a h.1, calls_of_callsWithinNames allowed b h.2⟩)
      | (unfold CallsOne; trivial)

/-- All 21 decision helpers form a completely self-contained `HelperStays.Group`:
each is `Settled` (no `rewindName`, helper-only calls, no direct self-tail calls)
and calls only members of `decisionHelpers`. -/
theorem decisionHelpers_group : Group decisionHelpers := by
  let names := decisionHelpers.map (·.name)
  have hClosed : decisionHelpers.all (fun f => callsWithinNames names f.body) = true := by decide +kernel
  have hTail : decisionHelpers.all (fun f => !containsDirectSelfTailCall f f.body) = true := by decide +kernel
  intro f hf
  have hCallsNames : Calls (fun n => n ∈ names) f.body :=
    calls_of_callsWithinNames names f.body (List.all_eq_true.mp hClosed f hf)
  have hCallsIn : Calls (fun n => ∃ g ∈ decisionHelpers, g.name = n) f.body :=
    Calls.imp (fun n hn => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hn
      exact ⟨g, hg, rfl⟩) f.body hCallsNames
  have hCallsHelper : Calls (fun n => isHelper n = true) f.body :=
    Calls.imp (fun n ⟨g, hg, hEq⟩ => hEq ▸ decisionHelpers_isHelper g hg) f.body hCallsIn
  have hTailF : containsDirectSelfTailCall f f.body = false := by
    have := List.all_eq_true.mp hTail f hf
    simpa using this
  have hNeRewind : f.name ≠ ResidentAllocator.rewindName := (decisionHelpers_free f hf).1
  exact ⟨⟨hNeRewind, hCallsHelper, hTailF⟩, hCallsIn⟩

/-- `ResidentBigNumeric.internalize` installs all 21 decision helpers verbatim. -/
theorem bigNumeric_has_decisionHelpers {m out : Fir.Wasm.Module}
    (ok : ResidentBigNumeric.internalize m false = .ok out) :
    Has out.functions decisionHelpers := by
  have hSub : ∀ f ∈ decisionHelpers,
      f ∈ (ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions).toList := by
    intro f hf
    simp only [decisionHelpers, decisionInternalHelpers, decisionExternalHelpers,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions,
        ResidentBigNumeric.limbFunctions, ResidentBigNumeric.externalFunctions]
  have hApp : ∃ prefixFns, out.functions =
      prefixFns ++ ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions := by
    unfold ResidentBigNumeric.internalize at ok
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at ok
    split at ok; swap; · cases ok
    split at ok; swap; · cases ok
    split at ok; · cases ok
    split at ok; swap; · cases ok
    split at ok; · cases ok
    split at ok; · cases ok
    cases ok; exact ⟨_, rfl⟩
  obtain ⟨pre, hOut⟩ := hApp
  intro f hf
  refine ⟨f, ?_, Same.refl f⟩
  rw [hOut, Array.append_assoc]
  exact Array.mem_append_right _ (Array.mem_def.mpr (hSub f hf))

/-- Every other `ResidentLinker.Step` preserves `Has · decisionHelpers`. -/
theorem step_keeps_decisionHelpers {s : ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (has : Has m.functions decisionHelpers)
    (ok : applyStep false s m = .ok out) :
    Has out.functions decisionHelpers :=
  has.stay decisionHelpers_group (FirTalos.Binary.HelperStays.step s m out ok)

/-- Any sequence of `ResidentLinker.Step`s preserves `Has · decisionHelpers`. -/
theorem steps_keeps_decisionHelpers {xs : List ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (has : Has m.functions decisionHelpers)
    (ok : applySteps false xs m = .ok out) :
    Has out.functions decisionHelpers :=
  has.stay decisionHelpers_group (FirTalos.Binary.HelperStays.steps xs m out ok)

/-- `ResidentDeadCode.pruneToExports` keeps every reachable decision helper unchanged (using `Still`). -/
theorem prune_keeps_decisionHelpers {m out : Fir.Wasm.Module} {exports : Array Name}
    (has : Has m.functions decisionHelpers)
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    Kept out.functions decisionHelpers := by
  obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape ok
  generalize place names at_ old new _ = ρ at pruned
  intro f hf ⟨h, hThere, hName⟩
  obtain ⟨k, hIn, hSame⟩ := has f hf
  have hThereList : h ∈ out.functions.toList := by simpa using hThere
  rw [pruned.functions] at hThereList
  obtain ⟨h', hMem', rfl⟩ := List.mem_map.mp hThereList
  have hAlive := (List.mem_filter.mp hMem').2
  refine ⟨{ k with body := regl ρ k.body }, ?_, hSame.name, hSame.params, hSame.results, hSame.locals, ?_⟩
  · have hInOut : { k with body := regl ρ k.body } ∈ out.functions.toList := by
      rw [pruned.functions]
      refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using hIn, ?_⟩, rfl⟩
      rw [hSame.name, ← hName]; exact hAlive
    simpa using hInOut
  · rw [hSame.body, decisionHelpers_still f hf ρ]

private theorem applySteps_has_decisionHelpers : ∀ (xs : List ResidentLinker.Step) (m out : Fir.Wasm.Module),
    .bigNumeric ∈ xs → applySteps false xs m = .ok out → Has out.functions decisionHelpers
  | [], _, _, hMem, _ => by cases hMem
  | s :: xs, m, out, hMem, ok => by
    rw [applySteps] at ok
    obtain ⟨mid, hFirst, hRest⟩ := bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hTail
    · have hBig : ResidentBigNumeric.internalize m false = .ok mid :=
        FirTalos.Binary.CompiledAbi.mapError_ok hFirst
      exact steps_keeps_decisionHelpers (bigNumeric_has_decisionHelpers hBig) hRest
    · exact applySteps_has_decisionHelpers xs mid out hTail hRest

private theorem plan_has_decisionHelpers {pending : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (hIn : .bigNumeric ∈ pending.toList) (ok : applyPersistentPlan pending m = .ok out) :
    Has out.functions decisionHelpers := by
  rcases FirTalos.Linker.persistentPlan pending m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
  · cases pending with
    | mk l =>
      cases l with
      | nil => cases hIn
      | cons _ _ => simp [Array.isEmpty] at hEmpty
  · have hInP := applySteps_has_decisionHelpers pending.toList (FirTalos.Linker.probeModule m) p hIn r.steps
    exact plan_new r hInP fun f hf =>
      ⟨decisionHelpers_nonempty f hf, decisionHelpers_isHelper f hf⟩

private theorem planned_has_decisionHelpers (base : Nat) :
    ∀ (xs : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : Fir.Wasm.Module),
    applyStepsPlanned base xs pending m = .ok out →
    (.bigNumeric ∈ pending.toList ∨ .bigNumeric ∈ xs) →
    Has out.functions decisionHelpers
  | [], pending, m, out, ok, hIn => by
    have hPend : .bigNumeric ∈ pending.toList := hIn.resolve_right (by simp)
    rw [applyStepsPlanned] at ok
    exact plan_has_decisionHelpers hPend ok
  | s :: xs, pending, m, out, ok, hIn => by
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, hPlan, hRun⟩ := bind_ok ok
      rcases hIn with hPend | hMem
      · have hHasA := plan_has_decisionHelpers hPend hPlan
        have hHasB := hHasA.stay decisionHelpers_group (tails_stay base a)
        exact planned_keeps base decisionHelpers_group xs #[] _ out hRun hHasB
      · rcases List.mem_cons.mp hMem with rfl | hRest
        · cases hTail
        · exact planned_has_decisionHelpers base xs #[] _ out hRun (.inr hRest)
    · split at ok
      · next hMat =>
        obtain ⟨a, hPlan, hMore⟩ := bind_ok ok
        obtain ⟨b, hStep, hRun⟩ := bind_ok hMore
        rcases hIn with hPend | hMem
        · have hHasA := plan_has_decisionHelpers hPend hPlan
          have hHasB := step_keeps_decisionHelpers hHasA hStep
          exact planned_keeps base decisionHelpers_group xs #[] b out hRun hHasB
        · rcases List.mem_cons.mp hMem with rfl | hRest
          · cases hMat
          · exact planned_has_decisionHelpers base xs #[] b out hRun (.inr hRest)
      · refine planned_has_decisionHelpers base xs (pending.push s) m out ok ?_
        rcases hIn with hPend | hMem
        · exact .inl (by simp [hPend])
        · rcases List.mem_cons.mp hMem with rfl | hRest
          · exact .inl (by simp)
          · exact .inr hRest

/-- `ResidentLinker.linkModule` ships all 21 decision helpers unchanged (`Kept`) whenever
`.bigNumeric ∈ policy.steps.toList` and `policy.validateEachStep = false`. -/
theorem linkModule_natDecision_ships {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    (once : policy.validateEachStep = false)
    (hasBig : .bigNumeric ∈ policy.steps.toList)
    (ok : ResidentLinker.linkModule policy m = .ok out) :
    Kept out.functions decisionHelpers := by
  unfold ResidentLinker.linkModule at ok
  rw [once] at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  split at ok
  case h_2 => cases ok
  cases pub : policy.publicExports with
  | none =>
    simp only [pub] at ok
    obtain ⟨_, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, _, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, hSteps, ok⟩ := bind_ok ok
    obtain ⟨_, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact Kept.of_has (planned_has_decisionHelpers _ _ #[] s _ hSteps (.inr hasBig))
  | some exports =>
    simp only [pub] at ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, _, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, hSteps, ok⟩ := bind_ok ok
    obtain ⟨y, hPruned, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact prune_keeps_decisionHelpers
      (planned_has_decisionHelpers _ _ #[] s x hSteps (.inr hasBig))
      (FirTalos.Binary.CompiledAbi.transform_ok hPruned)

/-- `ResidentPanicReport.link` ships all 21 decision helpers unchanged (`Kept`). -/
theorem link_natDecision_ships {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (once : policy.validateEachStep = false)
    (hasBig : .bigNumeric ∈ policy.steps.toList)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    Kept out.functions decisionHelpers := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, _, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, hLinked, ok⟩ := bind_ok ok
  obtain ⟨r, hLast, ok⟩ := bind_ok ok
  cases ok
  have hLinked' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert hLinked
    cases ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  have hKept := linkModule_natDecision_ships
    (policy := { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) })
    once hasBig hLinked'
  intro f hf ⟨h, hAt, hName⟩
  have hFree : Free f.name := decisionHelpers_free f hf
  have hThere : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, hMemK, hEq⟩ := reserveRange_names hLast hAt
    rcases installBounds_names hMemK with hBad | ⟨k', hMemK', hEq'⟩
    · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hFree.2.1
    · exact ⟨k', hMemK', hEq'.trans (hEq.trans hName)⟩
  obtain ⟨k, hAtK, hSame⟩ := hKept f hf hThere
  have hNamed : Free k.name := hSame.name ▸ hFree
  exact ⟨k, reserveRange_keeps hLast (installBounds_keeps _ _ hAtK hNamed) hNamed.1, hSame⟩

/-- **Compiled binary shipping theorem (`compiled_natDecision_ships`):**
For EVERY binary artifact produced by `compileBinaryArtifact program entries = .ok art`,
ALL 21 `Nat`/`Int` comparison & decision helpers (`decisionHelpers`: all 15 internal
validation/accessor/comparison helpers + all 6 external `Nat.decEq`/`Nat.decLt`/`Nat.decLe`/
`Int.decEq`/`Int.decLt`/`Int.decLe` helpers) ship unchanged (up to `HelperStays.Same`)
in `art.linked.functions`, with `Still` (no globals) and `Free` (names disjoint from
user/panic-report names). -/
theorem compiled_natDecision_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions decisionHelpers := by
  unfold Fir.Compiler.Contract.compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hMade' := FirTalos.Binary.CompiledAbi.mapError_ok hMade
  have hHasBig : .bigNumeric ∈ (ResidentLinker.closedApplicationAvailablePolicy
      (BinaryNames.prepare source) (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList := by
    unfold ResidentLinker.closedApplicationAvailablePolicy ResidentLinker.closedApplicationFamilySteps
    simp
  have hKept := link_natDecision_ships rfl hHasBig hMade'
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first
      | split at ok
      | cases ok
    rfl
  rw [hLinkedEq]
  exact hKept

end Shipping

end FirTalos.Linking.NatDecision
