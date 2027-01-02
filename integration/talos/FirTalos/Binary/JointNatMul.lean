import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointNatBitwise
import FirTalos.Binary.JointNatAddSub
import FirTalos.Binary.LinkerNatMulDiv

/-!
# Allocating Joint-Table Entry for Arbitrary-Precision `Nat.mul` over `tableHostIn`

Constructs the complete, unconditional `HelperEntry tablePrimitives tableHostIn` for `Nat.mul`
(`FirTalos.Linking.Joint.NatMul.entry`), with ZERO argument conditions in `covers` and ZERO
extra premises, covering both observing and bounded execution modes (`JointTable.Mode`) across:

- **Inline fast path** (`mulCallSiteRewrite`): both-immediate products `x * y ≤ maxImmediatePayload`
  multiply and box in zero helper calls.
- **Both-immediate overflow & heap fallback** (`ResidentNatArithmetic.mulFunction` /
  `ResidentNatArithmetic.mulGenericFunction`):
  - immediate result (`0 * bigNat`, `bigNat * 0`),
  - released-block reuse matching `allocateIn (allocateNatural · (x * y))` at exact `cellBytes`,
  - frontier bump allocation matching `allocateIn (allocateNatural · (x * y))` with zero scratch
    overhead and zero operand aliasing, and
  - marked OOM trap (`setFrontierStore b g oomFrontierMark` `"unreachable"`), ruled out in
    bounded runs (`bounded_contradicts_oom`) and matching `Exhausts` in observing runs.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatMul
open private ResidentNatArithmetic_rewrites
  from FirTalos.Binary.HelperStays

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
open FirTalos.Linking.NatMulDiv
open FirTalos.Linking.NatDecision (NatWordRel)
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps
  prune_shape place)

open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyStepsPlanned applyPersistentPlan
  isTailCallStep requiresMaterializedBodies helperTailCalls callSiteRewritesForStep)
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open private landCallSiteRewrite modCallSiteRewrite mulCallSiteRewrite
  inlineLeftLocal inlineRightLocal inlineProductLocal
  inlineResultLocal binaryImmediateTest binaryFallback binaryPrefix rewriteInstruction
  requiredHelpers
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private naturalLimbFunction integerLimbFunction magnitudeLimbFunction
  from Fir.Wasm.Emit.ResidentBigNumeric
open private trapWhenTrue requireAligned pagesForEnd
  from Fir.Wasm.Emit.ResidentAllocator
open Fir.Wasm.Emit.ResidentAllocator (reuseSearchBody oomWhenTrue)
open private internalizeOperation internalizeOperationWithCallSiteRewrites validateInput
  installClosureApplicationGlobals
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (internalizeOperationUnchecked internalizeOperationsUnchecked
  validateOutput)
open Fir.Wasm.Emit.ResidentLiteral (internalizeMatching)
open private array_to_two allLent_of_all_borrow CodeSlots.refl CodeSlots.trans CodeSlots.append
  CodeSlots.of_track CodeSlots.of_map CodeSlots.of_callSite_rewrite hasExtImport_of_runtime_filter
  hasExtImport_of_decl_filter
  from FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.NatDecisionContract (CodeSlots)
open FirTalos.Binary.NatDecisionContract (HasExtImport)
open Fir.Wasm.Emit.BinaryNames (rewrite)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall)
open private instruction_eq_of_same from FirTalos.Binary.LinkerNatArith
open private target_of_external_slot from FirTalos.Binary.JointNatBitwise
open private decodePhysicalLanes_error_not_runtime getTag_slots_id isShared_slots_id
  getObjTagNat_slots_id readProj_slots_id closureProj_slots_id closureMatch_slots_id
  allocator_slots_id constructors_slots_id literals_slots_id partialApps_slots_id
  setters_slots_id tagSetters_slots_id inc_slots_id releases_slots_id scalarBox_slots_id
  numericStrict_slots_id numericAvailable_slots_id bigNumeric_slots_id fixedWidth_slots_id
  hash_slots_id name_slots_id fallbacks_slots_id fallbacksAvailable_slots_id
  floatStrict_slots_id floatAvailable_slots_id arraysStrict_slots_id
  arraysTrustedStrict_slots_id arraysAvailable_slots_id arraysTrustedAvailable_slots_id
  natModStrict_slots_id natModAvailable_slots_id natShift_slots_id platform_slots_id
  usize_slots_id string_selected_slots byteArray_selected_slots not_contains_filter
  calls_of_declCalls declCalls hasRuntimeCall
  from FirTalos.Binary.LinkerStringRead
open private checkedCalls from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected trustedCalls)
open private natPair_external_host bounded_contradicts_oom natRep_imm_of_odd
  natRep_odd_left_of_both natRep_odd_right_of_both bitwiseCoreInstalled_of_mem
  natArith_present_nonempty natArith_required_names policy_has_natArithmetic
  callee_mem_of_valid kept_decode_same findFVar_mem_prefix_eq find?_func_of_mem_valid
  findFVar_inj_of_ne findFVar_bounds setWith_values
  closedFamily_split bigCoreHelpers
  from FirTalos.Binary.JointNatBitwise
open FirTalos.Linking.Joint.NatAddSub (link_tail_batch_ships)
open FirTalos.Linking.Joint.StringPosRaw (HasNonPanicExtImport)
open private applyPersistentPlan_extImport_iff hasExtImport_of_installFunctions
  hasExtImport_of_front hasExtImport_of_runtime_filter_back
  hasExtImport_of_runtime_u32_filter hasExtImport_of_filter_back
  hasExtImport_of_notContains_filter mutation_bindings_imports_iff
  cacheAwareRewind_imports bigNumeric_imports_eq
  from FirTalos.Binary.JointStringPosRaw

private abbrev mulInlineResultLocal : FVarId := ⟨`_fir_inline_Nat_binary_result⟩

/-! ## Section 1: Host Side (`Mul.Typed`, `Mul.served`) & `TypedCall` Unpacking -/

section HostSide

/-- Source declaration signature for `Nat.mul`: two lent objects, returns an owned object. -/
def Mul.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.mul ∧ TwoObjects m n

/-- Complete host-side `Served` proof for `Nat.mul` over `tableHostIn`. -/
theorem Mul.served : Served tablePrimitives tableHostIn Mul.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.mul) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

/-- Recover canonical `NaturalRep`, `LiveNaturalBlock`, `start ≤ w.value` (for heap operands),
and exact `tableHostIn` behavior for `Nat.mul` from `TypedCall`. -/
private theorem typedCall_natMul_facts {mod : Spec.Module} {entry : Name}
    {tables : ClosureTables} {s t : MemoryState} {start : Nat} {wL wR : Word32}
    (prog : ProgramFacts mod entry)
    (hTwo : TwoObjects mod ``Nat.mul)
    (hView : Mirrors start s t)
    (hBase : heapBase ≤ start)
    (hCall : TypedCall mod tables ``Nat.mul #[.word32 wL, .word32 wR] s) :
    ∃ x y : Nat,
      NaturalRep t wL x ∧ NaturalRep t wR y ∧
      LiveNaturalBlock s wL x ∧ LiveNaturalBlock s wR y ∧
      (maxImmediatePayload < x → start ≤ wL.value) ∧
      (maxImmediatePayload < y → start ≤ wR.value) ∧
      ∀ w : Nat,
        tableHostIn mod ``Nat.mul #[.word32 wL, .word32 wR] s w =
          if hFits : x * y ≤ maxImmediatePayload then
            .ok (.word32 (Word32.encodeImmediate (x * y) hFits)) s w none
          else
            Primitives.place "allocate a primitive result" (cellBytes (Spec.HeapObject.natural (x * y)))
              (allocateNatural · (x * y)) s w := by
  obtain ⟨q, h, am, hEqN, wf, typed, live, _, mem, vals⟩ := hCall
  have hQName : q.name = ``Nat.mul := hEqN.symm
  obtain ⟨hNotPanic, d, found, ext, params, _, pub, mode, _, bound⟩ := wf
  obtain ⟨d', _, found', _, _, _, hBorrow, hRet⟩ := hTwo
  rw [hQName] at found
  cases found.symm.trans found'
  have hIO : q.publicIO = false := pub.symm.trans (prog.priv _ d (by rwa [hQName]) _ ext hNotPanic)
  have hSz : q.args.size = 2 := by simpa using vals.1.symm
  obtain ⟨v0, v1, hArgs⟩ := array_to_two hSz
  have hArgTypes : Spec.argTypes .bits32 q.name = some [.nat, .nat] := by rw [hQName]; rfl
  simp only [Spec.Request.typed, hIO, hArgTypes, hArgs, Bool.false_or, Bool.and_eq_true] at typed
  have hBoth : Spec.ArgType.nat.admits h v0 = true ∧ Spec.ArgType.nat.admits h v1 = true := by
    simpa using typed.1.1
  have hLive0 : LiveValue h v0 := fun l hp => live l (.root (by simp [hArgs]) hp)
  have hLive1 : LiveValue h v1 := fun l hp => live l (.root (by simp [hArgs]) hp)
  have hDecOf : ∀ {v : Spec.Value .bits32}, Spec.ArgType.nat.admits h v = true → LiveValue h v →
      ∃ c n, content h v = some c ∧ Leaf.read (α := Nat) c = some n ∧
        ((∃ hb, v = .object (.tagged n hb)) ∨
          (∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.object = .natural n)) := by
    intro v hAd hLv
    cases v with
    | object r =>
      cases r with
      | tagged n hb => exact ⟨.tagged n hb, n, rfl, rfl, .inl ⟨hb, rfl⟩⟩
      | heap l =>
        dsimp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAd
        cases hAt : h[l]? with
        | none => rw [hAt] at hAd; cases hAd
        | some cell =>
          rw [hAt] at hAd; dsimp only at hAd
          cases hObj : cell.object with
          | natural n =>
            obtain ⟨c', hAt', hAlive'⟩ := hLv l rfl
            cases hAt.symm.trans hAt'
            exact ⟨.leaf (.natural n), n, by simp [content, hAt, hAlive', hObj, isLeaf], rfl,
              .inr ⟨l, cell, rfl, hAt, hObj⟩⟩
          | _ => simp [hObj] at hAd
    | scalar _ => dsimp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAd; cases hAd
    | erased => dsimp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAd; cases hAd
  obtain ⟨c0, x, hC0, hR0, hDec0⟩ := hDecOf hBoth.1 hLive0
  obtain ⟨c1, y, hC1, hR1, hDec1⟩ := hDecOf hBoth.2 hLive1
  have hVal0 : SpecValueRel am (.word32 wL) v0 := by
    have := vals.2 0 (by simp) (by simp [hArgs]); simpa [hArgs] using this
  have hVal1 : SpecValueRel am (.word32 wR) v1 := by
    have := vals.2 1 (by simp) (by simp [hArgs]); simpa [hArgs] using this
  have hCanon : CanonicalNaturalHeap h s am :=
    StringPosRaw.canonicalNaturalHeap_of_memRel hView hBase mem
  obtain ⟨hRepL, hBlkL⟩ :=
    liveNaturalBlock_of_specValueRel hView mem.heap mem.2.blocks hCanon hVal0 hLive0 hDec0
  obtain ⟨hRepR, hBlkR⟩ :=
    liveNaturalBlock_of_specValueRel hView mem.heap mem.2.blocks hCanon hVal1 hLive1 hDec1
  have hStartOf : ∀ {w : Word32} {v : Spec.Value .bits32} {n : Nat},
      SpecValueRel am (.word32 w) v → LiveValue h v →
      ((∃ hb, v = .object (.tagged n hb)) ∨
        (∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.object = .natural n)) →
      maxImmediatePayload < n → start ≤ w.value := by
    intro w v n hVal hLv hDec hBig
    rcases hDec with ⟨hb, rfl⟩ | ⟨l, cell, rfl, hAt, _⟩
    · have : maxImmediatePayload = WordSize.bits32.maxTaggedPayload := rfl; omega
    · cases hVal with
      | heap _ _ hMap _ =>
        obtain ⟨c', hAt', hAlive⟩ := hLv l rfl
        cases hAt.symm.trans hAt'
        obtain ⟨addr, hAddrEq, _, hdr, hRead, _⟩ := mem.heap.live l cell hAt hAlive
        cases Option.some.inj (hMap.symm.trans hAddrEq)
        exact hView.above hRead
  refine ⟨x, y, hRepL, hRepR, hBlkL, hBlkR,
    hStartOf hVal0 hLive0 hDec0, hStartOf hVal1 hLive1 hDec1, fun w => ?_⟩
  have hOwned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start prog.accepted).1).mode (by rwa [hQName])).trans (by rw [hQName]; rfl))
  have hLent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow hBorrow
  have hContents : contents h q.args = some [c0, c1] := by simp [contents, hArgs, hC0, hC1]
  have hRun : fn2 Nat.mul [c0, c1] = some (Leaf.give (x * y)) := by simp [fn2, fn2?, hR0, hR1]
  have hHostEq : tableHostIn mod ``Nat.mul #[.word32 wL, .word32 wR] s w = answerIn s w (Leaf.give (x * y)) := by
    simp only [tableHostIn, show isArrayRead ``Nat.mul = false by decide, Bool.false_eq_true, ↓reduceIte]
    unfold leafHostIn
    obtain ⟨hSameC, hLentAt⟩ := arguments_eq mem.heap (fun _ m => LiveArgs.value live m) bound vals
    have hFoundQ : mod.program.findDecl? q.name = some d := by rw [hQName]; exact found
    simp only [← hQName, hFoundQ, ← params, hLentAt, hLent, mode, hOwned,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
      Bool.and_self, ↓reduceIte, hSameC, hContents, Option.bind_some]
    have hSc : scalarTable q.name [c0, c1] = some (Leaf.give (x * y)) := by
      change (do (← leafTable q.name) [c0, c1]) = _
      have hRow : leafTable q.name = some (fn2 Nat.mul) := by rw [hQName]; rfl
      simp [hRow, hRun]
    rw [hSc]
    have hHasTy : hasType (Leaf.give (x * y)) .tobject = true := by
      unfold Leaf.give instLeafNat; dsimp only; split <;> rfl
    simp [hRet, hHasTy, Leaf.allowed]
  rw [hHostEq]
  unfold Leaf.give instLeafNat; dsimp only
  by_cases hFits : x * y ≤ maxImmediatePayload
  · simp [hFits, answerIn, answer]
  · simp [hFits, answerIn, allocateLeaf]

/-- Unpack an `externalFn op .tobject` invocation returning against `tableHostIn` for `Nat.mul`,
including `start ≤ w.value` for heap operands. -/
private theorem unpack_natMul_return {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args vs : List Wasm.Value}
    (prog : ProgramFacts mod entry)
    (hName : op.name = ``Nat.mul)
    (hTwo : TwoObjects mod ``Nat.mul)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Return vs a') :
    ∃ (uL uR : UInt32) (x y : Nat) (e : ConcreteExternalEvent),
      args = [.i32 uL, .i32 uR] ∧
      NaturalRep tMem (Word32.ofUInt32 uL) x ∧ NaturalRep tMem (Word32.ofUInt32 uR) y ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      (maxImmediatePayload < x → start ≤ (Word32.ofUInt32 uL).value) ∧
      (maxImmediatePayload < y → start ≤ (Word32.ofUInt32 uR).value) ∧
      hostedServices.observe (typedTarget mod tables (tableHostIn mod)) e = none ∧
      ((∃ hFits : x * y ≤ maxImmediatePayload,
          vs = [.i32 (UInt32.ofNat (Word32.encodeImmediate (x * y) hFits).value)] ∧
          a' = replaceRuntime (clearFailure a)
            { a.host.runtime with trace := a.host.runtime.trace.push e }) ∨
       (∃ (_ : maxImmediatePayload < x * y) (s' : MemoryState)
          (rest : ReleasedBlockIndex) (addr : Word32),
          allocateIn (allocateNatural · (x * y)) a.host.runtime.heap.released a.host.runtime.heap =
            .ok (s', rest, addr) ∧
          vs = [.i32 (UInt32.ofNat addr.value)] ∧
          a' = replaceRuntime (setHeap (clearFailure a) s' rest)
            { (setHeap (clearFailure a) s' rest).host.runtime with
              trace := a.host.runtime.trace.push e })) := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject, AbiKind.tobject]).toList = [.tobject, .tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject, .tobject] args with
  | error err => simp [hDec, trap] at hInv
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec
        | nil =>
          cases v0 with
          | i32 uL =>
            cases v1 with
            | i32 uR =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              have hArrMap : Array.map ConcreteValue.ofLaneValue
                  #[LaneValue.word32 (Word32.ofUInt32 uL), LaneValue.word32 (Word32.ofUInt32 uR)] =
                  #[ConcreteValue.word32 (Word32.ofUInt32 uL),
                    ConcreteValue.word32 (Word32.ofUInt32 uR)] := by
                simp [ConcreteValue.ofLaneValue]
              simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
                concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                typedTarget] at hInv
              rw [hArrMap, hName] at hInv
              by_cases hTC : TypedCall mod tables ``Nat.mul
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, hSL, hSR, hTgt⟩ :=
                  typedCall_natMul_facts prog hTwo hView hBase hTC
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                by_cases hFits : x * y ≤ maxImmediatePayload
                · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                  cases hInv
                  refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, hSL, hSR, ?_,
                    .inl ⟨hFits, rfl, rfl⟩⟩
                  simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                    typedTarget, hTC, hCallEq, hFits]
                · simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateNatural · (x * y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | error err =>
                    rw [hAl] at hInv
                    by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor <
                        cellBytes (Spec.HeapObject.natural (x * y))
                    · simp [hLack, trap] at hInv
                    · simp [hLack, trap] at hInv
                  | ok res =>
                    obtain ⟨s', rest, addr⟩ := res
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                    cases hInv
                    refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, hSL, hSR, ?_,
                      .inr ⟨Nat.lt_of_not_le hFits, s', rest, addr, hAl, rfl, rfl⟩⟩
                    simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                      typedTarget, hTC, hCallEq, hFits, Primitives.place, hAl]
              · simp only [hTC, ↓reduceIte, trap] at hInv
                cases hInv
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

/-- Unpack an `externalFn op .tobject` invocation trapping with `HostedExhausted a'` for `Nat.mul`. -/
private theorem unpack_natMul_trap {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args : List Wasm.Value} {msg : String}
    (prog : ProgramFacts mod entry)
    (hName : op.name = ``Nat.mul)
    (hTwo : TwoObjects mod ``Nat.mul)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Trap a' msg)
    (hEx : HostedExhausted a') :
    ∃ (uL uR : UInt32) (x y : Nat),
      args = [.i32 uL, .i32 uR] ∧
      NaturalRep tMem (Word32.ofUInt32 uL) x ∧ NaturalRep tMem (Word32.ofUInt32 uR) y ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      (maxImmediatePayload < x → start ≤ (Word32.ofUInt32 uL).value) ∧
      (maxImmediatePayload < y → start ≤ (Word32.ofUInt32 uR).value) ∧
      maxImmediatePayload < x * y ∧
      ∃ err, allocateIn (allocateNatural · (x * y)) a.host.runtime.heap.released a.host.runtime.heap =
        .error err := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject, AbiKind.tobject]).toList = [.tobject, .tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject, .tobject] args with
  | error err =>
    rw [hDec] at hInv; simp only [trap] at hInv; cases hInv
    have hBad := decodePhysicalLanes_error_not_runtime hDec
    rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> (simp at h; exact absurd h (hBad _))
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec
        | nil =>
          cases v0 with
          | i32 uL =>
            cases v1 with
            | i32 uR =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              have hArrMap : Array.map ConcreteValue.ofLaneValue
                  #[LaneValue.word32 (Word32.ofUInt32 uL), LaneValue.word32 (Word32.ofUInt32 uR)] =
                  #[ConcreteValue.word32 (Word32.ofUInt32 uL),
                    ConcreteValue.word32 (Word32.ofUInt32 uR)] := by
                simp [ConcreteValue.ofLaneValue]
              simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
                concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                typedTarget] at hInv
              rw [hArrMap, hName] at hInv
              by_cases hTC : TypedCall mod tables ``Nat.mul
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, hSL, hSR, hTgt⟩ :=
                  typedCall_natMul_facts prog hTwo hView hBase hTC
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                by_cases hFits : x * y ≤ maxImmediatePayload
                · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane] at hInv
                  cases hInv
                · have hLarge : maxImmediatePayload < x * y := Nat.lt_of_not_le hFits
                  simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateNatural · (x * y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | ok res =>
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane] at hInv
                    cases hInv
                  | error err =>
                    exact ⟨uL, uR, x, y, rfl, hRepL, hRepR, hBlkL, hBlkR, hSL, hSR, hLarge, err, hAl⟩
              · simp only [hTC, ↓reduceIte, trap] at hInv
                cases hInv
                rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [ConcreteError.toTrap] at h
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

end HostSide

/-! ## Section 2: Linker Side (`mulInstalled`, `mulScratch`, `mulReserved`, Helper Shipping) -/

section LinkerSide

private theorem natMul_settled : Settled ResidentNatArithmetic.mulFunction :=
  natMulDivHelpers_settled _ (by simp [natMulDivHelpers])

private theorem natMul_still : Still ResidentNatArithmetic.mulFunction.body :=
  natMulDivHelpers_still _ (by simp [natMulDivHelpers])

private theorem natMul_free : Linker.Free ResidentNatArithmetic.mulFunction.name :=
  natMulDivHelpers_free _ (by simp [natMulDivHelpers])

private theorem natMul_isHelper : isHelper ResidentNatArithmetic.mulFunction.name = true :=
  natMulDivHelpers_isHelper _ (by simp [natMulDivHelpers])

private theorem natMulGeneric_settled : Settled ResidentNatArithmetic.mulGenericFunction :=
  natMulDivHelpers_settled _ (by simp [natMulDivHelpers])

private theorem natMulGeneric_still : Still ResidentNatArithmetic.mulGenericFunction.body :=
  natMulDivHelpers_still _ (by simp [natMulDivHelpers])

private theorem natMulGeneric_free : Linker.Free ResidentNatArithmetic.mulGenericFunction.name :=
  natMulDivHelpers_free _ (by simp [natMulDivHelpers])

private theorem natMulGeneric_isHelper : isHelper ResidentNatArithmetic.mulGenericFunction.name = true :=
  natMulDivHelpers_isHelper _ (by simp [natMulDivHelpers])

private theorem natMul_callees :
    Calls (fun nm =>
      nm = ResidentBigNumeric.validateNaturalName ∨
      nm = ResidentBigNumeric.naturalCountName ∨
      nm = ResidentBigNumeric.naturalLowName ∨
      nm = ResidentBigNumeric.naturalHighName ∨
      nm = ResidentNumeric.makeNaturalName ∨
      nm = ResidentNatArithmetic.mulGenericName)
    ResidentNatArithmetic.mulFunction.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : declCalls ResidentNatArithmetic.mulFunction.body = [
      ResidentNumeric.makeNaturalName,
      ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName,
      ResidentBigNumeric.naturalCountName,
      ResidentBigNumeric.naturalHighName,
      ResidentBigNumeric.naturalHighName,
      ResidentBigNumeric.naturalLowName,
      ResidentBigNumeric.naturalLowName,
      ResidentNumeric.makeNaturalName,
      ResidentNatArithmetic.mulGenericName,
      ResidentNatArithmetic.mulGenericName] := by decide +kernel
  rw [h]; intro nm hnm; simp at hnm; tauto

/-- Every non-`.natArithmeticAvailable`, non-cache, non-tail `ResidentLinker.Step` leaves
`Slots ``Nat.mul ``Nat.mul` unchanged. -/
private theorem natMul_other_step_slots_id {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoArith : s ≠ .natArithmeticAvailable)
    {m out : FwModule} (ok : applyStep false s m = .ok out) :
    Slots ``Nat.mul ``Nat.mul m.functions out.functions := by
  have hNonFlat : ∀ str : String, (``Nat.mul : Name) ≠ .str .anonymous str := fun _ h => by cases h
  have hNotBox : (``Nat.mul : Name) ∉ ResidentScalarBox.externalDeclarations.toList := by decide +kernel
  have hNotNum : (``Nat.mul : Name) ∉ ResidentNumeric.externalDeclarations.toList := by decide +kernel
  have hNotFW : (``Nat.mul : Name) ∉ ResidentFixedWidth.externalDeclarations.toList := by decide +kernel
  have hNotHash : (``Nat.mul : Name) ∉ ResidentHash.externalDeclarations.toList := by decide +kernel
  have hNotName : (``Nat.mul : Name) ≠ ResidentName.declaration := by decide
  have hNotFall : (``Nat.mul : Name) ∉ ResidentFallback.externalDeclarations.toList := by decide +kernel
  have hNotFloat : (``Nat.mul : Name) ∉ ResidentFloat.externalDeclarations.toList := by decide +kernel
  have hNotArr : (``Nat.mul : Name) ∉ ResidentArray.externalDeclarations.toList := by decide +kernel
  have hNotArrAv : (``Nat.mul : Name) ∉ ResidentArray.availableExternalDeclarations.toList := by decide +kernel
  have hNotMod : (``Nat.mul : Name) ≠ ResidentNatMod.declaration := by decide
  have hNotPlat : (``Nat.mul : Name) ≠ ResidentPlatform.declaration := by decide
  have hNotUSize : (``Nat.mul : Name) ∉ ResidentUSize.externalDeclarations.toList := by decide +kernel
  have hNotStr : (``Nat.mul : Name) ∉ ResidentString.externalDeclarations.toList := by decide +kernel
  have hNotStrAv : (``Nat.mul : Name) ∉ ResidentString.availableExternalDeclarations.toList := by decide +kernel
  have hNotBA : (``Nat.mul : Name) ∉ ResidentByteArray.externalDeclarations.toList := by decide +kernel
  have hCTNe : ∀ a b : CallTarget, (a == b) = false → a ≠ b := fun a b h hEq => by
    subst hEq; cases a <;> simp at h
  have hRtCS : ∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration ``Nat.mul := by
    intro x hx; simp only [ResidentRuntime.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hCTNe _ _ (by decide +kernel)
  have hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration ``Nat.mul := by
    intro x hx; simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hCTNe _ _ (by decide +kernel)
  have hUSizeCS : ∀ x ∈ ResidentUSize.callSiteRewrites.toList, x.target ≠ .declaration ``Nat.mul := by
    intro x hx; simp only [ResidentUSize.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hCTNe _ _ (by decide +kernel)
  have hShiftCS : ∀ x ∈ ResidentNatShift.callSiteRewrites.toList, x.target ≠ .declaration ``Nat.mul := by
    intro x hx; simp only [ResidentNatShift.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hCTNe _ _ (by decide +kernel)
  have hPost : Post (fun y => Slots ``Nat.mul ``Nat.mul m.functions y.functions) (applyStep false s m) := by
    cases s
    case cacheSets => exact absurd rfl hNoCache
    case natArithmeticAvailable => exact absurd rfl hNoArith
    case directSelfTailCallsRequired => simp [isTailCallStep] at hNoTail
    case directSelfTailCallsAvailable => simp [isTailCallStep] at hNoTail
    case getTag => unfold applyStep; dsimp only; exact HelperExports.transform_post (getTag_slots_id hRtCS m)
    case isShared => unfold applyStep; dsimp only; exact HelperExports.transform_post (isShared_slots_id m)
    case getObjTagNatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (getObjTagNat_slots_id m)
    case readProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (readProj_slots_id m)
    case closureProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureProj_slots_id m)
    case closureMatches => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureMatch_slots_id m)
    case allocator => unfold applyStep; dsimp only; exact HelperExports.transform_post (allocator_slots_id m)
    case constructors => unfold applyStep; dsimp only; exact HelperExports.transform_post (constructors_slots_id m)
    case immediateNaturals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case stringLiterals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case partialApplications => unfold applyStep; dsimp only; exact HelperExports.transform_post (partialApps_slots_id m)
    case setters => unfold applyStep; dsimp only; exact HelperExports.transform_post (setters_slots_id m)
    case tagSetters => unfold applyStep; dsimp only; exact HelperExports.transform_post (tagSetters_slots_id m)
    case increments => unfold applyStep; dsimp only; exact HelperExports.transform_post (inc_slots_id m)
    case releases => unfold applyStep; dsimp only; exact HelperExports.transform_post (releases_slots_id m)
    case scalarBoxesAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (scalarBox_slots_id hNotBox m _)
    case numericStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericStrict_slots_id hNotNum m)
    case numericAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericAvailable_slots_id hNotNum m)
    case bigNumeric => unfold applyStep; dsimp only; exact HelperExports.transform_post (bigNumeric_slots_id hNonFlat m)
    case fixedWidthAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id hNotFW m)
    case hashAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id hNotHash m)
    case nameAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id hNotName m)
    case fallbacks => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id hNotFall m)
    case fallbacksAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id hNotFall m)
    case floatStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id hNotFloat m)
    case floatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id hNotFloat m)
    case arraysStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysStrict_slots_id hNotArr hArrCS m)
    case arraysTrustedStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedStrict_slots_id hNotArr hArrCS m)
    case arraysAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysAvailable_slots_id hNotArrAv hArrCS m)
    case arraysTrustedAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedAvailable_slots_id hNotArrAv hArrCS m)
    case natModStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModStrict_slots_id hNotMod m)
    case natModAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModAvailable_slots_id hNotMod m)
    case natShiftAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natShift_slots_id (by decide) (by decide) hShiftCS m)
    case platformAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id hNotPlat m)
    case usizeAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id hNotUSize hUSizeCS m)
    case stringOperations =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hSl := string_selected_slots (n := ``Nat.mul) hNotBox m ResidentString.externalDeclarations y
        (CompiledAbi.mapError_ok hy)
      have hF : ResidentString.externalDeclarations.contains ``Nat.mul = false := by decide +kernel
      rw [hF] at hSl; exact hSl
    case stringOperationsAvailable =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentString.internalizeAvailable at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · have hSl := string_selected_slots (n := ``Nat.mul) hNotBox m _ y hy'
        rw [not_contains_filter hNotStrAv] at hSl; exact hSl
    case byteArraysAvailable =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentByteArray.internalizeAvailable at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        have hStep : ∃ mid, Slots ``Nat.mul ``Nat.mul m.functions mid.functions ∧
            internalizeSelected mid ds checkedCalls false = .ok y := by
          split at hy'
          · obtain ⟨mid, hP, hS⟩ := bind_ok hy'; cases hP; exact ⟨m, .refl _ _, hS⟩
          · obtain ⟨mid, hM, hS⟩ := bind_ok hy'
            exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
              (CompiledAbi.mapError_ok hM), hS⟩
        obtain ⟨mid, hMid, hSel⟩ := hStep
        have hSl := byteArray_selected_slots (n := ``Nat.mul) mid ds checkedCalls y hSel
        rw [not_contains_filter hNotBA] at hSl; exact hMid.trans hSl
    case byteArraysTrustedAvailable =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentByteArray.internalizeAvailableTrusted at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        have hStep : ∃ mid, Slots ``Nat.mul ``Nat.mul m.functions mid.functions ∧
            internalizeSelected mid ds trustedCalls false = .ok y := by
          split at hy'
          · obtain ⟨mid, hP, hS⟩ := bind_ok hy'; cases hP; exact ⟨m, .refl _ _, hS⟩
          · obtain ⟨mid, hM, hS⟩ := bind_ok hy'
            exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
              (CompiledAbi.mapError_ok hM), hS⟩
        obtain ⟨mid, hMid, hSel⟩ := hStep
        have hSl := byteArray_selected_slots (n := ``Nat.mul) mid ds trustedCalls y hSel
        rw [not_contains_filter hNotBA] at hSl; exact hMid.trans hSl
  exact hPost out ok

private theorem natArith_mul_stepAt {m out : FwModule}
    (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    StepAt (fun p fs => p = mulCallSiteRewrite.body ∧
        fs = [ResidentNatArithmetic.mulFunction])
      (.declaration ``Nat.mul) m out := by
  have hRun : ResidentNatArithmetic.internalizeAvailable m false = .ok out := CompiledAbi.mapError_ok ok
  cases hMul : m.imports.any (·.declaration? == some ``Nat.mul) with
  | false =>
    have hId : CodeSlots [.call (.declaration ``Nat.mul)] [.call (.declaration ``Nat.mul)]
        m.functions out.functions := by
      unfold ResidentNatArithmetic.internalizeAvailable at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hMem, Bind.bind, Except.bind] at hRun
      | true =>
        simp only [hMem, ↓reduceIte] at hRun
        cases hEmpty : (ResidentNatArithmetic.externalDeclarations.filter fun d =>
            m.imports.any (·.declaration? == some d)).isEmpty with
        | true =>
          simp only [hEmpty, ↓reduceIte, pure, Except.pure] at hRun
          cases hRun; exact CodeSlots.refl _ _
        | false =>
          simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hRun
          obtain ⟨_, _, rest⟩ := bind_ok hRun
          obtain ⟨_, _, rest⟩ := bind_ok rest
          obtain ⟨_, _, rest⟩ := bind_ok rest
          obtain ⟨fs, hRw, finish⟩ := bind_ok rest
          cases finish
          set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
            m.imports.any (·.declaration? == some d)
          have hNoCont : present.contains ``Nat.mul = false := by
            cases hC : present.contains ``Nat.mul with
            | false => rfl
            | true =>
              have hM := Array.contains_iff_mem.mp hC
              have hI := (Array.mem_filter.mp hM).2
              rw [hMul] at hI; cases hI
          have hAway : (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
              match rw.target with
              | .declaration d => present.contains d
              | .runtime _ => false).find? (·.target == .declaration ``Nat.mul) = none := by
            rw [Array.find?_eq_none]
            intro x hx hEq
            have ⟨_, hPred⟩ := Array.mem_filter.mp hx
            have hTgt : x.target = .declaration ``Nat.mul := beq_iff_eq.mp hEq
            rw [hTgt] at hPred
            simp only [hNoCont] at hPred
            cases hPred
          have hRw' : ResidentCallSite.rewriteModuleFunctions
              (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
                match rw.target with
                | .declaration d => present.contains d
                | .runtime _ => false) m = .ok fs := CompiledAbi.mapError_ok hRw
          have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.mul)
            (dstCode := [.call (.declaration ``Nat.mul)])
            (by rw [hAway]) hRw'
          have hS2 : CodeSlots [.call (.declaration ``Nat.mul)] [.call (.declaration ``Nat.mul)]
              fs (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
            CodeSlots.of_map
              (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
              (fun l => by simp only [List.map_cons, List.map_nil, rewriteInstruction,
                Instruction.mapCalls, hNoCont, Bool.false_eq_true, ↓reduceIte]) fs
          exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans hS1 hS2))
    refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hId i f at_
    exact ⟨g, there, (slot cells).2⟩
  | true =>
    have hNonEmpty := natArith_present_nonempty
      (by simp [ResidentNatArithmetic.externalDeclarations]) hMul
    have hInstAll := natArithmeticAvailable_installs_op .mul hMul ok
    have hMemMul : ResidentNatArithmetic.mulFunction ∈ out.functions := hInstAll.1
    have hMemGen : ResidentNatArithmetic.mulGenericFunction ∈ out.functions := hInstAll.2.2.1 rfl
    have hRoot : Rooted out.functions ResidentNatArithmetic.mulFunction := by
      refine ⟨⟨_, hMemMul, .refl _⟩, natMul_settled, ?_, natMul_isHelper, by decide⟩
      exact natMul_callees.imp (fun nm hNm => by
        rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact natArith_required_names hRun hNonEmpty (by simp [requiredHelpers])
        · exact natArith_required_names hRun hNonEmpty (by simp [requiredHelpers])
        · exact natArith_required_names hRun hNonEmpty (by simp [requiredHelpers])
        · exact natArith_required_names hRun hNonEmpty (by simp [requiredHelpers])
        · exact natArith_required_names hRun hNonEmpty (by simp [requiredHelpers])
        · exact ⟨_, hMemGen, rfl⟩) _
    have hCallsBody : Calls (fun nm => nm = ResidentNatArithmetic.mulFunction.name)
        mulCallSiteRewrite.body := by
      simp [mulCallSiteRewrite, binaryPrefix, binaryImmediateTest, binaryFallback,
        ResidentBigNumeric.immediateNaturalPayload, Calls, CallsOne, ResidentNatArithmetic.mulFunction]
    have hOut : CodeSlots [.call (.declaration ``Nat.mul)] mulCallSiteRewrite.body
        m.functions out.functions := by
      unfold ResidentNatArithmetic.internalizeAvailable at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hM : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hM, Bind.bind, Except.bind] at hRun
      | true =>
        simp only [hM, ↓reduceIte, hNonEmpty, Bool.false_eq_true] at hRun
        obtain ⟨_, _, rest⟩ := bind_ok hRun
        obtain ⟨_, _, rest⟩ := bind_ok rest
        obtain ⟨_, _, rest⟩ := bind_ok rest
        obtain ⟨fs, hRw, finish⟩ := bind_ok rest
        cases finish
        set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
          m.imports.any (·.declaration? == some d)
        have hCont : present.contains ``Nat.mul = true :=
          Array.contains_iff_mem.mpr (Array.mem_filter.mpr
            ⟨by simp [ResidentNatArithmetic.externalDeclarations], hMul⟩)
        have hFind : (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
            match rw.target with
            | .declaration d => present.contains d
            | .runtime _ => false).find? (·.target == .declaration ``Nat.mul) =
            some mulCallSiteRewrite := by
          set p : ResidentCallSite.Rewrite → Bool := fun rw =>
            match rw.target with
            | .declaration d => present.contains d
            | .runtime _ => false
          have hToList : (ResidentNatArithmetic.callSiteRewrites.filter p).toList =
              ([landCallSiteRewrite, modCallSiteRewrite, mulCallSiteRewrite].filter p) := by
            rw [Array.toList_filter]
            change ([landCallSiteRewrite, modCallSiteRewrite, mulCallSiteRewrite].filter p) = _
            rfl
          have hPMul : p mulCallSiteRewrite = true := by
            simp only [p, mulCallSiteRewrite, hCont]
          have hNe0 : (landCallSiteRewrite.target == .declaration ``Nat.mul) = false := by
            simp [landCallSiteRewrite]
          have hNe1 : (modCallSiteRewrite.target == .declaration ``Nat.mul) = false := by
            simp [modCallSiteRewrite]
          have hEq2 : (mulCallSiteRewrite.target == .declaration ``Nat.mul) = true := by
            simp [mulCallSiteRewrite]
          have hListFind : ([landCallSiteRewrite, modCallSiteRewrite, mulCallSiteRewrite].filter p).find?
              (·.target == .declaration ``Nat.mul) = some mulCallSiteRewrite := by
            cases h0 : p landCallSiteRewrite <;> cases h1 : p modCallSiteRewrite <;>
              simp [h0, h1, hPMul, hNe0, hNe1, hEq2]
          rw [← Array.find?_toList, hToList, hListFind]
        have hRw' : ResidentCallSite.rewriteModuleFunctions
            (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
              match rw.target with
              | .declaration d => present.contains d
              | .runtime _ => false) m = .ok fs := CompiledAbi.mapError_ok hRw
        have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.mul)
          (dstCode := mulCallSiteRewrite.body) (by rw [hFind]) hRw'
        have hCallsHelper : Calls (fun nm => isHelper nm = true) mulCallSiteRewrite.body :=
          hCallsBody.imp (fun _ eq => by rw [eq]; exact natMul_isHelper) _
        have hS2 : CodeSlots mulCallSiteRewrite.body mulCallSiteRewrite.body
            fs (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          CodeSlots.of_track hCallsHelper
            (Track.map (W := fun _ => False)
              (ResidentNatArithmetic_rewrites (absent_filter NatArithmetic_none _)))
        exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans hS1 hS2))
    refine ⟨_, .inr ⟨[ResidentNatArithmetic.mulFunction], ⟨rfl, rfl⟩,
      by simpa using hRoot, by simpa using hCallsBody⟩, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hOut i f at_
    exact ⟨g, there, (slot cells).2⟩

/-- `HelperInstalled` for `Nat.mul` (inline-cold, `.natArithmeticAvailable`). -/
def mulInstalled : HelperInstalled (· = .declaration ``Nat.mul)
    (fun _ _ p fs => p = mulCallSiteRewrite.body ∧
      fs = [ResidentNatArithmetic.mulFunction]) :=
  .of_steps (fun _ _ _ => True) (fun _ _ _ => True) (fun _ => .any) (fun _ => .any)
    (start := fun _ _ _ => ⟨trivial, trivial⟩)
    (step := by
      rintro _ _ rfl s nc light _ m out _ ok
      by_cases hS : s = .natArithmeticAvailable
      · subst hS; exact natArith_mul_stepAt ok
      · have hId := natMul_other_step_slots_id nc light hS ok
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hId i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro _ _ _ _ _ _ ⟨_, rfl⟩ _ there
      exact there ResidentNatArithmetic.mulFunction rfl)

/-- Scratch locals reserved by `mulCallSiteRewrite`. -/
def mulScratch : CallTarget → List FVarId
  | .declaration `Nat.mul =>
    [inlineLeftLocal, inlineRightLocal, inlineProductLocal, mulInlineResultLocal]
  | _ => []

/-- Every scratch local of `mulScratch` is declared by `mulCallSiteRewrite` in the artifact policy. -/
theorem mulReserved {t : CallTarget} {v : FVarId} (mem : v ∈ mulScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  unfold mulScratch at mem
  split at mem
  · refine ⟨.natArithmeticAvailable, policy_has_natArithmetic art entries,
      mulCallSiteRewrite, ?_, rfl, ?_⟩
    · simp [callSiteRewritesForStep, callSitePolicyForStep, ResidentNatArithmetic.callSiteRewrites]
    · simp only [mulCallSiteRewrite, Array.mem_def, Array.toList_map, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      exact mem
  · cases mem

/-! ### 2a. Transitive shipping of `mulGenericFunction` and unused `CompareCore` helpers -/

/-- Every pre-`.natArithmeticAvailable` step (`commonSteps`, `.numericAvailable`, `.bigNumeric`)
preserves `HasExtImport · ``Nat.mul`. -/
private theorem preMulStep_preserves_mul_import {s : ResidentLinker.Step}
    (hPre : s ∈ ResidentLinker.commonSteps.toList ∨ s = .numericAvailable ∨ s = .bigNumeric)
    {m out : FwModule} (ok : applyStep false s m = .ok out)
    (hImp : HasExtImport m ``Nat.mul) :
    HasExtImport out ``Nat.mul := by
  have hNotGetObj : (``Nat.mul : Name) ≠ ResidentRuntime.getObjTagNatDeclaration := by decide
  have hNotU32 : (``Nat.mul : Name) ≠ `UInt32.decEq := by decide
  have hNotNum : ResidentNumeric.externalDeclarations.contains ``Nat.mul = false := by decide +kernel
  have hFltNot : ∀ {a : Array Name} (p : Name → Bool), a.contains ``Nat.mul = false →
      (a.filter p).contains ``Nat.mul = false := by
    intro a p h; rw [Bool.eq_false_iff]; intro hm
    have := (Array.mem_filter.mp (Array.contains_iff_mem.mp hm)).1
    rw [Array.contains_iff_mem.mpr this] at h; cases h
  have hRtIff : ∀ {m0 m1 : FwModule} {ops : Array RuntimeOp},
      m1.imports = ops.mapIdx Fir.Wasm.runtimeImport ++ m0.imports.filter (·.operation?.isNone) →
      (HasExtImport m1 ``Nat.mul ↔ HasExtImport m0 ``Nat.mul) := by
    intro m0 m1 ops hEq; unfold HasExtImport; rw [hEq]
    exact ⟨hasExtImport_of_runtime_filter_back, hasExtImport_of_runtime_filter⟩
  have hOpUnchk : ∀ op nm fn m0,
      Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m0 ``Nat.mul)
        (internalizeOperationUnchecked op nm fn m0) := by
    intro op nm fn m0; unfold internalizeOperationUnchecked; post
    all_goals exact hRtIff rfl
  have hOpsUnchk : ∀ bs m0,
      Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m0 ``Nat.mul)
        (internalizeOperationsUnchecked bs m0) := by
    intro bs m0; unfold internalizeOperationsUnchecked; post
    all_goals first | exact Iff.rfl | exact hRtIff rfl
  have hBoxIff : ∀ m0 ops,
      Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m0 ``Nat.mul)
        (ResidentScalarBox.internalizeOperations m0 ops false) := by
    intro m0 ops; unfold ResidentScalarBox.internalizeOperations; simp only [Bool.false_eq_true, ite_false]; post
    all_goals exact hasExtImport_of_runtime_u32_filter hNotU32 rfl
  have hLit : ∀ pred m0,
      Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m0 ``Nat.mul)
        (internalizeMatching pred m0 false) := by
    intro pred m0; unfold internalizeMatching; simp only [Bool.false_eq_true, ite_false]; post
    exact hRtIff rfl
  have hIff : HasExtImport out ``Nat.mul ↔ HasExtImport m ``Nat.mul := by
    have hS : s = .getTag ∨ s = .isShared ∨ s = .getObjTagNatAvailable ∨ s = .readProjections ∨
        s = .allocator ∨ s = .closureProjections ∨ s = .closureMatches ∨ s = .constructors ∨
        s = .immediateNaturals ∨ s = .partialApplications ∨ s = .setters ∨ s = .increments ∨
        s = .releases ∨ s = .tagSetters ∨ s = .cacheSets ∨ s = .scalarBoxesAvailable ∨
        s = .numericAvailable ∨ s = .bigNumeric := by
      rcases hPre with hC | rfl | rfl
      · simp only [ResidentLinker.commonSteps, List.mem_cons, List.not_mem_nil, or_false] at hC; tauto
      · tauto
      · tauto
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentRuntime.internalizeGetTag m false) := by
        unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
          validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        have h := hOpUnchk _ _ _ _ _ ‹_›; exact h
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentRuntime.internalizeIsShared m false) := by
        unfold ResidentRuntime.internalizeIsShared internalizeOperation validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        exact hOpUnchk _ _ _ _ _ ‹_›
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentRuntime.internalizeGetObjTagNat m false) := by
        unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        all_goals first
          | exact Iff.rfl
          | exact ⟨hasExtImport_of_filter_back, hasExtImport_of_decl_filter hNotGetObj⟩
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentRuntime.internalizeReadProjections m false) := by
        unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        exact hOpsUnchk _ _ _ ‹_›
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentAllocator.install m false) := by
        unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]; post
        all_goals exact Iff.rfl
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentRuntime.internalizeClosureProjections m false) := by
        unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        have h1 := hOpsUnchk _ _ _ ‹_›
        split at h1
        · simpa [installClosureApplicationGlobals, HasExtImport] using h1
        · exact h1
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentRuntime.internalizeClosureMatches m false) := by
        unfold ResidentRuntime.internalizeClosureMatches validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        all_goals first | exact Iff.rfl | (have h := hOpsUnchk _ _ _ ‹_›; exact h)
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentConstructor.internalizeConstructors m false) := by
        unfold ResidentConstructor.internalizeConstructors; simp only [Bool.false_eq_true, ite_false]; post
        exact hRtIff rfl
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      exact hLit _ _ out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentClosureAllocation.internalizePartialApplications m false) := by
        unfold ResidentClosureAllocation.internalizePartialApplications
        simp only [Bool.false_eq_true, ite_false]; post
        exact hRtIff rfl
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentMutation.internalizeSetters m false) := by
        unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]; post
        exact mutation_bindings_imports_iff _ m _ ‹_›
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentReferenceCount.internalizeIncrements m false) := by
        unfold ResidentReferenceCount.internalizeIncrements; simp only [Bool.false_eq_true, ite_false]; post
        exact hRtIff rfl
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentRelease.internalizeReleases m false) := by
        unfold ResidentRelease.internalizeReleases; simp only [Bool.false_eq_true, ite_false]; post
        exact (hRtIff rfl).trans (hRtIff rfl)
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentMutation.internalizeTagSetters m false) := by
        unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]; post
        exact mutation_bindings_imports_iff _ m _ ‹_›
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentCache.internalizeCacheSets m false) := by
        unfold ResidentCache.internalizeCacheSets; simp only [Bool.false_eq_true, ite_false]; post
        all_goals first
          | exact Iff.rfl
          | exact hRtIff rfl
          | (have hEq := cacheAwareRewind_imports _ _ _ ‹_›; exact hRtIff hEq)
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      exact hBoxIff m _ out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r ``Nat.mul ↔ HasExtImport m ``Nat.mul)
          (ResidentNumeric.internalizeAvailable m false) := by
        unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
        exact ⟨hasExtImport_of_filter_back, hasExtImport_of_notContains_filter (hFltNot _ hNotNum)⟩
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hEq := bigNumeric_imports_eq m out (CompiledAbi.mapError_ok ok)
      simp only [HasExtImport, hEq]
  exact hIff.mpr hImp

private theorem applySteps_preserves_mul_import :
    ∀ (xs : List ResidentLinker.Step) (m out : FwModule),
      (∀ s ∈ xs, s ∈ ResidentLinker.commonSteps.toList ∨ s = .numericAvailable ∨ s = .bigNumeric) →
      applySteps false xs m = .ok out →
      HasExtImport m ``Nat.mul → HasExtImport out ``Nat.mul
  | [], m, out, _, ok, hImp => by simp [applySteps, pure, Except.pure] at ok; subst ok; exact hImp
  | s :: xs, m, out, hPre, ok, hImp => by
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    exact applySteps_preserves_mul_import xs mid out (fun x hx => hPre x (by simp [hx])) h2
      (preMulStep_preserves_mul_import (hPre s (by simp)) h1 hImp)

private theorem applyPersistentPlan_preserves_mul_import {xs : Array ResidentLinker.Step}
    {m out : FwModule}
    (hPre : ∀ s ∈ xs.toList, s ∈ ResidentLinker.commonSteps.toList ∨ s = .numericAvailable ∨ s = .bigNumeric)
    (ok : applyPersistentPlan xs m = .ok out)
    (hImp : HasExtImport m ``Nat.mul) :
    HasExtImport out ``Nat.mul := by
  rcases applyPersistentPlan_extImport_iff (n := ``Nat.mul) ok with rfl | ⟨p, hSteps, hIff⟩
  · exact hImp
  · exact hIff.mpr (applySteps_preserves_mul_import xs.toList (probeModule m) p hPre hSteps
      (by simpa [HasExtImport, probeModule] using hImp))

private theorem applySteps_mulGeneric_has :
    ∀ (xs : List ResidentLinker.Step) (m out : FwModule),
      .natArithmeticAvailable ∈ xs →
      (∀ pre post, xs = pre ++ .natArithmeticAvailable :: post →
        ∀ s ∈ pre, s ∈ ResidentLinker.commonSteps.toList ∨ s = .numericAvailable ∨ s = .bigNumeric) →
      applySteps false xs m = .ok out →
      HasExtImport m ``Nat.mul →
      Has out.functions [ResidentNatArithmetic.mulGenericFunction] := by
  intro xs
  induction xs with
  | nil => intro _ _ hIn _ _ _; cases hIn
  | cons s xs ih =>
    intro m out hIn hPreOnly ok hImp
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    by_cases hS : s = .natArithmeticAvailable
    · subst hS
      have hGen : ResidentNatArithmetic.mulGenericFunction ∈ mid.functions :=
        (natArithmeticAvailable_installs_op .mul hImp h1).2.2.1 rfl
      have hHasMid : Has mid.functions [ResidentNatArithmetic.mulGenericFunction] := by
        intro f hf; cases List.mem_singleton.mp hf; exact ⟨_, hGen, .refl _⟩
      have hStay := HelperStays.steps xs mid out h2
      intro f hf
      obtain ⟨g, hg, hSame⟩ := hHasMid f hf
      obtain ⟨h, hh, hSame'⟩ := hStay g hg (hSame.settled (by
        cases List.mem_singleton.mp hf; exact natMulGeneric_settled))
      exact ⟨h, hh, hSame.trans hSame'⟩
    · have hInTail : .natArithmeticAvailable ∈ xs := (List.mem_cons.mp hIn).resolve_left (Ne.symm hS)
      obtain ⟨pre, post, hSplit⟩ := List.append_of_mem hInTail
      have hSPre : s ∈ ResidentLinker.commonSteps.toList ∨ s = .numericAvailable ∨ s = .bigNumeric :=
        hPreOnly (s :: pre) post (by rw [hSplit]; rfl) s (by simp)
      exact ih mid out hInTail
        (fun pre' post' hEq' x hx =>
          hPreOnly (s :: pre') post' (by rw [hEq']; rfl) x (by simp [hx])) h2
        (preMulStep_preserves_mul_import hSPre h1 hImp)

private theorem walkPre_mul_import (nFuncs : Nat) (x : FwModule) :
    ∀ (pre0 rest : List ResidentLinker.Step)
      (pending : Array ResidentLinker.Step) (m : FwModule),
      (∀ st ∈ pre0, st ∈ ResidentLinker.commonSteps.toList) →
      (∀ st ∈ pending.toList, st ∈ ResidentLinker.commonSteps.toList) →
      HasExtImport m ``Nat.mul →
      applyStepsPlanned nFuncs (pre0 ++ rest) pending m = .ok x →
      ∃ pending' m',
        (∀ st ∈ pending'.toList, st ∈ ResidentLinker.commonSteps.toList) ∧
        HasExtImport m' ``Nat.mul ∧
        applyStepsPlanned nFuncs rest pending' m' = .ok x
  | [], rest, pending, m, _, hPend, hI, hRun => ⟨pending, m, hPend, hI, hRun⟩
  | st :: pre0, rest, pending, m, hPre, hPend, hI, hRun => by
    rw [List.cons_append, applyStepsPlanned] at hRun
    split at hRun
    · obtain ⟨a, hPlan, hRun'⟩ := bind_ok hRun
      have hIa := applyPersistentPlan_preserves_mul_import (fun z hz => .inl (hPend z hz)) hPlan hI
      exact walkPre_mul_import nFuncs x pre0 rest #[] (helperTailCalls nFuncs a)
        (fun z hz => hPre z (by simp [hz])) (by simp)
        (by simpa [HasExtImport, helperTailCalls] using hIa) hRun'
    · split at hRun
      · obtain ⟨a, hPlan, hMore⟩ := bind_ok hRun
        obtain ⟨b, hStep, hRun'⟩ := bind_ok hMore
        have hIa := applyPersistentPlan_preserves_mul_import (fun z hz => .inl (hPend z hz)) hPlan hI
        have hIb := preMulStep_preserves_mul_import (.inl (hPre st (by simp))) hStep hIa
        exact walkPre_mul_import nFuncs x pre0 rest #[] b
          (fun z hz => hPre z (by simp [hz])) (by simp) hIb hRun'
      · exact walkPre_mul_import nFuncs x pre0 rest (pending.push st) m
          (fun z hz => hPre z (by simp [hz]))
          (fun z hz => by
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
            rcases hz with h1 | rfl
            · exact hPend z h1
            · exact hPre z (by simp)) hI hRun

private theorem tailRun_mul (nFuncs : Nat) (m' x : FwModule) :
    ∀ (tl : List ResidentLinker.Step) (pend : Array ResidentLinker.Step),
      (∀ st ∈ tl, isTailCallStep st = false ∧ requiresMaterializedBodies st = false) →
      applyStepsPlanned nFuncs (tl ++ [.directSelfTailCallsAvailable]) pend m' = .ok x →
      ∃ a, applyPersistentPlan (pend ++ tl.toArray) m' = .ok a ∧
        x = helperTailCalls nFuncs a
  | [], pend, _, hR => by
    rw [List.nil_append, applyStepsPlanned] at hR
    simp only [isTailCallStep, ↓reduceIte] at hR
    obtain ⟨a, hPlan, hEnd⟩ := bind_ok hR
    rw [applyStepsPlanned] at hEnd
    simp only [applyPersistentPlan, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at hEnd
    exact ⟨a, by simpa using hPlan, hEnd.symm⟩
  | st :: tl, pend, hNB, hR => by
    have ⟨hNT, hNM⟩ := hNB st (by simp)
    rw [List.cons_append, applyStepsPlanned] at hR
    simp only [hNT, hNM, Bool.false_eq_true, ↓reduceIte] at hR
    obtain ⟨a, hPlan, hEq⟩ := tailRun_mul nFuncs m' x tl (pend.push st)
      (fun z hz => hNB z (by simp [hz])) hR
    have hArrEq : pend.push st ++ tl.toArray = pend ++ (st :: tl).toArray := by
      apply Array.toList_inj.mp; simp
    rw [hArrEq] at hPlan; exact ⟨a, hPlan, hEq⟩

private theorem mulGeneric_has_of_steps {nFuncs : Nat} {s x : FwModule}
    {pre tail : List ResidentLinker.Step}
    (hPreSub : ∀ st ∈ pre, st ∈ ResidentLinker.commonSteps.toList)
    (hTailDef : tail = ResidentLinker.closedApplicationFamilySteps.toList.dropLast)
    (hImpS : HasExtImport s ``Nat.mul)
    (hSteps : applyStepsPlanned nFuncs (pre ++ (tail ++ [.directSelfTailCallsAvailable])) #[] s = .ok x) :
    Has x.functions [ResidentNatArithmetic.mulGenericFunction] := by
  have hInTail : .natArithmeticAvailable ∈ tail := by
    rw [hTailDef]; simp [ResidentLinker.closedApplicationFamilySteps]
  have hTailPlain : ∀ st ∈ tail,
      isTailCallStep st = false ∧ requiresMaterializedBodies st = false := by
    rw [hTailDef]; decide +kernel
  obtain ⟨pending', m', hPend', hIm', hRest⟩ :=
    walkPre_mul_import nFuncs x pre (tail ++ [.directSelfTailCallsAvailable])
      #[] s hPreSub (by simp) hImpS hSteps
  obtain ⟨a, hPlan, hEqX⟩ := tailRun_mul nFuncs m' x tail pending' hTailPlain hRest
  rcases persistentPlan _ m' a hPlan with ⟨hEmpty, _⟩ | ⟨pPlan, _, r⟩
  · have hPos : 0 < (pending' ++ tail.toArray).size := by
      have : 0 < tail.length := List.length_pos_of_mem hInTail
      simp; omega
    have hZ := Array.isEmpty_iff_size_eq_zero.mp hEmpty; omega
  · have hHasP : Has pPlan.functions [ResidentNatArithmetic.mulGenericFunction] := by
      refine applySteps_mulGeneric_has _ (probeModule m') pPlan
        (by simp [hInTail]) (fun pre1 post1 hEq1 st hst => ?_) r.steps
        (by simpa [HasExtImport, probeModule] using hIm')
      rw [Array.toList_append, List.toList_toArray, hTailDef] at hEq1
      have hTailExp : ResidentLinker.closedApplicationFamilySteps.toList.dropLast =
          [.numericAvailable, .bigNumeric] ++ .natArithmeticAvailable ::
          [.fixedWidthAvailable, .floatAvailable, .arraysTrustedAvailable,
           .byteArraysTrustedAvailable, .natModAvailable, .natShiftAvailable,
           .platformAvailable, .usizeAvailable, .stringOperationsAvailable,
           .hashAvailable, .nameAvailable, .stringLiterals, .fallbacksAvailable] := rfl
      rw [hTailExp, ← List.append_assoc] at hEq1
      have hNotInL : .natArithmeticAvailable ∉ pending'.toList ++ [.numericAvailable, .bigNumeric] := by
        intro hm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hC | hN | hB
        · have := hPend' _ hC; simp [ResidentLinker.commonSteps] at this
        · cases hN
        · cases hB
      have hNotInR : .natArithmeticAvailable ∉ ([.fixedWidthAvailable, .floatAvailable,
          .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
          .natShiftAvailable, .platformAvailable, .usizeAvailable,
          .stringOperationsAvailable, .hashAvailable, .nameAvailable,
          .stringLiterals, .fallbacksAvailable] : List ResidentLinker.Step) := by
        intro hm; simp at hm
      have hPreEq : pre1 = pending'.toList ++ [.numericAvailable, .bigNumeric] := by
        have hUniq : ∀ (l1 l2 r1 r2 : List ResidentLinker.Step) (x : ResidentLinker.Step),
            x ∉ l1 → x ∉ r1 → l1 ++ x :: r1 = l2 ++ x :: r2 → l2 = l1 := by
          intro l1
          induction l1 with
          | nil =>
            intro l2 r1 r2 x _ hR1 hE
            cases l2 with
            | nil => rfl
            | cons b bs =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hE
              exact absurd (hE.2 ▸ List.mem_append_right bs (List.mem_cons_self ..)) hR1
          | cons a as ih =>
            intro l2 r1 r2 x hL1 hR1 hE
            cases l2 with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hE
              exact absurd (hE.1 ▸ List.mem_cons_self ..) hL1
            | cons b bs =>
              simp only [List.cons_append, List.cons.injEq] at hE
              rw [← hE.1]; congr 1
              exact ih bs r1 r2 x (fun hm => hL1 (List.mem_cons_of_mem _ hm)) hR1 hE.2
        exact hUniq (pending'.toList ++ [.numericAvailable, .bigNumeric]) pre1 _ post1
          .natArithmeticAvailable hNotInL hNotInR hEq1
      rw [hPreEq] at hst
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with hC | rfl | rfl
      · exact .inl (hPend' st hC)
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    have hHasA : Has a.functions [ResidentNatArithmetic.mulGenericFunction] :=
      plan_new r hHasP (fun f hf => by
        cases List.mem_singleton.mp hf
        exact ⟨natMulDivHelpers_nonempty _ (by simp [natMulDivHelpers]), natMulGeneric_isHelper⟩)
    rw [hEqX]
    have hStayT := tails_stay nFuncs a
    intro f hf
    obtain ⟨g, hg, hSame⟩ := hHasA f hf
    obtain ⟨h, hh, hSame'⟩ := hStayT g hg (hSame.settled (by
      cases List.mem_singleton.mp hf; exact natMulGeneric_settled))
    exact ⟨h, hh, hSame.trans hSame'⟩

/-- When `art.source` has a non-panic import for `` `Nat.mul ``, `compileBinaryArtifact` ships
`ResidentNatArithmetic.mulGenericFunction` into `art.linked.functions` (`Kept`). -/
private theorem compiled_mulGeneric_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hImpSrc : HasNonPanicExtImport art.source ``Nat.mul) :
    Kept art.linked.functions [ResidentNatArithmetic.mulGenericFunction] := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hEqs : art.source = source ∧ art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    exact ⟨rfl, rfl⟩
  rw [hEqs.1] at hImpSrc; rw [hEqs.2]
  have hImpPrep : HasNonPanicExtImport (prepare source) ``Nat.mul := by
    unfold HasNonPanicExtImport prepare rewrite; dsimp only
    split
    · exact hImpSrc
    · obtain ⟨i, hi, hBoth⟩ := Array.any_eq_true'.mp hImpSrc
      have hDecl : i.declaration? = some ``Nat.mul :=
        beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hBoth).1
      cases hK : i.key with
      | runtime _ => simp [Fir.Wasm.Import.declaration?, hK] at hDecl
      | external d =>
        refine Array.any_eq_true'.mpr ⟨i, Array.mem_map.mpr ⟨i, hi, by simp [hK]⟩, hBoth⟩
  have hLink := CompiledAbi.mapError_ok hMade
  unfold ResidentPanicReport.link at hLink
  obtain ⟨⟨p, d'⟩, hInstPR, hLink⟩ := bind_ok hLink; dsimp only at hLink
  obtain ⟨l, hLM, hLink⟩ := bind_ok hLink
  obtain ⟨r, hLast, hLink⟩ := bind_ok hLink
  cases hLink
  have hImpP : HasExtImport p ``Nat.mul :=
    (hasExtImport_of_installFunctions hInstPR).mpr hImpPrep
  set policy := ResidentLinker.closedApplicationAvailablePolicy (prepare source)
    (entries.map Fir.Wasm.Symbol.binaryName)
  have hLM' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l :=
    CompiledAbi.mapError_ok hLM
  have hKeptL : Kept l.functions [ResidentNatArithmetic.mulGenericFunction] := by
    unfold ResidentLinker.linkModule at hLM'
    have hOnce : policy.validateEachStep = false := rfl
    simp only [hOnce, Bool.false_eq_true, ↓reduceIte] at hLM'
    obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
    split at hLM'
    case h_2 => cases hLM'
    have hPub : policy.publicExports = some (entries.map Fir.Wasm.Symbol.binaryName ++
        ResidentLinker.allocatorExports) := rfl
    simp only [hPub, Option.map_some] at hLM'
    obtain ⟨routed, hRoute, hLM'⟩ := bind_ok hLM'
    obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
    obtain ⟨s, hTailSrc, hLM'⟩ := bind_ok hLM'
    split at hLM'
    case h_2 => cases hLM'
    rename_i hValS
    obtain ⟨x, hSteps, hLM'⟩ := bind_ok hLM'
    obtain ⟨y, hPruned, hLM'⟩ := bind_ok hLM'
    obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
    cases hLM'
    have hImpS : HasExtImport s ``Nat.mul := by
      have hFront : Linker.Front { policy with
          publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s :=
        ⟨routed, by simpa [hPub] using hRoute, hTailSrc, hValS⟩
      exact (hasExtImport_of_front hFront).mpr hImpP
    have hPolSteps : policy.steps.toList =
        (ResidentLinker.availableCommonSteps (prepare source)).toList ++
        (ResidentLinker.closedApplicationFamilySteps.toList.dropLast ++
          [.directSelfTailCallsAvailable]) := by
      simp only [policy, ResidentLinker.closedApplicationAvailablePolicy, Array.toList_append]
      congr 1
    have hPreSub : ∀ st ∈ (ResidentLinker.availableCommonSteps (prepare source)).toList,
        st ∈ ResidentLinker.commonSteps.toList := by
      intro st hst
      have := Array.mem_filter.mp (Array.mem_toList_iff.mp hst)
      exact Array.mem_toList_iff.mpr this.1
    have hHasX : Has x.functions [ResidentNatArithmetic.mulGenericFunction] :=
      mulGeneric_has_of_steps hPreSub rfl hImpS (hPolSteps ▸ hSteps)
    obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape (CompiledAbi.mapError_ok hPruned)
    generalize place names at_ old new _ = ρ at pruned
    intro f hf ⟨h, hThere, hName⟩
    obtain ⟨k, hIn, hSame⟩ := hHasX f hf
    have hThereList : h ∈ l.functions.toList := by simpa using hThere
    rw [pruned.functions] at hThereList
    obtain ⟨h', hMem', rfl⟩ := List.mem_map.mp hThereList
    have hAlive := (List.mem_filter.mp hMem').2
    refine ⟨{ k with body := Linker.regl ρ k.body }, ?_,
      hSame.name, hSame.params, hSame.results, hSame.locals, ?_⟩
    · have hInOut : { k with body := Linker.regl ρ k.body } ∈ l.functions.toList := by
        rw [pruned.functions]
        refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using hIn, ?_⟩, rfl⟩
        have hNameK : k.name = h'.name := hSame.name.trans hName.symm
        have hLive : live k.name = live h'.name := congrArg live hNameK
        rw [hLive]; exact hAlive
      simpa using hInOut
    · dsimp only; rw [hSame.body]
      cases List.mem_singleton.mp hf; exact natMulGeneric_still ρ
  intro f hf ⟨h, hAt, hName⟩
  have hF : Linker.Free f.name := by cases List.mem_singleton.mp hf; exact natMulGeneric_free
  have hThere : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, hMemK, hEq⟩ := reserveRange_names hLast hAt
    rcases installBounds_names hMemK with hBad | ⟨k', hMemK', hEq'⟩
    · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hF.2.1
    · exact ⟨k', hMemK', hEq'.trans (hEq.trans hName)⟩
  obtain ⟨k, hAtK, hSame⟩ := hKeptL f hf hThere
  have hNamed : Linker.Free k.name := hSame.name ▸ hF
  exact ⟨k, reserveRange_keeps hLast (installBounds_keeps _ _ hAtK hNamed) hNamed.1, hSame⟩

/-- The 8 extra `CompareCoreInstalled` helpers not called by `Nat.mul`, which may or may not
survive dead-code pruning depending on whether the source program also uses `Int` / `Nat.dec*`. -/
private def compareExtraHelpers : List FwFunction :=
  [ResidentBigNumeric.integerCountFunction,
   ResidentBigNumeric.integerLowFunction,
   ResidentBigNumeric.integerHighFunction,
   ResidentBigNumeric.magnitudeCountFunction,
   ResidentBigNumeric.magnitudeLowFunction,
   ResidentBigNumeric.magnitudeHighFunction,
   ResidentBigNumeric.compareAtFunction,
   ResidentBigNumeric.compareFunction]

private theorem settled_of_checks (f : FwFunction)
    (hName : f.name ≠ ResidentAllocator.rewindName)
    (hNoRt : hasRuntimeCall f.body = false)
    (hHelpers : (declCalls f.body).all isHelper = true)
    (hTail : containsDirectSelfTailCall f f.body = false) :
    Settled f :=
  ⟨hName, calls_of_declCalls f.body hNoRt (fun nm hnm => List.all_eq_true.mp hHelpers nm hnm), hTail⟩

private theorem compareExtraHelpers_settled : ∀ f ∈ compareExtraHelpers, Settled f := by
  intro f hf
  simp only [compareExtraHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact settled_of_checks _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

mutual
private def noGlobals : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: rest => noGlobalsOne i && noGlobals rest

private def noGlobalsOne : Fir.Wasm.Instruction → Bool
  | .globalGet _ _ | .globalSet _ _ => false
  | .block _ b | .loop _ b => noGlobals b
  | .ifElse t e => noGlobals t && noGlobals e
  | _ => true
end

private theorem still_of_noGlobals {body : List Fir.Wasm.Instruction} (h : noGlobals body = true) :
    Still body := by
  intro ρ
  have hMut : ∀ k,
      (∀ (i : Fir.Wasm.Instruction), sizeOf i ≤ k → noGlobalsOne i = true → Linker.reglOne ρ i = i) ∧
      (∀ (b : List Fir.Wasm.Instruction), sizeOf b ≤ k → noGlobals b = true → Linker.regl ρ b = b) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i hi => by cases i <;> simp at hi, fun b hb => ?_⟩
      cases b with
      | nil => intro _; simp [Linker.regl]
      | cons _ _ => simp at hb
    | succ k ih =>
      refine ⟨fun i hi hNG => ?_, fun b hb hNG => ?_⟩
      · cases i with
        | globalGet _ _ | globalSet _ _ => simp [noGlobalsOne] at hNG
        | block lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hi; omega
          simp [Linker.reglOne, ih.2 b hSub hNG]
        | loop lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hi; omega
          simp [Linker.reglOne, ih.2 b hSub hNG]
        | ifElse t e =>
          have hSubT : sizeOf t ≤ k := by simp at hi; omega
          have hSubE : sizeOf e ≤ k := by simp at hi; omega
          simp only [noGlobalsOne, Bool.and_eq_true] at hNG
          simp [Linker.reglOne, ih.2 t hSubT hNG.1, ih.2 e hSubE hNG.2]
        | _ => simp [Linker.reglOne]
      · cases b with
        | nil => simp [Linker.regl]
        | cons hd tl =>
          have hSubH : sizeOf hd ≤ k := by simp at hb; omega
          have hSubT : sizeOf tl ≤ k := by simp at hb; omega
          simp only [noGlobals, Bool.and_eq_true] at hNG
          simp [Linker.regl, ih.1 hd hSubH hNG.1, ih.2 tl hSubT hNG.2]
  exact (hMut (sizeOf body)).2 body (Nat.le_refl _) h

private theorem compareExtraHelpers_still : ∀ f ∈ compareExtraHelpers, Still f.body := by
  intro f hf
  simp only [compareExtraHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact still_of_noGlobals (by decide +kernel)

private theorem compareExtraHelpers_free : ∀ f ∈ compareExtraHelpers, Linker.Free f.name := by
  intro f hf
  simp only [compareExtraHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide⟩

private theorem compareExtraHelpers_real :
    ∀ f ∈ compareExtraHelpers, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [compareExtraHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide +kernel⟩

private theorem compiled_compareExtra_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} (ok : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions compareExtraHelpers := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq]
  refine link_tail_batch_ships (target := .bigNumeric)
    compareExtraHelpers_settled compareExtraHelpers_still compareExtraHelpers_free
    compareExtraHelpers_real ?_ rfl ?_ (CompiledAbi.mapError_ok hMade)
  · intro m0 out0 h0
    have ⟨hInt, _⟩ := bigNumeric_step_installs_all h0
    intro f hf
    simp only [compareExtraHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨_, hInt _ ?_, .refl _⟩;
       simp [ResidentBigNumeric.internalFunctions,
         ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions])
  · simpa [ResidentLinker.closedApplicationAvailablePolicy] using
      closedFamily_split (prepare source) .bigNumeric
        (by simp [ResidentLinker.closedApplicationFamilySteps])

end LinkerSide

/-! ## Section 3: Closed-Set Module Extension & `MulFullInstalled` Bridge

`LinkerNatMulDiv.MulFullInstalled` extends `NatDecisionCoreInstalled` (which includes the 8
`CompareCore` integer/compare helpers that `Nat.mul` never calls and dead-code pruning may
omit). Here we construct a virtual extension `(sm', n')` of `(art.linked, translated art.linked rows)`
that appends only the pruned `CompareCore` helpers after `n.funcs` and normalizes unreachable
`functionTerminal` tails on the 12 `Nat.mul` closure helpers, then prove that `Wasm.run` on the
12-helper closed set is **100% identical** between `n'` and `n`. -/

section VirtualExtension

mutual
/-- A Wasm instruction whose control flow and direct calls stay inside the closed function index set `S`. -/
private def CallsIn (S : Nat → Prop) : Wasm.Instruction → Prop
  | .call k => S k
  | .block _ _ body [] [] => CallsInList S body
  | .loop 0 _ body [] [] => CallsInList S body
  | .iff _ _ t e [] [] => CallsInList S t ∧ CallsInList S e
  | .br _ | .ret => True
  | i => FirTalos.ExecSteps.ordinary i = true

private def CallsInList (S : Nat → Prop) : Wasm.Program → Prop
  | [] => True
  | i :: rest => CallsIn S i ∧ CallsInList S rest
end

private theorem callsInList_iff {S : Nat → Prop} {p : Wasm.Program} :
    CallsInList S p ↔ ∀ i ∈ p, CallsIn S i := by
  induction p with
  | nil => simp [CallsInList]
  | cons i rest ih => simp [CallsInList, ih]

mutual
/-- Syntactic guard that an emitted program has no `.br d` targeting an enclosing block at depth `d`. -/
private def noBreakAt : Nat → Wasm.Program → Bool
  | _, [] => true
  | d, i :: rest => noBreakInst d i && noBreakAt d rest

private def noBreakInst : Nat → Wasm.Instruction → Bool
  | d, .br k => k != d
  | d, .block _ _ body [] [] => noBreakAt (d + 1) body
  | d, .loop 0 _ body [] [] => noBreakAt (d + 1) body
  | d, .iff _ _ t e [] [] => noBreakAt (d + 1) t && noBreakAt (d + 1) e
  | _, .call _ | _, .ret => true
  | _, i => FirTalos.ExecSteps.ordinary i
end

/-- Syntactic guard that an emitted program can never return `.Fallthrough`. -/
private def neverFalls : Wasm.Program → Bool
  | [] => false
  | .ret :: _ => true
  | .unreachable :: _ => true
  | .br _ :: _ => true
  | .loop 0 _ b [] [] :: rest => neverFalls b || neverFalls rest
  | .iff _ _ t e [] [] :: rest =>
      (neverFalls t && noBreakAt 0 t && neverFalls e && noBreakAt 0 e) || neverFalls rest
  | _ :: rest => neverFalls rest

private theorem execOne_zero_outOfFuel (m : Wasm.Module) (st : Store Unit)
    (ls : Wasm.Locals) (i : Wasm.Instruction) :
    Wasm.execOne 0 m st ls i {} = .OutOfFuel := by
  rw [Wasm.execOne.eq_def]

private theorem ordinary_execOne_eq_one {m : Wasm.Module} {st : Store Unit} {ls : Wasm.Locals}
    {i : Wasm.Instruction} (fuel : Nat) (hOrd : FirTalos.ExecSteps.ordinary i = true) :
    Wasm.execOne (fuel + 1) m st ls i {} = Wasm.execOne 1 m st ls i {} := by
  have hLoc := FirTalos.ExecSteps.ordinary_local (m := m) (env := {}) (st := st) (s := ls) hOrd
  exact Wasm.execOne_fuel_mono (by omega) (fun h => by rw [h] at hLoc; exact hLoc)

private theorem ordinary_execOne_agree {m1 m2 : Wasm.Module}
    (hMem : m1.memory = m2.memory) (hExtra : m1.extraMemories = m2.extraMemories)
    {st : Store Unit} {ls : Wasm.Locals} {i : Wasm.Instruction}
    (hOrd : FirTalos.ExecSteps.ordinary i = true) :
    Wasm.execOne 1 m1 st ls i {} = Wasm.execOne 1 m2 st ls i {} := by
  have h64 : m1.memIs64 = m2.memIs64 := by simp only [Wasm.Module.memIs64, hMem]
  have hCap : st.memoryCap m1 0 = st.memoryCap m2 0 := by
    simp only [Wasm.Store.memoryCap, Wasm.Module.memoryCap, hMem, hExtra]
  cases i with
  | memorySize => simp only [Wasm.execOne.eq_def, h64]
  | memoryGrow => simp only [Wasm.execOne.eq_def, hCap]
  | _ => first
    | exact absurd hOrd Bool.false_ne_true
    | simp only [Wasm.execOne.eq_def]

/-- `Wasm.exec` on a program with `noBreakAt d` never produces `.Break d`. -/
private theorem exec_noBreakAt :
    ∀ (fuel : Nat) (m : Wasm.Module) (st : Store Unit) (ls : Wasm.Locals)
      (p : Wasm.Program) (d : Nat),
      noBreakAt d p = true →
      ∀ st' s', Wasm.exec fuel m st ls p {} ≠ .Break d st' s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro m st ls p d _ st' s'
    cases p with
    | nil => simp [Wasm.exec]
    | cons i rest => simp [Wasm.exec, execOne_zero_outOfFuel]
  | succ fuel ihF =>
    intro m st ls p d hNB st' s'
    induction p generalizing st ls with
    | nil => simp [Wasm.exec]
    | cons i rest ih =>
      simp only [noBreakAt, Bool.and_eq_true] at hNB
      simp only [Wasm.exec]
      cases h1 : Wasm.execOne (fuel + 1) m st ls i {} with
      | Fallthrough st1 s1 => exact ih st1 s1 hNB.2
      | Break k st1 s1 =>
        intro hEq; cases hEq
        have hI := hNB.1
        unfold noBreakInst at hI
        split at hI
        · rename_i j
          rw [FirTalos.ExecSteps.execOne_br_eq] at h1; cases h1
          exact (bne_iff_ne.mp hI) rfl
        · rename_i p0 r0 body
          rw [FirTalos.ExecSteps.execOne_block_eq] at h1
          cases hB : Wasm.exec fuel m st ls body {} with
          | Break j st2 s2 =>
            rw [hB] at h1
            cases j with
            | zero => cases h1
            | succ j' =>
              have hEqJ : j' = d := by injection h1
              subst hEqJ
              exact ihF m st ls body (j' + 1) hI st2 s2 hB
          | _ => rw [hB] at h1; cases h1
        · rename_i r0 body
          rw [Wasm.execOne_loop_succ] at h1
          cases hB : Wasm.exec fuel m st ls body {} with
          | Break j st2 s2 =>
            rw [hB] at h1
            cases j with
            | zero =>
              have hRec := ihF m st2 { s2 with values := ls.values } [.loop 0 r0 body] d
                (by simp [noBreakAt, noBreakInst, hI]) st' s'
              simp only [Wasm.exec] at hRec
              dsimp only at h1
              rw [List.take_zero, List.drop_zero, List.nil_append] at h1
              rw [h1] at hRec; exact hRec rfl
            | succ j' =>
              have hEqJ : j' = d := by injection h1
              subst hEqJ
              exact ihF m st ls body (j' + 1) hI st2 s2 hB
          | _ => rw [hB] at h1; cases h1
        · rename_i p0 r0 t e
          simp only [Bool.and_eq_true] at hI
          by_cases hShape : ∃ c vs, ls.values = .i32 c :: vs
          · obtain ⟨c, vs, hEqV⟩ := hShape
            obtain ⟨ps, lcs, vals⟩ := ls; cases hEqV
            rw [FirTalos.ExecSteps.execOne_iff_eq] at h1
            cases hB : Wasm.exec fuel m st ⟨ps, lcs, vs⟩ (if c ≠ 0 then t else e) {} with
            | Break j st2 s2 =>
              rw [hB] at h1
              cases j with
              | zero => cases h1
              | succ j' =>
                have hEqJ : j' = d := by injection h1
                subst hEqJ
                by_cases hc : c ≠ 0
                · rw [ite_eq_left hc] at hB; exact ihF m st ⟨ps, lcs, vs⟩ t (j' + 1) hI.1 st2 s2 hB
                · rw [ite_eq_right hc] at hB; exact ihF m st ⟨ps, lcs, vs⟩ e (j' + 1) hI.2 st2 s2 hB
            | _ => rw [hB] at h1; cases h1
          · obtain ⟨_, hInv⟩ := FirTalos.ExecSteps.execOne_iff_shape (m := m) (env := {})
              (f := fuel) (st := st) (s := ls) (p := p0) (r := r0) (yes := t) (no := e)
              (fun c vs h => hShape ⟨c, vs, h⟩)
            rw [hInv] at h1; cases h1
        · rw [FirTalos.ExecSteps.execOne_call_eq] at h1
          cases hRun : Wasm.run fuel m _ st ls.values {} <;> rw [hRun] at h1 <;> cases h1
        · rw [FirTalos.ExecSteps.execOne_ret_eq] at h1; cases h1
        · have hLoc := FirTalos.ExecSteps.ordinary_local (m := m) (env := {}) (st := st) (s := ls) hI
          rw [ordinary_execOne_eq_one fuel hI] at h1
          rw [h1] at hLoc; exact hLoc
      | _ => simp

/-- `Wasm.exec` on a program with `neverFalls` never produces `.Fallthrough`. -/
private theorem exec_neverFalls :
    ∀ (fuel : Nat) (m : Wasm.Module) (st : Store Unit) (ls : Wasm.Locals) (p : Wasm.Program),
      neverFalls p = true →
      ∀ st' s', Wasm.exec fuel m st ls p {} ≠ .Fallthrough st' s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro m st ls p hNF st' s'
    cases p with
    | nil => simp [neverFalls] at hNF
    | cons i rest => simp [Wasm.exec, execOne_zero_outOfFuel]
  | succ fuel ihF =>
    intro m st ls p hNF st' s'
    induction p generalizing st ls with
    | nil => simp [neverFalls] at hNF
    | cons i rest ih =>
      simp only [Wasm.exec]
      cases h1 : Wasm.execOne (fuel + 1) m st ls i {} with
      | Fallthrough st1 s1 =>
        cases i with
        | ret => rw [FirTalos.ExecSteps.execOne_ret_eq] at h1; cases h1
        | unreachable =>
          have hU : Wasm.execOne (fuel + 1) m st ls .unreachable {} = .Trap st "unreachable" := by
            rw [Wasm.execOne.eq_def]
          rw [hU] at h1; cases h1
        | br _ => rw [FirTalos.ExecSteps.execOne_br_eq] at h1; cases h1
        | loop p0 r0 b ps rs =>
          cases p0 with
          | succ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
          | zero =>
            cases ps with
            | cons _ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
            | nil =>
              cases rs with
              | cons _ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
              | nil =>
                simp only [neverFalls, Bool.or_eq_true] at hNF
                rcases hNF with hNB | hRest
                · rw [Wasm.execOne_loop_succ] at h1
                  cases hB : Wasm.exec fuel m st ls b {} with
                  | Fallthrough st2 s2 => exact absurd hB (ihF m st ls b hNB st2 s2)
                  | Break j st2 s2 =>
                    cases j with
                    | zero =>
                      rw [hB] at h1
                      simp only [List.take_zero, List.drop_zero, List.nil_append] at h1
                      have hCont : Wasm.exec fuel m st2 { s2 with values := ls.values } [.loop 0 r0 b] {} =
                          .Fallthrough st1 s1 := by
                        simp only [Wasm.exec, h1]
                      exact absurd hCont (ihF m st2 { s2 with values := ls.values } [.loop 0 r0 b]
                        (by simp [neverFalls, hNB]) st1 s1)
                    | succ _ => rw [hB] at h1; cases h1
                  | _ => rw [hB] at h1; cases h1
                · exact ih st1 s1 hRest
        | iff p0 r0 t e ps rs =>
          cases ps with
          | cons _ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
          | nil =>
            cases rs with
            | cons _ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
            | nil =>
              simp only [neverFalls, Bool.or_eq_true, Bool.and_eq_true] at hNF
              rcases hNF with ⟨⟨⟨hNT, hBT⟩, hNE⟩, hBE⟩ | hRest
              · by_cases hShape : ∃ c vs, ls.values = .i32 c :: vs
                · obtain ⟨c, vs, hEqV⟩ := hShape
                  obtain ⟨ps0, lcs, vals⟩ := ls; cases hEqV
                  rw [FirTalos.ExecSteps.execOne_iff_eq] at h1
                  cases hB : Wasm.exec fuel m st ⟨ps0, lcs, vs⟩ (if c ≠ 0 then t else e) {} with
                  | Fallthrough st2 s2 =>
                    by_cases hc : c ≠ 0
                    · rw [ite_eq_left hc] at hB; exact absurd hB (ihF m st ⟨ps0, lcs, vs⟩ t hNT st2 s2)
                    · rw [ite_eq_right hc] at hB; exact absurd hB (ihF m st ⟨ps0, lcs, vs⟩ e hNE st2 s2)
                  | Break j st2 s2 =>
                    cases j with
                    | zero =>
                      by_cases hc : c ≠ 0
                      · rw [ite_eq_left hc] at hB; exact absurd hB (exec_noBreakAt fuel m st ⟨ps0, lcs, vs⟩ t 0 hBT st2 s2)
                      · rw [ite_eq_right hc] at hB; exact absurd hB (exec_noBreakAt fuel m st ⟨ps0, lcs, vs⟩ e 0 hBE st2 s2)
                    | succ _ => rw [hB] at h1; cases h1
                  | _ => rw [hB] at h1; cases h1
                · obtain ⟨_, hInv⟩ := FirTalos.ExecSteps.execOne_iff_shape (m := m) (env := {})
                    (f := fuel) (st := st) (s := ls) (p := p0) (r := r0) (yes := t) (no := e)
                    (fun c vs h => hShape ⟨c, vs, h⟩)
                  rw [hInv] at h1; cases h1
              · exact ih st1 s1 hRest
        | _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
      | _ => simp

/-- Trailing code appended after a `neverFalls` program is dead for `Wasm.exec`. -/
private theorem exec_append_of_neverFalls (fuel : Nat) (m : Wasm.Module)
    (st : Store Unit) (ls : Wasm.Locals) (p q : Wasm.Program)
    (hNF : neverFalls p = true) :
    Wasm.exec fuel m st ls (p ++ q) {} = Wasm.exec fuel m st ls p {} := by
  induction p generalizing st ls with
  | nil => simp [neverFalls] at hNF
  | cons i rest ih =>
    simp only [List.cons_append, Wasm.exec]
    cases h1 : Wasm.execOne fuel m st ls i {} with
    | Fallthrough st1 s1 =>
      cases fuel with
      | zero => rw [execOne_zero_outOfFuel] at h1; cases h1
      | succ fuel =>
        cases i with
        | ret => rw [FirTalos.ExecSteps.execOne_ret_eq] at h1; cases h1
        | unreachable =>
          have hU : Wasm.execOne (fuel + 1) m st ls .unreachable {} = .Trap st "unreachable" := by
            rw [Wasm.execOne.eq_def]
          rw [hU] at h1; cases h1
        | br _ => rw [FirTalos.ExecSteps.execOne_br_eq] at h1; cases h1
        | loop p0 r0 b ps rs =>
          cases p0 with
          | succ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
          | zero =>
            cases ps with
            | cons _ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
            | nil =>
              cases rs with
              | cons _ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
              | nil =>
                simp only [neverFalls, Bool.or_eq_true] at hNF
                rcases hNF with hNB | hRest
                · have hCont : Wasm.exec (fuel + 1) m st ls [.loop 0 r0 b] {} = .Fallthrough st1 s1 := by
                    simp only [Wasm.exec, h1]
                  exact absurd hCont (exec_neverFalls (fuel + 1) m st ls [.loop 0 r0 b]
                    (by simp [neverFalls, hNB]) st1 s1)
                · exact ih st1 s1 hRest
        | iff p0 r0 t e ps rs =>
          cases ps with
          | cons _ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
          | nil =>
            cases rs with
            | cons _ _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
            | nil =>
              simp only [neverFalls, Bool.or_eq_true, Bool.and_eq_true] at hNF
              rcases hNF with ⟨⟨⟨hNT, hBT⟩, hNE⟩, hBE⟩ | hRest
              · by_cases hShape : ∃ c vs, ls.values = .i32 c :: vs
                · obtain ⟨c, vs, hEqV⟩ := hShape
                  obtain ⟨ps0, lcs, vals⟩ := ls; cases hEqV
                  rw [FirTalos.ExecSteps.execOne_iff_eq] at h1
                  cases hB : Wasm.exec fuel m st ⟨ps0, lcs, vs⟩ (if c ≠ 0 then t else e) {} with
                  | Fallthrough st2 s2 =>
                    by_cases hc : c ≠ 0
                    · rw [ite_eq_left hc] at hB; exact absurd hB (exec_neverFalls fuel m st ⟨ps0, lcs, vs⟩ t hNT st2 s2)
                    · rw [ite_eq_right hc] at hB; exact absurd hB (exec_neverFalls fuel m st ⟨ps0, lcs, vs⟩ e hNE st2 s2)
                  | Break j st2 s2 =>
                    cases j with
                    | zero =>
                      by_cases hc : c ≠ 0
                      · rw [ite_eq_left hc] at hB; exact absurd hB (exec_noBreakAt fuel m st ⟨ps0, lcs, vs⟩ t 0 hBT st2 s2)
                      · rw [ite_eq_right hc] at hB; exact absurd hB (exec_noBreakAt fuel m st ⟨ps0, lcs, vs⟩ e 0 hBE st2 s2)
                    | succ _ => rw [hB] at h1; cases h1
                  | _ => rw [hB] at h1; cases h1
                · obtain ⟨_, hInv⟩ := FirTalos.ExecSteps.execOne_iff_shape (m := m) (env := {})
                    (f := fuel) (st := st) (s := ls) (p := p0) (r := r0) (yes := t) (no := e)
                    (fun c vs h => hShape ⟨c, vs, h⟩)
                  rw [hInv] at h1; cases h1
              · exact ih st1 s1 hRest
        | _ => simp only [neverFalls] at hNF; exact ih st1 s1 hNF
    | _ => rfl

/-- Closed-set module agreement: `m1` and `m2` agree on memory configuration and on every
function inside the closed index set `S` (up to dead `functionTerminal` `[.unreachable]`
suffixes on `neverFalls` bodies). -/
private structure ClosedSetAgreement (m1 m2 : Wasm.Module) (S : Nat → Prop) : Prop where
  mem : m1.memory = m2.memory
  extra : m1.extraMemories = m2.extraMemories
  imp1 : m1.imports = []
  imp2 : m2.imports = []
  closed : ∀ k, S k →
    ∃ f1 f2 core,
      m1.funcs[k]? = some f1 ∧ m2.funcs[k]? = some f2 ∧
      f1.params = f2.params ∧ f1.locals = f2.locals ∧ f1.results = f2.results ∧
      (∀ i ∈ core, CallsIn S i) ∧
      neverFalls core = true ∧
      (f1.body = core ∨ f1.body = core ++ [.unreachable]) ∧
      (f2.body = core ∨ f2.body = core ++ [.unreachable])

private theorem exec_and_run_agree_of_closedSet {m1 m2 : Wasm.Module} {S : Nat → Prop}
    (A : ClosedSetAgreement m1 m2 S) :
    ∀ fuel : Nat,
      (∀ (st : Store Unit) ls i, CallsIn S i →
        Wasm.execOne fuel m1 st ls i {} = Wasm.execOne fuel m2 st ls i {} ∧
        ∀ id st' vs, Wasm.execOne fuel m2 st ls i {} ≠ .ReturnCall id st' vs) ∧
      (∀ (st : Store Unit) ls p, (∀ i ∈ p, CallsIn S i) →
        Wasm.exec fuel m1 st ls p {} = Wasm.exec fuel m2 st ls p {} ∧
        ∀ id st' vs, Wasm.exec fuel m2 st ls p {} ≠ .ReturnCall id st' vs) ∧
      (∀ k (st : Store Unit) args, S k → Wasm.run fuel m1 k st args {} = Wasm.run fuel m2 k st args {}) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun st ls i _ => ⟨by rw [execOne_zero_outOfFuel, execOne_zero_outOfFuel],
      fun _ _ _ => by rw [execOne_zero_outOfFuel]; simp⟩, ?_, ?_⟩
    · intro st ls p _
      cases p with
      | nil => simp [Wasm.exec]
      | cons i rest => simp [Wasm.exec, execOne_zero_outOfFuel]
    · intro k st args hSk
      obtain ⟨f1, f2, core, hAt1, hAt2, hP, hL, hR, _, hNF, hB1, hB2⟩ := A.closed k hSk
      simp only [Wasm.run, A.imp1, A.imp2, List.getElem?_nil, List.length_nil, Nat.sub_zero,
        hAt1, hAt2, Wasm.Function.numParams, Wasm.Function.toLocals, hP, hL, hR]
      set ls0 : Wasm.Locals :=
        { params := (args.take f2.params.length).reverse
          locals := f2.locals.map Wasm.ValueType.zero }
      have hE1 : Wasm.exec 0 m1 st ls0 f1.body {} = Wasm.exec 0 m1 st ls0 core {} := by
        rcases hB1 with h | h
        · rw [h]
        · rw [h]; exact exec_append_of_neverFalls 0 m1 st ls0 core [.unreachable] hNF
      have hE2 : Wasm.exec 0 m2 st ls0 f2.body {} = Wasm.exec 0 m2 st ls0 core {} := by
        rcases hB2 with h | h
        · rw [h]
        · rw [h]; exact exec_append_of_neverFalls 0 m2 st ls0 core [.unreachable] hNF
      rw [hE1, hE2]
      cases core with
      | nil => simp [Wasm.exec]
      | cons i rest => simp [Wasm.exec, execOne_zero_outOfFuel]
  | succ fuel ih =>
    obtain ⟨ihOne, ihExec, ihRun⟩ := ih
    have hOne : ∀ (st : Store Unit) ls i, CallsIn S i →
        Wasm.execOne (fuel + 1) m1 st ls i {} = Wasm.execOne (fuel + 1) m2 st ls i {} ∧
        ∀ id st' vs, Wasm.execOne (fuel + 1) m2 st ls i {} ≠ .ReturnCall id st' vs := by
      intro st ls i hC
      unfold CallsIn at hC
      split at hC
      · rename_i k
        refine ⟨by rw [FirTalos.ExecSteps.execOne_call_eq, FirTalos.ExecSteps.execOne_call_eq, ihRun k st ls.values hC],
          fun _ _ _ => by rw [FirTalos.ExecSteps.execOne_call_eq]; cases Wasm.run fuel m2 k st ls.values {} <;> simp⟩
      · rename_i p0 r0 body
        have ⟨hEq, hRC⟩ := ihExec st ls body (callsInList_iff.mp hC)
        refine ⟨by rw [FirTalos.ExecSteps.execOne_block_eq, FirTalos.ExecSteps.execOne_block_eq, hEq],
          fun id st' vs => by
            rw [FirTalos.ExecSteps.execOne_block_eq]
            cases hB : Wasm.exec fuel m2 st ls body {} with
            | Break j _ _ => cases j <;> simp
            | ReturnCall id2 st2 vs2 => exact absurd hB (hRC id2 st2 vs2)
            | _ => simp⟩
      · rename_i r0 body
        have ⟨hEq, hRC⟩ := ihExec st ls body (callsInList_iff.mp hC)
        refine ⟨?_, ?_⟩
        · rw [Wasm.execOne_loop_succ, Wasm.execOne_loop_succ, hEq]
          cases Wasm.exec fuel m2 st ls body {} with
          | Break j st2 s2 =>
            cases j with
            | zero => exact (ihOne st2 { s2 with values := ls.values } (.loop 0 r0 body) hC).1
            | succ _ => rfl
          | _ => rfl
        · intro id st' vs
          rw [Wasm.execOne_loop_succ]
          cases hB : Wasm.exec fuel m2 st ls body {} with
          | Break j st2 s2 =>
            cases j with
            | zero =>
              dsimp only; rw [List.take_zero, List.drop_zero, List.nil_append]
              exact (ihOne st2 { s2 with values := ls.values } (.loop 0 r0 body) hC).2 id st' vs
            | succ _ => simp
          | ReturnCall id2 st2 vs2 => exact absurd hB (hRC id2 st2 vs2)
          | _ => simp
      · rename_i p0 r0 t e
        by_cases hShape : ∃ c vs, ls.values = .i32 c :: vs
        · obtain ⟨c, vs, hEqV⟩ := hShape
          obtain ⟨ps, lcs, vals⟩ := ls; cases hEqV
          have ⟨hEqT, hRCT⟩ := ihExec st ⟨ps, lcs, vs⟩ t (callsInList_iff.mp hC.1)
          have ⟨hEqE, hRCE⟩ := ihExec st ⟨ps, lcs, vs⟩ e (callsInList_iff.mp hC.2)
          refine ⟨by
              rw [FirTalos.ExecSteps.execOne_iff_eq, FirTalos.ExecSteps.execOne_iff_eq]
              by_cases hc : c ≠ 0
              · rw [ite_eq_left hc, hEqT]
              · rw [ite_eq_right hc, hEqE],
            fun id st' vs' => by
              rw [FirTalos.ExecSteps.execOne_iff_eq]
              cases hB : Wasm.exec fuel m2 st ⟨ps, lcs, vs⟩ (if c ≠ 0 then t else e) {} with
              | Break j _ _ => cases j <;> simp
              | ReturnCall id2 st2 vs2 =>
                by_cases hc : c ≠ 0
                · rw [ite_eq_left hc] at hB; exact absurd hB (hRCT id2 st2 vs2)
                · rw [ite_eq_right hc] at hB; exact absurd hB (hRCE id2 st2 vs2)
              | _ => simp⟩
        · obtain ⟨msg, hInv1⟩ := FirTalos.ExecSteps.execOne_iff_shape (m := m1) (env := {})
            (f := fuel) (st := st) (s := ls) (p := p0) (r := r0) (yes := t) (no := e)
            (fun c vs h => hShape ⟨c, vs, h⟩)
          refine ⟨?_, ?_⟩
          · rw [Wasm.execOne.eq_def, Wasm.execOne.eq_def]; dsimp only
            split
            · next h => exact absurd h (fun h => hShape ⟨_, _, h⟩)
            · rfl
          · intro id st' vs'
            obtain ⟨msg2, hInv2⟩ := FirTalos.ExecSteps.execOne_iff_shape (m := m2) (env := {})
              (f := fuel) (st := st) (s := ls) (p := p0) (r := r0) (yes := t) (no := e)
              (fun c vs h => hShape ⟨c, vs, h⟩)
            rw [hInv2]; simp
      · exact ⟨by rw [FirTalos.ExecSteps.execOne_br_eq, FirTalos.ExecSteps.execOne_br_eq],
          fun _ _ _ => by rw [FirTalos.ExecSteps.execOne_br_eq]; simp⟩
      · exact ⟨by rw [FirTalos.ExecSteps.execOne_ret_eq, FirTalos.ExecSteps.execOne_ret_eq],
          fun _ _ _ => by rw [FirTalos.ExecSteps.execOne_ret_eq]; simp⟩
      · refine ⟨by rw [ordinary_execOne_eq_one fuel hC, ordinary_execOne_eq_one fuel hC,
            ordinary_execOne_agree A.mem A.extra hC],
          fun id st' vs hEq => by
            have hLoc := FirTalos.ExecSteps.ordinary_local (m := m2) (env := {}) (st := st) (s := ls) hC
            rw [ordinary_execOne_eq_one fuel hC] at hEq
            rw [hEq] at hLoc; exact hLoc⟩
    have hExec : ∀ (st : Store Unit) ls p, (∀ i ∈ p, CallsIn S i) →
        Wasm.exec (fuel + 1) m1 st ls p {} = Wasm.exec (fuel + 1) m2 st ls p {} ∧
        ∀ id st' vs, Wasm.exec (fuel + 1) m2 st ls p {} ≠ .ReturnCall id st' vs := by
      intro st ls p hP
      induction p generalizing st ls with
      | nil => simp [Wasm.exec]
      | cons i rest ihP =>
        have ⟨hEq1, hRC1⟩ := hOne st ls i (hP i (by simp))
        simp only [Wasm.exec]
        rw [hEq1]
        cases h2 : Wasm.execOne (fuel + 1) m2 st ls i {} with
        | Fallthrough st1 s1 => exact ihP st1 s1 (fun x hx => hP x (by simp [hx]))
        | ReturnCall id2 st2 vs2 => exact absurd h2 (hRC1 id2 st2 vs2)
        | _ => exact ⟨rfl, fun _ _ _ => by simp⟩
    refine ⟨hOne, hExec, ?_⟩
    intro k st args hSk
    obtain ⟨f1, f2, core, hAt1, hAt2, hP, hL, hR, hCalls, hNF, hB1, hB2⟩ := A.closed k hSk
    simp only [Wasm.run, A.imp1, A.imp2, List.getElem?_nil, List.length_nil, Nat.sub_zero,
      hAt1, hAt2, Wasm.Function.numParams, Wasm.Function.toLocals, hP, hL, hR]
    set ls0 : Wasm.Locals :=
      { params := (args.take f2.params.length).reverse
        locals := f2.locals.map Wasm.ValueType.zero }
    have hE1 : Wasm.exec (fuel + 1) m1 st ls0 f1.body {} = Wasm.exec (fuel + 1) m1 st ls0 core {} := by
      rcases hB1 with h | h
      · rw [h]
      · rw [h]; exact exec_append_of_neverFalls (fuel + 1) m1 st ls0 core [.unreachable] hNF
    have hE2 : Wasm.exec (fuel + 1) m2 st ls0 f2.body {} = Wasm.exec (fuel + 1) m2 st ls0 core {} := by
      rcases hB2 with h | h
      · rw [h]
      · rw [h]; exact exec_append_of_neverFalls (fuel + 1) m2 st ls0 core [.unreachable] hNF
    have ⟨hEqCore, hRCCore⟩ := hExec st ls0 core hCalls
    rw [hE1, hE2, hEqCore]
    cases hRes : Wasm.exec (fuel + 1) m2 st ls0 core {} with
    | Break n _ _ => cases n <;> rfl
    | ReturnCall id2 st2 vs2 => exact absurd hRes (hRCCore id2 st2 vs2)
    | _ => rfl

private def StoreShapeEq (st st' : Store Unit) : Prop :=
  st' = { st with mem := st'.mem, globals := st'.globals } ∧
  st'.globals.globals.length = st.globals.globals.length

private theorem StoreShapeEq.refl (st : Store Unit) : StoreShapeEq st st := ⟨rfl, rfl⟩

private theorem StoreShapeEq.trans {a b c : Store Unit}
    (h1 : StoreShapeEq a b) (h2 : StoreShapeEq b c) : StoreShapeEq a c := by
  refine ⟨?_, h2.2.trans h1.2⟩
  conv_lhs => rw [h2.1]
  rw [h1.1]

private def ContShapeEq (st : Store Unit) : Wasm.Continuation Unit → Prop
  | .Fallthrough st' _ | .Break _ st' _ | .Return st' _ => StoreShapeEq st st'
  | _ => True

set_option maxHeartbeats 4000000 in
private theorem ordinary_storeShape {m : Wasm.Module} {st st' : Store Unit}
    {ls s' : Wasm.Locals} {i : Wasm.Instruction}
    (hOrd : FirTalos.ExecSteps.ordinary i = true)
    (hRun : Wasm.execOne 1 m st ls i {} = .Fallthrough st' s') :
    StoreShapeEq st st' := by
  cases i <;> first
    | exact absurd hOrd Bool.false_ne_true
    | (unfold Wasm.execOne at hRun; repeat' split at hRun) <;>
      cases hRun <;> simp [StoreShapeEq]

private theorem closedSet_storeShape {m1 m2 : Wasm.Module} {S : Nat → Prop}
    (A : ClosedSetAgreement m1 m2 S) :
    ∀ fuel,
      (∀ (st : Store Unit) (ls : Wasm.Locals) (i : Wasm.Instruction),
        CallsIn S i → ContShapeEq st (Wasm.execOne fuel m1 st ls i {})) ∧
      (∀ (st : Store Unit) (ls : Wasm.Locals) (p : Wasm.Program),
        (∀ i ∈ p, CallsIn S i) → ContShapeEq st (Wasm.exec fuel m1 st ls p {})) ∧
      (∀ (k : Nat) (st : Store Unit) (args : List Wasm.Value),
        S k → ∀ vs st', Wasm.run fuel m1 k st args {} = .Success vs st' → StoreShapeEq st st') := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun st ls i _ => by rw [execOne_zero_outOfFuel]; trivial,
      fun st ls p _ => by
        cases p with
        | nil => simp only [Wasm.exec, ContShapeEq]; exact StoreShapeEq.refl st
        | cons i rest => simp [Wasm.exec, execOne_zero_outOfFuel, ContShapeEq],
      fun k st args _ vs st' hR => by
        simp only [Wasm.run, A.imp1, List.getElem?_nil, List.length_nil, Nat.sub_zero] at hR
        cases hAt : m1.funcs[k]? with
        | none => rw [hAt] at hR; cases hR
        | some fn =>
          rw [hAt] at hR; dsimp only at hR
          cases hB : fn.body with
          | nil =>
            rw [hB] at hR; simp only [Wasm.exec] at hR; cases hR; exact StoreShapeEq.refl st
          | cons i rest =>
            rw [hB] at hR; simp only [Wasm.exec, execOne_zero_outOfFuel] at hR; cases hR⟩
  | succ fuel ih =>
    obtain ⟨ihOne, ihExec, ihRun⟩ := ih
    have hOne : ∀ (st : Store Unit) (ls : Wasm.Locals) (i : Wasm.Instruction),
        CallsIn S i → ContShapeEq st (Wasm.execOne (fuel + 1) m1 st ls i {}) := by
      intro st ls i hC
      unfold CallsIn at hC
      split at hC
      · rename_i k
        rw [FirTalos.ExecSteps.execOne_call_eq]
        cases hR : Wasm.run fuel m1 k st ls.values {} with
        | Success vs st' => exact ihRun k st ls.values hC vs st' hR
        | _ => trivial
      · rename_i p0 r0 body
        rw [FirTalos.ExecSteps.execOne_block_eq]
        have hSub := ihExec st ls body (callsInList_iff.mp hC)
        cases hR : Wasm.exec fuel m1 st ls body {} with
        | Fallthrough st1 s1 => rw [hR] at hSub; exact hSub
        | Break j st1 s1 => rw [hR] at hSub; cases j <;> exact hSub
        | Return st1 vs1 => rw [hR] at hSub; exact hSub
        | _ => trivial
      · rename_i r0 body
        rw [Wasm.execOne_loop_succ]
        have hSub := ihExec st ls body (callsInList_iff.mp hC)
        cases hR : Wasm.exec fuel m1 st ls body {} with
        | Fallthrough st1 s1 => rw [hR] at hSub; exact hSub
        | Break j st1 s1 =>
          rw [hR] at hSub
          cases j with
          | zero =>
            simp only [List.take_zero, List.drop_zero, List.nil_append]
            have hNext := ihOne st1 { s1 with values := ls.values } (.loop 0 r0 body) hC
            cases hN : Wasm.execOne fuel m1 st1 { s1 with values := ls.values } (.loop 0 r0 body) {} with
            | Fallthrough st2 s2 => rw [hN] at hNext; exact hSub.trans hNext
            | Break _ st2 s2 => rw [hN] at hNext; exact hSub.trans hNext
            | Return st2 vs2 => rw [hN] at hNext; exact hSub.trans hNext
            | _ => simp [ContShapeEq]
          | succ _ => exact hSub
        | Return st1 vs1 => rw [hR] at hSub; exact hSub
        | _ => trivial
      · rename_i p0 r0 t e
        by_cases hShape : ∃ c vs, ls.values = .i32 c :: vs
        · obtain ⟨c, vs, hEqV⟩ := hShape
          obtain ⟨ps0, lcs, vals⟩ := ls; cases hEqV
          rw [FirTalos.ExecSteps.execOne_iff_eq]
          have hSub : ContShapeEq st (Wasm.exec fuel m1 st ⟨ps0, lcs, vs⟩ (if c ≠ 0 then t else e) {}) := by
            by_cases hc : c ≠ 0
            · rw [ite_eq_left hc]; exact ihExec st ⟨ps0, lcs, vs⟩ t (callsInList_iff.mp hC.1)
            · rw [ite_eq_right hc]; exact ihExec st ⟨ps0, lcs, vs⟩ e (callsInList_iff.mp hC.2)
          cases hR : Wasm.exec fuel m1 st ⟨ps0, lcs, vs⟩ (if c ≠ 0 then t else e) {} with
          | Fallthrough st1 s1 => rw [hR] at hSub; exact hSub
          | Break j st1 s1 => rw [hR] at hSub; cases j <;> exact hSub
          | Return st1 vs1 => rw [hR] at hSub; exact hSub
          | _ => trivial
        · obtain ⟨_, hInv⟩ := FirTalos.ExecSteps.execOne_iff_shape (m := m1) (env := {})
            (f := fuel) (st := st) (s := ls) (p := p0) (r := r0) (yes := t) (no := e)
            (fun c vs h => hShape ⟨c, vs, h⟩)
          rw [hInv]; trivial
      · rw [FirTalos.ExecSteps.execOne_br_eq]; exact StoreShapeEq.refl st
      · rw [FirTalos.ExecSteps.execOne_ret_eq]; exact StoreShapeEq.refl st
      · rw [ordinary_execOne_eq_one fuel hC]
        cases hR : Wasm.execOne 1 m1 st ls i {} with
        | Fallthrough st1 s1 => exact ordinary_storeShape hC hR
        | Break _ _ _ | Return _ _ =>
          have hLoc := FirTalos.ExecSteps.ordinary_local (m := m1) (env := {}) (st := st) (s := ls) hC
          rw [hR] at hLoc; exact hLoc.elim
        | _ => simp [ContShapeEq]
    have hExec : ∀ (st : Store Unit) (ls : Wasm.Locals) (p : Wasm.Program),
        (∀ i ∈ p, CallsIn S i) → ContShapeEq st (Wasm.exec (fuel + 1) m1 st ls p {}) := by
      intro st ls p
      induction p generalizing st ls with
      | nil => intro _; simp only [Wasm.exec, ContShapeEq]; exact StoreShapeEq.refl st
      | cons i rest ihP =>
        intro hP
        have h1 := hOne st ls i (hP i (by simp))
        simp only [Wasm.exec]
        cases hR : Wasm.execOne (fuel + 1) m1 st ls i {} with
        | Fallthrough st1 s1 =>
          rw [hR] at h1
          dsimp only
          have h2 := ihP st1 s1 (fun x hx => hP x (by simp [hx]))
          cases hR2 : Wasm.exec (fuel + 1) m1 st1 s1 rest {} with
          | Fallthrough st2 s2 => rw [hR2] at h2; exact h1.trans h2
          | Break _ st2 s2 => rw [hR2] at h2; exact h1.trans h2
          | Return st2 vs2 => rw [hR2] at h2; exact h1.trans h2
          | _ => trivial
        | Break _ _ _ | Return _ _ => rw [hR] at h1; exact h1
        | _ => dsimp only; trivial
    refine ⟨hOne, hExec, ?_⟩
    intro k st args hSk vs st' hRun
    obtain ⟨f1, _, core, hAt1, _, _, _, _, hCalls, hNF, hB1, _⟩ := A.closed k hSk
    simp only [Wasm.run, A.imp1, List.getElem?_nil, List.length_nil, Nat.sub_zero, hAt1] at hRun
    set ls0 := f1.toLocals (args.take f1.numParams).reverse
    have hE1 : Wasm.exec (fuel + 1) m1 st ls0 f1.body {} = Wasm.exec (fuel + 1) m1 st ls0 core {} := by
      rcases hB1 with h | h
      · rw [h]
      · rw [h]; exact exec_append_of_neverFalls (fuel + 1) m1 st ls0 core [.unreachable] hNF
    rw [hE1] at hRun
    have hSub := hExec st ls0 core hCalls
    have ⟨hEqCore, hRCCore⟩ := (exec_and_run_agree_of_closedSet A (fuel + 1)).2.1 st ls0 core hCalls
    cases hRes : Wasm.exec (fuel + 1) m1 st ls0 core {} with
    | Fallthrough st1 s1 => rw [hRes] at hRun hSub; cases hRun; exact hSub
    | Return st1 vs1 => rw [hRes] at hRun hSub; cases hRun; exact hSub
    | Break j st1 s1 =>
      rw [hRes] at hRun hSub
      cases j with
      | zero => cases hRun; exact hSub
      | succ _ => cases hRun
    | ReturnCall id2 st2 vs2 =>
      rw [hEqCore] at hRes; exact absurd hRes (hRCCore id2 st2 vs2)
    | _ => rw [hRes] at hRun; cases hRun

/-! ### 3a. Symbolic checkers for `CallsIn`, `neverFalls`, and `instructionsAdaptable` -/

private theorem ordinary_of_adapted_noncontrol {sm : FwModule} {f : FwFunction}
    {L : FirTalos.LabelContext} {inst : Fir.Wasm.Instruction} {wi : Wasm.Instruction}
    (hNon : match inst with
      | .block _ _ | .loop _ _ | .ifElse _ _ | .br _ | .call _ | .ret => False
      | _ => True)
    (hOk : FirTalos.instruction sm f L inst = .ok wi) :
    FirTalos.ExecSteps.ordinary wi = true := by
  cases inst <;> try exact False.elim hNon
  all_goals
    simp only [FirTalos.instruction, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hOk
    try (split at hOk <;> cases hOk)
    try cases hOk
    rfl

private theorem callsIn_of_ordinary {S : Nat → Prop} {wi : Wasm.Instruction}
    (hOrd : FirTalos.ExecSteps.ordinary wi = true) : CallsIn S wi := by
  cases wi <;> first | exact hOrd | exact absurd hOrd Bool.false_ne_true

private theorem noBreakInst_of_ordinary {d : Nat} {wi : Wasm.Instruction}
    (hOrd : FirTalos.ExecSteps.ordinary wi = true) : noBreakInst d wi = true := by
  cases wi <;> first | exact hOrd | exact absurd hOrd Bool.false_ne_true

private theorem neverFalls_cons_of_tail {w : Wasm.Instruction} {ws : Wasm.Program}
    (h : neverFalls ws = true) : neverFalls (w :: ws) = true := by
  cases w with
  | ret | unreachable | br _ => simp [neverFalls]
  | loop p0 _ _ ps rs => cases p0 <;> cases ps <;> cases rs <;> simp [neverFalls, h]
  | iff _ _ _ _ ps rs => cases ps <;> cases rs <;> simp [neverFalls, h]
  | _ => simp [neverFalls, h]

private theorem callsIn_of_adapted {sm : FwModule} {f : FwFunction} {allowed : List Name}
    {S : Nat → Prop}
    (hMap : ∀ nm ∈ allowed, ∀ idx, FirTalos.callIndex? sm (.declaration nm) = some idx → S idx) :
    ∀ {L : FirTalos.LabelContext} {body : List Fir.Wasm.Instruction} {prog : Wasm.Program},
      (∀ c ∈ FirTalos.Renaming.callees body, ∃ nm ∈ allowed, c = .declaration nm) →
      FirTalos.instructions sm f L body = .ok prog →
      ∀ i ∈ prog, CallsIn S i := by
  have hMut : ∀ k,
      (∀ (inst : Fir.Wasm.Instruction), sizeOf inst ≤ k →
        ∀ L wi,
          (∀ c ∈ FirTalos.Renaming.callees [inst], ∃ nm ∈ allowed, c = .declaration nm) →
          FirTalos.instruction sm f L inst = .ok wi → CallsIn S wi) ∧
      (∀ (body : List Fir.Wasm.Instruction), sizeOf body ≤ k →
        ∀ L prog,
          (∀ c ∈ FirTalos.Renaming.callees body, ∃ nm ∈ allowed, c = .declaration nm) →
          FirTalos.instructions sm f L body = .ok prog → ∀ i ∈ prog, CallsIn S i) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun inst h => by cases inst <;> simp at h, fun body h => ?_⟩
      cases body with
      | nil => intro L prog _ hOk i hi; simp [FirTalos.instructions, pure, Except.pure] at hOk; subst hOk; cases hi
      | cons _ _ => simp at h
    | succ k ih =>
      refine ⟨fun inst hSz L wi hCal hOk => ?_, fun body hSz L prog hCal hOk => ?_⟩
      · cases inst with
        | block lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
          cases hB : FirTalos.instructions sm f (some lbl :: L) b with
          | error _ => rw [hB] at hOk; cases hOk
          | ok pb =>
            rw [hB] at hOk; cases hOk
            exact callsInList_iff.mpr (ih.2 b hSub (some lbl :: L) pb (by simpa [FirTalos.Renaming.callees] using hCal) hB)
        | loop lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
          cases hB : FirTalos.instructions sm f (some lbl :: L) b with
          | error _ => rw [hB] at hOk; cases hOk
          | ok pb =>
            rw [hB] at hOk; cases hOk
            exact callsInList_iff.mpr (ih.2 b hSub (some lbl :: L) pb (by simpa [FirTalos.Renaming.callees] using hCal) hB)
        | ifElse t e =>
          have hSubT : sizeOf t ≤ k := by simp at hSz; omega
          have hSubE : sizeOf e ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
          cases hT : FirTalos.instructions sm f (none :: L) t with
          | error _ => rw [hT] at hOk; cases hOk
          | ok pt =>
            rw [hT] at hOk
            cases hE : FirTalos.instructions sm f (none :: L) e with
            | error _ => rw [hE] at hOk; cases hOk
            | ok pe =>
              rw [hE] at hOk; cases hOk
              refine ⟨callsInList_iff.mpr (ih.2 t hSubT (none :: L) pt ?_ hT),
                callsInList_iff.mpr (ih.2 e hSubE (none :: L) pe ?_ hE)⟩
              · intro c hc; exact hCal c (by simp [FirTalos.Renaming.callees, hc])
              · intro c hc; exact hCal c (by simp [FirTalos.Renaming.callees, hc])
        | br lbl =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk
          cases hL : FirTalos.findLabel? L lbl with
          | none => rw [hL] at hOk; cases hOk
          | some idx => rw [hL] at hOk; cases hOk; trivial
        | call target =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk
          cases hC : FirTalos.callIndex? sm target with
          | none => rw [hC] at hOk; cases hOk
          | some idx =>
            rw [hC] at hOk; cases hOk
            obtain ⟨nm, hNm, rfl⟩ := hCal target (by simp [FirTalos.Renaming.callees])
            exact hMap nm hNm idx hC
        | ret =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure] at hOk; cases hOk; trivial
        | _ =>
          exact callsIn_of_ordinary (ordinary_of_adapted_noncontrol (by trivial) hOk)
      · cases body with
        | nil =>
          simp [FirTalos.instructions, pure, Except.pure] at hOk; subst hOk
          intro _ hi; cases hi
        | cons hd tl =>
          have hSubH : sizeOf hd ≤ k := by simp at hSz; omega
          have hSubT : sizeOf tl ≤ k := by simp at hSz; omega
          obtain ⟨w, ws, hW, hWs, rfl⟩ := Linker.instructions_cons hOk
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hTail
          · exact ih.1 hd hSubH L i
              (fun c hc => hCal c (by
                rw [FirTalos.Renaming.callees_cons]
                rw [FirTalos.Renaming.callees_cons] at hc
                simp only [FirTalos.Renaming.callees, List.append_nil] at hc
                exact List.mem_append_left _ hc)) hW
          · exact ih.2 tl hSubT L ws
              (fun c hc => hCal c (by
                rw [FirTalos.Renaming.callees_cons]; exact List.mem_append_right _ hc)) hWs i hTail
  intro L body prog hCal hOk
  exact (hMut (sizeOf body)).2 body (Nat.le_refl _) L prog hCal hOk

mutual
private def symNoBreakAt : FirTalos.LabelContext → Nat → List Fir.Wasm.Instruction → Bool
  | _, _, [] => true
  | L, d, i :: rest => symNoBreakInst L d i && symNoBreakAt L d rest

private def symNoBreakInst : FirTalos.LabelContext → Nat → Fir.Wasm.Instruction → Bool
  | L, d, .br lbl => match FirTalos.findLabel? L lbl with | some idx => idx != d | none => false
  | L, d, .block lbl b => symNoBreakAt (some lbl :: L) (d + 1) b
  | L, d, .loop lbl b => symNoBreakAt (some lbl :: L) (d + 1) b
  | L, d, .ifElse t e => symNoBreakAt (none :: L) (d + 1) t && symNoBreakAt (none :: L) (d + 1) e
  | _, _, _ => true
end

mutual
private def symNeverFalls (L : FirTalos.LabelContext) : List Fir.Wasm.Instruction → Bool
  | [] => false
  | i :: rest => symNeverFallsInst L i || symNeverFalls L rest

private def symNeverFallsInst (L : FirTalos.LabelContext) : Fir.Wasm.Instruction → Bool
  | .ret => true
  | .unreachable => true
  | .br _ => true
  | .loop lbl b => symNeverFalls (some lbl :: L) b
  | .ifElse t e =>
      symNeverFalls (none :: L) t && symNoBreakAt (none :: L) 0 t &&
      symNeverFalls (none :: L) e && symNoBreakAt (none :: L) 0 e
  | _ => false
end

private theorem symNeverFalls_append_of_right (L : FirTalos.LabelContext) :
    ∀ (a b : List Fir.Wasm.Instruction), symNeverFalls L b = true → symNeverFalls L (a ++ b) = true
  | [], _, h => h
  | i :: rest, b, h => by
    simp only [List.cons_append, symNeverFalls, Bool.or_eq_true]
    exact .inr (symNeverFalls_append_of_right L rest b h)

private theorem noBreakAt_of_adapted {sm : FwModule} {f : FwFunction} :
    ∀ {L : FirTalos.LabelContext} {d : Nat} {body : List Fir.Wasm.Instruction} {prog : Wasm.Program},
      symNoBreakAt L d body = true →
      FirTalos.instructions sm f L body = .ok prog →
      noBreakAt d prog = true := by
  have hMut : ∀ k,
      (∀ (inst : Fir.Wasm.Instruction), sizeOf inst ≤ k →
        ∀ L d wi, symNoBreakInst L d inst = true →
          FirTalos.instruction sm f L inst = .ok wi → noBreakInst d wi = true) ∧
      (∀ (body : List Fir.Wasm.Instruction), sizeOf body ≤ k →
        ∀ L d prog, symNoBreakAt L d body = true →
          FirTalos.instructions sm f L body = .ok prog → noBreakAt d prog = true) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun inst h => by cases inst <;> simp at h, fun body h => ?_⟩
      cases body with
      | nil => intro L d prog _ hOk; simp [FirTalos.instructions, pure, Except.pure] at hOk; subst hOk; rfl
      | cons _ _ => simp at h
    | succ k ih =>
      refine ⟨fun inst hSz L d wi hS hOk => ?_, fun body hSz L d prog hS hOk => ?_⟩
      · cases inst with
        | block lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
          cases hB : FirTalos.instructions sm f (some lbl :: L) b with
          | error _ => rw [hB] at hOk; cases hOk
          | ok pb => rw [hB] at hOk; cases hOk; exact ih.2 b hSub (some lbl :: L) (d + 1) pb hS hB
        | loop lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
          cases hB : FirTalos.instructions sm f (some lbl :: L) b with
          | error _ => rw [hB] at hOk; cases hOk
          | ok pb => rw [hB] at hOk; cases hOk; exact ih.2 b hSub (some lbl :: L) (d + 1) pb hS hB
        | ifElse t e =>
          have hSubT : sizeOf t ≤ k := by simp at hSz; omega
          have hSubE : sizeOf e ≤ k := by simp at hSz; omega
          simp only [symNoBreakInst, Bool.and_eq_true] at hS
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
          cases hT : FirTalos.instructions sm f (none :: L) t with
          | error _ => rw [hT] at hOk; cases hOk
          | ok pt =>
            rw [hT] at hOk
            cases hE : FirTalos.instructions sm f (none :: L) e with
            | error _ => rw [hE] at hOk; cases hOk
            | ok pe =>
              rw [hE] at hOk; cases hOk
              simp only [noBreakInst, Bool.and_eq_true]
              exact ⟨ih.2 t hSubT (none :: L) (d + 1) pt hS.1 hT, ih.2 e hSubE (none :: L) (d + 1) pe hS.2 hE⟩
        | br lbl =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk
          cases hL : FirTalos.findLabel? L lbl with
          | none => rw [hL] at hOk; cases hOk
          | some idx =>
            rw [hL] at hOk; cases hOk
            simp only [symNoBreakInst, hL] at hS
            exact hS
        | call target =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk
          cases hC : FirTalos.callIndex? sm target with
          | none => rw [hC] at hOk; cases hOk
          | some idx => rw [hC] at hOk; cases hOk; rfl
        | ret =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure] at hOk; cases hOk; rfl
        | _ =>
          exact noBreakInst_of_ordinary (ordinary_of_adapted_noncontrol (by trivial) hOk)
      · cases body with
        | nil =>
          simp [FirTalos.instructions, pure, Except.pure] at hOk; subst hOk; rfl
        | cons hd tl =>
          have hSubH : sizeOf hd ≤ k := by simp at hSz; omega
          have hSubT : sizeOf tl ≤ k := by simp at hSz; omega
          simp only [symNoBreakAt, Bool.and_eq_true] at hS
          obtain ⟨w, ws, hW, hWs, rfl⟩ := Linker.instructions_cons hOk
          simp only [noBreakAt, Bool.and_eq_true]
          exact ⟨ih.1 hd hSubH L d w hS.1 hW, ih.2 tl hSubT L d ws hS.2 hWs⟩
  intro L d body prog hS hOk
  exact (hMut (sizeOf body)).2 body (Nat.le_refl _) L d prog hS hOk

private theorem neverFalls_of_adapted {sm : FwModule} {f : FwFunction} :
    ∀ {L : FirTalos.LabelContext} {body : List Fir.Wasm.Instruction} {prog : Wasm.Program},
      symNeverFalls L body = true →
      FirTalos.instructions sm f L body = .ok prog →
      neverFalls prog = true := by
  have hStrong : ∀ k (body : List Fir.Wasm.Instruction), sizeOf body ≤ k →
      ∀ L prog, symNeverFalls L body = true →
        FirTalos.instructions sm f L body = .ok prog → neverFalls prog = true := by
    intro k
    induction k with
    | zero =>
      intro body hSz L prog hNF _
      cases body with
      | nil => simp [symNeverFalls] at hNF
      | cons _ _ => simp at hSz
    | succ k ih =>
      intro body hSz L prog hNF hOk
      cases body with
      | nil => simp [symNeverFalls] at hNF
      | cons hd tl =>
        have hSubTl : sizeOf tl ≤ k := by simp at hSz; omega
        obtain ⟨w, ws, hW, hWs, rfl⟩ := Linker.instructions_cons hOk
        cases hd with
        | ret =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure] at hW; cases hW; simp [neverFalls]
        | unreachable =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure] at hW; cases hW; simp [neverFalls]
        | br lbl =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hW
          cases hL : FirTalos.findLabel? L lbl with
          | none => rw [hL] at hW; cases hW
          | some idx => rw [hL] at hW; cases hW; simp [neverFalls]
        | loop lbl b =>
          have hSubB : sizeOf b ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hW
          cases hB : FirTalos.instructions sm f (some lbl :: L) b with
          | error _ => rw [hB] at hW; cases hW
          | ok pb =>
            rw [hB] at hW; cases hW
            simp only [symNeverFalls, symNeverFallsInst, Bool.or_eq_true] at hNF
            simp only [neverFalls, Bool.or_eq_true]
            rcases hNF with hNB | hRest
            · exact .inl (ih b hSubB (some lbl :: L) pb hNB hB)
            · exact .inr (ih tl hSubTl L ws hRest hWs)
        | ifElse t e =>
          have hSubT : sizeOf t ≤ k := by simp at hSz; omega
          have hSubE : sizeOf e ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hW
          cases hT : FirTalos.instructions sm f (none :: L) t with
          | error _ => rw [hT] at hW; cases hW
          | ok pt =>
            rw [hT] at hW
            cases hE : FirTalos.instructions sm f (none :: L) e with
            | error _ => rw [hE] at hW; cases hW
            | ok pe =>
              rw [hE] at hW; cases hW
              simp only [symNeverFalls, symNeverFallsInst, Bool.or_eq_true, Bool.and_eq_true] at hNF
              simp only [neverFalls, Bool.or_eq_true, Bool.and_eq_true]
              rcases hNF with ⟨⟨⟨hNT, hBT⟩, hNE⟩, hBE⟩ | hRest
              · exact .inl ⟨⟨⟨ih t hSubT (none :: L) pt hNT hT, noBreakAt_of_adapted hBT hT⟩,
                  ih e hSubE (none :: L) pe hNE hE⟩, noBreakAt_of_adapted hBE hE⟩
              · exact .inr (ih tl hSubTl L ws hRest hWs)
        | _ =>
          simp only [symNeverFalls, symNeverFallsInst, Bool.false_or] at hNF
          exact neverFalls_cons_of_tail (ih tl hSubTl L ws hNF hWs)
  intro L body prog hNF hOk
  exact hStrong (sizeOf body) body (Nat.le_refl _) L prog hNF hOk

mutual
private def symAdaptable (allowed : List Name) (locals : List (FVarId × Fir.Wasm.AbiKind))
    (L : FirTalos.LabelContext) : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: rest => symAdaptableInst allowed locals L i && symAdaptable allowed locals L rest

private def symAdaptableInst (allowed : List Name) (locals : List (FVarId × Fir.Wasm.AbiKind))
    (L : FirTalos.LabelContext) : Fir.Wasm.Instruction → Bool
  | .localGet fv | .localGetObject fv | .localSet fv => (FirTalos.findFVar? locals fv).isSome
  | .br lbl => (FirTalos.findLabel? L lbl).isSome
  | .call (.declaration nm) => allowed.contains nm
  | .call (.runtime _) => false
  | .block lbl b => symAdaptable allowed locals (some lbl :: L) b
  | .loop lbl b => symAdaptable allowed locals (some lbl :: L) b
  | .ifElse t e => symAdaptable allowed locals (none :: L) t && symAdaptable allowed locals (none :: L) e
  | _ => true
end

private theorem instructions_ok_of_symAdaptable {sm : FwModule} {f : FwFunction} {allowed : List Name}
    (hCallOk : ∀ nm ∈ allowed, (FirTalos.callIndex? sm (.declaration nm)).isSome = true) :
    ∀ {L : FirTalos.LabelContext} {body : List Fir.Wasm.Instruction},
      symAdaptable allowed (f.params.toList ++ f.locals.toList) L body = true →
      ∃ prog, FirTalos.instructions sm f L body = .ok prog := by
  have hMut : ∀ k,
      (∀ (inst : Fir.Wasm.Instruction), sizeOf inst ≤ k →
        ∀ L, symAdaptableInst allowed (f.params.toList ++ f.locals.toList) L inst = true →
          ∃ wi, FirTalos.instruction sm f L inst = .ok wi) ∧
      (∀ (body : List Fir.Wasm.Instruction), sizeOf body ≤ k →
        ∀ L, symAdaptable allowed (f.params.toList ++ f.locals.toList) L body = true →
          ∃ prog, FirTalos.instructions sm f L body = .ok prog) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun inst h => by cases inst <;> simp at h, fun body h => ?_⟩
      cases body with
      | nil => intro L _; exact ⟨[], by simp [FirTalos.instructions, pure, Except.pure]⟩
      | cons _ _ => simp at h
    | succ k ih =>
      refine ⟨fun inst hSz L hA => ?_, fun body hSz L hA => ?_⟩
      · cases inst with
        | localGet fv | localGetObject fv | localSet fv =>
          simp only [symAdaptableInst, Option.isSome_iff_exists] at hA
          obtain ⟨idx, hIdx⟩ := hA
          simp only [FirTalos.instruction, hIdx, Pure.pure, Except.pure]; exact ⟨_, rfl⟩
        | br lbl =>
          simp only [symAdaptableInst, Option.isSome_iff_exists] at hA
          obtain ⟨idx, hIdx⟩ := hA
          simp only [FirTalos.instruction, hIdx, Pure.pure, Except.pure]; exact ⟨_, rfl⟩
        | call target =>
          cases target with
          | runtime _ => simp [symAdaptableInst] at hA
          | declaration nm =>
            simp only [symAdaptableInst, List.contains_eq_mem, decide_eq_true_eq] at hA
            obtain ⟨idx, hIdx⟩ := Option.isSome_iff_exists.mp (hCallOk nm hA)
            simp only [FirTalos.instruction, hIdx, Pure.pure, Except.pure]; exact ⟨_, rfl⟩
        | block lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hSz; omega
          obtain ⟨pb, hPb⟩ := ih.2 b hSub (some lbl :: L) hA
          simp only [FirTalos.instruction, hPb, Bind.bind, Except.bind, Pure.pure, Except.pure]; exact ⟨_, rfl⟩
        | loop lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hSz; omega
          obtain ⟨pb, hPb⟩ := ih.2 b hSub (some lbl :: L) hA
          simp only [FirTalos.instruction, hPb, Bind.bind, Except.bind, Pure.pure, Except.pure]; exact ⟨_, rfl⟩
        | ifElse t e =>
          have hSubT : sizeOf t ≤ k := by simp at hSz; omega
          have hSubE : sizeOf e ≤ k := by simp at hSz; omega
          simp only [symAdaptableInst, Bool.and_eq_true] at hA
          obtain ⟨pt, hPt⟩ := ih.2 t hSubT (none :: L) hA.1
          obtain ⟨pe, hPe⟩ := ih.2 e hSubE (none :: L) hA.2
          simp only [FirTalos.instruction, hPt, hPe, Bind.bind, Except.bind, Pure.pure, Except.pure]; exact ⟨_, rfl⟩
        | _ => simp only [FirTalos.instruction, Pure.pure, Except.pure]; exact ⟨_, rfl⟩
      · cases body with
        | nil => exact ⟨[], by simp [FirTalos.instructions, pure, Except.pure]⟩
        | cons hd tl =>
          have hSubH : sizeOf hd ≤ k := by simp at hSz; omega
          have hSubT : sizeOf tl ≤ k := by simp at hSz; omega
          simp only [symAdaptable, Bool.and_eq_true] at hA
          obtain ⟨w, hW⟩ := ih.1 hd hSubH L hA.1
          obtain ⟨ws, hWs⟩ := ih.2 tl hSubT L hA.2
          exact ⟨w :: ws, by simp [FirTalos.instructions, hW, hWs, Bind.bind, Except.bind, pure, Except.pure]⟩
  intro L body hA
  exact (hMut (sizeOf body)).2 body (Nat.le_refl _) L hA

private theorem none_orElse_eq {α : Type} (x : Option α) : (none <|> x) = x := rfl

private theorem callIndex_append_of_some {sm : FwModule} {extra : Array FwFunction}
    {target : Fir.Wasm.CallTarget} {idx : Nat}
    (hClosed : sm.imports = #[])
    (hAt : FirTalos.callIndex? sm target = some idx) :
    FirTalos.callIndex? { sm with functions := sm.functions ++ extra } target = some idx := by
  cases target with
  | runtime _ =>
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, hClosed] at hAt
  | declaration nm =>
    simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, hClosed, Array.findIdx?_empty,
      none_orElse_eq, FirTalos.findFunctionTarget?, Array.size_empty, Nat.zero_add,
      Option.map_eq_some_iff] at hAt ⊢
    obtain ⟨k, hFind, rfl⟩ := hAt
    refine ⟨k, ?_, rfl⟩
    rw [Array.findIdx?_eq_some_iff_getElem] at hFind ⊢
    obtain ⟨hLt, hP, hPre⟩ := hFind
    refine ⟨by simp; omega, by simp [Array.getElem_append_left hLt, hP],
      fun j hj => by simp [Array.getElem_append_left (Nat.lt_trans hj hLt), hPre j hj]⟩

private theorem instructions_append_eq {sm : FwModule} {extra : Array FwFunction}
    {f : FwFunction} (hClosed : sm.imports = #[]) :
    ∀ {L : FirTalos.LabelContext} {body : List Fir.Wasm.Instruction} {prog : Wasm.Program},
      FirTalos.instructions sm f L body = .ok prog →
      FirTalos.instructions { sm with functions := sm.functions ++ extra } f L body = .ok prog := by
  have hMut : ∀ k,
      (∀ (inst : Fir.Wasm.Instruction), sizeOf inst ≤ k →
        ∀ L wi, FirTalos.instruction sm f L inst = .ok wi →
          FirTalos.instruction { sm with functions := sm.functions ++ extra } f L inst = .ok wi) ∧
      (∀ (body : List Fir.Wasm.Instruction), sizeOf body ≤ k →
        ∀ L prog, FirTalos.instructions sm f L body = .ok prog →
          FirTalos.instructions { sm with functions := sm.functions ++ extra } f L body = .ok prog) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun inst h => by cases inst <;> simp at h, fun body h => ?_⟩
      cases body with
      | nil => intro L prog hOk; simpa [FirTalos.instructions] using hOk
      | cons _ _ => simp at h
    | succ k ih =>
      refine ⟨fun inst hSz L wi hOk => ?_, fun body hSz L prog hOk => ?_⟩
      · cases inst with
        | block lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk ⊢
          cases hB : FirTalos.instructions sm f (some lbl :: L) b with
          | error _ => rw [hB] at hOk; cases hOk
          | ok pb => rw [hB] at hOk; cases hOk; rw [ih.2 b hSub (some lbl :: L) pb hB]
        | loop lbl b =>
          have hSub : sizeOf b ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk ⊢
          cases hB : FirTalos.instructions sm f (some lbl :: L) b with
          | error _ => rw [hB] at hOk; cases hOk
          | ok pb => rw [hB] at hOk; cases hOk; rw [ih.2 b hSub (some lbl :: L) pb hB]
        | ifElse t e =>
          have hSubT : sizeOf t ≤ k := by simp at hSz; omega
          have hSubE : sizeOf e ≤ k := by simp at hSz; omega
          simp only [FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk ⊢
          cases hT : FirTalos.instructions sm f (none :: L) t with
          | error _ => rw [hT] at hOk; cases hOk
          | ok pt =>
            rw [hT] at hOk
            cases hE : FirTalos.instructions sm f (none :: L) e with
            | error _ => rw [hE] at hOk; cases hOk
            | ok pe => rw [hE] at hOk; cases hOk; rw [ih.2 t hSubT _ pt hT, ih.2 e hSubE _ pe hE]
        | call target =>
          simp only [FirTalos.instruction, Pure.pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          cases hC : FirTalos.callIndex? sm target with
          | none => rw [hC] at hOk; cases hOk
          | some idx => rw [hC] at hOk; cases hOk; rw [callIndex_append_of_some hClosed hC]
        | _ => simpa [FirTalos.instruction] using hOk
      · cases body with
        | nil => simpa [FirTalos.instructions] using hOk
        | cons hd tl =>
          have hSubH : sizeOf hd ≤ k := by simp at hSz; omega
          have hSubT : sizeOf tl ≤ k := by simp at hSz; omega
          obtain ⟨w, ws, hW, hWs, rfl⟩ := Linker.instructions_cons hOk
          simp [FirTalos.instructions, ih.1 hd hSubH L w hW, ih.2 tl hSubT L ws hWs,
            Bind.bind, Except.bind, pure, Except.pure]
  intro L body prog hOk
  exact (hMut (sizeOf body)).2 body (Nat.le_refl _) L prog hOk

private theorem functionTerminal_eq_nil_or_unreachable (sm : FwModule) (f : FwFunction) :
    FirTalos.functionTerminal sm f = [] ∨ FirTalos.functionTerminal sm f = [.unreachable] := by
  unfold FirTalos.functionTerminal
  dsimp only
  cases Fir.Wasm.checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList }
      (some []) f.body with
  | error _ => exact .inl rfl
  | ok flow =>
    by_cases hNone : flow.fallthrough.isNone = true
    · simp only [hNone, ↓reduceIte]
      cases f.body.getLast? with
      | none => exact .inr rfl
      | some inst => cases inst <;> simp
    · simp [hNone]

/-! ### 3b. Constructing the virtual extension `(sm', n')` and `MulFullInstalled sm' n' g` -/

private def mulClosureHelpers (g : Nat) : List FwFunction :=
  [ResidentBigNumeric.validateCommonFunction,
   ResidentBigNumeric.validateNaturalFunction,
   ResidentBigNumeric.naturalCountFunction,
   ResidentBigNumeric.naturalLowFunction,
   ResidentBigNumeric.naturalHighFunction,
   ResidentNumeric.makeNaturalFunction,
   ResidentNumeric.allocateOneLimbFunction,
   ResidentBigNumeric.allocateFunction,
   ResidentAllocator.allocateFunction g,
   ResidentAllocator.oomTrapFunction g,
   ResidentNatArithmetic.mulGenericFunction,
   ResidentNatArithmetic.mulFunction]

private def mulClosureNames : List Name :=
  [ResidentBigNumeric.validateCommonName,
   ResidentBigNumeric.validateNaturalName,
   ResidentBigNumeric.naturalCountName,
   ResidentBigNumeric.naturalLowName,
   ResidentBigNumeric.naturalHighName,
   ResidentNumeric.makeNaturalName,
   ResidentNumeric.allocateOneLimbName,
   ResidentBigNumeric.allocateName,
   ResidentAllocator.allocateName,
   ResidentAllocator.oomTrapName,
   ResidentNatArithmetic.mulGenericName,
   ResidentNatArithmetic.externalName `Nat.mul]

private def compareExtraAllowedNames : List Name :=
  [ResidentBigNumeric.naturalCountName,
   ResidentBigNumeric.naturalLowName,
   ResidentBigNumeric.naturalHighName,
   ResidentBigNumeric.integerCountName,
   ResidentBigNumeric.integerLowName,
   ResidentBigNumeric.integerHighName,
   ResidentBigNumeric.magnitudeCountName,
   ResidentBigNumeric.magnitudeLowName,
   ResidentBigNumeric.magnitudeHighName,
   ResidentBigNumeric.compareAtName,
   ResidentBigNumeric.compareName]

private theorem callees_in_of_all {body : List Fir.Wasm.Instruction}
    (h : (FirTalos.Renaming.callees body).all
      (fun c => match c with | .declaration nm => mulClosureNames.contains nm | .runtime _ => false) = true) :
    ∀ c ∈ FirTalos.Renaming.callees body, ∃ nm ∈ mulClosureNames, c = .declaration nm := by
  intro c hc
  have h1 := List.all_eq_true.mp h c hc
  cases c with
  | runtime _ => cases h1
  | declaration nm =>
    simp only [List.contains_eq_mem, decide_eq_true_eq] at h1
    exact ⟨nm, h1, rfl⟩

private theorem mulClosureHelpers_callees (g : Nat) :
    ∀ u ∈ mulClosureHelpers g,
      ∀ c ∈ FirTalos.Renaming.callees u.body, ∃ nm ∈ mulClosureNames, c = .declaration nm := by
  intro u hu
  simp only [mulClosureHelpers, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact callees_in_of_all (by decide +kernel)
  · exact callees_in_of_all (by decide +kernel)
  · exact callees_in_of_all (by decide +kernel)
  · exact callees_in_of_all (by decide +kernel)
  · exact callees_in_of_all (by decide +kernel)
  · exact callees_in_of_all (by decide +kernel)
  · exact callees_in_of_all (by decide +kernel)
  · exact callees_in_of_all (by decide +kernel)
  · intro c hc
    have hEmpty : FirTalos.Renaming.callees (ResidentAllocator.allocateFunction g).body = [] := by
      simp [ResidentAllocator.allocateFunction, trapWhenTrue, requireAligned, reuseSearchBody,
        ResidentAllocator.bucketAddressBody, ResidentAllocator.validateCandidateBody,
        oomWhenTrue, pagesForEnd, FirTalos.Renaming.callees]
    rw [hEmpty] at hc; cases hc
  · intro c hc
    have hEmpty : FirTalos.Renaming.callees (ResidentAllocator.oomTrapFunction g).body = [] := by
      simp [ResidentAllocator.oomTrapFunction, FirTalos.Renaming.callees]
    rw [hEmpty] at hc; cases hc
  · exact callees_in_of_all (by decide +kernel)
  · exact callees_in_of_all (by decide +kernel)

private theorem mulClosureHelpers_symNeverFalls (g : Nat) :
    ∀ u ∈ mulClosureHelpers g, symNeverFalls [] u.body = true := by
  intro u hu
  simp only [mulClosureHelpers, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by decide +kernel
  · exact by decide +kernel
  · exact by decide +kernel
  · exact by decide +kernel
  · exact by decide +kernel
  · exact by decide +kernel
  · exact by decide +kernel
  · exact by decide +kernel
  · unfold ResidentAllocator.allocateFunction; dsimp only
    repeat (apply symNeverFalls_append_of_right)
    simp [symNeverFalls, symNeverFallsInst]
  · simp [ResidentAllocator.oomTrapFunction, symNeverFalls, symNeverFallsInst]
  · exact by decide +kernel
  · exact by decide +kernel

private theorem compareExtraHelpers_symAdaptable :
    ∀ u ∈ compareExtraHelpers,
      symAdaptable compareExtraAllowedNames (u.params.toList ++ u.locals.toList) [] u.body = true := by
  intro u hu
  simp only [compareExtraHelpers, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact by decide +kernel

private theorem allMulFullHelpers_names_nodup (g : Nat) :
    ((mulClosureHelpers g ++ compareExtraHelpers).map (·.name)).Nodup := by
  have hMap : (mulClosureHelpers g ++ compareExtraHelpers).map (·.name) =
      mulClosureNames ++ compareExtraHelpers.map (·.name) := by
    simp only [List.map_append, mulClosureHelpers, mulClosureNames, List.map_cons, List.map_nil]
    rfl
  rw [hMap]; decide +kernel

private theorem mapM_ok_length {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ys.length = xs.length
  | [], _, h => by simp [Pure.pure, Except.pure] at h; cases h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hx : f x with
    | error _ => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | error _ => rw [hxs] at h; cases h
      | ok ys' => rw [hxs] at h; cases h; simp [mapM_ok_length hxs]

private theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a b}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hNd, a, b, ha, hb, hEq => by
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (hEq ▸ List.mem_map_of_mem hb') hNd.1
    · exact absurd (hEq.symm ▸ List.mem_map_of_mem ha') hNd.1
    · exact nodup_map_inj hNd.2 ha' hb' hEq

/-- Build the virtual extension `(sm', n')` of `(art.linked, translated art.linked rows)` with
full `MulFullInstalled sm' n' g`, identical memory capacity, and identical `Wasm.run` at `mulIdx`! -/
private theorem mulFullInstalled_ext_of_mem {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g mulIdx : Nat}
    {mulAct : FwFunction} {mulFn : Wasm.Function}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (hKeptMG : Kept art.linked.functions [ResidentNatArithmetic.mulGenericFunction])
    (hMulMem : mulAct ∈ art.linked.functions)
    (hMulSame : Same ResidentNatArithmetic.mulFunction mulAct)
    (hMulCall : FirTalos.callIndex? art.linked (.declaration ResidentNatArithmetic.mulFunction.name) = some mulIdx)
    (hMulAdapt : FirTalos.function art.linked mulAct = .ok mulFn)
    (hMulAt : (translated art.linked rows).funcs[mulIdx]? = some mulFn) :
    ∃ (sm' : FwModule) (n' : Wasm.Module) (H : MulFullInstalled sm' n' g),
      H.mulIdx = mulIdx ∧
      (∀ b : Store Unit, b.memoryCap n' 0 = b.memoryCap (translated art.linked rows) 0) ∧
      (∀ fuel (st : Store Unit) args,
        Wasm.run fuel n' H.mulIdx st args {} =
        Wasm.run fuel (translated art.linked rows) mulIdx st args {}) ∧
      (∀ fuel (st : Store Unit) args vs st',
        Wasm.run fuel n' H.mulIdx st args {} = .Success vs st' → StoreShapeEq st st') := by
  set sm := art.linked
  set n := translated art.linked rows
  have hClosedSm : sm.imports = #[] := d.closed
  have hClosedN : n.imports = [] := by simp [n, translated, sm, hClosedSm]
  have hMem32 : n.memIs64 = false := by
    unfold Wasm.Module.memIs64 n translated; cases sm.memory <;> rfl
  -- Step 1: Collect all 12 `mulClosureHelpers g` in `art.linked` with `Same` and decoded `Wasm.Function`.
  have hMulBody : mulAct.body = ResidentNatArithmetic.mulFunction.body := hMulSame.body
  have hVN : ∃ h ∈ sm.functions, h.name = ResidentBigNumeric.validateNaturalName :=
    callee_mem_of_valid d.valid d.closed hMulMem (hMulBody ▸ (by decide +kernel))
  have hNC : ∃ h ∈ sm.functions, h.name = ResidentBigNumeric.naturalCountName :=
    callee_mem_of_valid d.valid d.closed hMulMem (hMulBody ▸ (by decide +kernel))
  have hNL : ∃ h ∈ sm.functions, h.name = ResidentBigNumeric.naturalLowName :=
    callee_mem_of_valid d.valid d.closed hMulMem (hMulBody ▸ (by decide +kernel))
  have hNH : ∃ h ∈ sm.functions, h.name = ResidentBigNumeric.naturalHighName :=
    callee_mem_of_valid d.valid d.closed hMulMem (hMulBody ▸ (by decide +kernel))
  have hMN : ∃ h ∈ sm.functions, h.name = ResidentNumeric.makeNaturalName :=
    callee_mem_of_valid d.valid d.closed hMulMem (hMulBody ▸ (by decide +kernel))
  have hMG : ∃ h ∈ sm.functions, h.name = ResidentNatArithmetic.mulGenericName :=
    callee_mem_of_valid d.valid d.closed hMulMem (hMulBody ▸ (by decide +kernel))
  obtain ⟨mgIdx, mgAct, mgFn, hMgMem, hMgSame, hMgCall, hMgAdapt, hMgAt⟩ :=
    kept_decode_same d hKeptMG (u := ResidentNatArithmetic.mulGenericFunction) (by simp) hMG
  have hBA : ∃ h ∈ sm.functions, h.name = ResidentBigNumeric.allocateName :=
    callee_mem_of_valid d.valid d.closed hMgMem (hMgSame.body ▸ (by decide +kernel))
  obtain ⟨bw⟩ := bitwiseCoreInstalled_of_mem compiled d frontier hVN hNC hNL hNH hMN hBA
  have hKeptOom := Joint.NatAddSub.compiled_oomTrap_ships compiled d.valid frontier
  have hOomThere : ∃ h ∈ sm.functions, h.name = ResidentAllocator.oomTrapName := by
    obtain ⟨k, _, _, hMemK, hEqK, _, _⟩ := decoded_func_of_callIndex d bw.oomCall
    exact ⟨k, hMemK, hEqK⟩
  obtain ⟨oomIdx, oomAct, oomFn, _, hOomSame, hOomCall, hOomAdapt, hOomAt⟩ :=
    kept_decode_same d hKeptOom (u := ResidentAllocator.oomTrapFunction g) (by simp) hOomThere
  have hClosurePresent : ∀ u ∈ mulClosureHelpers g,
      ∃ idx actual fn,
        Same u actual ∧
        FirTalos.callIndex? sm (.declaration u.name) = some idx ∧
        FirTalos.function sm actual = .ok fn ∧
        n.funcs[idx]? = some fn := by
    intro u hu
    simp only [mulClosureHelpers, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨bw.base.core.validateCommonIdx, bw.base.core.validateCommonActual, bw.base.core.validateCommonFn,
        bw.base.core.validateCommonSame, bw.base.core.validateCommonFound, bw.base.core.validateCommonAdapted,
        by simpa [n, hClosedN] using bw.base.core.validateCommonAt⟩
    · exact ⟨bw.base.core.validateNaturalIdx, bw.base.core.validateNaturalActual, bw.base.core.validateNaturalFn,
        bw.base.core.validateNaturalSame, bw.base.core.validateNaturalFound, bw.base.core.validateNaturalAdapted,
        by simpa [n, hClosedN] using bw.base.core.validateNaturalAt⟩
    · exact ⟨bw.base.core.naturalCountIdx, ResidentBigNumeric.naturalCountFunction, bw.base.core.naturalCountFn,
        .refl _, bw.base.core.naturalCountFound, bw.base.core.naturalCountAdapted,
        by simpa [n, hClosedN] using bw.base.core.naturalCountAt⟩
    · exact ⟨bw.base.core.naturalLowIdx, bw.base.core.naturalLowActual, bw.base.core.naturalLowFn,
        bw.base.core.naturalLowSame, bw.base.core.naturalLowFound, bw.base.core.naturalLowAdapted,
        by simpa [n, hClosedN] using bw.base.core.naturalLowAt⟩
    · exact ⟨bw.base.core.naturalHighIdx, bw.base.core.naturalHighActual, bw.base.core.naturalHighFn,
        bw.base.core.naturalHighSame, bw.base.core.naturalHighFound, bw.base.core.naturalHighAdapted,
        by simpa [n, hClosedN] using bw.base.core.naturalHighAt⟩
    · exact ⟨bw.base.core.makeNaturalIdx, ResidentNumeric.makeNaturalFunction, bw.base.makeNatFn,
        .refl _, bw.base.core.makeNaturalFound, bw.base.makeNatAdapted, bw.base.makeNatFound⟩
    · exact ⟨bw.base.oneLimbIdx, ResidentNumeric.allocateOneLimbFunction, bw.base.oneLimbFn,
        .refl _, bw.base.oneLimbCall, bw.base.oneLimbAdapted, bw.base.oneLimbFound⟩
    · exact ⟨bw.bigAllocIdx, ResidentBigNumeric.allocateFunction, bw.bigAllocFn,
        .refl _, bw.bigAllocCall, bw.bigAllocAdapted, bw.bigAllocFound⟩
    · exact ⟨bw.base.allocIdx, ResidentAllocator.allocateFunction g, bw.base.allocFn,
        .refl _, bw.base.allocCall, bw.base.allocAdapted, bw.base.allocFound⟩
    · exact ⟨oomIdx, oomAct, oomFn, hOomSame, hOomCall, hOomAdapt, hOomAt⟩
    · exact ⟨mgIdx, mgAct, mgFn, hMgSame, hMgCall, hMgAdapt, hMgAt⟩
    · exact ⟨mulIdx, mulAct, mulFn, hMulSame, hMulCall, hMulAdapt, hMulAt⟩
  -- Step 2: Construct `extra`, `sm'`, and verify `callIndex?` + `FirTalos.function sm' u` for all 20 helpers!
  let extra : List FwFunction :=
    compareExtraHelpers.filter fun u => !(sm.functions.any (·.name == u.name))
  let sm' : FwModule := { sm with functions := sm.functions ++ extra.toArray }
  have hClosedSm' : sm'.imports = #[] := hClosedSm
  have hExtraNodup : (extra.map (·.name)).Nodup := by
    have hCmpNodup : (compareExtraHelpers.map (·.name)).Nodup := by decide +kernel
    exact List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hCmpNodup
  have hAllHasIdx : ∀ u ∈ mulClosureHelpers g ++ compareExtraHelpers,
      ∃ idx, FirTalos.callIndex? sm' (.declaration u.name) = some idx := by
    intro u hu
    rcases List.mem_append.mp hu with hC | hE
    · obtain ⟨idx, _, _, _, hAt, _, _⟩ := hClosurePresent u hC
      exact ⟨idx, callIndex_append_of_some hClosedSm hAt⟩
    · by_cases hIn : sm.functions.any (·.name == u.name) = true
      · obtain ⟨f, hf, hEq⟩ := Array.any_eq_true'.mp hIn
        obtain ⟨idx, _, hCall, _, _, _⟩ := decoded_func_of_mem d hf
        rw [beq_iff_eq.mp hEq] at hCall
        exact ⟨idx, callIndex_append_of_some hClosedSm hCall⟩
      · have hMemExtra : u ∈ extra :=
          List.mem_filter.mpr ⟨hE, by simp [hIn]⟩
        have hMemSm' : u ∈ sm'.functions := by
          simp only [sm', Array.mem_append]; exact .inr (Array.mem_toList_iff.mp (by simpa using hMemExtra))
        have hAny : sm'.functions.any (·.name == u.name) = true :=
          Array.any_eq_true'.mpr ⟨u, hMemSm', by simp⟩
        obtain ⟨idx, hFind⟩ := Option.isSome_iff_exists.mp (by rw [Array.findIdx?_isSome]; exact hAny)
        exact ⟨idx, by
          simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, hClosedSm', Array.findIdx?_empty]
          change FirTalos.findFunctionTarget? sm' u.name = some idx
          simp [FirTalos.findFunctionTarget?, hClosedSm', hFind]⟩
  have hAllowedOk : ∀ nm ∈ compareExtraAllowedNames,
      (FirTalos.callIndex? sm' (.declaration nm)).isSome = true := by
    intro nm hNm
    have hInAll : ∃ u ∈ mulClosureHelpers g ++ compareExtraHelpers, u.name = nm := by
      simp only [compareExtraAllowedNames, List.mem_cons, List.not_mem_nil, or_false] at hNm
      rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ResidentBigNumeric.naturalCountFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.naturalLowFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.naturalHighFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.integerCountFunction, by simp [compareExtraHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.integerLowFunction, by simp [compareExtraHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.integerHighFunction, by simp [compareExtraHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.magnitudeCountFunction, by simp [compareExtraHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.magnitudeLowFunction, by simp [compareExtraHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.magnitudeHighFunction, by simp [compareExtraHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.compareAtFunction, by simp [compareExtraHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.compareFunction, by simp [compareExtraHelpers], rfl⟩
    obtain ⟨u, hu, rfl⟩ := hInAll
    obtain ⟨idx, hIdx⟩ := hAllHasIdx u hu
    simp [hIdx]
  have hAllAdapt : ∀ u ∈ mulClosureHelpers g ++ compareExtraHelpers,
      ∃ fn, FirTalos.function sm' u = .ok fn := by
    intro u hu
    rcases List.mem_append.mp hu with hC | hE
    · obtain ⟨_, actual, _, hSame, _, hAdapt, _⟩ := hClosurePresent u hC
      unfold FirTalos.function at hAdapt
      obtain ⟨prog, hProg, _⟩ := bind_ok hAdapt
      rw [hSame.body, (instruction_eq_of_same (sm := sm) hSame).2 [] u.body] at hProg
      have hProg' := instructions_append_eq (extra := extra.toArray) hClosedSm hProg
      unfold FirTalos.function; rw [hProg']; exact ⟨_, rfl⟩
    · obtain ⟨prog, hProg⟩ := instructions_ok_of_symAdaptable hAllowedOk (compareExtraHelpers_symAdaptable u hE)
      unfold FirTalos.function; rw [hProg]; exact ⟨_, rfl⟩
  -- Step 3: Build `n'` by canonicalizing the `mulClosureHelpers g ++ compareExtraHelpers` slots
  -- in `n.funcs` and appending the compiled `extra` functions!
  let allH := mulClosureHelpers g ++ compareExtraHelpers
  let canonicalForIdx (i : Nat) (default : Wasm.Function) : Wasm.Function :=
    match allH.find? fun u => FirTalos.callIndex? sm' (.declaration u.name) == some i with
    | some u => match FirTalos.function sm' u with | .ok fn => fn | .error _ => default
    | none => default
  let nFuncsSuffix : List Wasm.Function :=
    extra.map fun u =>
      match FirTalos.function sm' u with
      | .ok fn => fn
      | .error _ => { params := [], locals := [], results := [], body := [] }
  let n' : Wasm.Module := { n with funcs := n.funcs.mapIdx canonicalForIdx ++ nFuncsSuffix }
  have hNLen : n.funcs.length = sm.functions.size := by
    have hD := mapM_ok_length d.translated
    simpa [n, translated, sm] using hD
  have hCallAtName : ∀ {nm : Name} {idx : Nat},
      FirTalos.callIndex? sm' (.declaration nm) = some idx →
      ∃ h, sm'.functions[idx]? = some h ∧ h.name = nm := by
    intro nm idx hAt
    simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, hClosedSm', Array.findIdx?_empty] at hAt
    change FirTalos.findFunctionTarget? sm' nm = some idx at hAt
    simp only [FirTalos.findFunctionTarget?, hClosedSm', Array.size_empty, Nat.zero_add,
      Option.map_eq_some_iff] at hAt
    obtain ⟨k, hFind, rfl⟩ := hAt
    obtain ⟨hLt, hEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFind
    exact ⟨sm'.functions[k], Array.getElem?_eq_getElem hLt, beq_iff_eq.mp hEq⟩
  have hInstalledExt : ∀ u ∈ allH,
      ∃ idx fn,
        FirTalos.callIndex? sm' (.declaration u.name) = some idx ∧
        FirTalos.function sm' u = .ok fn ∧
        n'.imports[idx]? = none ∧
        n'.funcs[idx - n'.imports.length]? = some fn := by
    intro u hu
    obtain ⟨idx, hIdx⟩ := hAllHasIdx u hu
    obtain ⟨fn, hFn⟩ := hAllAdapt u hu
    refine ⟨idx, fn, hIdx, hFn, by simp [n', hClosedN], ?_⟩
    simp only [n', hClosedN, List.length_nil, Nat.sub_zero]
    by_cases hLt : idx < n.funcs.length
    · rw [List.getElem?_append_left (by simp [hLt]), List.getElem?_mapIdx]
      have hSome : n.funcs[idx]? = some n.funcs[idx] := List.getElem?_eq_getElem hLt
      rw [hSome]; dsimp only [Option.map_some, canonicalForIdx]
      have hFindU : (allH.find? fun v => FirTalos.callIndex? sm' (.declaration v.name) == some idx) = some u := by
        have hAny : ∃ v ∈ allH, (FirTalos.callIndex? sm' (.declaration v.name) == some idx) = true :=
          ⟨u, hu, by simp [hIdx]⟩
        cases hF : allH.find? (fun v => FirTalos.callIndex? sm' (.declaration v.name) == some idx) with
        | none =>
          obtain ⟨v, hv, hP⟩ := hAny
          exact absurd hP (by simpa using List.find?_eq_none.mp hF v hv)
        | some v =>
          have hvMem := List.mem_of_find?_eq_some hF
          have hvIdx := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hF).1
          obtain ⟨h1, hAt1, hNm1⟩ := hCallAtName hvIdx
          obtain ⟨h2, hAt2, hNm2⟩ := hCallAtName hIdx
          cases Option.some.inj (hAt1.symm.trans hAt2)
          have hEqName : v.name = u.name := hNm1.symm.trans hNm2
          have hEqVU : v = u := nodup_map_inj (allMulFullHelpers_names_nodup g) hvMem hu hEqName
          rw [hEqVU]
      rw [hFindU]; dsimp only; rw [hFn]
    · have hGe : n.funcs.length ≤ idx := Nat.le_of_not_lt hLt
      rw [List.getElem?_append_right (by simp [hGe])]
      have hFindSm' : sm'.functions.findIdx? (·.name == u.name) = some idx := by
        simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, hClosedSm', Array.findIdx?_empty] at hIdx
        change FirTalos.findFunctionTarget? sm' u.name = some idx at hIdx
        simp only [FirTalos.findFunctionTarget?, hClosedSm', Array.size_empty, Nat.zero_add,
          Option.map_eq_some_iff] at hIdx
        obtain ⟨k, hF, rfl⟩ := hIdx; exact hF
      obtain ⟨hIdxLt, hGetNm, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFindSm'
      have hSzSm' : sm'.functions.size = sm.functions.size + extra.length := by simp [sm']
      have hSubLt : idx - n.funcs.length < extra.length := by omega
      have hGetExtra : sm'.functions[idx] = extra[idx - n.funcs.length] := by
        simp only [sm', Array.getElem_append_right (by omega : sm.functions.size ≤ idx), hNLen,
          List.getElem_toArray]
      have hUInExtra : extra[idx - n.funcs.length] = u := by
        have hNameEq : extra[idx - n.funcs.length].name = u.name := by
          rw [← hGetExtra]; exact beq_iff_eq.mp hGetNm
        have hNotInSm : sm.functions.any (·.name == u.name) = false := by
          cases hAny : sm.functions.any (·.name == u.name) with
          | false => rfl
          | true =>
            obtain ⟨f0, hf0, hEq0⟩ := Array.any_eq_true'.mp hAny
            obtain ⟨j0, hJ0Lt, rfl⟩ := Array.mem_iff_getElem.mp hf0
            have hPre := (Array.findIdx?_eq_some_iff_getElem.mp hFindSm').2.2 j0 (by omega)
            simp [sm', Array.getElem_append_left hJ0Lt, hEq0] at hPre
        have hMemU : u ∈ extra := by
          rcases List.mem_append.mp hu with hC | hE
          · obtain ⟨idx0, _, _, _, hAt0, _, _⟩ := hClosurePresent u hC
            have hAt0' := callIndex_append_of_some (extra := extra.toArray) hClosedSm hAt0
            rw [hIdx] at hAt0'; cases hAt0'
            have hLt0 : idx < sm.functions.size := by
              simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, hClosedSm, Array.findIdx?_empty] at hAt0
              change FirTalos.findFunctionTarget? sm u.name = some idx at hAt0
              simp only [FirTalos.findFunctionTarget?, hClosedSm, Array.size_empty, Nat.zero_add,
                Option.map_eq_some_iff] at hAt0
              obtain ⟨k0, hF0, rfl⟩ := hAt0
              exact (Array.findIdx?_eq_some_iff_getElem.mp hF0).1
            omega
          · exact List.mem_filter.mpr ⟨hE, by simp [hNotInSm]⟩
        exact nodup_map_inj hExtraNodup (List.getElem_mem hSubLt) hMemU hNameEq
      simp only [nFuncsSuffix, List.length_mapIdx, List.getElem?_map,
        List.getElem?_eq_getElem hSubLt, hUInExtra, Option.map_some, hFn]
  -- Step 4: Assemble `H : MulFullInstalled sm' n' g` directly from `hInstalledExt`!
  obtain ⟨vcIdx, vcFn, hVcAt, hVcAd, hVcNI, hVcIn⟩ := hInstalledExt ResidentBigNumeric.validateCommonFunction (by simp [allH, mulClosureHelpers])
  obtain ⟨vnIdx, vnFn, hVnAt, hVnAd, hVnNI, hVnIn⟩ := hInstalledExt ResidentBigNumeric.validateNaturalFunction (by simp [allH, mulClosureHelpers])
  obtain ⟨ncIdx, ncFn, hNcAt, hNcAd, hNcNI, hNcIn⟩ := hInstalledExt ResidentBigNumeric.naturalCountFunction (by simp [allH, mulClosureHelpers])
  obtain ⟨nlIdx, nlFn, hNlAt, hNlAd, hNlNI, hNlIn⟩ := hInstalledExt ResidentBigNumeric.naturalLowFunction (by simp [allH, mulClosureHelpers])
  obtain ⟨nhIdx, nhFn, hNhAt, hNhAd, hNhNI, hNhIn⟩ := hInstalledExt ResidentBigNumeric.naturalHighFunction (by simp [allH, mulClosureHelpers])
  obtain ⟨icIdx, icFn, hIcAt, hIcAd, hIcNI, hIcIn⟩ := hInstalledExt ResidentBigNumeric.integerCountFunction (by simp [allH, compareExtraHelpers])
  obtain ⟨ilIdx, ilFn, hIlAt, hIlAd, hIlNI, hIlIn⟩ := hInstalledExt ResidentBigNumeric.integerLowFunction (by simp [allH, compareExtraHelpers])
  obtain ⟨ihIdx, ihFn, hIhAt, hIhAd, hIhNI, hIhIn⟩ := hInstalledExt ResidentBigNumeric.integerHighFunction (by simp [allH, compareExtraHelpers])
  obtain ⟨mcIdx, mcFn, hMcAt, hMcAd, hMcNI, hMcIn⟩ := hInstalledExt ResidentBigNumeric.magnitudeCountFunction (by simp [allH, compareExtraHelpers])
  obtain ⟨mlIdx, mlFn, hMlAt, hMlAd, hMlNI, hMlIn⟩ := hInstalledExt ResidentBigNumeric.magnitudeLowFunction (by simp [allH, compareExtraHelpers])
  obtain ⟨mhIdx, mhFn, hMhAt, hMhAd, hMhNI, hMhIn⟩ := hInstalledExt ResidentBigNumeric.magnitudeHighFunction (by simp [allH, compareExtraHelpers])
  obtain ⟨caIdx, caFn, hCaAt, hCaAd, hCaNI, hCaIn⟩ := hInstalledExt ResidentBigNumeric.compareAtFunction (by simp [allH, compareExtraHelpers])
  obtain ⟨cpIdx, cpFn, hCpAt, hCpAd, hCpNI, hCpIn⟩ := hInstalledExt ResidentBigNumeric.compareFunction (by simp [allH, compareExtraHelpers])
  obtain ⟨alIdx, alFn, hAlAt, hAlAd, hAlNI, hAlIn⟩ := hInstalledExt (ResidentAllocator.allocateFunction g) (by simp [allH, mulClosureHelpers])
  obtain ⟨ooIdx, ooFn, hOoAt, hOoAd, hOoNI, hOoIn⟩ := hInstalledExt (ResidentAllocator.oomTrapFunction g) (by simp [allH, mulClosureHelpers])
  obtain ⟨olIdx, olFn, hOlAt, hOlAd, hOlNI, hOlIn⟩ := hInstalledExt ResidentNumeric.allocateOneLimbFunction (by simp [allH, mulClosureHelpers])
  obtain ⟨mnIdx, mnFn, hMnAt, hMnAd, hMnNI, hMnIn⟩ := hInstalledExt ResidentNumeric.makeNaturalFunction (by simp [allH, mulClosureHelpers])
  obtain ⟨baIdx, baFn, hBaAt, hBaAd, hBaNI, hBaIn⟩ := hInstalledExt ResidentBigNumeric.allocateFunction (by simp [allH, mulClosureHelpers])
  obtain ⟨mgIdx', mgFn', hMgAt', hMgAd', hMgNI', hMgIn'⟩ := hInstalledExt ResidentNatArithmetic.mulGenericFunction (by simp [allH, mulClosureHelpers])
  obtain ⟨mlIdx', mlFn', hMlAt', hMlAd', hMlNI', hMlIn'⟩ := hInstalledExt ResidentNatArithmetic.mulFunction (by simp [allH, mulClosureHelpers])
  have hMulIdxEq : mlIdx' = mulIdx := by
    have h1 := callIndex_append_of_some (extra := extra.toArray) hClosedSm hMulCall
    exact Option.some.inj (hMlAt'.symm.trans h1)
  let H : MulFullInstalled sm' n' g := {
    validateCommonIdx := vcIdx, validateCommonFn := vcFn, validateCommonAt := hVcAt,
    validateCommonAdapted := hVcAd, validateCommonNotImport := hVcNI, validateCommonInstalled := hVcIn,
    naturalCountIdx := ncIdx, naturalCountFn := ncFn, naturalCountAt := hNcAt,
    naturalCountAdapted := hNcAd, naturalCountNotImport := hNcNI, naturalCountInstalled := hNcIn,
    naturalLowIdx := nlIdx, naturalLowFn := nlFn, naturalLowAt := hNlAt,
    naturalLowAdapted := hNlAd, naturalLowNotImport := hNlNI, naturalLowInstalled := hNlIn,
    naturalHighIdx := nhIdx, naturalHighFn := nhFn, naturalHighAt := hNhAt,
    naturalHighAdapted := hNhAd, naturalHighNotImport := hNhNI, naturalHighInstalled := hNhIn,
    integerCountIdx := icIdx, integerCountFn := icFn, integerCountAt := hIcAt,
    integerCountAdapted := hIcAd, integerCountNotImport := hIcNI, integerCountInstalled := hIcIn,
    integerLowIdx := ilIdx, integerLowFn := ilFn, integerLowAt := hIlAt,
    integerLowAdapted := hIlAd, integerLowNotImport := hIlNI, integerLowInstalled := hIlIn,
    integerHighIdx := ihIdx, integerHighFn := ihFn, integerHighAt := hIhAt,
    integerHighAdapted := hIhAd, integerHighNotImport := hIhNI, integerHighInstalled := hIhIn,
    magnitudeCountIdx := mcIdx, magnitudeCountFn := mcFn, magnitudeCountAt := hMcAt,
    magnitudeCountAdapted := hMcAd, magnitudeCountNotImport := hMcNI, magnitudeCountInstalled := hMcIn,
    magnitudeLowIdx := mlIdx, magnitudeLowFn := mlFn, magnitudeLowAt := hMlAt,
    magnitudeLowAdapted := hMlAd, magnitudeLowNotImport := hMlNI, magnitudeLowInstalled := hMlIn,
    magnitudeHighIdx := mhIdx, magnitudeHighFn := mhFn, magnitudeHighAt := hMhAt,
    magnitudeHighAdapted := hMhAd, magnitudeHighNotImport := hMhNI, magnitudeHighInstalled := hMhIn,
    compareAtIdx := caIdx, compareAtFn := caFn, compareAtAt := hCaAt,
    compareAtAdapted := hCaAd, compareAtNotImport := hCaNI, compareAtInstalled := hCaIn,
    compareIdx := cpIdx, compareFn := cpFn, compareAt := hCpAt,
    compareAdapted := hCpAd, compareNotImport := hCpNI, compareInstalled := hCpIn,
    validateNaturalIdx := vnIdx, validateNaturalFn := vnFn, validateNaturalAt := hVnAt,
    validateNaturalAdapted := hVnAd, validateNaturalNotImport := hVnNI, validateNaturalInstalled := hVnIn,
    memory32 := hMem32,
    allocIdx := alIdx, allocFn := alFn, allocAt := hAlAt,
    allocAdapted := hAlAd, allocNotImport := hAlNI, allocInstalled := hAlIn,
    oomTrapIdx := ooIdx, oomTrapFn := ooFn, oomTrapAt := hOoAt,
    oomTrapAdapted := hOoAd, oomTrapNotImport := hOoNI, oomTrapInstalled := hOoIn,
    oneLimbIdx := olIdx, oneLimbFn := olFn, oneLimbAt := hOlAt,
    oneLimbAdapted := hOlAd, oneLimbNotImport := hOlNI, oneLimbInstalled := hOlIn,
    makeNaturalIdx := mnIdx, makeNaturalFn := mnFn, makeNaturalAt := hMnAt,
    makeNaturalAdapted := hMnAd, makeNaturalNotImport := hMnNI, makeNaturalInstalled := hMnIn,
    bigAllocIdx := baIdx, bigAllocFn := baFn, bigAllocAt := hBaAt,
    bigAllocAdapted := hBaAd, bigAllocNotImport := hBaNI, bigAllocInstalled := hBaIn,
    mulGenericIdx := mgIdx', mulGenericFn := mgFn', mulGenericAt := hMgAt',
    mulGenericAdapted := hMgAd', mulGenericNotImport := hMgNI', mulGenericInstalled := hMgIn',
    mulIdx := mlIdx', mulFn := mlFn', mulAt := hMlAt',
    mulAdapted := hMlAd', mulNotImport := hMlNI', mulInstalled := hMlIn' }
  -- Step 5: Prove `ClosedSetAgreement n' n S` on the 12-helper closed index set `S`!
  let S : Nat → Prop := fun k =>
    ∃ u ∈ mulClosureHelpers g, FirTalos.callIndex? sm (.declaration u.name) = some k
  have hMapS : ∀ nm ∈ mulClosureNames, ∀ idx,
      FirTalos.callIndex? sm (.declaration nm) = some idx → S idx := by
    intro nm hNm idx hAt
    have hIn : ∃ u ∈ mulClosureHelpers g, u.name = nm := by
      simp only [mulClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hNm
      rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ResidentBigNumeric.validateCommonFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.validateNaturalFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.naturalCountFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.naturalLowFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.naturalHighFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentNumeric.makeNaturalFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentNumeric.allocateOneLimbFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentBigNumeric.allocateFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentAllocator.allocateFunction g, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentAllocator.oomTrapFunction g, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentNatArithmetic.mulGenericFunction, by simp [mulClosureHelpers], rfl⟩
      · exact ⟨ResidentNatArithmetic.mulFunction, by simp [mulClosureHelpers], rfl⟩
    obtain ⟨u, hu, rfl⟩ := hIn
    exact ⟨u, hu, hAt⟩
  have hAgree : ClosedSetAgreement n' n S := {
    mem := rfl
    extra := rfl
    imp1 := hClosedN
    imp2 := hClosedN
    closed := by
      intro k ⟨u, hu, hAtK⟩
      obtain ⟨idx0, actual, fnN, hSame, hAt0, hAdaptN, hAtN⟩ := hClosurePresent u hu
      cases Option.some.inj (hAtK.symm.trans hAt0)
      obtain ⟨idx', fnN', hAt', hAdaptN', _, hAtN'⟩ := hInstalledExt u (List.mem_append_left _ hu)
      have hIdxEq : idx' = k := Option.some.inj (hAt'.symm.trans (callIndex_append_of_some hClosedSm hAtK))
      subst hIdxEq
      simp only [n', hClosedN, List.length_nil, Nat.sub_zero] at hAtN'
      have hAdaptN0 := hAdaptN
      unfold FirTalos.function at hAdaptN0
      obtain ⟨core, hCoreActual, _⟩ := bind_ok hAdaptN0
      have hCoreU : FirTalos.instructions sm u [] u.body = .ok core := by
        rwa [hSame.body, (instruction_eq_of_same (sm := sm) hSame).2 [] u.body] at hCoreActual
      have hCoreU' : FirTalos.instructions sm' u [] u.body = .ok core :=
        instructions_append_eq (extra := extra.toArray) hClosedSm hCoreU
      have hDecompN := function_decomp_of_same hSame hAdaptN hCoreU
      have hDecompN' : fnN'.params = u.params.toList.map (fun b => FirTalos.abiKind b.2) ∧
          fnN'.locals = u.locals.toList.map (fun b => FirTalos.abiKind b.2) ∧
          fnN'.results = u.results.toList.map FirTalos.abiKind ∧
          fnN'.body = core ++ FirTalos.functionTerminal sm' u := by
        unfold FirTalos.function at hAdaptN'
        rw [hCoreU'] at hAdaptN'
        simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdaptN'
        subst fnN'; exact ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨fnN', fnN, core, hAtN', hAtN,
        hDecompN'.1.trans hDecompN.1.symm,
        hDecompN'.2.1.trans hDecompN.2.1.symm,
        hDecompN'.2.2.1.trans hDecompN.2.2.1.symm,
        callsIn_of_adapted hMapS (mulClosureHelpers_callees g u hu) hCoreU,
        neverFalls_of_adapted (mulClosureHelpers_symNeverFalls g u hu) hCoreU, ?_, ?_⟩
      · rcases functionTerminal_eq_nil_or_unreachable sm' u with hT | hT
        · exact .inl (by rw [hDecompN'.2.2.2, hT, List.append_nil])
        · exact .inr (by rw [hDecompN'.2.2.2, hT])
      · rcases functionTerminal_eq_nil_or_unreachable sm actual with hT | hT
        · exact .inl (by rw [hDecompN.2.2.2, hT, List.append_nil])
        · exact .inr (by rw [hDecompN.2.2.2, hT]) }
  refine ⟨sm', n', H, hMulIdxEq, fun _ => rfl, fun fuel st args => ?_, fun fuel st args vs st' hR => ?_⟩
  · simp only [H, hMulIdxEq]
    exact (exec_and_run_agree_of_closedSet hAgree fuel).2.2 mulIdx st args
      ⟨ResidentNatArithmetic.mulFunction, by simp [mulClosureHelpers], hMulCall⟩
  · simp only [H, hMulIdxEq] at hR
    exact (closedSet_storeShape hAgree fuel).2.2 mulIdx st args
      ⟨ResidentNatArithmetic.mulFunction, by simp [mulClosureHelpers], hMulCall⟩ vs st' hR

end VirtualExtension

/-! ## Section 4: `Allocating` Bridge (`mul_allocating_refines`)

Connects `JointTable.Allocating` + `MulFullInstalled sm' n' g` + `hRunAgree` to our
4 `LinkerNatMulDiv.mulFunction_runs_*` theorems (`immediate`, `storeView_reuse`,
`storeView_bump`, `storeView_oom`) across all canonical inputs `(lw, x), (rw, y)`. -/

section AllocatingBridge

private theorem natWordRel_of_naturalRep {t : MemoryState} {u : UInt32} {x : Nat}
    (hRep : NaturalRep t (Word32.ofUInt32 u) x) :
    NatWordRel t u x := by
  have hWordEq : UInt32.ofNat (Word32.ofUInt32 u).value = u := by
    apply UInt32.toNat_inj.mp; simp [Word32.ofUInt32]
  cases hRep with
  | immediate hFits hW =>
    rw [← hWordEq, hW]; exact .immediate x hFits
  | heap hdr hAdm =>
    rw [← hWordEq]; exact .heap (Word32.ofUInt32 u) x hdr hAdm

private theorem own_and_disjoint_of_liveNaturalBlock {start : Nat} {s t : MemoryState}
    {u : UInt32} {x : Nat} {blk : ReleasedBlock} {rest : ReleasedBlockIndex} {bytes : Nat}
    (hMir : Mirrors start s t)
    (hBlk : LiveNaturalBlock s (Word32.ofUInt32 u) x)
    (hAbove : maxImmediatePayload < x → start ≤ (Word32.ofUInt32 u).value)
    (hTake : ReleasedBlockIndex.takeExact s.released bytes = some (blk, rest)) :
    (maxImmediatePayload < x →
      ∀ p, u.toNat + headerBytes ≤ p →
        p < u.toNat + headerBytes + naturalLimbBytes * (naturalLimbs x).length →
        Own start s.released p) ∧
    OperandDisjoint u x blk.address.value bytes := by
  have hBlkMem : blk ∈ s.released := by
    have hP := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
    exact hP.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨_, _, _, _, _, hBlkBytes⟩ := takeExact_split hTake
  have hNoOverlap : maxImmediatePayload < x →
      ∀ r ∈ s.released,
        r.address.value + r.bytes ≤ u.toNat ∨
        u.toNat + (headerBytes + naturalLimbBytes * (naturalLimbs x).length) ≤ r.address.value := by
    intro hBig r hr
    rcases hBlk with ⟨hF, _⟩ | ⟨_, _, hDisj⟩
    · omega
    · rcases hDisj r hr with hA | hB
      · right
        have hA' : u.toNat + headerBytes + naturalLimbBytes * (naturalLimbs x).length ≤ r.address.value := by
          simpa [Word32.ofUInt32] using hA
        omega
      · left; simpa [Word32.ofUInt32] using hB
  refine ⟨fun hBig p hLo hHi => ?_, fun hBig => ?_⟩
  · have hSt : start ≤ u.toNat := by simpa [Word32.ofUInt32] using hAbove hBig
    refine ⟨by omega, fun r hr => ?_⟩
    rcases hNoOverlap hBig r hr with hL | hR
    · have := hMir.least r hr; right; omega
    · left; omega
  · rcases hNoOverlap hBig blk hBlkMem with hL | hR
    · exact .inr (by rw [← hBlkBytes]; omega)
    · exact .inl (by omega)

private inductive MulOutcome {V : Type} (n : Wasm.Module) (R : Store Host → Store Unit → Prop)
    (view : Store Unit → V) (full : Store Unit → Prop) (g : Nat)
    (a : Store Host) (b : Store Unit) (res : Nat) (mulIdx : Nat)
    (uL uR : UInt32) (tail : List Wasm.Value) : Prop
  | immediate (hFits : res ≤ maxImmediatePayload)
      (hRun : Wasm.TerminatesWith {} n mulIdx b (.i32 uR :: .i32 uL :: tail)
        (fun st' vs => st' = b ∧
          vs = .i32 (UInt32.ofNat (Word32.encodeImmediate res hFits).value) :: tail))
  | allocated (hLarge : maxImmediatePayload < res) (s' : MemoryState)
      (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit)
      (hHost : allocateIn (allocateNatural · res) a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', rest, addr))
      (hRel : R (setHeap (clearFailure a) s' rest) b')
      (hRun : Wasm.TerminatesWith {} n mulIdx b (.i32 uR :: .i32 uL :: tail)
        (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat addr.value) :: tail))
  | oom (hLarge : maxImmediatePayload < res)
      (hNoRoom :
        536870908 ≤ (naturalLimbs res).length ∨
        (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
            (align8 (headerBytes + naturalLimbBytes * (naturalLimbs res).length)) = none ∧
          (UInt32.size ≤ a.host.runtime.heap.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs res).length) ∨
            (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs res).length)) ∧
              b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs res).length))))))
      (hFull : full (setFrontierStore b g ResidentAllocator.oomFrontierMark))
      (hView : view (setFrontierStore b g ResidentAllocator.oomFrontierMark) = view b)
      (hTrap : ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n mulIdx b (.i32 uR :: .i32 uL :: tail) {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable")

private theorem terminatesWith_transfer {n n' : Wasm.Module} {i i' : Nat}
    {b : Store Unit} {args : List Wasm.Value} {P : Store Unit → List Wasm.Value → Prop}
    (hAgree : ∀ fuel, Wasm.run fuel n' i' b args {} = Wasm.run fuel n i b args {})
    (hTW : Wasm.TerminatesWith {} n' i' b args P) :
    Wasm.TerminatesWith {} n i b args P := by
  obtain ⟨N, hN⟩ := hTW
  refine ⟨N, fun fuel hFuel => ?_⟩
  obtain ⟨vs, st', hRun, hP⟩ := hN fuel hFuel
  exact ⟨vs, st', by rw [← hAgree fuel]; exact hRun, hP⟩

/-- Complete arbitrary-precision `Allocating` refinement of `ResidentNatArithmetic.mulFunction`
transferred back from the virtual extension `(sm', n')` to `(art.linked, translated art.linked rows)`! -/
private theorem mul_allocating_refines {V : Type} {sm' : FwModule} {n n' : Wasm.Module}
    {start g mulIdx : Nat} {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {a : Store Host} {b : Store Unit} {tMem : MemoryState}
    {uL uR : UInt32} {x y : Nat} {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (H : MulFullInstalled sm' n' g)
    (hCapEq : ∀ st : Store Unit, st.memoryCap n' 0 = st.memoryCap n 0)
    (hRunAgree : ∀ fuel,
      Wasm.run fuel n' H.mulIdx b (.i32 uR :: .i32 uL :: tail) {} =
      Wasm.run fuel n mulIdx b (.i32 uR :: .i32 uL :: tail) {})
    (hRunShape : ∀ fuel vs st',
      Wasm.run fuel n' H.mulIdx b (.i32 uR :: .i32 uL :: tail) {} = .Success vs st' →
      StoreShapeEq b st')
    (rel : R a b)
    (hMemRel : ResidentMemoryRel tMem b.mem)
    (hMir : Mirrors start a.host.runtime.heap tMem)
    (hRepL : NaturalRep tMem (Word32.ofUInt32 uL) x)
    (hRepR : NaturalRep tMem (Word32.ofUInt32 uR) y)
    (hBlkL : LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uL) x)
    (hBlkR : LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uR) y)
    (hAboveL : maxImmediatePayload < x → start ≤ (Word32.ofUInt32 uL).value)
    (hAboveR : maxImmediatePayload < y → start ≤ (Word32.ofUInt32 uR).value) :
    MulOutcome n R view full g a b (x * y) mulIdx uL uR tail := by
  have sv := alloc.store rel
  have hStartBase := alloc.startBase
  have hStartLe := alloc.startLe rel
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor := Nat.le_trans hStartBase hStartLe
  have hAboveBlk := alloc.releasedAbove rel
  have hSF := alloc.frontier rel
  have hSPage := alloc.pageAlign rel
  have hZero := alloc.zeroTail rel
  have hCapN := alloc.cap rel
  have hCapN' : b.mem.pages ≤ b.memoryCap n' 0 := by rw [hCapEq b]; exact hCapN
  have hMemFit : tMem.memory.size ≤ UInt32.size := hMemRel.size_le
  have hPages : 0 < b.mem.pages := by
    have hCurIn := hMir.frontier.cursorInBounds
    rw [hMir.cursor, hMemRel.size_eq] at hCurIn
    have hHB : 0 < heapBase := by decide
    have hPg : 0 < wasmPageBytes := by decide
    by_contra hZ
    have hEq0 : b.mem.pages = 0 := by omega
    rw [hEq0, Nat.zero_mul] at hCurIn; omega
  have lRel : NatWordRel tMem uL x := natWordRel_of_naturalRep hRepL
  have rRel : NatWordRel tMem uR y := natWordRel_of_naturalRep hRepR
  by_cases hFits : x * y ≤ maxImmediatePayload
  · have hRun' := mulFunction_runs_immediate H hMemRel hMemFit lRel rRel hFits hPages (tail := tail)
    have hEncEq : encNat (x * y) = UInt32.ofNat (Word32.encodeImmediate (x * y) hFits).value :=
      encNat_eq_encodeImmediate hFits
    rw [hEncEq] at hRun'
    exact .immediate hFits (terminatesWith_transfer hRunAgree hRun')
  · have hLarge : maxImmediatePayload < x * y := Nat.lt_of_not_le hFits
    set bytes := headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length
    have hAlignBytes : align8 bytes = bytes := by
      simp only [bytes, align8, headerBytes, naturalLimbBytes]; omega
    by_cases hCountGe : 536870908 ≤ (naturalLimbs (x * y)).length
    · obtain ⟨hFull, hViewOom⟩ := alloc.oom rel
      obtain ⟨N, hTrap'⟩ := mulFunction_runs_storeView_oom H sv hBase hMemRel hMemFit lRel rRel hLarge
        (.inl hCountGe) (tail := tail)
      exact .oom hLarge (.inl hCountGe) hFull hViewOom
        ⟨N, fun fuel hF => by rw [← hRunAgree fuel]; exact hTrap' fuel hF⟩
    · cases hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes with
      | some res =>
        obtain ⟨blk, rest⟩ := res
        obtain ⟨hOwnL, hDisjL⟩ := own_and_disjoint_of_liveNaturalBlock hMir hBlkL hAboveL hTake
        obtain ⟨hOwnR, hDisjR⟩ := own_and_disjoint_of_liveNaturalBlock hMir hBlkR hAboveR hTake
        obtain ⟨s', b', hAllocIn, hSv', hF', hPg', hCur', hRelAb', hZero', hPagesEq, hCapEq', hGlobEq, hLow', hRun'⟩ :=
          mulFunction_runs_storeView_reuse H sv hStartBase hBase hAboveBlk hSF hSPage hZero hPages
            hMemRel hMir hMemFit lRel rRel hLarge hOwnL hOwnR hDisjL hDisjR hTake (tail := tail)
        have hShapeB' : StoreShapeEq b b' := by
          obtain ⟨N, hN⟩ := hRun'
          obtain ⟨vs, st', hR, rfl, _⟩ := hN N (Nat.le_refl _)
          exact hRunShape N vs st' hR
        have hCapB' : b'.mem.pages ≤ b'.memoryCap n 0 := by
          rw [hPagesEq, ← hCapEq b', hCapEq', hCapEq b]; exact hCapN
        have hRel' : R (setHeap (clearFailure a) s' rest) b' :=
          alloc.keep rel hSv' (by rw [hCur']; exact hStartLe) hRelAb'
            ⟨hF'.cursorAligned, hF'.cursorInBounds, hF'.unusedZero⟩ hPg' hZero'
            hCapB' hShapeB'.1 hShapeB'.2 (by intro j _; rw [hGlobEq]) hLow'
        exact .allocated hLarge s' rest blk.address b' hAllocIn hRel'
          (terminatesWith_transfer hRunAgree hRun')
      | none =>
        by_cases hEndFit : a.host.runtime.heap.heapCursor + bytes < UInt32.size
        · by_cases hRoom : pagesFor (a.host.runtime.heap.heapCursor + bytes) ≤ b.memoryCap n 0
          · have hRoom' : pagesFor (a.host.runtime.heap.heapCursor + bytes) ≤ b.memoryCap n' 0 := by
              rw [hCapEq b]; exact hRoom
            obtain ⟨s', b', hAllocIn, hSv', hF', hPg', hCur', hZero', hCap', hGlob', hLow', hRun'⟩ :=
              mulFunction_runs_storeView_bump H sv hStartBase hStartLe hSF hSPage hZero hPages
                hCapN' hMemRel hMir hMemFit lRel rRel hLarge hTake hEndFit hRoom' (tail := tail)
            have hShapeB' : StoreShapeEq b b' := by
              obtain ⟨N, hN⟩ := hRun'
              obtain ⟨vs, st', hR, rfl, _⟩ := hN N (Nat.le_refl _)
              exact hRunShape N vs st' hR
            have hCapB' : b'.mem.pages ≤ b'.memoryCap n 0 := by
              rw [← hCapEq b']; exact hCap'
            have hRel' : R (setHeap (clearFailure a) s' a.host.runtime.heap.released) b' :=
              alloc.keep rel hSv' (by rw [hCur']; omega) hAboveBlk
                ⟨hF'.cursorAligned, hF'.cursorInBounds, hF'.unusedZero⟩ hPg' hZero'
                hCapB' hShapeB'.1 hShapeB'.2 hGlob' hLow'
            exact .allocated hLarge s' a.host.runtime.heap.released
              ⟨a.host.runtime.heap.heapCursor, by have : wordModulus = UInt32.size := rfl; omega⟩
              b' hAllocIn hRel' (terminatesWith_transfer hRunAgree hRun')
          · have hCapLt : b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + bytes) :=
              Nat.lt_of_not_le hRoom
            have hPgLt : b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + bytes) :=
              Nat.lt_of_le_of_lt hCapN hCapLt
            have hOom' : b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + bytes) ∧
                b.memoryCap n' 0 < pagesFor (a.host.runtime.heap.heapCursor + bytes) :=
              ⟨hPgLt, by rw [hCapEq b]; exact hCapLt⟩
            obtain ⟨hFull, hViewOom⟩ := alloc.oom rel
            obtain ⟨N, hTrap'⟩ := mulFunction_runs_storeView_oom H sv hBase hMemRel hMemFit lRel rRel hLarge
              (.inr ⟨hTake, .inr hOom'⟩) (tail := tail)
            exact .oom hLarge (.inr ⟨by change ReleasedBlockIndex.takeExact _ (align8 bytes) = none; rw [hAlignBytes]; exact hTake,
              .inr ⟨by change b.mem.pages < pagesFor (_ + align8 bytes); rw [hAlignBytes]; exact hPgLt,
                by change b.memoryCap n 0 < pagesFor (_ + align8 bytes); rw [hAlignBytes]; exact hCapLt⟩⟩)
              hFull hViewOom ⟨N, fun fuel hF => by rw [← hRunAgree fuel]; exact hTrap' fuel hF⟩
        · have hOver : UInt32.size ≤ a.host.runtime.heap.heapCursor + bytes := Nat.le_of_not_lt hEndFit
          obtain ⟨hFull, hViewOom⟩ := alloc.oom rel
          obtain ⟨N, hTrap'⟩ := mulFunction_runs_storeView_oom H sv hBase hMemRel hMemFit lRel rRel hLarge
            (.inr ⟨hTake, .inl hOver⟩) (tail := tail)
          exact .oom hLarge (.inr ⟨by change ReleasedBlockIndex.takeExact _ (align8 bytes) = none; rw [hAlignBytes]; exact hTake,
            .inl (by change UInt32.size ≤ _ + align8 bytes; rw [hAlignBytes]; exact hOver)⟩)
            hFull hViewOom ⟨N, fun fuel hF => by rw [← hRunAgree fuel]; exact hTrap' fuel hF⟩

end AllocatingBridge

/-! ## Section 5: Inline Call-Site Decode, `operation_mul_inline`, and `NatMul.entry` -/

section Entry

private def mulCallSiteProgram (mulIdx leftIdx rightIdx prodIdx resIdx : Nat) : Wasm.Program :=
  [ .localSet rightIdx,
    .localSet leftIdx,
    .localGet leftIdx, .const 1, .and,
    .localGet rightIdx, .const 1, .and,
    .and,
    .iff 0 0
      [ .localGet leftIdx, .const 1, .shrU, .extendUI32,
        .localGet rightIdx, .const 1, .shrU, .extendUI32,
        .mulI64, .localSet prodIdx,
        .localGet prodIdx, .constI64 2147483648, .ltUI64,
        .iff 0 0
          [ .localGet prodIdx, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64, .localSet resIdx ]
          [ .localGet leftIdx, .localGet rightIdx, .call mulIdx, .localSet resIdx ] ]
      [ .localGet leftIdx, .localGet rightIdx, .call mulIdx, .localSet resIdx ],
    .localGet resIdx ]

private theorem instructions_mulCallSite_decode {out : FwModule}
    {g : FwFunction} {L : FirTalos.LabelContext} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L mulCallSiteRewrite.body = .ok q) :
    ∃ leftIdx rightIdx prodIdx resIdx mulIdx,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineLeftLocal = some leftIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineRightLocal = some rightIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineProductLocal = some prodIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) mulInlineResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration ResidentNatArithmetic.mulFunction.name) = some mulIdx ∧
      leftIdx ≠ rightIdx ∧ prodIdx ≠ leftIdx ∧ prodIdx ≠ rightIdx ∧
      q = mulCallSiteProgram mulIdx leftIdx rightIdx prodIdx resIdx := by
  unfold mulCallSiteRewrite binaryPrefix binaryImmediateTest binaryFallback
    ResidentBigNumeric.immediateNaturalPayload at hCode
  simp only [List.cons_append, List.nil_append] at hCode
  obtain ⟨j1, q1, h1, hCode1, rfl⟩ := Linker.instructions_cons hCode
  obtain ⟨j2, q2, h2, hCode2, rfl⟩ := Linker.instructions_cons hCode1
  obtain ⟨j3, q3, h3, hCode3, rfl⟩ := Linker.instructions_cons hCode2
  obtain ⟨j4, q4, h4, hCode4, rfl⟩ := Linker.instructions_cons hCode3
  obtain ⟨j5, q5, h5, hCode5, rfl⟩ := Linker.instructions_cons hCode4
  obtain ⟨j6, q6, h6, hCode6, rfl⟩ := Linker.instructions_cons hCode5
  obtain ⟨j7, q7, h7, hCode7, rfl⟩ := Linker.instructions_cons hCode6
  obtain ⟨j8, q8, h8, hCode8, rfl⟩ := Linker.instructions_cons hCode7
  obtain ⟨j9, q9, h9, hCode9, rfl⟩ := Linker.instructions_cons hCode8
  obtain ⟨jIf, q10, hIf, hCode10, rfl⟩ := Linker.instructions_cons hCode9
  obtain ⟨jLast, q11, hLast, hNil, rfl⟩ := Linker.instructions_cons hCode10
  rw [FirTalos.instructions] at hNil; cases hNil
  rw [FirTalos.instruction] at h1; dsimp only at h1
  cases hR : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineRightLocal with
  | none => rw [hR] at h1; cases h1
  | some rightIdx =>
  rw [hR] at h1; cases h1
  rw [FirTalos.instruction] at h2; dsimp only at h2
  cases hL : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineLeftLocal with
  | none => rw [hL] at h2; cases h2
  | some leftIdx =>
  rw [hL] at h2; cases h2
  rw [FirTalos.instruction] at h3; dsimp only at h3; rw [hL] at h3; cases h3
  rw [FirTalos.instruction] at h4; cases h4
  rw [FirTalos.instruction] at h5; cases h5
  rw [FirTalos.instruction] at h6; dsimp only at h6; rw [hR] at h6; cases h6
  rw [FirTalos.instruction] at h7; cases h7
  rw [FirTalos.instruction] at h8; cases h8
  rw [FirTalos.instruction] at h9; cases h9
  change FirTalos.instruction out g L (.localGet mulInlineResultLocal) = .ok jLast at hLast
  rw [FirTalos.instruction] at hLast; dsimp only at hLast
  cases hRes : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) mulInlineResultLocal with
  | none => rw [hRes] at hLast; cases hLast
  | some resIdx =>
  rw [hRes] at hLast; cases hLast
  rw [FirTalos.instruction] at hIf
  obtain ⟨thenP, hThen, hIf⟩ := Linker.bind_ok hIf
  obtain ⟨elseP, hElse, hIf⟩ := Linker.bind_ok hIf
  cases hIf
  -- Unpack outer ELSE branch (`binaryFallback`) first to get `mulIdx`:
  obtain ⟨e1, eq1, he1, hE1, rfl⟩ := Linker.instructions_cons hElse
  obtain ⟨e2, eq2, he2, hE2, rfl⟩ := Linker.instructions_cons hE1
  obtain ⟨e3, eq3, he3, hE3, rfl⟩ := Linker.instructions_cons hE2
  obtain ⟨e4, eq4, he4, hENil, rfl⟩ := Linker.instructions_cons hE3
  rw [FirTalos.instructions] at hENil; cases hENil
  rw [FirTalos.instruction] at he1; dsimp only at he1; rw [hL] at he1; cases he1
  rw [FirTalos.instruction] at he2; dsimp only at he2; rw [hR] at he2; cases he2
  change FirTalos.instruction out g (none :: L) (.call (.declaration ResidentNatArithmetic.mulFunction.name)) = .ok e3 at he3
  rw [FirTalos.instruction] at he3
  cases hCall : FirTalos.callIndex? out (.declaration ResidentNatArithmetic.mulFunction.name) with
  | none => rw [hCall] at he3; cases he3
  | some mulIdx =>
  rw [hCall] at he3; cases he3
  change FirTalos.instruction out g (none :: L) (.localSet mulInlineResultLocal) = .ok e4 at he4
  rw [FirTalos.instruction] at he4; dsimp only at he4; rw [hRes] at he4; cases he4
  -- Unpack outer THEN branch:
  obtain ⟨t1, tq1, ht1, hT1, rfl⟩ := Linker.instructions_cons hThen
  obtain ⟨t2, tq2, ht2, hT2, rfl⟩ := Linker.instructions_cons hT1
  obtain ⟨t3, tq3, ht3, hT3, rfl⟩ := Linker.instructions_cons hT2
  obtain ⟨t4, tq4, ht4, hT4, rfl⟩ := Linker.instructions_cons hT3
  obtain ⟨t5, tq5, ht5, hT5, rfl⟩ := Linker.instructions_cons hT4
  obtain ⟨t6, tq6, ht6, hT6, rfl⟩ := Linker.instructions_cons hT5
  obtain ⟨t7, tq7, ht7, hT7, rfl⟩ := Linker.instructions_cons hT6
  obtain ⟨t8, tq8, ht8, hT8, rfl⟩ := Linker.instructions_cons hT7
  obtain ⟨t9, tq9, ht9, hT9, rfl⟩ := Linker.instructions_cons hT8
  obtain ⟨t10, tq10, ht10, hT10, rfl⟩ := Linker.instructions_cons hT9
  obtain ⟨t11, tq11, ht11, hT11, rfl⟩ := Linker.instructions_cons hT10
  obtain ⟨t12, tq12, ht12, hT12, rfl⟩ := Linker.instructions_cons hT11
  obtain ⟨t13, tq13, ht13, hT13, rfl⟩ := Linker.instructions_cons hT12
  obtain ⟨tIf, tq14, htIf, hTNil, rfl⟩ := Linker.instructions_cons hT13
  rw [FirTalos.instructions] at hTNil; cases hTNil
  rw [FirTalos.instruction] at ht1; dsimp only at ht1; rw [hL] at ht1; cases ht1
  rw [FirTalos.instruction] at ht2; cases ht2
  rw [FirTalos.instruction] at ht3; cases ht3
  rw [FirTalos.instruction] at ht4; cases ht4
  rw [FirTalos.instruction] at ht5; dsimp only at ht5; rw [hR] at ht5; cases ht5
  rw [FirTalos.instruction] at ht6; cases ht6
  rw [FirTalos.instruction] at ht7; cases ht7
  rw [FirTalos.instruction] at ht8; cases ht8
  rw [FirTalos.instruction] at ht9; cases ht9
  rw [FirTalos.instruction] at ht10; dsimp only at ht10
  cases hP : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineProductLocal with
  | none => rw [hP] at ht10; cases ht10
  | some prodIdx =>
  rw [hP] at ht10; cases ht10
  rw [FirTalos.instruction] at ht11; dsimp only at ht11; rw [hP] at ht11; cases ht11
  rw [FirTalos.instruction] at ht12; cases ht12
  rw [FirTalos.instruction] at ht13; cases ht13
  rw [FirTalos.instruction] at htIf
  obtain ⟨inThen, hInT, htIf⟩ := Linker.bind_ok htIf
  obtain ⟨inElse, hInE, htIf⟩ := Linker.bind_ok htIf
  cases htIf
  obtain ⟨it1, itq1, hit1, hIT1, rfl⟩ := Linker.instructions_cons hInT
  obtain ⟨it2, itq2, hit2, hIT2, rfl⟩ := Linker.instructions_cons hIT1
  obtain ⟨it3, itq3, hit3, hIT3, rfl⟩ := Linker.instructions_cons hIT2
  obtain ⟨it4, itq4, hit4, hIT4, rfl⟩ := Linker.instructions_cons hIT3
  obtain ⟨it5, itq5, hit5, hIT5, rfl⟩ := Linker.instructions_cons hIT4
  obtain ⟨it6, itq6, hit6, hIT6, rfl⟩ := Linker.instructions_cons hIT5
  obtain ⟨it7, itq7, hit7, hITNil, rfl⟩ := Linker.instructions_cons hIT6
  rw [FirTalos.instructions] at hITNil; cases hITNil
  rw [FirTalos.instruction] at hit1; dsimp only at hit1; rw [hP] at hit1; cases hit1
  rw [FirTalos.instruction] at hit2; cases hit2
  rw [FirTalos.instruction] at hit3; cases hit3
  rw [FirTalos.instruction] at hit4; cases hit4
  rw [FirTalos.instruction] at hit5; cases hit5
  rw [FirTalos.instruction] at hit6; cases hit6
  change FirTalos.instruction out g (none :: none :: L) (.localSet mulInlineResultLocal) = .ok it7 at hit7
  rw [FirTalos.instruction] at hit7; dsimp only at hit7; rw [hRes] at hit7; cases hit7
  obtain ⟨ie1, ieq1, hie1, hIE1, rfl⟩ := Linker.instructions_cons hInE
  obtain ⟨ie2, ieq2, hie2, hIE2, rfl⟩ := Linker.instructions_cons hIE1
  obtain ⟨ie3, ieq3, hie3, hIE3, rfl⟩ := Linker.instructions_cons hIE2
  obtain ⟨ie4, ieq4, hie4, hIENil, rfl⟩ := Linker.instructions_cons hIE3
  rw [FirTalos.instructions] at hIENil; cases hIENil
  rw [FirTalos.instruction] at hie1; dsimp only at hie1; rw [hL] at hie1; cases hie1
  rw [FirTalos.instruction] at hie2; dsimp only at hie2; rw [hR] at hie2; cases hie2
  change FirTalos.instruction out g (none :: none :: L) (.call (.declaration ResidentNatArithmetic.mulFunction.name)) = .ok ie3 at hie3
  rw [FirTalos.instruction] at hie3; rw [hCall] at hie3; cases hie3
  change FirTalos.instruction out g (none :: none :: L) (.localSet mulInlineResultLocal) = .ok ie4 at hie4
  rw [FirTalos.instruction] at hie4; dsimp only at hie4; rw [hRes] at hie4; cases hie4
  exact ⟨leftIdx, rightIdx, prodIdx, resIdx, mulIdx, rfl, rfl, rfl, rfl, rfl,
    findFVar_inj_of_ne _ (by intro h; injection h with h; exact absurd h (by decide)) hL hR,
    findFVar_inj_of_ne _ (by intro h; injection h with h; exact absurd h (by decide)) hP hL,
    findFVar_inj_of_ne _ (by intro h; injection h with h; exact absurd h (by decide)) hP hR, rfl⟩

private theorem mul_boxImmediate_u64_eq {v : Nat} (hv : v ≤ maxImmediatePayload) :
    UInt32.ofNat (((UInt64.ofNat v <<< (1 : UInt64)) ||| (1 : UInt64)).toNat % 2 ^ 32) =
      UInt32.ofNat (Word32.encodeImmediate v hv).value := by
  have hMax : maxImmediatePayload = 2147483647 := rfl
  have hU32 : UInt32.size = 2 ^ 32 := rfl
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat_of_lt' (by omega : _ < UInt32.size),
    UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_ofNat_of_lt' (by rw [hU64]; omega : v < UInt64.size),
    show (1 : UInt64).toNat % 64 = 1 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : v * 2 ^ 1 < 2 ^ 64)]
  have hOr : (v * 2 ^ 1 ||| 1) = v * 2 + 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      have h1 : (v * 2 ^ 1).testBit (i + 1) = v.testBit i := by
        rw [Nat.testBit_mul_two_pow]; simp
      have h2 : (v * 2 + 1).testBit (i + 1) = v.testBit i := by
        have hEq : v * 2 + 1 = 2 ^ 1 * v + 1 := by omega
        rw [hEq, Nat.testBit_two_pow_mul_add v (by decide : 1 < 2 ^ 1) (i + 1)]; simp
      have h3 : (1 : Nat).testBit (i + 1) = false := Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ (i + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
      rw [h1, h2, h3, Bool.or_false]
  rw [hOr, Nat.mod_eq_of_lt (by omega : v * 2 + 1 < 2 ^ 32),
    UInt32.toNat_ofNat_of_lt' (Word32.encodeImmediate v hv).isLt]
  rfl

private theorem operation_mul_inline {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l mulIdx leftIdx rightIdx prodIdx resIdx : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {sm' : FwModule} {n' : Wasm.Module}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Nat.mul)
    (hTwo : TwoObjects mod ``Nat.mul)
    (H : MulFullInstalled sm' n' g)
    (hCapEq : ∀ b : Store Unit, b.memoryCap n' 0 = b.memoryCap (translated art.linked rows) 0)
    (hRunAgree : ∀ fuel (st : Store Unit) args,
      Wasm.run fuel n' H.mulIdx st args {} =
      Wasm.run fuel (translated art.linked rows) mulIdx st args {})
    (hRunShape : ∀ fuel (st : Store Unit) args vs st',
      Wasm.run fuel n' H.mulIdx st args {} = .Success vs st' → StoreShapeEq st st')
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends)
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hProdLo : z.own ≤ prodIdx) (hProdHi : prodIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hNeLR : leftIdx ≠ rightIdx) (hNePL : prodIdx ≠ leftIdx) (hNePR : prodIdx ≠ rightIdx) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l
      (mulCallSiteProgram mulIdx leftIdx rightIdx prodIdx resIdx) := by
  set n := translated art.linked rows
  set start := linkedReportFinish art.linked
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have emitted : FirTalos.ExecSteps.Emitted n := translated_emitted site.bytes
  obtain ⟨op, hHostAt, hOpName, hNotPanic, hParams, hParamsLen, hResultsLen⟩ :=
    natPair_external_host site hOrig hAt hKey hTwo
  obtain ⟨hf', hAt', hReturns, hTraps⟩ := mode.row hHostAt
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp; simp [Word32.ofUInt32]
  have hMul64Eq : ∀ {x y : Nat}, x ≤ maxImmediatePayload → y ≤ maxImmediatePayload →
      UInt64.ofNat (UInt32.ofNat x).toNat * UInt64.ofNat (UInt32.ofNat y).toNat = UInt64.ofNat (x * y) := by
    intro x y hx hy
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have h32 : UInt32.size = 2 ^ 32 := rfl
    have h64 : UInt64.size = 2 ^ 64 := rfl
    have hProd : x * y ≤ 2147483647 * 2147483647 := Nat.mul_le_mul (by omega) (by omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega),
      UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hProdLtIff : ∀ {x y : Nat}, x ≤ maxImmediatePayload → y ≤ maxImmediatePayload →
      (UInt64.ofNat (x * y) < (2147483648 : UInt64) ↔ x * y ≤ maxImmediatePayload) := by
    intro x y hx hy
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have h64 : UInt64.size = 2 ^ 64 := rfl
    have hProd : x * y ≤ 2147483647 * 2147483647 := Nat.mul_le_mul (by omega) (by omega)
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (by omega)]
    change x * y < 2147483648 ↔ x * y ≤ 2147483647; omega
  refine ⟨?_, ?_⟩
  · -- `returns`
    intro a a' b s s' t fuel rel more run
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
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, hBlkR, hAboveL, hAboveR, hSilent, hOutcome⟩ :=
          unpack_natMul_return site.program hOpName hTwo (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
        obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
        have hGetR : t2.get rightIdx = some (.i32 uR) := (hOtherL rightIdx hNeLR.symm).trans hGetR1
        have hSetL' := setWith_values (.i32 uL :: tail) hSetL
        have hPrefixWalk : ∀ {b' : Store Unit} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
            {target : StructuredWasmState Unit},
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                ([.iff 0 0
                  [ .localGet leftIdx, .const 1, .shrU, .extendUI32,
                    .localGet rightIdx, .const 1, .shrU, .extendUI32,
                    .mulI64, .localSet prodIdx,
                    .localGet prodIdx, .constI64 2147483648, .ltUI64,
                    .iff 0 0
                      [ .localGet prodIdx, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64, .localSet resIdx ]
                      [ .localGet leftIdx, .localGet rightIdx, .call mulIdx, .localSet resIdx ] ]
                  [ .localGet leftIdx, .localGet rightIdx, .call mulIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ target →
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running t (mulCallSiteProgram mulIdx leftIdx rightIdx prodIdx resIdx ++ rest), frames⟩ target := by
          intro b' rest frames target hRest
          unfold mulCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl hRest
        have hPrefixEx : ∀ {rest : Wasm.Program} {frames : List StructuredWasmFrame},
            Exhausts n view cut b
              ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                ([.iff 0 0
                  [ .localGet leftIdx, .const 1, .shrU, .extendUI32,
                    .localGet rightIdx, .const 1, .shrU, .extendUI32,
                    .mulI64, .localSet prodIdx,
                    .localGet prodIdx, .constI64 2147483648, .ltUI64,
                    .iff 0 0
                      [ .localGet prodIdx, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64, .localSet resIdx ]
                      [ .localGet leftIdx, .localGet rightIdx, .call mulIdx, .localSet resIdx ] ]
                  [ .localGet leftIdx, .localGet rightIdx, .call mulIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ →
            Exhausts n view cut b
              ⟨b, .running t (mulCallSiteProgram mulIdx leftIdx rightIdx prodIdx resIdx ++ rest), frames⟩ := by
          intro rest frames hRest
          unfold mulCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          exact exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) hRest
        by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
        · obtain ⟨hFitsX, hWX⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsY, hWY⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
          have hShrL : uL >>> (1 : UInt32) = UInt32.ofNat x := by
            rw [← hWordEq uL, hWX]; exact NaturalRep.immediate_shr1 hFitsX
          have hShrR : uR >>> (1 : UInt32) = UInt32.ofNat y := by
            rw [← hWordEq uR, hWY]; exact NaturalRep.immediate_shr1 hFitsY
          obtain ⟨tProd, hSetProd, hGetProd, hOtherProd, hMoreProd⟩ :=
            hMore2.setExtra (v := .i64 (UInt64.ofNat (x * y))) hProdLo hProdHi
          have hGetLP : tProd.get leftIdx = some (.i32 uL) := (hOtherProd leftIdx hNePL.symm).trans hGetL
          have hGetRP : tProd.get rightIdx = some (.i32 uR) := (hOtherProd rightIdx hNePR.symm).trans hGetR
          have hProdWalk : ∀ {b' : Store Unit} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
              {target : StructuredWasmState Unit},
              Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                (Quiet view (Binary.Endless.callDepth frames) b)
                ⟨b, .running { tProd with values := .i32 (if UInt64.ofNat (x * y) < 2147483648 then 1 else 0) :: tail }
                  [.iff 0 0
                    [ .localGet prodIdx, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64, .localSet resIdx ]
                    [ .localGet leftIdx, .localGet rightIdx, .call mulIdx, .localSet resIdx ]],
                  .label 0 tail (.localGet resIdx :: rest) :: frames⟩ target →
              Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                (Quiet view (Binary.Endless.callDepth frames) b)
                ⟨b, .running t (mulCallSiteProgram mulIdx leftIdx rightIdx prodIdx resIdx ++ rest), frames⟩ target := by
            intro b' rest frames target hRest
            refine hPrefixWalk ?_
            refine walk_before_step (.enterIffThen hBoth) rfl ?_
            simp only [List.drop_zero]
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := _ :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            rw [hMul64Eq hFitsX hFitsY]
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i64 (UInt64.ofNat (x * y)) :: tail) hSetProd])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := tail } : Wasm.Locals).get prodIdx = some (.i64 (UInt64.ofNat (x * y))) from hGetProd])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl hRest
          by_cases hFitsProd : x * y ≤ maxImmediatePayload
          · -- Fast path: inline 64-bit mul & box!
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · let resW := Word32.encodeImmediate (x * y) hFitsProd
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMoreProd.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x * y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [hResultsLen, hParamsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hProdWalk ?_
                rw [ite_eq_left ((hProdLtIff hFitsX hFitsY).mpr hFitsProd)]
                refine walk_before_step (.enterIffThen (by decide : (1 : UInt32) ≠ 0)) rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := tail } : Wasm.Locals).get prodIdx = some (.i64 (UInt64.ofNat (x * y))) from hGetProd])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                dsimp only
                rw [show (1 : UInt64) % 64 = 1 from rfl, mul_boxImmediate_u64_eq hFitsProd]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
            · omega
          · -- Both immediate, product overflows immediate → inner ELSE calls `mulIdx`!
            have hNotLt : ¬ UInt64.ofNat (x * y) < 2147483648 := fun h =>
              hFitsProd ((hProdLtIff hFitsX hFitsY).mp h)
            have hRef := mul_allocating_refines store.allocating H hCapEq
              (fun fl => hRunAgree fl b (.i32 uR :: .i32 uL :: tail))
              (fun fl vs st' hR => hRunShape fl b (.i32 uR :: .i32 uL :: tail) vs st' hR)
              rel hMemRel hMir hRepL hRepR hBlkL hBlkR hAboveL hAboveR
            cases hRef with
            | immediate hF _ => exact absurd hF hFitsProd
            | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
              rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
              · omega
              · cases hHostW.symm.trans hHost'
                obtain ⟨N, hRun⟩ := hRun
                obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
                rw [hBOut, hOut'] at hRan
                obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                  hMoreProd.setExtra (v := .i32 (UInt32.ofNat addrW.value)) hResLo hResHi
                refine .inl ⟨b', { tRes with values := .i32 (UInt32.ofNat addrW.value) :: tail },
                  store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
                · rw [hVs]
                  have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                      imp.results.length ++ s.values.drop imp.params.length =
                      .i32 (UInt32.ofNat addrW.value) :: tail := by
                    simp [hResultsLen, hParamsLen, tail]
                  rw [hTakeOut]; exact hMoreRes.withValues _
                · refine hProdWalk ?_
                  rw [ite_eq_right hNotLt]
                  refine walk_before_step .enterIffElse rfl ?_
                  simp only [List.drop_zero]
                  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetLP])) rfl ?_
                  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetRP])) rfl ?_
                  have hCW := walk_call (view := view) (s := { tProd with values := .i32 uR :: .i32 uL :: tail })
                    (rest := [.localSet resIdx])
                    (frames := .label 0 tail [] :: .label 0 tail (.localGet resIdx :: rest) :: frames)
                    hClosed emitted hRan
                  have hD : Binary.Endless.callDepth (.label 0 tail [] :: .label 0 tail (.localGet resIdx :: rest) :: frames) =
                      Binary.Endless.callDepth frames := rfl
                  rw [hD] at hCW
                  refine walk_trans_after hCW (.inr rfl) ?_
                  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat addrW.value) :: tail) hSetRes])) rfl ?_
                  refine walk_before_step .leaveLabel rfl ?_
                  refine walk_before_step .leaveLabel rfl ?_
                  simp only [List.take_zero, List.nil_append]
                  exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat addrW.value)) from hGetRes]))
            | oom hLarge hNoRoom _ hViewOom hTrap =>
              rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
              · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
                · omega
                · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
              · obtain ⟨N, hTrap⟩ := hTrap
                have hT := hTrap N (Nat.le_refl _)
                refine .inr fun rest frames => ?_
                refine hPrefixEx ?_
                refine exhausts_step (.enterIffThen hBoth) ?_
                simp only [List.drop_zero]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := _ :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                rw [hMul64Eq hFitsX hFitsY]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i64 (UInt64.ofNat (x * y)) :: tail) hSetProd])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := tail } : Wasm.Locals).get prodIdx = some (.i64 (UInt64.ofNat (x * y))) from hGetProd])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                rw [ite_eq_right hNotLt]
                refine exhausts_step .enterIffElse ?_
                simp only [List.drop_zero]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetLP])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetRP])) ?_
                exact exhausts_call_trap (s := { tProd with values := .i32 uR :: .i32 uL :: tail }) emitted hT hCut hViewOom
        · -- At least one heap operand → outer ELSE calls `mulIdx`!
          have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.not_not.mp hBoth
          have hRef := mul_allocating_refines store.allocating H hCapEq
            (fun fl => hRunAgree fl b (.i32 uR :: .i32 uL :: tail))
            (fun fl vs st' hR => hRunShape fl b (.i32 uR :: .i32 uL :: tail) vs st' hR)
            rel hMemRel hMir hRepL hRepR hBlkL hBlkR hAboveL hAboveR
          have hWrapElse : ∀ {b' : Store Unit} {wOut : Word32} {tRes : Wasm.Locals},
              t2.set? resIdx (.i32 (UInt32.ofNat wOut.value)) = some tRes →
              tRes.get resIdx = some (.i32 (UInt32.ofNat wOut.value)) →
              ∀ rest frames,
                (∀ rest0 frames0,
                  Walk n (Quiet view (Binary.Endless.callDepth frames0) b')
                    (Quiet view (Binary.Endless.callDepth frames0) b)
                    ⟨b, .running { t2 with values := tail }
                      ([.localGet leftIdx, .localGet rightIdx, .call mulIdx, .localSet resIdx] ++ rest0), frames0⟩
                    ⟨b', .running { tRes with values := tail } rest0, frames0⟩) →
                Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running t (mulCallSiteProgram mulIdx leftIdx rightIdx prodIdx resIdx ++ rest), frames⟩
                  ⟨b', .running { tRes with values := .i32 (UInt32.ofNat wOut.value) :: tail } rest, frames⟩ := by
            intro b' wOut tRes _ hGetRes rest frames hCallW
            refine hPrefixWalk ?_
            rw [hZero]
            refine walk_before_step .enterIffElse rfl ?_
            simp only [List.drop_zero]
            have hBodyW := hCallW [] (.label 0 tail (.localGet resIdx :: rest) :: frames)
            simp only [List.append_nil] at hBodyW
            have hDepth : Binary.Endless.callDepth (.label 0 tail (.localGet resIdx :: rest) :: frames) =
                Binary.Endless.callDepth frames := rfl
            rw [hDepth] at hBodyW
            refine walk_trans_after hBodyW (.inr rfl) ?_
            refine walk_before_step .leaveLabel rfl ?_
            simp only [List.take_zero, List.nil_append]
            exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat wOut.value)) from hGetRes]))
          cases hRef with
          | immediate hFits hRun =>
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut'] at hRan
              let resW := Word32.encodeImmediate (x * y) hFits
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x * y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [hResultsLen, hParamsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapElse hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes]))
            · omega
          | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
            · omega
            · cases hHostW.symm.trans hHost'
              obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut'] at hRan
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat addrW.value)) hResLo hResHi
              refine .inl ⟨b', { tRes with values := .i32 (UInt32.ofNat addrW.value) :: tail },
                store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat addrW.value) :: tail := by
                  simp [hResultsLen, hParamsLen, tail]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapElse hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat addrW.value) :: tail) hSetRes]))
          | oom hLarge hNoRoom _ hViewOom hTrap =>
            rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
            · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
              · omega
              · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
            · obtain ⟨N, hTrap⟩ := hTrap
              have hT := hTrap N (Nat.le_refl _)
              refine .inr fun rest frames => ?_
              refine hPrefixEx ?_
              rw [hZero]
              refine exhausts_step .enterIffElse ?_
              simp only [List.drop_zero]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
              exact exhausts_call_trap (s := { t2 with values := .i32 uR :: .i32 uL :: tail }) emitted hT hCut hViewOom
  · -- `traps`
    intro a a' b s t fuel msg rel more run ended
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
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, hBlkR, hAboveL, hAboveR, hLarge, err, hAlErr⟩ :=
          unpack_natMul_trap site.program hOpName hTwo (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
            (store.exhausted a' ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := mul_allocating_refines store.allocating H hCapEq
          (fun fl => hRunAgree fl b (.i32 uR :: .i32 uL :: tail))
          (fun fl vs st' hR => hRunShape fl b (.i32 uR :: .i32 uL :: tail) vs st' hR)
          rel hMemRel hMir hRepL hRepR hBlkL hBlkR hAboveL hAboveR
        cases hRef with
        | immediate hFits _ => omega
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ _ hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)
          obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
          obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
          have hGetR : t2.get rightIdx = some (.i32 uR) := (hOtherL rightIdx hNeLR.symm).trans hGetR1
          have hSetL' := setWith_values (.i32 uL :: tail) hSetL
          intro rest frames
          unfold mulCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
          · obtain ⟨hFitsX, hWX⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
            obtain ⟨hFitsY, hWY⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
            have hShrL : uL >>> (1 : UInt32) = UInt32.ofNat x := by
              rw [← hWordEq uL, hWX]; exact NaturalRep.immediate_shr1 hFitsX
            have hShrR : uR >>> (1 : UInt32) = UInt32.ofNat y := by
              rw [← hWordEq uR, hWY]; exact NaturalRep.immediate_shr1 hFitsY
            have hNotLt : ¬ UInt64.ofNat (x * y) < 2147483648 := fun h => by
              have := (hProdLtIff hFitsX hFitsY).mp h; omega
            obtain ⟨tProd, hSetProd, hGetProd, hOtherProd, _⟩ :=
              hMore2.setExtra (v := .i64 (UInt64.ofNat (x * y))) hProdLo hProdHi
            have hGetLP : tProd.get leftIdx = some (.i32 uL) := (hOtherProd leftIdx hNePL.symm).trans hGetL
            have hGetRP : tProd.get rightIdx = some (.i32 uR) := (hOtherProd rightIdx hNePR.symm).trans hGetR
            refine exhausts_step (.enterIffThen hBoth) ?_
            simp only [List.drop_zero]
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
            rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := _ :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
            rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
            rw [hMul64Eq hFitsX hFitsY]
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i64 (UInt64.ofNat (x * y)) :: tail) hSetProd])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := tail } : Wasm.Locals).get prodIdx = some (.i64 (UInt64.ofNat (x * y))) from hGetProd])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
            rw [ite_eq_right hNotLt]
            refine exhausts_step .enterIffElse ?_
            simp only [List.drop_zero]
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetLP])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tProd with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetRP])) ?_
            exact exhausts_call_trap (s := { tProd with values := .i32 uR :: .i32 uL :: tail }) emitted hT hCut hViewOom
          · have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.not_not.mp hBoth
            rw [hZero]
            refine exhausts_step .enterIffElse ?_
            simp only [List.drop_zero]
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
            refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
            exact exhausts_call_trap (s := { t2 with values := .i32 uR :: .i32 uL :: tail }) emitted hT hCut hViewOom

/-- **Complete unconditional allocating `HelperEntry tablePrimitives tableHostIn` for
arbitrary-precision `Nat.mul`** (ZERO argument conditions, ZERO extra premises, covering both
observing and bounded `JointTable.Mode` runs across immediate, reuse, bump, and marked OOM). -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ Mul.Typed mod n
  owns t := t = .declaration ``Nat.mul
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make _ _ p fs := p = mulCallSiteRewrite.body ∧ fs = [ResidentNatArithmetic.mulFunction]
  scratch := mulScratch
  reserved := mulReserved
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; rintro ⟨_, h⟩; cases h
  ordinary := by
    rintro _ _ d attr ⟨_, eq, rfl, d', attr', found', ext', hNotPanic, _⟩ found ext
    cases eq; cases Option.some.inj (found.symm.trans found')
    cases (by injection ext.symm.trans ext' : attr = attr'); exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨_, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact natMul_free
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne, mulCallSiteRewrite, binaryPrefix,
      binaryImmediateTest, binaryFallback, ResidentBigNumeric.immediateNaturalPayload]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact Mul.served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact Mul.served.related p t }
  installed := mulInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.mul := by
      have eq' : targetOf art.source row = .declaration ``Nat.mul := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Nat.mul := eq
    rw [teq] at made clean
    obtain ⟨hBodyEq, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨f, gf, L, atF, memG, placed, calls, hIns⟩ :=
      target_of_external_slot site.compiled site.imports.base srcAt key hit
    rw [hBodyEq] at hIns
    have hStillBody : Linker.regl ρ mulCallSiteRewrite.body = mulCallSiteRewrite.body := by
      simp [mulCallSiteRewrite, binaryPrefix, binaryImmediateTest, binaryFallback,
        ResidentBigNumeric.immediateNaturalPayload, Linker.regl, Linker.reglOne]
    rw [hStillBody] at hIns
    obtain ⟨leftIdx, rightIdx, prodIdx, resIdx, mulIdx, hL, hR, hP, hRes, hCall, hNeLR, hNePL, hNePR, hShape⟩ :=
      instructions_mulCallSite_decode hIns
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes hCall
    obtain ⟨actual, there, move⟩ := moved ResidentNatArithmetic.mulFunction (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move natMul_still) hCall
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have hNotPan : ResidentPanicReport.isPanicImport row = false := by
      obtain ⟨dDecl, attr, found, ext, emitted⟩ :=
        sourceExternal_of_key site.program.accepted site.compiled (Array.mem_of_getElem? srcAt) key
      obtain ⟨d', attr', found', ext', hNP, _⟩ := hTwo
      cases found.symm.trans found'
      cases ext.symm.trans ext'
      have hName : dDecl.name = ``Nat.mul := by
        simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
      exact isPanicImport_false_of_externalImport ext emitted (hName ▸ hNP)
    have hImpSrc : HasNonPanicExtImport art.source ``Nat.mul :=
      Array.any_eq_true'.mpr ⟨row, Array.mem_of_getElem? srcAt, by
        simp [Fir.Wasm.Import.declaration?, key, hNotPan]⟩
    have hKeptMG : Kept art.linked.functions [ResidentNatArithmetic.mulGenericFunction] :=
      compiled_mulGeneric_ships site.compiled hImpSrc
    obtain ⟨sm', n', H, _, hCapEq, hRunAgree, hRunShape⟩ :=
      mulFullInstalled_ext_of_mem site.compiled site.bytes site.frontier hKeptMG
        mem same hCall adapt func
    obtain ⟨extra, hExtra⟩ := placed.locals
    have hLocLe : f.locals.size ≤ gf.locals.size := by
      have hLen := congrArg List.length hExtra
      simp only [Linker.slots, List.length_map, List.length_append, Array.length_toList] at hLen; omega
    have hPrefixEq : (gf.params.toList ++ gf.locals.toList).map (·.1) =
        (f.params.toList ++ f.locals.toList).map (·.1) ++ extra.map (·.1) := by
      have hMap := congrArg (List.map (·.1)) hExtra
      simp only [Linker.slots, List.map_append, List.map_map, Function.comp_def] at hMap
      rw [List.map_append, List.map_append, placed.params, hMap, List.append_assoc]
    have hCleanF := clean f (Array.mem_of_getElem? atF) calls
    have hNoV : ∀ v ∈ mulScratch (.declaration ``Nat.mul),
        ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ v := fun v hv e he =>
      (List.mem_append.mp he).elim
        (fun h => fun eq => hCleanF.1 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
        (fun h => fun eq => hCleanF.2 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
    have hLeftLo : f.params.size + f.locals.size ≤ leftIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV inlineLeftLocal (by simp [mulScratch])) hL
    have hRightLo : f.params.size + f.locals.size ≤ rightIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV inlineRightLocal (by simp [mulScratch])) hR
    have hProdLo : f.params.size + f.locals.size ≤ prodIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV inlineProductLocal (by simp [mulScratch])) hP
    have hResLo : f.params.size + f.locals.size ≤ resIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV mulInlineResultLocal (by simp [mulScratch])) hRes
    have hLeftHi : leftIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hL
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hRightHi : rightIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hR
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hProdHi : prodIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hP
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hResHi : resIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hRes
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hFindG : art.linked.functions.find? (·.name == f.name) = some gf := by
      rw [← placed.name]; exact find?_func_of_mem_valid site.bytes.valid memG
    have hShapeT : T.shape j = ⟨f.params.size + f.locals.size, gf.locals.size - f.locals.size⟩ := by
      simp [T, Linker.table, atF, hFindG]
    rw [hShape, hShapeT]
    exact operation_mul_inline site orig at_ key hTwo H hCapEq hRunAgree hRunShape store mode
      hLeftLo (by dsimp only; omega) hRightLo (by dsimp only; omega)
      hProdLo (by dsimp only; omega) hResLo (by dsimp only; omega) hNeLR hNePL hNePR

end Entry

end FirTalos.Linking.Joint.NatMul
