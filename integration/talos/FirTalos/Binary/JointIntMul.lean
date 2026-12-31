import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointNatBitwise
import FirTalos.Binary.JointStringPosRawAlloc
import FirTalos.Binary.JointIntArith
import FirTalos.Binary.LinkerNatMulDiv

/-!
# Allocating Joint-Table Entry for Arbitrary-Precision `Int.mul` over `tableHostIn`

Constructs the complete, unconditional `HelperEntry tablePrimitives tableHostIn` for
`Int.mul` (`FirTalos.Linking.Joint.IntMul.entry`), with ZERO argument conditions in `covers`
and ZERO extra premises, covering both observing and bounded execution modes (`JointTable.Mode`)
across:

- **Word-product fast path** (`x.natAbs < 2^32 ∧ y.natAbs < 2^32`): exact 64-bit register
  multiplication via `integerLow` + `makeInteger`, covering immediate results (including
  `(-2^30) * 1 = -2^30`, `(-5) * 0 = 0`, `2^31 * 0 = 0`), 1-limb 40-byte reuse/bump
  allocation, and marked OOM.
- **Wide-product zero annihilation** (`x = 0 ∨ y = 0`): immediate `0` in zero allocations.
- **Wide-product direct Comba path** (`x ≠ 0 ∧ y ≠ 0 ∧ (2^32 ≤ x.natAbs ∨ 2^32 ≤ y.natAbs)`):
  sign-magnitude tag conversion (`magnitudeTag`) + exact limb count determination
  (`wp_mulDetermineExactCount`) + either 1-limb `finishSignedLimb` (`makeInteger`) or
  exact single-allocation `allocateSigned` + direct Comba write (`wp_mulCombaPass_write`),
  with zero intermediate boxed `Nat` allocation and exact OOM handling.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.IntMul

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
open FirTalos.Linking.IntArith
open FirTalos.Linking.NatMulDiv
open FirTalos.Linking.NumericWords (validateIntegerProgram instructions_validateInteger)
open FirTalos.Linking.Joint.IntArith
open FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction allocateName oomTrapFunction oomTrapName oomFrontierMark)

open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyPersistentPlan isTailCallStep)
open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall)
open private checkedCalls from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected trustedCalls)
open private allLent_of_all_borrow array_to_two helperEntry_of_adapt
  exact_of_same_validate exact_of_same_limb
  from FirTalos.Binary.NatDecisionContract
open private natPair_external_host natArith_present_nonempty natArith_required_names
  callee_mem_of_valid kept_decode_same callIndex_of_mem_name naturalLimbAt_toNat wp_weaken
  from FirTalos.Binary.JointNatBitwise
open private oomTrap_in_linked from FirTalos.Binary.JointStringPosRawAlloc
open private coreCallee_trans coreEntry_of_ret
  coreEntry_of_noLocals coreEntry_of_same allocEntry_of_heapStart
  notImport_of_closed found_of_closed
  from FirTalos.Binary.JointIntArith
open private integerCountProgram instructions_integerCount integerSignProgram instructions_integerSign
  integerImmediateLimbProgram integerLimbProgram integerLimbSourceFn instructions_integerLimb
  from FirTalos.Binary.LinkerNumericWords
open private requiredHelpers rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic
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
open private callSite_slots except_bind_ok callTarget_ne_of_beq_false
  from FirTalos.Binary.LinkerNatArith
open private maxImm_eq u32_size_eq
  from FirTalos.Binary.LinkerNatMulDiv

/-! ## Section 1: Host Side (`IntMul.Typed`, `IntMul.served`, `IntMulOutcome`) -/

section HostSide

/-- Source declaration signature for `Int.mul`: two lent objects, returns an owned object. -/
def IntMul.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Int.mul ∧ TwoObjects m n

/-- Complete host-side `Served` proof for `Int.mul` over `tableHostIn`. -/
theorem IntMul.served : Served tablePrimitives tableHostIn IntMul.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_int reads_int (f := Int.mul) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafInt; dsimp only; split <;> rfl

/-- Unified 3-way execution outcome for arbitrary-precision `Int.mul` returning `value : Int`,
supporting BOTH capacity-cap OOM (`536870908 ≤ limbCount`) and allocator-room OOM. -/
inductive IntMulOutcome {V : Type} (n : Wasm.Module)
    (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (full : Store Unit → Prop) (g : Nat)
    (a : Store Host) (b : Store Unit) (value : Int)
    (Ran : Store Unit → Word32 → Prop) (Trapped : Prop) : Prop where
  | immediate (hSmall : WordSize.bits32.isSmallInt value = true)
      (hRun : Ran b (Word32.encodeImmediate
        (WordSize.bits32.encodeSmallIntPayload value) (smallInt_bound value)))
  | allocated (hBig : WordSize.bits32.isSmallInt value = false)
      (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit)
      (hHost : allocateIn (allocateInteger · value) a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', rest, addr))
      (hRel' : R (setHeap (clearFailure a) s' rest) b')
      (hRun : Ran b' addr)
  | oom (hBig : WordSize.bits32.isSmallInt value = false)
      (hNoRoom :
        536870908 ≤ (naturalLimbs (integerMagnitude value)).length ∨
        (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
            (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)) = none ∧
          (UInt32.size ≤ a.host.runtime.heap.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) ∨
            (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)) ∧
              b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length))))))
      (hFull : full (setFrontierStore b g oomFrontierMark))
      (hView : view (setFrontierStore b g oomFrontierMark) = view b)
      (hTrap : Trapped)

private theorem bounded_contradicts_int_oom {n : Wasm.Module} {s s' : MemoryState}
    {rest : ReleasedBlockIndex} {addr : Word32} {b : Store Unit} {value : Int}
    (hAlloc : allocateIn (allocateInteger · value) s.released s = .ok (s', rest, addr))
    (hBig : WordSize.bits32.isSmallInt value = false)
    (hCurLt : s'.heapCursor < UInt32.size)
    (hCap : b.memoryCap n 0 = 65536)
    (hNoRoom :
      536870908 ≤ (naturalLimbs (integerMagnitude value)).length ∨
      (ReleasedBlockIndex.takeExact s.released
          (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)) = none ∧
        (UInt32.size ≤ s.heapCursor +
            align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) ∨
          (b.mem.pages < pagesFor (s.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)) ∧
            b.memoryCap n 0 < pagesFor (s.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)))))) :
    False := by
  set limbs := naturalLimbs (integerMagnitude value)
  set bytes := align8 (headerBytes + naturalLimbBytes * limbs.length)
  have hBytesEq : bytes = headerBytes + naturalLimbBytes * limbs.length := by
    simp only [bytes, headerBytes, naturalLimbBytes, align8]; omega
  have hAllocPlain : ∀ s0 t0 a0, allocateInteger s0 value = .ok (t0, a0) →
      t0.heapCursor = align8 s0.heapCursor + bytes ∧ align8 s0.heapCursor + bytes ≤ wordModulus := by
    intro s0 t0 a0 hOk
    unfold allocateInteger at hOk
    simp only [hBig, Bool.false_eq_true, ↓reduceDIte] at hOk
    obtain ⟨lc, _, hOk⟩ := Linker.bind_ok hOk
    obtain ⟨⟨midState, addr0⟩, hLift, hOk⟩ := Linker.bind_ok hOk
    obtain ⟨mem', _, hOk⟩ := Linker.bind_ok hOk
    cases hOk
    have hAO : s0.allocateObject .integer (naturalLimbBytes * limbs.length)
        false integerSignMagnitudeMarker lc (integerSign value) = .ok (midState, addr0) := by
      unfold liftMemory at hLift
      cases hEq : s0.allocateObject .integer (naturalLimbBytes * limbs.length)
          false integerSignMagnitudeMarker lc (integerSign value) with
      | error _ => rw [hEq] at hLift; cases hLift
      | ok res => rw [hEq] at hLift; cases hLift; rfl
    obtain ⟨mid, hAllocMid, _, hCurEq, _⟩ :=
      MemoryState.allocateObject_header s0 midState .integer
        (naturalLimbBytes * limbs.length) false integerSignMagnitudeMarker lc
        (integerSign value) 0 addr0 hAO
    have hPost := MemoryState.allocate_spec s0 mid bytes addr0 hAllocMid
    refine ⟨?_, ?_⟩
    · dsimp only; rw [hCurEq, hPost.cursor, align8_align8]
    · have hEnd := hPost.endWithinAddressSpace
      rw [hPost.addressValue, align8_align8] at hEnd
      exact hEnd
  have hAlignGe : ∀ k, k ≤ align8 k := fun k => by unfold align8; omega
  have hInitAlign : align8 MemoryState.initial.heapCursor = MemoryState.initial.heapCursor := by
    decide +kernel
  have hInitCurPos : 32 ≤ MemoryState.initial.heapCursor := by decide +kernel
  have hWm : wordModulus = 4294967296 := rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have hLB : naturalLimbBytes = 8 := rfl
  unfold allocateIn at hAlloc
  dsimp only at hAlloc
  cases hInit : allocateInteger .initial value with
  | error _ =>
    rw [hInit] at hAlloc
    cases hBump : allocateInteger s value with
    | error _ => simp [hBump, Except.map] at hAlloc
    | ok res =>
      obtain ⟨bMem, bAddr⟩ := res
      rw [hBump] at hAlloc
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAlloc
      obtain ⟨rfl, _, _⟩ := hAlloc
      have ⟨hBCur, _⟩ := hAllocPlain s bMem bAddr hBump
      have hGe : s.heapCursor + bytes ≤ bMem.heapCursor := by
        rw [hBCur]; have := hAlignGe s.heapCursor; omega
      have hCountLt : limbs.length < 536870908 := by
        rw [hBytesEq, hHB, hLB] at hGe; rw [hU32] at hCurLt; omega
      rcases hNoRoom with hBigC | ⟨_, hExceed⟩
      · omega
      · rcases hExceed with hSize | ⟨_, hCapLt⟩
        · rw [hU32] at hCurLt hSize; omega
        · rw [hCap] at hCapLt; unfold pagesFor wasmPageBytes at hCapLt; rw [hU32] at hCurLt; omega
  | ok q =>
    obtain ⟨qMem, qAddr⟩ := q
    rw [hInit] at hAlloc
    dsimp only at hAlloc
    have ⟨hQCur, hQEnd⟩ := hAllocPlain .initial qMem qAddr hInit
    have hCountLt : limbs.length < 536870908 := by
      rw [hInitAlign, hBytesEq, hHB, hLB, hWm] at hQEnd; omega
    rcases hNoRoom with hBigC | ⟨hNone, hExceed⟩
    · omega
    · have hBytesQ : qMem.heapCursor - MemoryState.initial.heapCursor = bytes := by
        rw [hQCur, hInitAlign]; omega
      simp only [hBytesQ, hNone] at hAlloc
      cases hBump : allocateInteger s value with
      | error _ => simp [hBump, Except.map] at hAlloc
      | ok res =>
        obtain ⟨bMem, bAddr⟩ := res
        rw [hBump] at hAlloc
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAlloc
        obtain ⟨rfl, _, _⟩ := hAlloc
        have ⟨hBCur, _⟩ := hAllocPlain s bMem bAddr hBump
        have hGe : s.heapCursor + bytes ≤ bMem.heapCursor := by
          rw [hBCur]; have := hAlignGe s.heapCursor; omega
        rcases hExceed with hSize | ⟨_, hCapLt⟩
        · rw [hU32] at hCurLt hSize; omega
        · rw [hCap] at hCapLt; unfold pagesFor wasmPageBytes at hCapLt; rw [hU32] at hCurLt; omega

private theorem content_readInt_elim {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {c : Content} {i : Int} (hC : content h v = some c) (hR : Leaf.read (α := Int) c = some i) :
    (∃ n hb, v = .object (.tagged n hb) ∧ i = WordSize.bits32.decodeSmallIntPayload n) ∨
    (∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.object = .integer i) := by
  cases v with
  | object r =>
    cases r with
    | tagged n hb =>
      simp [content] at hC; subst hC
      simp [Leaf.read] at hR; exact .inl ⟨n, hb, rfl, hR.symm⟩
    | heap l =>
      unfold content at hC
      cases hAt : h[l]? with
      | none => simp [hAt] at hC
      | some cell =>
        simp only [hAt] at hC
        cases hLv : cell.live with
        | false => simp [hLv] at hC
        | true =>
          simp [hLv] at hC
          cases hObj : cell.object with
          | integer k =>
            simp [hObj, isLeaf] at hC
            cases hC; cases hR
            exact .inr ⟨l, cell, rfl, hAt, hObj⟩
          | natural _ | string _ | byteArray _ | boxed _ =>
            simp [hObj, isLeaf] at hC
            cases hC; cases hR
          | _ =>
            simp [hObj, isLeaf] at hC
  | scalar _ => simp [content] at hC; subst hC; cases hR
  | erased => simp [content] at hC; subst hC; cases hR

private theorem typedCall_intMul_facts {mod : Spec.Module} {entry : Name}
    {tables : ClosureTables} {s t : MemoryState} {mem : Wasm.Mem} {start : Nat} {wL wR : Word32}
    (prog : ProgramFacts mod entry)
    (hTwo : TwoObjects mod ``Int.mul)
    (hView : Mirrors start s t)
    (hBase : heapBase ≤ start)
    (hResMem : ResidentMemoryRel t mem)
    (hCall : TypedCall mod tables ``Int.mul #[.word32 wL, .word32 wR] s) :
    ∃ x y : Int,
      IntWordRel t (UInt32.ofNat wL.value) x ∧ IntWordRel t (UInt32.ofNat wR.value) y ∧
      LiveIntBlock s wL x ∧ LiveIntBlock s wR y ∧
      (naturalLimbs (integerMagnitude x)).length ≤ 536870780 ∧
      (naturalLimbs (integerMagnitude y)).length ≤ 536870780 ∧
      ∀ w : Nat,
        tableHostIn mod ``Int.mul #[.word32 wL, .word32 wR] s w =
          if WordSize.bits32.isSmallInt (x * y) = true then
            .ok (.word32 (Word32.encodeImmediate
              (WordSize.bits32.encodeSmallIntPayload (x * y)) (smallInt_bound (x * y)))) s w none
          else
            Primitives.place "allocate a primitive result"
              (cellBytes (Spec.HeapObject.integer (x * y)))
              (allocateInteger · (x * y)) s w := by
  obtain ⟨q, h, am, hEqN, wf, typed, live, _, memRel, vals⟩ := hCall
  have hQName : q.name = ``Int.mul := hEqN.symm
  obtain ⟨hNotPanic, d, found, ext, params, _, pub, mode, _, bound⟩ := wf
  obtain ⟨d', _, found', _, _, _, hBorrow, hRet⟩ := hTwo
  rw [hQName] at found
  cases found.symm.trans found'
  have hIO : q.publicIO = false := pub.symm.trans (prog.priv _ d (by rwa [hQName]) _ ext hNotPanic)
  have hSz : q.args.size = 2 := by simpa using vals.1.symm
  obtain ⟨v0, v1, hArgs⟩ := array_to_two hSz
  have hArgTypes : Spec.argTypes .bits32 q.name = some [.int, .int] := by rw [hQName]; rfl
  simp only [Spec.Request.typed, hIO, hArgTypes, hArgs, Bool.false_or, Bool.and_eq_true] at typed
  have hBoth : Spec.ArgType.int.admits h v0 = true ∧ Spec.ArgType.int.admits h v1 = true := by
    simpa using typed.1.1
  have hLive0 : LiveValue h v0 := fun l hp => live l (.root (by simp [hArgs]) hp)
  have hLive1 : LiveValue h v1 := fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨c0, x, hC0, hR0⟩ := reads_int hBoth.1 hLive0
  obtain ⟨c1, y, hC1, hR1⟩ := reads_int hBoth.2 hLive1
  have hVal0 : SpecValueRel am (.word32 wL) v0 := by
    have := vals.2 0 (by simp) (by simp [hArgs]); simpa [hArgs] using this
  have hVal1 : SpecValueRel am (.word32 wR) v1 := by
    have := vals.2 1 (by simp) (by simp [hArgs]); simpa [hArgs] using this
  obtain ⟨hRepL, hBlkL, hCntL⟩ :=
    liveIntBlock_of_specValueRel hView hBase hResMem memRel hVal0 hLive0 (content_readInt_elim hC0 hR0)
  obtain ⟨hRepR, hBlkR, hCntR⟩ :=
    liveIntBlock_of_specValueRel hView hBase hResMem memRel hVal1 hLive1 (content_readInt_elim hC1 hR1)
  refine ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, hCntL, hCntR, fun w => ?_⟩
  have hOwned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start prog.accepted).1).mode (by rwa [hQName])).trans (by rw [hQName]; rfl))
  have hLent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow hBorrow
  have hContents : contents h q.args = some [c0, c1] := by simp [contents, hArgs, hC0, hC1]
  have hRun : fn2 Int.mul [c0, c1] = some (Leaf.give (x * y)) := by simp [fn2, fn2?, hR0, hR1]
  have hHostEq : tableHostIn mod ``Int.mul #[.word32 wL, .word32 wR] s w = answerIn s w (Leaf.give (x * y)) := by
    simp only [tableHostIn, show isArrayRead ``Int.mul = false by decide, Bool.false_eq_true, ↓reduceIte]
    unfold leafHostIn
    obtain ⟨hSameC, hLentAt⟩ := arguments_eq memRel.heap (fun _ m => LiveArgs.value live m) bound vals
    have hFoundQ : mod.program.findDecl? q.name = some d := by rw [hQName]; exact found
    simp only [← hQName, hFoundQ, ← params, hLentAt, hLent, mode, hOwned,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
      Bool.and_self, ↓reduceIte, hSameC, hContents, Option.bind_some]
    have hSc : scalarTable q.name [c0, c1] = some (Leaf.give (x * y)) := by
      change (do (← leafTable q.name) [c0, c1]) = _
      have hRow : leafTable q.name = some (fn2 Int.mul) := by rw [hQName]; rfl
      simp [hRow, hRun]
    rw [hSc]
    have hHasTy : hasType (Leaf.give (x * y)) .tobject = true := by
      unfold Leaf.give instLeafInt; dsimp only; split <;> rfl
    simp [hRet, hHasTy, Leaf.allowed]
  rw [hHostEq]
  unfold Leaf.give instLeafInt; dsimp only
  cases hSmall : WordSize.bits32.isSmallInt (x * y) <;> simp [answerIn, answer, allocateLeaf]

private theorem unpack_intMul_return {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {mem : Wasm.Mem} {start : Nat} {op : ExternalOperation}
    {args vs : List Wasm.Value}
    (prog : ProgramFacts mod entry)
    (hName : op.name = ``Int.mul)
    (hTwo : TwoObjects mod ``Int.mul)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hResMem : ResidentMemoryRel tMem mem)
    (hInv : (externalFn op .tobject).invoke a args = .Return vs a') :
    ∃ (uL uR : UInt32) (x y : Int) (e : ConcreteExternalEvent),
      args = [.i32 uL, .i32 uR] ∧
      IntWordRel tMem uL x ∧ IntWordRel tMem uR y ∧
      LiveIntBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveIntBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      (naturalLimbs (integerMagnitude x)).length ≤ 536870780 ∧
      (naturalLimbs (integerMagnitude y)).length ≤ 536870780 ∧
      hostedServices.observe (typedTarget mod tables (tableHostIn mod)) e = none ∧
      ((WordSize.bits32.isSmallInt (x * y) = true ∧
          vs = [.i32 (UInt32.ofNat (Word32.encodeImmediate
            (WordSize.bits32.encodeSmallIntPayload (x * y)) (smallInt_bound (x * y))).value)] ∧
          a' = replaceRuntime (clearFailure a)
            { a.host.runtime with trace := a.host.runtime.trace.push e }) ∨
       (∃ (_ : WordSize.bits32.isSmallInt (x * y) = false) (s' : MemoryState)
          (rest : ReleasedBlockIndex) (addr : Word32),
          allocateIn (allocateInteger · (x * y)) a.host.runtime.heap.released a.host.runtime.heap =
            .ok (s', rest, addr) ∧
          vs = [.i32 (UInt32.ofNat addr.value)] ∧
          a' = replaceRuntime (setHeap (clearFailure a) s' rest)
            { (setHeap (clearFailure a) s' rest).host.runtime with
              trace := a.host.runtime.trace.push e })) := by
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u =>
    UInt32.toNat_inj.mp (by simp [Word32.ofUInt32])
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
              by_cases hTC : TypedCall mod tables ``Int.mul
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, hCntL, hCntR, hTgt⟩ :=
                  typedCall_intMul_facts prog hTwo hView hBase hResMem hTC
                rw [hWordEq] at hRepL; rw [hWordEq] at hRepR
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                cases hSmall : WordSize.bits32.isSmallInt (x * y) with
                | true =>
                  simp only [hSmall, ↓reduceIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                  cases hInv
                  refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, hCntL, hCntR, ?_,
                    .inl ⟨hSmall, rfl, rfl⟩⟩
                  simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                    typedTarget, hTC, hCallEq, hSmall]
                | false =>
                  simp only [hSmall, Bool.false_eq_true, ↓reduceIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateInteger · (x * y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | error err =>
                    rw [hAl] at hInv
                    by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor <
                        cellBytes (Spec.HeapObject.integer (x * y))
                    · simp [hLack, trap] at hInv
                    · simp [hLack, trap] at hInv
                  | ok res =>
                    obtain ⟨s', rest, addr⟩ := res
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                    cases hInv
                    refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, hCntL, hCntR, ?_,
                      .inr ⟨hSmall, s', rest, addr, hAl, rfl, rfl⟩⟩
                    simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                      typedTarget, hTC, hCallEq, hSmall, Primitives.place, hAl]
              · simp only [hTC, ↓reduceIte, trap] at hInv; cases hInv
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

private theorem unpack_intMul_trap {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {mem : Wasm.Mem} {start : Nat} {op : ExternalOperation}
    {args : List Wasm.Value} {msg : String}
    (prog : ProgramFacts mod entry)
    (hName : op.name = ``Int.mul)
    (hTwo : TwoObjects mod ``Int.mul)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hResMem : ResidentMemoryRel tMem mem)
    (hInv : (externalFn op .tobject).invoke a args = .Trap a' msg)
    (hEx : HostedExhausted a') :
    ∃ (uL uR : UInt32) (x y : Int),
      args = [.i32 uL, .i32 uR] ∧
      IntWordRel tMem uL x ∧ IntWordRel tMem uR y ∧
      LiveIntBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveIntBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      (naturalLimbs (integerMagnitude x)).length ≤ 536870780 ∧
      (naturalLimbs (integerMagnitude y)).length ≤ 536870780 ∧
      WordSize.bits32.isSmallInt (x * y) = false ∧
      ∃ err, allocateIn (allocateInteger · (x * y)) a.host.runtime.heap.released a.host.runtime.heap =
        .error err := by
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u =>
    UInt32.toNat_inj.mp (by simp [Word32.ofUInt32])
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
              by_cases hTC : TypedCall mod tables ``Int.mul
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, hCntL, hCntR, hTgt⟩ :=
                  typedCall_intMul_facts prog hTwo hView hBase hResMem hTC
                rw [hWordEq] at hRepL; rw [hWordEq] at hRepR
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                cases hSmall : WordSize.bits32.isSmallInt (x * y) with
                | true =>
                  simp only [hSmall, ↓reduceIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane] at hInv
                  cases hInv
                | false =>
                  simp only [hSmall, Bool.false_eq_true, ↓reduceIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateInteger · (x * y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | ok res =>
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane] at hInv
                    cases hInv
                  | error err =>
                    exact ⟨uL, uR, x, y, rfl, hRepL, hRepR, hBlkL, hBlkR, hCntL, hCntR, hSmall, err, hAl⟩
              · simp only [hTC, ↓reduceIte, trap] at hInv; cases hInv
                rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [ConcreteError.toTrap] at h
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

end HostSide

/-! ## Section 2: Linker Installation (`intMulInstalled`, `IntMulCoreInstalled`) -/

section LinkerShipping

private theorem intMul_mem_allHelpers :
    ResidentNatArithmetic.intMulFunction ∈ intArithAllHelpers := by
  simp [intArithAllHelpers, intArithMulHelpers]

private theorem intMul_settled : Settled ResidentNatArithmetic.intMulFunction :=
  intArithAllHelpers_settled _ intMul_mem_allHelpers
private theorem intMul_still : Still ResidentNatArithmetic.intMulFunction.body :=
  intArithAllHelpers_still _ intMul_mem_allHelpers
private theorem intMul_free : Linker.Free ResidentNatArithmetic.intMulFunction.name :=
  intArithAllHelpers_free _ intMul_mem_allHelpers
private theorem intMul_isHelper : isHelper ResidentNatArithmetic.intMulFunction.name = true :=
  intArithAllHelpers_isHelper _ intMul_mem_allHelpers

private theorem intMul_callees :
    Calls (· ∈ ([
      ResidentBigNumeric.validateIntegerName,
      ResidentBigNumeric.integerSignName,
      ResidentBigNumeric.integerCountName,
      ResidentBigNumeric.integerHighName,
      ResidentBigNumeric.integerLowName,
      ResidentNumeric.makeIntegerName,
      ResidentBigNumeric.allocateName] : List Name))
      ResidentNatArithmetic.intMulFunction.body := by
  refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
  have hAll : (declCalls ResidentNatArithmetic.intMulFunction.body).all
      (fun n => ([ResidentBigNumeric.validateIntegerName,
        ResidentBigNumeric.integerSignName,
        ResidentBigNumeric.integerCountName,
        ResidentBigNumeric.integerHighName,
        ResidentBigNumeric.integerLowName,
        ResidentNumeric.makeIntegerName,
        ResidentBigNumeric.allocateName] : List Name).contains n) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)

private theorem intMul_direct_slots {m out : FwModule}
    (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    Slots ``Int.mul ``Int.mul m.functions out.functions ∨
    (m.imports.any (·.declaration? == some ``Int.mul) = true ∧
     Slots ``Int.mul ResidentNatArithmetic.intMulFunction.name m.functions out.functions) := by
  unfold applyStep at ok; dsimp only at ok
  have run := CompiledAbi.mapError_ok ok
  unfold ResidentNatArithmetic.internalizeAvailable at run
  simp only [Bool.false_eq_true, ite_false] at run
  cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [hMem, Bind.bind, Except.bind] at run
  | true =>
    simp only [hMem, ite_true] at run
    cases hEmpty : (ResidentNatArithmetic.externalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)).isEmpty with
    | true =>
      simp only [hEmpty, ite_true, Bind.bind, Except.bind, pure, Except.pure] at run
      cases run; exact .inl (.refl _ _)
    | false =>
      simp only [hEmpty, Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, rest⟩ := except_bind_ok run
      obtain ⟨_, _, rest⟩ := except_bind_ok rest
      obtain ⟨_, _, rest⟩ := except_bind_ok rest
      obtain ⟨fs, rewriteRun, finish⟩ := except_bind_ok rest
      cases finish
      set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)
      have hAway : ∀ x ∈ (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
          match rw.target with
          | .declaration d => present.contains d
          | .runtime _ => false), x.target ≠ .declaration ``Int.mul := by
        intro x hx
        have hM := (Array.mem_filter.mp hx).1
        simp only [ResidentNatArithmetic.callSiteRewrites, Array.mem_def,
          List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
      have hS1 := callSite_slots hAway (CompiledAbi.mapError_ok rewriteRun)
      cases hCont : present.contains ``Int.mul with
      | false =>
        left
        have hS2 : Slots ``Int.mul ``Int.mul fs
            (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          Slots.map (Slot.map (φ := rewriteInstruction present) (Rewriter.mapCalls _ _).block (by
            rw [rewriteInstruction, Instruction.mapCalls, hCont]; rfl))
        exact Slots.append _ (Slots.append _ (hS1.trans hS2))
      | true =>
        right
        have hMemP : ``Int.mul ∈ present := Array.contains_iff_mem.mp hCont
        have hImp := (Array.mem_filter.mp hMemP).2
        refine ⟨hImp, ?_⟩
        have hS2 : Slots ``Int.mul (ResidentNatArithmetic.externalName ``Int.mul) fs
            (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          Slots.map (Slot.map (φ := rewriteInstruction present) (Rewriter.mapCalls _ _).block (by
            rw [rewriteInstruction, Instruction.mapCalls, hCont]; rfl))
        exact Slots.append _ (Slots.append _ (hS1.trans hS2))

private theorem intMul_other_step_slots_id {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets) (hNoTail : isTailCallStep s = false)
    (hNoArith : s ≠ .natArithmeticAvailable)
    {m out : FwModule} (ok : applyStep false s m = .ok out) :
    Slots ``Int.mul ``Int.mul m.functions out.functions := by
  have hNonFlat : ∀ str : String, (``Int.mul : Name) ≠ .str .anonymous str := by intro _ h; cases h
  have hRtCS : ∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration ``Int.mul := by
    intro x hx
    simp only [ResidentRuntime.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact callTarget_ne_of_beq_false (by decide +kernel)
  have hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration ``Int.mul := by
    intro x hx
    simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
  have hUSizeCS : ∀ x ∈ ResidentUSize.callSiteRewrites.toList, x.target ≠ .declaration ``Int.mul := by
    intro x hx
    simp only [ResidentUSize.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
  have hPost : Post (fun y => Slots ``Int.mul ``Int.mul m.functions y.functions) (applyStep false s m) := by
    cases s
    case cacheSets => exact absurd rfl hNoCache
    case directSelfTailCallsRequired => simp [isTailCallStep] at hNoTail
    case directSelfTailCallsAvailable => simp [isTailCallStep] at hNoTail
    case natArithmeticAvailable => exact absurd rfl hNoArith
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
    case scalarBoxesAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (scalarBox_slots_id (by decide +kernel) m _)
    case numericStrict =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (numericStrict_slots_id (by decide +kernel) m)
    case numericAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (numericAvailable_slots_id (by decide +kernel) m)
    case bigNumeric =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (bigNumeric_slots_id hNonFlat m)
    case fixedWidthAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id (by decide +kernel) m)
    case hashAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id (by decide +kernel) m)
    case nameAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id (by decide +kernel) m)
    case fallbacks =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id (by decide +kernel) m)
    case fallbacksAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id (by decide +kernel) m)
    case floatStrict =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id (by decide +kernel) m)
    case floatAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id (by decide +kernel) m)
    case arraysStrict =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysStrict_slots_id (by decide +kernel) hArrCS m)
    case arraysTrustedStrict =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedStrict_slots_id (by decide +kernel) hArrCS m)
    case arraysAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysAvailable_slots_id (by decide +kernel) hArrCS m)
    case arraysTrustedAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedAvailable_slots_id (by decide +kernel) hArrCS m)
    case natModStrict =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (natModStrict_slots_id (by decide +kernel) m)
    case natModAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (natModAvailable_slots_id (by decide +kernel) m)
    case natShiftAvailable =>
      have hShiftCS : ∀ x ∈ ResidentNatShift.callSiteRewrites.toList, x.target ≠ .declaration ``Int.mul := by
        intro x hx; simp only [ResidentNatShift.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact callTarget_ne_of_beq_false (by decide +kernel)
      unfold applyStep; dsimp only
      exact HelperExports.transform_post (natShift_slots_id (by decide) (by decide) hShiftCS m)
    case platformAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id (by decide +kernel) m)
    case usizeAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id (by decide +kernel) hUSizeCS m)
    case stringOperations =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hNotBox : (``Int.mul : Name) ∉ ResidentScalarBox.externalDeclarations.toList := by decide +kernel
      have hSl := string_selected_slots (n := ``Int.mul) hNotBox m ResidentString.externalDeclarations y
        (CompiledAbi.mapError_ok hy)
      have hF : ResidentString.externalDeclarations.contains ``Int.mul = false := by decide +kernel
      rw [hF] at hSl; exact hSl
    case stringOperationsAvailable =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hNotBox : (``Int.mul : Name) ∉ ResidentScalarBox.externalDeclarations.toList := by decide +kernel
      have hNotStrAv : ``Int.mul ∉ ResidentString.availableExternalDeclarations.toList := by decide +kernel
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentString.internalizeAvailable at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · have hSl := string_selected_slots (n := ``Int.mul) hNotBox m _ y hy'
        rw [not_contains_filter hNotStrAv] at hSl; exact hSl
    case byteArraysAvailable =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hNotBox : (``Int.mul : Name) ∉ ResidentScalarBox.externalDeclarations.toList := by decide +kernel
      have hNotBA : ``Int.mul ∉ ResidentByteArray.externalDeclarations.toList := by decide +kernel
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentByteArray.internalizeAvailable at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        have hStep : ∃ mid, Slots ``Int.mul ``Int.mul m.functions mid.functions ∧
            internalizeSelected mid ds checkedCalls false = .ok y := by
          split at hy'
          · obtain ⟨mid, hP, hS⟩ := Linker.bind_ok hy'; cases hP; exact ⟨m, .refl _ _, hS⟩
          · obtain ⟨mid, hM, hS⟩ := Linker.bind_ok hy'
            exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
              (CompiledAbi.mapError_ok hM), hS⟩
        obtain ⟨mid, hMid, hSel⟩ := hStep
        have hSl := byteArray_selected_slots (n := ``Int.mul) mid ds checkedCalls y hSel
        rw [not_contains_filter hNotBA] at hSl; exact hMid.trans hSl
    case byteArraysTrustedAvailable =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hNotBox : (``Int.mul : Name) ∉ ResidentScalarBox.externalDeclarations.toList := by decide +kernel
      have hNotBA : ``Int.mul ∉ ResidentByteArray.externalDeclarations.toList := by decide +kernel
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentByteArray.internalizeAvailableTrusted at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        have hStep : ∃ mid, Slots ``Int.mul ``Int.mul m.functions mid.functions ∧
            internalizeSelected mid ds trustedCalls false = .ok y := by
          split at hy'
          · obtain ⟨mid, hP, hS⟩ := Linker.bind_ok hy'; cases hP; exact ⟨m, .refl _ _, hS⟩
          · obtain ⟨mid, hM, hS⟩ := Linker.bind_ok hy'
            exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
              (CompiledAbi.mapError_ok hM), hS⟩
        obtain ⟨mid, hMid, hSel⟩ := hStep
        have hSl := byteArray_selected_slots (n := ``Int.mul) mid ds trustedCalls y hSel
        rw [not_contains_filter hNotBA] at hSl; exact hMid.trans hSl
  exact hPost out ok

/-- A closed set of helper names: every name in `ns` is defined by a settled function
whose callees all lie inside `ns`. Preserved by `probeModule`, every `applyStep`,
`helperTailCalls`, and `applyPersistentPlan`! -/
private def NamedClosed (m : FwModule) (ns : List Name) : Prop :=
  ∀ nm ∈ ns, ∃ f ∈ m.functions, f.name = nm ∧ Settled f ∧ Calls (· ∈ ns) f.body

private theorem namedClosed_probe {m : FwModule} {ns : List Name} (h : NamedClosed m ns) :
    NamedClosed (Linker.probeModule m) ns := by
  intro nm hNm
  obtain ⟨f, at_, hN, hSet, _⟩ := h nm hNm
  exact ⟨{ f with body := [] },
    Array.mem_push_of_mem _ (Array.mem_map.mpr ⟨f, at_, rfl⟩),
    hN, ⟨hSet.name, by rw [Calls]; trivial, Fine.nil.2⟩, by rw [Calls]; trivial⟩

private theorem namedClosed_stay {m out : FwModule} {ns : List Name}
    (h : NamedClosed m ns) (stay : Stay m.functions out.functions) : NamedClosed out ns := by
  intro nm hNm
  obtain ⟨f, at_, hN, hSet, hC⟩ := h nm hNm
  obtain ⟨g, hG, hSame⟩ := stay f at_ hSet
  exact ⟨g, hG, hSame.name.trans hN, hSame.settled hSet, hSame.body ▸ hC⟩

private theorem namedClosed_plan {xs : Array ResidentLinker.Step} {m out : FwModule} {ns : List Name}
    (h : NamedClosed m ns) (ok : applyPersistentPlan xs m = .ok out) : NamedClosed out ns := by
  rcases Linker.persistentPlan xs m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact h
  · intro nm hNm
    obtain ⟨f, at_, hN, hSet, hC⟩ := h nm hNm
    have hCallsM : Calls (fun c => ∃ k ∈ m.functions, k.name = c) f.body :=
      hC.imp fun c hc => let ⟨k, hK, hKN, _, _⟩ := h c hc; ⟨k, hK, hKN⟩
    obtain ⟨g, hG, hSame⟩ := HelperStays.plan_one r at_ hSet hCallsM
    exact ⟨g, hG, hSame.name.trans hN, hSame.settled hSet, hSame.body ▸ hC⟩

private def intReadNames : List Name := [
  ResidentBigNumeric.validateCommonName,
  ResidentBigNumeric.naturalLowName,
  ResidentBigNumeric.naturalHighName,
  ResidentBigNumeric.validateIntegerName,
  ResidentBigNumeric.integerSignName,
  ResidentBigNumeric.integerCountName,
  ResidentBigNumeric.integerHighName,
  ResidentBigNumeric.integerLowName]

private def intReadFns : List FwFunction := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.validateIntegerFunction,
  ResidentBigNumeric.integerSignFunction,
  ResidentBigNumeric.integerCountFunction,
  ResidentBigNumeric.integerHighFunction,
  ResidentBigNumeric.integerLowFunction]

private theorem intReadFns_settled : ∀ f ∈ intReadFns, Settled f := by
  intro f hf
  apply intArithAllHelpers_settled
  simp only [intReadFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [intArithAllHelpers, intArithBigHelpers]

private theorem intReadFns_real : ∀ f ∈ intReadFns, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  have hIn : f ∈ intArithAllHelpers := by
    simp only [intReadFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [intArithAllHelpers, intArithBigHelpers]
  exact ⟨intArithAllHelpers_nonempty f hIn, intArithAllHelpers_isHelper f hIn⟩

private theorem intReadFns_calls : ∀ f ∈ intReadFns, Calls (· ∈ intReadNames) f.body := by
  intro f hf
  simp only [intReadFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentBigNumeric.validateCommonFunction.body).all (fun n => intReadNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentBigNumeric.naturalLowFunction.body).all (fun n => intReadNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentBigNumeric.naturalHighFunction.body).all (fun n => intReadNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentBigNumeric.validateIntegerFunction.body).all (fun n => intReadNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentBigNumeric.integerSignFunction.body).all (fun n => intReadNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentBigNumeric.integerCountFunction.body).all (fun n => intReadNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentBigNumeric.integerHighFunction.body).all (fun n => intReadNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentBigNumeric.integerLowFunction.body).all (fun n => intReadNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)

private theorem namedClosed_intRead_of_has {m : FwModule} (hHas : Has m.functions intReadFns) :
    NamedClosed m intReadNames := by
  intro nm hNm
  simp only [intReadNames, List.mem_cons, List.not_mem_nil, or_false] at hNm
  rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨g, hG, hS⟩ := hHas ResidentBigNumeric.validateCommonFunction (by simp [intReadFns])
    exact ⟨g, hG, hS.name, hS.settled (intReadFns_settled _ (by simp [intReadFns])),
      hS.body ▸ intReadFns_calls _ (by simp [intReadFns])⟩
  · obtain ⟨g, hG, hS⟩ := hHas ResidentBigNumeric.naturalLowFunction (by simp [intReadFns])
    exact ⟨g, hG, hS.name, hS.settled (intReadFns_settled _ (by simp [intReadFns])),
      hS.body ▸ intReadFns_calls _ (by simp [intReadFns])⟩
  · obtain ⟨g, hG, hS⟩ := hHas ResidentBigNumeric.naturalHighFunction (by simp [intReadFns])
    exact ⟨g, hG, hS.name, hS.settled (intReadFns_settled _ (by simp [intReadFns])),
      hS.body ▸ intReadFns_calls _ (by simp [intReadFns])⟩
  · obtain ⟨g, hG, hS⟩ := hHas ResidentBigNumeric.validateIntegerFunction (by simp [intReadFns])
    exact ⟨g, hG, hS.name, hS.settled (intReadFns_settled _ (by simp [intReadFns])),
      hS.body ▸ intReadFns_calls _ (by simp [intReadFns])⟩
  · obtain ⟨g, hG, hS⟩ := hHas ResidentBigNumeric.integerSignFunction (by simp [intReadFns])
    exact ⟨g, hG, hS.name, hS.settled (intReadFns_settled _ (by simp [intReadFns])),
      hS.body ▸ intReadFns_calls _ (by simp [intReadFns])⟩
  · obtain ⟨g, hG, hS⟩ := hHas ResidentBigNumeric.integerCountFunction (by simp [intReadFns])
    exact ⟨g, hG, hS.name, hS.settled (intReadFns_settled _ (by simp [intReadFns])),
      hS.body ▸ intReadFns_calls _ (by simp [intReadFns])⟩
  · obtain ⟨g, hG, hS⟩ := hHas ResidentBigNumeric.integerHighFunction (by simp [intReadFns])
    exact ⟨g, hG, hS.name, hS.settled (intReadFns_settled _ (by simp [intReadFns])),
      hS.body ▸ intReadFns_calls _ (by simp [intReadFns])⟩
  · obtain ⟨g, hG, hS⟩ := hHas ResidentBigNumeric.integerLowFunction (by simp [intReadFns])
    exact ⟨g, hG, hS.name, hS.settled (intReadFns_settled _ (by simp [intReadFns])),
      hS.body ▸ intReadFns_calls _ (by simp [intReadFns])⟩

private def intMakeNames : List Name := [
  ResidentAllocator.allocateName,
  ResidentNumeric.allocateOneLimbName,
  ResidentNumeric.makeIntegerName]

private def intNumFns : List FwFunction := [
  ResidentNumeric.allocateOneLimbFunction,
  ResidentNumeric.makeIntegerFunction]

private theorem intNumFns_settled : ∀ f ∈ intNumFns, Settled f := by
  intro f hf
  apply intArithAllHelpers_settled
  simp only [intNumFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp [intArithAllHelpers, intArithNumericHelpers]

private theorem intNumFns_real : ∀ f ∈ intNumFns, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  have hIn : f ∈ intArithAllHelpers := by
    simp only [intNumFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp [intArithAllHelpers, intArithNumericHelpers]
  exact ⟨intArithAllHelpers_nonempty f hIn, intArithAllHelpers_isHelper f hIn⟩

private theorem intNumFns_calls : ∀ f ∈ intNumFns, Calls (· ∈ intMakeNames) f.body := by
  intro f hf
  simp only [intNumFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentNumeric.allocateOneLimbFunction.body).all (fun n => intMakeNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)
  · refine calls_of_declCalls _ (by decide +kernel) fun nm hNm => ?_
    have hAll : (declCalls ResidentNumeric.makeIntegerFunction.body).all (fun n => intMakeNames.contains n) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll nm hNm)

private theorem allocFn_silent (g : Nat) : Calls (fun _ => False) (ResidentAllocator.allocateFunction g).body := by
  simp only [ResidentAllocator.allocateFunction, trapWhenTrue, requireAligned,
    ResidentAllocator.reuseSearchBody, ResidentAllocator.bucketAddressBody,
    ResidentAllocator.validateCandidateBody, ResidentAllocator.oomWhenTrue, pagesForEnd,
    List.cons_append, List.nil_append, List.append_assoc, Calls, CallsOne, and_self, true_and]

private theorem allocFn_settled (g : Nat) : Settled (ResidentAllocator.allocateFunction g) := by
  refine ⟨?_, (allocFn_silent g).imp fun _ => False.elim, ?_⟩
  · show ResidentAllocator.allocateName ≠ ResidentAllocator.rewindName; decide +kernel
  · unfold ResidentAllocator.allocateFunction
    simp only [trapWhenTrue, requireAligned, ResidentAllocator.reuseSearchBody,
      ResidentAllocator.oomWhenTrue, pagesForEnd,
      List.cons_append, List.nil_append, List.append_assoc,
      containsDirectSelfTailCall]
    rfl

private theorem allocator_has_allocFn {m out : FwModule}
    (ok : applyStep false .allocator m = .ok out) :
    ∃ g, Has out.functions [ResidentAllocator.allocateFunction g] := by
  have hIns := CompiledAbi.mapError_ok ok
  unfold ResidentAllocator.install at hIns
  simp only [Bool.false_eq_true, ite_false] at hIns
  have hMem : ∃ g, ResidentAllocator.allocateFunction g ∈ out.functions := by
    cases hm : m.memory with
    | none =>
      simp only [hm] at hIns
      obtain ⟨_, _, hIns⟩ := Linker.bind_ok hIns
      obtain ⟨_, _, hIns⟩ := Linker.bind_ok hIns
      cases hIns
      exact ⟨m.cacheGlobalCount + m.globals.size,
        Array.mem_append_right _ (by simp [ResidentAllocator.functions])⟩
    | some memory =>
      simp only [hm] at hIns
      split at hIns
      · obtain ⟨_, _, hIns⟩ := Linker.bind_ok hIns
        obtain ⟨_, _, hIns⟩ := Linker.bind_ok hIns
        cases hIns
        exact ⟨m.cacheGlobalCount + m.globals.size,
          Array.mem_append_right _ (by simp [ResidentAllocator.functions])⟩
      · obtain ⟨_, hErr, _⟩ := Linker.bind_ok hIns
        cases hErr
  obtain ⟨g, hG⟩ := hMem
  refine ⟨g, fun f hf => ?_⟩
  cases List.mem_singleton.mp hf
  exact ⟨_, hG, .refl _⟩

private theorem has_stay_settled {a b : Array FwFunction} {fs : List FwFunction}
    (hHas : Has a fs) (hSet : ∀ f ∈ fs, Settled f) (hStay : Stay a b) : Has b fs := by
  intro f hf
  obtain ⟨g, hG, hSame⟩ := hHas f hf
  obtain ⟨h, hH, hSame'⟩ := hStay g hG (hSame.settled (hSet f hf))
  exact ⟨h, hH, hSame.trans hSame'⟩

private theorem steps_has_target {target : ResidentLinker.Step} {fs : List FwFunction}
    (hSet : ∀ f ∈ fs, Settled f)
    (hInst : ∀ m out, applyStep false target m = .ok out → Has out.functions fs) :
    ∀ (xs : List ResidentLinker.Step) (m out : FwModule),
      target ∈ xs → applySteps false xs m = .ok out → Has out.functions fs
  | [], _, _, hMem, _ => by cases hMem
  | s :: xs, m, out, hMem, ok => by
    rw [applySteps] at ok
    obtain ⟨mid, h1, hRest⟩ := Linker.bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact has_stay_settled (hInst m mid h1) hSet (HelperStays.steps xs mid out hRest)
    · exact steps_has_target hSet hInst xs mid out hTail hRest

private theorem steps_has_alloc {xs : List ResidentLinker.Step} {m out : FwModule}
    (hMem : .allocator ∈ xs) (ok : applySteps false xs m = .ok out) :
    ∃ g, Has out.functions [ResidentAllocator.allocateFunction g] := by
  induction xs generalizing m with
  | nil => cases hMem
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨mid, h1, hRest⟩ := Linker.bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hTail
    · obtain ⟨g, hG⟩ := allocator_has_allocFn h1
      exact ⟨g, has_stay_settled hG (fun f hf => by cases List.mem_singleton.mp hf; exact allocFn_settled g)
        (HelperStays.steps xs mid out hRest)⟩
    · exact ih hTail hRest

private def AfterNone (x y : ResidentLinker.Step) : List ResidentLinker.Step → Prop
  | [] => True
  | s :: rest => (s = x → y ∉ rest) ∧ AfterNone x y rest

private theorem afterNone_append_right {x y : ResidentLinker.Step} :
    ∀ (xs ss : List ResidentLinker.Step), AfterNone x y (xs ++ ss) → AfterNone x y ss
  | [], _, h => h
  | _ :: xs, ss, h => afterNone_append_right xs ss h.2

private theorem afterNone_of_not_mem_left {x y : ResidentLinker.Step} :
    ∀ (xs rest : List ResidentLinker.Step), x ∉ xs → AfterNone x y rest → AfterNone x y (xs ++ rest)
  | [], _, _, h => h
  | _ :: xs, rest, hNot, h =>
    ⟨fun heq => absurd (heq ▸ List.mem_cons_self ..) hNot,
     afterNone_of_not_mem_left xs rest (fun hm => hNot (List.mem_cons_of_mem _ hm)) h⟩

private theorem common_not_natArith (src : FwModule) :
    .natArithmeticAvailable ∉ (ResidentLinker.availableCommonSteps src).toList := by
  have h1 : .natArithmeticAvailable ∉ ResidentLinker.commonSteps.toList := by
    simp [ResidentLinker.commonSteps]
  unfold ResidentLinker.availableCommonSteps
  simp only [Array.toList_filter, List.mem_filter]
  intro h; exact h1 h.1

private theorem fam_afterNone_alloc :
    AfterNone .natArithmeticAvailable .allocator ResidentLinker.closedApplicationFamilySteps.toList := by
  simp [ResidentLinker.closedApplicationFamilySteps, AfterNone]

private theorem fam_afterNone_num :
    AfterNone .natArithmeticAvailable .numericAvailable ResidentLinker.closedApplicationFamilySteps.toList := by
  simp [ResidentLinker.closedApplicationFamilySteps, AfterNone]

private theorem fam_afterNone_big :
    AfterNone .natArithmeticAvailable .bigNumeric ResidentLinker.closedApplicationFamilySteps.toList := by
  simp [ResidentLinker.closedApplicationFamilySteps, AfterNone]

private theorem common_not_num (src : FwModule) :
    .numericAvailable ∉ (ResidentLinker.availableCommonSteps src).toList := by
  have h1 : .numericAvailable ∉ ResidentLinker.commonSteps.toList := by
    simp [ResidentLinker.commonSteps]
  unfold ResidentLinker.availableCommonSteps
  simp only [Array.toList_filter, List.mem_filter]
  intro h; exact h1 h.1

private theorem fam_afterNone_num_alloc :
    AfterNone .numericAvailable .allocator ResidentLinker.closedApplicationFamilySteps.toList := by
  simp [ResidentLinker.closedApplicationFamilySteps, AfterNone]

private theorem before_cons {a b s : ResidentLinker.Step} {ss : List ResidentLinker.Step}
    (hAfter : AfterNone b a (s :: ss)) (hBef : a ∈ s :: ss → b ∈ s :: ss) :
    a ∈ ss → b ∈ ss := by
  intro ha
  rcases List.mem_cons.mp (hBef (List.mem_cons_of_mem _ ha)) with rfl | hb
  · exact absurd ha (hAfter.1 rfl)
  · exact hb

private theorem before_append_right {a b : ResidentLinker.Step} :
    ∀ (xs ss : List ResidentLinker.Step),
      AfterNone b a (xs ++ ss) → (a ∈ xs ++ ss → b ∈ xs ++ ss) → (a ∈ ss → b ∈ ss)
  | [], _, _, hBef => hBef
  | _ :: xs, ss, hAfter, hBef =>
    before_append_right xs ss hAfter.2 (before_cons hAfter hBef)

private def IntMulReady (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  AfterNone .natArithmeticAvailable .allocator ss ∧
  AfterNone .natArithmeticAvailable .numericAvailable ss ∧
  AfterNone .natArithmeticAvailable .bigNumeric ss ∧
  AfterNone .numericAvailable .allocator ss ∧
  (.allocator ∈ ss → .numericAvailable ∈ ss) ∧
  (.natArithmeticAvailable ∈ ss → .allocator ∉ ss → NamedClosed m [ResidentAllocator.allocateName]) ∧
  (.natArithmeticAvailable ∈ ss → .allocator ∉ ss → .numericAvailable ∉ ss → NamedClosed m intMakeNames) ∧
  (.natArithmeticAvailable ∈ ss → .bigNumeric ∉ ss → NamedClosed m intReadNames)

private theorem intMulReady_inv : PlanInvariant IntMulReady where
  probe h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun h1 h2 => namedClosed_probe (h.2.2.2.2.2.1 h1 h2),
    fun h1 h2 h3 => namedClosed_probe (h.2.2.2.2.2.2.1 h1 h2 h3),
    fun h1 h2 => namedClosed_probe (h.2.2.2.2.2.2.2 h1 h2)⟩
  step {s ss m out} _ h ok := by
    have hStay := HelperStays.step s m out ok
    have hAllocOut : .natArithmeticAvailable ∈ ss → .allocator ∉ ss → NamedClosed out [ResidentAllocator.allocateName] := by
      intro hNat hNoA
      by_cases hs : s = .allocator
      · subst hs
        obtain ⟨g, hHas⟩ := allocator_has_allocFn ok
        intro nm hNm; cases List.mem_singleton.mp hNm
        obtain ⟨f, hF, hS⟩ := hHas _ (List.mem_singleton_self _)
        exact ⟨f, hF, hS.name, hS.settled (allocFn_settled g), hS.body ▸ (allocFn_silent g).imp fun _ => False.elim⟩
      · exact namedClosed_stay (h.2.2.2.2.2.1 (List.mem_cons_of_mem _ hNat) (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm; exact hs rfl; exact hNoA hm)) hStay
    refine ⟨h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.1.2, before_cons h.2.2.2.1 h.2.2.2.2.1, hAllocOut, ?_, ?_⟩
    · intro hNat hNoA hNoN
      by_cases hs : s = .numericAvailable
      · subst hs
        have hHas := numericAvailable_has_helpers (CompiledAbi.mapError_ok ok)
        have hAl := hAllocOut hNat hNoA ResidentAllocator.allocateName (List.mem_singleton_self _)
        intro nm hNm
        simp only [intMakeNames, List.mem_cons, List.not_mem_nil, or_false] at hNm
        rcases hNm with rfl | rfl | rfl
        · obtain ⟨f, hF, hN, hSet, hC⟩ := hAl
          exact ⟨f, hF, hN, hSet, hC.imp fun c hc => by cases List.mem_singleton.mp hc; simp [intMakeNames]⟩
        · obtain ⟨f, hF, hS⟩ := hHas ResidentNumeric.allocateOneLimbFunction (by simp [intArithNumericHelpers])
          exact ⟨f, hF, hS.name, hS.settled (intNumFns_settled _ (by simp [intNumFns])),
            hS.body ▸ intNumFns_calls _ (by simp [intNumFns])⟩
        · obtain ⟨f, hF, hS⟩ := hHas ResidentNumeric.makeIntegerFunction (by simp [intArithNumericHelpers])
          exact ⟨f, hF, hS.name, hS.settled (intNumFns_settled _ (by simp [intNumFns])),
            hS.body ▸ intNumFns_calls _ (by simp [intNumFns])⟩
      · by_cases hsA : s = .allocator
        · subst hsA
          rcases List.mem_cons.mp (h.2.2.2.2.1 (List.mem_cons_self ..)) with hEq | hInN
          · cases hEq
          · exact absurd hInN hNoN
        · exact namedClosed_stay (h.2.2.2.2.2.2.1 (List.mem_cons_of_mem _ hNat)
            (fun hm => by rcases List.mem_cons.mp hm with rfl | hm; exact hsA rfl; exact hNoA hm)
            (fun hm => by rcases List.mem_cons.mp hm with rfl | hm; exact hs rfl; exact hNoN hm)) hStay
    · intro hNat hNoB
      by_cases hs : s = .bigNumeric
      · subst hs
        have hHas := bigNumeric_has_helpers (CompiledAbi.mapError_ok ok)
        exact namedClosed_intRead_of_has fun f hf => hHas f (by
          simp only [intReadFns, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [intArithBigHelpers])
      · exact namedClosed_stay (h.2.2.2.2.2.2.2 (List.mem_cons_of_mem _ hNat) (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm; exact hs rfl; exact hNoB hm)) hStay
  tails {s ss m} n hT h := by
    have hStay := HelperStays.tails_stay n m
    have hNeA : s ≠ .allocator := fun heq => by subst heq; cases hT
    have hNeN : s ≠ .numericAvailable := fun heq => by subst heq; cases hT
    have hNeB : s ≠ .bigNumeric := fun heq => by subst heq; cases hT
    exact ⟨h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.1.2, before_cons h.2.2.2.1 h.2.2.2.2.1,
      fun h1 h2 => namedClosed_stay (h.2.2.2.2.2.1 (List.mem_cons_of_mem _ h1) (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm; exact hNeA rfl; exact h2 hm)) hStay,
      fun h1 h2 h3 => namedClosed_stay (h.2.2.2.2.2.2.1 (List.mem_cons_of_mem _ h1)
        (fun hm => by rcases List.mem_cons.mp hm with rfl | hm; exact hNeA rfl; exact h2 hm)
        (fun hm => by rcases List.mem_cons.mp hm with rfl | hm; exact hNeN rfl; exact h3 hm)) hStay,
      fun h1 h2 => namedClosed_stay (h.2.2.2.2.2.2.2 (List.mem_cons_of_mem _ h1) (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm; exact hNeB rfl; exact h2 hm)) hStay⟩
  plan {xs ss m out} _ h ok := by
    rcases Linker.persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simpa using hEmpty
      rw [hNil, List.nil_append] at h; exact h
    · have hAllocOut : .natArithmeticAvailable ∈ ss → .allocator ∉ ss → NamedClosed out [ResidentAllocator.allocateName] := by
        intro hNat hNoA
        by_cases hIn : .allocator ∈ xs.toList
        · obtain ⟨g, hHasP⟩ := steps_has_alloc hIn r.steps
          have hHasOut := HelperStays.plan_new r hHasP (fun f hf => by
            cases List.mem_singleton.mp hf
            exact ⟨by simp [ResidentAllocator.allocateFunction, trapWhenTrue],
              by change isHelper ResidentAllocator.allocateName = true; decide +kernel⟩)
          intro nm hNm; cases List.mem_singleton.mp hNm
          obtain ⟨f, hF, hS⟩ := hHasOut _ (List.mem_singleton_self _)
          exact ⟨f, hF, hS.name, hS.settled (allocFn_settled g), hS.body ▸ (allocFn_silent g).imp fun _ => False.elim⟩
        · exact namedClosed_plan (h.2.2.2.2.2.1 (List.mem_append_right _ hNat) (fun hm => by
            rcases List.mem_append.mp hm with h1 | h2; exact hIn h1; exact hNoA h2)) ok
      refine ⟨afterNone_append_right xs.toList ss h.1, afterNone_append_right xs.toList ss h.2.1,
        afterNone_append_right xs.toList ss h.2.2.1, afterNone_append_right xs.toList ss h.2.2.2.1,
        before_append_right xs.toList ss h.2.2.2.1 h.2.2.2.2.1, hAllocOut, ?_, ?_⟩
      · intro hNat hNoA hNoN
        by_cases hInN : .numericAvailable ∈ xs.toList
        · have hHasP := steps_has_target (target := .numericAvailable) intNumFns_settled
            (fun m' out' hOk => fun f hf => numericAvailable_has_helpers (CompiledAbi.mapError_ok hOk) f (by
              simp only [intNumFns, List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl <;> simp [intArithNumericHelpers]))
            xs.toList (Linker.probeModule m) p hInN r.steps
          have hHasOut := HelperStays.plan_new r hHasP intNumFns_real
          have hAl := hAllocOut hNat hNoA ResidentAllocator.allocateName (List.mem_singleton_self _)
          intro nm hNm
          simp only [intMakeNames, List.mem_cons, List.not_mem_nil, or_false] at hNm
          rcases hNm with rfl | rfl | rfl
          · obtain ⟨f, hF, hN, hSet, hC⟩ := hAl
            exact ⟨f, hF, hN, hSet, hC.imp fun c hc => by cases List.mem_singleton.mp hc; simp [intMakeNames]⟩
          · obtain ⟨f, hF, hS⟩ := hHasOut ResidentNumeric.allocateOneLimbFunction (by simp [intNumFns])
            exact ⟨f, hF, hS.name, hS.settled (intNumFns_settled _ (by simp [intNumFns])),
              hS.body ▸ intNumFns_calls _ (by simp [intNumFns])⟩
          · obtain ⟨f, hF, hS⟩ := hHasOut ResidentNumeric.makeIntegerFunction (by simp [intNumFns])
            exact ⟨f, hF, hS.name, hS.settled (intNumFns_settled _ (by simp [intNumFns])),
              hS.body ▸ intNumFns_calls _ (by simp [intNumFns])⟩
        · by_cases hInA : .allocator ∈ xs.toList
          · rcases List.mem_append.mp (h.2.2.2.2.1 (List.mem_append_left _ hInA)) with h1 | h2
            · exact absurd h1 hInN
            · exact absurd h2 hNoN
          · exact namedClosed_plan (h.2.2.2.2.2.2.1 (List.mem_append_right _ hNat)
              (fun hm => by rcases List.mem_append.mp hm with h1 | h2; exact hInA h1; exact hNoA h2)
              (fun hm => by rcases List.mem_append.mp hm with h1 | h2; exact hInN h1; exact hNoN h2)) ok
      · intro hNat hNoB
        by_cases hIn : .bigNumeric ∈ xs.toList
        · have hHasP := steps_has_target (target := .bigNumeric) intReadFns_settled
            (fun m' out' hOk => fun f hf => bigNumeric_has_helpers (CompiledAbi.mapError_ok hOk) f (by
              simp only [intReadFns, List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [intArithBigHelpers]))
            xs.toList (Linker.probeModule m) p hIn r.steps
          exact namedClosed_intRead_of_has (HelperStays.plan_new r hHasP intReadFns_real)
        · exact namedClosed_plan (h.2.2.2.2.2.2.2 (List.mem_append_right _ hNat) (fun hm => by
            rcases List.mem_append.mp hm with h1 | h2; exact hIn h1; exact hNoB h2)) ok

private theorem artifactFrontPolicy_steps_eq (art : BinaryArtifact) (entries : Array Name) :
    (Linker.artifactFrontPolicy art entries).steps.toList =
      (ResidentLinker.availableCommonSteps (BinaryNames.prepare art.source)).toList ++
        ResidentLinker.closedApplicationFamilySteps.toList := by
  unfold Linker.artifactFrontPolicy ResidentLinker.closedApplicationAvailablePolicy
  exact Array.toList_append

private theorem common_has_alloc (src : FwModule) :
    .allocator ∈ (ResidentLinker.availableCommonSteps src).toList := by
  unfold ResidentLinker.availableCommonSteps
  rw [Array.toList_filter, List.mem_filter]
  exact ⟨by simp only [ResidentLinker.commonSteps, List.mem_toArray, List.mem_cons, true_or, or_true], rfl⟩

private theorem fam_has_num :
    .numericAvailable ∈ ResidentLinker.closedApplicationFamilySteps.toList := by
  simp only [ResidentLinker.closedApplicationFamilySteps, List.mem_toArray, List.mem_cons, true_or, or_true]

private theorem fam_has_big :
    .bigNumeric ∈ ResidentLinker.closedApplicationFamilySteps.toList := by
  simp only [ResidentLinker.closedApplicationFamilySteps, List.mem_toArray, List.mem_cons, true_or, or_true]

private theorem intMulReady_of_append {L R : List ResidentLinker.Step} {s : FwModule}
    (h1 : .natArithmeticAvailable ∉ L) (h2 : .numericAvailable ∉ L)
    (h3 : AfterNone .natArithmeticAvailable .allocator R)
    (h4 : AfterNone .natArithmeticAvailable .numericAvailable R)
    (h5 : AfterNone .natArithmeticAvailable .bigNumeric R)
    (h6 : AfterNone .numericAvailable .allocator R)
    (hA : .allocator ∈ L) (hN : .numericAvailable ∈ R) (hB : .bigNumeric ∈ R) :
    IntMulReady (L ++ R) s :=
  ⟨afterNone_of_not_mem_left L R h1 h3,
   afterNone_of_not_mem_left L R h1 h4,
   afterNone_of_not_mem_left L R h1 h5,
   afterNone_of_not_mem_left L R h2 h6,
   fun _ => List.mem_append_right _ hN,
   fun _ hNoA => absurd (List.mem_append_left _ hA) hNoA,
   fun _ hNoA _ => absurd (List.mem_append_left _ hA) hNoA,
   fun _ hNoB => absurd (List.mem_append_right _ hB) hNoB⟩

private theorem intMulReady_start (art : BinaryArtifact) (entries : Array Name) (s : FwModule) :
    IntMulReady (Linker.artifactFrontPolicy art entries).steps.toList s := by
  rw [artifactFrontPolicy_steps_eq art entries]
  exact intMulReady_of_append
    (common_not_natArith _) (common_not_num _)
    fam_afterNone_alloc fam_afterNone_num fam_afterNone_big fam_afterNone_num_alloc
    (common_has_alloc _) fam_has_num fam_has_big

/-- Direct out-of-line installation proof for `ResidentNatArithmetic.intMulFunction`. -/
def intMulInstalled : HelperInstalled (· = .declaration ``Int.mul)
    (fun _ _ p fs => p = [.call (.declaration ResidentNatArithmetic.intMulFunction.name)] ∧
      fs = [ResidentNatArithmetic.intMulFunction]) :=
  .of_steps (fun _ ss m => IntMulReady ss m) (fun _ _ _ => True)
    (fun _ => intMulReady_inv) (fun _ => .any)
    (start := fun {_ entries art _ s _} _ _ _ => ⟨intMulReady_start art entries s, trivial⟩)
    (step := by
      rintro _ _ rfl s nc light ss m out hReady ok
      by_cases belongs : s = .natArithmeticAvailable
      · subst s
        rcases intMul_direct_slots ok with same | ⟨enabled, slots⟩
        · refine ⟨_, .inl rfl, fun i h at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := same i h at_
          exact ⟨g, there, (slot cells).2⟩
        · have hNoA : .allocator ∉ .natArithmeticAvailable :: ss := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2; cases h1; exact hReady.1.1 rfl h2
          have hNoN : .numericAvailable ∉ .natArithmeticAvailable :: ss := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2; cases h1; exact hReady.2.1.1 rfl h2
          have hNoB : .bigNumeric ∉ .natArithmeticAvailable :: ss := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2; cases h1; exact hReady.2.2.1.1 rfl h2
          have nonempty := natArith_present_nonempty
            (by simp [ResidentNatArithmetic.externalDeclarations]) enabled
          have hHas := natArithmetic_has_mulHelpers enabled (CompiledAbi.mapError_ok ok)
          obtain ⟨g, hG, hEq⟩ := hHas ResidentNatArithmetic.intMulFunction
            (by simp [intArithMulHelpers])
          have hStay := HelperStays.step .natArithmeticAvailable m out ok
          have hMakeOut := namedClosed_stay (hReady.2.2.2.2.2.2.1 (List.mem_cons_self ..) hNoA hNoN) hStay
          have hReadOut := namedClosed_stay (hReady.2.2.2.2.2.2.2 (List.mem_cons_self ..) hNoB) hStay
          have hRoot : Rooted out.functions ResidentNatArithmetic.intMulFunction := by
            refine ⟨⟨g, hG, hEq⟩, intMul_settled, ?_, intMul_isHelper,
              intArithAllHelpers_nonempty _ (by simp [intArithAllHelpers, intArithMulHelpers])⟩
            exact intMul_callees.imp fun nm hNm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hNm
              rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact let ⟨h, hMem, hN, _, _⟩ := hReadOut _ (by simp [intReadNames]); ⟨h, hMem, hN⟩
              · exact let ⟨h, hMem, hN, _, _⟩ := hReadOut _ (by simp [intReadNames]); ⟨h, hMem, hN⟩
              · exact let ⟨h, hMem, hN, _, _⟩ := hReadOut _ (by simp [intReadNames]); ⟨h, hMem, hN⟩
              · exact let ⟨h, hMem, hN, _, _⟩ := hReadOut _ (by simp [intReadNames]); ⟨h, hMem, hN⟩
              · exact let ⟨h, hMem, hN, _, _⟩ := hReadOut _ (by simp [intReadNames]); ⟨h, hMem, hN⟩
              · exact let ⟨h, hMem, hN, _, _⟩ := hMakeOut _ (by simp [intMakeNames]); ⟨h, hMem, hN⟩
              · exact natArith_required_names (CompiledAbi.mapError_ok ok) nonempty (by simp [requiredHelpers])
          refine ⟨_, .inr ⟨[ResidentNatArithmetic.intMulFunction], ⟨rfl, rfl⟩,
            by simpa using hRoot, by simp [Calls, CallsOne]⟩, fun i h at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := slots i h at_
          exact ⟨g, there, (slot cells).2⟩
      · have same := intMul_other_step_slots_id nc light belongs ok
        refine ⟨_, .inl rfl, fun i h at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := same i h at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro _ _ _ _ _ _ ⟨_, rfl⟩ _ there
      exact there ResidentNatArithmetic.intMulFunction rfl)

/-- Minimal transitive callee closure reachable from `ResidentNatArithmetic.intMulFunction`
(omits `naturalCount`, `magnitude*`, and `makeNatural`, which `intMulFunction` does not call). -/
structure IntMulCoreInstalled (sm : FwModule) (n : Wasm.Module) (g : Nat) where
  closed : n.imports = []
  memory32 : n.memIs64 = false
  validateCommonIdx : Nat
  validateCommonFn : Wasm.Function
  validateCommonAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIdx
  validateCommonAdapted : FirTalos.function sm ResidentBigNumeric.validateCommonFunction = .ok validateCommonFn
  validateCommonFound : n.funcs[validateCommonIdx]? = some validateCommonFn
  naturalLowIdx : Nat
  naturalLowFn : Wasm.Function
  naturalLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIdx
  naturalLowAdapted : FirTalos.function sm ResidentBigNumeric.naturalLowFunction = .ok naturalLowFn
  naturalLowFound : n.funcs[naturalLowIdx]? = some naturalLowFn
  naturalHighIdx : Nat
  naturalHighFn : Wasm.Function
  naturalHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIdx
  naturalHighAdapted : FirTalos.function sm ResidentBigNumeric.naturalHighFunction = .ok naturalHighFn
  naturalHighFound : n.funcs[naturalHighIdx]? = some naturalHighFn
  validateIntIdx : Nat
  validateIntFn : Wasm.Function
  validateIntAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateIntegerName) = some validateIntIdx
  validateIntAdapted : FirTalos.function sm ResidentBigNumeric.validateIntegerFunction = .ok validateIntFn
  validateIntFound : n.funcs[validateIntIdx]? = some validateIntFn
  integerSignIdx : Nat
  integerSignFn : Wasm.Function
  integerSignAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerSignName) = some integerSignIdx
  integerSignAdapted : FirTalos.function sm ResidentBigNumeric.integerSignFunction = .ok integerSignFn
  integerSignFound : n.funcs[integerSignIdx]? = some integerSignFn
  integerCountIdx : Nat
  integerCountFn : Wasm.Function
  integerCountAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCountName) = some integerCountIdx
  integerCountAdapted : FirTalos.function sm ResidentBigNumeric.integerCountFunction = .ok integerCountFn
  integerCountFound : n.funcs[integerCountIdx]? = some integerCountFn
  integerLowIdx : Nat
  integerLowFn : Wasm.Function
  integerLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerLowName) = some integerLowIdx
  integerLowAdapted : FirTalos.function sm ResidentBigNumeric.integerLowFunction = .ok integerLowFn
  integerLowFound : n.funcs[integerLowIdx]? = some integerLowFn
  integerHighIdx : Nat
  integerHighFn : Wasm.Function
  integerHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerHighName) = some integerHighIdx
  integerHighAdapted : FirTalos.function sm ResidentBigNumeric.integerHighFunction = .ok integerHighFn
  integerHighFound : n.funcs[integerHighIdx]? = some integerHighFn
  oneLimbIdx : Nat
  oneLimbFn : Wasm.Function
  oneLimbAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx
  oneLimbAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok oneLimbFn
  oneLimbFound : n.funcs[oneLimbIdx]? = some oneLimbFn
  makeIntIdx : Nat
  makeIntFn : Wasm.Function
  makeIntAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIntIdx
  makeIntAdapted : FirTalos.function sm ResidentNumeric.makeIntegerFunction = .ok makeIntFn
  makeIntFound : n.funcs[makeIntIdx]? = some makeIntFn
  allocIdx : Nat
  allocFn : Wasm.Function
  allocAt : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  allocAdapted : FirTalos.function sm (allocateFunction g) = .ok allocFn
  allocFound : n.funcs[allocIdx]? = some allocFn
  bigAllocIdx : Nat
  bigAllocFn : Wasm.Function
  bigAllocAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some bigAllocIdx
  bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok bigAllocFn
  bigAllocFound : n.funcs[bigAllocIdx]? = some bigAllocFn
  oomIdx : Nat
  oomFn : Wasm.Function
  oomAt : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  oomAdapted : FirTalos.function sm (oomTrapFunction g) = .ok oomFn
  oomFound : n.funcs[oomIdx]? = some oomFn

private theorem intMulCoreInstalled_of_mem {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (hVI : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateIntegerName)
    (hIS : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerSignName)
    (hIC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerCountName)
    (hIH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerHighName)
    (hIL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerLowName)
    (hMI : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeIntegerName)
    (hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName) :
    Nonempty (IntMulCoreInstalled art.linked (translated art.linked rows) g) := by
  have kept := compiled_intArithCore_ships compiled
  have hImpNil : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    simp [translated, Wasm.Module.memIs64, frontier.memory]
  have hVC := coreCallee_trans d kept ResidentBigNumeric.validateIntegerFunction
    ResidentBigNumeric.validateCommonName (by simp [intArithBigHelpers]) hVI (by decide +kernel)
  have hNL := coreCallee_trans d kept ResidentBigNumeric.validateIntegerFunction
    ResidentBigNumeric.naturalLowName (by simp [intArithBigHelpers]) hVI (by decide +kernel)
  have hNH := coreCallee_trans d kept ResidentBigNumeric.validateIntegerFunction
    ResidentBigNumeric.naturalHighName (by simp [intArithBigHelpers]) hVI (by decide +kernel)
  have hOne := coreCallee_trans d kept ResidentNumeric.makeIntegerFunction
    ResidentNumeric.allocateOneLimbName (by simp [intArithNumericHelpers]) hMI (by decide +kernel)
  have hOomThere := coreCallee_trans d kept ResidentBigNumeric.allocateFunction
    ResidentAllocator.oomTrapName (by simp [intArithBigHelpers]) hBA (by decide +kernel)
  have hOomMem : ResidentAllocator.oomTrapFunction g ∈ art.linked.functions :=
    oomTrap_in_linked compiled d.valid frontier hOomThere
  obtain ⟨alI, alF, alAt, alAd, alIn⟩ := allocEntry_of_heapStart d frontier
  obtain ⟨oomI, oomF, oomAt, _, oomAd, oomIn⟩ := decoded_func_of_mem d hOomMem
  obtain ⟨kVC, mVC, sVC⟩ := kept ResidentBigNumeric.validateCommonFunction (by simp [intArithBigHelpers]) hVC
  obtain ⟨vcI, vcF, vcAt, vcAd, _, vcIn⟩ :=
    coreEntry_of_ret d kept ResidentBigNumeric.validateCommonFunction (by simp [intArithBigHelpers]) rfl hVC
  obtain ⟨kNL, mNL, sNL⟩ := kept ResidentBigNumeric.naturalLowFunction (by simp [intArithBigHelpers]) hNL
  obtain ⟨nlI, nlF, nlAt, nlAd, _, nlIn⟩ :=
    helperEntry_of_adapt d mNL sNL
      (by rw [exact_of_same_limb d.valid mNL sNL (.inl rfl)]; exact fun _ h => h)
  obtain ⟨kNH, mNH, sNH⟩ := kept ResidentBigNumeric.naturalHighFunction (by simp [intArithBigHelpers]) hNH
  obtain ⟨nhI, nhF, nhAt, nhAd, _, nhIn⟩ :=
    helperEntry_of_adapt d mNH sNH
      (by rw [exact_of_same_limb d.valid mNH sNH (.inr (.inl rfl))]; exact fun _ h => h)
  obtain ⟨kVI, mVI, sVI⟩ := kept ResidentBigNumeric.validateIntegerFunction (by simp [intArithBigHelpers]) hVI
  obtain ⟨viI, viF, viAt, viAd, _, viIn⟩ :=
    helperEntry_of_adapt d mVI sVI
      (by rw [exact_of_same_validate d.valid d.closed mVI sVI mVC sVC (.inr rfl)]; exact fun _ h => h)
  obtain ⟨isI, isF, isAt, isAd, _, isIn⟩ :=
    coreEntry_of_noLocals d kept ResidentBigNumeric.integerSignFunction (by simp [intArithBigHelpers]) rfl hIS
  obtain ⟨icI, icF, icAt, icAd, _, icIn⟩ :=
    coreEntry_of_noLocals d kept ResidentBigNumeric.integerCountFunction (by simp [intArithBigHelpers]) rfl hIC
  obtain ⟨kIL, mIL, sIL⟩ := kept ResidentBigNumeric.integerLowFunction (by simp [intArithBigHelpers]) hIL
  obtain ⟨ilI, ilF, ilAt, ilAd, _, ilIn⟩ :=
    helperEntry_of_adapt d mIL sIL
      (by rw [exact_of_same_limb d.valid mIL sIL (.inr (.inr (.inl rfl)))]; exact fun _ h => h)
  obtain ⟨kIH, mIH, sIH⟩ := kept ResidentBigNumeric.integerHighFunction (by simp [intArithBigHelpers]) hIH
  obtain ⟨ihI, ihF, ihAt, ihAd, _, ihIn⟩ :=
    helperEntry_of_adapt d mIH sIH
      (by rw [exact_of_same_limb d.valid mIH sIH (.inr (.inr (.inr rfl)))]; exact fun _ h => h)
  obtain ⟨oI, oF, oAt, oAd, _, oIn⟩ :=
    coreEntry_of_ret d kept ResidentNumeric.allocateOneLimbFunction (by simp [intArithNumericHelpers]) rfl hOne
  obtain ⟨miI, miF, miAt, miAd, _, miIn⟩ :=
    coreEntry_of_noLocals d kept ResidentNumeric.makeIntegerFunction (by simp [intArithNumericHelpers]) rfl hMI
  obtain ⟨baI, baF, baAt, baAd, _, baIn⟩ :=
    coreEntry_of_ret d kept ResidentBigNumeric.allocateFunction (by simp [intArithBigHelpers]) rfl hBA
  rw [hImpNil] at vcIn nlIn nhIn viIn isIn icIn ilIn ihIn oIn miIn baIn
  exact ⟨{
    closed := hImpNil, memory32 := hMem32,
    validateCommonIdx := vcI, validateCommonFn := vcF, validateCommonAt := vcAt,
    validateCommonAdapted := vcAd, validateCommonFound := by simpa using vcIn,
    naturalLowIdx := nlI, naturalLowFn := nlF, naturalLowAt := nlAt,
    naturalLowAdapted := nlAd, naturalLowFound := by simpa using nlIn,
    naturalHighIdx := nhI, naturalHighFn := nhF, naturalHighAt := nhAt,
    naturalHighAdapted := nhAd, naturalHighFound := by simpa using nhIn,
    validateIntIdx := viI, validateIntFn := viF, validateIntAt := viAt,
    validateIntAdapted := viAd, validateIntFound := by simpa using viIn,
    integerSignIdx := isI, integerSignFn := isF, integerSignAt := isAt,
    integerSignAdapted := isAd, integerSignFound := by simpa using isIn,
    integerCountIdx := icI, integerCountFn := icF, integerCountAt := icAt,
    integerCountAdapted := icAd, integerCountFound := by simpa using icIn,
    integerLowIdx := ilI, integerLowFn := ilF, integerLowAt := ilAt,
    integerLowAdapted := ilAd, integerLowFound := by simpa using ilIn,
    integerHighIdx := ihI, integerHighFn := ihF, integerHighAt := ihAt,
    integerHighAdapted := ihAd, integerHighFound := by simpa using ihIn,
    oneLimbIdx := oI, oneLimbFn := oF, oneLimbAt := oAt,
    oneLimbAdapted := oAd, oneLimbFound := by simpa using oIn,
    makeIntIdx := miI, makeIntFn := miF, makeIntAt := miAt,
    makeIntAdapted := miAd, makeIntFound := by simpa using miIn,
    allocIdx := alI, allocFn := alF, allocAt := alAt,
    allocAdapted := alAd, allocFound := alIn,
    bigAllocIdx := baI, bigAllocFn := baF, bigAllocAt := baAt,
    bigAllocAdapted := baAd, bigAllocFound := by simpa using baIn,
    oomIdx := oomI, oomFn := oomF, oomAt := oomAt,
    oomAdapted := oomAd, oomFound := oomIn }⟩

private theorem IntMulCoreInstalled.integerSign_runs {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntMulCoreInstalled sm n g) {t : MemoryState} {b : Store Unit}
    {word : UInt32} {i : Int} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : IntWordRel t word i) :
    Wasm.TerminatesWith {} n inst.integerSignIdx b (.i32 word :: tail)
      (fun final values => final = b ∧ values = .i32 (integerSign i) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature inst.integerSignAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact
    inst.integerSignAdapted instructions_integerSign
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.integerSignFound)
  rw [hBody]
  have hP : inst.integerSignFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : inst.integerSignFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : inst.integerSignFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    integerSignProgram, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases rel with
  | immediate i small =>
    apply Wasm.wp_iff_cons rfl
    rw [immediate_word_odd _ (smallInt_bound i), ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
    rw [show (31 % 32 : UInt32) = 31 from rfl, immediate_int_sign i small]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr i hdr adm =>
    obtain ⟨hHeap, _, _, hMin, _, hExt⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead
    have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
      ResidentBigNumeric.heapWord_selected addr hHeap
    obtain ⟨hBnd, hRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel
      (by omega) (by decide) adm.rawHeader.readAux2
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hBnd), hRd, adm.sign]
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

private theorem IntMulCoreInstalled.integerCount_runs {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntMulCoreInstalled sm n g) {t : MemoryState} {b : Store Unit}
    {word : UInt32} {i : Int} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : IntWordRel t word i) :
    Wasm.TerminatesWith {} n inst.integerCountIdx b (.i32 word :: tail)
      (fun final values =>
        final = b ∧ values = .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude i)).length) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature inst.integerCountAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact
    inst.integerCountAdapted instructions_integerCount
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.integerCountFound)
  rw [hBody]
  have hP : inst.integerCountFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : inst.integerCountFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : inst.integerCountFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [integerCountProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases rel with
  | immediate i small =>
    have hLen : (naturalLimbs (integerMagnitude i)).length = 1 := by
      rw [immediate_int_limbs i small]; rfl
    apply Wasm.wp_iff_cons rfl
    rw [immediate_word_odd _ (smallInt_bound i), ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, hLen]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr i hdr adm =>
    obtain ⟨hHeap, _, _, hMin, _, hExt⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead
    have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
      ResidentBigNumeric.heapWord_selected addr hHeap
    obtain ⟨hBnd, hRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel
      (by omega) (by decide) adm.rawHeader.readAux1
    have hAux : hdr.aux1 = UInt32.ofNat (naturalLimbs (integerMagnitude i)).length := by
      apply UInt32.toNat_inj.mp
      rw [adm.limbCount]
      exact (UInt32.toNat_ofNat_of_lt' (by rw [← adm.limbCount]; exact hdr.aux1.toBitVec.isLt)).symm
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hBnd), hRd, hAux]
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

private theorem IntMulCoreInstalled.integerLimb_runs {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntMulCoreInstalled sm n g) {t : MemoryState} {b : Store Unit}
    {word idx : UInt32} {i : Int} {limb : UInt64}
    {part : ResidentBigNumeric.NaturalLimbPart} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : IntWordRel t word i)
    (hAt : (naturalLimbs (integerMagnitude i))[idx.toNat]? = some limb) :
    Wasm.TerminatesWith {} n
      (match part with | .low => inst.integerLowIdx | .high => inst.integerHighIdx) b
      (.i32 idx :: .i32 word :: tail)
      (fun final values =>
        final = b ∧ values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
  have hCommon : ∀ (fnIdx : Nat) (fn : Wasm.Function)
      (adapted : FirTalos.function sm (integerLimbSourceFn part) = .ok fn)
      (found : n.funcs[fnIdx]? = some fn),
      Wasm.TerminatesWith {} n fnIdx b (.i32 idx :: .i32 word :: tail)
        (fun final values =>
          final = b ∧ values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
    intro fnIdx fn adapted found
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature adapted
    have hBody := ResidentPrimitives.adaptedFunction_body_of_exact adapted (instructions_integerLimb part)
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at
      (notImport_of_closed inst.closed _) (found_of_closed inst.closed found)
    rw [hBody]
    have hP : fn.params.length = 2 := by rw [paramsEq]; cases part <;> rfl
    have hL : fn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; cases part <;> rfl
    have hR : fn.results.length = 1 := by rw [resultsEq]; cases part <;> rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, integerLimbProgram,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
    cases rel with
    | immediate i small =>
      rw [immediate_int_limbs i small] at hAt
      cases hIdxN : idx.toNat with
      | succ k => simp [hIdxN] at hAt
      | zero =>
        simp only [hIdxN, List.getElem?_cons_zero, Option.some.injEq] at hAt
        subst limb
        have hIdx0 : idx = 0 := UInt32.toNat_inj.mp hIdxN
        subst hIdx0
        have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true small
        have hMagLt : integerMagnitude i < UInt32.size := by
          cases i with
          | ofNat m => rw [Int.ofNat_eq_natCast] at hRange; simp [integerMagnitude, UInt32.size]; omega
          | negSucc m => rw [Int.negSucc_eq] at hRange; simp [integerMagnitude, UInt32.size]; omega
        have hMagLt64 : integerMagnitude i < UInt64.size := by
          cases i with
          | ofNat m => rw [Int.ofNat_eq_natCast] at hRange; simp [integerMagnitude, UInt64.size]; omega
          | negSucc m => rw [Int.negSucc_eq] at hRange; simp [integerMagnitude, UInt64.size]; omega
        apply Wasm.wp_iff_cons rfl
        rw [immediate_word_odd _ (smallInt_bound i), ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left rfl, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        cases part with
        | low =>
          have hLowEq : limbLow (UInt64.ofNat (integerMagnitude i)) = UInt32.ofNat (integerMagnitude i) := by
            unfold limbLow; apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hMagLt64,
              UInt32.toNat_ofNat_of_lt' hMagLt, Nat.mod_eq_of_lt hMagLt]
          have hMagEq := immediate_int_magnitude i small
          dsimp only at hMagEq
          simp only [integerImmediateLimbProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.length_cons, Nat.zero_lt_succ, ite_true,
            List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
          apply Wasm.wp_iff_cons rfl
          by_cases hLt : UInt32.ofNat (Word32.encodeImmediate
              (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)).value < 2147483648
          · rw [ite_eq_left hLt] at hMagEq ⊢
            rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
            simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
              Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
              Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
            rw [show (1 % 32 : UInt32) = 1 from rfl, hMagEq, ← hLowEq]
            simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
          · rw [ite_eq_right hLt] at hMagEq ⊢
            rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
            simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
              List.length_cons, Nat.zero_lt_succ, ite_true,
              List.getElem?_cons_zero, Wasm.wp_sub_cons, Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
            rw [show (1 % 32 : UInt32) = 1 from rfl, hMagEq, ← hLowEq]
            simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
        | high =>
          have hHighEq : limbHigh (UInt64.ofNat (integerMagnitude i)) = 0 := by
            unfold limbHigh; apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hMagLt64]
            change ((integerMagnitude i >>> (32 % 64)) % 2 ^ 32) = 0
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show integerMagnitude i < 2 ^ 32 from hMagLt)]
          simp only [integerImmediateLimbProgram, Wasm.wp_const_cons, Wasm.wp_ret_cons, hHighEq]
          simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
    | heap addr i hdr adm =>
      have hRd64 := adm.limbAt idx.toNat limb hAt
      have ⟨hRdLo, hRdHi, hBnd⟩ := readUInt64_to_parts hRd64
      have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead).1
      have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
        ResidentBigNumeric.heapWord_selected addr hHeap
      let baseAddress := addr.value + headerBytes + 8 * idx.toNat
      have hBaseLt : baseAddress < UInt32.size := by
        have hSizeLe := memRel.size_le
        dsimp [baseAddress]; simp only [naturalLimbBytes] at hBnd; omega
      have hBaseWord :
          ResidentPrimitives.scale8Word idx + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
          UInt32.ofNat baseAddress := by
        simpa [baseAddress] using ResidentBigNumeric.limbBaseAddress_eq_ofNat addr idx
      have hBaseToNat :
          (ResidentPrimitives.scale8Word idx +
            (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat = baseAddress := by
        rw [hBaseWord]; exact UInt32.toNat_ofNat_of_lt' hBaseLt
      have hMemSize : t.memory.size = b.mem.pages * 65536 := by
        simpa [wasmPageBytes] using memRel.size_eq
      have hInBnd :
          ¬((ResidentPrimitives.scale8Word idx +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat +
            (ResidentBigNumeric.byteOffset part).toNat + 4 > b.mem.pages * 65536) := by
        rw [hBaseToNat, ← hMemSize]
        dsimp [baseAddress]; simp only [naturalLimbBytes] at hBnd
        cases part <;> simp [ResidentBigNumeric.byteOffset] <;> omega
      have hTargetRd :
          b.mem.read32
            (ResidentPrimitives.scale8Word idx +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) +
              ResidentBigNumeric.byteOffset part) =
            (match part with | .low => limbLow limb | .high => limbHigh limb) := by
        let cAddr := baseAddress + (ResidentBigNumeric.byteOffset part).toNat
        have cIn : cAddr + 3 < t.memory.size := by
          dsimp [cAddr, baseAddress]; simp only [naturalLimbBytes] at hBnd
          cases part <;> simp [ResidentBigNumeric.byteOffset] <;> omega
        have hTr := memRel.readUInt32_eq_read32 cIn
        have hAddrEq : UInt32.ofNat cAddr =
            ResidentPrimitives.scale8Word idx +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) +
              ResidentBigNumeric.byteOffset part := by
          apply UInt32.toNat_inj.mp
          have hCLt : cAddr < UInt32.size := by have := memRel.size_le; omega
          rw [UInt32.toNat_ofNat_of_lt' hCLt, UInt32.toNat_add, hBaseToNat]
          exact (Nat.mod_eq_of_lt (by simpa [cAddr] using hCLt)).symm
        rw [← hAddrEq]
        cases part with
        | low =>
          have hRd : t.memory.readUInt32 cAddr = .ok (limbLow limb) := by
            simpa [cAddr, baseAddress, ResidentBigNumeric.byteOffset, naturalLimbBytes] using hRdLo
          rw [hRd] at hTr; exact (Except.ok.inj hTr).symm
        | high =>
          have hRd : t.memory.readUInt32 cAddr = .ok (limbHigh limb) := by
            simpa [cAddr, baseAddress, ResidentBigNumeric.byteOffset, naturalLimbBytes] using hRdHi
          rw [hRd] at hTr; exact (Except.ok.inj hTr).symm
      apply Wasm.wp_iff_cons rfl
      rw [hEven, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        ResidentBigNumeric.heapLimbProgram, ResidentPrimitives.scale8Program,
        List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons,
        Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons,
        List.length_cons, List.length_nil,
        show 0 < 2 by decide, show 1 < 2 by decide, show ¬ (2 < 2) by decide,
        show 2 < 2 + 1 by decide, show 2 - 2 = 0 by decide, ↓reduceIte,
        List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      change Wasm.wp n (.load32 (ResidentBigNumeric.byteOffset part) :: [.ret] ++ _) _ b
        { params := [.i32 (UInt32.ofNat addr.value), .i32 idx],
          locals := [.i32 (ResidentPrimitives.scale8Word idx)],
          values := [.i32 (ResidentPrimitives.scale8Word idx +
            (UInt32.ofNat headerBytes + UInt32.ofNat addr.value))] }
      simp only [List.cons_append, Wasm.wp_load32_cons, ite_eq_right hInBnd, hTargetRd, Wasm.wp_ret_cons]
      simp only [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append]
      cases part <;> exact ⟨trivial, rfl⟩
  cases part with
  | low => exact hCommon inst.integerLowIdx inst.integerLowFn inst.integerLowAdapted inst.integerLowFound
  | high => exact hCommon inst.integerHighIdx inst.integerHighFn inst.integerHighAdapted inst.integerHighFound

private theorem IntMulCoreInstalled.validateInteger_runs {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntMulCoreInstalled sm n g) {t : MemoryState} {b : Store Unit}
    {word : UInt32} {i : Int} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : IntWordRel t word i) :
    Wasm.TerminatesWith {} n inst.validateIntIdx b (.i32 word :: tail)
      (fun final values => final = b ∧ values = tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature inst.validateIntAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact inst.validateIntAdapted
    (instructions_validateInteger inst.validateCommonAt inst.naturalLowAt inst.naturalHighAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.validateIntFound)
  rw [hBody]
  have hP : inst.validateIntFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : inst.validateIntFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have hR : inst.validateIntFn.results.length = 0 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    validateIntegerProgram, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases rel with
  | immediate i small =>
    apply Wasm.wp_iff_cons rfl
    rw [immediate_word_odd _ (smallInt_bound i), ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr i hdr adm =>
    obtain ⟨hHeap, _, hLive, hMin, _, hExt⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead
    have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
      ResidentBigNumeric.heapWord_selected addr hHeap
    have hHdrIn : addr.value + headerBytes ≤ t.memory.size := by omega
    obtain ⟨hKindBnd, hKindRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readKind
    obtain ⟨hFlagsBnd, hFlagsRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readFlags
    obtain ⟨hRcBnd, hRcRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readRefCount
    obtain ⟨hAllocBnd, hAllocRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAllocationBytes
    obtain ⟨hAux0Bnd, hAux0Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux0
    obtain ⟨hAux1Bnd, hAux1Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux1
    obtain ⟨hAux2Bnd, hAux2Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux2
    obtain ⟨hAux3Bnd, hAux3Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux3
    have hAddrGe : ¬ UInt32.ofNat addr.value < UInt32.ofNat heapBase := by
      have hAddrLt : addr.value < UInt32.size := by simpa [wordModulus] using addr.isLt
      have hBaseLt : heapBase < UInt32.size := by decide
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hAddrLt, UInt32.toNat_ofNat_of_lt' hBaseLt]
      exact Nat.not_lt.mpr adm.addressBase
    have hAddrAlign : UInt32.ofNat addr.value &&& UInt32.ofNat (target.heapAlignment - 1) = 0 :=
      (heapWord_checks (bits := UInt32.ofNat addr.value) (by simpa using hHeap)).2.2
    have hLiveFlag : hdr.flags &&& liveFlag ≠ 0 := by
      cases hp : hdr.persistent <;> simp [Header.flags, hLive, hp, liveFlag]
    have hCountPos : hdr.aux1 ≠ 0 := by
      intro h0
      have hLen0 : (naturalLimbs (integerMagnitude i)).length = 0 := by
        rw [← adm.limbCount, h0]; rfl
      exact naturalLimbs_ne_nil (integerMagnitude i) (List.eq_nil_of_length_eq_zero hLen0)
    have hCountFits : hdr.aux1 < 536870908 := by
      have hSizeLe := memRel.size_le
      have hAlloc := adm.allocationBytes
      have hLen := adm.limbCount
      have hBase := adm.addressBase
      rw [UInt32.lt_iff_toNat_lt]
      change hdr.aux1.toNat < 536870908
      simp only [headerBytes, naturalLimbBytes, heapBase, UInt32.size] at hAlloc hBase hExt hSizeLe
      omega
    have hAllocExact : hdr.allocationBytes = UInt32.ofNat headerBytes +
        ResidentBigNumericAllocator.scale8Word hdr.aux1 := by
      apply UInt32.toNat_inj.mp
      have hCF : hdr.aux1.toNat < 536870908 := by simpa [UInt32.lt_iff_toNat_lt] using hCountFits
      have hS8 : (ResidentBigNumericAllocator.scale8Word hdr.aux1).toNat = 8 * hdr.aux1.toNat := by
        simp only [ResidentBigNumericAllocator.scale8Word, UInt32.toNat_add]; omega
      rw [UInt32.toNat_add, hS8, UInt32.toNat_ofNat_of_lt' (by decide), adm.allocationBytes, ← adm.limbCount]
      simp only [headerBytes, naturalLimbBytes]; omega
    have hCommonCall :
        Wasm.TerminatesWith {} n inst.validateCommonIdx b [.i32 (UInt32.ofNat addr.value)]
          (fun final values => final = b ∧ values = [.i32 hdr.aux1]) := by
      simpa using ResidentBigNumeric.terminatesWith_validateCommon_of_adapted
        (tail := []) inst.validateCommonAdapted (notImport_of_closed inst.closed _)
        (found_of_closed inst.closed inst.validateCommonFound)
        hAddrGe hAddrAlign hFlagsBnd hAux1Bnd hAllocBnd
        hFlagsRd hAux1Rd hAllocRd hLiveFlag hCountPos hCountFits hAllocExact
    obtain ⟨topLimb, hTopAt, hTopNz, hTopRd64⟩ := adm.topLimb
    have ⟨hTopLo, hTopHi, hTopBnd⟩ := readUInt64_to_parts hTopRd64
    have hLimbB : naturalLimbBytes = 8 := rfl
    rw [hLimbB] at hTopBnd
    have hSubNat : (hdr.aux1 - 1).toNat = hdr.aux1.toNat - 1 := by
      have hPos : 0 < hdr.aux1.toNat := by
        by_contra h0; exact hCountPos (UInt32.toNat_inj.mp (by change hdr.aux1.toNat = 0; omega))
      have hGe : (1 : UInt32) ≤ hdr.aux1 := by
        rw [UInt32.le_iff_toNat_le]; change 1 ≤ hdr.aux1.toNat; omega
      rw [UInt32.toNat_sub_of_le hdr.aux1 1 hGe]; rfl
    have hTopLowCall : ∀ (vs : List Wasm.Value),
        Wasm.TerminatesWith {} n inst.naturalLowIdx b
          (.i32 (hdr.aux1 - 1) :: .i32 (UInt32.ofNat addr.value) :: vs)
          (fun final values => final = b ∧ values = .i32 (limbLow topLimb) :: vs) := by
      intro vs
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .low) (tail := vs) inst.naturalLowAdapted (notImport_of_closed inst.closed _)
        (found_of_closed inst.closed inst.naturalLowFound) memRel hHeap
        (by rw [hSubNat]; change addr.value + headerBytes + 8 * (hdr.aux1.toNat - 1) + 0 + 4 ≤ t.memory.size; omega)
        (by rw [hSubNat]; simpa [ResidentBigNumeric.byteOffset, hLimbB] using hTopLo)
    have hTopHighCall : ∀ (vs : List Wasm.Value),
        Wasm.TerminatesWith {} n inst.naturalHighIdx b
          (.i32 (hdr.aux1 - 1) :: .i32 (UInt32.ofNat addr.value) :: vs)
          (fun final values => final = b ∧ values = .i32 (limbHigh topLimb) :: vs) := by
      intro vs
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .high) (tail := vs) inst.naturalHighAdapted (notImport_of_closed inst.closed _)
        (found_of_closed inst.closed inst.naturalHighFound) memRel hHeap
        (by rw [hSubNat]; change addr.value + headerBytes + 8 * (hdr.aux1.toNat - 1) + 4 + 4 ≤ t.memory.size; omega)
        (by rw [hSubNat]; simpa [ResidentBigNumeric.byteOffset, hLimbB] using hTopHi)
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw hCommonCall
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
      Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, show (1 : Nat) < 2 by decide, Nat.sub_self,
      List.set_cons_zero]
    simp only [ResidentBigNumericAllocator.trapUnlessTrueProgram,
      ResidentAllocator.trapWhenTrueProgram, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
      List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hKindBnd), hKindRd, adm.headerKind]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true,
      ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    have hOwn : (hdr.flags = liveFlag + persistentFlag ∧ hdr.refCount = 0) ∨
        (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) := by
      cases hp : hdr.persistent with
      | true => left; exact ⟨by simp [Header.flags, hp, hLive, liveFlag, persistentFlag], by simpa [hp] using adm.ownership⟩
      | false => right; exact ⟨by simp [Header.flags, hp, hLive, liveFlag], by simpa [hp] using adm.ownership⟩
    apply ResidentBigNumeric.wp_requireOrdinaryOrPersistentProgram
      (locals := ⟨[.i32 (UInt32.ofNat addr.value)], [.i32 hdr.aux1], []⟩)
      (word := UInt32.ofNat addr.value) (flags := hdr.flags) (refCount := hdr.refCount)
      (tail := []) rfl (by simpa [wasmPageBytes] using hFlagsBnd)
      (by simpa [wasmPageBytes] using hRcBnd) hFlagsRd hRcRd hOwn
    simp only [List.append_eq, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hAux0Bnd), hAux0Rd, adm.marker]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true,
      ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hAux2Bnd), hAux2Rd, adm.sign]
    simp only [Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_left (integerSign_lt_two i),
      Wasm.wp_eq_cons, ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hAux3Bnd), hAux3Rd, adm.reserved3]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte,
      Nat.sub_self, Wasm.wp_const_cons, Wasm.wp_sub_cons]
    apply Wasm.wp_call_tw (hTopLowCall [])
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self,
      Wasm.wp_sub_cons]
    apply Wasm.wp_call_tw (hTopHighCall [_])
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
    have hTopPairNz :
        ((if limbHigh topLimb = 0 then (1 : UInt32) else 0) &&&
          (if limbLow topLimb = 0 then (1 : UInt32) else 0)) = 0 := by
      by_cases hH : limbHigh topLimb = 0
      · by_cases hL : limbLow topLimb = 0
        · exfalso; exact hTopNz ((limb_eq_iff_parts topLimb 0).mpr ⟨hH, hL⟩)
        · simp [hH, hL]
      · simp [hH]
    rw [hTopPairNz, ite_eq_left rfl, ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
      Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hOne : hdr.aux1 = 1
    · rw [ite_eq_left hOne, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
        List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self,
        Wasm.wp_const_cons, Wasm.wp_sub_cons]
      apply Wasm.wp_call_tw (hTopHighCall [])
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hH0 : limbHigh topLimb = 0
      · rw [ite_eq_left hH0, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self,
          Wasm.wp_const_cons, Wasm.wp_sub_cons]
        apply Wasm.wp_call_tw (hTopLowCall [])
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero,
          Wasm.wp_load32_cons]
        rw [ite_eq_right (by simpa [wasmPageBytes] using hAux2Bnd), hAux2Rd, adm.sign]
        simp only [Wasm.wp_add_cons, Wasm.wp_ltU_cons]
        have hNotSmall : ¬ limbLow topLimb < integerSign i + 1073741824 := by
          obtain ⟨l1, hL1, hBound⟩ := adm.oneLimb_exceeds_smallInt (by rw [hOne]; rfl)
          have hEqTop : topLimb = l1 := by
            rw [hOne, hL1] at hTopAt; simpa using hTopAt.symm
          rw [hEqTop] at hH0 ⊢
          rw [UInt32.add_comm]
          exact hBound hH0
        rw [ite_eq_right hNotSmall]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
      · rw [ite_eq_right hH0, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
    · rw [ite_eq_right hOne, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

end LinkerShipping

/-! ## Section 3: Sign/Magnitude Helpers & `magnitudeTag` WP -/

section SignMagnitude

private theorem integerMagnitude_eq_natAbs (i : Int) : integerMagnitude i = i.natAbs := by
  cases i <;> rfl

private theorem integerSign_mul_of_ne_zero {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) :
    (integerSign x ^^^ integerSign y) = integerSign (x * y) := by
  simp only [integerSign]
  cases x with
  | ofNat a =>
    cases a with
    | zero => exact absurd rfl hx
    | succ a =>
      have haPos : (0 : Int) < Int.ofNat (a + 1) := Int.ofNat_lt.mpr (Nat.succ_pos a)
      cases y with
      | ofNat b =>
        cases b with
        | zero => exact absurd rfl hy
        | succ b =>
          have hPos : 0 < Int.ofNat (a + 1) * Int.ofNat (b + 1) :=
            Int.mul_pos haPos (Int.ofNat_lt.mpr (Nat.succ_pos b))
          cases hP : Int.ofNat (a + 1) * Int.ofNat (b + 1) with
          | ofNat k => dsimp only; decide
          | negSucc k => rw [hP] at hPos; exact absurd hPos (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)))
      | negSucc b =>
        have hNeg : Int.ofNat (a + 1) * Int.negSucc b < 0 :=
          Int.mul_neg_of_pos_of_neg haPos (Int.negSucc_lt_zero b)
        cases hP : Int.ofNat (a + 1) * Int.negSucc b with
        | ofNat k => rw [hP] at hNeg; exact absurd hNeg (Int.not_lt.mpr (Int.ofNat_zero_le k))
        | negSucc k => dsimp only; decide
  | negSucc a =>
    cases y with
    | ofNat b =>
      cases b with
      | zero => exact absurd rfl hy
      | succ b =>
        have hNeg : Int.negSucc a * Int.ofNat (b + 1) < 0 :=
          Int.mul_neg_of_neg_of_pos (Int.negSucc_lt_zero a) (Int.ofNat_lt.mpr (Nat.succ_pos b))
        cases hP : Int.negSucc a * Int.ofNat (b + 1) with
        | ofNat k => rw [hP] at hNeg; exact absurd hNeg (Int.not_lt.mpr (Int.ofNat_zero_le k))
        | negSucc k => dsimp only; decide
    | negSucc b =>
      have hPos : 0 < Int.negSucc a * Int.negSucc b :=
        Int.mul_pos_of_neg_of_neg (Int.negSucc_lt_zero a) (Int.negSucc_lt_zero b)
      cases hP : Int.negSucc a * Int.negSucc b with
      | ofNat k => dsimp only; decide
      | negSucc k => rw [hP] at hPos; exact absurd hPos (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)))

private theorem intWordRel_eq_one_iff {t : MemoryState} {w : UInt32} {i : Int}
    (rel : IntWordRel t w i) : w = 1 ↔ i = 0 := by
  cases rel with
  | immediate i hSmall =>
    constructor
    · intro h1
      have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true hSmall
      have hVal := congrArg UInt32.toNat h1
      have hLt := (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)).isLt
      rw [UInt32.toNat_ofNat_of_lt' hLt, UInt32.toNat_one] at hVal
      simp only [Word32.encodeImmediate, WordSize.encodeSmallIntPayload] at hVal
      cases i with
      | ofNat m =>
        rw [Int.ofNat_eq_natCast] at hRange
        have hMod : ((m : Int) % (2 ^ 31 : Int)) = (m : Int) := Int.emod_eq_of_lt (by omega) (by omega)
        simp only [Int.ofNat_eq_natCast, hMod, Int.toNat_natCast] at hVal
        have : m = 0 := by omega
        subst this; rfl
      | negSucc m =>
        rw [Int.negSucc_eq] at hRange
        have hMod : ((-((m : Int) + 1)) % (2 ^ 31 : Int)) = (2 ^ 31 : Int) - ((m : Int) + 1) := by
          have : (-((m : Int) + 1)) = ((2 ^ 31 : Int) - ((m : Int) + 1)) + (-1) * (2 ^ 31 : Int) := by ring
          rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        simp only [Int.negSucc_eq, hMod] at hVal
        have : (2 ^ 31 - ((m : Int) + 1)).toNat = 2 ^ 31 - (m + 1) := by omega
        rw [this] at hVal; omega
    · intro h0; subst h0; rfl
  | heap addr i hdr adm =>
    constructor
    · intro h1
      have hEven := ResidentBigNumeric.heapWord_selected addr
        (MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead).1
      rw [h1] at hEven; exact absurd hEven (by decide)
    · intro h0; subst h0; exact absurd (by decide : WordSize.bits32.isSmallInt 0 = true) (by rw [adm.heapBacked]; decide)

/-- `makeIntegerFunction` called with magnitude `0` (`lo = 0, hi = 0`) and ANY sign `sg ∈ {0, 1}`
returns `smallIntWord 0 = 1` with unchanged store! -/
private theorem makeInteger_zero_runs {sm : FwModule} {n : Wasm.Module}
    {idx oneLimbIdx : Nat} {gf : Wasm.Function}
    {b : Store Unit} {sg : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.makeIntegerFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hSg : sg = 0 ∨ sg = 1) :
    Wasm.TerminatesWith {} n idx b ([.i32 0, .i32 0, .i32 sg] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 1 :: tail) := by
  have hBody : gf.body = [
      .localGet 2, .const 0, .eq,
      .iff 0 0
        [.localGet 1, .const 1073741824, .localGet 0, .add, .ltU,
         .iff 0 0
           [.localGet 0,
            .iff 0 0
              [.const 1, .localGet 1, .sub, .localGet 1, .sub, .ret]
              [.localGet 1, .localGet 1, .add, .const 1, .add, .ret]]
           [.const ObjectKind.integer.code, .const liveFlag, .const 1,
            .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
            .call oneLimbIdx, .ret]]
        [.const ObjectKind.integer.code, .const liveFlag, .const 1,
         .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
         .call oneLimbIdx, .ret]] ++
      FirTalos.functionTerminal sm ResidentNumeric.makeIntegerFunction :=
    adapted_body_of_map [(ResidentNumeric.allocateOneLimbName, oneLimbIdx)] hAdapt
      (by simp [hOneCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.makeIntegerFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentNumeric.makeIntegerFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentNumeric.makeIntegerFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 0, .i32 sg] ++ tail).take gf.numParams).reverse =
      { params := [.i32 sg, .i32 0, .i32 0], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  have hLt : (0 : UInt32) < sg + 1073741824 := by rcases hSg with rfl | rfl <;> decide
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, List.length_cons, List.length_nil, show 2 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_left hLt]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil, show 0 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rcases hSg with rfl | rfl
  · rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_ret_cons,
      List.length_cons, List.length_nil, show 1 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, rfl⟩
  · rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_ret_cons,
      List.length_cons, List.length_nil, show 1 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, rfl⟩

/-- Magnitude word produced by `magnitudeTag` on any canonical `IntWordRel t w i`:
for immediate `Int` (including `-2^30`), equals `encNat i.natAbs`; for heap `Integer`, unchanged `w`. -/
private def intMagWord (w : UInt32) (i : Int) : UInt32 :=
  if WordSize.bits32.isSmallInt i = true then encNat i.natAbs else w

private theorem intMagWord_even_iff {t : MemoryState} {w : UInt32} {i : Int}
    (rel : IntWordRel t w i) :
    (1 &&& intMagWord w i) = 0 ↔ WordSize.bits32.isSmallInt i = false := by
  cases rel with
  | immediate i hSmall =>
    have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true hSmall
    have hAbsLe : i.natAbs ≤ maxImmediatePayload := by
      unfold maxImmediatePayload; omega
    have hOdd : (1 &&& encNat i.natAbs) = 1 := encNat_odd hAbsLe
    simp [intMagWord, hSmall, hOdd]
  | heap addr i hdr adm =>
    have hEven := ResidentBigNumeric.heapWord_selected addr
      (MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead).1
    simp [intMagWord, adm.heapBacked, hEven]

private theorem intMagWord_eq_self_of_heap {w : UInt32} {i : Int}
    (hBig : WordSize.bits32.isSmallInt i = false) :
    intMagWord w i = w := by
  simp [intMagWord, hBig]

private theorem readsNatural_of_intWordRel {t : MemoryState} {mem : Wasm.Mem}
    {w : UInt32} {i : Int}
    (memRel : ResidentMemoryRel t mem) (rel : IntWordRel t w i)
    (hMemFit : t.memory.size ≤ UInt32.size) :
    ReadsNatural mem (intMagWord w i) i.natAbs := by
  cases rel with
  | immediate i hSmall =>
    have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true hSmall
    have hAbsLe : i.natAbs ≤ maxImmediatePayload := by
      unfold maxImmediatePayload; omega
    exact Or.inl ⟨hAbsLe, by simp [intMagWord, hSmall]⟩
  | heap addr i hdr adm =>
    rw [intMagWord_eq_self_of_heap adm.heapBacked]
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead
    have hExt := hFacts.2.2.2.2.2
    rw [adm.allocationBytes, integerMagnitude_eq_natAbs] at hExt
    have hFit : addr.value + headerBytes + naturalLimbBytes * (naturalLimbs i.natAbs).length ≤ UInt32.size := by
      omega
    have hEven : (1 &&& UInt32.ofNat addr.value) = 0 :=
      ResidentBigNumeric.heapWord_selected addr hFacts.1
    have hVal : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' addr.isLt
    have hReadLimb : ∀ l < (naturalLimbs i.natAbs).length,
        t.memory.readUInt64 (addr.value + headerBytes + naturalLimbBytes * l) =
          .ok (UInt64.ofNat (natLimb64 i.natAbs l)) := by
      intro l hl
      have hAt : (naturalLimbs (integerMagnitude i))[l]? = some (UInt64.ofNat (natLimb64 i.natAbs l)) := by
        rw [integerMagnitude_eq_natAbs]
        have hEq : (naturalLimbs i.natAbs)[l]? = some ((naturalLimbs i.natAbs)[l]'hl) :=
          List.getElem?_eq_getElem hl
        rw [hEq]; congr 1
        apply UInt64.toNat_inj.mp
        have hNL := naturalLimbAt_toNat i.natAbs l
        have hAtDef : naturalLimbAt i.natAbs l = (naturalLimbs i.natAbs)[l]'hl := by
          unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, hEq, Option.getD_some]
        rw [← hAtDef, hNL]
        have h64 : UInt64.size = 2 ^ 64 := rfl
        have hPow : UInt64.size ^ l = 2 ^ (64 * l) := by rw [h64, ← Nat.pow_mul]
        rw [hPow, UInt64.toNat_ofNat_of_lt' (by
          rw [h64]; exact Nat.mod_lt _ (by decide))]
        rfl
      exact adm.limbAt l _ hAt
    refine Or.inr ⟨trivial, hEven, by rw [hVal]; exact hFit, ?_, ?_⟩
    · intro l hl
      have hRd64 := hReadLimb l hl
      have hAddr : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l)).toNat =
          addr.value + headerBytes + 8 * l := by
        have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
        have hU : UInt32.size = 4294967296 := rfl
        rw [← UInt32.ofNat_add, ← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' (by
          rw [hB, hL] at hFit; rw [hB, hU]; omega)]
      have hIn : addr.value + headerBytes + 8 * l + 8 ≤ mem.pages * wasmPageBytes := by
        rw [← memRel.size_eq]
        have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
        rw [hB, hL] at hExt; rw [hB]; omega
      have hEq64 : mem.read64 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l)) =
          UInt64.ofNat (natLimb64 i.natAbs l) := by
        have hM := memRel.readUInt64_eq_read64 (address := addr.value + headerBytes + naturalLimbBytes * l) (by
          have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
          rw [hB, hL] at hExt ⊢; omega)
        rw [hRd64] at hM
        have hEq := Except.ok.inj hM
        have hAE : UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l) =
            UInt32.ofNat (addr.value + headerBytes + naturalLimbBytes * l) := by
          rw [← UInt32.ofNat_add, ← UInt32.ofNat_add]; rfl
        rw [hAE]; exact hEq.symm
      exact ⟨by rw [hVal]; exact hAddr, by rw [hAddr]; exact hIn, hEq64⟩
    · intro d hd
      set l := d / 2
      have hl : l < (naturalLimbs i.natAbs).length := by omega
      have hRd64 := hReadLimb l hl
      have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
      have hU : UInt32.size = 4294967296 := rfl
      have hAddr : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * d)).toNat =
          addr.value + headerBytes + 4 * d := by
        rw [← UInt32.ofNat_add, ← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' (by
          rw [hB, hL] at hFit; rw [hB, hU]; omega)]
      have hIn : addr.value + headerBytes + 4 * d + 4 ≤ mem.pages * wasmPageBytes := by
        rw [← memRel.size_eq]; rw [hB, hL] at hExt; rw [hB]; omega
      have hRd64M : mem.read64 (UInt32.ofNat (addr.value + headerBytes + naturalLimbBytes * l)) =
          UInt64.ofNat (natLimb64 i.natAbs l) := by
        have hM := memRel.readUInt64_eq_read64 (address := addr.value + headerBytes + naturalLimbBytes * l) (by
          rw [hB, hL] at hExt ⊢; omega)
        rw [hRd64] at hM; exact (Except.ok.inj hM).symm
      have hBaseAddr : UInt32.ofNat (addr.value + headerBytes + naturalLimbBytes * l) =
          UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l) := by
        rw [← UInt32.ofNat_add, ← UInt32.ofNat_add]; rfl
      have hOrDisj : ∀ (x y s : Nat), x < 2 ^ s → (x ||| (y * 2 ^ s)) = x + y * 2 ^ s := by
        intro x y s hx
        rw [Nat.or_comm]
        have := Nat.shiftLeft_add_eq_or_of_lt (a := y) hx
        rw [Nat.shiftLeft_eq] at this; omega
      have hSh64 : ∀ (x : UInt8) (s : UInt64), s.toNat < 57 →
          (x.toUInt64 <<< s).toNat = x.toNat * 2 ^ s.toNat := by
        intro x s hs
        rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
          Nat.mod_eq_of_lt (show s.toNat < 64 by omega), Nat.shiftLeft_eq]
        have hLt : x.toNat < 256 := x.toNat_lt
        have hPow : 2 ^ s.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
        have hMul : x.toNat * 2 ^ s.toNat ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) hPow
        exact Nat.mod_eq_of_lt (by omega)
      have hSh32 : ∀ (x : UInt8) (s : UInt32), s.toNat < 25 →
          (x.toUInt32 <<< s).toNat = x.toNat * 2 ^ s.toNat := by
        intro x s hs
        rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
          Nat.mod_eq_of_lt (show s.toNat < 32 by omega), Nat.shiftLeft_eq]
        have hLt : x.toNat < 256 := x.toNat_lt
        have hPow : 2 ^ s.toNat ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
        have hMul : x.toNat * 2 ^ s.toNat ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) hPow
        exact Nat.mod_eq_of_lt (by omega)
      have hRead32Of64 : ∀ (m : Wasm.Mem) (p : UInt32),
          p.toNat + 8 ≤ UInt32.size →
          m.read32 p = (m.read64 p).toUInt32 ∧
          m.read32 (p + 4) = ((m.read64 p) >>> (32 : UInt64)).toUInt32 := by
        intro m p hp
        have hP4 : (p + 4).toNat = p.toNat + 4 := by
          rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
        constructor
        · symm
          have hPack : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8),
              (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
               (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)).toUInt32 =
              b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) := by
            intro b0 b1 b2 b3 b4 b5 b6 b7
            apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32]
            repeat rw [UInt64.toNat_or]
            repeat rw [UInt32.toNat_or]
            rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt32,
              hSh64 b1 8 (by decide), hSh64 b2 16 (by decide), hSh64 b3 24 (by decide),
              hSh64 b4 32 (by decide), hSh64 b5 40 (by decide), hSh64 b6 48 (by decide), hSh64 b7 56 (by decide),
              hSh32 b1 8 (by decide), hSh32 b2 16 (by decide), hSh32 b3 24 (by decide)]
            have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
            have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
            change (b0.toNat ||| b1.toNat * 2 ^ 8 ||| b2.toNat * 2 ^ 16 ||| b3.toNat * 2 ^ 24 |||
              b4.toNat * 2 ^ 32 ||| b5.toNat * 2 ^ 40 ||| b6.toNat * 2 ^ 48 ||| b7.toNat * 2 ^ 56) % 2 ^ 32 =
              (b0.toNat ||| b1.toNat * 2 ^ 8 ||| b2.toNat * 2 ^ 16 ||| b3.toNat * 2 ^ 24)
            rw [hOrDisj b0.toNat b1.toNat 8 (by omega),
                hOrDisj _ b2.toNat 16 (by omega),
                hOrDisj _ b3.toNat 24 (by omega),
                hOrDisj _ b4.toNat 32 (by omega),
                hOrDisj _ b5.toNat 40 (by omega),
                hOrDisj _ b6.toNat 48 (by omega),
                hOrDisj _ b7.toNat 56 (by omega)]
            have hHighEq :
                b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
                b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 =
                (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24) +
                2 ^ 32 * (b4.toNat + b5.toNat * 2 ^ 8 + b6.toNat * 2 ^ 16 + b7.toNat * 2 ^ 24) := by omega
            rw [hHighEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          exact hPack ..
        · symm
          have hPack : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8),
              ((b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
               (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) >>> 32).toUInt32 =
              b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24) := by
            intro b0 b1 b2 b3 b4 b5 b6 b7
            apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
            repeat rw [UInt64.toNat_or]
            repeat rw [UInt32.toNat_or]
            rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt32,
              hSh64 b1 8 (by decide), hSh64 b2 16 (by decide), hSh64 b3 24 (by decide),
              hSh64 b4 32 (by decide), hSh64 b5 40 (by decide), hSh64 b6 48 (by decide), hSh64 b7 56 (by decide),
              hSh32 b5 8 (by decide), hSh32 b6 16 (by decide), hSh32 b7 24 (by decide)]
            have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
            have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
            change ((b0.toNat ||| b1.toNat * 2 ^ 8 ||| b2.toNat * 2 ^ 16 ||| b3.toNat * 2 ^ 24 |||
              b4.toNat * 2 ^ 32 ||| b5.toNat * 2 ^ 40 ||| b6.toNat * 2 ^ 48 ||| b7.toNat * 2 ^ 56) >>> (32 % 64)) % 2 ^ 32 =
              (b4.toNat ||| b5.toNat * 2 ^ 8 ||| b6.toNat * 2 ^ 16 ||| b7.toNat * 2 ^ 24)
            rw [hOrDisj b0.toNat b1.toNat 8 (by omega),
                hOrDisj _ b2.toNat 16 (by omega),
                hOrDisj _ b3.toNat 24 (by omega),
                hOrDisj _ b4.toNat 32 (by omega),
                hOrDisj _ b5.toNat 40 (by omega),
                hOrDisj _ b6.toNat 48 (by omega),
                hOrDisj _ b7.toNat 56 (by omega),
                hOrDisj b4.toNat b5.toNat 8 (by omega),
                hOrDisj _ b6.toNat 16 (by omega),
                hOrDisj _ b7.toNat 24 (by omega)]
            have hHighEq :
                b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
                b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 =
                (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24) +
                2 ^ 32 * (b4.toNat + b5.toNat * 2 ^ 8 + b6.toNat * 2 ^ 16 + b7.toNat * 2 ^ 24) := by omega
            rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow, hHighEq,
              Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32),
              Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          unfold Wasm.Mem.read64 Wasm.Mem.read32
          simp only [hP4, Nat.add_assoc]
          exact hPack ..
      have hFit64 : (UInt32.ofNat (addr.value + headerBytes + naturalLimbBytes * l)).toNat + 8 ≤ UInt32.size := by
        rw [UInt32.toNat_ofNat_of_lt' (by rw [hB, hL] at hFit; rw [hB, hL, hU]; omega)]
        rw [hB, hL] at hFit ⊢; omega
      obtain ⟨hLo32, hHi32⟩ := hRead32Of64 mem _ hFit64
      rw [hRd64M] at hLo32 hHi32
      have hNatLimbLt : natLimb64 i.natAbs l < UInt64.size := by
        unfold natLimb64; exact Nat.mod_lt _ (by decide)
      refine ⟨by rw [hVal]; exact hAddr, by rw [hAddr]; exact hIn, ?_⟩
      by_cases hEvenD : d % 2 = 0
      · have hD2 : 4 * d = 8 * l := by omega
        have hPtrEq : UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * d) =
            UInt32.ofNat (addr.value + headerBytes + naturalLimbBytes * l) := by
          rw [hBaseAddr, hD2]
        rw [hPtrEq, hLo32]
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hNatLimbLt,
          UInt32.toNat_ofNat_of_lt' (by unfold natDigit32; exact Nat.mod_lt _ (by decide))]
        unfold natLimb64 natDigit32
        have hDEq : 32 * d = 64 * l := by omega
        rw [hDEq, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_left_mod]
      · have hD2 : 4 * d = 8 * l + 4 := by omega
        have hPtrEq : UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * d) =
            UInt32.ofNat (addr.value + headerBytes + naturalLimbBytes * l) + 4 := by
          rw [hBaseAddr, hD2, show UInt32.ofNat (8 * l + 4) = UInt32.ofNat (8 * l) + 4 from by
            rw [show (4 : UInt32) = UInt32.ofNat 4 from rfl, ← UInt32.ofNat_add]]
          simp only [UInt32.add_assoc]
        rw [hPtrEq, hHi32]
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hNatLimbLt,
          show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by decide : 32 < 64),
          Nat.shiftRight_eq_div_pow,
          UInt32.toNat_ofNat_of_lt' (by unfold natDigit32; exact Nat.mod_lt _ (by decide))]
        unfold natLimb64 natDigit32
        have hDEq : 32 * d = 64 * l + 32 := by omega
        rw [hDEq, Nat.pow_add, ← Nat.div_div_eq_div_mul,
          show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide,
          Nat.mod_mul_right_div_self,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]

private def intMulMagTagProg (arg : Nat) : Wasm.Program := [
  .localGet arg, .const 31, .shrU,
  .localGet arg, .and,
  .iff 0 0 [.const 2, .localGet arg, .sub, .extendUI32, .wrapI64, .localSet arg] []]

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

private theorem wp_intMulMagTag {n : Wasm.Module} {b : Store Unit} {ls : Wasm.Locals}
    {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {t : MemoryState} {w : UInt32} {i : Int} {argIdx : Nat}
    (hP : ls.params.length = 2) (hArgLt : argIdx < 2) (hVals : ls.values = [])
    (hGet : ls.get argIdx = some (.i32 w))
    (hRel : IntWordRel t w i)
    (hCont : ∀ ls' : Wasm.Locals,
      ls'.params.length = 2 → ls'.locals = ls.locals → ls'.values = [] →
      ls'.get argIdx = some (.i32 (intMagWord w i)) →
      (∀ idx, idx ≠ argIdx → ls'.get idx = ls.get idx) →
      Wasm.wp n rest Q b ls' {}) :
    Wasm.wp n (intMulMagTagProg argIdx ++ rest) Q b ls {} := by
  have hLsId : ({ ls with values := [] } : Wasm.Locals) = ls := by
    cases ls; simp at hVals; subst hVals; rfl
  simp only [intMulMagTagProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    locals_get_mk, hGet, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    show (31 % 32 : UInt32) = 31 from rfl, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  cases hRel with
  | immediate i hSmall =>
    have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true hSmall
    have hSign := immediate_int_sign i hSmall
    have hOdd := immediate_word_odd _ (smallInt_bound i)
    cases i with
    | ofNat m =>
      have hShr0 : UInt32.ofNat (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload (Int.ofNat m))
          (smallInt_bound (Int.ofNat m))).value >>> 31 = 0 := by
        simpa [integerSign] using hSign
      rw [hShr0, UInt32.and_zero, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, hVals, List.nil_append, hLsId]
      have hEncEq : intMagWord (UInt32.ofNat (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload (Int.ofNat m))
            (smallInt_bound (Int.ofNat m))).value) (Int.ofNat m) =
          UInt32.ofNat (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload (Int.ofNat m))
            (smallInt_bound (Int.ofNat m))).value := by
        simp only [intMagWord, hSmall, ↓reduceIte, encNat,
          Word32.encodeImmediate, WordSize.encodeSmallIntPayload]
        rw [Int.ofNat_eq_natCast] at hRange
        have hMod : ((m : Int) % (2 ^ 31 : Int)) = (m : Int) := Int.emod_eq_of_lt (by omega) (by omega)
        simp only [Int.ofNat_eq_natCast, hMod, Int.toNat_natCast, Int.natAbs_natCast]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat_of_lt' (by change 2 * m + 1 < 4294967296; omega),
          UInt32.toNat_ofNat_of_lt' (by change m * 2 + 1 < 4294967296; omega)]
        omega
      rw [hEncEq] at hCont
      exact hCont ls hP rfl hVals hGet (fun _ _ => rfl)
    | negSucc m =>
      have hShr1 : UInt32.ofNat (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload (Int.negSucc m))
          (smallInt_bound (Int.negSucc m))).value >>> 31 = 1 := by
        simpa [integerSign, Int.negSucc_lt_zero] using hSign
      rw [hShr1, UInt32.and_comm _ 1, hOdd, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      have hSub2 : (2 : UInt32) - UInt32.ofNat (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload (Int.negSucc m))
            (smallInt_bound (Int.negSucc m))).value =
          intMagWord (UInt32.ofNat (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload (Int.negSucc m))
            (smallInt_bound (Int.negSucc m))).value) (Int.negSucc m) := by
        rw [Int.negSucc_eq] at hRange
        simp only [intMagWord, hSmall, ↓reduceIte, Int.natAbs_negSucc, encNat,
          Word32.encodeImmediate, WordSize.encodeSmallIntPayload]
        have hMod : ((-((m : Int) + 1)) % (2 ^ 31 : Int)) = (2 ^ 31 : Int) - ((m : Int) + 1) := by
          have : (-((m : Int) + 1)) = ((2 ^ 31 : Int) - ((m : Int) + 1)) + (-1) * (2 ^ 31 : Int) := by ring
          rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        simp only [Int.negSucc_eq, hMod]
        have hToNat : ((2 ^ 31 : Int) - ((m : Int) + 1)).toNat = 2 ^ 31 - (m + 1) := by omega
        rw [hToNat]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub,
          UInt32.toNat_ofNat_of_lt' (by change (2 ^ 31 - (m + 1)) * 2 + 1 < 4294967296; omega),
          UInt32.toNat_ofNat_of_lt' (by change 2 * (m + 1) + 1 < 4294967296; omega)]
        have h2 : (2 : UInt32).toNat = 2 := rfl
        rw [h2]; omega
      let wMag := intMagWord (UInt32.ofNat (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload (Int.negSucc m))
        (smallInt_bound (Int.negSucc m))).value) (Int.negSucc m)
      let ls' : Wasm.Locals := { ls with params := ls.params.set argIdx (.i32 wMag) }
      have hSet : ({ ls with values := [.i32 wMag] } : Wasm.Locals).set? argIdx (.i32 wMag) =
          some { ls' with values := [.i32 wMag] } := by
        simp [Wasm.Locals.set?, hP, hArgLt, ls']
      simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_mk, hGet, Wasm.wp_sub_cons,
        hSub2, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_extend_wrap_eq,
        Wasm.wp_localSet_cons, hVals]
      rw [hSet]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      have hLs'Id : ({ ls' with values := [] } : Wasm.Locals) = ls' := by
        dsimp only [ls']; cases ls; simp at hVals; subst hVals; rfl
      rw [hLs'Id]
      refine hCont ls' (by simp [ls', hP]) rfl hVals ?_ ?_
      · simp [ls', Wasm.Locals.get, hP, hArgLt, wMag]
      · intro idx hNe
        simp only [ls', Wasm.Locals.get, List.length_set, hP]
        by_cases hi : idx < 2
        · simp [hi, List.getElem?_set_ne hNe.symm]
        · simp [hi]
  | heap addr i hdr adm =>
    have hEven := ResidentBigNumeric.heapWord_selected addr
      (MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead).1
    have hAnd0 : UInt32.ofNat addr.value &&& (UInt32.ofNat addr.value >>> 31) = 0 := by
      have hShrLe : (UInt32.ofNat addr.value >>> 31) = 0 ∨ (UInt32.ofNat addr.value >>> 31) = 1 := by
        have hLt2 : (UInt32.ofNat addr.value >>> 31).toNat < 2 := by
          rw [UInt32.toNat_shiftRight, show (31 : UInt32).toNat % 32 = 31 from rfl,
            Nat.shiftRight_eq_div_pow]
          have := (UInt32.ofNat addr.value).toNat_lt; change _ < 2 ^ 32 at this; omega
        by_cases h0 : (UInt32.ofNat addr.value >>> 31).toNat = 0
        · left; exact UInt32.toNat_inj.mp h0
        · right; exact UInt32.toNat_inj.mp (by rw [UInt32.toNat_one]; omega)
      rcases hShrLe with h0 | h1
      · rw [h0]; exact UInt32.and_zero
      · rw [h1, UInt32.and_comm]; exact hEven
    rw [hAnd0, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, hVals, List.nil_append, hLsId]
    rw [intMagWord_eq_self_of_heap adm.heapBacked] at hCont
    exact hCont ls hP rfl hVals hGet (fun _ _ => rfl)

end SignMagnitude

/-! ## Section 4: Adapted Wasm Program & Complete Refinement (`intMul_allocating_refines`) -/

section WasmRefinement

private def intMulFinishSignedLimbProg (makeIntIdx : Nat) : Wasm.Program := [
  .localGet 36, .localGet 27, .wrapI64,
  .localGet 27, .constI64 32, .shrUI64, .wrapI64,
  .call makeIntIdx, .extendUI32, .wrapI64, .ret]

private def intMulWordProg (intLoIdx makeIntIdx : Nat) : Wasm.Program := [
  .localGet 0, .const 0, .call intLoIdx, .extendUI32,
  .localGet 1, .const 0, .call intLoIdx, .extendUI32,
  .mulI64, .localSet 27] ++ intMulFinishSignedLimbProg makeIntIdx

private def intMulWideProg (makeIntIdx bigAllocIdx : Nat) : Wasm.Program := [
  .localGet 0, .const 1, .eq,
  .localGet 1, .const 1, .eq, .or,
  .iff 0 0 [.const 1, .ret] []] ++
  intMulMagTagProg 0 ++ intMulMagTagProg 1 ++ [
  .localGet 2, .localGet 3, .add, .localSet 7,
  .localGet 2, .const 1, .shl, .localSet 4,
  .localGet 3, .const 1, .shl, .localSet 5] ++
  mulDetermineExactCountProg ++ [
  .localGet 6, .const 1, .eq,
  .iff 0 0 (intMulFinishSignedLimbProg makeIntIdx) [],
  .const ObjectKind.integer.code, .const integerSignMagnitudeMarker,
  .localGet 36, .localGet 6, .call bigAllocIdx, .localSet 9,
  .localGet 6, .const 1, .shl, .localSet 8] ++
  mulCombaPassProg true ++ [
  .localGet 9, .extendUI32, .wrapI64, .ret]

private def intMulFullProg (valIntIdx intSignIdx intCntIdx intHiIdx intLoIdx makeIntIdx bigAllocIdx : Nat) :
    Wasm.Program := [
  .localGet 0, .call valIntIdx,
  .localGet 1, .call valIntIdx,
  .localGet 0, .call intSignIdx,
  .localGet 1, .call intSignIdx,
  .xor, .localSet 36,
  .localGet 0, .call intCntIdx, .localSet 2,
  .localGet 1, .call intCntIdx, .localSet 3,
  .localGet 2, .const 1, .eq,
  .localGet 3, .const 1, .eq, .and,
  .localGet 0, .const 0, .call intHiIdx,
  .localGet 1, .const 0, .call intHiIdx,
  .or, .eqz, .and,
  .iff 0 0 (intMulWordProg intLoIdx makeIntIdx) (intMulWideProg makeIntIdx bigAllocIdx)]

mutual
private def adaptIntMulInstr (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : Fir.Wasm.Instruction → Option Wasm.Instruction
  | .i32Const _ v => some (.const v)
  | .i64Const _ v => some (.constI64 v)
  | .localGet fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localGetObject fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localSet fv => (FirTalos.findFVar? locals fv).map .localSet
  | .call (.declaration nm) => (calls.lookup nm).map .call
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
  | .i64Add => some .addI64
  | .i64Sub => some .subI64
  | .i64Mul => some .mulI64
  | .i64And => some .andI64
  | .i64Or => some .orI64
  | .i64Shl => some .shlI64
  | .i64ShrU => some .shrUI64
  | .i64ExtendI32U _ => some .extendUI32
  | .i32WrapI64 _ => some .wrapI64
  | .i32Load _ off => some (.load32 off)
  | .i32Store _ off => some (.store32 off)
  | .i64Load _ off => some (.load64 off)
  | .i64Store _ off => some (.store64 off)
  | .block l body => (adaptIntMulInstrs locals calls (some l :: labels) body).map (.block 0 0)
  | .loop l body => (adaptIntMulInstrs locals calls (some l :: labels) body).map (.loop 0 0)
  | .ifElse t e =>
      match adaptIntMulInstrs locals calls (none :: labels) t,
            adaptIntMulInstrs locals calls (none :: labels) e with
      | some wt, some we => some (.iff 0 0 wt we)
      | _, _ => none
  | .br l => (FirTalos.findLabel? labels l).map .br
  | .ret => some .ret
  | _ => none

private def adaptIntMulInstrs (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match adaptIntMulInstr locals calls labels i, adaptIntMulInstrs locals calls labels is with
      | some w, some ws => some (w :: ws)
      | _, _ => none
end

private theorem lookup_mem_intMul {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: xs, k, v, h => by
      simp only [List.lookup] at h
      by_cases hk : (k == a) = true
      · simp only [hk, Option.some.injEq] at h
        have ha : k = a := eq_of_beq hk
        subst ha; subst h; exact List.mem_cons_self
      · simp only [hk] at h
        exact List.mem_cons_of_mem _ (lookup_mem_intMul xs k v h)

private theorem adaptIntMul_sound_aux {sm : FwModule} {f : FwFunction}
    {calls : List (Name × Nat)}
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2) :
    ∀ (sz : Nat),
      (∀ (i : Fir.Wasm.Instruction), sizeOf i ≤ sz → ∀ labels w,
        adaptIntMulInstr (f.params.toList ++ f.locals.toList) calls labels i = some w →
        FirTalos.instruction sm f labels i = .ok w) ∧
      (∀ (is : List Fir.Wasm.Instruction), sizeOf is ≤ sz → ∀ labels ws,
        adaptIntMulInstrs (f.params.toList ++ f.locals.toList) calls labels is = some ws →
        FirTalos.instructions sm f labels is = .ok ws)
  | 0 => ⟨fun i h => by cases i <;> simp at h, fun is h => by cases is <;> simp at h⟩
  | sz + 1 =>
    let ih := adaptIntMul_sound_aux hCalls sz
    ⟨fun i hSz labels w h => by
      cases i with
      | i32Const _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Const _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | localGet _ =>
        simp only [adaptIntMulInstr, Option.map_eq_some_iff] at h
        obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
      | localGetObject _ =>
        simp only [adaptIntMulInstr, Option.map_eq_some_iff] at h
        obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
      | localSet _ =>
        simp only [adaptIntMulInstr, Option.map_eq_some_iff] at h
        obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
      | call target =>
        cases target with
        | declaration nm =>
          simp only [adaptIntMulInstr, Option.map_eq_some_iff] at h
          obtain ⟨idx, hLk, rfl⟩ := h
          have hMem := lookup_mem_intMul calls nm idx hLk
          simp [FirTalos.instruction, hCalls _ hMem, pure, Except.pure]
        | runtime _ => simp [adaptIntMulInstr] at h
      | i32Eqz => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Eq => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Ne => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32LtU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32GtU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32LeU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32GeU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Add => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Sub => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Mul => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32And => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Or => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Xor => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Shl => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32ShrU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Eqz => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Eq => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Ne => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64LtU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64GtU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Add => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Sub => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Mul => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64And => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Or => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Shl => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64ShrU => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64ExtendI32U _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32WrapI64 _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Load _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i32Store _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Load _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | i64Store _ _ => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | block l body =>
        simp only [adaptIntMulInstr, Option.map_eq_some_iff] at h
        obtain ⟨ws, hWs, rfl⟩ := h
        have hSub : sizeOf body ≤ sz := by simp at hSz; omega
        rw [FirTalos.instruction, ih.2 body hSub (some l :: labels) ws hWs]; rfl
      | loop l body =>
        simp only [adaptIntMulInstr, Option.map_eq_some_iff] at h
        obtain ⟨ws, hWs, rfl⟩ := h
        have hSub : sizeOf body ≤ sz := by simp at hSz; omega
        rw [FirTalos.instruction, ih.2 body hSub (some l :: labels) ws hWs]; rfl
      | ifElse t e =>
        simp only [adaptIntMulInstr] at h
        cases ht : adaptIntMulInstrs (f.params.toList ++ f.locals.toList) calls (none :: labels) t with
        | none => rw [ht] at h; cases h
        | some wt =>
          cases he : adaptIntMulInstrs (f.params.toList ++ f.locals.toList) calls (none :: labels) e with
          | none => rw [ht, he] at h; cases h
          | some we =>
            rw [ht, he] at h; cases h
            have hSubT : sizeOf t ≤ sz := by simp at hSz; omega
            have hSubE : sizeOf e ≤ sz := by simp at hSz; omega
            rw [FirTalos.instruction, ih.2 t hSubT (none :: labels) wt ht,
              ih.2 e hSubE (none :: labels) we he]; rfl
      | br _ =>
        simp only [adaptIntMulInstr, Option.map_eq_some_iff] at h
        obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
      | ret => cases h; simp [FirTalos.instruction, pure, Except.pure]
      | _ => simp [adaptIntMulInstr] at h,
     fun is hSz labels ws h => by
      cases is with
      | nil => cases h; simp [FirTalos.instructions, pure, Except.pure]
      | cons hd tl =>
        simp only [adaptIntMulInstrs] at h
        cases hi : adaptIntMulInstr (f.params.toList ++ f.locals.toList) calls labels hd with
        | none => rw [hi] at h; cases h
        | some w =>
          cases his : adaptIntMulInstrs (f.params.toList ++ f.locals.toList) calls labels tl with
          | none => rw [hi, his] at h; cases h
          | some ws' =>
            rw [hi, his] at h; cases h
            have hSubH : sizeOf hd ≤ sz := by simp at hSz; omega
            have hSubT : sizeOf tl ≤ sz := by simp at hSz; omega
            rw [FirTalos.instructions, ih.1 hd hSubH labels w hi, ih.2 tl hSubT labels ws' his]; rfl⟩

private theorem adaptIntMulInstrs_sound {sm : FwModule} {f : FwFunction}
    {calls : List (Name × Nat)}
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (labels : FirTalos.LabelContext) (is : List Fir.Wasm.Instruction) (ws : Wasm.Program)
    (h : adaptIntMulInstrs (f.params.toList ++ f.locals.toList) calls labels is = some ws) :
    FirTalos.instructions sm f labels is = .ok ws :=
  (adaptIntMul_sound_aux hCalls (sizeOf is)).2 is (Nat.le_refl _) labels ws h

set_option maxRecDepth 4096 in
private theorem intMulFunction_body_adapted {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntMulCoreInstalled sm n g)
    {actual : FwFunction} {fn : Wasm.Function}
    (hSame : Same ResidentNatArithmetic.intMulFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok fn) :
    fn.numParams = 2 ∧ fn.results.length = 1 ∧ fn.locals.length = 35 ∧
    fn.body = intMulFullProg inst.validateIntIdx inst.integerSignIdx inst.integerCountIdx
      inst.integerHighIdx inst.integerLowIdx inst.makeIntIdx inst.bigAllocIdx ++
      FirTalos.functionTerminal sm actual := by
  have hProg : FirTalos.instructions sm ResidentNatArithmetic.intMulFunction []
      ResidentNatArithmetic.intMulFunction.body =
      .ok (intMulFullProg inst.validateIntIdx inst.integerSignIdx inst.integerCountIdx
        inst.integerHighIdx inst.integerLowIdx inst.makeIntIdx inst.bigAllocIdx) :=
    adaptIntMulInstrs_sound
      (calls := [(ResidentBigNumeric.validateIntegerName, inst.validateIntIdx),
        (ResidentBigNumeric.integerSignName, inst.integerSignIdx),
        (ResidentBigNumeric.integerCountName, inst.integerCountIdx),
        (ResidentBigNumeric.integerHighName, inst.integerHighIdx),
        (ResidentBigNumeric.integerLowName, inst.integerLowIdx),
        (ResidentNumeric.makeIntegerName, inst.makeIntIdx),
        (ResidentBigNumeric.allocateName, inst.bigAllocIdx)])
      (by simp [inst.validateIntAt, inst.integerSignAt, inst.integerCountAt,
        inst.integerHighAt, inst.integerLowAt, inst.makeIntAt, inst.bigAllocAt])
      [] _ _ rfl
  obtain ⟨hP, hL, hR, hB⟩ := LinkerNatArith.function_decomp_of_same hSame hAdapt hProg
  exact ⟨by simp [Wasm.Function.numParams, hP, ResidentNatArithmetic.intMulFunction,
      ResidentNatMultiplication.integerFunction],
    by simp [hR, ResidentNatArithmetic.intMulFunction, ResidentNatMultiplication.integerFunction],
    (congrArg List.length hL).trans (by rfl), hB⟩

private theorem setLocal36_set?_mk (ls : Wasm.Locals) (vs : List Value) (v : Value)
    (hP : ls.params.length = 2) (hL : ls.locals.length = 35) :
    ({ ls with values := vs } : Wasm.Locals).set? 36 v = some { setMulLocal ls 36 v with values := vs } := by
  simp only [Wasm.Locals.set?, hP, hL, show ¬ (36 < 2) by decide,
    show 36 < 2 + 35 by decide, ↓reduceIte, setMulLocal]

private theorem setLocal36_get_eq {ls : Wasm.Locals} {v : Value}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 35) :
    (setMulLocal ls 36 v).get 36 = some v := by
  simp only [Wasm.Locals.get, setMulLocal, hP, List.length_set, hL, show ¬ (36 < 2) by decide,
    show 36 < 2 + 35 by decide, ↓reduceIte,
    List.getElem?_set_self (show 36 - 2 < ls.locals.length by omega)]

private theorem isSmallInt_false_of_ge_pow30 {z : Int} (hGe : 2 ^ 30 + 1 ≤ z.natAbs) :
    WordSize.bits32.isSmallInt z = false := by
  cases h : WordSize.bits32.isSmallInt z
  · rfl
  · have hR : -(2 ^ 30 : Int) ≤ z ∧ z ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true h
    omega

/-- Complete allocating & OOM Wasm refinement for `ResidentNatArithmetic.intMulFunction` on
ALL canonical `IntWordRel` inputs! -/
theorem intMul_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g mulIdx : Nat}
    {mulActual : FwFunction} {mulFn : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (inst : IntMulCoreInstalled sm n g)
    (hSame : Same ResidentNatArithmetic.intMulFunction mulActual)
    (hAdapt : FirTalos.function sm mulActual = .ok mulFn)
    (hFound : n.funcs[mulIdx]? = some mulFn)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {uL uR : UInt32} {x y : Int}
    {tail : List Wasm.Value}
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : IntWordRel t uL x) (hRepR : IntWordRel t uR y)
    (hBlkL : LiveIntBlock a.host.runtime.heap (Word32.ofUInt32 uL) x)
    (hBlkR : LiveIntBlock a.host.runtime.heap (Word32.ofUInt32 uR) y)
    (hCntL : (naturalLimbs (integerMagnitude x)).length ≤ 536870780)
    (hCntR : (naturalLimbs (integerMagnitude y)).length ≤ 536870780) :
    IntMulOutcome n R view full g a b (x * y)
      (fun b' res =>
        Wasm.TerminatesWith {} n mulIdx b ([.i32 uR, .i32 uL] ++ tail)
          (fun final vs => final = b' ∧ vs = .i32 (UInt32.ofNat res.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n mulIdx b ([.i32 uR, .i32 uL] ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  obtain ⟨hNP, hNR, hLL, hBody⟩ := intMulFunction_body_adapted inst hSame hAdapt
  set na := (naturalLimbs (integerMagnitude x)).length
  set nb := (naturalLimbs (integerMagnitude y)).length
  have hNaPos : 0 < na := naturalLimbs_length_pos _
  have hNbPos : 0 < nb := naturalLimbs_length_pos _
  have hLimb0X : (naturalLimbs (integerMagnitude x))[0]? = some (naturalLimbAt (integerMagnitude x) 0) := by
    unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNaPos, Option.getD_some]
  have hLimb0Y : (naturalLimbs (integerMagnitude y))[0]? = some (naturalLimbAt (integerMagnitude y) 0) := by
    unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNbPos, Option.getD_some]
  set args := ([Wasm.Value.i32 uR, .i32 uL] ++ tail)
  set ls0 := mulFn.toLocals (args.take mulFn.numParams).reverse
  have hP0 : ls0.params.length = 2 := by simp [ls0, args, Wasm.Function.toLocals, hNP]
  have hL0 : ls0.locals.length = 35 := by simp [ls0, Wasm.Function.toLocals, hLL]
  have hV0 : ls0.values = [] := by simp [ls0, Wasm.Function.toLocals]
  have h0_0 : ls0.get 0 = some (.i32 uL) := by simp [ls0, args, Wasm.Function.toLocals, hNP]
  have h1_0 : ls0.get 1 = some (.i32 uR) := by simp [ls0, args, Wasm.Function.toLocals, hNP]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hGlob : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (alloc.store rel).frontier).1
  set negW : UInt32 := integerSign x ^^^ integerSign y
  set hiL := limbHigh (naturalLimbAt (integerMagnitude x) 0)
  set hiR := limbHigh (naturalLimbAt (integerMagnitude y) 0)
  set isWord : Bool := decide (na = 1 ∧ nb = 1 ∧ hiL = 0 ∧ hiR = 0)
  -- Common prefix of `intMulFullProg` up to the `wordProduct` vs `wideProduct` branch:
  have hPrefix : ∀ (Q : Wasm.Assertion Unit),
      (∀ ls : Wasm.Locals,
        ls.params.length = 2 → ls.locals.length = 35 → ls.values = [] →
        ls.get 0 = some (.i32 uL) → ls.get 1 = some (.i32 uR) →
        ls.get 2 = some (.i32 (UInt32.ofNat na)) →
        ls.get 3 = some (.i32 (UInt32.ofNat nb)) →
        ls.get 36 = some (.i32 negW) →
        Wasm.wp n (if isWord then intMulWordProg inst.integerLowIdx inst.makeIntIdx
          else intMulWideProg inst.makeIntIdx inst.bigAllocIdx)
          (fun cont => match cont with
            | .Return st vs => Q (.Return st vs)
            | .Trap st msg => Q (.Trap st msg)
            | _ => False) b ls {}) →
      Wasm.wp n mulFn.body Q b ls0 {} := by
    intro Q hCont
    rw [hBody]
    unfold intMulFullProg
    simp only [List.cons_append, Wasm.wp_localGet_cons, h0_0]
    apply Wasm.wp_call_tw (inst.validateInteger_runs hMem hRepL (tail := []))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_0]
    apply Wasm.wp_call_tw (inst.validateInteger_runs hMem hRepR (tail := []))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h0_0]
    apply Wasm.wp_call_tw (inst.integerSign_runs hMem hRepL (tail := []))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_0]
    apply Wasm.wp_call_tw (inst.integerSign_runs hMem hRepR (tail := [.i32 (integerSign x)]))
    rintro _ _ ⟨rfl, rfl⟩
    have hXorComm : integerSign y ^^^ integerSign x = negW := UInt32.xor_comm ..
    simp only [Wasm.wp_xor_cons, hXorComm, Wasm.wp_localSet_cons, setLocal36_set?_mk, hP0, hL0]
    set ls1 := setMulLocal ls0 36 (.i32 negW)
    have hP1 : ls1.params.length = 2 := hP0
    have hL1 : ls1.locals.length = 35 := by rw [setMulLocal_len, hL0]
    have hV1 : ls1.values = [] := hV0
    have h0_1 : ls1.get 0 = some (.i32 uL) := by rw [setMulLocal_get_ne hP0 (by decide) (by decide), h0_0]
    have h1_1 : ls1.get 1 = some (.i32 uR) := by rw [setMulLocal_get_ne hP0 (by decide) (by decide), h1_0]
    have h36_1 : ls1.get 36 = some (.i32 negW) := setLocal36_get_eq hP0 hL0
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h0_1]
    apply Wasm.wp_call_tw (inst.integerCount_runs hMem hRepL (tail := []))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk_ge, hP1, hL1,
      show (34 : Nat) ≤ 35 by decide, show (2 : Nat) ≤ 2 by decide, show (2 : Nat) < 36 by decide]
    set ls2 := setMulLocal ls1 2 (.i32 (UInt32.ofNat na))
    have hP2 : ls2.params.length = 2 := hP1
    have hL2 : ls2.locals.length = 35 := by rw [setMulLocal_len, hL1]
    have hV2 : ls2.values = [] := hV1
    have h0_2 : ls2.get 0 = some (.i32 uL) := by rw [setMulLocal_get_ne hP1 (by decide) (by decide), h0_1]
    have h1_2 : ls2.get 1 = some (.i32 uR) := by rw [setMulLocal_get_ne hP1 (by decide) (by decide), h1_1]
    have h2_2 : ls2.get 2 = some (.i32 (UInt32.ofNat na)) :=
      setMulLocal_get_eq_ge hP1 hL1 (by decide) (by decide) (by decide)
    have h36_2 : ls2.get 36 = some (.i32 negW) := by rw [setMulLocal_get_ne hP1 (by decide) (by decide), h36_1]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_2]
    apply Wasm.wp_call_tw (inst.integerCount_runs hMem hRepR (tail := []))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk_ge, hP2, hL2,
      show (34 : Nat) ≤ 35 by decide, show (2 : Nat) ≤ 3 by decide, show (3 : Nat) < 36 by decide]
    set ls3 := setMulLocal ls2 3 (.i32 (UInt32.ofNat nb))
    have hP3 : ls3.params.length = 2 := hP2
    have hL3 : ls3.locals.length = 35 := by rw [setMulLocal_len, hL2]
    have hV3 : ls3.values = [] := hV2
    have h0_3 : ls3.get 0 = some (.i32 uL) := by rw [setMulLocal_get_ne hP2 (by decide) (by decide), h0_2]
    have h1_3 : ls3.get 1 = some (.i32 uR) := by rw [setMulLocal_get_ne hP2 (by decide) (by decide), h1_2]
    have h2_3 : ls3.get 2 = some (.i32 (UInt32.ofNat na)) := by rw [setMulLocal_get_ne hP2 (by decide) (by decide), h2_2]
    have h3_3 : ls3.get 3 = some (.i32 (UInt32.ofNat nb)) :=
      setMulLocal_get_eq_ge hP2 hL2 (by decide) (by decide) (by decide)
    have h36_3 : ls3.get 36 = some (.i32 negW) := by rw [setMulLocal_get_ne hP2 (by decide) (by decide), h36_2]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h2_3, h3_3, h0_3, Wasm.wp_const_cons,
      Wasm.wp_eq_cons, Wasm.wp_and_cons]
    set c1 : UInt32 := (if UInt32.ofNat nb = 1 then 1 else 0) &&& (if UInt32.ofNat na = 1 then 1 else 0)
    apply Wasm.wp_call_tw (inst.integerLimb_runs (part := .high) hMem hRepL (by simpa using hLimb0X) (tail := [.i32 c1]))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_3, Wasm.wp_const_cons]
    apply Wasm.wp_call_tw (inst.integerLimb_runs (part := .high) hMem hRepR (by simpa using hLimb0Y)
      (tail := [.i32 hiL, .i32 c1]))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_or_cons, Wasm.wp_eqz_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    have hNaEq1 : UInt32.ofNat na = 1 ↔ na = 1 := by
      constructor
      · intro h; have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)] at this; exact this
      · intro h; rw [h]; rfl
    have hNbEq1 : UInt32.ofNat nb = 1 ↔ nb = 1 := by
      constructor
      · intro h; have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)] at this; exact this
      · intro h; rw [h]; rfl
    have hOr0 : (hiL ||| hiR) = 0 ↔ hiL = 0 ∧ hiR = 0 := by
      constructor
      · intro h
        have hBit : ∀ k, (hiL ||| hiR).toBitVec.getLsbD k = false := fun k => by rw [h]; simp
        refine ⟨UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i _ => ?_),
                UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i _ => ?_)⟩
        · have hb := hBit i; simp [BitVec.getLsbD_or] at hb; simp [hb.1]
        · have hb := hBit i; simp [BitVec.getLsbD_or] at hb; simp [hb.2]
      · rintro ⟨h1, h2⟩; rw [h1, h2]; rfl
    have hLs3Id : ({ ls3 with values := [] } : Wasm.Locals) = ls3 := by
      cases hL3Eq : ls3; simp [hL3Eq] at hV3; subst hV3; rfl
    by_cases hW : isWord = true
    · obtain ⟨hNa1, hNb1, hHiL0, hHiR0⟩ := of_decide_eq_true hW
      have hCond1 : ((if (hiL ||| hiR) = 0 then (1 : UInt32) else 0) &&& c1) = 1 := by
        simp [c1, hNaEq1.mpr hNa1, hNbEq1.mpr hNb1, hOr0.mpr ⟨hHiL0, hHiR0⟩]
      rw [hCond1, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hLs3Id]
      refine wp_weaken (by simpa only [hW, ↓reduceIte] using hCont ls3 hP3 hL3 hV3 h0_3 h1_3 h2_3 h3_3 h36_3) ?_
      rintro (_ | _ | _ | _ | _) h <;> first | exact h | cases h
    · have hWFalse : isWord = false := Bool.eq_false_iff.mpr hW
      have hNotAll : ¬ (na = 1 ∧ nb = 1 ∧ hiL = 0 ∧ hiR = 0) := of_decide_eq_false hWFalse
      have hCond0 : ((if (hiL ||| hiR) = 0 then (1 : UInt32) else 0) &&& c1) = 0 := by
        by_cases h1 : na = 1 <;> by_cases h2 : nb = 1 <;> by_cases h3 : hiL = 0 ∧ hiR = 0
        · exact absurd ⟨h1, h2, h3.1, h3.2⟩ hNotAll
        · have hNe : (hiL ||| hiR) ≠ 0 := mt hOr0.mp h3
          simp [hNe]
        · have hNe : UInt32.ofNat nb ≠ 1 := mt hNbEq1.mp h2
          simp [c1, hNe]
        · have hNe : UInt32.ofNat nb ≠ 1 := mt hNbEq1.mp h2
          simp [c1, hNe]
        · have hNe : UInt32.ofNat na ≠ 1 := mt hNaEq1.mp h1
          simp [c1, hNe]
        · have hNe : UInt32.ofNat na ≠ 1 := mt hNaEq1.mp h1
          simp [c1, hNe]
        · have hNe : UInt32.ofNat na ≠ 1 := mt hNaEq1.mp h1
          simp [c1, hNe]
        · have hNe : UInt32.ofNat na ≠ 1 := mt hNaEq1.mp h1
          simp [c1, hNe]
      rw [hCond0, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hLs3Id]
      refine wp_weaken (by simpa only [hWFalse, Bool.false_eq_true, ↓reduceIte] using hCont ls3 hP3 hL3 hV3 h0_3 h1_3 h2_3 h3_3 h36_3) ?_
      rintro (_ | _ | _ | _ | _) h <;> first | exact h | cases h
  -- Helper: finish `intMulFinishSignedLimbProg` given `ls.get 36 = some (.i32 negW)` and
  -- `ls.get 27 = some (.i64 (UInt64.ofNat (integerMagnitude (x * y))))` with `integerMagnitude (x * y) < 2^64`!
  have hFinishSigned1 :
      integerMagnitude (x * y) < UInt64.size →
      (∀ (Q : Wasm.Assertion Unit),
        (∀ ls : Wasm.Locals,
          ls.params.length = 2 → ls.locals.length = 35 → ls.values = [] →
          ls.get 36 = some (.i32 negW) →
          ls.get 27 = some (.i64 (UInt64.ofNat (integerMagnitude (x * y)))) →
          Wasm.wp n (intMulFinishSignedLimbProg inst.makeIntIdx)
            (fun cont => match cont with
              | .Return st vs => Q (.Return st vs)
              | .Trap st msg => Q (.Trap st msg)
              | _ => False) b ls {}) →
        Wasm.wp n mulFn.body Q b ls0 {}) →
      IntMulOutcome n R view full g a b (x * y)
        (fun b' res =>
          Wasm.TerminatesWith {} n mulIdx b args
            (fun final vs => final = b' ∧ vs = .i32 (UInt32.ofNat res.value) :: tail))
        (∃ N, ∀ fuel ≥ N,
          Wasm.run fuel n mulIdx b args {} =
            .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
    intro hMagLt64 hSetup
    have hShr32 : (32 : UInt64) % 64 = 32 := rfl
    cases hSmall : WordSize.bits32.isSmallInt (x * y) with
    | true =>
      refine .immediate hSmall (terminatesWith_of_wp_closed inst.closed hFound (hSetup _ fun ls _ _ hV h36 h27 => ?_))
      simp only [intMulFinishSignedLimbProg, List.cons_append, Wasm.wp_localGet_cons, locals_get_mk,
        h36, h27, hV, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, Wasm.wp_constI64_cons,
        Wasm.wp_shrUI64_cons, hShr32]
      by_cases hZero : x * y = 0
      · have hMag0 : integerMagnitude (x * y) = 0 := by rw [hZero]; rfl
        have hSg01 : negW = 0 ∨ negW = 1 := by
          have hSx : integerSign x = 0 ∨ integerSign x = 1 := by
            unfold integerSign; split <;> simp
          have hSy : integerSign y = 0 ∨ integerSign y = 1 := by
            unfold integerSign; split <;> simp
          rcases hSx with hx | hx <;> rcases hSy with hy | hy <;> simp [negW, hx, hy]
        have hRes1 : UInt32.ofNat (Word32.encodeImmediate
            (WordSize.bits32.encodeSmallIntPayload (x * y)) (smallInt_bound (x * y))).value = 1 := by
          rw [hZero]; rfl
        simp only [hMag0, show (UInt64.ofNat 0).toUInt32 = 0 from rfl,
          show ((UInt64.ofNat 0) >>> (32 : UInt64)).toUInt32 = 0 from rfl]
        apply Wasm.wp_call_tw (makeInteger_zero_runs inst.closed inst.oneLimbAt inst.makeIntAdapted
          inst.makeIntFound hSg01 (tail := []))
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_extend_wrap_eq,
          Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, hRes1]
        exact ⟨trivial, rfl⟩
      · have hxNe : x ≠ 0 := fun h => hZero (by simp [h])
        have hyNe : y ≠ 0 := fun h => hZero (by simp [h])
        have hNegEq : negW = integerSign (x * y) := integerSign_mul_of_ne_zero hxNe hyNe
        have hRange : -(2 ^ 30 : Int) ≤ x * y ∧ x * y ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true hSmall
        have hMagLt32 : integerMagnitude (x * y) < UInt32.size := by
          rw [integerMagnitude_eq_natAbs]; rw [hU]; omega
        have hLoEq : (UInt64.ofNat (integerMagnitude (x * y))).toUInt32 =
            UInt32.ofNat (integerMagnitude (x * y)) := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hMagLt64,
            Nat.mod_eq_of_lt hMagLt32, UInt32.toNat_ofNat_of_lt' hMagLt32]
        have hHiEq : ((UInt64.ofNat (integerMagnitude (x * y))) >>> (32 : UInt64)).toUInt32 = 0 := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hMagLt64,
            show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by decide : 32 < 64),
            Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by rw [hU] at hMagLt32; omega)]
          rfl
        rw [hNegEq, hLoEq, hHiEq]
        apply Wasm.wp_call_tw (makeInteger_immediate_runs inst.closed inst.oneLimbAt
          inst.makeIntAdapted inst.makeIntFound hSmall (tail := []))
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_extend_wrap_eq,
          Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR]
        exact ⟨trivial, rfl⟩
    | false =>
      have hZeroNe : x * y ≠ 0 := by
        intro h0; rw [h0] at hSmall; exact absurd hSmall (by decide)
      have hxNe : x ≠ 0 := fun h => hZeroNe (by simp [h])
      have hyNe : y ≠ 0 := fun h => hZeroNe (by simp [h])
      have hNegEq : negW = integerSign (x * y) := integerSign_mul_of_ne_zero hxNe hyNe
      have hLen1 : (naturalLimbs (integerMagnitude (x * y))).length = 1 :=
        (naturalLimbs_length_eq_one_iff _).mpr hMagLt64
      rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
          (by simp [inst.closed]) (by simpa [inst.closed] using inst.allocFound) inst.memory32
          (value := x * y) (by omega) with
        ⟨s', rest, addr, b1, hAllocIn, hAddrFit, hAddrIn, _, _, _, _, _, hAllocRun, hRel'⟩ |
        ⟨hNoExact, hNoRoom, hAllocOom, hFullOom, hViewOom⟩
      · have hBytesEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude (x * y))).length) =
            headerBytes + naturalLimbBytes := by rw [hLen1]; decide
        rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
        have hMakeRun := makeInteger_oneLimb_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hSmall hMagLt64 hAllocRun
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
        refine .allocated hSmall s' rest addr
          { b1 with mem := writeIntegerBytes b1.mem (UInt32.ofNat addr.value) (x * y) }
          hAllocIn hRel'
          (terminatesWith_of_wp_closed inst.closed hFound (hSetup _ fun ls _ _ hV h36 h27 => ?_))
        simp only [intMulFinishSignedLimbProg, List.cons_append, Wasm.wp_localGet_cons, locals_get_mk,
          h36, h27, hV, hNegEq, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, Wasm.wp_constI64_cons,
          Wasm.wp_shrUI64_cons, hShr32]
        apply Wasm.wp_call_tw hMakeRun
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_extend_wrap_eq,
          Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR]
        exact ⟨trivial, rfl⟩
      · have hBytesEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude (x * y))).length) =
            headerBytes + naturalLimbBytes := by rw [hLen1]; decide
        rw [hBytesEq] at hAllocOom
        have hMakeOom := makeInteger_oneLimb_oom_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hSmall hMagLt64 hAllocOom (tail := [])
        refine .oom hSmall (.inr ⟨hNoExact, hNoRoom⟩) hFullOom hViewOom
          (run_trap_of_wp_closed inst.closed hFound (hSetup _ fun ls _ _ hV h36 h27 => ?_))
        simp only [intMulFinishSignedLimbProg, List.cons_append, Wasm.wp_localGet_cons, locals_get_mk,
          h36, h27, hV, hNegEq, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, Wasm.wp_constI64_cons,
          Wasm.wp_shrUI64_cons, hShr32]
        exact wp_call_trap hMakeOom rfl
  -- Now split on `isWord = true` (wordProduct) vs `isWord = false` (wideProduct):
  cases hWord : isWord with
  | true =>
    obtain ⟨hNa1, hNb1, hHiL0, hHiR0⟩ := of_decide_eq_true hWord
    have hXLt64 : integerMagnitude x < UInt64.size := (naturalLimbs_length_eq_one_iff _).mp hNa1
    have hYLt64 : integerMagnitude y < UInt64.size := (naturalLimbs_length_eq_one_iff _).mp hNb1
    have hLimbXEq : naturalLimbAt (integerMagnitude x) 0 = UInt64.ofNat (integerMagnitude x) := by
      have hL1 : naturalLimbs (integerMagnitude x) = [UInt64.ofNat (integerMagnitude x)] := by
        unfold naturalLimbs; rw [dite_eq_left hXLt64]
      simp [naturalLimbAt, hL1]
    have hLimbYEq : naturalLimbAt (integerMagnitude y) 0 = UInt64.ofNat (integerMagnitude y) := by
      have hL1 : naturalLimbs (integerMagnitude y) = [UInt64.ofNat (integerMagnitude y)] := by
        unfold naturalLimbs; rw [dite_eq_left hYLt64]
      simp [naturalLimbAt, hL1]
    have hXLt32 : integerMagnitude x < 2 ^ 32 := by
      have h0 := congrArg UInt32.toNat hHiL0
      simp only [hiL, hLimbXEq, limbHigh, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
        UInt64.toNat_ofNat_of_lt' hXLt64, show (32 : UInt64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by decide : 32 < 64), Nat.shiftRight_eq_div_pow, UInt32.toNat_zero] at h0
      have hDivLt : integerMagnitude x / 2 ^ 32 < 2 ^ 32 := by
        change integerMagnitude x < 2 ^ 32 * 2 ^ 32 at hXLt64; omega
      rw [Nat.mod_eq_of_lt hDivLt] at h0; omega
    have hYLt32 : integerMagnitude y < 2 ^ 32 := by
      have h0 := congrArg UInt32.toNat hHiR0
      simp only [hiR, hLimbYEq, limbHigh, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
        UInt64.toNat_ofNat_of_lt' hYLt64, show (32 : UInt64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by decide : 32 < 64), Nat.shiftRight_eq_div_pow, UInt32.toNat_zero] at h0
      have hDivLt : integerMagnitude y / 2 ^ 32 < 2 ^ 32 := by
        change integerMagnitude y < 2 ^ 32 * 2 ^ 32 at hYLt64; omega
      rw [Nat.mod_eq_of_lt hDivLt] at h0; omega
    have hMagMul : integerMagnitude (x * y) = integerMagnitude x * integerMagnitude y := by
      rw [integerMagnitude_eq_natAbs, integerMagnitude_eq_natAbs, integerMagnitude_eq_natAbs, Int.natAbs_mul]
    have hProdLt64 : integerMagnitude (x * y) < UInt64.size := by
      rw [hMagMul]; change integerMagnitude x * integerMagnitude y < 2 ^ 32 * 2 ^ 32
      have : integerMagnitude x * integerMagnitude y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    refine hFinishSigned1 hProdLt64 fun Q hAfter => hPrefix Q fun ls hP hL' hV h0 h1 _ _ h36 => ?_
    rw [hWord]; simp only [↓reduceIte, intMulWordProg, List.cons_append, List.append_assoc,
      Wasm.wp_localGet_cons, h0, hV, Wasm.wp_const_cons]
    apply Wasm.wp_call_tw (inst.integerLimb_runs (part := .low) (idx := 0) hMem hRepL (by simpa using hLimb0X) (tail := []))
    rintro _ _ ⟨rfl, rfl⟩
    have hLowX : (limbLow (naturalLimbAt (integerMagnitude x) 0)).toNat = integerMagnitude x := by
      rw [hLimbXEq, limbLow, UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hXLt64,
        Nat.mod_eq_of_lt hXLt32]
    have hLowY : (limbLow (naturalLimbAt (integerMagnitude y) 0)).toNat = integerMagnitude y := by
      rw [hLimbYEq, limbLow, UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hYLt64,
        Nat.mod_eq_of_lt hYLt32]
    simp only [Wasm.wp_extendUI32_cons, hLowX, Wasm.wp_localGet_cons, locals_get_mk, h1, Wasm.wp_const_cons]
    apply Wasm.wp_call_tw (inst.integerLimb_runs (part := .low) (idx := 0) hMem hRepR (by simpa using hLimb0Y)
      (tail := [.i64 (UInt64.ofNat (integerMagnitude x))]))
    rintro _ _ ⟨rfl, rfl⟩
    have hMulEq : UInt64.ofNat (integerMagnitude x) * UInt64.ofNat (integerMagnitude y) =
        UInt64.ofNat (integerMagnitude (x * y)) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' hXLt64, UInt64.toNat_ofNat_of_lt' hYLt64,
        UInt64.toNat_ofNat_of_lt' hProdLt64, hMagMul, Nat.mod_eq_of_lt (hMagMul ▸ hProdLt64)]
    simp only [Wasm.wp_extendUI32_cons, hLowY, Wasm.wp_mulI64_cons, hMulEq,
      Wasm.wp_localSet_cons, setMulLocal_set?_mk_ge, hP, hL',
      show (34 : Nat) ≤ 35 by decide, show (2 : Nat) ≤ 27 by decide, show (27 : Nat) < 36 by decide]
    have hLsId : ({ setMulLocal ls 27 (.i64 (UInt64.ofNat (integerMagnitude (x * y)))) with values := [] } : Wasm.Locals) =
        setMulLocal ls 27 (.i64 (UInt64.ofNat (integerMagnitude (x * y)))) := by
      cases ls; simp at hV; subst hV; rfl
    rw [hLsId]
    exact hAfter _ hP (by rw [setMulLocal_len, hL']) hV
      (by rw [setMulLocal_get_ne hP (by decide) (by decide), h36])
      (setMulLocal_get_eq_ge hP hL' (by decide) (by decide) (by decide))
  | false =>
    -- Wide path (`intMulWideProg`):
    by_cases hZero : x = 0 ∨ y = 0
    · have hProd0 : x * y = 0 := by rcases hZero with rfl | rfl <;> simp
      have hSmall0 : WordSize.bits32.isSmallInt (x * y) = true := by rw [hProd0]; rfl
      have hRes1 : UInt32.ofNat (Word32.encodeImmediate
          (WordSize.bits32.encodeSmallIntPayload (x * y)) (smallInt_bound (x * y))).value = 1 := by
        rw [hProd0]; rfl
      have hOr1 : ((if uL = 1 then (1 : UInt32) else 0) ||| (if uR = 1 then 1 else 0)) = 1 := by
        rcases hZero with rfl | rfl
        · have h1 := (intWordRel_eq_one_iff hRepL).mpr rfl
          rw [h1]; by_cases hR : uR = 1 <;> simp [hR]
        · have h1 := (intWordRel_eq_one_iff hRepR).mpr rfl
          rw [h1]; by_cases hL1 : uL = 1 <;> simp [hL1]
      refine .immediate hSmall0 (terminatesWith_of_wp_closed inst.closed hFound (hPrefix _ fun ls _ _ _ h0 h1 _ _ _ => ?_))
      rw [hWord]; simp only [Bool.false_eq_true, ↓reduceIte, intMulWideProg, List.cons_append,
        List.append_assoc, Wasm.wp_localGet_cons, locals_get_mk, h0, h1, Wasm.wp_const_cons,
        Wasm.wp_eq_cons, Wasm.wp_or_cons, hOr1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, hRes1]
      exact ⟨trivial, rfl⟩
    · have hxNe : x ≠ 0 := fun h => hZero (.inl h)
      have hyNe : y ≠ 0 := fun h => hZero (.inr h)
      have hxPos : 0 < x.natAbs := Int.natAbs_pos.mpr hxNe
      have hyPos : 0 < y.natAbs := Int.natAbs_pos.mpr hyNe
      have hNegEq : negW = integerSign (x * y) := integerSign_mul_of_ne_zero hxNe hyNe
      have hNotWord : ¬ (na = 1 ∧ nb = 1 ∧ hiL = 0 ∧ hiR = 0) := of_decide_eq_false hWord
      have hOneGe32 : 2 ^ 32 ≤ x.natAbs ∨ 2 ^ 32 ≤ y.natAbs := by
        by_contra hBothLt
        push Not at hBothLt
        have hXLt32 : integerMagnitude x < 2 ^ 32 := by rw [integerMagnitude_eq_natAbs]; exact hBothLt.1
        have hYLt32 : integerMagnitude y < 2 ^ 32 := by rw [integerMagnitude_eq_natAbs]; exact hBothLt.2
        have hXLt64' : integerMagnitude x < UInt64.size := by change integerMagnitude x < 2 ^ 64; omega
        have hYLt64' : integerMagnitude y < UInt64.size := by change integerMagnitude y < 2 ^ 64; omega
        have hNa1 : na = 1 := (naturalLimbs_length_eq_one_iff _).mpr hXLt64'
        have hNb1 : nb = 1 := (naturalLimbs_length_eq_one_iff _).mpr hYLt64'
        have hHiL0 : hiL = 0 := by
          have hL1 : naturalLimbs (integerMagnitude x) = [UInt64.ofNat (integerMagnitude x)] := by
            unfold naturalLimbs; rw [dite_eq_left hXLt64']
          apply UInt32.toNat_inj.mp
          simp only [hiL, naturalLimbAt, hL1, List.getD_cons_zero, limbHigh,
            UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
            UInt64.toNat_ofNat_of_lt' hXLt64',
            show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by decide : 32 < 64),
            Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hXLt32]; rfl
        have hHiR0 : hiR = 0 := by
          have hL1 : naturalLimbs (integerMagnitude y) = [UInt64.ofNat (integerMagnitude y)] := by
            unfold naturalLimbs; rw [dite_eq_left hYLt64']
          apply UInt32.toNat_inj.mp
          simp only [hiR, naturalLimbAt, hL1, List.getD_cons_zero, limbHigh,
            UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
            UInt64.toNat_ofNat_of_lt' hYLt64',
            show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by decide : 32 < 64),
            Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hYLt32]; rfl
        exact hNotWord ⟨hNa1, hNb1, hHiL0, hHiR0⟩
      have hProdBig : WordSize.bits32.isSmallInt (x * y) = false := by
        refine isSmallInt_false_of_ge_pow30 ?_
        rw [Int.natAbs_mul]
        rcases hOneGe32 with hx32 | hy32
        · have : 2 ^ 32 * 1 ≤ x.natAbs * y.natAbs := Nat.mul_le_mul hx32 hyPos; omega
        · have : 1 * 2 ^ 32 ≤ x.natAbs * y.natAbs := Nat.mul_le_mul hxPos hy32; omega
      have hOr0 : ((if uL = 1 then (1 : UInt32) else 0) ||| (if uR = 1 then 1 else 0)) = 0 := by
        have hLNe1 : uL ≠ 1 := mt (intWordRel_eq_one_iff hRepL).mp hxNe
        have hRNe1 : uR ≠ 1 := mt (intWordRel_eq_one_iff hRepR).mp hyNe
        simp [hLNe1, hRNe1]
      set aw := intMagWord uL x
      set bw := intMagWord uR y
      have hRA0 : ReadsNatural b.mem aw x.natAbs := readsNatural_of_intWordRel hMem hRepL hMem.size_le
      have hRB0 : ReadsNatural b.mem bw y.natAbs := readsNatural_of_intWordRel hMem hRepR hMem.size_le
      have hNaEq : (naturalLimbs x.natAbs).length = na := by simp [na, integerMagnitude_eq_natAbs]
      have hNbEq : (naturalLimbs y.natAbs).length = nb := by simp [nb, integerMagnitude_eq_natAbs]
      set k := (naturalLimbs (x.natAbs * y.natAbs)).length
      have hKEqMag : (naturalLimbs (integerMagnitude (x * y))).length = k := by
        simp [k, integerMagnitude_eq_natAbs, Int.natAbs_mul]
      have hKLeCap : k ≤ na + nb := by
        have := (mul_limbs_length_cases hxPos hyPos).2.1
        rw [hNaEq, hNbEq] at this; exact this
      have hKLt32 : k < UInt32.size := by rw [hU]; omega
      -- Common wide prefix through `wp_mulDetermineExactCount`:
      have hWideDet : ∀ (Q : Wasm.Assertion Unit),
          (∀ ls : Wasm.Locals,
            ls.params.length = 2 → ls.locals.length = 35 → ls.values = [] →
            ls.get 0 = some (.i32 aw) → ls.get 1 = some (.i32 bw) →
            ls.get 4 = some (.i32 (UInt32.ofNat (2 * na))) →
            ls.get 5 = some (.i32 (UInt32.ofNat (2 * nb))) →
            ls.get 6 = some (.i32 (UInt32.ofNat k)) →
            ls.get 36 = some (.i32 negW) →
            (k = 1 → ls.get 27 = some (.i64 (UInt64.ofNat (x.natAbs * y.natAbs)))) →
            Wasm.wp n ([
              .localGet 6, .const 1, .eq,
              .iff 0 0 (intMulFinishSignedLimbProg inst.makeIntIdx) [],
              .const ObjectKind.integer.code, .const integerSignMagnitudeMarker,
              .localGet 36, .localGet 6, .call inst.bigAllocIdx, .localSet 9,
              .localGet 6, .const 1, .shl, .localSet 8] ++
              mulCombaPassProg true ++ [
              .localGet 9, .extendUI32, .wrapI64, .ret])
              (fun cont => match cont with
                | .Return st vs => Q (.Return st vs)
                | .Trap st msg => Q (.Trap st msg)
                | _ => False) b ls {}) →
          Wasm.wp n mulFn.body Q b ls0 {} := by
        intro Q hCont
        refine hPrefix Q fun ls hP hL' hV h0 h1 h2 h3 h36 => ?_
        rw [hWord]; simp only [Bool.false_eq_true, ↓reduceIte, intMulWideProg, List.cons_append,
          List.append_assoc, Wasm.wp_localGet_cons, locals_get_mk, h0, h1, Wasm.wp_const_cons,
          Wasm.wp_eq_cons, Wasm.wp_or_cons, hOr0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        have hLsId : ({ ls with values := [] } : Wasm.Locals) = ls := by cases ls; simp at hV; subst hV; rfl
        simp only [List.take_zero, List.drop_zero, hV, List.nil_append, hLsId]
        refine wp_intMulMagTag hP (by decide) hV h0 hRepL fun lsA hPA hLA hVA hA0 hAOth => ?_
        have hA1 : lsA.get 1 = some (.i32 uR) := (hAOth 1 (by decide)).trans h1
        refine wp_intMulMagTag hPA (by decide) hVA hA1 hRepR fun lsB hPB hLB hVB hB1 hBOth => ?_
        have hB0 : lsB.get 0 = some (.i32 aw) := (hBOth 0 (by decide)).trans hA0
        have hB2 : lsB.get 2 = some (.i32 (UInt32.ofNat na)) := (hBOth 2 (by decide)).trans ((hAOth 2 (by decide)).trans h2)
        have hB3 : lsB.get 3 = some (.i32 (UInt32.ofNat nb)) := (hBOth 3 (by decide)).trans ((hAOth 3 (by decide)).trans h3)
        have hB36 : lsB.get 36 = some (.i32 negW) := (hBOth 36 (by decide)).trans ((hAOth 36 (by decide)).trans h36)
        have hLBl : lsB.locals.length = 35 := by rw [hLB, hLA, hL']
        have hAddCap : UInt32.ofNat nb + UInt32.ofNat na = UInt32.ofNat (na + nb) := by
          rw [UInt32.add_comm, ← UInt32.ofNat_add]
        have hShlNa : UInt32.ofNat na <<< (1 % 32 : UInt32) = UInt32.ofNat (2 * na) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega),
            UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
          change (na <<< 1) % 4294967296 = 2 * na; rw [Nat.shiftLeft_eq]; omega
        have hShlNb : UInt32.ofNat nb <<< (1 % 32 : UInt32) = UInt32.ofNat (2 * nb) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega),
            UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
          change (nb <<< 1) % 4294967296 = 2 * nb; rw [Nat.shiftLeft_eq]; omega
        simp only [Wasm.wp_localGet_cons, locals_get_mk, hB2, hB3, Wasm.wp_add_cons, hAddCap,
          Wasm.wp_const_cons, Wasm.wp_shl_cons, hShlNa, hShlNb, Wasm.wp_localSet_cons,
          setMulLocal_set?_mk_ge, setMulLocal_get_ne, ne_eq, not_false_eq_true,
          setMulLocal_params_len, setMulLocal_len, hPB, hLBl,
          show (34 : Nat) ≤ 35 by decide,
          show (2 : Nat) ≤ 7 by decide, show (7 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 4 by decide, show (4 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 5 by decide, show (5 : Nat) < 36 by decide,
          show (2 : Nat) ≠ 7 by decide, show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 7 by decide]
        set lsC := setMulLocal (setMulLocal (setMulLocal lsB 7 (.i32 (UInt32.ofNat (na + nb))))
          4 (.i32 (UInt32.ofNat (2 * na)))) 5 (.i32 (UInt32.ofNat (2 * nb)))
        have hPC : lsC.params.length = 2 := hPB
        have hLC : lsC.locals.length = 35 := by simp [lsC, setMulLocal_len, hLBl]
        have hVC : lsC.values = [] := hVB
        have hLsCId : ({ lsC with values := lsB.values } : Wasm.Locals) = lsC := rfl
        rw [hLsCId]
        have hPB7 : (setMulLocal lsB 7 (.i32 (UInt32.ofNat (na + nb)))).params.length = 2 := hPB
        have hPB4 : (setMulLocal (setMulLocal lsB 7 (.i32 (UInt32.ofNat (na + nb))))
          4 (.i32 (UInt32.ofNat (2 * na)))).params.length = 2 := hPB
        have hC0 : lsC.get 0 = some (.i32 aw) := by
          simp only [lsC]; repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hPB]) (by decide) (by decide)]
          exact hB0
        have hC1 : lsC.get 1 = some (.i32 bw) := by
          simp only [lsC]; repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hPB]) (by decide) (by decide)]
          exact hB1
        have hC2 : lsC.get 2 = some (.i32 (UInt32.ofNat (naturalLimbs x.natAbs).length)) := by
          rw [hNaEq]; simp only [lsC]
          repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hPB]) (by decide) (by decide)]
          exact hB2
        have hC3 : lsC.get 3 = some (.i32 (UInt32.ofNat (naturalLimbs y.natAbs).length)) := by
          rw [hNbEq]; simp only [lsC]
          repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hPB]) (by decide) (by decide)]
          exact hB3
        have hC4 : lsC.get 4 = some (.i32 (UInt32.ofNat (2 * (naturalLimbs x.natAbs).length))) := by
          rw [hNaEq]; simp only [lsC]; rw [setMulLocal_get_ne hPB4 (by decide) (by decide)]
          exact setMulLocal_get_eq_ge hPB7 (by rw [setMulLocal_len, hLBl]) (by decide) (by decide) (by decide)
        have hLenB4 : (setMulLocal (setMulLocal lsB 7 (.i32 (UInt32.ofNat (na + nb)))) 4
            (.i32 (UInt32.ofNat (2 * na)))).locals.length = 35 := by
          simp [setMulLocal_len, hLBl]
        have hC5 : lsC.get 5 = some (.i32 (UInt32.ofNat (2 * (naturalLimbs y.natAbs).length))) := by
          rw [hNbEq]; simp only [lsC]
          exact setMulLocal_get_eq_ge hPB4 hLenB4 (by decide) (by decide) (by decide)
        have hC7 : lsC.get 7 = some (.i32 (UInt32.ofNat ((naturalLimbs x.natAbs).length + (naturalLimbs y.natAbs).length))) := by
          rw [hNaEq, hNbEq]; simp only [lsC]
          rw [setMulLocal_get_ne hPB4 (by decide) (by decide), setMulLocal_get_ne hPB7 (by decide) (by decide)]
          exact setMulLocal_get_eq_ge hPB hLBl (by decide) (by decide) (by decide)
        have hC36 : lsC.get 36 = some (.i32 negW) := by
          simp only [lsC]; repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hPB]) (by decide) (by decide)]
          exact hB36
        apply wp_mulDetermineExactCount hPC hLC hVC hxPos hyPos hC0 hC1 hRA0 hRB0
          hC2 hC3 hC4 hC5 hC7
          (by rw [hNaEq, hNbEq, hU]; omega) (by rw [hNaEq, hNbEq]; omega) _ (by decide)
        intro lsD hPD hLD hVD hPresD h6D hLo27
        exact hCont lsD (by rw [hPD, hPC]) hLD hVD
          ((hPresD 0 (Or.inl (by decide))).trans hC0)
          ((hPresD 1 (Or.inl (by decide))).trans hC1)
          (by rw [hPresD 4 (Or.inl (by decide)), hC4, hNaEq])
          (by rw [hPresD 5 (Or.inl (by decide)), hC5, hNbEq])
          h6D ((hPresD 36 (Or.inr (by decide))).trans hC36) hLo27
      -- Split on `k = 1`, `536870908 ≤ k`, and `2 ≤ k < 536870908`:
      by_cases hK1 : k = 1
      · have hMagLt64 : integerMagnitude (x * y) < UInt64.size :=
          (naturalLimbs_length_eq_one_iff _).mp (hKEqMag.trans hK1)
        refine hFinishSigned1 hMagLt64 fun Q hAfter =>
          hWideDet Q fun lsD hPD hLD hVD _ _ _ _ h6D h36D hLo27 => ?_
        have hLoD := hLo27 hK1
        rw [← Int.natAbs_mul, ← integerMagnitude_eq_natAbs] at hLoD
        simp only [List.cons_append, Wasm.wp_localGet_cons, locals_get_mk, h6D, hK1,
          show (UInt32.ofNat 1 : UInt32) = 1 from rfl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        have hLsDId : ({ lsD with values := [] } : Wasm.Locals) = lsD := by
          cases lsD; simp at hVD; subst hVD; rfl
        simp only [List.take_zero, List.drop_zero, hVD, List.nil_append, hLsDId]
        refine wp_weaken (hAfter lsD hPD hLD hVD h36D hLoD) ?_
        rintro (_ | _ | _ | _ | _) h <;> first | exact h | cases h
      have hKNe1 : UInt32.ofNat k ≠ 1 := by
        intro hEq; have h1 := congrArg UInt32.toNat hEq
        rw [UInt32.toNat_ofNat_of_lt' hKLt32] at h1; exact hK1 h1
      by_cases hKBig : 536870908 ≤ k
      · have hOom := alloc.oom rel
        have hBigCap := bigAllocate_oom_cap_runs inst.closed inst.oomAt inst.allocAt
          inst.bigAllocAdapted inst.bigAllocFound inst.oomAdapted inst.oomFound hGlob hKBig hKLt32
          (k := ObjectKind.integer.code) (mk := integerSignMagnitudeMarker) (sg := negW) (tail := [])
        refine .oom hProdBig (.inl (by omega)) hOom.1 hOom.2
          (run_trap_of_wp_closed inst.closed hFound (hWideDet _ fun lsD _ _ hVD _ _ _ _ h6D h36D _ => ?_))
        have hLsDId : ({ lsD with values := [] } : Wasm.Locals) = lsD := by
          cases lsD; simp at hVD; subst hVD; rfl
        simp only [List.cons_append, Wasm.wp_localGet_cons, locals_get_mk, h6D,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hKNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, hVD, List.nil_append, hLsDId,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_mk, h36D, h6D]
        exact wp_call_trap hBigCap rfl
      · have hKLt : k < 536870908 := Nat.lt_of_not_le hKBig
        rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
            (by simp [inst.closed]) (by simpa [inst.closed] using inst.allocFound) inst.memory32
            (value := x * y) (by omega) with
          ⟨s', rest, addr, b1, hAllocIn, hAddrFit, hAddrIn, hPagesLe, hCapB1,
            hLiveUnch, _, hAddrLoc, hAllocRun, hRel'⟩ |
          ⟨hNoExact, hNoRoom, hAllocOom, hFullOom, hViewOom⟩
        · have hBytesEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude (x * y))).length) =
              headerBytes + naturalLimbBytes * k := by
            rw [hKEqMag]; unfold align8 headerBytes naturalLimbBytes; omega
          rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
          have hAddrToNat : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' addr.isLt
          have hAddrFit32 : (UInt32.ofNat addr.value).toNat + (headerBytes + naturalLimbBytes * k) ≤ UInt32.size := by
            rw [hAddrToNat]; omega
          have hAddrIn32 : (UInt32.ofNat addr.value).toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
            rw [hAddrToNat]; omega
          have hBigRun := bigAllocate_int_runs inst.closed inst.oomAt inst.allocAt
            inst.bigAllocAdapted inst.bigAllocFound hKLt hAllocRun hAddrIn32
            (sign := integerSign (x * y)) (tail := [])
          set hdrMem := writeIntHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.integer.code
            integerSignMagnitudeMarker (UInt32.ofNat k) (integerSign (x * y))
            (UInt32.ofNat (headerBytes + naturalLimbBytes * k))
          have hHdrPages : hdrMem.pages = b1.mem.pages := rfl
          have hAddrLoc' : a.host.runtime.heap.heapCursor ≤ addr.value ∨
              ∃ rb ∈ a.host.runtime.heap.released,
                rb.address.value = addr.value ∧ rb.bytes = headerBytes + naturalLimbBytes * k :=
            hAddrLoc.elim .inl fun ⟨rb, hrb, hA, hB'⟩ => .inr ⟨rb, hrb, congrArg Word32.value hA, hB'.trans hBytesEq⟩
          have hDisjOf : ∀ {u : UInt32} {z : Int},
              IntWordRel t u z → LiveIntBlock a.host.runtime.heap (Word32.ofUInt32 u) z →
              ((1 &&& intMagWord u z) = 0 →
                (intMagWord u z).toNat + headerBytes + naturalLimbBytes * (naturalLimbs z.natAbs).length ≤
                  (UInt32.ofNat addr.value).toNat ∨
                (UInt32.ofNat addr.value).toNat + (headerBytes + naturalLimbBytes * k) ≤
                  (intMagWord u z).toNat + headerBytes) := by
            intro u z hRepZ hBlkZ hEven
            have hBigZ : WordSize.bits32.isSmallInt z = false := (intMagWord_even_iff hRepZ).mp hEven
            rw [intMagWord_eq_self_of_heap hBigZ, hAddrToNat]
            rcases hBlkZ with ⟨hSm, _⟩ | ⟨_, hEndCur, hNoRel⟩
            · rw [hSm] at hBigZ; cases hBigZ
            · have hUVal : (Word32.ofUInt32 u).value = u.toNat := rfl
              rw [hUVal, integerMagnitude_eq_natAbs] at hEndCur hNoRel
              rcases hAddrLoc' with hBump | ⟨rb, hrb, hEqA, hEqB⟩
              · left; omega
              · rcases hNoRel rb hrb with h1 | h2
                · left; omega
                · right; omega
          have hAgreeOf : ∀ {u : UInt32} {z : Int},
              IntWordRel t u z → LiveIntBlock a.host.runtime.heap (Word32.ofUInt32 u) z →
              ReadsNatural hdrMem (intMagWord u z) z.natAbs := by
            intro u z hRepZ hBlkZ
            have hRZ0 := readsNatural_of_intWordRel hMem hRepZ hMem.size_le
            refine ReadsNatural.of_mem_agree hRZ0 (by rw [hHdrPages]; exact hPagesLe) fun hEven p hLo pHi => ?_
            have hBigZ : WordSize.bits32.isSmallInt z = false := (intMagWord_even_iff hRepZ).mp hEven
            rw [intMagWord_eq_self_of_heap hBigZ] at hLo pHi
            rcases hBlkZ with ⟨hSm, _⟩ | ⟨hBaseZ, hEndCur, hNoRel⟩
            · rw [hSm] at hBigZ; cases hBigZ
            · have hUVal : (Word32.ofUInt32 u).value = u.toNat := rfl
              rw [hUVal] at hBaseZ
              rw [hUVal, integerMagnitude_eq_natAbs] at hEndCur hNoRel
              have hOutHdr : p < (UInt32.ofNat addr.value).toNat ∨ (UInt32.ofNat addr.value).toNat + headerBytes ≤ p := by
                rw [hAddrToNat]
                rcases hAddrLoc' with hBump | ⟨rb, hrb, hEqA, hEqB⟩
                · left; omega
                · rcases hNoRel rb hrb with h1 | h2
                  · left; omega
                  · right; omega
              have hHdrEq : hdrMem.bytes p = b1.mem.bytes p :=
                writeIntHeader32_outside b1.mem
                  (by rw [hAddrToNat]; rw [hB, hL] at hAddrFit; rw [hB]; omega) hOutHdr
              rw [hHdrEq]
              exact hLiveUnch p (by omega) (by omega) fun rb hrb => by
                rcases hNoRel rb hrb with h1 | h2
                · left; omega
                · right; omega
          have hRAHdr : ReadsNatural hdrMem aw x.natAbs := hAgreeOf hRepL hBlkL
          have hRBHdr : ReadsNatural hdrMem bw y.natAbs := hAgreeOf hRepR hBlkR
          have hDisjA := hDisjOf hRepL hBlkL
          have hDisjB := hDisjOf hRepR hBlkR
          refine .allocated hProdBig s' rest addr
            { b1 with mem := writeIntegerBytes b1.mem (UInt32.ofNat addr.value) (x * y) }
            hAllocIn hRel'
            (terminatesWith_of_wp_closed inst.closed hFound (hWideDet _ fun lsD hPD hLD hVD hD0 hD1 hD4 hD5 hD6 hD36 _ => ?_))
          have hLsDId : ({ lsD with values := [] } : Wasm.Locals) = lsD := by
            cases lsD; simp at hVD; subst hVD; rfl
          simp only [List.cons_append, Wasm.wp_localGet_cons, locals_get_mk, hD6,
            Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hKNe1]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, hVD, List.nil_append, hLsDId,
            Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_mk, hD36, hD6, hNegEq]
          apply Wasm.wp_call_tw hBigRun
          rintro _ _ ⟨rfl, rfl⟩
          have hShlK : UInt32.ofNat k <<< (1 % 32 : UInt32) = UInt32.ofNat (2 * k) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' hKLt32,
              UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
            change (k <<< 1) % 4294967296 = 2 * k; rw [Nat.shiftLeft_eq]; omega
          simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk_ge, hPD, hLD,
            show (34 : Nat) ≤ 35 by decide,
            show (2 : Nat) ≤ 9 by decide, show (9 : Nat) < 36 by decide,
            Wasm.wp_localGet_cons, locals_get_mk, setMulLocal_get_ne, ne_eq, not_false_eq_true,
            setMulLocal_params_len, setMulLocal_len, show (6 : Nat) ≠ 9 by decide, hD6,
            Wasm.wp_const_cons, Wasm.wp_shl_cons, hShlK,
            show (2 : Nat) ≤ 8 by decide, show (8 : Nat) < 36 by decide]
          set lsE := setMulLocal (setMulLocal lsD 9 (.i32 (UInt32.ofNat addr.value))) 8 (.i32 (UInt32.ofNat (2 * k)))
          have hPD9 : (setMulLocal lsD 9 (.i32 (UInt32.ofNat addr.value))).params.length = 2 := hPD
          have hPE : lsE.params.length = 2 := hPD
          have hLE : lsE.locals.length = 35 := by simp [lsE, setMulLocal_len, hLD]
          have hVE : lsE.values = [] := hVD
          have hLsEId : ({ params := lsE.params, locals := lsE.locals } : Wasm.Locals) = lsE := by
            cases hE : lsE; simp [hE] at hVE; subst hVE; rfl
          rw [hLsEId]
          apply wp_mulCombaPass_write hPE hLE hVE hxPos hyPos
            (by simp only [lsE]; rw [setMulLocal_get_ne hPD9 (by decide) (by decide),
              setMulLocal_get_ne hPD (by decide) (by decide), hD0])
            (by simp only [lsE]; rw [setMulLocal_get_ne hPD9 (by decide) (by decide),
              setMulLocal_get_ne hPD (by decide) (by decide), hD1])
            hRAHdr hRBHdr hDisjA hDisjB
            (by rw [hNaEq]; simp only [lsE]; rw [setMulLocal_get_ne hPD9 (by decide) (by decide),
              setMulLocal_get_ne hPD (by decide) (by decide), hD4])
            (by rw [hNbEq]; simp only [lsE]; rw [setMulLocal_get_ne hPD9 (by decide) (by decide),
              setMulLocal_get_ne hPD (by decide) (by decide), hD5])
            (by simp only [lsE]; exact setMulLocal_get_eq_ge hPD9 (by rw [setMulLocal_len, hLD]) (by decide) (by decide) (by decide))
            (by simp only [lsE]; rw [setMulLocal_get_ne hPD9 (by decide) (by decide)]
                exact setMulLocal_get_eq_ge hPD hLD (by decide) (by decide) (by decide))
            (by rw [Nat.add_assoc]; exact hAddrFit32)
            (by rw [hHdrPages, hAddrToNat, Nat.add_assoc]; exact hAddrIn)
            (by rw [hNaEq, hU]; omega) (by rw [hNbEq, hU]; omega) (by rw [hNaEq, hNbEq]; omega)
            _ (by decide)
          intro lsF _ _ hVF hPresF
          have h9F : lsF.get 9 = some (.i32 (UInt32.ofNat addr.value)) := by
            rw [hPresF 9 (Or.inl (by decide))]; simp only [lsE]
            rw [setMulLocal_get_ne hPD9 (by decide) (by decide)]
            exact setMulLocal_get_eq_ge hPD hLD (by decide) (by decide) (by decide)
          have hMemEq : writeDigits32Wasm hdrMem (UInt32.ofNat addr.value) (x.natAbs * y.natAbs) (2 * k) =
              writeIntegerBytes b1.mem (UInt32.ofNat addr.value) (x * y) := by
            rw [writeDigits32Wasm_eq_writeLimbsWasm _ (UInt32.ofNat addr.value) (x.natAbs * y.natAbs)
              (by rw [Nat.add_assoc]; exact hAddrFit32)]
            have hWInt := writeLimbsWasm_writeIntHeader32_eq_writeIntegerBytes b1.mem
              (UInt32.ofNat addr.value) (x * y) (by rw [hBytesEq]; exact hAddrFit32)
            dsimp only at hWInt
            have hMagMul : integerMagnitude (x * y) = x.natAbs * y.natAbs := by
              rw [integerMagnitude_eq_natAbs, Int.natAbs_mul]
            rw [hBytesEq, hKEqMag, hMagMul] at hWInt
            exact hWInt
          rw [hMemEq]
          simp only [List.cons_append, Wasm.wp_localGet_cons, locals_get_mk, h9F, hVF,
            Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_extend_wrap_eq,
            Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR]
          exact ⟨trivial, rfl⟩
        · have hBytesEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude (x * y))).length) =
              headerBytes + naturalLimbBytes * k := by
            rw [hKEqMag]; unfold align8 headerBytes naturalLimbBytes; omega
          rw [hBytesEq] at hAllocOom
          have hBigOom := bigAllocate_oom_alloc_runs inst.closed inst.oomAt inst.allocAt
            inst.bigAllocAdapted inst.bigAllocFound hKLt hAllocOom
            (k := ObjectKind.integer.code) (mk := integerSignMagnitudeMarker) (sg := negW) (tail := [])
          refine .oom hProdBig (.inr ⟨hNoExact, hNoRoom⟩) hFullOom hViewOom
            (run_trap_of_wp_closed inst.closed hFound (hWideDet _ fun lsD _ _ hVD _ _ _ _ h6D h36D _ => ?_))
          have hLsDId : ({ lsD with values := [] } : Wasm.Locals) = lsD := by
            cases lsD; simp at hVD; subst hVD; rfl
          simp only [List.cons_append, Wasm.wp_localGet_cons, locals_get_mk, h6D,
            Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hKNe1]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, hVD, List.nil_append, hLsDId,
            Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_mk, h36D, h6D]
          exact wp_call_trap hBigOom rfl

end WasmRefinement

/-! ## Section 5: `Operation` and `HelperEntry tablePrimitives tableHostIn` -/

section Entry

private theorem operation_intMul {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l mulIdx : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {mulActual : FwFunction} {mulFn : Wasm.Function}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Int.mul)
    (hTwo : TwoObjects mod ``Int.mul)
    (inst : IntMulCoreInstalled art.linked (translated art.linked rows) g)
    (hSame : Same ResidentNatArithmetic.intMulFunction mulActual)
    (hAdapt : FirTalos.function art.linked mulActual = .ok mulFn)
    (hFound : (translated art.linked rows).funcs[mulIdx]? = some mulFn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l [.call mulIdx] := by
  set n := translated art.linked rows
  set start := linkedReportFinish art.linked
  set tables := ClosureTables.ofModule hosted.symbolic
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have emitted : FirTalos.ExecSteps.Emitted n := translated_emitted site.bytes
  obtain ⟨op, hHostAt, hOpName, hNotPanic, hParams, hParamsLen, hResultsLen⟩ :=
    natPair_external_host site hOrig hAt hKey hTwo
  obtain ⟨hf', hAt', hReturns, hTraps⟩ := mode.row hHostAt
  have hBase : heapBase ≤ start := store.allocating.startBase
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
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, hBlkR, hCntL, hCntR, hSilent, hOutcome⟩ :=
          unpack_intMul_return site.program hOpName hTwo (store.pinned rel) hNotPanic hParams
            hMir hBase hMemRel hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := intMul_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRepL hRepR hBlkL hBlkR hCntL hCntR (tail := tail)
        cases hRef with
        | immediate hSmall hRun =>
          rcases hOutcome with ⟨_, hVs, rfl⟩ | ⟨hBig, _⟩
          · obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut'] at hRan
            let resW := Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload (x * y)) (smallInt_bound (x * y))
            refine .inl ⟨b, { t with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat resW.value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail, resW]
              rw [hTakeOut]; exact more.withValues _
            · simp only [List.cons_append, List.nil_append] at hRan; rw [← hTvals] at hRan
              exact walk_call hClosed emitted hRan
          · rw [hSmall] at hBig; cases hBig
        | allocated hBig s'W restW addrW b' hHostW hRelW hRun =>
          rcases hOutcome with ⟨hSm, _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
          · rw [hSm] at hBig; cases hBig
          · cases hHostW.symm.trans hHost'
            obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut'] at hRan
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
        | oom hBig hNoRoom _ hViewOom hTrap =>
          rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
          · rcases hOutcome with ⟨hSm, _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · rw [hSm] at hBig; cases hBig
            · exact False.elim (bounded_contradicts_int_oom hHost' hBig hCurLt hCap hNoRoom)
          · obtain ⟨N, hTrap⟩ := hTrap
            have hT := hTrap N (Nat.le_refl _)
            simp only [List.cons_append, List.nil_append] at hT
            rw [← hTvals] at hT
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
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, hBlkR, hCntL, hCntR, hBig, err, hAlErr⟩ :=
          unpack_intMul_trap site.program hOpName hTwo (store.pinned rel) hNotPanic hParams
            hMir hBase hMemRel hHostInv (store.exhausted a' ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := intMul_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRepL hRepR hBlkL hBlkR hCntL hCntR (tail := tail)
        cases hRef with
        | immediate hSm _ => rw [hSm] at hBig; cases hBig
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ _ hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)
          simp only [List.cons_append, List.nil_append] at hT
          rw [← hTvals] at hT
          exact fun rest frames => exhausts_call_trap emitted hT hCut hViewOom

/-- Complete unconditional allocating `HelperEntry tablePrimitives tableHostIn` for `Int.mul`. -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ IntMul.Typed mod n
  owns t := t = .declaration ``Int.mul
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make _ _ p fs := p = [.call (.declaration ResidentNatArithmetic.intMulFunction.name)] ∧
    fs = [ResidentNatArithmetic.intMulFunction]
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
    exact intMul_free
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact IntMul.served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact IntMul.served.related p t }
  installed := intMulInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Int.mul := by
      have eq' : targetOf art.source row = .declaration ``Int.mul := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Int.mul := eq
    rw [teq] at made
    obtain ⟨hCall, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hCall
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨actual, there, move⟩ := moved ResidentNatArithmetic.intMulFunction (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move intMul_still) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have hBodyEq : k.body = ResidentNatArithmetic.intMulFunction.body := same.body
    have hVI : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateIntegerName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hIS : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerSignName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hIC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerCountName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hIH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerHighName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hIL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerLowName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hMI : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeIntegerName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    obtain ⟨inst⟩ := intMulCoreInstalled_of_mem site.compiled site.bytes site.frontier
      hVI hIS hIC hIH hIL hMI hBA
    exact operation_intMul site orig at_ key hTwo inst same adapt func store mode

end Entry

end FirTalos.Linking.Joint.IntMul
