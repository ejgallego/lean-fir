import FirBlueprint.Targets.ResidentBignumNatAddWasmBytesAllocation

/-! Heap-allocating Nat.add through the closed production Wasm binary. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option pp.maxSteps 350

namespace FirBlueprint.Targets.ResidentBignumNatAddWasmBytes

open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Concrete.ResidentNat
open FirTalos.Correctness (FunctionBodyPost terminatesWith_of_wp_body_at)

open private linkedCandidate from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private validationExternals from Fir.Validation.LCNF
open private natAddTaggedArgument from FirBlueprint.Targets.NatAddResidentLinked

set_option maxHeartbeats 600000 in
private theorem entryFromCold {store : Wasm.Store Host} {left right : UInt32}
    {Post : Wasm.Store Host → List Wasm.Value → Prop}
    (cold : ((1 &&& right) &&& (1 &&& left)) = 0 ∨
      (((1 &&& right) &&& (1 &&& left)) = 1 ∧
        ¬ (right >>> 1) + (left >>> 1) < 2147483648))
    (helper : Wasm.TerminatesWith env adapted 22 store [.i32 right, .i32 left] Post)
    (word : ∀ final values, Post final values → ∃ w : UInt32, values = [.i32 w]) :
    Wasm.TerminatesWith env adapted 0 store [.i32 right, .i32 left] Post := by
  apply terminatesWith_of_wp_body_at (by rfl) adaptedEntry
  simp only [natAddResidentEntry, Wasm.Function.numParams, Wasm.Function.toLocals,
    Wasm.ValueType.zero, List.map_cons, List.map_nil,
    ResidentPrimitives.immediateNaturalPairTest,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_const_cons,
    Wasm.wp_and_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceLT, ↓reduceIte]
  rcases cold with zero | ⟨one, overflow⟩
  all_goals
    first
    | rw [zero]
      apply Wasm.wp_iff_cons (c := 0) (vs := []) rfl
      simp only [ne_self_iff_false, ite_false]
    | rw [one]
      apply Wasm.wp_iff_cons (c := 1) (vs := []) rfl
      simp only [ite_eq_left (show (1 : UInt32) ≠ 0 by decide),
        ResidentPrimitives.immediateNaturalPayload, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
        show (1 % 32 : UInt32) = 1 from rfl, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
        Wasm.wp_ltU_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons,
        List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLT, ↓reduceIte]
      apply Wasm.wp_iff_cons (c := 0) (vs := []) (by simp [overflow])
      simp only [ne_self_iff_false, ite_false]
  all_goals
    change Wasm.wp _ [.localGet 3, .localGet 4, .call 22, .localSet 6] _ _ _ _
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_succ,
      List.getElem?_cons_zero, List.length_cons, List.length_nil]
    apply Wasm.wp_call_tw helper
    intro final values post
    obtain ⟨w, rfl⟩ := word final values post
    simpa [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_ret_cons, Wasm.wp_nil,
      Wasm.Locals.get, Wasm.Locals.set?, FunctionBodyPost, Wasm.Function.numParams,
      natAddResidentEntry] using post

private theorem run_immediateHelper (kind : AbiKind)
    {store final : Wasm.Store Host} {left right : Nat} {addr : UInt32}
    (leftFits : left ≤ maxImmediatePayload) (rightFits : right ≤ maxImmediatePayload)
    (naturalSum : Wasm.TerminatesWith env adapted 7 store
      [.i32 0, .i32 (UInt32.ofNat right), .i32 0, .i32 (UInt32.ofNat left)]
      (fun s vs => s = final ∧ vs = [.i32 addr])) :
    Wasm.TerminatesWith env adapted 22 store
      [natAddImmediateWord right rightFits, natAddImmediateWord left leftFits]
      (fun s vs => s = final ∧ vs = [.i32 addr]) := by
  let inst := installation kind
  have body := adaptedNatAddFunction_body_exact inst.adapted inst.validateNaturalFound
    inst.magnitudeCountFound inst.sumCarryFound inst.magnitudeLowFound inst.magnitudeHighFound
    inst.naturalSumFound inst.allocateFound inst.writeSumFound
  apply terminatesWith_of_wp_body_at inst.notImport inst.installed
  rw [body]
  have lt64 (n : Nat) (fits : n ≤ maxImmediatePayload) : n < UInt64.size := by
    change n ≤ 2147483647 at fits
    change n < 18446744073709551616
    omega
  have leftNat := UInt64.toNat_ofNat_of_lt' (lt64 left leftFits)
  have rightNat := UInt64.toNat_ofNat_of_lt' (lt64 right rightFits)
  let leftWord := Word32.encodeImmediate left leftFits
  let rightWord := Word32.encodeImmediate right rightFits
  have pair : ImmediateNaturalPairRel leftWord rightWord
      (.tagged (UInt64.ofNat left)) (.tagged (UInt64.ofNat right))
      (UInt64.ofNat left) (UInt64.ofNat right) := by
    refine ⟨rfl, rfl, by simpa [leftNat], by simpa [rightNat], ?_, ?_⟩
    · simp [leftWord, leftNat]
    · simp [rightWord, rightNat]
  let args := [natAddImmediateWord right rightFits, natAddImmediateWord left leftFits]
  let locals := inst.targetFunction.toLocals (args.take inst.targetFunction.numParams).reverse
  change Wasm.wp _ _ _ _ {locals with values := []} _
  apply ResidentPrimitives.wp_immediateNaturalPairDispatch (locals := locals) pair
    (tail := []) (by rfl) (by rfl)
  unfold immediateAddProgram
  simp only [List.append_assoc]
  apply ResidentPrimitives.wp_immediateNaturalLeftPayload pair (by rfl)
  simp only [List.cons_append, List.nil_append, Wasm.wp_const_cons]
  apply ResidentPrimitives.wp_immediateNaturalRightPayload pair (by rfl)
  simp only [Wasm.wp_const_cons, leftNat, rightNat]
  apply Wasm.wp_call_tw naturalSum
  rintro _ _ ⟨rfl, rfl⟩
  apply ResidentPrimitives.wp_unsignedI32RoundTrip
  simp only [Wasm.wp_ret_cons]
  exact ⟨rfl, rfl⟩

private theorem decodeBits (left right : Nat)
    (leftFits : left ≤ maxImmediatePayload) (rightFits : right ≤ maxImmediatePayload)
    (overflow : maxImmediatePayload < left + right) :
    let l := UInt32.ofNat (Word32.encodeImmediate left leftFits).value
    let r := UInt32.ofNat (Word32.encodeImmediate right rightFits).value
    (((1 &&& r) &&& (1 &&& l)) = 1 ∧ ¬ (r >>> 1) + (l >>> 1) < 2147483648) ∧
    unsignedSumCarry (UInt32.ofNat left) (UInt32.ofNat right) = 0 ∧
    naturalWordsValue (UInt32.ofNat (left + right)) 0 = left + right := by
  have sumLt : left + right < UInt32.size := by
    change left ≤ 2147483647 at leftFits
    change right ≤ 2147483647 at rightFits
    change left + right < 4294967296
    omega
  have carryZero : ¬ UInt32.ofNat (left + right) < UInt32.ofNat left := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' sumLt,
      UInt32.toNat_ofNat_of_lt' (show left < UInt32.size by omega)]
    omega
  have notSmall : ¬ UInt32.ofNat (left + right) < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' sumLt]
    change ¬ left + right < 2147483648
    change 2147483647 < left + right at overflow
    omega
  simp only [UInt32.and_comm (1 : UInt32), Word32.encodeImmediate_and_one,
    Word32.encodeImmediate_shr_one, uint32_ofNat_add_comm, notSmall, unsignedSumCarry,
    unsignedSumLow, carryZero, ↓reduceIte, naturalWordsValue,
    UInt32.toNat_ofNat_of_lt' sumLt, UInt32.toNat_zero, Nat.mul_zero, Nat.add_zero]
  decide

private theorem immediateSumSourceTagged {left right : Nat}
    (leftFits : left ≤ maxImmediatePayload) (rightFits : right ≤ maxImmediatePayload) :
    left + right ≤ maxTaggedPayload := by
  change left ≤ 2147483647 at leftFits
  change right ≤ 2147483647 at rightFits
  change left + right ≤ 9223372036854775807
  omega

/-- The immediate-overflow post retains the fresh promoted tag and its exact
value, together with the live heap and the resident allocator frontier.
The source tag limit exceeds every sum of two Wasm immediates. The canonical
bignum admission's `heapBacked` field therefore rules out this representation. -/
def ImmediateOverflowPost (value : Nat)
    (final : Wasm.Store Host) (values : List Wasm.Value) : Prop :=
  ∃ after address nextWitness,
    values = [.i32 (UInt32.ofNat address.value)] ∧ address.value = heapBase ∧
    after.heapCursor = heapBase + naturalAllocationBytes value ∧
    after.heapCursor = 1064 ∧
    ResidentAllocatorRel after final 0 ∧
    LiveHeapRel after nextWitness ({} : RuntimeState) ∧
    PromotedTagRel after nextWitness (UInt64.ofNat value) address ∧
    ValueRel nextWitness .tobject (.word32 address) (natAddTaggedValue value)

private theorem immediateOverflow (kind : AbiKind)
    (left right : Nat) (leftFits : left ≤ maxImmediatePayload) (rightFits : right ≤ maxImmediatePayload)
    (overflow : maxImmediatePayload < left + right) :
    Wasm.TerminatesWith env decoded 0 (FirTalos.Concrete.initialStore (linkedCandidate kind) decoded)
      [natAddImmediateWord right rightFits, natAddImmediateWord left leftFits]
      (ImmediateOverflowPost (left + right)) := by
  let linked := linkedCandidate kind
  let store := FirTalos.Concrete.initialStore linked decoded
  have ⟨cold, carryZero, valueEq⟩ := decodeBits left right leftFits rightFits overflow
  have tagged := immediateSumSourceTagged leftFits rightFits
  have room : HasRoom MemoryState.initial store 40 := by
    constructor
    · decide
    · change 1 ≤ Wasm.Module.memoryHardCap
      decide
  obtain ⟨after, address, final, allocated, fresh, cursor, related, make⟩ :=
    run_makeNaturalAllocation kind MemoryState.initial_frontierInvariant (initialAllocator linked)
      (low := UInt32.ofNat (left + right)) (high := 0) (by rw [valueEq]; exact overflow) room
  rw [valueEq] at allocated
  have live := LiveHeapRel.initial linked.closureDispatch linked.closureDescriptors
  have promoted : allocatePromotedTag MemoryState.initial (UInt64.ofNat (left + right)) =
      .ok (after, address) := by
    have srcLt : left + right < UInt64.size := by
      change left + right ≤ 9223372036854775807 at tagged
      change left + right < 18446744073709551616
      omega
    simpa only [allocateNatural, ite_eq_left tagged, encodeTagged,
      UInt64.toNat_ofNat_of_lt' srcLt, dite_eq_right (Nat.not_le.mpr overflow)] using allocated
  obtain ⟨nextLive, valueRel⟩ := allocatePromotedTag_liveHeapRel
    MemoryState.initial after _ _ (UInt64.ofNat (left + right)) address live promoted
  have tagRel := (allocatePromotedTag_objectRel MemoryState.initial after
    (initialWitness linked.closureDispatch linked.closureDescriptors)
    (UInt64.ofNat (left + right)) address MemoryState.initial_frontierInvariant promoted).2
  have sumRun : Wasm.TerminatesWith env adapted 7 store
      [.i32 0, .i32 (UInt32.ofNat right), .i32 0, .i32 (UInt32.ofNat left)]
      (fun s vs => s = final ∧ vs = [.i32 (UInt32.ofNat address.value)]) := by
    apply terminatesWith_unsignedSum_to (tail := []) (rest := []) (makeIndex := 6)
      (by decide) (by simp [unsignedSumHigh, unsignedSumHighBase, carryZero]) ?_ rfl rfl
    change Wasm.TerminatesWith env adapted 6 store
      [.i32 (unsignedSumHigh (UInt32.ofNat left) 0 (UInt32.ofNat right) 0),
        .i32 (unsignedSumLow (UInt32.ofNat left) (UInt32.ofNat right))] _
    simpa only [unsignedSumHigh, unsignedSumHighBase, carryZero, UInt32.add_zero,
      unsignedSumLow, uint32_ofNat_add_comm] using make
  have helper := run_immediateHelper kind leftFits rightFits sumRun
  have run := entryFromCold (.inr cold) helper (fun _ _ h => ⟨_, h.2⟩)
  apply terminatesWith_of_decodedCoreModule moduleAgreement
  apply terminatesWith_conseq run
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨after, address, _, rfl, fresh, ?_, cursor, related, nextLive, tagRel, valueRel⟩
  simpa [naturalAllocationBytes, tagged, Nat.not_le.mpr overflow, MemoryState.initial,
    headerBytes, target, align8] using cursor

/-- Every pair of immediate inputs whose sum overflows the Wasm immediate
range executes the production export with the source interpreter's exact Nat
value and a related, freshly allocated promoted tag. -/
theorem natAddImmediateOverflowWasmBytes_unconditional :
    ∃ linked, ProductionBinary linked ∧
      ∀ left right (leftFits : left ≤ maxImmediatePayload) (rightFits : right ≤ maxImmediatePayload),
        maxImmediatePayload < left + right →
        (∃ observation, ExecEvaluates validationExternals
          (initialState natAddProgram natAddDeclaration.name
            #[natAddTaggedValue left, natAddTaggedValue right] {}) observation ∧
          observation.outcome = .returned (natAddTaggedValue (left + right)) ∧ observation.heap = []) ∧
        Wasm.TerminatesWith env decoded 0 (FirTalos.Concrete.initialStore linked decoded)
          [natAddImmediateWord right rightFits, natAddImmediateWord left leftFits]
          (ImmediateOverflowPost (left + right)) := by
  let kind := AbiKind.tobject
  have production : ProductionBinary (linkedCandidate kind) := productionBinary
  refine ⟨_, production, fun left right leftFits rightFits overflow => ⟨?_, ?_⟩⟩
  · obtain ⟨steps, done, _⟩ := natAddCapturedExecution {} (natAddTaggedValue left)
      (natAddTaggedValue right) left right (natAddTaggedArgument {} left leftFits)
      (natAddTaggedArgument {} right rightFits)
    have tagged := immediateSumSourceTagged leftFits rightFits
    refine ⟨_, ⟨5, _, steps, done⟩, ?_, ?_⟩
    · simp [observe, natAddCapturedFinalValue, literal, tagged, natAddTaggedValue]
    · simp [observe, natAddCapturedFinalState, natAddCapturedFinalRuntime,
        semanticNaturalExternalResponse, literal, tagged]
  · exact immediateOverflow kind left right leftFits rightFits overflow

/-- The actual allocation request selected by the checked count/carry prepass. -/
def heapAddBytes (lh rh : Header) (l r : Nat) : Nat :=
  headerBytes + target.semanticSlotBytes *
    ((checkedNaturalAddCount lh rh).toNat + (checkedNaturalAddCarry lh rh l r).toNat)

private theorem heapResources (kind : AbiKind)
    {before : MemoryState} {store : Wasm.Store Host} {left right : Word32}
    {lv rv : Nat} {lh rh : Header}
    (valid : before.FrontierInvariant) (allocatorRel : ResidentAllocatorRel before store 0)
    (la : NaturalValidatorAdmission before left lv lh)
    (ra : NaturalValidatorAdmission before right rv rh)
    (room : HasRoom before store (heapAddBytes lh rh lv rv)) :
    CheckedNaturalAddProducerResources env adapted (sum kind).makeNaturalIndex store before lv rv lh rh := by
  constructor
  · intro one
    have facts := checkedNaturalAddResultCount_eq_one_facts la ra one
    have cost : heapAddBytes lh rh lv rv = 40 := by
      simp [heapAddBytes, facts.countOne, facts.carryZero, target, headerBytes]
    rw [cost] at room
    have large : maxImmediatePayload < lv + rv := by
      have := la.heapBacked
      have : maxImmediatePayload ≤ maxTaggedPayload := by decide
      omega
    rw [facts.valueEq] at large
    obtain ⟨after, addr, final, allocated, _, _, allocatorAfter, make⟩ :=
      run_makeNaturalAllocation kind valid allocatorRel large room
    refine ⟨after, addr, final, ?_, allocatorAfter.toResidentMemoryRel, make⟩
    rwa [facts.valueEq]
  · intro _
    let count := (checkedNaturalAddCount lh rh).toNat + (checkedNaturalAddCarry lh rh lv rv).toNat
    have endFits : before.heapCursor + (32 + 8 * count) < 4294967296 := room.1
    have front : 1024 ≤ before.heapCursor := allocatorRel.frontierBase
    have countFits : count < 536870908 := by omega
    have aligned : align8 (headerBytes + target.semanticSlotBytes * count) =
        heapAddBytes lh rh lv rv := by
      apply align8_eq_of_mod_eq_zero
      change (32 + 8 * count) % 8 = 0
      omega
    obtain ⟨allocated, address, allocation⟩ :=
      before.allocateObject_eq_ok_of_capacity .natural (target.semanticSlotBytes * count)
        false bigNaturalMarker (UInt32.ofNat count) 0 0 valid.cursorAligned
        (by
          unfold MemoryState.AllocationCapacity
          rw [align8_align8, aligned]
          exact ⟨by omega, Nat.le_of_lt room.1⟩)
    have addressEq := valid.allocateObject_address allocation
    have cursor := MemoryState.allocateObject_extent allocation
    rw [addressEq, aligned] at cursor
    refine ⟨allocated, address, countFits, allocation, ?_, ?_⟩
    · rw [cursor]; exact room.1
    · rw [cursor, ← decodedCap_eq]; exact room.2

private theorem heapBignum (kind : AbiKind)
    {before : MemoryState} {store : Wasm.Store Host} {left right : Word32}
    {lv rv : Nat} {lh rh : Header} {witness : RefinementWitness} {runtime : RuntimeState}
    (allocatorRel : ResidentAllocatorRel before store 0) (live : LiveHeapRel before witness runtime)
    (leftObj : NaturalObjectRel before left lv lh)
    (la : NaturalValidatorAdmission before left lv lh)
    (rightObj : NaturalObjectRel before right rv rh)
    (ra : NaturalValidatorAdmission before right rv rh)
    (room : HasRoom before store (heapAddBytes lh rh lv rv)) :
    Wasm.TerminatesWith env decoded 0 store [.i32 (UInt32.ofNat right.value), .i32 (UInt32.ofNat left.value)]
      (fun final values => CheckedNaturalAddPost witness runtime (lv + rv) [] (.Return final values)) := by
  have leftHeap := (MemoryState.PrefixExtension.readLiveHeader_facts before left lh la.headerRead).1
  have leftBit := FirTalos.Concrete.ResidentBigNumeric.heapWord_selected left leftHeap
  have helper := (installation kind).terminatesWith_heap_of_admissions
    (tail := []) leftObj la rightObj ra live.frontier allocatorRel live
    (heapResources kind live.frontier allocatorRel la ra room)
  apply terminatesWith_of_decodedCoreModule moduleAgreement
  apply entryFromCold (Post := fun final values =>
    CheckedNaturalAddPost witness runtime (lv + rv) [] (.Return final values))
  · left
    rw [leftBit]
    simp
  · exact helper
  · intro final values post
    obtain ⟨_, _, word, _, _, _, _, _, _, _, eq, _⟩ := post
    exact ⟨UInt32.ofNat word.value, (Wasm.Continuation.Return.inj eq).2⟩

/-- Arbitrary canonical heap bignums add on the same closed binary. Capacity
is stated in bytes and pages for the computed count/carry, and covers growth. -/
theorem natAddHeapBignumWasmBytes_unconditional :
    ∃ linked, ProductionBinary linked ∧
      ∀ {before : MemoryState} {store : Wasm.Store Host} {left right : Word32}
        {lv rv : Nat} {lh rh : Header} {witness : RefinementWitness} {runtime : RuntimeState},
        ResidentAllocatorRel before store 0 → LiveHeapRel before witness runtime →
        NaturalObjectRel before left lv lh → NaturalValidatorAdmission before left lv lh →
        NaturalObjectRel before right rv rh → NaturalValidatorAdmission before right rv rh →
        HasRoom before store (heapAddBytes lh rh lv rv) →
        Wasm.TerminatesWith env decoded 0 store
          [.i32 (UInt32.ofNat right.value), .i32 (UInt32.ofNat left.value)]
          (fun final values =>
            CheckedNaturalAddPost witness runtime (lv + rv) [] (.Return final values)) := by
  let kind := AbiKind.tobject
  have production : ProductionBinary (linkedCandidate kind) := productionBinary
  exact ⟨_, production, heapBignum kind⟩

/-- The first allocating input pair returns a promoted Nat at address 1024. -/
theorem natAddOverflow_2147483647_1_wasmBytes :
    ∃ linked, ProductionBinary linked ∧
      Wasm.TerminatesWith env decoded 0 (FirTalos.Concrete.initialStore linked decoded)
        [.i32 3, .i32 4294967295] (ImmediateOverflowPost 2147483648) := by
  let kind := AbiKind.tobject
  have production : ProductionBinary (linkedCandidate kind) := productionBinary
  exact ⟨_, production, immediateOverflow kind 2147483647 1 (by decide) (by decide) (by decide)⟩

private theorem runChecked {store : Wasm.Store Host} {args : List Wasm.Value}
    {Post : Wasm.Store Host → List Wasm.Value → Prop} (fuel : Nat)
    (evaluated : match Wasm.run fuel decoded 0 store args env with
      | .Success values final => Post final values
      | _ => False) :
    Wasm.TerminatesWith env decoded 0 store args Post := by
  cases h : Wasm.run fuel decoded 0 store args env <;> rw [h] at evaluated
  · exact Wasm.TerminatesWith.of_run fuel _ _ h evaluated
  all_goals contradiction

section ConcreteExecution

-- Keep the physical store constructor independent of the W6 host's
-- concrete heap during kernel evaluation of the closed call.
private def initialLinearStore (host : Host) : Wasm.Store Host :=
  { mem := Wasm.Mem.empty 1, globals := { globals := [.i32 1024] },
    globalIds := [0], functionIds := List.range 23, memoryIds := [0],
    memoryCaps := [65536], host }

private theorem initialLinearStore_eq (linked : Fir.Wasm.Module) :
    FirTalos.Concrete.initialStore linked decoded =
      initialLinearStore (FirTalos.Concrete.initialHost linked FirTalos.Concrete.rejectExternalImpl) := rfl

attribute [local cbv_opaque] Wasm.runTail Wasm.execOne Wasm.run Wasm.exec Wasm.TerminatesWith
attribute [local cbv_eval] Wasm.run.eq_1 Wasm.exec.eq_1 Wasm.exec.eq_2 Wasm.execOne.eq_def

/-- Exact pointers, payloads, and allocator frontiers for the chained calls. -/
def ChainedResult (middle : Wasm.Store Host) (values : List Wasm.Value) : Prop :=
  values = [.i32 1024] ∧ middle.globals.globals[0]? = some (.i32 1064) ∧
  middle.mem.read64 1056 = 2147483648 ∧
  Wasm.TerminatesWith env decoded 0 middle [.i32 1024, .i32 1024]
    (fun final result =>
      result = [.i32 1064] ∧ final.globals.globals[0]? = some (.i32 1104) ∧
      final.mem.read32 1080 = promotedTagMarker ∧ final.mem.read32 1084 = 1 ∧
      final.mem.read64 1096 = 4294967296)

set_option maxHeartbeats 1500000 in
set_option cbv.maxSteps 2000000 in
private theorem chainedRun (host : Host) :
    Wasm.TerminatesWith env decoded 0 (initialLinearStore host) [.i32 3, .i32 4294967295]
      ChainedResult := by
  apply runChecked 30
  cbv
  repeat' first | rfl | apply And.intro
  apply runChecked 30
  cbv
  repeat' first | rfl | apply And.intro

/-- Two invocations of the very same export. The pointer returned by the
first invocation is used twice by the second one. The second object's
64-bit payload is 2^32, and its header records a single promoted limb. -/
theorem natAddChained_2p31_plus_2p31_wasmBytes :
    ∃ linked, ProductionBinary linked ∧
      Wasm.TerminatesWith env decoded 0 (FirTalos.Concrete.initialStore linked decoded)
        [.i32 3, .i32 4294967295] ChainedResult := by
  refine ⟨_, productionBinary, ?_⟩
  rw [initialLinearStore_eq]
  exact chainedRun _

end ConcreteExecution

/-- Instantiation of the arbitrary-limb theorem on a canonical two-limb
input, with the exact source result 2^65. -/
theorem natAddHeap_2p65_wasmBytes :
    ∃ linked, ProductionBinary linked ∧
      ∃ (before : MemoryState) (word : Word32) (header : Header)
        (witness : RefinementWitness) (runtime : RuntimeState),
        NaturalObjectRel before word (2^64) header ∧
        Wasm.TerminatesWith env decoded 0 (seededStore linked before)
          [.i32 (UInt32.ofNat word.value), .i32 (UInt32.ofNat word.value)]
          (fun final values => CheckedNaturalAddPost witness runtime (2^65) [] (.Return final values)) := by
  let linked := linkedCandidate .tobject
  obtain ⟨before, word, header, witness, runtime, al, live, obj, admits, count, room⟩ := twoLimbSeed linked
  refine ⟨linked, productionBinary, before, word, header, witness, runtime, obj, ?_⟩
  have size : heapAddBytes header header (2^64) (2^64) = 48 := by
    simp only [heapAddBytes, checkedNaturalAddCarry, checkedNaturalAddCount, checkedMaxCountWord, count]
    cbv
  exact heapBignum .tobject al live obj admits obj admits (size.symm ▸ room)

end FirBlueprint.Targets.ResidentBignumNatAddWasmBytes
