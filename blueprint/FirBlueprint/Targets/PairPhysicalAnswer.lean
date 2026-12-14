import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteRuntime
import FirTalos.ConcreteDeclarationCorrectness

/-! The value relation permits an immediate word or a heap address
recorded in the promoted tag table. Both decode to the same payload.
The last lemma concerns the postcondition after allocating a promoted
tag. It makes no claim that the projection itself performs that allocation. -/

open Fir.LeanIR.Impure
open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem answer_eq_tagged (q : Invocation) :
    q.answer = .object (.tagged (if q.first then q.a else q.b)) := by
  cases h : q.first <;> simp [Invocation.answer, Invocation.left, Invocation.right, h]

private theorem ui32_ofNat_word_toNat (word : Word32) :
    (UInt32.ofNat word.value).toNat = word.value := by
  have isLt : word.value < UInt32.size := by
    simpa [wordModulus] using word.isLt
  simp [Nat.mod_eq_of_lt isLt]

private theorem heap_word_ne_immediate_i32 (word : Word32) (payload : UInt64)
    (isHeap : word.classify = .heap) :
    (Wasm.Value.i32 (UInt32.ofNat word.value) : Wasm.Value) ≠
      .i32 (UInt32.ofNat (payload.toNat * 2 + 1)) := by
  intro eq
  injection eq with uiEq
  have toNatEq := congrArg UInt32.toNat uiEq
  rw [ui32_ofNat_word_toNat] at toNatEq
  have oddVal : word.value % 2 = 1 := by
    rw [toNatEq]
    simp only [UInt32.toNat_ofNat']
    have hSize : UInt32.size = 4294967296 := rfl
    omega
  have neZero : word.value ≠ 0 := by omega
  have isImm : word.classify = .immediate := by
    simp [Word32.classify, neZero, oddVal]
  rw [isImm] at isHeap
  cases isHeap

/-- Exact dichotomy for `PhysicalValueRel w .tobject physical q.answer`:
either `physical` is the unique 31-bit immediate encoding (and the selected
payload fits in `maxImmediatePayload`), or it is a promoted-tag heap address
recorded in `w.promotedTags`. -/
theorem physicalAnswer_cases
    (q : Invocation) {w : RefinementWitness} {physical : Wasm.Value}
    (related : PhysicalValueRel w .tobject physical q.answer) :
    (physical = .i32 (UInt32.ofNat ((if q.first then q.a else q.b).toNat * 2 + 1)) ∧
        (if q.first then q.a else q.b).toNat ≤ maxImmediatePayload) ∨
      ∃ address : Word32,
        w.promotedTags.Contains (if q.first then q.a else q.b) address ∧
          physical = .i32 (UInt32.ofNat address.value) := by
  rw [answer_eq_tagged] at related
  cases related with
  | word32 valueRelated =>
      cases valueRelated with
      | tobject objectRelated =>
          cases objectRelated with
          | tagged taggedRelated =>
              cases taggedRelated with
              | immediate _ fits =>
                  exact .inl ⟨rfl, fits⟩
              | promoted found =>
                  exact .inr ⟨_, found, rfl⟩
  | word64 valueRelated =>
      cases valueRelated
  | float32Bits valueRelated =>
      cases valueRelated
  | float64Bits valueRelated =>
      cases valueRelated

/-- Sharpest witness-level uniqueness theorem: when `w` carries no promoted-tag
representation for the selected payload, `PhysicalValueRel w .tobject physical q.answer`
uniquely fixes the physical word and bounds the payload by `maxImmediatePayload`. -/
theorem physicalAnswer_eq_of_not_promoted
    (q : Invocation) {w : RefinementWitness} {physical : Wasm.Value}
    (related : PhysicalValueRel w .tobject physical q.answer)
    (notPromoted : ∀ address,
      ¬ w.promotedTags.Contains (if q.first then q.a else q.b) address) :
    physical = .i32 (UInt32.ofNat ((if q.first then q.a else q.b).toNat * 2 + 1)) ∧
      (if q.first then q.a else q.b).toNat ≤ maxImmediatePayload := by
  rcases q.physicalAnswer_cases related with immediate | ⟨address, found, _⟩
  · exact immediate
  · exact (notPromoted address found).elim

/-- Specialization of `physicalAnswer_eq_of_not_promoted` for a witness with
empty `promotedTags`. -/
theorem physicalAnswer_eq_of_promotedTags_nil
    (q : Invocation) {w : RefinementWitness} {physical : Wasm.Value}
    (related : PhysicalValueRel w .tobject physical q.answer)
    (noPromoted : w.promotedTags = []) :
    physical = .i32 (UInt32.ofNat ((if q.first then q.a else q.b).toNat * 2 + 1)) ∧
      (if q.first then q.a else q.b).toNat ≤ maxImmediatePayload := by
  apply q.physicalAnswer_eq_of_not_promoted related
  intro address found
  simp [PromotedTags.Contains, noPromoted] at found

/-- Unconditional consequences of `RefinedReturnPost q.consumed q.answer .tobject tail`:
clear host failure, a single `i32` word pushed onto `tail` that decodes via
`readTag` to the selected payload, and an exact dichotomy between the unique
immediate word and a live promoted-tag heap object. -/
theorem refinedReturnPost_answer
    (q : Invocation) {tail : List Wasm.Value}
    {store : Wasm.Store Host} {stack : List Wasm.Value}
    (post : RefinedReturnPost q.consumed q.answer .tobject tail store stack) :
    store.host.failure? = none ∧
      ∃ word : Word32,
        stack = .i32 (UInt32.ofNat word.value) :: tail ∧
        readTag store.host.runtime.heap word = .ok (if q.first then q.a else q.b) ∧
        ((word.value = (if q.first then q.a else q.b).toNat * 2 + 1 ∧
            (if q.first then q.a else q.b).toNat ≤ maxImmediatePayload) ∨
          (word.classify = .heap ∧
            ∃ header,
              store.host.runtime.heap.readLiveHeader word = .ok header ∧
              header.isPromotedTag = true)) := by
  obtain ⟨w, physical, runtimeRelated, failureClear, valueRelated, stackEq⟩ := post
  refine ⟨failureClear, ?_⟩
  rw [answer_eq_tagged] at valueRelated
  cases valueRelated with
  | word32 valueRel =>
      cases valueRel with
      | tobject objectRel =>
          cases objectRel with
          | tagged taggedRel =>
              cases taggedRel with
              | immediate _ fits =>
                  refine ⟨Word32.encodeImmediate (if q.first then q.a else q.b).toNat fits,
                    stackEq, ?_, .inl ⟨rfl, fits⟩⟩
                  unfold readTag
                  rw [Word32.classify_encodeImmediate]
                  simp only [Word32.decode_encodeImmediate]
                  change Except.ok (UInt64.ofNat (if q.first then q.a else q.b).toNat) =
                    Except.ok (if q.first then q.a else q.b)
                  rw [UInt64.ofNat_toNat]
              | promoted found =>
                  rename_i address
                  have promotedRel := runtimeRelated.heap.promoted _ _ found
                  have addressHeap := runtimeRelated.heap.witnessWellFormed.promotedHeap _ _ found
                  obtain ⟨header, headerRead, headerKind, persistent, _, marker, _, _⟩ :=
                    promotedRel.header
                  have isPromoted : header.isPromotedTag = true := by
                    simp [Header.isPromotedTag, headerKind, persistent, marker]
                    decide
                  exact ⟨address, stackEq, promotedRel.decoded,
                    .inr ⟨addressHeap, header, headerRead, isPromoted⟩⟩
  | word64 valueRel =>
      cases valueRel
  | float32Bits valueRel =>
      cases valueRel
  | float64Bits valueRel =>
      cases valueRel

/-- Exact word equality and clear failure from `RefinedReturnPost` when the
resulting concrete heap contains no live promoted-tag object header. -/
theorem refinedReturnPost_immediate_of_no_promoted_header
    (q : Invocation) {tail : List Wasm.Value}
    {store : Wasm.Store Host} {stack : List Wasm.Value}
    (post : RefinedReturnPost q.consumed q.answer .tobject tail store stack)
    (noPromoted : ∀ address header,
      store.host.runtime.heap.readLiveHeader address = .ok header →
        header.isPromotedTag = false) :
    store.host.failure? = none ∧
      stack =
        .i32 (UInt32.ofNat ((if q.first then q.a else q.b).toNat * 2 + 1)) :: tail ∧
      (if q.first then q.a else q.b).toNat ≤ maxImmediatePayload := by
  obtain ⟨failureClear, word, stackEq, _, casesWord⟩ := q.refinedReturnPost_answer post
  rcases casesWord with ⟨wordVal, fits⟩ | ⟨_, header, headerRead, isPromoted⟩
  · refine ⟨failureClear, ?_, fits⟩
    rw [stackEq, wordVal]
  · have notPromoted := noPromoted word header headerRead
    rw [notPromoted] at isPromoted
    cases isPromoted

/-- Exact word equality and clear failure from `RefinedReturnPost` when the
returned `i32` carries the immediate tag bit (`v.toNat % 2 = 1`). -/
theorem refinedReturnPost_immediate_of_odd
    (q : Invocation) {tail : List Wasm.Value}
    {store : Wasm.Store Host} {v : UInt32}
    (post : RefinedReturnPost q.consumed q.answer .tobject tail store (.i32 v :: tail))
    (odd : v.toNat % 2 = 1) :
    store.host.failure? = none ∧
      v = UInt32.ofNat ((if q.first then q.a else q.b).toNat * 2 + 1) ∧
      (if q.first then q.a else q.b).toNat ≤ maxImmediatePayload := by
  obtain ⟨failureClear, word, stackEq, _, casesWord⟩ := q.refinedReturnPost_answer post
  injection stackEq with headEq _
  injection headEq with vEq
  rcases casesWord with ⟨wordVal, fits⟩ | ⟨isHeap, _⟩
  · refine ⟨failureClear, ?_, fits⟩
    rw [vEq, wordVal]
  · have wordOdd : word.value % 2 = 1 := by
      rw [vEq, ui32_ofNat_word_toNat] at odd
      exact odd
    have neZero : word.value ≠ 0 := by omega
    have isImm : word.classify = .immediate := by
      simp [Word32.classify, neZero, wordOdd]
    rw [isImm] at isHeap
    cases isHeap

/-- A successful allocation of a promoted tag preserves the runtime
relation and realizes the other encoding of the selected result. -/
theorem refinedReturnPost_promoted_witness
    (q : Invocation) {tail : List Wasm.Value}
    {store : Wasm.Store Host} {w : RefinementWitness}
    {heap' : MemoryState} {address : Word32}
    (runtimeRelated : ConcreteRuntimeRel store.host.runtime w q.consumed)
    (allocated :
      allocatePromotedTag store.host.runtime.heap (if q.first then q.a else q.b) =
        .ok (heap', address)) :
    let store' := replaceHeap store heap'
    RefinedReturnPost q.consumed q.answer .tobject tail store'
      (.i32 (UInt32.ofNat address.value) :: tail) ∧
      (Wasm.Value.i32 (UInt32.ofNat address.value) ≠
        .i32 (UInt32.ofNat ((if q.first then q.a else q.b).toNat * 2 + 1))) := by
  dsimp only
  obtain ⟨_, objectAllocation, _, _⟩ :=
    allocatePromotedTag_decompose store.host.runtime.heap heap'
      (if q.first then q.a else q.b) address allocated
  have freshAddress :=
    runtimeRelated.heap.frontier.allocateObject_address objectAllocation
  have descriptorFresh : ∀ old descriptor,
      w.descriptors.lookup? old = some descriptor →
      address.value ≠ old.value := by
    intro old descriptor found equal
    have owned := runtimeRelated.heap.descriptorsOwned old descriptor found
    simp [headerBytes] at owned
    omega
  have extension :=
    w.promoteTag_extends (if q.first then q.a else q.b) address descriptorFresh
  obtain ⟨heapRelated', valueRelated'⟩ :=
    allocatePromotedTag_liveHeapRel store.host.runtime.heap heap' w q.consumed
      (if q.first then q.a else q.b) address runtimeRelated.heap allocated
  have addressHeap : address.classify = .heap :=
    heapRelated'.witnessWellFormed.promotedHeap _ _
      (RefinementWitness.contains_promoteTag_self w _ address)
  refine ⟨?_, heap_word_ne_immediate_i32 address (if q.first then q.a else q.b) addressHeap⟩
  refine ⟨w.promoteTag (if q.first then q.a else q.b) address,
    .i32 (UInt32.ofNat address.value), ?_, rfl, ?_, rfl⟩
  · exact {
      heap := heapRelated'
      globals := runtimeRelated.globals.witnessExtension extension
      world := runtimeRelated.world
      trace := runtimeRelated.trace.witnessExtension extension }
  · rw [answer_eq_tagged]
    exact .word32 valueRelated'

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
