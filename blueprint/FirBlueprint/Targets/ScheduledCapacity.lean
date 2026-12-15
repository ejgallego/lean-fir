import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.WarmPlan
import FirBlueprint.Targets.EmbedFrontier
import FirBlueprint.Targets.EmbedTrap

/-! Exact wasm32 address-space capacity criterion for `prepareTags` on an
arbitrary `PairProgram.Invocation` and arbitrary valid heap cursor, together
with the near-end sharing separation for equal promoted tags. -/

open Fir.Wasm.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem scheduled_encodeTagged_frontier
    {state next : MemoryState} {n : UInt64} {word : Word32}
    (valid : state.FrontierInvariant)
    (encoded : encodeTagged state n = .ok (next, word)) :
    next.FrontierInvariant := by
  by_cases fits : n.toNat ≤ maxImmediatePayload
  · simp only [encodeTagged, fits, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at encoded
    exact encoded.1 ▸ valid
  · simp only [encodeTagged, fits, ↓reduceDIte] at encoded
    exact (allocatePromotedTag_objectRel state next (initialWitness #[] #[]) n word valid encoded).1

private theorem scheduled_encodeTagged_extent_and_positive
    {state next : MemoryState} {n : UInt64} {word : Word32}
    (valid : state.FrontierInvariant)
    (encoded : encodeTagged state n = .ok (next, word))
    (nextPos : 0 < next.heapCursor) :
    next.heapCursor = state.heapCursor + tagBytes n ∧
      next.FrontierInvariant ∧
      0 < state.heapCursor := by
  by_cases fits : n.toNat ≤ maxImmediatePayload
  · simp only [encodeTagged, fits, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at encoded
    obtain ⟨rfl, _⟩ := encoded
    exact ⟨by simp only [tagBytes, fits, ↓reduceIte, Nat.add_zero], valid, nextPos⟩
  · have promoted : allocatePromotedTag state n = .ok (next, word) := by
      simpa only [encodeTagged, fits, ↓reduceDIte] using encoded
    obtain ⟨middle, objectAllocation, _, _⟩ :=
      allocatePromotedTag_decompose state next n word promoted
    obtain ⟨raw, rawAlloc, _, _, _⟩ :=
      MemoryState.allocateObject_header state middle .natural 8 true
        promotedTagMarker 1 0 0 word objectAllocation
    have rawPost :=
      MemoryState.allocate_spec state raw (align8 (headerBytes + 8)) word rawAlloc
    have freshAddress : word.value = state.heapCursor :=
      valid.allocateObject_address objectAllocation
    have statePos : 0 < state.heapCursor := by
      have hClass := rawPost.addressClass
      have hNeZero : word.value ≠ 0 := by
        intro hZero
        simp only [Word32.classify, hZero, ↓reduceIte] at hClass
        cases hClass
      omega
    have stateEnd : state.heapCursor + 0 ≤ wordModulus := by
      have hEnd := rawPost.endWithinAddressSpace
      rw [freshAddress] at hEnd
      omega
    have hExt := encodeTagged_success_extent valid ⟨statePos, stateEnd⟩ encoded
    exact ⟨hExt.1, hExt.2.1, statePos⟩

private theorem scheduled_prepareTags_budget_iff
    (heap : MemoryState) (share : Bool) (a b : UInt64) (reserve : Nat)
    (valid : heap.FrontierInvariant) :
    (∃ next x y,
      prepareTags heap share a b = .ok (next, x, y) ∧
      next.AddressSpaceBudget reserve) ↔
    heap.AddressSpaceBudget (inputBytes share a b + reserve) := by
  constructor
  · rintro ⟨next, x, y, prepared, nextBudget⟩
    unfold prepareTags at prepared
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at prepared
    cases hA : encodeTagged heap a with
    | error _ =>
        rw [hA] at prepared
        cases prepared
    | ok pairA =>
        rcases pairA with ⟨middle, x'⟩
        rw [hA] at prepared
        dsimp only at prepared
        cases hShare : (share && a == b) with
        | true =>
            simp only [hShare, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at prepared
            rcases prepared with ⟨rfl, rfl, rfl⟩
            obtain ⟨cursorEq, _, heapPos⟩ :=
              scheduled_encodeTagged_extent_and_positive valid hA nextBudget.cursorPositive
            refine ⟨heapPos, ?_⟩
            have hEnd := nextBudget.endWithinAddressSpace
            simp only [inputBytes, hShare, ↓reduceIte, Nat.add_zero]
            omega
        | false =>
            simp only [hShare, Bool.false_eq_true, ↓reduceIte] at prepared
            cases hB : encodeTagged middle b with
            | error _ =>
                rw [hB] at prepared
                cases prepared
            | ok pairB =>
                rcases pairB with ⟨final, y'⟩
                rw [hB] at prepared
                simp only [Except.ok.injEq, Prod.mk.injEq] at prepared
                rcases prepared with ⟨rfl, rfl, rfl⟩
                have midValid : middle.FrontierInvariant :=
                  scheduled_encodeTagged_frontier valid hA
                obtain ⟨cursorB, _, midPos⟩ :=
                  scheduled_encodeTagged_extent_and_positive midValid hB nextBudget.cursorPositive
                obtain ⟨cursorA, _, heapPos⟩ :=
                  scheduled_encodeTagged_extent_and_positive valid hA midPos
                refine ⟨heapPos, ?_⟩
                have hEnd := nextBudget.endWithinAddressSpace
                simp only [inputBytes, hShare, Bool.false_eq_true, ↓reduceIte]
                omega
  · intro budget
    have budgetA :
        heap.AddressSpaceBudget
          (tagBytes a + ((if share && a == b then 0 else tagBytes b) + reserve)) := by
      simpa only [inputBytes, Nat.add_assoc] using budget
    obtain ⟨middle, x, hA, _, midBudget, _, _⟩ :=
      encode_total_cost heap a ((if share && a == b then 0 else tagBytes b) + reserve) valid budgetA
    cases hShare : (share && a == b) with
    | true =>
        refine ⟨middle, x, x, ?_, ?_⟩
        · simp only [prepareTags, hA, hShare, ↓reduceIte, Bind.bind, Except.bind,
            Pure.pure, Except.pure]
        · simpa only [hShare, ↓reduceIte, Nat.zero_add] using midBudget
    | false =>
        have midValid : middle.FrontierInvariant :=
          scheduled_encodeTagged_frontier valid hA
        have midBudgetB : middle.AddressSpaceBudget (tagBytes b + reserve) := by
          simpa only [hShare, Bool.false_eq_true, ↓reduceIte] using midBudget
        obtain ⟨next, y, hB, _, nextBudget, _, _⟩ :=
          encode_total_cost middle b reserve midValid midBudgetB
        refine ⟨next, x, y, ?_, nextBudget⟩
        simp only [prepareTags, hA, hShare, Bool.false_eq_true, ↓reduceIte, hB,
          Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem scheduled_inputBytes_equal_large_false
    {a b : UInt64} (same : a = b) (large : maxImmediatePayload < a.toNat) :
    inputBytes false a b = 80 := by
  have notFits : ¬ a.toNat ≤ maxImmediatePayload := Nat.not_le.mpr large
  have hCost : align8 (headerBytes + 8) = 40 := by decide
  subst same
  simp only [inputBytes, tagBytes, notFits, ↓reduceIte, Bool.false_and, Bool.false_eq_true, hCost]

/-- Exact wasm32 address-space criterion for preparing an invocation's tagged
inputs while keeping an arbitrary `reserve` bytes of headroom. Positivity of
`heap.heapCursor` is not required as a separate hypothesis: any allocating path
enforces it through `Word32.classify = .heap`, and an immediate-only path
inherits it from `next.AddressSpaceBudget reserve`. -/
theorem prepareTags_addressSpaceBudget_iff
    (q : Invocation) (heap : MemoryState) (share : Bool) (reserve : Nat)
    (valid : heap.FrontierInvariant) :
    (∃ next x y,
      prepareTags heap share q.a q.b = .ok (next, x, y) ∧
      next.AddressSpaceBudget reserve) ↔
    heap.AddressSpaceBudget (inputBytes share q.a q.b + reserve) :=
  scheduled_prepareTags_budget_iff heap share q.a q.b reserve valid

/-- Exact wasm32 address-space criterion for preparing an invocation's tagged
inputs while retaining the 40-byte reserve required by the `project` closure
allocation. -/
theorem prepareTags_closureReserve_iff
    (q : Invocation) (heap : MemoryState) (share : Bool)
    (valid : heap.FrontierInvariant) :
    (∃ next x y,
      prepareTags heap share q.a q.b = .ok (next, x, y) ∧
      next.AddressSpaceBudget 40) ↔
    heap.AddressSpaceBudget (inputBytes share q.a q.b + 40) :=
  scheduled_prepareTags_budget_iff heap share q.a q.b 40 valid

/-- For equal promoted tags in the near-end closure-reserve window
(`80 ≤ headroom < 120`), sharing succeeds while keeping the 40-byte closure
reserve, whereas independent preparation cannot retain the 40-byte reserve. -/
theorem sharing_advantage_closureReserve
    (q : Invocation) (heap : MemoryState)
    (valid : heap.FrontierInvariant)
    (same : q.a = q.b)
    (large : maxImmediatePayload < q.a.toNat)
    (budget80 : heap.AddressSpaceBudget 80)
    (noBudget120 : ¬ heap.AddressSpaceBudget 120) :
    (∃ next x,
      prepareTags heap true q.a q.b = .ok (next, x, x) ∧
      next.AddressSpaceBudget 40) ∧
    ¬ (∃ next x y,
      prepareTags heap false q.a q.b = .ok (next, x, y) ∧
      next.AddressSpaceBudget 40) := by
  have notFits : ¬ q.a.toNat ≤ maxImmediatePayload := Nat.not_le.mpr large
  have hCost : align8 (headerBytes + 8) = 40 := by decide
  constructor
  · have budgetA :
        heap.AddressSpaceBudget
          ((if q.a.toNat ≤ maxImmediatePayload then 0 else align8 (headerBytes + 8)) + 40) := by
      simpa only [notFits, ↓reduceIte, hCost] using budget80
    obtain ⟨next, x, hA, _, nextBudget, _, _⟩ :=
      encode_total_cost heap q.a 40 valid budgetA
    have hShare : (true && q.a == q.b) = true := by
      simp only [same, Bool.true_and, beq_self_eq_true]
    refine ⟨next, x, ?_, nextBudget⟩
    simp only [prepareTags, hA, hShare, ↓reduceIte, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  · intro unshared
    have budgetUnshared : heap.AddressSpaceBudget (inputBytes false q.a q.b + 40) :=
      (q.prepareTags_closureReserve_iff heap false valid).mp unshared
    have hCost120 : inputBytes false q.a q.b + 40 = 120 := by
      rw [scheduled_inputBytes_equal_large_false same large]
    rw [hCost120] at budgetUnshared
    exact noBudget120 budgetUnshared

/-- For equal promoted tags in the tighter near-end window
(`40 ≤ headroom < 80`), sharing succeeds with one 40-byte promotion, whereas
independent preparation fails outright with `MemoryError.addressSpaceExhausted`
at `heap.heapCursor + 80`. -/
theorem sharing_advantage_prepare_exhausted
    (q : Invocation) (heap : MemoryState)
    (valid : heap.FrontierInvariant)
    (same : q.a = q.b)
    (large : maxImmediatePayload < q.a.toNat)
    (budget40 : heap.AddressSpaceBudget 40)
    (insufficient80 : wordModulus < heap.heapCursor + 80) :
    (∃ next x,
      prepareTags heap true q.a q.b = .ok (next, x, x) ∧
      next.heapCursor = heap.heapCursor + 40 ∧
      next.AddressSpaceBudget 0) ∧
    prepareTags heap false q.a q.b =
      .error (.target (.addressSpaceExhausted (heap.heapCursor + 80))) := by
  have notFits : ¬ q.a.toNat ≤ maxImmediatePayload := Nat.not_le.mpr large
  have hCost : align8 (headerBytes + 8) = 40 := by decide
  have budgetA :
      heap.AddressSpaceBudget
        ((if q.a.toNat ≤ maxImmediatePayload then 0 else align8 (headerBytes + 8)) + 0) := by
    simpa only [notFits, ↓reduceIte, hCost, Nat.add_zero] using budget40
  obtain ⟨middle, x, hA, hMidCursor, hMidBudget, _, _⟩ :=
    encode_total_cost heap q.a 0 valid budgetA
  have hMidCursor40 : middle.heapCursor = heap.heapCursor + 40 := by
    simpa only [notFits, ↓reduceIte, hCost] using hMidCursor
  constructor
  · have hShare : (true && q.a == q.b) = true := by
      simp only [same, Bool.true_and, beq_self_eq_true]
    refine ⟨middle, x, ?_, hMidCursor40, hMidBudget⟩
    simp only [prepareTags, hA, hShare, ↓reduceIte, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  · have largeB : maxImmediatePayload < q.b.toNat := by
      rw [← same]
      exact large
    have hExhaustedB : wordModulus < middle.heapCursor + 40 := by
      omega
    have hFailB :=
      encodeTagged_error_addressSpaceExhausted middle q.b largeB hExhaustedB
    have hMidAligned : align8 middle.heapCursor = heap.heapCursor + 40 := by
      have hMod : heap.heapCursor % 8 = 0 := by
        simpa [target] using valid.cursorAligned
      have hMidMod : middle.heapCursor % 8 = 0 := by
        omega
      rw [align8_eq_of_mod_eq_zero middle.heapCursor hMidMod, hMidCursor40]
    have hReqEnd : align8 middle.heapCursor + 40 = heap.heapCursor + 80 := by
      omega
    rw [hReqEnd] at hFailB
    simp only [prepareTags, hA, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hFailB,
      Bind.bind, Except.bind]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
