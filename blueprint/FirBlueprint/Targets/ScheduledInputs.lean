import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairKinds
import FirBlueprint.Targets.InputCanonical
import FirBlueprint.Targets.EmbedProjection

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open NamedEntry ObjectBoundary.Shape

private theorem entry_kinds (q : Invocation) :
    declarationParameterKinds? q.source (entry q.steps) = some #[.tobject, .tobject] :=
  entry_declarationParameterKinds? q.first q.steps

private theorem physicalOfLane_word32_ne {w₁ w₂ : Word32} (hNe : w₁ ≠ w₂) :
    physicalOfLane (.word32 w₁) ≠ physicalOfLane (.word32 w₂) := by
  intro hEq
  have hU32 : UInt32.ofNat w₁.value = UInt32.ofNat w₂.value :=
    Wasm.Value.i32.inj hEq
  have hWord : w₁ = w₂ := by
    simpa only [Word32.ofUInt32_ofNat_value] using congrArg Word32.ofUInt32 hU32
  exact hNe hWord

/-- Fresh input encoding for a scheduled `PairProgram.Invocation` entry succeeds
precisely when both tagged payloads fit in wasm32 immediate words. -/
theorem freshInputs?_entry_domain (q : Invocation) :
    (∃ inputs, freshInputs? q.source (entry q.steps) q.args = some inputs) ↔
      q.a.toNat ≤ maxImmediatePayload ∧ q.b.toNat ≤ maxImmediatePayload := by
  rw [freshInputs?_domain q.entry_kinds]
  change (SemanticValuesAtAbi [.tobject, .tobject]
      [.object (.tagged q.a), .object (.tagged q.b)] ∧
      ∀ v ∈ [.object (.tagged q.a), .object (.tagged q.b)], FreshEncodable v) ↔ _
  constructor
  · rintro ⟨_, hFresh⟩
    exact ⟨hFresh (.object (.tagged q.a)) (by simp), hFresh (.object (.tagged q.b)) (by simp)⟩
  · rintro ⟨ha, hb⟩
    refine ⟨.cons (.tobject (.tagged q.a)) (.cons (.tobject (.tagged q.b)) .nil), ?_⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb

/-- Total embedding byte cost for `q.args` matches unshared `inputBytes`. -/
theorem rowBytes_entry (q : Invocation) :
    rowBytes q.args.toList = inputBytes false q.a q.b :=
  rowBytes_objectBoundary_pair q.a q.b

/-- Embedding a scheduled invocation's entry arguments via the compiler's own
parameter classifier matches unshared `prepareTags` unconditionally on every
heap and arbitrary 64-bit tagged payloads, placing the two words in Wasm stack
order `[y, x]`. -/
theorem embedInputs?_entry (q : Invocation) (heap : MemoryState) :
    embedInputs? q.source (entry q.steps) q.args heap =
      (prepareTags heap false q.a q.b).toOption.map fun r =>
        (r.1, [physicalOfLane (.word32 r.2.2), physicalOfLane (.word32 r.2.1)]) := by
  simp only [embedInputs?, q.entry_kinds, Bind.bind, Option.bind]
  exact embedRow?_objectBoundary_pair heap q.a q.b []

/-- Explicit success form of `embedInputs?_entry`. -/
private theorem embedInputs?_entry_eq_some_of_prepareTags (q : Invocation)
    {heap final : MemoryState} {x y : Word32}
    (prep : prepareTags heap false q.a q.b = .ok (final, x, y)) :
    embedInputs? q.source (entry q.steps) q.args heap =
      some (final, [physicalOfLane (.word32 y), physicalOfLane (.word32 x)]) := by
  rw [q.embedInputs?_entry heap, prep]
  rfl

/-- For any scheduled invocation carrying two equal large tagged payloads
(`q.a = q.b`, `maxImmediatePayload < q.a.toNat`) and any frontier-valid heap
with space for independent embedding (`inputBytes false q.a q.b`), fresh input
encoding fails (`none`), whereas shared (`share = true`) and independent
(`share = false`, matching `embedInputs?`) preparation both succeed and diverge:
independent encoding allocates a second promoted cell, yielding a different
second stack word, a different physical stack, and a heap cursor advanced by an
extra `align8 (headerBytes + 8)` bytes. -/
theorem independent_vs_shared_equal_large_tag (q : Invocation) (heap : MemoryState)
    (same : q.a = q.b) (large : maxImmediatePayload < q.a.toNat)
    (valid : heap.FrontierInvariant)
    (budget : heap.AddressSpaceBudget (inputBytes false q.a q.b)) :
    ∃ heapShared heapIndep : MemoryState, ∃ x y : Word32,
      let sharedStack : List Wasm.Value :=
        [physicalOfLane (.word32 x), physicalOfLane (.word32 x)]
      let indepStack : List Wasm.Value :=
        [physicalOfLane (.word32 y), physicalOfLane (.word32 x)]
      prepareTags heap true q.a q.b = .ok (heapShared, x, x) ∧
      prepareTags heap false q.a q.b = .ok (heapIndep, x, y) ∧
      embedInputs? q.source (entry q.steps) q.args heap = some (heapIndep, indepStack) ∧
      freshInputs? q.source (entry q.steps) q.args = none ∧
      x ≠ y ∧
      physicalOfLane (.word32 y) ≠ physicalOfLane (.word32 x) ∧
      indepStack ≠ sharedStack ∧
      heapShared.heapCursor = heap.heapCursor + align8 (headerBytes + 8) ∧
      heapIndep.heapCursor = heapShared.heapCursor + align8 (headerBytes + 8) ∧
      heapIndep.heapCursor ≠ heapShared.heapCursor := by
  have notFitsA : ¬ q.a.toNat ≤ maxImmediatePayload := Nat.not_le.mpr large
  have largeB : maxImmediatePayload < q.b.toNat := by rw [← same]; exact large
  have notFitsB : ¬ q.b.toNat ≤ maxImmediatePayload := Nat.not_le.mpr largeB
  have budgetA :
      heap.AddressSpaceBudget
        ((if q.a.toNat ≤ maxImmediatePayload then 0 else align8 (headerBytes + 8)) +
          align8 (headerBytes + 8)) := by
    simpa only [inputBytes, tagBytes, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      notFitsA, notFitsB] using budget
  obtain ⟨heapShared, x, hEnc1, hCursor1, hBudget1, _, hAddr1⟩ :=
    encode_total_cost heap q.a (align8 (headerBytes + 8)) valid budgetA
  have hCursor1' : heapShared.heapCursor = heap.heapCursor + align8 (headerBytes + 8) := by
    simpa only [notFitsA, ↓reduceIte] using hCursor1
  have hAlloc1 : allocatePromotedTag heap q.a = .ok (heapShared, x) := by
    simpa only [encodeTagged, notFitsA, ↓reduceDIte] using hEnc1
  have valid1 : heapShared.FrontierInvariant :=
    (allocatePromotedTag_objectRel heap heapShared {} q.a x valid hAlloc1).1
  have budgetB :
      heapShared.AddressSpaceBudget
        ((if q.b.toNat ≤ maxImmediatePayload then 0 else align8 (headerBytes + 8)) + 0) := by
    simpa only [notFitsB, ↓reduceIte, Nat.add_zero] using hBudget1
  obtain ⟨heapIndep, y, hEnc2, hCursor2, _, _, hAddr2⟩ :=
    encode_total_cost heapShared q.b 0 valid1 budgetB
  have hCursor2' : heapIndep.heapCursor = heapShared.heapCursor + align8 (headerBytes + 8) := by
    simpa only [notFitsB, ↓reduceIte] using hCursor2
  have hBeq : (q.a == q.b) = true := beq_iff_eq.mpr same
  have hPrepShared : prepareTags heap true q.a q.b = .ok (heapShared, x, x) := by
    simp only [prepareTags, hEnc1, hBeq, Bool.and_self, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure]
  have hPrepIndep : prepareTags heap false q.a q.b = .ok (heapIndep, x, y) := by
    simp only [prepareTags, hEnc1, hEnc2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure]
  have hEmbed :
      embedInputs? q.source (entry q.steps) q.args heap =
        some (heapIndep, [physicalOfLane (.word32 y), physicalOfLane (.word32 x)]) :=
    q.embedInputs?_entry_eq_some_of_prepareTags hPrepIndep
  have hFreshNone : freshInputs? q.source (entry q.steps) q.args = none := by
    cases hFresh : freshInputs? q.source (entry q.steps) q.args with
    | none => rfl
    | some xs =>
        have hImm := (q.freshInputs?_entry_domain).mp ⟨xs, hFresh⟩
        exact False.elim (notFitsA hImm.1)
  have hBlockPos : 0 < align8 (headerBytes + 8) := by decide
  have hValX : x.value = heap.heapCursor := hAddr1 large
  have hValY : y.value = heapShared.heapCursor := hAddr2 largeB
  have hXY : x ≠ y := by
    intro hEq
    have hVal := congrArg Word32.value hEq
    omega
  have hPhysNe : physicalOfLane (.word32 y) ≠ physicalOfLane (.word32 x) :=
    physicalOfLane_word32_ne (Ne.symm hXY)
  have hStackNe :
      [physicalOfLane (.word32 y), physicalOfLane (.word32 x)] ≠
        [physicalOfLane (.word32 x), physicalOfLane (.word32 x)] := by
    intro hEq
    exact hPhysNe (List.cons.inj hEq).1
  have hCursorNe : heapIndep.heapCursor ≠ heapShared.heapCursor := by omega
  exact ⟨heapShared, heapIndep, x, y, hPrepShared, hPrepIndep, hEmbed, hFreshNone,
    hXY, hPhysNe, hStackNe, hCursor1', hCursor2', hCursorNe⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
