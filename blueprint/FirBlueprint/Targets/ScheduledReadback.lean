import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.WarmPost
import FirBlueprint.Targets.InputReadback
import FirBlueprint.Targets.EmbedResult

/-! Concrete `readTag` readback, distinct-payload non-aliasing, and semantic
distinctness for arbitrary `PairProgram.Invocation` schedules.

All results hold for arbitrary `UInt64` payloads (both 31-bit immediates and
promoted heap tags) across any refinement-witness extension `w.Extends w2`,
without assuming word uniqueness when `q.a = q.b`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open NamedEntry ObjectBoundary.Shape

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem scheduled_answer_eq_tagged (q : Invocation) :
    q.answer = .object (.tagged (if q.first then q.a else q.b)) := by
  cases h : q.first <;>
    simp only [Invocation.answer, Invocation.left, Invocation.right, h, Bool.false_eq_true, ↓reduceIte]

private theorem scheduled_word32_eq_of_i32_eq {w₁ w₂ : Word32}
    (h : (Wasm.Value.i32 (UInt32.ofNat w₁.value) : Wasm.Value) =
      .i32 (UInt32.ofNat w₂.value)) :
    w₁ = w₂ := by
  have hUi : UInt32.ofNat w₁.value = UInt32.ofNat w₂.value := Wasm.Value.i32.inj h
  have hNat := congrArg UInt32.toNat hUi
  have hLt₁ : w₁.value < UInt32.size := by
    simpa [wordModulus] using w₁.isLt
  have hLt₂ : w₂.value < UInt32.size := by
    simpa [wordModulus] using w₂.isLt
  have hVal : w₁.value = w₂.value := by
    simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hLt₁, Nat.mod_eq_of_lt hLt₂] using hNat
  cases w₁
  cases w₂
  simp only [Word32.mk.injEq]
  exact hVal

private theorem scheduled_left_ne_right_of_ne (q : Invocation) (hNe : q.a ≠ q.b) :
    q.left ≠ q.right := by
  intro hEq
  exact hNe (ObjectRef.tagged.inj (Value.object.inj hEq))

/-- Exact `readTag` readback for both initial `.tobject` inputs and the
selected output word of an arbitrary `q : Invocation` across any witness
extension `w.Extends w2` and post-consumption live heap
`LiveHeapRel heap w2 q.consumed`.

When `q.a ≠ q.b`, the returned `Word32` and `Wasm.Value` cannot equal the
unselected input. No uniqueness assumption is made when `q.a = q.b`. -/
theorem scheduled_readTag_readback
    (q : Invocation)
    {w w2 : RefinementWitness} {heap : MemoryState}
    {lhs rhs out : Wasm.Value}
    (hLeft : PhysicalValueRel w .tobject lhs q.left)
    (hRight : PhysicalValueRel w .tobject rhs q.right)
    (hExt : w.Extends w2)
    (hLive : LiveHeapRel heap w2 q.consumed)
    (hOut : PhysicalValueRel w2 .tobject out q.answer) :
    ∃ leftWord rightWord outWord : Word32,
      lhs = .i32 (UInt32.ofNat leftWord.value) ∧
      rhs = .i32 (UInt32.ofNat rightWord.value) ∧
      out = .i32 (UInt32.ofNat outWord.value) ∧
      readTag heap leftWord = .ok q.a ∧
      readTag heap rightWord = .ok q.b ∧
      readTag heap outWord = .ok (if q.first then q.a else q.b) ∧
      (q.a ≠ q.b →
        outWord ≠ (if q.first then rightWord else leftWord) ∧
        out ≠ (if q.first then rhs else lhs)) := by
  have hLeft2 : PhysicalValueRel w2 (kind false) lhs (.object (.tagged q.a)) :=
    hLeft.witnessExtension hExt
  have hRight2 : PhysicalValueRel w2 (kind false) rhs (.object (.tagged q.b)) :=
    hRight.witnessExtension hExt
  have hOut2 :
      PhysicalValueRel w2 (kind false) out (.object (.tagged (if q.first then q.a else q.b))) := by
    rw [← scheduled_answer_eq_tagged q]
    exact hOut
  obtain ⟨leftWord, hLhsEq, hReadLeft⟩ :=
    physicalValueRel_tagged_readTag (flag := false) hLive hLeft2
  obtain ⟨rightWord, hRhsEq, hReadRight⟩ :=
    physicalValueRel_tagged_readTag (flag := false) hLive hRight2
  obtain ⟨outWord, hOutEq, hReadOut⟩ :=
    physicalValueRel_tagged_readTag (flag := false) hLive hOut2
  refine ⟨leftWord, rightWord, outWord, hLhsEq, hRhsEq, hOutEq,
    hReadLeft, hReadRight, hReadOut, ?_⟩
  intro hNe
  have hWordNe : outWord ≠ (if q.first then rightWord else leftWord) := by
    intro hEq
    cases hFirst : q.first with
    | false =>
        simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hReadOut hEq
        rw [hEq] at hReadOut
        exact hNe (Except.ok.inj (hReadLeft.symm.trans hReadOut))
    | true =>
        simp only [hFirst, ↓reduceIte] at hReadOut hEq
        rw [hEq] at hReadOut
        exact hNe (Except.ok.inj (hReadOut.symm.trans hReadRight))
  refine ⟨hWordNe, ?_⟩
  intro hValEq
  apply hWordNe
  cases hFirst : q.first with
  | false =>
      simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hValEq ⊢
      rw [hOutEq, hLhsEq] at hValEq
      exact scheduled_word32_eq_of_i32_eq hValEq
  | true =>
      simp only [hFirst, ↓reduceIte] at hValEq ⊢
      rw [hOutEq, hRhsEq] at hValEq
      exact scheduled_word32_eq_of_i32_eq hValEq

/-- Witness-level non-aliasing under any well-formed extended witness `w2`:
when `q.a ≠ q.b`, the `.tobject` physical output refining `q.answer` cannot
equal the unselected `.tobject` physical input. No assumption is made when
`q.a = q.b`. -/
theorem scheduled_answer_ne_unselected
    (q : Invocation)
    {w w2 : RefinementWitness}
    {lhs rhs out : Wasm.Value}
    (wf2 : w2.WellFormed)
    (hLeft : PhysicalValueRel w .tobject lhs q.left)
    (hRight : PhysicalValueRel w .tobject rhs q.right)
    (hExt : w.Extends w2)
    (hOut : PhysicalValueRel w2 .tobject out q.answer)
    (hNe : q.a ≠ q.b) :
    out ≠ (if q.first then rhs else lhs) := by
  intro hEq
  have hLeft2 : PhysicalValueRel w2 .tobject lhs q.left := hLeft.witnessExtension hExt
  have hRight2 : PhysicalValueRel w2 .tobject rhs q.right := hRight.witnessExtension hExt
  cases hFirst : q.first with
  | false =>
      simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hEq
      have hOutRight : PhysicalValueRel w2 .tobject lhs q.right := by
        simpa only [Invocation.answer, hFirst, Bool.false_eq_true, ↓reduceIte, hEq] using hOut
      exact scheduled_left_ne_right_of_ne q hNe
        (physicalValueRel_semantic_unique wf2 hLeft2 hOutRight)
  | true =>
      simp only [hFirst, ↓reduceIte] at hEq
      have hOutLeft : PhysicalValueRel w2 .tobject rhs q.left := by
        simpa only [Invocation.answer, hFirst, ↓reduceIte, hEq] using hOut
      exact scheduled_left_ne_right_of_ne q hNe
        (physicalValueRel_semantic_unique wf2 hOutLeft hRight2)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
