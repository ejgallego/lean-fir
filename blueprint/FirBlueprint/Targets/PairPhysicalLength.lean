import FirBlueprint.Targets.PairNumericCheck

/-! Exact physical Wasm code-size formulas for `ScheduleIndices.body` across
arbitrary reference-count schedules.

We distinguish the top-level instruction list length `i.body.length` from the
total recursive static instruction count `i.body.allInstrs.length`, accounting
for both nested closure-dispatch arms (`project` and `main`). Adding repeated
count steps without introducing any new distinct `(Bool × Nat)` operation
strictly increases both physical code-size measures while keeping the module
import count unchanged. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open private numericTape from FirBlueprint.Targets.CoreFragmentAcceptance

private theorem allInstrs_append (p₁ p₂ : _root_.Wasm.Program) :
    _root_.Wasm.Program.allInstrs (p₁ ++ p₂) =
      _root_.Wasm.Program.allInstrs p₁ ++ _root_.Wasm.Program.allInstrs p₂ := by
  rw [numericTape (p₁ ++ p₂), List.flatMap_append,
    ← numericTape p₁, ← numericTape p₂]

private theorem countTape_length (ids : List Nat) :
    (ids.flatMap (fun id => [_root_.Wasm.Instruction.localGet 2, .call id])).length =
      2 * ids.length := by
  induction ids with
  | nil => simp
  | cons id rest ih =>
    simp [ih]
    omega

private theorem countTape_allInstrs_length (ids : List Nat) :
    (_root_.Wasm.Program.allInstrs
        (ids.flatMap (fun id => [_root_.Wasm.Instruction.localGet 2, .call id]))).length =
      2 * ids.length := by
  induction ids with
  | nil =>
    rw [List.flatMap_nil, numericTape]
    rfl
  | cons id rest ih =>
    rw [List.flatMap_cons, allInstrs_append, List.length_append, ih]
    have hPair :
        (_root_.Wasm.Program.allInstrs [_root_.Wasm.Instruction.localGet 2, .call id]).length = 2 := by
      rw [numericTape]
      rfl
    rw [hPair, List.length_cons]
    omega

private theorem dispatchBranchTape_length
    (match0 partialIdx match1 fieldIdx declIdx : Nat) (rest : _root_.Wasm.Program) :
    (dispatchBranchTape match0 partialIdx match1 fieldIdx declIdx rest).length = 3 := rfl

private theorem dispatchTape_length
    (projMatch0 projPartial projMatch1 projField
     mainMatch0 mainPartial mainMatch1 mainField importCount : Nat) :
    (dispatchTape projMatch0 projPartial projMatch1 projField
      mainMatch0 mainPartial mainMatch1 mainField importCount).length = 4 := by
  unfold dispatchTape
  rw [List.length_append, dispatchBranchTape_length]
  rfl

private theorem dispatchBranchTape_allInstrs_length
    (match0 partialIdx match1 fieldIdx declIdx : Nat) (rest : _root_.Wasm.Program) :
    (dispatchBranchTape match0 partialIdx match1 fieldIdx declIdx rest).allInstrs.length =
      14 + rest.allInstrs.length := by
  unfold dispatchBranchTape
  rw [numericTape]
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.append_nil, List.length_cons, List.length_append]
  have hThen1 :
      (_root_.Wasm.Program.allInstrs
        [_root_.Wasm.Instruction.localGet 1, .call partialIdx, .localSet 3]).length = 3 := by
    rw [numericTape]
    rfl
  have hThen2 :
      (_root_.Wasm.Program.allInstrs
        [_root_.Wasm.Instruction.localGet 2, .call fieldIdx,
         .localGet 1, .call declIdx, .localSet 3]).length = 5 := by
    rw [numericTape]
    rfl
  have hElse1 :
      (_root_.Wasm.Program.allInstrs
        [_root_.Wasm.Instruction.localGet 2, .call match1,
         .iff 0 0 [.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3]
           rest]).length = 8 + rest.allInstrs.length := by
    rw [numericTape]
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.length_cons, List.length_append, hThen2]
    omega
  rw [hThen1, hElse1]
  omega

private theorem dispatchTape_allInstrs_length
    (projMatch0 projPartial projMatch1 projField
     mainMatch0 mainPartial mainMatch1 mainField importCount : Nat) :
    (dispatchTape projMatch0 projPartial projMatch1 projField
      mainMatch0 mainPartial mainMatch1 mainField importCount).allInstrs.length = 30 := by
  unfold dispatchTape
  rw [allInstrs_append, List.length_append,
    dispatchBranchTape_allInstrs_length, dispatchBranchTape_allInstrs_length]
  have hUnreach : (_root_.Wasm.Program.allInstrs [_root_.Wasm.Instruction.unreachable]).length = 1 := by
    rw [numericTape]
    rfl
  have hGet3 : (_root_.Wasm.Program.allInstrs [_root_.Wasm.Instruction.localGet 3]).length = 1 := by
    rw [numericTape]
    rfl
  rw [hUnreach, hGet3]

/-- Exact top-level Wasm instruction list length of `i.body`:
3 capture instructions + `2 * q.steps.length` count instructions +
4 top-level dispatch instructions + 3 return-tail instructions. -/
theorem ScheduleIndices.body_length {q : Invocation} (i : ScheduleIndices q) :
    i.body.length = 10 + 2 * q.steps.length := by
  unfold ScheduleIndices.body
  simp only [List.length_append, countTape_length, dispatchTape_length,
    List.length_cons, List.length_nil]
  have hCounts : i.counts.length = q.steps.length := i.paired.length_eq.symm
  rw [hCounts]
  omega

/-- Exact recursive static Wasm instruction count `i.body.allInstrs.length`,
including both nested closure-dispatch arms (`14` instructions per arm, plus
`1` unreachable fallback and `1` post-dispatch read, totaling `30` static
instructions for `dispatchTape`):
3 capture instructions + `2 * q.steps.length` count instructions +
30 static dispatch instructions + 3 return-tail instructions. -/
theorem ScheduleIndices.body_allInstrs_length {q : Invocation} (i : ScheduleIndices q) :
    i.body.allInstrs.length = 36 + 2 * q.steps.length := by
  unfold ScheduleIndices.body
  rw [allInstrs_append, allInstrs_append, allInstrs_append]
  simp only [List.length_append, countTape_allInstrs_length, dispatchTape_allInstrs_length]
  have hCapture :
      (_root_.Wasm.Program.allInstrs
        [_root_.Wasm.Instruction.localGet 0, .call i.projPartial, .localSet 2]).length = 3 := by
    rw [numericTape]
    rfl
  have hTail :
      (_root_.Wasm.Program.allInstrs
        [_root_.Wasm.Instruction.localSet 3, .localGet 3, .ret]).length = 3 := by
    rw [numericTape]
    rfl
  have hCounts : i.counts.length = q.steps.length := i.paired.length_eq.symm
  rw [hCapture, hTail, hCounts]
  omega

/-- Strictly lengthening a schedule without increasing its distinct operation
count strictly increases both top-level and recursive static physical code size
while keeping the symbolic module import count unchanged. -/
theorem repeated_steps_grow_code_preserve_imports
    {q₁ q₂ : Invocation} (i₁ : ScheduleIndices q₁) (i₂ : ScheduleIndices q₂)
    (hLen : q₁.steps.length < q₂.steps.length)
    (hDistinct : q₂.steps.eraseDups.length = q₁.steps.eraseDups.length) :
    i₁.body.length < i₂.body.length ∧
      i₁.body.allInstrs.length < i₂.body.allInstrs.length ∧
      q₂.symbolicModule.imports.size = q₁.symbolicModule.imports.size := by
  refine ⟨?_, ?_, ?_⟩
  · rw [i₁.body_length, i₂.body_length]
    omega
  · rw [i₁.body_allInstrs_length, i₂.body_allInstrs_length]
    omega
  · rw [q₂.imports_size_eq, q₁.imports_size_eq, hDistinct]

/-- Appending any nonempty list of already-present count steps strictly
increases both top-level and recursive static physical code size while
preserving the symbolic module import count. -/
theorem append_existing_steps_grow_code_preserve_imports
    {q₁ q₂ : Invocation} (i₁ : ScheduleIndices q₁) (i₂ : ScheduleIndices q₂)
    (extra : List (Bool × Nat)) (hNonempty : extra ≠ [])
    (hSteps : q₂.steps = q₁.steps ++ extra)
    (hExisting : ∀ s ∈ extra, s ∈ q₁.steps) :
    i₁.body.length < i₂.body.length ∧
      i₁.body.allInstrs.length < i₂.body.allInstrs.length ∧
      q₂.symbolicModule.imports.size = q₁.symbolicModule.imports.size := by
  have hExtraPos : 0 < extra.length := List.length_pos_iff.mpr hNonempty
  have hLen : q₁.steps.length < q₂.steps.length := by
    rw [hSteps, List.length_append]
    omega
  have hDistinct : q₂.steps.eraseDups.length = q₁.steps.eraseDups.length := by
    apply List.Perm.length_eq
    refine (List.perm_ext_iff_of_nodup List.nodup_eraseDups List.nodup_eraseDups).mpr ?_
    intro s
    rw [List.mem_eraseDups, List.mem_eraseDups, hSteps, List.mem_append]
    exact ⟨fun h => h.elim id (hExisting s), Or.inl⟩
  exact repeated_steps_grow_code_preserve_imports i₁ i₂ hLen hDistinct

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
