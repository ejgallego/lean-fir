import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairScheduleReturns

/-! Balanced reference-count schedules alone do not bound the number of distinct
scheduled operations below `UInt32.size`. Alternating increments and decrements
of distinct amounts `1 .. n` keep the running count in `[1, n + 1]` while
requiring `2 * n` distinct count imports, proving that the width bound
`8 + steps.eraseDups.length ≤ UInt32.size` is a genuine premise on pair export. -/

open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Parametric alternating schedule executing `inc k` immediately followed by
`dec k` for each `k = 1 .. n`. -/
def alternatingSchedule : Nat → List (Bool × Nat)
  | 0 => []
  | n + 1 => alternatingSchedule n ++ [(true, n + 1), (false, n + 1)]

private theorem rcBalance_pair_step {k : Nat} (hFit : 1 + k < UInt32.size) :
    rcBalance 1 [(true, k), (false, k)] = some 1 := by
  have hLt : k < 1 + k := by omega
  have hSub : 1 + k - k = 1 := by omega
  simp only [rcBalance, hFit, hLt, hSub, ↓reduceIte]

private theorem mem_alternatingSchedule_iff {n : Nat} {step : Bool × Nat} :
    step ∈ alternatingSchedule n ↔ 1 ≤ step.2 ∧ step.2 ≤ n := by
  induction n with
  | zero =>
    simp only [alternatingSchedule, List.not_mem_nil, false_iff]
    omega
  | succ n ih =>
    simp only [alternatingSchedule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    rcases step with ⟨b, k⟩
    constructor
    · rintro (⟨hLo, hHi⟩ | hT | hF)
      · exact ⟨hLo, Nat.le_succ_of_le hHi⟩
      · cases hT
        exact ⟨Nat.succ_pos n, Nat.le_refl _⟩
      · cases hF
        exact ⟨Nat.succ_pos n, Nat.le_refl _⟩
    · rintro ⟨hLo, hHi⟩
      by_cases hEq : k = n + 1
      · subst hEq
        cases b
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨hLo, by omega⟩

private theorem alternatingSchedule_length (n : Nat) :
    (alternatingSchedule n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [alternatingSchedule, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- For every `n` with `n + 1 < UInt32.size`, `alternatingSchedule n` is
balanced from initial count `1` and ends at count `1`. -/
theorem alternatingSchedule_rcBalance {n : Nat} (hFit : n + 1 < UInt32.size) :
    rcBalance 1 (alternatingSchedule n) = some 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alternatingSchedule, rcBalance_append, ih (by omega)]
    exact rcBalance_pair_step (by omega)

/-- All operations in `alternatingSchedule n` are pairwise distinct. -/
theorem alternatingSchedule_nodup (n : Nat) :
    (alternatingSchedule n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_append.mpr ⟨ih, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, Prod.mk.injEq, Bool.true_eq_false, not_false_eq_true]
    · intro a ha b hb hab
      subst hab
      have hLe : a.2 ≤ n := (mem_alternatingSchedule_iff.mp ha).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega

/-- Deduplicating `alternatingSchedule n` retains all `2 * n` distinct steps. -/
theorem alternatingSchedule_eraseDups_length (n : Nat) :
    (alternatingSchedule n).eraseDups.length = 2 * n := by
  have hPerm : (alternatingSchedule n).eraseDups.Perm (alternatingSchedule n) :=
    (List.perm_ext_iff_of_nodup List.nodup_eraseDups (alternatingSchedule_nodup n)).mpr
      (fun _ => List.mem_eraseDups)
  rw [hPerm.length_eq, alternatingSchedule_length]

/-- There exists a balanced schedule ending at count `1` whose distinct-operation
import width `8 + steps.eraseDups.length` strictly exceeds `UInt32.size`. -/
theorem exists_balanced_schedule_exceeding_width :
    ∃ steps : List (Bool × Nat),
      rcBalance 1 steps = some 1 ∧ UInt32.size < 8 + steps.eraseDups.length := by
  let n : Nat := (UInt32.size - 8) / 2 + 1
  have hSize : UInt32.size = 4294967296 := rfl
  have hFit : n + 1 < UInt32.size := by omega
  refine ⟨alternatingSchedule n, alternatingSchedule_rcBalance hFit, ?_⟩
  rw [alternatingSchedule_eraseDups_length]
  omega

/-- Even when `rcBalance` and `checkUnifiedCompilation` both succeed, the
resulting symbolic module can still have more than `UInt32.size` imports,
explaining why `8 + steps.eraseDups.length ≤ UInt32.size` is a non-redundant
premise on `projection_schedule_returns`. -/
theorem exists_compiled_schedule_exceeding_width (first : Bool) :
    ∃ (steps : List (Bool × Nat)) (compiled : UnifiedCompilation),
      rcBalance 1 steps = some 1 ∧
      checkUnifiedCompilation (program first steps) = .ok compiled ∧
      UInt32.size < compiled.symbolic.imports.size := by
  obtain ⟨steps, hBal, hWide⟩ := exists_balanced_schedule_exceeding_width
  obtain ⟨compiled, hChecked, hSize, _, _⟩ := projection_schedule_returns first steps hBal
  refine ⟨steps, compiled, hBal, hChecked, ?_⟩
  rw [hSize]
  exact hWide

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
