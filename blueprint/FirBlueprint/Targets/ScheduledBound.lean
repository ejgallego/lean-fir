import FirBlueprint.Targets.PairPhysicalWidths
import FirBlueprint.Targets.PairScheduleReturns

/-! Sharp bounds on distinct reference-count operations and import-table width
from the reachable prefix-count range of `rcBalance`, independent of schedule
length. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- If a balanced `rcBalance` trace from `start` keeps every prefix count within
`[lo, hi]`, then every individual step in `steps` has amount at most `hi - lo`. -/
theorem step_amount_le_of_prefix_range
    {start owners lo hi : Nat} {steps : List (Bool × Nat)}
    (hBal : rcBalance start steps = some owners)
    (hRange : ∀ pre suf m, steps = pre ++ suf → rcBalance start pre = some m →
      lo ≤ m ∧ m ≤ hi) :
    ∀ s ∈ steps, s.2 ≤ hi - lo := by
  intro s hs
  rcases List.append_of_mem hs with ⟨pre, suf, rfl⟩
  rw [rcBalance_append] at hBal
  cases hPre : rcBalance start pre with
  | none =>
    simp only [hPre, Option.bind_none] at hBal
    cases hBal
  | some m =>
    simp only [hPre, Option.bind_some] at hBal
    have hM : lo ≤ m ∧ m ≤ hi := hRange pre (s :: suf) m rfl hPre
    rcases s with ⟨isInc, amt⟩
    cases isInc with
    | true =>
      simp only [rcBalance] at hBal
      split at hBal
      · rename_i hLt
        have hNext : rcBalance start (pre ++ [(true, amt)]) = some (m + amt) := by
          rw [rcBalance_append, hPre]
          simp only [Option.bind_some, rcBalance, hLt, ↓reduceIte]
        have hM' : lo ≤ m + amt ∧ m + amt ≤ hi :=
          hRange (pre ++ [(true, amt)]) suf (m + amt) (by simp) hNext
        omega
      · cases hBal
    | false =>
      simp only [rcBalance] at hBal
      split at hBal
      · rename_i hLt
        have hNext : rcBalance start (pre ++ [(false, amt)]) = some (m - amt) := by
          rw [rcBalance_append, hPre]
          simp only [Option.bind_some, rcBalance, hLt, ↓reduceIte]
        have hM' : lo ≤ m - amt ∧ m - amt ≤ hi :=
          hRange (pre ++ [(false, amt)]) suf (m - amt) (by simp) hNext
        omega
      · cases hBal

/-- If a balanced `rcBalance` trace starting from a positive representable count
never exceeds `hi` at any prefix, then every step has amount at most `hi - 1`
(since `rcBalance_accounting` guarantees every reachable count is at least `1`). -/
theorem step_amount_le_of_prefix_upper
    {start owners hi : Nat} {steps : List (Bool × Nat)}
    (hPos : 0 < start) (hFits : start < UInt32.size)
    (hBal : rcBalance start steps = some owners)
    (hUpper : ∀ pre suf m, steps = pre ++ suf → rcBalance start pre = some m → m ≤ hi) :
    ∀ s ∈ steps, s.2 ≤ hi - 1 := by
  refine step_amount_le_of_prefix_range hBal ?_
  intro pre suf m hEq hPre
  exact ⟨(rcBalance_accounting hPos hFits hPre).1, hUpper pre suf m hEq hPre⟩

/-- Keeping every prefix count of `q.steps` within `[lo, hi]` sharply caps the
number of distinct RC operations at `2 * (hi - lo + 1)`, with no schedule-length
limit. -/
theorem steps_eraseDups_length_le_of_prefix_range (q : Invocation) {lo hi : Nat}
    (hRange : ∀ pre suf m, q.steps = pre ++ suf → rcBalance 1 pre = some m →
      lo ≤ m ∧ m ≤ hi) :
    q.steps.eraseDups.length ≤ 2 * (hi - lo + 1) :=
  q.steps_eraseDups_length_le_of_amount_le (step_amount_le_of_prefix_range q.balanced hRange)

/-- Keeping every prefix count of `q.steps` within `[lo, hi]` with strictly
positive step amounts caps the number of distinct RC operations at
`2 * (hi - lo)`, with no schedule-length limit. -/
theorem steps_eraseDups_length_le_of_prefix_range_pos (q : Invocation) {lo hi : Nat}
    (hRange : ∀ pre suf m, q.steps = pre ++ suf → rcBalance 1 pre = some m →
      lo ≤ m ∧ m ≤ hi)
    (hPos : ∀ s ∈ q.steps, 0 < s.2) :
    q.steps.eraseDups.length ≤ 2 * (hi - lo) := by
  have hAmt := step_amount_le_of_prefix_range q.balanced hRange
  exact q.steps_eraseDups_length_le_of_pos_amount_le (fun s hs => ⟨hPos s hs, hAmt s hs⟩)

/-- Keeping every prefix count of `q.steps` at most `hi` caps the number of
distinct RC operations at `2 * hi`, since all reachable counts are at least `1`. -/
theorem steps_eraseDups_length_le_of_prefix_upper (q : Invocation) {hi : Nat}
    (hUpper : ∀ pre suf m, q.steps = pre ++ suf → rcBalance 1 pre = some m → m ≤ hi) :
    q.steps.eraseDups.length ≤ 2 * hi := by
  have hOneLe : 1 ≤ hi := hUpper [] q.steps 1 rfl rfl
  have hAmt := step_amount_le_of_prefix_upper Nat.zero_lt_one (by decide) q.balanced hUpper
  have hLen := q.steps_eraseDups_length_le_of_amount_le hAmt
  omega

/-- Sufficient header-count range condition (`hi - lo ≤ (UInt32.size - 10) / 2`,
equivalently `8 + 2 * (hi - lo + 1) ≤ UInt32.size`) ensuring
`8 + q.steps.eraseDups.length ≤ UInt32.size`, with no schedule-length limit. -/
theorem distinct_count_le_uint32_of_prefix_range (q : Invocation) {lo hi : Nat}
    (hRange : ∀ pre suf m, q.steps = pre ++ suf → rcBalance 1 pre = some m →
      lo ≤ m ∧ m ≤ hi)
    (hSpan : hi - lo ≤ (UInt32.size - 10) / 2) :
    8 + q.steps.eraseDups.length ≤ UInt32.size :=
  q.distinct_count_le_uint32_of_amount_le
    (step_amount_le_of_prefix_range q.balanced hRange) hSpan

/-- Sufficient header-count range condition (`hi - lo ≤ (UInt32.size - 12) / 2`)
ensuring `q.symbolicModule.imports.size + 2 ≤ UInt32.size` (all imports plus
both defined functions `project` and `main` fit in `UInt32`), with no
schedule-length limit. -/
theorem physical_func_count_le_uint32_of_prefix_range (q : Invocation) {lo hi : Nat}
    (hRange : ∀ pre suf m, q.steps = pre ++ suf → rcBalance 1 pre = some m →
      lo ≤ m ∧ m ≤ hi)
    (hSpan : hi - lo ≤ (UInt32.size - 12) / 2) :
    q.symbolicModule.imports.size + 2 ≤ UInt32.size :=
  q.physical_func_count_le_uint32_of_amount_le
    (step_amount_le_of_prefix_range q.balanced hRange) hSpan

/-- Sufficient upper-bound condition (`hi ≤ (UInt32.size - 8) / 2`, equivalently
`8 + 2 * hi ≤ UInt32.size`) on reachable prefix counts ensuring
`8 + q.steps.eraseDups.length ≤ UInt32.size`, with no schedule-length limit. -/
theorem distinct_count_le_uint32_of_prefix_upper (q : Invocation) {hi : Nat}
    (hUpper : ∀ pre suf m, q.steps = pre ++ suf → rcBalance 1 pre = some m → m ≤ hi)
    (hHi : hi ≤ (UInt32.size - 8) / 2) :
    8 + q.steps.eraseDups.length ≤ UInt32.size := by
  have hLen := q.steps_eraseDups_length_le_of_prefix_upper hUpper
  have hSize : UInt32.size = 4294967296 := rfl
  omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
