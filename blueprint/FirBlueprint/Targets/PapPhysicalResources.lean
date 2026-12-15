import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.ScheduledWidth
import FirBlueprint.Targets.ScheduledBound
import FirBlueprint.Targets.PairPhysicalWidths

/-! Tight physical resource bounds on the filtered `PairProgram` module
`pairModule q` and its physical layout `filteredPhysical q b`.

Because target filtering drops the four unused `main`-closure dispatch imports,
the filtered module has `4 + q.steps.eraseDups.length` imports and
`6 + q.steps.eraseDups.length` total function indices (imports plus the two
defined functions `project` and `main`). Consequently:

1. Positive step amounts up to `(UInt32.size - 6) / 2 = 2147483645`, and
   nonnegative step amounts up to `(UInt32.size - 8) / 2 = 2147483644`,
   guarantee `(pairModule q).imports.size + 2 ≤ UInt32.size` and
   `(filteredPhysical q b).imports.length + 2 ≤ UInt32.size`.
2. This threshold is sharp: `alternatingSchedule 2147483645` achieves equality
   (`= UInt32.size`), while `alternatingSchedule 2147483646` is balanced ending
   at count `1` with `2147483646` distinct positive amounts and satisfies
   `(pairModule q).imports.size + 2 = UInt32.size + 2 > UInt32.size`.
3. Prefix-count span bounds (`hi - lo ≤ 2147483644`, `hi - lo ≤ 2147483645` for
   positive steps, and `hi ≤ 2147483645`) transfer through `ScheduledBound` to
   both `(pairModule q).imports.size` and `(filteredPhysical q b).imports.length`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- The physical import list of `filteredPhysical q b` has the same length as
`(pairModule q).imports`. -/
theorem filteredPhysical_imports_length (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).imports.length = (pairModule q).imports.size :=
  pairModule_adaptedImports_length q

/-- Tight positive step-amount bound (`1 ≤ s.2 ≤ (UInt32.size - 6) / 2 = 2147483645`)
ensuring `(pairModule q).imports.size + 2 ≤ UInt32.size` (all filtered imports
plus both defined functions `project` and `main` fit in `UInt32`), with no
schedule-length limit. -/
theorem pairModule_func_count_le_uint32_of_pos_amount_le (q : Invocation) {maxAmt : Nat}
    (hAmt : ∀ s ∈ q.steps, 0 < s.2 ∧ s.2 ≤ maxAmt)
    (hMax : maxAmt ≤ (UInt32.size - 6) / 2) :
    (pairModule q).imports.size + 2 ≤ UInt32.size := by
  have hSteps := q.steps_eraseDups_length_le_of_pos_amount_le hAmt
  have hSize : UInt32.size = 4294967296 := rfl
  rw [pairModule_imports_size_eq]
  omega

/-- Tight nonnegative step-amount bound (`s.2 ≤ (UInt32.size - 8) / 2 = 2147483644`)
ensuring `(pairModule q).imports.size + 2 ≤ UInt32.size`, with no
schedule-length limit. -/
theorem pairModule_func_count_le_uint32_of_amount_le (q : Invocation) {maxAmt : Nat}
    (hAmt : ∀ s ∈ q.steps, s.2 ≤ maxAmt)
    (hMax : maxAmt ≤ (UInt32.size - 8) / 2) :
    (pairModule q).imports.size + 2 ≤ UInt32.size := by
  have hSteps := q.steps_eraseDups_length_le_of_amount_le hAmt
  have hSize : UInt32.size = 4294967296 := rfl
  rw [pairModule_imports_size_eq]
  omega

private theorem mem_alternatingSchedule_iff {n : Nat} {s : Bool × Nat} :
    s ∈ alternatingSchedule n ↔ 1 ≤ s.2 ∧ s.2 ≤ n := by
  induction n with
  | zero =>
    simp only [alternatingSchedule, List.not_mem_nil, false_iff]
    omega
  | succ n ih =>
    simp only [alternatingSchedule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    rcases s with ⟨flag, k⟩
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
        cases flag
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨hLo, by omega⟩

private theorem alternatingSchedule_distinct_amounts_length (n : Nat) :
    ((alternatingSchedule n).map (·.2)).eraseDups.length = n := by
  let target : List Nat := (List.range n).map (· + 1)
  have hTargetNodup : target.Nodup :=
    List.nodup_range.map (fun _ _ h => Nat.succ.inj h)
  have hMem : ∀ k : Nat, k ∈ ((alternatingSchedule n).map (·.2)).eraseDups ↔ k ∈ target := by
    intro k
    rw [List.mem_eraseDups, List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hLo, hHi⟩ := mem_alternatingSchedule_iff.mp hs
      exact List.mem_map.mpr ⟨s.2 - 1, List.mem_range.mpr (by omega), by omega⟩
    · intro hk
      rcases List.mem_map.mp hk with ⟨i, hi, rfl⟩
      have hLt : i < n := List.mem_range.mp hi
      exact ⟨(true, i + 1), mem_alternatingSchedule_iff.mpr ⟨by omega, by omega⟩, rfl⟩
  have hLen := ((List.perm_ext_iff_of_nodup List.nodup_eraseDups hTargetNodup).mpr hMem).length_eq
  simpa only [target, List.length_map, List.length_range] using hLen

/-- Symbolic tightness witness at `n = 2147483645 = (UInt32.size - 6) / 2`:
`alternatingSchedule 2147483645` is balanced ending at `1`, uses `2147483645`
distinct positive amounts, and achieves exact equality
`(pairModule q).imports.size + 2 = UInt32.size` (and
`(filteredPhysical q prog).imports.length + 2 = UInt32.size`). -/
theorem exists_filtered_func_count_tight (first : Bool) (a b : UInt64) :
    ∃ q : Invocation,
      q.first = first ∧
      q.a = a ∧
      q.b = b ∧
      q.owners = 1 ∧
      q.steps = alternatingSchedule 2147483645 ∧
      (∀ s ∈ q.steps, 0 < s.2 ∧ s.2 ≤ 2147483645) ∧
      (q.steps.map (·.2)).eraseDups.length = 2147483645 ∧
      (pairModule q).imports.size + 2 = UInt32.size ∧
      ∀ prog : Wasm.Program,
        (filteredPhysical q prog).imports.length + 2 = UInt32.size := by
  have hSize : UInt32.size = 4294967296 := rfl
  have hFit : 2147483645 + 1 < UInt32.size := by omega
  have hBal : rcBalance 1 (alternatingSchedule 2147483645) = some 1 :=
    alternatingSchedule_rcBalance hFit
  let q : Invocation := ⟨first, alternatingSchedule 2147483645, a, b, 1, hBal⟩
  have hImpSize : (pairModule q).imports.size + 2 = UInt32.size := by
    rw [pairModule_imports_size_eq q]
    change 4 + (alternatingSchedule 2147483645).eraseDups.length + 2 = UInt32.size
    rw [alternatingSchedule_eraseDups_length]
  refine ⟨q, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hImpSize, ?_⟩
  · intro s hs
    exact mem_alternatingSchedule_iff.mp hs
  · exact alternatingSchedule_distinct_amounts_length 2147483645
  · intro prog
    rw [filteredPhysical_imports_length]
    exact hImpSize

/-- Symbolic sharpness witness at `n = 2147483646 = (UInt32.size - 6) / 2 + 1`:
`alternatingSchedule 2147483646` is balanced ending at `1`, uses `2147483646`
distinct positive amounts, fits the filtered import table alone
(`(pairModule q).imports.size = UInt32.size`), and strictly exceeds `UInt32.size`
once the two defined functions are counted
(`(pairModule q).imports.size + 2 = UInt32.size + 2 > UInt32.size`). -/
theorem exists_filtered_func_count_exceeding_uint32 (first : Bool) (a b : UInt64) :
    ∃ q : Invocation,
      q.first = first ∧
      q.a = a ∧
      q.b = b ∧
      q.owners = 1 ∧
      q.steps = alternatingSchedule 2147483646 ∧
      (∀ s ∈ q.steps, 0 < s.2 ∧ s.2 ≤ 2147483646) ∧
      (q.steps.map (·.2)).eraseDups.length = 2147483646 ∧
      (pairModule q).imports.size = UInt32.size ∧
      (pairModule q).imports.size + 2 = UInt32.size + 2 ∧
      UInt32.size < (pairModule q).imports.size + 2 ∧
      ∀ prog : Wasm.Program,
        (filteredPhysical q prog).imports.length + 2 = UInt32.size + 2 ∧
        UInt32.size < (filteredPhysical q prog).imports.length + 2 := by
  have hSize : UInt32.size = 4294967296 := rfl
  have hFit : 2147483646 + 1 < UInt32.size := by omega
  have hBal : rcBalance 1 (alternatingSchedule 2147483646) = some 1 :=
    alternatingSchedule_rcBalance hFit
  let q : Invocation := ⟨first, alternatingSchedule 2147483646, a, b, 1, hBal⟩
  have hImpEq : (pairModule q).imports.size = UInt32.size := by
    rw [pairModule_imports_size_eq q]
    change 4 + (alternatingSchedule 2147483646).eraseDups.length = UInt32.size
    rw [alternatingSchedule_eraseDups_length]
  have hFuncEq : (pairModule q).imports.size + 2 = UInt32.size + 2 := by omega
  have hFuncGt : UInt32.size < (pairModule q).imports.size + 2 := by omega
  refine ⟨q, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hImpEq, hFuncEq, hFuncGt, ?_⟩
  · intro s hs
    exact mem_alternatingSchedule_iff.mp hs
  · exact alternatingSchedule_distinct_amounts_length 2147483646
  · intro prog
    rw [filteredPhysical_imports_length]
    exact ⟨hFuncEq, hFuncGt⟩

/-- Prefix-count span bound (`hi - lo ≤ (UInt32.size - 8) / 2 = 2147483644`)
ensuring `(pairModule q).imports.size + 2 ≤ UInt32.size`, with no
schedule-length limit. -/
theorem pairModule_func_count_le_uint32_of_prefix_range (q : Invocation) {lo hi : Nat}
    (hRange : ∀ pre suf m, q.steps = pre ++ suf → rcBalance 1 pre = some m →
      lo ≤ m ∧ m ≤ hi)
    (hSpan : hi - lo ≤ (UInt32.size - 8) / 2) :
    (pairModule q).imports.size + 2 ≤ UInt32.size :=
  pairModule_func_count_le_uint32_of_amount_le q
    (step_amount_le_of_prefix_range q.balanced hRange) hSpan

/-- Positive-step prefix-count span bound (`hi - lo ≤ (UInt32.size - 6) / 2 = 2147483645`)
ensuring `(pairModule q).imports.size + 2 ≤ UInt32.size`, with no
schedule-length limit. -/
theorem pairModule_func_count_le_uint32_of_prefix_range_pos (q : Invocation) {lo hi : Nat}
    (hRange : ∀ pre suf m, q.steps = pre ++ suf → rcBalance 1 pre = some m →
      lo ≤ m ∧ m ≤ hi)
    (hPos : ∀ s ∈ q.steps, 0 < s.2)
    (hSpan : hi - lo ≤ (UInt32.size - 6) / 2) :
    (pairModule q).imports.size + 2 ≤ UInt32.size :=
  pairModule_func_count_le_uint32_of_pos_amount_le q
    (fun s hs => ⟨hPos s hs, step_amount_le_of_prefix_range q.balanced hRange s hs⟩) hSpan

/-- Prefix-count upper bound (`hi ≤ (UInt32.size - 6) / 2 = 2147483645`)
ensuring `(pairModule q).imports.size + 2 ≤ UInt32.size`, with no
schedule-length limit. -/
theorem pairModule_func_count_le_uint32_of_prefix_upper (q : Invocation) {hi : Nat}
    (hUpper : ∀ pre suf m, q.steps = pre ++ suf → rcBalance 1 pre = some m → m ≤ hi)
    (hHi : hi ≤ (UInt32.size - 6) / 2) :
    (pairModule q).imports.size + 2 ≤ UInt32.size := by
  have hLen := q.steps_eraseDups_length_le_of_prefix_upper hUpper
  have hSize : UInt32.size = 4294967296 := rfl
  rw [pairModule_imports_size_eq]
  omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
