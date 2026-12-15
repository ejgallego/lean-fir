import FirBlueprint.Targets.PairNumericCheck

/-! Distinct magnitudes bound the import table independently of schedule length.
We distinguish the bound on imports used by the execution proof from a bound
that also covers both defined function indices. -/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem distinct_nat_le_of_le {xs : List Nat} {maxAmt : Nat}
    (hBound : ∀ n ∈ xs, n ≤ maxAmt) :
    xs.eraseDups.length ≤ maxAmt + 1 := by
  have hSub : ∀ n, n ∈ xs.eraseDups → n ∈ List.range (maxAmt + 1) := by
    intro n hn
    have hIn : n ∈ xs := List.mem_eraseDups.mp hn
    have hLe : n ≤ maxAmt := hBound n hIn
    exact List.mem_range.mpr (Nat.lt_succ_of_le hLe)
  have hLen := List.nodup_eraseDups.length_le_of_subset (fun {_} => hSub _)
  simpa only [List.length_range] using hLen

private theorem distinct_nat_le_of_pos_le {xs : List Nat} {maxAmt : Nat}
    (hBound : ∀ n ∈ xs, 0 < n ∧ n ≤ maxAmt) :
    xs.eraseDups.length ≤ maxAmt := by
  have hSub : ∀ n, n ∈ xs.eraseDups → n ∈ (List.range maxAmt).map (· + 1) := by
    intro n hn
    have hIn : n ∈ xs := List.mem_eraseDups.mp hn
    obtain ⟨hPos, hLe⟩ := hBound n hIn
    exact List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), by omega⟩
  have hLen := List.nodup_eraseDups.length_le_of_subset (fun {_} => hSub _)
  simpa only [List.length_map, List.length_range] using hLen

private theorem pair_mk_injective (b : Bool) : Function.Injective (fun n : Nat => (b, n)) := by
  intro n1 n2 h
  cases h
  rfl

/-- Exact decomposition of distinct scheduled steps into distinct increment
amounts and distinct decrement amounts, independent of schedule length or
validation. -/
theorem steps_eraseDups_length_eq_directional (q : Invocation) :
    q.steps.eraseDups.length =
      ((q.steps.filter (·.1)).map (·.2)).eraseDups.length +
      ((q.steps.filter (!·.1)).map (·.2)).eraseDups.length := by
  let incAmts : List Nat := ((q.steps.filter (·.1)).map (·.2)).eraseDups
  let decAmts : List Nat := ((q.steps.filter (!·.1)).map (·.2)).eraseDups
  let target : List (Bool × Nat) := incAmts.map (true, ·) ++ decAmts.map (false, ·)
  have hTargetNodup : target.Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.nodup_eraseDups.map (pair_mk_injective true)
    · exact List.nodup_eraseDups.map (pair_mk_injective false)
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      cases hxy
  have hMem : ∀ s : Bool × Nat, s ∈ q.steps.eraseDups ↔ s ∈ target := by
    rintro ⟨b, n⟩
    rw [List.mem_eraseDups]
    cases b with
    | true =>
      constructor
      · intro hIn
        refine List.mem_append_left _ (List.mem_map.mpr ⟨n, ?_, rfl⟩)
        exact List.mem_eraseDups.mpr
          (List.mem_map.mpr ⟨(true, n), List.mem_filter.mpr ⟨hIn, rfl⟩, rfl⟩)
      · intro hIn
        rcases List.mem_append.mp hIn with hL | hR
        · rcases List.mem_map.mp hL with ⟨m, hm, hEq⟩
          cases hEq
          rcases List.mem_map.mp (List.mem_eraseDups.mp hm) with ⟨⟨b', m'⟩, hFilt, rfl⟩
          rcases List.mem_filter.mp hFilt with ⟨hStep, hTrue⟩
          cases b'
          · cases hTrue
          · exact hStep
        · rcases List.mem_map.mp hR with ⟨_, _, hEq⟩
          cases hEq
    | false =>
      constructor
      · intro hIn
        refine List.mem_append_right _ (List.mem_map.mpr ⟨n, ?_, rfl⟩)
        exact List.mem_eraseDups.mpr
          (List.mem_map.mpr ⟨(false, n), List.mem_filter.mpr ⟨hIn, rfl⟩, rfl⟩)
      · intro hIn
        rcases List.mem_append.mp hIn with hL | hR
        · rcases List.mem_map.mp hL with ⟨_, _, hEq⟩
          cases hEq
        · rcases List.mem_map.mp hR with ⟨m, hm, hEq⟩
          cases hEq
          rcases List.mem_map.mp (List.mem_eraseDups.mp hm) with ⟨⟨b', m'⟩, hFilt, rfl⟩
          rcases List.mem_filter.mp hFilt with ⟨hStep, hFalse⟩
          cases b'
          · exact hStep
          · cases hFalse
  have hLen := ((List.perm_ext_iff_of_nodup List.nodup_eraseDups hTargetNodup).mpr hMem).length_eq
  simpa only [target, List.length_append, List.length_map] using hLen

/-- Exact import-table width of `q.symbolicModule` in terms of distinct
increment amounts and distinct decrement amounts, independent of schedule
length or validation. -/
theorem imports_size_eq_directional (q : Invocation) :
    q.symbolicModule.imports.size =
      8 + ((q.steps.filter (·.1)).map (·.2)).eraseDups.length +
        ((q.steps.filter (!·.1)).map (·.2)).eraseDups.length := by
  rw [q.imports_size_eq, q.steps_eraseDups_length_eq_directional]
  omega

/-- Each distinct amount contributes at most two distinct steps (increment and
decrement), regardless of schedule length or amount magnitude. -/
theorem steps_eraseDups_length_le_two_mul_distinct_amounts (q : Invocation) :
    q.steps.eraseDups.length ≤ 2 * (q.steps.map (·.2)).eraseDups.length := by
  have hInc :
      ((q.steps.filter (·.1)).map (·.2)).eraseDups.length ≤
        (q.steps.map (·.2)).eraseDups.length := by
    refine List.nodup_eraseDups.length_le_of_subset ?_
    intro n hn
    rcases List.mem_map.mp (List.mem_eraseDups.mp hn) with ⟨s, hs, rfl⟩
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s, (List.mem_filter.mp hs).1, rfl⟩)
  have hDec :
      ((q.steps.filter (!·.1)).map (·.2)).eraseDups.length ≤
        (q.steps.map (·.2)).eraseDups.length := by
    refine List.nodup_eraseDups.length_le_of_subset ?_
    intro n hn
    rcases List.mem_map.mp (List.mem_eraseDups.mp hn) with ⟨s, hs, rfl⟩
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s, (List.mem_filter.mp hs).1, rfl⟩)
  rw [q.steps_eraseDups_length_eq_directional]
  omega

/-- Bounding every scheduled step amount by `maxAmt` caps the number of distinct
step pairs at `2 * (maxAmt + 1)`, with no schedule-length limit. -/
theorem steps_eraseDups_length_le_of_amount_le (q : Invocation) {maxAmt : Nat}
    (hAmt : ∀ s ∈ q.steps, s.2 ≤ maxAmt) :
    q.steps.eraseDups.length ≤ 2 * (maxAmt + 1) := by
  have hDist : (q.steps.map (·.2)).eraseDups.length ≤ maxAmt + 1 := by
    refine distinct_nat_le_of_le ?_
    intro n hn
    rcases List.mem_map.mp hn with ⟨s, hs, rfl⟩
    exact hAmt s hs
  have hTwo := q.steps_eraseDups_length_le_two_mul_distinct_amounts
  omega

/-- Bounding every scheduled step amount to `1..maxAmt` caps the number of
distinct step pairs at `2 * maxAmt`, with no schedule-length limit. -/
theorem steps_eraseDups_length_le_of_pos_amount_le (q : Invocation) {maxAmt : Nat}
    (hAmt : ∀ s ∈ q.steps, 0 < s.2 ∧ s.2 ≤ maxAmt) :
    q.steps.eraseDups.length ≤ 2 * maxAmt := by
  have hDist : (q.steps.map (·.2)).eraseDups.length ≤ maxAmt := by
    refine distinct_nat_le_of_pos_le ?_
    intro n hn
    rcases List.mem_map.mp hn with ⟨s, hs, rfl⟩
    exact hAmt s hs
  have hTwo := q.steps_eraseDups_length_le_two_mul_distinct_amounts
  omega

/-- Sufficient amount bound for `8 + q.steps.eraseDups.length ≤ UInt32.size`,
matching `8 + 2 * (maxAmt + 1) ≤ UInt32.size`, with no schedule-length limit. -/
theorem distinct_count_le_uint32_of_amount_le (q : Invocation) {maxAmt : Nat}
    (hAmt : ∀ s ∈ q.steps, s.2 ≤ maxAmt)
    (hMax : maxAmt ≤ (UInt32.size - 10) / 2) :
    8 + q.steps.eraseDups.length ≤ UInt32.size := by
  have hSteps := q.steps_eraseDups_length_le_of_amount_le hAmt
  have hSize : UInt32.size = 4294967296 := rfl
  omega

/-- Sufficient amount bound ensuring `q.symbolicModule.imports.size + 2 ≤ UInt32.size`
(so all import indices and both defined functions `project` and `main` fit in `UInt32`),
with no schedule-length limit. -/
theorem physical_func_count_le_uint32_of_amount_le (q : Invocation) {maxAmt : Nat}
    (hAmt : ∀ s ∈ q.steps, s.2 ≤ maxAmt)
    (hMax : maxAmt ≤ (UInt32.size - 12) / 2) :
    q.symbolicModule.imports.size + 2 ≤ UInt32.size := by
  have hSteps := q.steps_eraseDups_length_le_of_amount_le hAmt
  have hSize : UInt32.size = 4294967296 := rfl
  rw [q.imports_size_eq]
  omega

/-- Sufficient bound for positive step amounts (`1..maxAmt`) ensuring
`8 + q.steps.eraseDups.length ≤ UInt32.size`, with no schedule-length limit. -/
theorem distinct_count_le_uint32_of_pos_amount_le (q : Invocation) {maxAmt : Nat}
    (hAmt : ∀ s ∈ q.steps, 0 < s.2 ∧ s.2 ≤ maxAmt)
    (hMax : maxAmt ≤ (UInt32.size - 8) / 2) :
    8 + q.steps.eraseDups.length ≤ UInt32.size := by
  have hSteps := q.steps_eraseDups_length_le_of_pos_amount_le hAmt
  have hSize : UInt32.size = 4294967296 := rfl
  omega

/-- Sufficient bound for positive step amounts (`1..maxAmt`) ensuring
`q.symbolicModule.imports.size + 2 ≤ UInt32.size` (and hence `< UInt32.size`),
with no schedule-length limit. -/
theorem physical_func_count_le_uint32_of_pos_amount_le (q : Invocation) {maxAmt : Nat}
    (hAmt : ∀ s ∈ q.steps, 0 < s.2 ∧ s.2 ≤ maxAmt)
    (hMax : maxAmt ≤ (UInt32.size - 10) / 2) :
    q.symbolicModule.imports.size + 2 ≤ UInt32.size := by
  have hSteps := q.steps_eraseDups_length_le_of_pos_amount_le hAmt
  have hSize : UInt32.size = 4294967296 := rfl
  rw [q.imports_size_eq]
  omega

/-- Any unit-update schedule (`∀ s ∈ q.steps, s.2 = 1`) of arbitrary length
satisfies `8 + q.steps.eraseDups.length ≤ UInt32.size`. -/
theorem distinct_count_le_uint32_of_unit (q : Invocation)
    (hUnit : ∀ s ∈ q.steps, s.2 = 1) :
    8 + q.steps.eraseDups.length ≤ UInt32.size := by
  refine q.distinct_count_le_uint32_of_pos_amount_le (maxAmt := 1) ?_ (by decide)
  intro s hs
  have h := hUnit s hs
  omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
