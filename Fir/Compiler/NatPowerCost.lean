/-!
# Products in the generic square-and-multiply loop

The two evolving exponents satisfy `i < k`. The unprocessed bits contribute
`k * w` to the final exponent. Track both facts in one induction so the
product count, largest product and total size use the same schedule.
-/

namespace Fir.Compiler.NatPowerCost

/-- Exponents of the products allocated by the generic binary-power loop.
The accumulator has exponent `i`, the factor has exponent `k`, and `w` is
the remaining exponent. -/
def products (i k : Nat) : Nat → List Nat
  | 0 => []
  | 1 => [i + k]
  | w + 2 =>
      (if (w + 2) % 2 = 1 then [i + k] else []) ++ [2 * k] ++
        products (if (w + 2) % 2 = 1 then i + k else i) (2 * k) ((w + 2) / 2)
termination_by w => w
decreasing_by omega

private theorem bounds (i k w : Nat) (hik : i < k) (hw : 0 < w) :
    let es := products i k w
    es.getLast? = some (i + k * w) ∧
    es.length ≤ 2 * w.log2 + 1 ∧
    (∀ e ∈ es, e ≤ i + k * w) ∧
    es.sum + 2 * k ≤ 4 * (k * w) + 2 * i := by
  induction w using Nat.strongRecOn generalizing i k with
  | ind w ih =>
    match w with
    | 0 => omega
    | 1 => simp [products]; omega
    | w + 2 =>
      let n := w + 2
      let j := if n % 2 = 1 then i + k else i
      have hj : j < 2 * k := by unfold j; split <;> omega
      obtain ⟨last, len, mem, sum⟩ := ih (n / 2) (by unfold n; omega) j (2 * k) hj (by unfold n; omega)
      have total : i + k * n = j + 2 * k * (n / 2) := by
        have eq : k * n = k * (n % 2) + 2 * k * (n / 2) := by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm 2, ← Nat.mul_add, Nat.mod_add_div]
        rw [eq]
        by_cases odd : n % 2 = 1
        · simp [j, odd, Nat.add_assoc]
        · simp [j, show n % 2 = 0 by omega]
      have log : n.log2 = (n / 2).log2 + 1 := by rw [Nat.log2_def, ite_eq_left (by unfold n; omega)]
      rw [products]
      change let es := (if n % 2 = 1 then [i + k] else []) ++ [2 * k] ++ products j (2 * k) (n / 2)
             es.getLast? = some (i + k * n) ∧ es.length ≤ 2 * n.log2 + 1 ∧
               (∀ e ∈ es, e ≤ i + k * n) ∧ es.sum + 2 * k ≤ 4 * (k * n) + 2 * i
      have sq : 2 * k ≤ i + k * n := by
        have := Nat.mul_le_mul_left k (show 2 ≤ n by unfold n; omega)
        omega
      have step : j = if n % 2 = 1 then i + k else i := rfl
      by_cases odd : n % 2 = 1 <;>
        simp only [odd, ↓reduceIte, List.getLast?_append, last, Option.some_or,
          List.length_append, List.length_cons, List.length_nil, List.sum_append,
          List.sum_cons, List.sum_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, false_or, Option.some.injEq, log] at step ⊢ <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> first | omega | intro e h; specialize mem e; grind only

theorem products_last (y : Nat) (hy : 0 < y) :
    (products 0 1 y).getLast? = some y := by
  simpa using (bounds 0 1 y (by decide) hy).1

theorem products_length_le (y : Nat) (hy : 0 < y) :
    (products 0 1 y).length ≤ 2 * Nat.log2 y + 1 :=
  (bounds 0 1 y (by decide) hy).2.1

theorem products_member_le {y e : Nat} (hy : 0 < y) (he : e ∈ products 0 1 y) :
    e ≤ y := by
  simpa using (bounds 0 1 y (by decide) hy).2.2.1 e he

theorem products_sum_le (y : Nat) (hy : 0 < y) :
    (products 0 1 y).sum ≤ 4 * y := by
  have h := (bounds 0 1 y (by decide) hy).2.2.2
  simp at h
  omega

end Fir.Compiler.NatPowerCost
