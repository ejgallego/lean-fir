/-!
# Products in the generic square-and-multiply loop

The two evolving exponents satisfy `i < k`. The unprocessed bits contribute
`k * w` to the final exponent. Track both facts in one induction so the
product count, largest product and total size use the same schedule.
-/

namespace Fir.Compiler.NatPowerCost

/-- Exponents of the two values held just before a multiply. A square
replaces the factor, a multiply replaces the accumulator. The old value
is released only once its replacement has been built. -/
structure Product where
  acc : Nat
  factor : Nat
  square : Bool
  deriving Repr

def Product.out (p : Product) := if p.square then 2 * p.factor else p.acc + p.factor

def Product.live (p : Product) := [p.acc, p.factor, p.out]

/-- At the last set bit no further square is needed. -/
def schedule (i k : Nat) : Nat → List Product
  | 0 => []
  | 1 => [⟨i, k, false⟩]
  | w + 2 =>
      let odd := (w + 2) % 2 = 1
      let j := if odd then i + k else i
      (if odd then [⟨i, k, false⟩] else []) ++
        (⟨j, k, true⟩ :: schedule j (2 * k) ((w + 2) / 2))
termination_by w => w
decreasing_by omega

def products (i k w : Nat) := (schedule i k w).map Product.out

private theorem bounds (i k w : Nat) (hik : i < k) (hw : 0 < w) :
    let ps := schedule i k w
    let es := ps.map Product.out
    es.getLast? = some (i + k * w) ∧
    es.length ≤ 2 * w.log2 + 1 ∧
    (∀ p ∈ ps, p.out ≤ i + k * w ∧ p.live.sum ≤ 2 * (i + k * w)) ∧
    es.sum + 2 * k ≤ 4 * (k * w) + 2 * i := by
  induction w using Nat.strongRecOn generalizing i k with
  | ind w ih =>
    match w with
    | 0 => omega
    | 1 => simp [schedule, Product.live, Product.out]; omega
    | w + 2 =>
      rw [schedule]
      generalize hn : w + 2 = n at *
      let j := if n % 2 = 1 then i + k else i
      have hj : j < 2 * k := by unfold j; split <;> omega
      obtain ⟨last, len, mem, sum⟩ := ih (n / 2) (by omega) j (2 * k) hj (by omega)
      have total : i + k * n = j + 2 * k * (n / 2) := by
        have eq : k * n = k * (n % 2) + 2 * k * (n / 2) := by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm 2, ← Nat.mul_add, Nat.mod_add_div]
        rw [eq]
        by_cases odd : n % 2 = 1
        · simp [j, odd, Nat.add_assoc]
        · simp [j, show n % 2 = 0 by omega]
      have log : n.log2 = (n / 2).log2 + 1 := by rw [Nat.log2_def, ite_eq_left (by omega)]
      have sq : 2 * k ≤ k * n := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left k (show 2 ≤ n by omega)
      have lower : 2 * k ≤ 2 * k * (n / 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have step : j = if n % 2 = 1 then i + k else i := rfl
      dsimp only
      rw [← step]
      by_cases odd : n % 2 = 1 <;>
        simp only [odd, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
          List.getLast?_append, List.getLast?_cons, last, Option.some_or, List.length_append,
          List.length_cons, List.length_nil, List.sum_append, List.sum_cons, List.sum_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, Option.some.injEq,
          log] at step ⊢ <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> first
        | exact total.symm
        | omega
        | simp only [Product.out, Bool.false_eq_true, ↓reduceIte]; omega
        | intro p h
          specialize mem p
          grind [Product.live, Product.out]

theorem products_last (y : Nat) (hy : 0 < y) :
    (products 0 1 y).getLast? = some y := by
  simpa only [products, Nat.one_mul, Nat.zero_add] using (bounds 0 1 y (by decide) hy).1

theorem products_length_le (y : Nat) (hy : 0 < y) :
    (products 0 1 y).length ≤ 2 * Nat.log2 y + 1 :=
  (bounds 0 1 y (by decide) hy).2.1

theorem products_member_le {y e : Nat} (hy : 0 < y) (he : e ∈ products 0 1 y) :
    e ≤ y := by
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp he
  simpa using ((bounds 0 1 y (by decide) hy).2.2.1 p mem).1

theorem live_sum_le {y : Nat} {p : Product} (hy : 0 < y) (mem : p ∈ schedule 0 1 y) :
    p.live.sum ≤ 2 * y := by
  simpa using ((bounds 0 1 y (by decide) hy).2.2.1 p mem).2

theorem products_sum_le (y : Nat) (hy : 0 < y) :
    (products 0 1 y).sum ≤ 4 * y := by
  have h := (bounds 0 1 y (by decide) hy).2.2.2
  simp only [Nat.one_mul] at h
  unfold products
  omega

end Fir.Compiler.NatPowerCost
