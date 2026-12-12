import FirBlueprint.Targets.CapturedSumBoundary
import FirBlueprint.Targets.NatFragmentMonotone

/-! Sharp input and sum bounds for lists of arbitrary fixed-width
naturals. The maximal input realizes every suffix bound simultaneously. -/

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.NatFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

private theorem highest {xs : List Nat} {limit : Nat} (bounded : ∀ x ∈ xs, x ≤ limit) :
    let worst := List.replicate xs.length limit
    xs.sum ≤ worst.sum ∧ bytes xs ≤ bytes worst ∧ sumBytes xs ≤ sumBytes worst := by
  induction xs with
  | nil => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | cons n xs ih =>
    obtain ⟨sum, input, total⟩ := ih (fun x mem => bounded x (List.mem_cons_of_mem _ mem))
    have head := bounded n (by simp)
    have rest := Nat.add_le_add head sum
    simp only [List.length_cons, List.replicate_succ, List.sum_cons, bytes, sumBytes]
    exact ⟨rest, Nat.add_le_add input (Nat.add_le_add_right (price_mono head) _),
      Nat.add_le_add total (price_mono rest)⟩

private theorem replicate_bytes (n limit : Nat) :
    bytes (List.replicate n limit) = (48 + naturalAllocationBytes limit) * n := by
  induction n with
  | zero => simp [bytes]
  | succ n ih =>
    rw [List.replicate_succ, bytes, ih, cellCost, Nat.mul_succ]
    omega

private theorem same_width {k : Nat} (positive : 0 < k) :
    naturalAllocationBytes (UInt64.size ^ k - 1) = 32 + 8 * k := by
  have large : UInt64.size ≤ UInt64.size ^ k :=
    Nat.le_self_pow (by omega) _
  have field : maxImmediatePayload < UInt64.size ^ k - 1 := by
    change 18446744073709551616 ≤ _ at large
    change 2147483647 < _
    omega
  rw [price_eq, ite_eq_right (Nat.not_le.mpr field)]
  have len := naturalLimbs_length_eq_of_pow_bounds (value := UInt64.size ^ k - 1)
    (width := k) positive
  have lower : UInt64.size ^ (k - 1) ≤ UInt64.size ^ k - 1 := by
    have := Nat.pow_lt_pow_right (show 1 < UInt64.size by decide)
      (show k - 1 < k by omega)
    omega
  rw [len lower (by omega)]

private theorem extra_limb {k m : Nat} (positive : 0 < k)
    (many : 2 ≤ m) (small : m ≤ UInt64.size) :
    naturalAllocationBytes (m * (UInt64.size ^ k - 1)) = 40 + 8 * k := by
  have large : UInt64.size ≤ UInt64.size ^ k := Nat.le_self_pow (by omega) _
  have field : UInt64.size ^ k ≤ m * (UInt64.size ^ k - 1) := by
    have := Nat.mul_le_mul_right (UInt64.size ^ k - 1) many
    change 18446744073709551616 ≤ _ at large
    omega
  have below : m * (UInt64.size ^ k - 1) < UInt64.size ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm m]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ small)
      (Nat.mul_lt_mul_of_pos_right (by omega) (by decide))
  have width := naturalLimbs_length_eq_of_pow_bounds (width := k + 1) (by omega)
    field below
  have big := Nat.lt_of_lt_of_le (show maxImmediatePayload < UInt64.size by decide)
    (large.trans field)
  rw [price_eq, ite_eq_right (Nat.not_le.mpr big), width]
  omega

private theorem max_sum {k n : Nat} (positive : 0 < k) (small : n ≤ UInt64.size) :
    sumBytes (List.replicate n (UInt64.size ^ k - 1)) = (40 + 8 * k) * n - 8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, sumBytes, ih (by omega), List.sum_replicate, smul_eq_mul,
      Nat.add_comm (UInt64.size ^ k - 1), ← Nat.succ_mul, Nat.mul_succ (40 + 8 * k) n]
    cases n with
    | zero => simp [same_width positive]; omega
    | succ n =>
      rw [extra_limb positive (by omega) small, Nat.mul_succ]
      omega

/-- The widest permitted heads use exactly `k` 64-bit limbs. -/
def Width (k : Nat) (xs : List Nat) : Prop :=
  ∀ x ∈ xs, (naturalLimbs x).length ≤ k

private theorem worstWidth {k : Nat} (positive : 0 < k) (n : Nat) :
    Width k (List.replicate n (UInt64.size ^ k - 1)) := by
  intro x mem
  have large : UInt64.size ≤ UInt64.size ^ k := Nat.le_self_pow (by omega) _
  apply (width_bound positive).mpr
  rw [(List.mem_replicate.mp mem).2]
  exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) large) (by decide)

private theorem widthCost {k : Nat} {xs : List Nat} (positive : 0 < k) (small : Width k xs) :
    bytes xs ≤ (80 + 8 * k) * xs.length ∧
    sumBytes xs ≤ sumBytes (List.replicate xs.length (UInt64.size ^ k - 1)) := by
  have limit : ∀ x ∈ xs, x ≤ UInt64.size ^ k - 1 :=
    fun x mem => Nat.le_sub_one_of_lt ((width_bound positive).mp (small x mem))
  obtain ⟨_, head, total⟩ := highest limit
  rw [replicate_bytes, same_width positive, ← Nat.add_assoc] at head
  exact ⟨head, total⟩

theorem length_width_iff {k : Nat} (positive : 0 < k) (n gas : Nat) :
    (∀ xs : List Nat, Width k xs → xs.length = n →
      evaluate? capturedRecursiveLength ``sourceRecursiveLength gas xs = some (sourceRecursiveLength xs)) ↔
      (80 + 8 * k) * n ≤ wordModulus - heapBase ∧ 3 * n + 2 ≤ gas := by
  constructor
  · intro all
    obtain ⟨space, depth, _⟩ := (length_eq_some _ _).mp
      (all _ (worstWidth positive n) (List.length_replicate ..))
    rw [replicate_bytes, same_width positive, ← Nat.add_assoc 48, show 48 + 32 = 80 by rfl] at space
    rw [List.length_replicate] at depth
    exact ⟨by omega, depth⟩
  · rintro ⟨space, depth⟩ xs small rfl
    have := (widthCost positive small).1
    have : heapBase ≤ wordModulus := by decide
    exact (length_eq_some _ _).mpr ⟨by omega, depth, rfl⟩

private theorem splitCost (k n : Nat) :
    (120 + 16 * k) * n = (80 + 8 * k) * n + (40 + 8 * k) * n := by
  rw [← Nat.add_mul]
  congr 1
  omega

/-- Each constructor costs 48 bytes and each maximal head costs `32 + 8*k`.
Every nonempty partial sum except the first needs one more limb. Thus the
worst nonempty list uses `(120 + 16*k)*n - 8` bytes, including its input. -/
theorem sum_width_iff {k : Nat} (positive : 0 < k) (n gas : Nat) :
    (∀ xs : List Nat, Width k xs → xs.length = n →
      evaluate? capturedListSum ``sourceListSum gas xs = some (sourceListSum xs)) ↔
      (120 + 16 * k) * n ≤ wordModulus - heapBase + 8 ∧ 3 * n + 2 ≤ gas := by
  have lower : n ≤ (80 + 8 * k) * n := Nat.le_mul_of_pos_left _ (by omega)
  have size : wordModulus + 8 ≤ UInt64.size := by decide
  have initial : heapBase ≤ wordModulus := by decide
  rw [splitCost]
  constructor
  · intro all
    obtain ⟨space, depth, _⟩ := (sum_eq_some _ _).mp
      (all _ (worstWidth positive n) (List.length_replicate ..))
    rw [replicate_bytes, same_width positive, ← Nat.add_assoc 48, show 48 + 32 = 80 by rfl] at space
    rw [List.length_replicate] at depth
    rw [max_sum positive (by omega)] at space
    exact ⟨by omega, depth⟩
  · rintro ⟨space, depth⟩ xs small rfl
    obtain ⟨input, total⟩ := widthCost positive small
    rw [max_sum positive (by omega)] at total
    have nonempty : xs.length = 0 ∨ 8 ≤ (40 + 8 * k) * xs.length := by
      cases xs.length with
      | zero => exact Or.inl rfl
      | succ n => rw [Nat.mul_succ]; exact Or.inr (by omega)
    apply (sum_eq_some _ _).mpr
    refine ⟨?_, depth, rfl⟩
    rcases nonempty with empty | nonempty
    · simp [empty] at input total
      omega
    · omega

theorem sum_uint64_iff (n gas : Nat) :
    (∀ xs : List UInt64, xs.length = n →
      evaluate? capturedListSum ``sourceListSum gas (xs.map UInt64.toNat) =
        some (sourceListSum (xs.map UInt64.toNat))) ↔
      n ≤ 31580634 ∧ 3 * n + 2 ≤ gas := by
  have cutoff := sum_width_iff (k := 1) (by decide) n gas
  have price : (120 + 16 * 1) * n ≤ wordModulus - heapBase + 8 ↔ n ≤ 31580634 := by
    unfold wordModulus heapBase
    omega
  rw [price] at cutoff
  rw [← cutoff]
  constructor
  · intro all xs small len
    have round : (xs.map UInt64.ofNat).map UInt64.toNat = xs := by
      rw [List.map_map]
      refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
      intro x mem
      exact UInt64.toNat_ofNat_of_lt' (by simpa using
        (width_bound (by decide : 0 < 1)).mp (small x mem))
    simpa only [round] using all (xs.map UInt64.ofNat) (by simpa using len)
  · intro all xs len
    apply all _ _ (by simpa using len)
    intro x mem
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
    exact (width_bound (by decide : 0 < 1)).mpr (by simpa using v.toNat_lt_size)


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
