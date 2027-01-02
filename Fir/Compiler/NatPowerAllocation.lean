module

public import Fir.Compiler.NatAllocation
public import Fir.Compiler.NatPowerCost

/-!
# Resource bounds for resident natural powers

For a single set bit we can compute the exact destination index before
allocating. A generic power instead makes a sequence of products. The
first calculation needs no heap workspace.
-/

@[expose] public section

namespace Fir.Compiler.NatAllocation

open Fir.LeanIR Fir.Compiler.Contract Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

/-- Count limbs without first forming the full bit index in a machine word.
Here `bit` is the index of the set bit in the entire input. -/
def powerCount (bit y : Nat) := bit / 64 * y + (bit % 64 * y) / 64 + 1

private theorem bit_split (bit y : Nat) :
    bit * y = bit % 64 * y + 64 * (bit / 64 * y) := by
  rw [← Nat.mul_assoc 64, ← Nat.add_mul, Nat.mod_add_div]

theorem powerCount_eq (bit y : Nat) :
    powerCount bit y = (naturalLimbs ((2 ^ bit) ^ y)).length := by
  rw [NatShortDivision.limb_count, ← Nat.pow_mul, Nat.log2_two_pow, bit_split,
    Nat.add_mul_div_left _ _ (by decide)]
  unfold powerCount
  omega

/-- The two products and the final limb count fit in i64, even when the
result object cannot possibly fit in Wasm32 memory. -/
theorem powerCount_fits {bit y : Nat}
    (index : bit / 64 < UInt32.size) (tagged : y ≤ maxImmediatePayload) :
    bit / 64 * y < UInt64.size ∧ bit % 64 * y < UInt64.size ∧ powerCount bit y < UInt64.size := by
  have a := Nat.mul_le_mul (Nat.le_of_lt index) tagged
  have b := Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt bit (by decide : 0 < 64))) tagged
  unfold powerCount
  simp only [UInt32.size, UInt64.size, maxImmediatePayload] at *
  omega

/-- The writer zeros all lower limbs and shifts a one into the last limb.
The Wasm shift masks its second operand modulo 64. -/
def powerLimbs (bit y : Nat) :=
  List.replicate (powerCount bit y - 1) (0 : UInt64) ++
    [(1 : UInt64) <<< UInt64.ofNat (bit % 64 * y)]

private theorem value_single_bit (n : Nat) (v : UInt64) :
    naturalLimbsValue (List.replicate n 0 ++ [v]) = UInt64.size ^ n * v.toNat := by
  induction n with
  | zero => simp [naturalLimbsValue]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, naturalLimbsValue, ih, Nat.pow_succ', Nat.mul_assoc]
    simp

theorem powerLimbs_eq {bit y : Nat}
    (index : bit / 64 < UInt32.size) (tagged : y ≤ maxImmediatePayload) :
    powerLimbs bit y = naturalLimbs ((2 ^ bit) ^ y) := by
  have count := powerCount_eq bit y
  have positive : 0 < powerCount bit y := by unfold powerCount; omega
  have valid := (powerCount_fits index tagged).2.1
  apply naturalLimbsValue_injective_of_length_eq
  · simp only [powerLimbs, List.length_append, List.length_replicate, List.length_singleton]
    omega
  rw [powerLimbs, value_single_bit, naturalLimbs_value, ← Nat.pow_mul, UInt64.toNat_shiftLeft,
    UInt64.toNat_ofNat_of_lt' valid, Nat.shiftLeft_eq, show (1 : UInt64).toNat = 1 by rfl, Nat.one_mul]
  have low : 2 ^ (bit % 64 * y % 64) < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_eq_of_lt low, show UInt64.size = 2 ^ 64 by rfl, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  have := bit_split bit y
  unfold powerCount
  omega

/-- Saturation before narrowing cannot turn an oversized request into an
accepted small object. The bound is the resident big-numeric allocator's
strict limb-count test for a 32-byte header and eight bytes per limb. -/
theorem narrow_powerCount (count : Nat) :
    let narrowed := UInt32.ofNat (min count 0xffffffff)
    (narrowed.toNat < 536870908 ↔ headerBytes + naturalLimbBytes * count < wordModulus) ∧
    (narrowed.toNat < 536870908 → narrowed.toNat = count) := by
  dsimp only
  rw [UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
  unfold headerBytes naturalLimbBytes wordModulus
  omega

/-! ## Worst case for the generic loop -/

/-- Taking floors of the individual logarithms only decreases the sum.
Comparing the product to one power avoids rounding up once per exponent. -/
private theorem aggregate_cost {x : Nat} (hx : 2 ≤ x) (es : List Nat) :
    let ns := es.map (x ^ ·)
    8 * (ns.map naturalAllocationBytes).sum ≤ 320 * es.length + (x ^ es.sum).log2 ∧
    8 * (ns.map (fun n => payloadBytes (.natural n))).sum ≤ 64 * es.length + (x ^ es.sum).log2 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    dsimp only at ih ⊢
    have pos (i : Nat) : x ^ i ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
    have logs : (x ^ e).log2 + (x ^ es.sum).log2 ≤ (x ^ (e + es.sum)).log2 := by
      apply (Nat.le_log2 (pos _)).2
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.log2_self_le (pos _)) (Nat.log2_self_le (pos _))
    have extent : naturalAllocationBytes (x ^ e) ≤ 40 + (x ^ e).log2 / 8 := by
      unfold naturalAllocationBytes
      split
      · omega
      · rw [align8_limbs]
        have := limbs_bytes (x ^ e)
        unfold headerBytes naturalLimbBytes
        omega
    have raw : payloadBytes (.natural (x ^ e)) ≤ 8 + (x ^ e).log2 / 8 := by
      change 8 * (naturalLimbs (x ^ e)).length ≤ _
      have := limbs_bytes (x ^ e)
      omega
    obtain ⟨obj, digits⟩ := ih
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    constructor <;> omega

private theorem log_multiple {x y s k : Nat} (hx : 2 ≤ x) (hk : 0 < k)
    (bound : s ≤ k * y) : (x ^ s).log2 < ((x ^ y).log2 + 1) * k := by
  apply (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by omega)))).2
  refine Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < x) bound) ?_
  rw [Nat.mul_comm k, Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_log2_self (by omega)

open NatPowerCost

/-- Values passed to the product allocator in the ordinary square-and-
multiply loop. The final product, including multiplication by one, counts. -/
def powerRequests (x y : Nat) := (products 0 1 y).map (x ^ ·)

/-- An upper bound for the whole loop with no reuse. The sum of the
exponents is at most four times the exponent of the last product. -/
theorem power_bytes {x y : Nat} (hx : 2 ≤ x) (hy : 0 < y) :
    ((powerRequests x y).map naturalAllocationBytes).sum ≤
      40 * (2 * y.log2 + 1) + (x ^ y).log2 / 2 := by
  have log := log_multiple hx (by decide : 0 < 4) (products_sum_le y hy)
  have cost := (aggregate_cost hx (products 0 1 y)).1
  have length := products_length_le y hy
  unfold powerRequests
  omega

/-- A non-tagged source answer charged within the one MiB floor implies
an exponent below 2^23, at most 45 products and a conservative cold
cursor bound. The extra bytes are not implied by the source charge. -/
theorem power_peak {x y : Nat} (hx : 2 ≤ x) (hy : 0 < y)
    (heap : Impure.maxTaggedPayload < x ^ y) (small : charge (x ^ y) ≤ floorBytes) :
    y < 2 ^ 23 ∧ (powerRequests x y).length ≤ 45 ∧
    ((powerRequests x y).map naturalAllocationBytes).sum ≤ charge (x ^ y) + 3147339 ∧
    ((powerRequests x y).map naturalAllocationBytes).sum ≤ 4195915 := by
  have bytes := power_bytes hx hy
  have length := products_length_le y hy
  have count : (powerRequests x y).length = (products 0 1 y).length := List.length_map _
  have bound : y ≤ (x ^ y).log2 :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by omega)))).2 (Nat.pow_le_pow_left hx _)
  have cost : charge (x ^ y) = 32 + (x ^ y).log2 / 8 + 16 := by
    rw [charge, ite_eq_right (Nat.not_le_of_lt heap), objectBytes, headerBytes]
  unfold floorBytes at small
  have short : y < 2 ^ 23 := by omega
  have bits := (Nat.log2_lt (by omega : y ≠ 0)).2 short
  omega

end Fir.Compiler.NatAllocation
