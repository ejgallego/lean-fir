module

public import FirTalos.Binary.FloatBridge
public import Fir.LeanIR.CoreBodies
import all Fir.LeanIR.FloatPrimitives

/-!
# Numerical agreement between Lean `Float.Model` and Talos `Wasm.IEEE754`

Proves `FirTalos.Binary.FloatBridge.Agrees` for all nine mathematical IEEE-754
binary64 arithmetic, conversion, and rounding operations registered in
`Fir.LeanIR.FloatPrimitives`:

1. `UInt64.toFloat` (`.fromUInt64`)
2. `Float.add` (`.add`)
3. `Float.sub` (`.sub`)
4. `Float.mul` (`.mul`)
5. `Float.div` (`.div`)
6. `Float.sqrt` (`.sqrt`)
7. `Float.floor` (`.floor`)
8. `Float.round` (`.round`)
9. `Float.toUInt64` (`.toUInt64`)

The two numeric implementations (`Init.Data.Float.Model` in Lean 4 and
`Wasm.IEEE754` in Talos) remain completely independent. The proof factors
through:
- Decoding/packing correspondence (`UnpackedFloat.unpack`/`pack` ↔
  `IEEE754.decode`/`packRounded`);
- Exact-ratio `ExtendedMantissa` shifting ↔ `IEEE754.roundRatio`;
- A single unified rounding theorem `pack_roundWithAccuracy_eq_encodeRatio`
  covering `fromUInt64`, `add`, `sub`, `mul`, `div`, `floor`, and `round`,
  plus direct exact-midpoint proofs for `sqrt` and saturating truncation for
  `toUInt64`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.FloatNumericAgreement

open Float.Model Float.Model.UnpackedFloat
open Fir.LeanIR Fir.Compiler.Primitives
open FirTalos.Binary.FloatBridge FirTalos.Binary.LinkerFloat
open Wasm

/-! ## 1. Signs, `Nat.log2`, Exact Ratios, and `ExtendedMantissa` ↔ `roundRatio` -/

private def signNeg : Sign → Bool
  | .negative => true
  | .positive => false

private def signOfBool : Bool → Sign
  | true => .negative
  | false => .positive

@[simp] private theorem signNeg_signOfBool (b : Bool) : signNeg (signOfBool b) = b := by
  cases b <;> rfl

@[simp] private theorem signOfBool_signNeg (s : Sign) : signOfBool (signNeg s) = s := by
  cases s <;> rfl

@[simp] private theorem signNeg_mul (s₁ s₂ : Sign) :
    signNeg (s₁ * s₂) = (signNeg s₁ != signNeg s₂) := by
  cases s₁ <;> cases s₂ <;> rfl

@[simp] private theorem signNeg_div (s₁ s₂ : Sign) :
    signNeg (s₁ / s₂) = (signNeg s₁ != signNeg s₂) := by
  cases s₁ <;> cases s₂ <;> rfl

@[simp] private theorem signNeg_neg (s : Sign) :
    signNeg (-s) = !signNeg s := by
  cases s <;> rfl

private theorem sign_apply_eq_signed (s : Sign) (m : Nat) :
    s.apply (m : Int) = IEEE754.signed (signNeg s) m := by
  cases s <;> rfl

private theorem pow2_log2_le {n : Nat} (hn : 0 < n) : 2 ^ n.log2 ≤ n :=
  Nat.log2_self_le (Nat.ne_of_gt hn)

private theorem lt_pow2_log2_succ (n : Nat) : n < 2 ^ (n.log2 + 1) := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have h := (Nat.log2_lt h0).mp (Nat.lt_succ_self n.log2)
    exact h

private theorem log2_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    n.log2 = k := by
  have hne : n ≠ 0 := by
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have h1 : k ≤ n.log2 := (Nat.le_log2 hne).mpr hlo
  have h2 : n.log2 < k + 1 := (Nat.log2_lt hne).mpr hhi
  omega

private theorem log2_mul_pow2 {n : Nat} (hn : 0 < n) (k : Nat) :
    (n * 2 ^ k).log2 = n.log2 + k := by
  apply log2_eq_of_bounds
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul_right (2 ^ k) (pow2_log2_le hn)
  · rw [show n.log2 + k + 1 = (n.log2 + 1) + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_pow2_log2_succ n) (Nat.two_pow_pos k)

private theorem log2_shiftLeft {n : Nat} (hn : 0 < n) (k : Nat) :
    (n <<< k).log2 = n.log2 + k := by
  rw [Nat.shiftLeft_eq]
  exact log2_mul_pow2 hn k

private theorem toUInt64_toNat_eq (n : Nat) : n.toUInt64.toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

private theorem roundRatio_mul_right {n d c : Nat} (hc : 0 < c) :
    IEEE754.roundRatio (n * c) (d * c) = IEEE754.roundRatio n d := by
  unfold IEEE754.roundRatio
  rw [Nat.mul_div_mul_right n d hc, Nat.mul_mod_mul_right c n d]
  have hassoc : 2 * (n % d * c) = 2 * (n % d) * c := (Nat.mul_assoc 2 (n % d) c).symm
  have hlt : (2 * (n % d * c) > d * c) ↔ (2 * (n % d) > d) := by
    rw [hassoc]; exact Nat.mul_lt_mul_right hc
  have heq : (2 * (n % d * c) = d * c) ↔ (2 * (n % d) = d) := by
    rw [hassoc]; exact Nat.mul_right_cancel_iff hc
  have hdec1 : decide (2 * (n % d * c) > d * c) = decide (2 * (n % d) > d) := by
    simp [hlt]
  have hdec2 : (2 * (n % d * c) == d * c) = (2 * (n % d) == d) := by
    simp [heq]
  simp only [hdec1, hdec2]

private theorem roundRatio_scale_cancel {num den : Nat} {e e₀ q : Int}
    (h₀ : e₀ ≤ e) (hq : e₀ ≤ q) :
    let (n, d) := IEEE754.scaleRatio num den (e - q)
    IEEE754.roundRatio (num * 2 ^ (e - e₀).toNat) (den * 2 ^ (q - e₀).toNat) =
      IEEE754.roundRatio n d := by
  dsimp only
  rw [IEEE754.scaleRatio]
  split
  · rename_i hge
    have hsum : (e - e₀).toNat = (e - q).toNat + (q - e₀).toNat := by omega
    rw [hsum, Nat.pow_add, ← Nat.mul_assoc]
    exact roundRatio_mul_right (Nat.two_pow_pos _)
  · rename_i hlt
    have hsum : (q - e₀).toNat = (-(e - q)).toNat + (e - e₀).toNat := by omega
    rw [hsum, Nat.pow_add, ← Nat.mul_assoc]
    exact roundRatio_mul_right (Nat.two_pow_pos _)

private theorem nat_compare_lt {a b : Nat} (h : a < b) : compare a b = .lt := by
  change compareOfLessAndEq a b = .lt
  unfold compareOfLessAndEq
  simp [h]

private theorem nat_compare_eq {a b : Nat} (h : a = b) : compare a b = .eq := by
  change compareOfLessAndEq a b = .eq
  unfold compareOfLessAndEq
  simp [h]

private theorem nat_compare_gt {a b : Nat} (h : b < a) : compare a b = .gt := by
  change compareOfLessAndEq a b = .gt
  unfold compareOfLessAndEq
  simp [show ¬ (a < b) by omega, show ¬ (a = b) by omega]

private theorem roundToNearestEven_accuracyOfFraction {q r d : Nat}
    (hd : 0 < d) (hr : r < d) :
    (accuracyOfFraction r d).roundToNearestEven q =
      IEEE754.roundRatio (q * d + r) d := by
  unfold accuracyOfFraction IEEE754.roundRatio
  dsimp only
  have hdiv : (q * d + r) / d = q := by
    rw [Nat.mul_comm q d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (q * d + r) % d = r := by
    rw [Nat.mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [hdiv, hmod]
  split
  · rename_i hr0
    subst hr0
    have h1 : ¬ (0 > d) := by omega
    have h2 : ¬ (0 = d) := by omega
    simp [Accuracy.roundToNearestEven, h1, h2]
  · rename_i hrne
    by_cases hgt : 2 * r > d
    · rw [nat_compare_gt hgt]
      simp [Accuracy.roundToNearestEven, hgt]
    · by_cases heq : 2 * r = d
      · rw [nat_compare_eq heq]
        simp only [Accuracy.roundToNearestEven, heq, beq_self_eq_true, Bool.true_and]
        rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · simp [hq0]
        · simp [hq1]
      · rw [nat_compare_lt (by omega : 2 * r < d)]
        simp [Accuracy.roundToNearestEven, hgt, heq]

private theorem shiftRightOne_ofMantissaAndAccuracy {q r d : Nat}
    (hd : 0 < d) (hr : r < d) :
    (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction r d)).shiftRightOne =
      ExtendedMantissa.ofMantissaAndAccuracy (q / 2)
        (accuracyOfFraction ((q % 2) * d + r) (2 * d)) := by
  have hq2 := Nat.mod_two_eq_zero_or_one q
  unfold accuracyOfFraction ExtendedMantissa.shiftRightOne ExtendedMantissa.ofMantissaAndAccuracy
  rcases hq2 with hq0 | hq1
  · simp only [hq0, Nat.zero_mul, Nat.zero_add]
    by_cases hr0 : r = 0
    · subst hr0; simp [hq0]
    · have hcmp2 : compare (2 * r) (2 * d) = .lt := nat_compare_lt (by omega)
      simp only [hr0, ↓reduceIte, hcmp2]
      cases compare (2 * r) d <;> simp [hq0]
  · simp only [hq1, Nat.one_mul]
    have hne : d + r ≠ 0 := by omega
    by_cases hr0 : r = 0
    · subst hr0
      have hd0 : d ≠ 0 := Nat.ne_of_gt hd
      simp [hd0, hq1]
    · have hcmp2 : compare (2 * (d + r)) (2 * d) = .gt := nat_compare_gt (by omega)
      simp only [hr0, ↓reduceIte, hne, hcmp2]
      cases compare (2 * r) d <;> simp [hq1]

private theorem shiftRight_succ (em : ExtendedMantissa) (k : Nat) :
    em >>> (k + 1) = (em >>> k).shiftRightOne := rfl

private theorem shiftRight_ofMantissaAndAccuracy (k : Nat) {q r d : Nat}
    (hd : 0 < d) (hr : r < d) :
    (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction r d)) >>> k =
      ExtendedMantissa.ofMantissaAndAccuracy (q / 2 ^ k)
        (accuracyOfFraction ((q % 2 ^ k) * d + r) (2 ^ k * d)) := by
  induction k generalizing q r d with
  | zero =>
    change ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction r d) = _
    simp [Nat.mod_one]
  | succ k ih =>
    rw [shiftRight_succ, ih hd hr]
    have hdk : 0 < 2 ^ k * d := Nat.mul_pos (Nat.two_pow_pos k) hd
    have hrk : (q % 2 ^ k) * d + r < 2 ^ k * d := by
      have hlt : q % 2 ^ k + 1 ≤ 2 ^ k := Nat.mod_lt q (Nat.two_pow_pos k)
      have hm : (q % 2 ^ k + 1) * d ≤ 2 ^ k * d := Nat.mul_le_mul_right d hlt
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    rw [shiftRightOne_ofMantissaAndAccuracy hdk hrk]
    have hdiv : q / 2 ^ k / 2 = q / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hden : 2 * (2 ^ k * d) = 2 ^ (k + 1) * d := by
      rw [Nat.pow_succ]; ac_rfl
    have hrem : (q / 2 ^ k % 2) * (2 ^ k * d) + ((q % 2 ^ k) * d + r) =
        (q % 2 ^ (k + 1)) * d + r := by
      have hmod : q % 2 ^ (k + 1) = (q / 2 ^ k % 2) * 2 ^ k + q % 2 ^ k := by
        have h1 : q = 2 ^ (k + 1) * (q / 2 ^ (k + 1)) + q % 2 ^ (k + 1) :=
          (Nat.div_add_mod q (2 ^ (k + 1))).symm
        have h2 : q = 2 ^ k * (q / 2 ^ k) + q % 2 ^ k := (Nat.div_add_mod q (2 ^ k)).symm
        have h3 : q / 2 ^ k = 2 * (q / 2 ^ k / 2) + q / 2 ^ k % 2 :=
          (Nat.div_add_mod (q / 2 ^ k) 2).symm
        rw [hdiv] at h3
        have hlt1 : q % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt q (Nat.two_pow_pos _)
        have hlt2 : q % 2 ^ k < 2 ^ k := Nat.mod_lt q (Nat.two_pow_pos _)
        have hlt3 : q / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        have h2' : q = 2 ^ (k + 1) * (q / 2 ^ (k + 1)) + ((q / 2 ^ k % 2) * 2 ^ k + q % 2 ^ k) := by
          calc q = 2 ^ k * (2 * (q / 2 ^ (k + 1)) + q / 2 ^ k % 2) + q % 2 ^ k := by rw [← h3, ← h2]
            _ = 2 ^ (k + 1) * (q / 2 ^ (k + 1)) + ((q / 2 ^ k % 2) * 2 ^ k + q % 2 ^ k) := by
                rw [Nat.mul_add, hpow]; ac_rfl
        omega
      rw [hmod, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [hdiv, hden, hrem]

private theorem accuracy_ofMantissaAndAccuracy (m : Nat) (acc : Accuracy) :
    (ExtendedMantissa.ofMantissaAndAccuracy m acc).accuracy = acc := by
  cases acc with
  | exact => rfl
  | inexact o => cases o <;> rfl

private theorem mantissa_ofMantissaAndAccuracy (m : Nat) (acc : Accuracy) :
    (ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m := by
  cases acc with
  | exact => rfl
  | inexact o => cases o <;> rfl

private theorem roundedMantissa_shiftRight_ofMantissaAndAccuracy
    (k : Nat) {q r d : Nat} (hd : 0 < d) (hr : r < d) :
    ((ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction r d)) >>> k).roundedMantissa =
      IEEE754.roundRatio (q * d + r) (2 ^ k * d) := by
  rw [shiftRight_ofMantissaAndAccuracy k hd hr]
  unfold ExtendedMantissa.roundedMantissa
  rw [accuracy_ofMantissaAndAccuracy, mantissa_ofMantissaAndAccuracy]
  have hdk : 0 < 2 ^ k * d := Nat.mul_pos (Nat.two_pow_pos k) hd
  have hrk : (q % 2 ^ k) * d + r < 2 ^ k * d := by
    have hlt : q % 2 ^ k + 1 ≤ 2 ^ k := Nat.mod_lt q (Nat.two_pow_pos k)
    have hm : (q % 2 ^ k + 1) * d ≤ 2 ^ k * d := Nat.mul_le_mul_right d hlt
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  rw [roundToNearestEven_accuracyOfFraction hdk hrk]
  have heq : q / 2 ^ k * (2 ^ k * d) + ((q % 2 ^ k) * d + r) = q * d + r := by
    have hq : 2 ^ k * (q / 2 ^ k) + q % 2 ^ k = q := Nat.div_add_mod q (2 ^ k)
    calc q / 2 ^ k * (2 ^ k * d) + ((q % 2 ^ k) * d + r)
        = (2 ^ k * (q / 2 ^ k) + q % 2 ^ k) * d + r := by
          rw [Nat.add_mul, Nat.mul_comm (2 ^ k) (q / 2 ^ k), Nat.mul_assoc, Nat.add_assoc]
      _ = q * d + r := by rw [hq]
  rw [heq]

private theorem shiftRight_mantissa (em : ExtendedMantissa) (k : Nat) :
    (em >>> k).mantissa = em.mantissa / 2 ^ k := by
  induction k generalizing em with
  | zero =>
    change em.mantissa = em.mantissa / 1
    simp
  | succ k ih =>
    rw [shiftRight_succ]
    simp [ExtendedMantissa.shiftRightOne, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-! ## 2. Exact-Ratio Leading Exponent Characterization -/

private def ratioLeadingExp (num den : Nat) (e : Int) : Int :=
  let est := (num.log2 : Int) - den.log2 + e
  let (n, d) := IEEE754.scaleRatio num den (e - est)
  if n < d then est - 1 else est

private theorem scaleRatio_bounds_at_leading {num den : Nat} (hnum : 0 < num) (hden : 0 < den)
    (e : Int) :
    let L := ratioLeadingExp num den e
    let (n, d) := IEEE754.scaleRatio num den (e - L)
    d ≤ n ∧ n < 2 * d := by
  dsimp only [ratioLeadingExp]
  set est : Int := (num.log2 : Int) - den.log2 + e
  have hnum_lo : 2 ^ num.log2 ≤ num := pow2_log2_le hnum
  have hnum_hi : num < 2 ^ (num.log2 + 1) := lt_pow2_log2_succ num
  have hden_lo : 2 ^ den.log2 ≤ den := pow2_log2_le hden
  have hden_hi : den < 2 ^ (den.log2 + 1) := lt_pow2_log2_succ den
  -- First establish `d0 < 2 * n0` and `n0 < 2 * d0` for `(n0, d0) = scaleRatio num den (e - est)`
  have hdiff : e - est = (den.log2 : Int) - num.log2 := by omega
  have hpair :
      let (n0, d0) := IEEE754.scaleRatio num den (e - est)
      d0 < 2 * n0 ∧ n0 < 2 * d0 := by
    dsimp only
    rw [hdiff, IEEE754.scaleRatio]
    split
    · rename_i hge
      set s := ((den.log2 : Int) - num.log2).toNat
      have hk : den.log2 = num.log2 + s := by omega
      constructor
      · calc den < 2 ^ (den.log2 + 1) := hden_hi
          _ = 2 * (2 ^ num.log2 * 2 ^ s) := by
              rw [hk, Nat.pow_succ, Nat.pow_add]; ac_rfl
          _ ≤ 2 * (num * 2 ^ s) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hnum_lo)
      · calc num * 2 ^ s
            < 2 ^ (num.log2 + 1) * 2 ^ s :=
              Nat.mul_lt_mul_of_pos_right hnum_hi (Nat.two_pow_pos _)
          _ = 2 * 2 ^ den.log2 := by
              rw [hk, Nat.pow_succ, Nat.pow_add]; ac_rfl
          _ ≤ 2 * den := Nat.mul_le_mul_left 2 hden_lo
    · rename_i hlt
      set s := (-((den.log2 : Int) - num.log2)).toNat
      have hk : num.log2 = den.log2 + s := by omega
      constructor
      · calc den * 2 ^ s
            < 2 ^ (den.log2 + 1) * 2 ^ s :=
              Nat.mul_lt_mul_of_pos_right hden_hi (Nat.two_pow_pos _)
          _ = 2 * 2 ^ num.log2 := by
              rw [hk, Nat.pow_succ, Nat.pow_add]; ac_rfl
          _ ≤ 2 * num := Nat.mul_le_mul_left 2 hnum_lo
      · calc num < 2 ^ (num.log2 + 1) := hnum_hi
          _ = 2 * (2 ^ den.log2 * 2 ^ s) := by
              rw [hk, Nat.pow_succ, Nat.pow_add]; ac_rfl
          _ ≤ 2 * (den * 2 ^ s) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hden_lo)
  split
  · rename_i hlt0
    have hstep : e - (est - 1) = (e - est) + 1 := by omega
    rw [hstep]
    rw [IEEE754.scaleRatio] at hlt0 hpair ⊢
    split at hlt0
    · rename_i hge
      simp only [hge, ↓reduceIte] at hpair
      have hge1 : e - est + 1 ≥ 0 := by omega
      have hto : (e - est + 1).toNat = (e - est).toNat + 1 := by omega
      simp only [hge1, ↓reduceIte, hto, Nat.pow_succ]
      have hassoc : num * (2 ^ (e - est).toNat * 2) = 2 * (num * 2 ^ (e - est).toNat) := by ac_rfl
      rw [hassoc]; omega
    · rename_i hneg
      simp only [hneg, ↓reduceIte] at hpair
      by_cases h1 : e - est + 1 ≥ 0
      · have hto1 : (e - est + 1).toNat = 0 := by omega
        have hto0 : (-(e - est)).toNat = 1 := by omega
        simp only [h1, ↓reduceIte, hto1, Nat.pow_zero, Nat.mul_one]
        simp only [hto0, Nat.pow_one] at hlt0 hpair
        omega
      · have hto : (-(e - est)).toNat = (-(e - est + 1)).toNat + 1 := by omega
        simp only [h1, ↓reduceIte]
        rw [hto, Nat.pow_succ] at hlt0 hpair
        have hassoc : den * (2 ^ (-(e - est + 1)).toNat * 2) = 2 * (den * 2 ^ (-(e - est + 1)).toNat) := by ac_rfl
        rw [hassoc] at hlt0 hpair
        omega
  · rename_i hge0
    exact ⟨Nat.le_of_not_lt hge0, hpair.2⟩

private theorem scaleRatio_bounds_at {num den : Nat} (hnum : 0 < num) (hden : 0 < den)
    (e k : Int) :
    (k ≤ ratioLeadingExp num den e →
      2 ^ (ratioLeadingExp num den e - k).toNat * (IEEE754.scaleRatio num den (e - k)).2 ≤
        (IEEE754.scaleRatio num den (e - k)).1 ∧
      (IEEE754.scaleRatio num den (e - k)).1 <
        2 ^ ((ratioLeadingExp num den e - k).toNat + 1) * (IEEE754.scaleRatio num den (e - k)).2) ∧
    (ratioLeadingExp num den e < k →
      2 ^ ((k - ratioLeadingExp num den e).toNat - 1) * (IEEE754.scaleRatio num den (e - k)).1 <
        2 ^ (k - ratioLeadingExp num den e).toNat * (IEEE754.scaleRatio num den (e - k)).2 ∧
      (ratioLeadingExp num den e + 2 ≤ k →
        2 * (IEEE754.scaleRatio num den (e - k)).1 < (IEEE754.scaleRatio num den (e - k)).2) ∧
      (IEEE754.scaleRatio num den (e - k)).1 < (IEEE754.scaleRatio num den (e - k)).2) := by
  set L := ratioLeadingExp num den e
  have hL := scaleRatio_bounds_at_leading hnum hden e
  have hcross :
      ∀ (a b : Int), b ≤ a →
        (IEEE754.scaleRatio num den a).1 * (IEEE754.scaleRatio num den b).2 =
          (IEEE754.scaleRatio num den b).1 * (IEEE754.scaleRatio num den a).2 *
            2 ^ (a - b).toNat := by
    intro a b hba
    unfold IEEE754.scaleRatio
    split
    · rename_i ha
      split
      · rename_i hb
        dsimp only
        have hs : a.toNat = b.toNat + (a - b).toNat := by omega
        rw [hs, Nat.pow_add]
        simp only [Nat.mul_assoc]
        rw [Nat.mul_comm (2 ^ (a - b).toNat) den]
      · rename_i hb
        dsimp only
        have hs : (a - b).toNat = a.toNat + (-b).toNat := by omega
        rw [hs, Nat.pow_add]
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm den (2 ^ a.toNat)]
    · rename_i ha
      have hb : ¬ (b ≥ 0) := by omega
      simp only [hb, ↓reduceIte]
      have hs : (-b).toNat = (-a).toNat + (a - b).toNat := by omega
      rw [hs, Nat.pow_add]
      simp only [Nat.mul_assoc]
  set nL := (IEEE754.scaleRatio num den (e - L)).1
  set dL := (IEEE754.scaleRatio num den (e - L)).2
  set nk := (IEEE754.scaleRatio num den (e - k)).1
  set dk := (IEEE754.scaleRatio num den (e - k)).2
  have hdL : 0 < dL := by
    dsimp only [dL, IEEE754.scaleRatio]
    split
    · exact hden
    · exact Nat.mul_pos hden (Nat.two_pow_pos _)
  have hdk : 0 < dk := by
    dsimp only [dk, IEEE754.scaleRatio]
    split
    · exact hden
    · exact Nat.mul_pos hden (Nat.two_pow_pos _)
  constructor
  · intro hkL
    have hc := hcross (e - k) (e - L) (by omega)
    have hdiff : e - k - (e - L) = L - k := by omega
    rw [hdiff] at hc
    constructor
    · apply Nat.le_of_mul_le_mul_right _ hdL
      calc 2 ^ (L - k).toNat * dk * dL
          = dL * dk * 2 ^ (L - k).toNat := by ac_rfl
        _ ≤ nL * dk * 2 ^ (L - k).toNat :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL.1)
        _ = nk * dL := hc.symm
    · apply Nat.lt_of_mul_lt_mul_right (a := dL)
      calc nk * dL = nL * dk * 2 ^ (L - k).toNat := hc
        _ < (2 * dL) * dk * 2 ^ (L - k).toNat :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hL.2 hdk) (Nat.two_pow_pos _)
        _ = 2 ^ ((L - k).toNat + 1) * dk * dL := by
            rw [Nat.pow_succ]; ac_rfl
  · intro hLk
    have hc := hcross (e - L) (e - k) (by omega)
    have hdiff : e - L - (e - k) = k - L := by omega
    rw [hdiff] at hc
    have hlt_pow : nk * 2 ^ (k - L).toNat < 2 * dk := by
      apply Nat.lt_of_mul_lt_mul_right (a := dL)
      calc nk * 2 ^ (k - L).toNat * dL
          = nk * dL * 2 ^ (k - L).toNat := by ac_rfl
        _ = nL * dk := hc.symm
        _ < (2 * dL) * dk := Nat.mul_lt_mul_of_pos_right hL.2 hdk
        _ = 2 * dk * dL := by ac_rfl
    have hge1 : 1 ≤ (k - L).toNat := by omega
    have hpow_ge2 : 2 ≤ 2 ^ (k - L).toNat := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (k - L).toNat := Nat.pow_le_pow_right (by decide) hge1
    have hnk_lt : nk < dk := by
      have : nk * 2 ≤ nk * 2 ^ (k - L).toNat := Nat.mul_le_mul_left nk hpow_ge2
      omega
    refine ⟨?_, ?_, hnk_lt⟩
    · have hsub : 2 ^ ((k - L).toNat - 1) ≤ 2 ^ (k - L).toNat :=
        Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ ((k - L).toNat - 1) * nk
          < 2 ^ ((k - L).toNat - 1) * dk := Nat.mul_lt_mul_of_pos_left hnk_lt (Nat.two_pow_pos _)
        _ ≤ 2 ^ (k - L).toNat * dk := Nat.mul_le_mul_right dk hsub
    · intro hL2
      have hge2 : 2 ≤ (k - L).toNat := by omega
      have hpow_ge4 : 4 ≤ 2 ^ (k - L).toNat := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (k - L).toNat := Nat.pow_le_pow_right (by decide) hge2
      have : nk * 4 ≤ nk * 2 ^ (k - L).toNat := Nat.mul_le_mul_left nk hpow_ge4
      omega

/-! ## 3. Bit-Level Unpack/Decode and Pack/PackRounded Correspondence -/

private theorem binary64_constants :
    IEEE754.binary64.fractionBits = 52 ∧
    IEEE754.binary64.exponentBits = 11 ∧
    IEEE754.binary64.bias = 1023 ∧
    IEEE754.binary64.signBit = 2 ^ 63 ∧
    IEEE754.binary64.hiddenBit = 2 ^ 52 ∧
    IEEE754.binary64.maxExponentField = 2047 ∧
    IEEE754.binary64.minExponent = -1022 ∧
    IEEE754.binary64.maxExponent = 1023 := by
  decide

private theorem format_binary64_constants :
    Format.binary64.mantissaBitsWithoutImplicit = 52 ∧
    Format.binary64.exponentBits = 11 ∧
    Format.binary64.numBits = 64 ∧
    Format.binary64.mantissaBits = 53 ∧
    Format.binary64.exponentBias = 1023 ∧
    Format.binary64.minExponent = -1074 := by
  decide

private theorem pack_lt_u64 (neg : Bool) {exp frac : Nat}
    (hexp : exp < 2048) (hfrac : frac < 2 ^ 52) :
    IEEE754.pack IEEE754.binary64 neg exp frac < 2 ^ 64 := by
  unfold IEEE754.pack IEEE754.Format.signBit IEEE754.Format.hiddenBit IEEE754.binary64
  cases neg <;> simp <;> omega

private theorem pack_fields (neg : Bool) {exp frac : Nat}
    (hexp : exp < 2048) (hfrac : frac < 2 ^ 52) :
    let p := IEEE754.pack IEEE754.binary64 neg exp frac
    (p / 2 ^ 63 % 2 == 1) = neg ∧
    p / 2 ^ 52 % 2048 = exp ∧
    p % 2 ^ 52 = frac := by
  dsimp only [IEEE754.pack, IEEE754.Format.signBit, IEEE754.Format.hiddenBit, IEEE754.binary64]
  cases neg <;> simp <;> refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem shiftLeft_or_eq_add {x y k : Nat} (hy : y < 2 ^ k) :
    (x <<< k) ||| y = x * 2 ^ k + y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.false_or]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : x * 2 ^ k = (x * 2 ^ (k - i)) * 2 ^ i := by
      rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    have hdiv : (x * 2 ^ k + y) / 2 ^ i = x * 2 ^ (k - i) + y / 2 ^ i := by
      rw [hpow, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
    have heven : (x * 2 ^ (k - i)) % 2 = 0 := by
      have hk1 : k - i = (k - i - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
    rw [hdiv, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
  · have hge : k ≤ i := by omega
    have hy0 : y.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hge))
    simp only [hge, decide_true, Bool.true_and, hy0, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (x * 2 ^ k + y) / 2 ^ i = x / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm x (2 ^ k),
        Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hy, Nat.add_zero]
    rw [hdiv]

private theorem packComponents_eq_pack (s : Sign) {exp frac : Nat}
    (hexp : exp < 2048) (hfrac : frac < 2 ^ 52) :
    UInt64.ofBitVec (packComponents .binary64 s (BitVec.ofNat 11 exp) (BitVec.ofNat 52 frac)) =
      (IEEE754.pack IEEE754.binary64 (signNeg s) exp frac).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hlt := pack_lt_u64 (signNeg s) hexp hfrac
  rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt hlt]
  change (packComponents .binary64 s (BitVec.ofNat 11 exp) (BitVec.ofNat 52 frac)).toNat = _
  unfold packComponents IEEE754.pack IEEE754.Format.signBit IEEE754.Format.hiddenBit IEEE754.binary64
  rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hexp, Nat.mod_eq_of_lt hfrac,
    shiftLeft_or_eq_add (k := 11) (by omega : exp < 2 ^ 11),
    shiftLeft_or_eq_add (k := 52) hfrac]
  cases s <;> simp [Sign.toBitVec, signNeg, Nat.add_mul]

private theorem packedZero_eq (s : Sign) :
    UInt64.ofBitVec (packedZero .binary64 s) = (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64 := by
  simpa [packedZero, IEEE754.zero] using packComponents_eq_pack s (exp := 0) (frac := 0) (by decide) (by decide)

private theorem packedInfinity_eq (s : Sign) :
    UInt64.ofBitVec (packedInfinity .binary64 s) =
      (IEEE754.infinity IEEE754.binary64 (signNeg s)).toUInt64 := by
  have h : (-1#11 : BitVec 11) = BitVec.ofNat 11 2047 := by decide
  simpa [packedInfinity, IEEE754.infinity, IEEE754.Format.maxExponentField, IEEE754.binary64, h] using
    packComponents_eq_pack s (exp := 2047) (frac := 0) (by decide) (by decide)

private theorem packedNaN_eq :
    UInt64.ofBitVec (packedNaN .binary64) =
      (IEEE754.canonicalNaN IEEE754.binary64).toUInt64 := by
  decide

private theorem canonicalNaN_u64 :
    (IEEE754.canonicalNaN IEEE754.binary64).toUInt64 = 0x7ff8000000000000 := by
  decide

private theorem canonicalResult_of_not_nan {a : UInt64}
    (h : IEEE754.isNaN IEEE754.binary64 a.toNat = false) :
    canonicalResult a = a := by
  unfold canonicalResult
  have heq : Wasm.f64Eq a a = true := by
    simp [Wasm.f64Eq, IEEE754.eq, h]
  simp [heq]

private theorem canonicalResult_of_nan {a : UInt64}
    (h : IEEE754.isNaN IEEE754.binary64 a.toNat = true) :
    canonicalResult a = 0x7ff8000000000000 := by
  unfold canonicalResult
  have heq : Wasm.f64Eq a a = false := by
    simp [Wasm.f64Eq, IEEE754.eq, h]
  simp [heq]

private theorem decode_pack_eq (neg : Bool) {exp frac : Nat}
    (hexp : exp < 2048) (hfrac : frac < 2 ^ 52) :
    IEEE754.decode IEEE754.binary64 (IEEE754.pack IEEE754.binary64 neg exp frac) =
      if exp == 2047 then if frac == 0 then .infinity neg else .nan
      else if exp == 0 then .finite neg frac (-1074)
      else .finite neg (2 ^ 52 + frac) ((exp : Int) - 1075) := by
  have hf := pack_fields neg hexp hfrac
  dsimp only at hf
  have hsb : IEEE754.binary64.signBit = 2 ^ 63 := binary64_constants.2.2.2.1
  have hhb : IEEE754.binary64.hiddenBit = 2 ^ 52 := binary64_constants.2.2.2.2.1
  have heb : 2 ^ IEEE754.binary64.exponentBits = 2048 := by decide
  have hmax : IEEE754.binary64.maxExponentField = 2047 := binary64_constants.2.2.2.2.2.1
  have hmin : IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits = -1074 := by decide
  have hsub : (exp : Int) - IEEE754.binary64.bias - IEEE754.binary64.fractionBits = (exp : Int) - 1075 := by
    have h1 := binary64_constants.1
    have h2 := binary64_constants.2.2.1
    omega
  unfold IEEE754.decode
  dsimp only
  rw [hsb, hhb, heb, hmax, hmin, hf.1, hf.2.1, hf.2.2, hsub]

private theorem isNaN_of_decode_infinity {f : IEEE754.Format} {bits : Nat} {neg : Bool}
    (h : IEEE754.decode f bits = .infinity neg) : IEEE754.isNaN f bits = false := by
  unfold IEEE754.isNaN; rw [h]

private theorem isNaN_of_decode_finite {f : IEEE754.Format} {bits : Nat} {neg : Bool} {m : Nat} {e : Int}
    (h : IEEE754.decode f bits = .finite neg m e) : IEEE754.isNaN f bits = false := by
  unfold IEEE754.isNaN; rw [h]

private theorem isNaN_of_decode_nan {f : IEEE754.Format} {bits : Nat}
    (h : IEEE754.decode f bits = .nan) : IEEE754.isNaN f bits = true := by
  unfold IEEE754.isNaN; rw [h]

private theorem isNaN_pack_false (neg : Bool) {exp frac : Nat}
    (hexp : exp < 2048) (hfrac : frac < 2 ^ 52)
    (hok : exp ≠ 2047 ∨ frac = 0) :
    IEEE754.isNaN IEEE754.binary64 (IEEE754.pack IEEE754.binary64 neg exp frac) = false := by
  have hd := decode_pack_eq neg hexp hfrac
  by_cases h2047 : exp = 2047
  · have hfrac0 : frac = 0 := by
      rcases hok with hne | h0
      · exact absurd h2047 hne
      · exact h0
    apply isNaN_of_decode_infinity (neg := neg)
    rw [hd, beq_iff_eq.mpr h2047, beq_iff_eq.mpr hfrac0]; simp only [↓reduceIte]
  · by_cases h0 : exp = 0
    · apply isNaN_of_decode_finite (neg := neg) (m := frac) (e := -1074)
      rw [hd, beq_false_of_ne h2047, beq_iff_eq.mpr h0]; simp only [Bool.false_eq_true, ↓reduceIte]
    · apply isNaN_of_decode_finite (neg := neg) (m := 2 ^ 52 + frac) (e := (exp : Int) - 1075)
      rw [hd, beq_false_of_ne h2047, beq_false_of_ne h0]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem canonicalResult_pack {neg : Bool} {exp frac : Nat}
    (hexp : exp < 2048) (hfrac : frac < 2 ^ 52) (hok : exp ≠ 2047 ∨ frac = 0) :
    canonicalResult (IEEE754.pack IEEE754.binary64 neg exp frac).toUInt64 =
      (IEEE754.pack IEEE754.binary64 neg exp frac).toUInt64 := by
  apply canonicalResult_of_not_nan
  rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt (pack_lt_u64 neg hexp hfrac)]
  exact isNaN_pack_false neg hexp hfrac hok

private theorem canonicalResult_zero (neg : Bool) :
    canonicalResult (IEEE754.zero IEEE754.binary64 neg).toUInt64 =
      (IEEE754.zero IEEE754.binary64 neg).toUInt64 :=
  canonicalResult_pack (by decide) (Nat.two_pow_pos 52) (.inr rfl)

private theorem canonicalResult_infinity (neg : Bool) :
    canonicalResult (IEEE754.infinity IEEE754.binary64 neg).toUInt64 =
      (IEEE754.infinity IEEE754.binary64 neg).toUInt64 := by
  unfold IEEE754.infinity
  rw [binary64_constants.2.2.2.2.2.1]
  exact canonicalResult_pack (by decide) (Nat.two_pow_pos 52) (.inr rfl)

private theorem canonicalResult_canonicalNaN :
    canonicalResult (IEEE754.canonicalNaN IEEE754.binary64).toUInt64 =
      (IEEE754.canonicalNaN IEEE754.binary64).toUInt64 := by
  have hlt : IEEE754.canonicalNaN IEEE754.binary64 < 2 ^ 64 := by
    unfold IEEE754.canonicalNaN
    rw [binary64_constants.2.2.2.2.2.1, binary64_constants.1]
    exact pack_lt_u64 false (by decide) (by decide)
  have hnan : IEEE754.isNaN IEEE754.binary64 (IEEE754.canonicalNaN IEEE754.binary64).toUInt64.toNat = true := by
    rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt hlt]
    apply isNaN_of_decode_nan
    unfold IEEE754.canonicalNaN
    rw [binary64_constants.2.2.2.2.2.1, binary64_constants.1,
      decode_pack_eq false (by decide) (by decide)]
    have hne : ((2 ^ (52 - 1) : Nat) == 0) = false := by decide
    rw [beq_self_eq_true, hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
  rw [canonicalResult_of_nan hnan, canonicalNaN_u64]

private theorem canonicalResult_packRounded (neg : Bool) (sig : Nat) (exp : Int)
    (hsig : sig ≤ 2 ^ 53) (_hmin : -1074 ≤ exp) :
    canonicalResult (IEEE754.packRounded IEEE754.binary64 neg sig exp).toUInt64 =
      (IEEE754.packRounded IEEE754.binary64 neg sig exp).toUInt64 := by
  unfold IEEE754.packRounded
  by_cases hlt : sig < IEEE754.binary64.hiddenBit
  · simp only [hlt, ↓reduceIte]
    have hlt52 : sig < 2 ^ 52 := hlt
    exact canonicalResult_pack (by decide) hlt52 (.inl (by decide))
  · simp only [hlt, ↓reduceIte]
    by_cases hcarry : sig ≥ 2 * IEEE754.binary64.hiddenBit
    · simp only [hcarry, ↓reduceIte]
      by_cases hovf : exp + IEEE754.binary64.fractionBits + 1 > IEEE754.binary64.maxExponent
      · simp only [hovf, ↓reduceIte]; exact canonicalResult_infinity neg
      · simp only [hovf, ↓reduceIte]
        have hexp_lt : (exp + IEEE754.binary64.fractionBits + 1 + IEEE754.binary64.bias).toNat < 2047 := by
          have := binary64_constants; omega
        have hfrac_lt : sig / 2 - IEEE754.binary64.hiddenBit < 2 ^ 52 := by
          have := binary64_constants; omega
        exact canonicalResult_pack (by omega) hfrac_lt (.inl (by omega))
    · simp only [hcarry, ↓reduceIte, Int.add_zero]
      by_cases hovf : exp + IEEE754.binary64.fractionBits > IEEE754.binary64.maxExponent
      · simp only [hovf, ↓reduceIte]; exact canonicalResult_infinity neg
      · simp only [hovf, ↓reduceIte]
        have hexp_lt : (exp + IEEE754.binary64.fractionBits + IEEE754.binary64.bias).toNat < 2047 := by
          have := binary64_constants; omega
        have hfrac_lt : sig - IEEE754.binary64.hiddenBit < 2 ^ 52 := by
          have := binary64_constants; omega
        exact canonicalResult_pack (by omega) hfrac_lt (.inl (by omega))

/-- Decoded view of a binary64 `UInt64`, tying `UnpackedFloat.unpack` and
`IEEE754.decode` together with exact format bounds. -/
private inductive Decoded64 (a : UInt64) : Prop where
  | nan
      (hu : UnpackedFloat.unpack .binary64 a.toBitVec = .notANumber)
      (hd : IEEE754.decode IEEE754.binary64 a.toNat = .nan)
      (hnan : IEEE754.isNaN IEEE754.binary64 a.toNat = true)
  | infinity (s : Sign)
      (hu : UnpackedFloat.unpack .binary64 a.toBitVec = .infinity s)
      (hd : IEEE754.decode IEEE754.binary64 a.toNat = .infinity (signNeg s))
      (ha : a = (IEEE754.infinity IEEE754.binary64 (signNeg s)).toUInt64)
  | zero (s : Sign)
      (hu : UnpackedFloat.unpack .binary64 a.toBitVec = .zero s)
      (hd : IEEE754.decode IEEE754.binary64 a.toNat = .finite (signNeg s) 0 (-1074))
      (ha : a = (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64)
  | subnormal (s : Sign) (m : Nat) (hm : 0 < m) (hlt : m < 2 ^ 52)
      (hu : UnpackedFloat.unpack .binary64 a.toBitVec = .finite s m (-1074) hm)
      (hd : IEEE754.decode IEEE754.binary64 a.toNat = .finite (signNeg s) m (-1074))
      (ha : a = (IEEE754.pack IEEE754.binary64 (signNeg s) 0 m).toUInt64)
  | normal (s : Sign) (m : Nat) (e : Int) (hm : 0 < m) (hlo : 2 ^ 52 ≤ m) (hhi : m < 2 ^ 53)
      (he_lo : -1074 ≤ e) (he_hi : e ≤ 971)
      (hu : UnpackedFloat.unpack .binary64 a.toBitVec = .finite s m e hm)
      (hd : IEEE754.decode IEEE754.binary64 a.toNat = .finite (signNeg s) m e)
      (ha : a = (IEEE754.pack IEEE754.binary64 (signNeg s) (e + 1075).toNat (m - 2 ^ 52)).toUInt64)

private theorem decode64 (a : UInt64) : Decoded64 a := by
  have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  set signBit := a.toNat / 2 ^ 63 % 2
  set expNat := a.toNat / 2 ^ 52 % 2048
  set fracNat := a.toNat % 2 ^ 52
  have hsign_lt : signBit < 2 := Nat.mod_lt _ (by decide)
  have hexp_lt : expNat < 2048 := Nat.mod_lt _ (by decide)
  have hfrac_lt : fracNat < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have ha_decomp : a.toNat = signBit * 2 ^ 63 + expNat * 2 ^ 52 + fracNat := by
    have h1 : a.toNat / 2 ^ 63 < 2 := by omega
    have hs : signBit = a.toNat / 2 ^ 63 := Nat.mod_eq_of_lt h1
    omega
  have hm_vec : (unpackMantissa (spec := .binary64) a.toBitVec).toNat = fracNat := by
    simp [unpackMantissa, BitVec.extractLsb'_toNat, fracNat, Format.binary64]
  have he_vec : (unpackExponent (spec := .binary64) a.toBitVec).toNat = expNat := by
    simp [unpackExponent, BitVec.extractLsb'_toNat, expNat, Format.binary64, Nat.shiftRight_eq_div_pow]
  have hs_vec : (unpackSign (spec := .binary64) a.toBitVec).toNat = signBit := by
    simp [unpackSign, BitVec.extractLsb'_toNat, signBit, Format.binary64, Nat.shiftRight_eq_div_pow]
  set s := Sign.ofBitVec (unpackSign (spec := .binary64) a.toBitVec)
  have hs_neg : signNeg s = (signBit == 1) := by
    dsimp only [s, Sign.ofBitVec]
    have h0 : (unpackSign (spec := .binary64) a.toBitVec = 0#1) ↔ signBit = 0 := by
      rw [← BitVec.toNat_inj, hs_vec]; simp
    by_cases hsb : signBit = 0
    · simp [h0.mpr hsb, signNeg, hsb]
    · have hsb1 : signBit = 1 := by omega
      simp [show ¬ (unpackSign (spec := .binary64) a.toBitVec = 0#1) from fun h => hsb (h0.mp h),
        signNeg, hsb1]
  have ha_pack : a = (IEEE754.pack IEEE754.binary64 (signNeg s) expNat fracNat).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt (pack_lt_u64 _ hexp_lt hfrac_lt)]
    unfold IEEE754.pack
    have hsb_val : IEEE754.binary64.signBit = 2 ^ 63 := rfl
    have hhb_val : IEEE754.binary64.hiddenBit = 2 ^ 52 := rfl
    rw [hsb_val, hhb_val, hs_neg]
    by_cases hsb : signBit = 1
    · rw [hsb] at ha_decomp ⊢
      have h11 : ((1 : Nat) == 1) = true := rfl
      rw [h11]; simp only [↓reduceIte]
      rw [Nat.one_mul] at ha_decomp
      exact ha_decomp
    · have hsb0 : signBit = 0 := by omega
      rw [hsb0] at ha_decomp ⊢
      have h01 : ((0 : Nat) == 1) = false := rfl
      rw [h01]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.zero_mul, Nat.zero_add] at ha_decomp
      exact ha_decomp
  have hexp_eq_max : (unpackExponent (spec := .binary64) a.toBitVec = -1#_) ↔ expNat = 2047 := by
    rw [← BitVec.toNat_inj, he_vec]; simp [Format.binary64]
  have hexp_eq_0 : (unpackExponent (spec := .binary64) a.toBitVec = 0#_) ↔ expNat = 0 := by
    rw [← BitVec.toNat_inj, he_vec]; simp [Format.binary64]
  have hfrac_eq_0 : (unpackMantissa (spec := .binary64) a.toBitVec = 0#_) ↔ fracNat = 0 := by
    rw [← BitVec.toNat_inj, hm_vec]; simp [Format.binary64]
  have hdec_eq : IEEE754.decode IEEE754.binary64 a.toNat =
      if expNat == 2047 then if fracNat == 0 then IEEE754.Number.infinity (signNeg s) else IEEE754.Number.nan
      else if expNat == 0 then IEEE754.Number.finite (signNeg s) fracNat (-1074)
      else IEEE754.Number.finite (signNeg s) (2 ^ 52 + fracNat) ((expNat : Int) - 1075) := by
    unfold IEEE754.decode
    dsimp only [IEEE754.Format.signBit, IEEE754.Format.hiddenBit,
      IEEE754.Format.exponentBits, IEEE754.Format.maxExponentField,
      IEEE754.Format.minExponent, IEEE754.Format.fractionBits,
      IEEE754.Format.bias, IEEE754.binary64]
    change (if expNat == 2047 then
        if fracNat == 0 then IEEE754.Number.infinity (signBit == 1) else IEEE754.Number.nan
      else if expNat == 0 then IEEE754.Number.finite (signBit == 1) fracNat (-1022 - 52)
      else IEEE754.Number.finite (signBit == 1) (2 ^ 52 + fracNat) ((expNat : Int) - 1023 - 52)) = _
    rw [← hs_neg]
    simp only [Int.sub_sub]
    rfl
  by_cases hexp2047 : expNat = 2047
  · by_cases hfrac0 : fracNat = 0
    · refine .infinity s ?_ ?_ ?_
      · unfold UnpackedFloat.unpack
        simp [hexp_eq_max.mpr hexp2047, hfrac_eq_0.mpr hfrac0, s]
      · simp [hdec_eq, hexp2047, hfrac0]
      · simpa [IEEE754.infinity, IEEE754.Format.maxExponentField, IEEE754.binary64,
          hexp2047, hfrac0] using ha_pack
    · refine .nan ?_ ?_ ?_
      · unfold UnpackedFloat.unpack
        simp [hexp_eq_max.mpr hexp2047,
          show ¬ (unpackMantissa (spec := .binary64) a.toBitVec = 0#_) from fun h => hfrac0 (hfrac_eq_0.mp h)]
      · simp [hdec_eq, hexp2047, hfrac0]
      · simp [IEEE754.isNaN, hdec_eq, hexp2047, hfrac0]
  · by_cases hexp0 : expNat = 0
    · by_cases hfrac0 : fracNat = 0
      · refine .zero s ?_ ?_ ?_
        · unfold UnpackedFloat.unpack
          simp only [hexp_eq_0.mpr hexp0, hfrac_eq_0.mpr hfrac0, ↓reduceIte, ↓reduceDIte]
          rfl
        · simp [hdec_eq, hexp0, hfrac0]
        · simpa [IEEE754.zero, hexp0, hfrac0] using ha_pack
      · have hm : 0 < fracNat := Nat.pos_of_ne_zero hfrac0
        refine .subnormal s fracNat hm hfrac_lt ?_ ?_ ?_
        · unfold UnpackedFloat.unpack
          have hnf0 : ¬ (unpackMantissa (spec := .binary64) a.toBitVec = 0#_) :=
            fun h => hfrac0 (hfrac_eq_0.mp h)
          simp only [↓reduceIte, hexp_eq_0.mpr hexp0, hnf0, ↓reduceDIte, hm_vec]
          rfl
        · simp [hdec_eq, hexp0]
        · simpa [hexp0] using ha_pack
    · have hm : 0 < 2 ^ 52 + fracNat := by omega
      have hlo : 2 ^ 52 ≤ 2 ^ 52 + fracNat := by omega
      have hhi : 2 ^ 52 + fracNat < 2 ^ 53 := by omega
      have he_lo : -1074 ≤ (expNat : Int) - 1075 := by omega
      have he_hi : (expNat : Int) - 1075 ≤ 971 := by omega
      refine .normal s (2 ^ 52 + fracNat) ((expNat : Int) - 1075) hm hlo hhi he_lo he_hi ?_ ?_ ?_
      · unfold UnpackedFloat.unpack
        have hnmax : ¬ (unpackExponent (spec := .binary64) a.toBitVec = -1#_) :=
          fun h => hexp2047 (hexp_eq_max.mp h)
        have hn0 : ¬ (unpackExponent (spec := .binary64) a.toBitVec = 0#_) :=
          fun h => hexp0 (hexp_eq_0.mp h)
        simp only [hnmax, hn0, ↓reduceIte, he_vec]
        have hm1 : (1#1 ++ unpackMantissa (spec := .binary64) a.toBitVec).toNat = 2 ^ 52 + fracNat := by
          rw [BitVec.toNat_append, hm_vec]
          change (1 <<< 52) ||| fracNat = 2 ^ 52 + fracNat
          rw [shiftLeft_or_eq_add hfrac_lt, Nat.one_mul]
        simp only [hm1]
        rfl
      · simp [hdec_eq, hexp2047, hexp0]
      · have hto : ((expNat : Int) - 1075 + 1075).toNat = expNat := by omega
        have hsub : 2 ^ 52 + fracNat - 2 ^ 52 = fracNat := by omega
        rw [hto, hsub]
        exact ha_pack

private theorem ofBits_toBits_eq_canonical (a : UInt64) :
    (Float.Model.ofBits a).toBits = canonicalResult a := by
  unfold Float.Model.ofBits Float.Model.pack
  dsimp only
  rcases decode64 a with ⟨hu, _, hnan⟩ | ⟨s, hu, _, ha⟩ | ⟨s, hu, _, ha⟩ |
    ⟨s, m, hm, hlt, hu, _, ha⟩ | ⟨s, m, e, hm, hlo, hhi, helo, hehi, hu, _, ha⟩
  · rw [hu, UnpackedFloat.pack, packedNaN_eq, canonicalNaN_u64, canonicalResult_of_nan hnan]
  · rw [hu, UnpackedFloat.pack, packedInfinity_eq, ← ha]
    rw [ha, canonicalResult_infinity]
  · rw [hu, UnpackedFloat.pack, packedZero_eq, ← ha]
    rw [ha, canonicalResult_zero]
  · rw [hu, UnpackedFloat.pack]
    have hlog : m.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr hlt
    have hbias : ((-1074 : Int) + Format.binary64.exponentBias +
        Format.binary64.mantissaBitsWithoutImplicit).toNat = 1 := by decide
    have hne : m.log2 + 1 ≠ Format.binary64.mantissaBits := by
      have := format_binary64_constants.2.2.2.1; omega
    have hno : ¬ (2 ^ Format.binary64.exponentBits ≤ 1 + 1) := by decide
    simp only [hbias, hno, ↓reduceIte, hne]
    rw [packComponents_eq_pack s (by decide) hlt, ← ha, ha]
    exact (canonicalResult_pack (by decide) hlt (.inl (by decide))).symm
  · rw [hu, UnpackedFloat.pack]
    have hlog : m.log2 = 52 := log2_eq_of_bounds hlo hhi
    have hbias_eq : (e + Format.binary64.exponentBias +
        Format.binary64.mantissaBitsWithoutImplicit).toNat = (e + 1075).toNat := by
      have h1 := format_binary64_constants.1
      have h2 := format_binary64_constants.2.2.2.2.1
      omega
    have hbias_lt : (e + 1075).toNat < 2047 := by omega
    have hno : ¬ (2 ^ Format.binary64.exponentBits ≤ (e + 1075).toNat + 1) := by
      have h2 := format_binary64_constants.2.1; rw [h2]; omega
    have hnorm : m.log2 + 1 = Format.binary64.mantissaBits := by
      have := format_binary64_constants.2.2.2.1; omega
    have hbv : BitVec.ofNat 52 m = BitVec.ofNat 52 (m - 2 ^ 52) := by
      apply BitVec.toNat_inj.mp
      simp only [BitVec.toNat_ofNat]
      have : m = (m - 2 ^ 52) + 2 ^ 52 := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right]
    simp only [hbias_eq, hno, ↓reduceIte, hnorm]
    change UInt64.ofBitVec (packComponents .binary64 s (BitVec.ofNat 11 (e + 1075).toNat)
      (BitVec.ofNat 52 m)) = canonicalResult a
    rw [hbv, packComponents_eq_pack s (by omega) (by omega), ← ha, ha]
    exact (canonicalResult_pack (by omega) (by omega) (.inl (by omega))).symm

private theorem unpack_ofBits (a : UInt64) :
    (Float.Model.ofBits a).unpack = UnpackedFloat.unpack .binary64 a.toBitVec := by
  unfold Float.Model.unpack
  rw [ofBits_toBits_eq_canonical]
  rcases decode64 a with ⟨hu, _, hnan⟩ | ⟨s, hu, _, ha⟩ | ⟨s, hu, _, ha⟩ |
    ⟨s, m, hm, hlt, hu, _, ha⟩ | ⟨s, m, e, hm, hlo, hhi, helo, hehi, hu, _, ha⟩
  · rw [canonicalResult_of_nan hnan, hu]
    unfold UnpackedFloat.unpack
    have h1 : unpackExponent (spec := .binary64) (0x7ff8000000000000 : UInt64).toBitVec = -1#_ := by decide
    have h2 : ¬ (unpackMantissa (spec := .binary64) (0x7ff8000000000000 : UInt64).toBitVec = 0#_) := by decide
    dsimp only
    rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ha, canonicalResult_infinity, ← ha, hu]
  · rw [ha, canonicalResult_zero, ← ha, hu]
  · rw [ha, canonicalResult_pack (by decide) hlt (.inl (by decide)), ← ha, hu]
  · rw [ha, canonicalResult_pack (by omega) (by omega) (.inl (by omega)), ← ha, hu]

private theorem pack_postRound_eq_packRounded (s : Sign) (rounded : Nat) (quantum : Int)
    (hmin : -1074 ≤ quantum)
    (hhi : rounded ≤ 2 ^ 53)
    (hnorm : quantum > -1074 → 2 ^ 52 ≤ rounded) :
    let (finalEM, finalE) := shiftToTargetExponent .binary64 rounded quantum .exact
    (Float.Model.pack (if h : finalEM.mantissa = 0 then .zero s
      else .finite s finalEM.mantissa finalE (Nat.pos_of_ne_zero h))).toBits =
      (IEEE754.packRounded IEEE754.binary64 (signNeg s) rounded quantum).toUInt64 := by
  dsimp only [shiftToTargetExponent, shiftToExponent, Float.Model.pack]
  have hshift_m : ∀ k, ((ExtendedMantissa.ofMantissaAndAccuracy rounded .exact) >>> k).mantissa =
      rounded / 2 ^ k := fun k => shiftRight_mantissa _ k
  by_cases h0 : rounded = 0
  · subst h0
    have hfm : ((ExtendedMantissa.ofMantissaAndAccuracy 0 .exact) >>>
        (Format.binary64.targetExponent (totalExponent 0 quantum) - quantum).toNat).mantissa = 0 := by
      rw [hshift_m]; simp
    simp only [hfm, ↓reduceDIte, UnpackedFloat.pack, packedZero_eq]
    unfold IEEE754.packRounded IEEE754.zero
    have hlt : (0 : Nat) < IEEE754.binary64.hiddenBit := by decide
    simp [hlt]
  · by_cases hsub : rounded < 2 ^ 52
    · have hq : quantum = -1074 := by
        by_contra hne
        have := hnorm (by omega); omega
      subst hq
      have hlog : rounded.log2 < 52 := (Nat.log2_lt h0).mpr hsub
      have htgt : Format.binary64.targetExponent (totalExponent rounded (-1074)) = -1074 := by
        unfold Format.targetExponent totalExponent
        have h1 := format_binary64_constants.2.2.2.1
        have h2 := format_binary64_constants.2.2.2.2.2
        omega
      have hsh : (Format.binary64.targetExponent (totalExponent rounded (-1074)) - (-1074)).toNat = 0 := by
        rw [htgt]; decide
      have hfm0 : ((ExtendedMantissa.ofMantissaAndAccuracy rounded .exact) >>> 0).mantissa = rounded := rfl
      rw [hsh, hfm0, dite_eq_right h0]
      simp only [Int.ofNat_zero, Int.add_zero, UnpackedFloat.pack]
      have hbias : ((-1074 : Int) + Format.binary64.exponentBias +
          Format.binary64.mantissaBitsWithoutImplicit).toNat = 1 := by decide
      have hno : ¬ (2 ^ Format.binary64.exponentBits ≤ 1 + 1) := by decide
      have hne : rounded.log2 + 1 ≠ Format.binary64.mantissaBits := by
        have := format_binary64_constants.2.2.2.1; omega
      rw [hbias, ite_eq_right hno, ite_eq_right hne]
      rw [packComponents_eq_pack s (by decide) hsub]
      unfold IEEE754.packRounded
      have hsub' : rounded < IEEE754.binary64.hiddenBit := hsub
      rw [ite_eq_left hsub']
    · by_cases hlt53 : rounded < 2 ^ 53
      · have hlog : rounded.log2 = 52 := log2_eq_of_bounds (Nat.le_of_not_lt hsub) hlt53
        have htgt : Format.binary64.targetExponent (totalExponent rounded quantum) = quantum := by
          unfold Format.targetExponent totalExponent
          have h1 := format_binary64_constants.2.2.2.1
          have h2 := format_binary64_constants.2.2.2.2.2
          omega
        have hsh : (Format.binary64.targetExponent (totalExponent rounded quantum) - quantum).toNat = 0 := by
          rw [htgt]; omega
        have hfm0 : ((ExtendedMantissa.ofMantissaAndAccuracy rounded .exact) >>> 0).mantissa = rounded := rfl
        rw [hsh, hfm0, dite_eq_right h0]
        simp only [Int.ofNat_zero, Int.add_zero, UnpackedFloat.pack]
        have hbias_eq : (quantum + Format.binary64.exponentBias +
            Format.binary64.mantissaBitsWithoutImplicit).toNat = (quantum + 1075).toNat := by
          have h1 := format_binary64_constants.1
          have h2 := format_binary64_constants.2.2.2.2.1
          omega
        have hnorm_bit : rounded.log2 + 1 = Format.binary64.mantissaBits := by
          have := format_binary64_constants.2.2.2.1; omega
        unfold IEEE754.packRounded
        have hncarry : ¬ (rounded ≥ 2 * IEEE754.binary64.hiddenBit) := by
          change ¬ (rounded ≥ 2 * 2 ^ 52); omega
        have hnsub : ¬ (rounded < IEEE754.binary64.hiddenBit) := by
          change ¬ (rounded < 2 ^ 52); omega
        dsimp only
        rw [ite_eq_right hnsub, ite_eq_right hncarry, ite_eq_right hncarry, Int.add_zero]
        by_cases hovf : quantum > 971
        · have hovf1 : 2 ^ Format.binary64.exponentBits ≤ (quantum + 1075).toNat + 1 := by
            have h2 := format_binary64_constants.2.1; rw [h2]; omega
          have hovf2 : quantum + IEEE754.binary64.fractionBits > IEEE754.binary64.maxExponent := by
            change quantum + 52 > 1023; omega
          rw [hbias_eq, ite_eq_left hovf1, ite_eq_left hovf2, packedInfinity_eq]
        · have hno1 : ¬ (2 ^ Format.binary64.exponentBits ≤ (quantum + 1075).toNat + 1) := by
            have h2 := format_binary64_constants.2.1; rw [h2]; omega
          have hno2 : ¬ (quantum + IEEE754.binary64.fractionBits > IEEE754.binary64.maxExponent) := by
            change ¬ (quantum + 52 > 1023); omega
          rw [hbias_eq, ite_eq_right hno1, ite_eq_left hnorm_bit, ite_eq_right hno2]
          have hbv : BitVec.ofNat 52 rounded = BitVec.ofNat 52 (rounded - 2 ^ 52) := by
            apply BitVec.toNat_inj.mp
            simp only [BitVec.toNat_ofNat]
            have : rounded = (rounded - 2 ^ 52) + 2 ^ 52 := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_right]
          have hexp_eq : (quantum + IEEE754.binary64.fractionBits + IEEE754.binary64.bias).toNat =
              (quantum + 1075).toNat := by
            change (quantum + 52 + 1023).toNat = _; omega
          rw [hexp_eq]
          have hhid : IEEE754.binary64.hiddenBit = 2 ^ 52 := binary64_constants.2.2.2.2.1
          rw [hhid]
          change UInt64.ofBitVec (packComponents .binary64 s (BitVec.ofNat 11 (quantum + 1075).toNat)
            (BitVec.ofNat 52 rounded)) =
            (IEEE754.pack IEEE754.binary64 (signNeg s) (quantum + 1075).toNat (rounded - 2 ^ 52)).toUInt64
          rw [hbv]
          exact packComponents_eq_pack s (by omega) (by omega)
      · -- Carry case: `rounded = 2 ^ 53`
        have hreq : rounded = 2 ^ 53 := by omega
        subst hreq
        have hlog53 : (2 ^ 53 : Nat).log2 = 53 := by decide
        have htgt : Format.binary64.targetExponent (totalExponent (2 ^ 53) quantum) = quantum + 1 := by
          unfold Format.targetExponent totalExponent
          have h1 := format_binary64_constants.2.2.2.1
          have h2 := format_binary64_constants.2.2.2.2.2
          rw [hlog53]; omega
        have hsh : (Format.binary64.targetExponent (totalExponent (2 ^ 53) quantum) - quantum).toNat = 1 := by
          rw [htgt]; omega
        have hfm1 : ((ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 53) .exact) >>> 1).mantissa = 2 ^ 52 := by
          rw [hshift_m]; decide
        have hne52 : (2 ^ 52 : Nat) ≠ 0 := by decide
        rw [hsh, hfm1, dite_eq_right hne52]
        simp only [Int.ofNat_one, UnpackedFloat.pack]
        have hbias_eq : (quantum + 1 + Format.binary64.exponentBias +
            Format.binary64.mantissaBitsWithoutImplicit).toNat = (quantum + 1076).toNat := by
          have h1 := format_binary64_constants.1
          have h2 := format_binary64_constants.2.2.2.2.1
          omega
        have hnorm_bit : (2 ^ 52 : Nat).log2 + 1 = Format.binary64.mantissaBits := by decide
        unfold IEEE754.packRounded
        have hcarry : (2 ^ 53 : Nat) ≥ 2 * IEEE754.binary64.hiddenBit := by decide
        have hnsub : ¬ ((2 ^ 53 : Nat) < IEEE754.binary64.hiddenBit) := by decide
        dsimp only
        rw [ite_eq_right hnsub, ite_eq_left hcarry, ite_eq_left hcarry]
        by_cases hovf : quantum > 970
        · have hovf1 : 2 ^ Format.binary64.exponentBits ≤ (quantum + 1076).toNat + 1 := by
            have h2 := format_binary64_constants.2.1; rw [h2]; omega
          have hovf2 : quantum + IEEE754.binary64.fractionBits + 1 > IEEE754.binary64.maxExponent := by
            change quantum + 52 + 1 > 1023; omega
          rw [hbias_eq, ite_eq_left hovf1, ite_eq_left hovf2, packedInfinity_eq]
        · have hno1 : ¬ (2 ^ Format.binary64.exponentBits ≤ (quantum + 1076).toNat + 1) := by
            have h2 := format_binary64_constants.2.1; rw [h2]; omega
          have hno2 : ¬ (quantum + IEEE754.binary64.fractionBits + 1 > IEEE754.binary64.maxExponent) := by
            change ¬ (quantum + 52 + 1 > 1023); omega
          rw [hbias_eq, ite_eq_right hno1, ite_eq_left hnorm_bit, ite_eq_right hno2]
          have hbv : BitVec.ofNat 52 (2 ^ 52) = BitVec.ofNat 52 0 := by decide
          have hdiv : (2 ^ 53 : Nat) / 2 - IEEE754.binary64.hiddenBit = 0 := by decide
          have hexp_eq : (quantum + IEEE754.binary64.fractionBits + 1 + IEEE754.binary64.bias).toNat =
              (quantum + 1076).toNat := by
            change (quantum + 52 + 1 + 1023).toNat = _; omega
          rw [hdiv, hexp_eq]
          change UInt64.ofBitVec (packComponents .binary64 s (BitVec.ofNat 11 (quantum + 1076).toNat)
            (BitVec.ofNat 52 (2 ^ 52))) = _
          rw [hbv]
          exact packComponents_eq_pack s (by omega) (by decide)

/-! ## 4. Unified Exact-Ratio Rounding Theorem -/

private theorem log2_one_eq : (1 : Nat).log2 = 0 := by decide

/-- Master rounding agreement: whenever `(q, e₀)` with remainder `r < den` represents
the exact positive ratio `(num / den) * 2 ^ e` at an exponent `e₀` no larger than the
binary64 target quantum `max (L - 52) (-1074)`, Lean's `roundWithAccuracy` followed
by `pack` produces the exact same 64-bit word as Talos's `IEEE754.encodeRatio`. -/
private theorem pack_roundWithAccuracy_eq_encodeRatio
    (s : Sign) {num den q r : Nat} {e e₀ : Int}
    (hnum : 0 < num) (hden : 0 < den)
    (he₀ : e₀ ≤ e) (hr : r < den)
    (hval : q * den + r = num * 2 ^ (e - e₀).toNat)
    (hInit : e₀ ≤ max (ratioLeadingExp num den e - 52) (-1074)) :
    (Float.Model.pack (roundWithAccuracy .binary64 s q e₀ (accuracyOfFraction r den))).toBits =
      (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) num den e).toUInt64 := by
  set L := ratioLeadingExp num den e
  set quantum := max (L - 52) (-1074)
  have hq_min : -1074 ≤ quantum := le_max_right _ _
  -- Step 1: Prove Lean's first targetExponent equals `quantum`.
  have htgt : Format.binary64.targetExponent (totalExponent q e₀) = quantum := by
    by_cases hq0 : q = 0
    · have hlt_num : num * 2 ^ (e - e₀).toNat < den := by
        rw [← hval, hq0, Nat.zero_mul, Nat.zero_add]; exact hr
      have hLe₀ : L < e₀ := by
        by_contra hge
        have hbound := (scaleRatio_bounds_at hnum hden e e₀).1 (by omega)
        have hge0 : e - e₀ ≥ 0 := by omega
        have hsc : IEEE754.scaleRatio num den (e - e₀) = (num * 2 ^ (e - e₀).toNat, den) := by
          unfold IEEE754.scaleRatio; rw [ite_eq_left hge0]
        rw [hsc] at hbound
        dsimp only at hbound
        have hLdef : ratioLeadingExp num den e = L := rfl
        rw [hLdef] at hbound
        have h1 : 1 * den ≤ 2 ^ (L - e₀).toNat * den :=
          Nat.mul_le_mul_right den (Nat.one_le_two_pow)
        omega
      have hq_neg : quantum = -1074 := by
        have hqdef : quantum = max (L - 52) (-1074) := rfl
        omega
      have he₀_le : e₀ ≤ -1074 := by omega
      rw [hq_neg, hq0]
      unfold Format.targetExponent totalExponent
      have h1 := format_binary64_constants.2.2.2.1
      have h2 := format_binary64_constants.2.2.2.2.2
      simp only [Nat.log2_zero]
      omega
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
      have hge_num : den ≤ num * 2 ^ (e - e₀).toNat := by
        have : 1 * den ≤ q * den := Nat.mul_le_mul_right den hqpos
        omega
      have he₀L : e₀ ≤ L := by
        by_contra hlt
        have hbound := (scaleRatio_bounds_at hnum hden e e₀).2 (by omega)
        have hge0 : e - e₀ ≥ 0 := by omega
        have hsc : IEEE754.scaleRatio num den (e - e₀) = (num * 2 ^ (e - e₀).toNat, den) := by
          unfold IEEE754.scaleRatio; rw [ite_eq_left hge0]
        rw [hsc] at hbound
        omega
      have hbound := (scaleRatio_bounds_at hnum hden e e₀).1 he₀L
      have hge0 : e - e₀ ≥ 0 := by omega
      have hsc : IEEE754.scaleRatio num den (e - e₀) = (num * 2 ^ (e - e₀).toNat, den) := by
        unfold IEEE754.scaleRatio; rw [ite_eq_left hge0]
      rw [hsc] at hbound
      dsimp only at hbound
      have hLdef : ratioLeadingExp num den e = L := rfl
      rw [hLdef] at hbound
      have hq_lo : 2 ^ (L - e₀).toNat ≤ q := by
        by_contra hlt
        have : (q + 1) * den ≤ 2 ^ (L - e₀).toNat * den :=
          Nat.mul_le_mul_right den (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have hq_hi : q < 2 ^ ((L - e₀).toNat + 1) := by
        by_contra hge
        have : 2 ^ ((L - e₀).toNat + 1) * den ≤ q * den :=
          Nat.mul_le_mul_right den (Nat.le_of_not_lt hge)
        omega
      have hlog : q.log2 = (L - e₀).toNat := log2_eq_of_bounds hq_lo hq_hi
      unfold Format.targetExponent totalExponent
      have h1 := format_binary64_constants.2.2.2.1
      have h2 := format_binary64_constants.2.2.2.2.2
      rw [hlog]
      change max (((L - e₀).toNat : Int) + 1 + e₀ - 53) (-1074) = max (L - 52) (-1074)
      have hto : ((L - e₀).toNat : Int) = L - e₀ := Int.toNat_of_nonneg (by omega)
      rw [hto]; omega
  -- Step 2: Evaluate the first shift and rounded mantissa.
  set k := (quantum - e₀).toNat
  have he1 : e₀ + (k : Int) = quantum := by
    have : (k : Int) = quantum - e₀ := Int.toNat_of_nonneg (by omega)
    omega
  set nq := (IEEE754.scaleRatio num den (e - quantum)).1
  set dq := (IEEE754.scaleRatio num den (e - quantum)).2
  have hround_eq :
      ((ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction r den)) >>> k).roundedMantissa =
        IEEE754.roundRatio nq dq := by
    rw [roundedMantissa_shiftRight_ofMantissaAndAccuracy k hden hr, hval,
      Nat.mul_comm (2 ^ k) den]
    exact roundRatio_scale_cancel he₀ hInit
  -- Step 3: Establish bounds on `IEEE754.roundRatio nq dq`.
  have hdq_pos : 0 < dq := by
    dsimp only [dq, IEEE754.scaleRatio]
    split
    · exact hden
    · exact Nat.mul_pos hden (Nat.two_pow_pos _)
  have hrr_hi : IEEE754.roundRatio nq dq ≤ 2 ^ 53 := by
    by_cases hqL : quantum ≤ L
    · have hb := (scaleRatio_bounds_at hnum hden e quantum).1 hqL
      have hdiff : (L - quantum).toNat ≤ 52 := by omega
      have hpow : 2 ^ ((L - quantum).toNat + 1) ≤ 2 ^ 53 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : nq < 2 ^ 53 * dq :=
        Nat.lt_of_lt_of_le hb.2 (Nat.mul_le_mul_right dq hpow)
      have hdiv : nq / dq < 2 ^ 53 := (Nat.div_lt_iff_lt_mul hdq_pos).mpr hlt
      unfold IEEE754.roundRatio; dsimp only
      split <;> omega
    · have hb := (scaleRatio_bounds_at hnum hden e quantum).2 (by omega)
      have hdiv : nq / dq = 0 := Nat.div_eq_of_lt hb.2.2
      unfold IEEE754.roundRatio; dsimp only
      rw [hdiv]; split <;> omega
  have hrr_norm : quantum > -1074 → 2 ^ 52 ≤ IEEE754.roundRatio nq dq := by
    intro hgt
    have hq_eq : quantum = L - 52 := by omega
    have hqL : quantum ≤ L := by omega
    have hb := (scaleRatio_bounds_at hnum hden e quantum).1 hqL
    have hdiff : (L - quantum).toNat = 52 := by omega
    rw [hdiff] at hb
    have hdiv : 2 ^ 52 ≤ nq / dq := (Nat.le_div_iff_mul_le hdq_pos).mpr hb.1
    unfold IEEE754.roundRatio; dsimp only
    split <;> omega
  -- Step 4: Rewrite Lean's `roundWithAccuracy` using `pack_postRound_eq_packRounded`.
  have hlean :
      (Float.Model.pack (roundWithAccuracy .binary64 s q e₀ (accuracyOfFraction r den))).toBits =
        (IEEE754.packRounded IEEE754.binary64 (signNeg s) (IEEE754.roundRatio nq dq) quantum).toUInt64 := by
    unfold roundWithAccuracy
    dsimp only [shiftToTargetExponent, shiftToExponent]
    rw [htgt]
    change (Float.Model.pack
      (let p := shiftToTargetExponent .binary64
        (((ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction r den)) >>> k).roundedMantissa)
        (e₀ + (k : Int)) .exact
      if h : p.1.mantissa = 0 then .zero s
      else .finite s p.1.mantissa p.2 (Nat.pos_of_ne_zero h))).toBits = _
    rw [hround_eq, he1]
    exact pack_postRound_eq_packRounded s (IEEE754.roundRatio nq dq) quantum hq_min hrr_hi hrr_norm
  rw [hlean]
  -- Step 5: Match Talos's `IEEE754.encodeRatio` branches (overflow / deep underflow / in-range).
  unfold IEEE754.encodeRatio
  have hnum_ne : (num == 0) = false := beq_false_of_ne (Nat.ne_of_gt hnum)
  simp only [hnum_ne, Bool.false_eq_true, ↓reduceIte]
  change (IEEE754.packRounded IEEE754.binary64 (signNeg s) (IEEE754.roundRatio nq dq) quantum).toUInt64 =
    (if L > IEEE754.binary64.maxExponent then IEEE754.infinity IEEE754.binary64 (signNeg s)
     else if L < IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1 then
       IEEE754.zero IEEE754.binary64 (signNeg s)
     else IEEE754.packRounded IEEE754.binary64 (signNeg s) (IEEE754.roundRatio nq dq) quantum).toUInt64
  by_cases hovf : L > IEEE754.binary64.maxExponent
  · simp only [hovf, ↓reduceIte]
    have hLgt : L > 1023 := hovf
    have hq_eq : quantum = L - 52 := by omega
    have hrr_ge : 2 ^ 52 ≤ IEEE754.roundRatio nq dq := hrr_norm (by omega)
    unfold IEEE754.packRounded
    have hnsub : ¬ (IEEE754.roundRatio nq dq < IEEE754.binary64.hiddenBit) := by
      change ¬ (_ < 2 ^ 52); omega
    have hlead : quantum + IEEE754.binary64.fractionBits +
        (if IEEE754.roundRatio nq dq ≥ 2 * IEEE754.binary64.hiddenBit then 1 else 0) >
        IEEE754.binary64.maxExponent := by
      change quantum + 52 + (if _ then 1 else 0) > 1023
      split <;> omega
    simp [hnsub, hlead]
  · simp only [hovf, ↓reduceIte]
    by_cases hund : L < IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1
    · simp only [hund, ↓reduceIte]
      have hLlt : L + 2 ≤ -1074 := by
        change L < -1022 - 52 - 1 at hund; omega
      have hq_eq : quantum = -1074 := by omega
      have hb := (scaleRatio_bounds_at hnum hden e quantum).2 (by omega)
      have h2lt : 2 * nq < dq := hb.2.1 (by omega)
      have hrr0 : IEEE754.roundRatio nq dq = 0 := by
        unfold IEEE754.roundRatio
        have hdiv : nq / dq = 0 := Nat.div_eq_of_lt hb.2.2
        have hmod : nq % dq = nq := Nat.mod_eq_of_lt hb.2.2
        have h1 : ¬ (2 * nq > dq) := by omega
        simp [hdiv, hmod, h1]
      rw [hrr0]
      unfold IEEE754.packRounded IEEE754.zero
      have hlt : (0 : Nat) < IEEE754.binary64.hiddenBit := by decide
      simp [hlt]
    · simp only [hund, ↓reduceIte]

private theorem ratioLeadingExp_one {m : Nat} (hm : 0 < m) (e : Int) :
    ratioLeadingExp m 1 e = (m.log2 : Int) + e := by
  unfold ratioLeadingExp
  rw [log2_one_eq]
  simp only [Int.ofNat_zero, Int.sub_zero]
  rw [show e - ((m.log2 : Int) + e) = -(m.log2 : Int) by omega]
  rw [IEEE754.scaleRatio]
  by_cases h0 : m.log2 = 0
  · have hge : -(m.log2 : Int) ≥ 0 := by omega
    have hto : (-(m.log2 : Int)).toNat = 0 := by omega
    have hlt : ¬ (m < 1) := by omega
    simp only [hge, ↓reduceIte, hto, Nat.pow_zero, Nat.mul_one, hlt]
  · have hneg : ¬ (-(m.log2 : Int) ≥ 0) := by omega
    have hto : (-(-(m.log2 : Int))).toNat = m.log2 := by omega
    have hlt : ¬ (m < 2 ^ m.log2) := Nat.not_lt.mpr (pow2_log2_le hm)
    simp only [hneg, ↓reduceIte, hto, Nat.one_mul, hlt]

private theorem pack_round_eq_encodeRatio (s : Sign) {m : Nat} (hm : 0 < m) (e : Int) :
    (Float.Model.pack (UnpackedFloat.round .binary64 s m e)).toBits =
      (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) m 1 e).toUInt64 := by
  have hL : ratioLeadingExp m 1 e = (m.log2 : Int) + e := ratioLeadingExp_one hm e
  unfold UnpackedFloat.round decreaseExponent
  set tgt := Format.binary64.targetExponent (totalExponent m e)
  have htgt : tgt = max (ratioLeadingExp m 1 e - 52) (-1074) := by
    rw [hL]; unfold tgt Format.targetExponent totalExponent
    have h1 := format_binary64_constants.2.2.2.1
    have h2 := format_binary64_constants.2.2.2.2.2
    omega
  set sh := (e - tgt).toNat
  have he₀_le_e : e - (sh : Int) ≤ e := by omega
  have he₀_le_tgt : e - (sh : Int) ≤ max (ratioLeadingExp m 1 e - 52) (-1074) := by
    rw [← htgt]; omega
  have hval : (m <<< sh) * 1 + 0 = m * 2 ^ (e - (e - (sh : Int))).toNat := by
    rw [Nat.mul_one, Nat.add_zero, Nat.shiftLeft_eq]
    have : (e - (e - (sh : Int))).toNat = sh := by omega
    rw [this]
  have hacc : (Accuracy.exact : Accuracy) = accuracyOfFraction 0 1 := rfl
  rw [hacc]
  exact pack_roundWithAccuracy_eq_encodeRatio s hm (by decide) he₀_le_e (by decide) hval he₀_le_tgt

private theorem pack_normalize_eq_encodeRatio (v : Int) (e : Int) (zeroSign : Sign) :
    (Float.Model.pack (UnpackedFloat.normalize .binary64 v e zeroSign)).toBits =
      (IEEE754.encodeRatio IEEE754.binary64
        (if v == 0 then signNeg zeroSign else v < 0) v.natAbs 1 e).toUInt64 := by
  unfold UnpackedFloat.normalize
  by_cases hlt : v < 0
  · have hcmp : compare v 0 = .lt := by simp [compare, compareOfLessAndEq, hlt]
    have hne : (v == 0) = false := beq_false_of_ne (by omega)
    have hpos : 0 < (-v).toNat := by omega
    have habs : v.natAbs = (-v).toNat := by omega
    simp only [hcmp, hne, Bool.false_eq_true, ↓reduceIte, hlt, decide_true, habs]
    exact pack_round_eq_encodeRatio .negative hpos e
  · by_cases h0 : v = 0
    · subst h0
      simp [compare, compareOfLessAndEq, Float.Model.pack, UnpackedFloat.pack,
        packedZero_eq, IEEE754.encodeRatio]
    · have hgt : 0 < v := by omega
      have hcmp : compare v 0 = .gt := by
        simp [compare, compareOfLessAndEq, show ¬ (v < 0) by omega, h0]
      have hne : (v == 0) = false := beq_false_of_ne h0
      have hpos : 0 < v.toNat := by omega
      have habs : v.natAbs = v.toNat := by omega
      simp only [hcmp, hne, Bool.false_eq_true, ↓reduceIte, hlt, decide_false, habs]
      exact pack_round_eq_encodeRatio .positive hpos e

/-- Re-encoding an already decoded finite binary64 value recovers the exact bit pattern. -/
private theorem encodeRatio_eq_of_decoded_finite {a : UInt64} {s : Sign} {m : Nat} {e : Int}
    (hm : 0 < m)
    (hu : UnpackedFloat.unpack .binary64 a.toBitVec = .finite s m e hm)
    (he_lo : -1074 ≤ e) (he_hi : e ≤ 971)
    (hm_hi : m < 2 ^ 53) (hm_sub : e > -1074 → 2 ^ 52 ≤ m) :
    (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) m 1 e).toUInt64 = a := by
  rw [← pack_round_eq_encodeRatio s hm e]
  have htgt : Format.binary64.targetExponent (totalExponent m e) = e := by
    unfold Format.targetExponent totalExponent
    have h1 := format_binary64_constants.2.2.2.1
    have h2 := format_binary64_constants.2.2.2.2.2
    by_cases he : e = -1074
    · subst he
      have hlog : m.log2 ≤ 52 := by
        have := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr hm_hi; omega
      omega
    · have hlog : m.log2 = 52 := log2_eq_of_bounds (hm_sub (by omega)) hm_hi
      omega
  have hround : UnpackedFloat.round .binary64 s m e = .finite s m e hm := by
    unfold UnpackedFloat.round decreaseExponent roundWithAccuracy shiftToTargetExponent shiftToExponent
    dsimp only
    have hrm0 : ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> 0).roundedMantissa = m := rfl
    have hm0 : ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> 0).mantissa = m := rfl
    rw [htgt]
    simp only [Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero, Int.ofNat_zero, Int.sub_zero,
      hrm0, htgt, Int.add_zero, hm0]
    exact dite_eq_right (Nat.ne_of_gt hm)
  rw [hround, ← hu]
  have hcan := ofBits_toBits_eq_canonical a
  unfold Float.Model.ofBits at hcan
  rw [hcan]
  apply canonicalResult_of_not_nan
  rcases decode64 a with ⟨h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ |
    ⟨_, _, _, _, h1, hd, _⟩ | ⟨_, _, _, _, _, _, _, _, h1, hd, _⟩
  · rw [hu] at h1; cases h1
  · rw [hu] at h1; cases h1
  · rw [hu] at h1; cases h1
  · simp [IEEE754.isNaN, hd]
  · simp [IEEE754.isNaN, hd]

/-- Shifting a positive integer left by `k` and subtracting `k` from the exponent leaves
`IEEE754.encodeRatio` unchanged. -/
private theorem encodeRatio_scale_pow2 (neg : Bool) {m : Nat} (hm : 0 < m) (e : Int) (k : Nat) :
    (IEEE754.encodeRatio IEEE754.binary64 neg (m * 2 ^ k) 1 (e - (k : Int))).toUInt64 =
      (IEEE754.encodeRatio IEEE754.binary64 neg m 1 e).toUInt64 := by
  have hm' : 0 < m * 2 ^ k := Nat.mul_pos hm (Nat.two_pow_pos k)
  congr 1
  unfold IEEE754.encodeRatio
  have h1 : (m * 2 ^ k == 0) = false := beq_false_of_ne (Nat.ne_of_gt hm')
  have h2 : (m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hm)
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  have hL1 : ratioLeadingExp (m * 2 ^ k) 1 (e - (k : Int)) = (m.log2 : Int) + e := by
    rw [ratioLeadingExp_one hm', log2_mul_pow2 hm k]; omega
  have hL2 : ratioLeadingExp m 1 e = (m.log2 : Int) + e := ratioLeadingExp_one hm e
  set L := (m.log2 : Int) + e
  set q := max (L - IEEE754.binary64.fractionBits)
      (IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits)
  change (if ratioLeadingExp (m * 2 ^ k) 1 (e - (k : Int)) > IEEE754.binary64.maxExponent then
      IEEE754.infinity IEEE754.binary64 neg
    else if ratioLeadingExp (m * 2 ^ k) 1 (e - (k : Int)) <
        IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1 then
      IEEE754.zero IEEE754.binary64 neg
    else
      let q1 := max (ratioLeadingExp (m * 2 ^ k) 1 (e - (k : Int)) - IEEE754.binary64.fractionBits)
        (IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits)
      let p1 := IEEE754.scaleRatio (m * 2 ^ k) 1 (e - (k : Int) - q1)
      IEEE754.packRounded IEEE754.binary64 neg (IEEE754.roundRatio p1.1 p1.2) q1) =
    (if ratioLeadingExp m 1 e > IEEE754.binary64.maxExponent then
      IEEE754.infinity IEEE754.binary64 neg
    else if ratioLeadingExp m 1 e <
        IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1 then
      IEEE754.zero IEEE754.binary64 neg
    else
      let q2 := max (ratioLeadingExp m 1 e - IEEE754.binary64.fractionBits)
        (IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits)
      let p2 := IEEE754.scaleRatio m 1 (e - q2)
      IEEE754.packRounded IEEE754.binary64 neg (IEEE754.roundRatio p2.1 p2.2) q2)
  rw [hL1, hL2]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · congr 1
      change IEEE754.roundRatio (IEEE754.scaleRatio (m * 2 ^ k) 1 (e - (k : Int) - q)).1
          (IEEE754.scaleRatio (m * 2 ^ k) 1 (e - (k : Int) - q)).2 =
        IEEE754.roundRatio (IEEE754.scaleRatio m 1 (e - q)).1
          (IEEE754.scaleRatio m 1 (e - q)).2
      unfold IEEE754.scaleRatio
      by_cases hge1 : e - (k : Int) - q ≥ 0
      · have hge2 : e - q ≥ 0 := by omega
        simp only [hge1, hge2, ↓reduceIte]
        have hs : (e - q).toNat = k + (e - (k : Int) - q).toNat := by omega
        rw [hs, Nat.pow_add, Nat.mul_assoc]
      · by_cases hge2 : e - q ≥ 0
        · simp only [hge1, hge2, ↓reduceIte]
          set a := (e - q).toNat
          set b := (-(e - (k : Int) - q)).toNat
          have hs : k = a + b := by omega
          rw [hs, Nat.pow_add, ← Nat.mul_assoc, Nat.one_mul]
          have := roundRatio_mul_right (n := m * 2 ^ a) (d := 1) (c := 2 ^ b) (Nat.two_pow_pos b)
          simpa using this
        · simp only [hge1, hge2, ↓reduceIte]
          have hs : (-(e - (k : Int) - q)).toNat = (-(e - q)).toNat + k := by omega
          rw [hs, Nat.pow_add, Nat.one_mul, Nat.one_mul]
          exact roundRatio_mul_right (Nat.two_pow_pos k)

private theorem canonicalResult_encodeRatio (neg : Bool) (num den : Nat) (e : Int)
    (hden : 0 < den) :
    canonicalResult (IEEE754.encodeRatio IEEE754.binary64 neg num den e).toUInt64 =
      (IEEE754.encodeRatio IEEE754.binary64 neg num den e).toUInt64 := by
  by_cases h0 : num = 0
  · subst h0
    simp [IEEE754.encodeRatio, canonicalResult_zero]
  · have hpos : 0 < num := Nat.pos_of_ne_zero h0
    unfold IEEE754.encodeRatio
    have hne : (num == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    set L := ratioLeadingExp num den e
    set q := max (L - 52) (-1074)
    set nq := (IEEE754.scaleRatio num den (e - q)).1
    set dq := (IEEE754.scaleRatio num den (e - q)).2
    change canonicalResult
      (if L > IEEE754.binary64.maxExponent then IEEE754.infinity IEEE754.binary64 neg
       else if L < IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1 then
         IEEE754.zero IEEE754.binary64 neg
       else IEEE754.packRounded IEEE754.binary64 neg (IEEE754.roundRatio nq dq) q).toUInt64 =
      (if L > IEEE754.binary64.maxExponent then IEEE754.infinity IEEE754.binary64 neg
       else if L < IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1 then
         IEEE754.zero IEEE754.binary64 neg
       else IEEE754.packRounded IEEE754.binary64 neg (IEEE754.roundRatio nq dq) q).toUInt64
    by_cases hovf : L > IEEE754.binary64.maxExponent
    · simp only [hovf, ↓reduceIte]; exact canonicalResult_infinity neg
    · simp only [hovf, ↓reduceIte]
      by_cases hund : L < IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1
      · simp only [hund, ↓reduceIte]; exact canonicalResult_zero neg
      · simp only [hund, ↓reduceIte]
        have hdq : 0 < dq := by
          dsimp only [dq, IEEE754.scaleRatio]
          split
          · exact hden
          · exact Nat.mul_pos hden (Nat.two_pow_pos _)
        have hhi : IEEE754.roundRatio nq dq ≤ 2 ^ 53 := by
          by_cases hqL : q ≤ L
          · have hb := (scaleRatio_bounds_at hpos hden e q).1 hqL
            have hdiff : (L - q).toNat ≤ 52 := by omega
            have hpow : 2 ^ ((L - q).toNat + 1) ≤ 2 ^ 53 :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hlt : nq < 2 ^ 53 * dq :=
              Nat.lt_of_lt_of_le hb.2 (Nat.mul_le_mul_right dq hpow)
            have hdiv : nq / dq < 2 ^ 53 := (Nat.div_lt_iff_lt_mul hdq).mpr hlt
            unfold IEEE754.roundRatio; dsimp only; split <;> omega
          · have hb := (scaleRatio_bounds_at hpos hden e q).2 (by omega)
            have hdiv : nq / dq = 0 := Nat.div_eq_of_lt hb.2.2
            unfold IEEE754.roundRatio; dsimp only; rw [hdiv]; split <;> omega
        exact canonicalResult_packRounded neg (IEEE754.roundRatio nq dq) q hhi (le_max_right _ _)

/-! ## 5. Arithmetic Agreement Proofs (`fromUInt64`, `add`, `sub`, `mul`, `div`, `sqrt`, `floor`, `round`, `toUInt64`) -/

/-- `UInt64.toFloat`: `Wasm.f64ConvertI64U` agrees with `Float.Model.ofUInt64`. -/
theorem agrees_fromUInt64 : Agrees .fromUInt64 := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.f64 (Wasm.f64ConvertI64U x)) =
    some (Wasm.Value.f64 (Float.Model.ofUInt64 x).toBits)
  congr 2
  unfold Wasm.f64ConvertI64U IEEE754.ofInt Float.Model.ofUInt64
    UnpackedFloat.ofUInt64 UnpackedFloat.ofNat UnpackedFloat.ofInt
  have h := pack_normalize_eq_encodeRatio (x.toNat : Int) 0 .positive
  rw [h]
  by_cases hx : x.toNat = 0
  · simp [hx, signNeg]
  · have hne : ((x.toNat : Int) == 0) = false := beq_false_of_ne (by omega)
    have hlt : ¬ ((x.toNat : Int) < 0) := by omega
    simp [hne, hlt]

private theorem add_finite_agrees (sa sb : Sign) {ma mb : Nat} {ea eb : Int}
    (hma : 0 < ma) (hmb : 0 < mb) :
    let e := min ea eb
    let value := IEEE754.signed (signNeg sa) (ma * 2 ^ (ea - e).toNat) +
      IEEE754.signed (signNeg sb) (mb * 2 ^ (eb - e).toNat)
    canonicalResult (IEEE754.encodeRatio IEEE754.binary64
      (if value == 0 then signNeg sa && signNeg sb else value < 0) value.natAbs 1 e).toUInt64 =
      (Float.Model.pack (UnpackedFloat.normalize .binary64
        (sa.apply (decreaseExponent ma ea e).1 + sb.apply (decreaseExponent mb eb e).1)
        e .positive)).toBits := by
  dsimp only [decreaseExponent]
  rw [canonicalResult_encodeRatio _ _ _ _ (by decide)]
  have hv : sa.apply ↑(ma <<< (ea - min ea eb).toNat) + sb.apply ↑(mb <<< (eb - min ea eb).toNat) =
      IEEE754.signed (signNeg sa) (ma * 2 ^ (ea - min ea eb).toNat) +
      IEEE754.signed (signNeg sb) (mb * 2 ^ (eb - min ea eb).toNat) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, sign_apply_eq_signed, sign_apply_eq_signed]
  rw [hv, pack_normalize_eq_encodeRatio]
  set val := IEEE754.signed (signNeg sa) (ma * 2 ^ (ea - min ea eb).toNat) +
      IEEE754.signed (signNeg sb) (mb * 2 ^ (eb - min ea eb).toNat)
  by_cases hv0 : val = 0
  · have hne_sign : (signNeg sa && signNeg sb) = false := by
      have hp1 : 0 < ma * 2 ^ (ea - min ea eb).toNat := Nat.mul_pos hma (Nat.two_pow_pos _)
      have hp2 : 0 < mb * 2 ^ (eb - min ea eb).toNat := Nat.mul_pos hmb (Nat.two_pow_pos _)
      set p1 := ma * 2 ^ (ea - min ea eb).toNat
      set p2 := mb * 2 ^ (eb - min ea eb).toNat
      cases sa <;> cases sb <;>
        simp only [val, signNeg, IEEE754.signed, ↓reduceIte, Bool.false_eq_true, Bool.and_self,
          Bool.and_false, Bool.false_and] at hv0 ⊢
      · omega
    simp only [hv0, beq_self_eq_true, ↓reduceIte, hne_sign, Int.natAbs_zero]
    rfl
  · simp [beq_false_of_ne hv0]

private theorem f64Add_agrees (a b : UInt64) :
    canonicalResult (Wasm.f64Add a b) =
      (Float.Model.add (.ofBits a) (.ofBits b)).toBits := by
  unfold Wasm.f64Add IEEE754.add Float.Model.add
  rw [unpack_ofBits, unpack_ofBits]
  rcases decode64 a with ⟨hua, hda, _⟩ | ⟨sa, hua, hda, ha⟩ | ⟨sa, hua, hda, ha⟩ |
    ⟨sa, ma, hma, hlta, hua, hda, ha⟩ | ⟨sa, ma, ea, hma, hloa, hhia, heloa, hehia, hua, hda, ha⟩
  · -- a = NaN
    rw [hua, hda]
    simp only [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq,
      canonicalResult_canonicalNaN]
  · -- a = ±∞
    rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, hb⟩ | ⟨sb, hub, hdb, hb⟩ |
      ⟨sb, mb, hmb, hltb, hub, hdb, hb⟩ | ⟨sb, mb, eb, hmb, hlob, hhib, helob, hehib, hub, hdb, hb⟩
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; cases sa <;> cases sb <;>
        simp [UnpackedFloat.add, signNeg, Float.Model.pack, UnpackedFloat.pack,
          packedInfinity_eq, packedNaN_eq, canonicalResult_infinity, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
  · -- a = ±0
    rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, hb⟩ | ⟨sb, hub, hdb, hb⟩ |
      ⟨sb, mb, hmb, hltb, hub, hdb, hb⟩ | ⟨sb, mb, eb, hmb, hlob, hhib, helob, hehib, hub, hdb, hb⟩
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]; cases sa <;> cases sb <;>
        simp [UnpackedFloat.add, signNeg, IEEE754.signed, IEEE754.encodeRatio,
          Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
    · rw [hub, hdb]
      simp only [UnpackedFloat.add, min_self, Int.sub_self, Int.toNat_zero, Nat.pow_zero,
        Nat.mul_one, IEEE754.signed, Int.ofNat_zero, Int.neg_zero,
        ite_self, Int.zero_add]
      rw [canonicalResult_encodeRatio _ _ _ _ (by decide)]
      have hval_ne : ((if signNeg sb then -(mb : Int) else (mb : Int)) == 0) = false := by
        cases sb <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, beq_eq_false_iff_ne] <;> omega
      have habs : (if signNeg sb then -(mb : Int) else (mb : Int)).natAbs = mb := by
        cases sb <;> simp [signNeg]
      simp only [hval_ne, Bool.false_eq_true, ↓reduceIte, habs]
      rw [show decide ((if signNeg sb then -(mb : Int) else (mb : Int)) < 0) = signNeg sb by
        cases sb <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true]
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)]
      rw [encodeRatio_eq_of_decoded_finite hmb hub (le_refl _) (by omega) (by omega) (by omega)]
      rw [← hub]
      have hcan := ofBits_toBits_eq_canonical b
      unfold Float.Model.ofBits at hcan
      rw [hcan, hb, canonicalResult_pack (by decide) hltb (.inl (by decide)), ← hb]
    · rw [hub, hdb]
      simp only [UnpackedFloat.add, Nat.zero_mul, IEEE754.signed, Int.ofNat_zero, Int.neg_zero,
        ite_self, Int.zero_add]
      have hmin : min (-1074 : Int) eb = -1074 := min_eq_left helob
      rw [hmin, canonicalResult_encodeRatio _ _ _ _ (by decide)]
      set mb' := mb * 2 ^ (eb - -1074).toNat
      have hmb' : 0 < mb' := Nat.mul_pos hmb (Nat.two_pow_pos _)
      have hval_ne : ((if signNeg sb then -(mb' : Int) else (mb' : Int)) == 0) = false := by
        cases sb <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, beq_eq_false_iff_ne] <;> omega
      have habs : (if signNeg sb then -(mb' : Int) else (mb' : Int)).natAbs = mb' := by
        cases sb <;> simp [signNeg]
      simp only [hval_ne, Bool.false_eq_true, ↓reduceIte, habs]
      rw [show decide ((if signNeg sb then -(mb' : Int) else (mb' : Int)) < 0) = signNeg sb by
        cases sb <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true]
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)]
      have hsc := encodeRatio_scale_pow2 (signNeg sb) hmb eb (eb - -1074).toNat
      have heeq : eb - ((eb - -1074).toNat : Int) = -1074 := by omega
      rw [heeq] at hsc
      rw [hsc, encodeRatio_eq_of_decoded_finite hmb hub helob hehib hhib (fun _ => hlob)]
      rw [← hub]
      have hcan := ofBits_toBits_eq_canonical b
      unfold Float.Model.ofBits at hcan
      rw [hcan, hb, canonicalResult_pack (by omega) (by omega) (.inl (by omega)), ← hb]
  · -- a = subnormal
    rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, hb⟩ | ⟨sb, hub, hdb, hb⟩ |
      ⟨sb, mb, hmb, hltb, hub, hdb, hb⟩ | ⟨sb, mb, eb, hmb, hlob, hhib, helob, hehib, hub, hdb, hb⟩
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]
      simp only [UnpackedFloat.add, min_self, Int.sub_self, Int.toNat_zero, Nat.pow_zero,
        Nat.mul_one, IEEE754.signed, Int.ofNat_zero, Int.neg_zero,
        ite_self, Int.add_zero]
      rw [canonicalResult_encodeRatio _ _ _ _ (by decide)]
      have hval_ne : ((if signNeg sa then -(ma : Int) else (ma : Int)) == 0) = false := by
        cases sa <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, beq_eq_false_iff_ne] <;> omega
      have habs : (if signNeg sa then -(ma : Int) else (ma : Int)).natAbs = ma := by
        cases sa <;> simp [signNeg]
      simp only [hval_ne, Bool.false_eq_true, ↓reduceIte, habs]
      rw [show decide ((if signNeg sa then -(ma : Int) else (ma : Int)) < 0) = signNeg sa by
        cases sa <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true]
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)]
      rw [encodeRatio_eq_of_decoded_finite hma hua (le_refl _) (by omega) (by omega) (by omega)]
      rw [← hua]
      have hcan := ofBits_toBits_eq_canonical a
      unfold Float.Model.ofBits at hcan
      rw [hcan, ha, canonicalResult_pack (by decide) hlta (.inl (by decide)), ← ha]
    · -- subnormal + subnormal
      rw [hub, hdb]; exact add_finite_agrees sa sb hma hmb
    · -- subnormal + normal
      rw [hub, hdb]; exact add_finite_agrees sa sb hma hmb
  · -- a = normal
    rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, hb⟩ | ⟨sb, hub, hdb, hb⟩ |
      ⟨sb, mb, hmb, hltb, hub, hdb, hb⟩ | ⟨sb, mb, eb, hmb, hlob, hhib, helob, hehib, hub, hdb, hb⟩
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.add, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]
      simp only [UnpackedFloat.add, Nat.zero_mul, IEEE754.signed, Int.ofNat_zero, Int.neg_zero,
        ite_self, Int.add_zero]
      have hmin : min ea (-1074 : Int) = -1074 := min_eq_right heloa
      rw [hmin, canonicalResult_encodeRatio _ _ _ _ (by decide)]
      set ma' := ma * 2 ^ (ea - -1074).toNat
      have hma' : 0 < ma' := Nat.mul_pos hma (Nat.two_pow_pos _)
      have hval_ne : ((if signNeg sa then -(ma' : Int) else (ma' : Int)) == 0) = false := by
        cases sa <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, beq_eq_false_iff_ne] <;> omega
      have habs : (if signNeg sa then -(ma' : Int) else (ma' : Int)).natAbs = ma' := by
        cases sa <;> simp [signNeg]
      simp only [hval_ne, Bool.false_eq_true, ↓reduceIte, habs]
      rw [show decide ((if signNeg sa then -(ma' : Int) else (ma' : Int)) < 0) = signNeg sa by
        cases sa <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true]
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)]
      have hsc := encodeRatio_scale_pow2 (signNeg sa) hma ea (ea - -1074).toNat
      have heeq : ea - ((ea - -1074).toNat : Int) = -1074 := by omega
      rw [heeq] at hsc
      rw [hsc, encodeRatio_eq_of_decoded_finite hma hua heloa hehia hhia (fun _ => hloa)]
      rw [← hua]
      have hcan := ofBits_toBits_eq_canonical a
      unfold Float.Model.ofBits at hcan
      rw [hcan, ha, canonicalResult_pack (by omega) (by omega) (.inl (by omega)), ← ha]
    · -- normal + subnormal
      rw [hub, hdb]; exact add_finite_agrees sa sb hma hmb
    · -- normal + normal
      rw [hub, hdb]; exact add_finite_agrees sa sb hma hmb

/-- `Float.add`: `canonicalResult (Wasm.f64Add a b)` agrees with `Float.Model.add`. -/
theorem agrees_add : Agrees .add := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.f64 (canonicalResult (Wasm.f64Add x y))) =
    some (Wasm.Value.f64 (Float.Model.add (.ofBits x) (.ofBits y)).toBits)
  congr 2
  exact f64Add_agrees x y

private theorem unpacked_sub_eq_add_neg (x y : UnpackedFloat) :
    UnpackedFloat.sub .binary64 x y = UnpackedFloat.add .binary64 x y.neg := by
  cases x <;> cases y <;> simp [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg]
  rename_i s1 m1 e1 h1 s2 m2 e2 h2
  have h : s1.apply ↑(decreaseExponent m1 e1 (min e1 e2)).1 -
      s2.apply ↑(decreaseExponent m2 e2 (min e1 e2)).1 =
      s1.apply ↑(decreaseExponent m1 e1 (min e1 e2)).1 +
      (-s2).apply ↑(decreaseExponent m2 e2 (min e1 e2)).1 := by
    cases s2
    · simp only [Sign.apply]; omega
    · simp only [Sign.apply]; omega
  rw [h]

private theorem unpack_xor_signBit (b : UInt64) :
    UnpackedFloat.unpack .binary64 (b ^^^ 0x8000000000000000).toBitVec =
      (UnpackedFloat.unpack .binary64 b.toBitVec).neg := by
  have hbit_lt : ∀ i < 63, (0x8000000000000000#64).getLsbD i = false := by
    intro i hi
    rw [BitVec.getLsbD_ofNat]
    have hval : (0x8000000000000000 : Nat) = 2 ^ 63 := by decide
    rw [hval, Nat.testBit_two_pow]
    simp [show i < 64 by omega, show ¬ (63 = i) by omega]
  have hm : unpackMantissa (spec := .binary64) (b ^^^ 0x8000000000000000).toBitVec =
      unpackMantissa (spec := .binary64) b.toBitVec := by
    ext i hi
    change i < 52 at hi
    simp [unpackMantissa, UInt64.toBitVec_xor,
      BitVec.getLsbD_xor, hbit_lt i (by omega)]
  have he : unpackExponent (spec := .binary64) (b ^^^ 0x8000000000000000).toBitVec =
      unpackExponent (spec := .binary64) b.toBitVec := by
    ext i hi
    change i < 11 at hi
    simp [unpackExponent, UInt64.toBitVec_xor,
      BitVec.getLsbD_xor, hbit_lt (52 + i) (by omega)]
  have hs : Sign.ofBitVec (unpackSign (spec := .binary64) (b ^^^ 0x8000000000000000).toBitVec) =
      -(Sign.ofBitVec (unpackSign (spec := .binary64) b.toBitVec)) := by
    have hbit : (unpackSign (spec := .binary64) (b ^^^ 0x8000000000000000).toBitVec).getLsbD 0 =
        !(unpackSign (spec := .binary64) b.toBitVec).getLsbD 0 := by
      have h1 : (0x8000000000000000#64).getLsbD 63 = true := by decide
      simp [unpackSign, UInt64.toBitVec_xor,
        BitVec.getLsbD_xor, Format.binary64, h1]
    rcases BitVec.eq_zero_or_eq_one (unpackSign (spec := .binary64) b.toBitVec) with hb0 | hb1 <;>
    rcases BitVec.eq_zero_or_eq_one (unpackSign (spec := .binary64) (b ^^^ 0x8000000000000000).toBitVec) with hb0' | hb1'
    · rw [hb0, hb0'] at hbit; cases hbit
    · rw [hb0, hb1']; rfl
    · rw [hb1, hb0']; rfl
    · rw [hb1, hb1'] at hbit; cases hbit
  unfold UnpackedFloat.unpack
  dsimp only
  simp only [hm, he, hs]
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · rfl

private theorem f64Sub_agrees (a b : UInt64) :
    canonicalResult (Wasm.f64Sub a b) =
      (Float.Model.sub (.ofBits a) (.ofBits b)).toBits := by
  have hneg : IEEE754.negate IEEE754.binary64 b.toNat = (b ^^^ 0x8000000000000000).toNat := by
    simp [IEEE754.negate, IEEE754.Format.signBit, IEEE754.binary64, UInt64.toNat_xor]
  have hsub_wasm : Wasm.f64Sub a b = Wasm.f64Add a (b ^^^ 0x8000000000000000) := by
    unfold Wasm.f64Sub Wasm.f64Add IEEE754.sub
    rw [hneg]
  rw [hsub_wasm, f64Add_agrees]
  unfold Float.Model.add Float.Model.sub
  rw [unpack_ofBits, unpack_ofBits, unpack_ofBits, unpack_xor_signBit, unpacked_sub_eq_add_neg]

/-- `Float.sub`: `canonicalResult (Wasm.f64Sub a b)` agrees with `Float.Model.sub`. -/
theorem agrees_sub : Agrees .sub := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.f64 (canonicalResult (Wasm.f64Sub x y))) =
    some (Wasm.Value.f64 (Float.Model.sub (.ofBits x) (.ofBits y)).toBits)
  congr 2
  exact f64Sub_agrees x y

private theorem mul_init_bound {ma mb : Nat} {ea eb : Int}
    (hma : 0 < ma) (hmb : 0 < mb)
    (hea : -1074 ≤ ea) (heb : -1074 ≤ eb)
    (ha_norm : ea > -1074 → 2 ^ 52 ≤ ma)
    (hb_norm : eb > -1074 → 2 ^ 52 ≤ mb) :
    ea + eb ≤ max (ratioLeadingExp (ma * mb) 1 (ea + eb) - 52) (-1074) := by
  rw [ratioLeadingExp_one (Nat.mul_pos hma hmb)]
  by_cases ha : ea = -1074
  · by_cases hb : eb = -1074
    · subst ha hb; omega
    · have hmb52 : 2 ^ 52 ≤ mb := hb_norm (by omega)
      have hprod : 2 ^ 52 ≤ ma * mb := by
        calc 2 ^ 52 = 1 * 2 ^ 52 := by omega
          _ ≤ ma * mb := Nat.mul_le_mul hma hmb52
      have hlog : 52 ≤ (ma * mb).log2 := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hprod
      omega
  · have hma52 : 2 ^ 52 ≤ ma := ha_norm (by omega)
    have hprod : 2 ^ 52 ≤ ma * mb := by
      calc 2 ^ 52 = 2 ^ 52 * 1 := by omega
        _ ≤ ma * mb := Nat.mul_le_mul hma52 hmb
    have hlog : 52 ≤ (ma * mb).log2 := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hprod
    omega

private theorem f64Mul_agrees (a b : UInt64) :
    canonicalResult (Wasm.f64Mul a b) =
      (Float.Model.mul (.ofBits a) (.ofBits b)).toBits := by
  unfold Wasm.f64Mul IEEE754.mul Float.Model.mul
  rw [unpack_ofBits, unpack_ofBits]
  rcases decode64 a with ⟨hua, hda, _⟩ | ⟨sa, hua, hda, _⟩ | ⟨sa, hua, hda, _⟩ |
    ⟨sa, ma, hma, _, hua, hda, _⟩ | ⟨sa, ma, ea, hma, hloa, _, heloa, _, hua, hda, _⟩
  · rw [hua, hda]; simp [UnpackedFloat.mul, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
  · rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ |
      ⟨sb, mb, hmb, _, hub, hdb, _⟩ | ⟨sb, mb, eb, hmb, _, _, _, _, hub, hdb, _⟩
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Nat.ne_of_gt hmb, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Nat.ne_of_gt hmb, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
  · rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ |
      ⟨sb, mb, hmb, _, hub, hdb, _⟩ | ⟨sb, mb, eb, hmb, _, _, _, _, hub, hdb, _⟩
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
  · rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ |
      ⟨sb, mb, hmb, _, hub, hdb, _⟩ | ⟨sb, mb, eb, hmb, hlob, _, helob, _, hub, hdb, _⟩
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Nat.ne_of_gt hma, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
    · rw [hub, hdb, UnpackedFloat.mul, canonicalResult_encodeRatio _ _ _ _ (by decide)]
      have hacc : (Accuracy.exact : Accuracy) = accuracyOfFraction 0 1 := rfl
      rw [hacc, pack_roundWithAccuracy_eq_encodeRatio (sa * sb) (Nat.mul_pos hma hmb) (by decide)
        (le_refl _) (by decide) (by simp)
        (mul_init_bound hma hmb (le_refl _) (le_refl _) (by omega) (by omega)), signNeg_mul]
    · rw [hub, hdb, UnpackedFloat.mul, canonicalResult_encodeRatio _ _ _ _ (by decide)]
      have hacc : (Accuracy.exact : Accuracy) = accuracyOfFraction 0 1 := rfl
      rw [hacc, pack_roundWithAccuracy_eq_encodeRatio (sa * sb) (Nat.mul_pos hma hmb) (by decide)
        (le_refl _) (by decide) (by simp)
        (mul_init_bound hma hmb (le_refl _) helob (by omega) (fun _ => hlob)), signNeg_mul]
  · rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ |
      ⟨sb, mb, hmb, _, hub, hdb, _⟩ | ⟨sb, mb, eb, hmb, hlob, _, helob, _, hub, hdb, _⟩
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, Nat.ne_of_gt hma, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]; simp [UnpackedFloat.mul, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
    · rw [hub, hdb, UnpackedFloat.mul, canonicalResult_encodeRatio _ _ _ _ (by decide)]
      have hacc : (Accuracy.exact : Accuracy) = accuracyOfFraction 0 1 := rfl
      rw [hacc, pack_roundWithAccuracy_eq_encodeRatio (sa * sb) (Nat.mul_pos hma hmb) (by decide)
        (le_refl _) (by decide) (by simp)
        (mul_init_bound hma hmb heloa (le_refl _) (fun _ => hloa) (by omega)), signNeg_mul]
    · rw [hub, hdb, UnpackedFloat.mul, canonicalResult_encodeRatio _ _ _ _ (by decide)]
      have hacc : (Accuracy.exact : Accuracy) = accuracyOfFraction 0 1 := rfl
      rw [hacc, pack_roundWithAccuracy_eq_encodeRatio (sa * sb) (Nat.mul_pos hma hmb) (by decide)
        (le_refl _) (by decide) (by simp)
        (mul_init_bound hma hmb heloa helob (fun _ => hloa) (fun _ => hlob)), signNeg_mul]

/-- `Float.mul`: `canonicalResult (Wasm.f64Mul a b)` agrees with `Float.Model.mul`. -/
theorem agrees_mul : Agrees .mul := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.f64 (canonicalResult (Wasm.f64Mul x y))) =
    some (Wasm.Value.f64 (Float.Model.mul (.ofBits x) (.ofBits y)).toBits)
  congr 2
  exact f64Mul_agrees x y

private theorem div_finite_agrees (sa sb : Sign) {ma mb : Nat} {ea eb : Int}
    (hma : 0 < ma) (hmb : 0 < mb) :
    (IEEE754.encodeRatio IEEE754.binary64 (signNeg sa != signNeg sb) ma mb (ea - eb)).toUInt64 =
      (Float.Model.pack
        (let (m, e, acc) := divCore .binary64 ma ea mb eb
         roundWithAccuracy .binary64 (sa / sb) m e acc)).toBits := by
  dsimp only [divCore]
  set e₀ := min (ea - eb) (Format.binary64.targetExponent (totalExponent ma ea - totalExponent mb eb))
  set sh := (ea - eb - e₀).toNat
  have he₀ : e₀ ≤ ea - eb := min_le_left _ _
  have hrem : (ma <<< sh) % mb < mb := Nat.mod_lt _ hmb
  have hval : (ma <<< sh) / mb * mb + (ma <<< sh) % mb = ma * 2 ^ (ea - eb - e₀).toNat := by
    rw [Nat.mul_comm ((ma <<< sh) / mb) mb, Nat.div_add_mod, Nat.shiftLeft_eq]
  have hInit : e₀ ≤ max (ratioLeadingExp ma mb (ea - eb) - 52) (-1074) := by
    have hL : (ma.log2 : Int) - mb.log2 + (ea - eb) - 1 ≤ ratioLeadingExp ma mb (ea - eb) := by
      unfold ratioLeadingExp; dsimp only; split <;> omega
    have h1 : e₀ ≤ Format.binary64.targetExponent (totalExponent ma ea - totalExponent mb eb) :=
      min_le_right _ _
    unfold Format.targetExponent totalExponent at h1
    have hmbits := format_binary64_constants.2.2.2.1
    have hmine := format_binary64_constants.2.2.2.2.2
    omega
  rw [pack_roundWithAccuracy_eq_encodeRatio (sa / sb) hma hmb he₀ hrem hval hInit, signNeg_div]

private theorem f64Div_agrees (a b : UInt64) :
    canonicalResult (Wasm.f64Div a b) =
      (Float.Model.div (.ofBits a) (.ofBits b)).toBits := by
  unfold Wasm.f64Div IEEE754.div Float.Model.div
  rw [unpack_ofBits, unpack_ofBits]
  rcases decode64 a with ⟨hua, hda, _⟩ | ⟨sa, hua, hda, _⟩ | ⟨sa, hua, hda, _⟩ |
    ⟨sa, ma, hma, _, hua, hda, _⟩ | ⟨sa, ma, ea, hma, _, _, _, _, hua, hda, _⟩
  · rw [hua, hda]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
  · rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ |
      ⟨sb, mb, hmb, _, hub, hdb, _⟩ | ⟨sb, mb, eb, hmb, _, _, _, _, hub, hdb, _⟩
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
  · rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ |
      ⟨sb, mb, hmb, _, hub, hdb, _⟩ | ⟨sb, mb, eb, hmb, _, _, _, _, hub, hdb, _⟩
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Nat.ne_of_gt hmb, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Nat.ne_of_gt hmb, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
  · rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ |
      ⟨sb, mb, hmb, _, hub, hdb, _⟩ | ⟨sb, mb, eb, hmb, _, _, _, _, hub, hdb, _⟩
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Nat.ne_of_gt hma, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]
      simp only [UnpackedFloat.div, beq_false_of_ne (Nat.ne_of_gt hmb), Bool.false_eq_true, ↓reduceIte]
      rw [canonicalResult_encodeRatio _ _ _ _ hmb]
      exact div_finite_agrees sa sb hma hmb
    · rw [hub, hdb]
      simp only [UnpackedFloat.div, beq_false_of_ne (Nat.ne_of_gt hmb), Bool.false_eq_true, ↓reduceIte]
      rw [canonicalResult_encodeRatio _ _ _ _ hmb]
      exact div_finite_agrees sa sb hma hmb
  · rw [hua, hda]
    rcases decode64 b with ⟨hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ | ⟨sb, hub, hdb, _⟩ |
      ⟨sb, mb, hmb, _, hub, hdb, _⟩ | ⟨sb, mb, eb, hmb, _, _, _, _, hub, hdb, _⟩
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Float.Model.pack, UnpackedFloat.pack, packedZero_eq, canonicalResult_zero]
    · rw [hub, hdb]; simp [UnpackedFloat.div, Nat.ne_of_gt hma, Float.Model.pack, UnpackedFloat.pack, packedInfinity_eq, canonicalResult_infinity]
    · rw [hub, hdb]
      simp only [UnpackedFloat.div, beq_false_of_ne (Nat.ne_of_gt hmb), Bool.false_eq_true, ↓reduceIte]
      rw [canonicalResult_encodeRatio _ _ _ _ hmb]
      exact div_finite_agrees sa sb hma hmb
    · rw [hub, hdb]
      simp only [UnpackedFloat.div, beq_false_of_ne (Nat.ne_of_gt hmb), Bool.false_eq_true, ↓reduceIte]
      rw [canonicalResult_encodeRatio _ _ _ _ hmb]
      exact div_finite_agrees sa sb hma hmb

/-- `Float.div`: `canonicalResult (Wasm.f64Div a b)` agrees with `Float.Model.div`. -/
theorem agrees_div : Agrees .div := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.f64 (canonicalResult (Wasm.f64Div x y))) =
    some (Wasm.Value.f64 (Float.Model.div (.ofBits x) (.ofBits y)).toBits)
  congr 2
  exact f64Div_agrees x y

private theorem sqrt_finite_agrees {m : Nat} {e : Int}
    (hm : 0 < m) (hm_hi : m < 2 ^ 53)
    (he_lo : -1074 ≤ e) (he_hi : e ≤ 971)
    (hnorm : e > -1074 → 2 ^ 52 ≤ m) :
    let L := ((m.log2 : Int) + e) / 2
    let quantum := max (L - 52) (-1074)
    let (n, d) := IEEE754.scaleRatio m 1 (e - 2 * quantum)
    let lower := (n / d).sqrt
    let midpointSquare := d * (2 * lower + 1) ^ 2
    let rounded := if 4 * n > midpointSquare ||
        (4 * n == midpointSquare && lower % 2 == 1) then lower + 1 else lower
    canonicalResult (IEEE754.packRounded IEEE754.binary64 false rounded quantum).toUInt64 =
      (Float.Model.pack
        (let (r, e', acc) := sqrtCore .binary64 m e
         roundWithAccuracy .binary64 .positive r e' acc)).toBits := by
  dsimp only
  set L := ((m.log2 : Int) + e) / 2
  set quantum := max (L - 52) (-1074)
  have hm_log_le : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr hm_hi; omega
  have hL_def : L = ((m.log2 : Int) + e) / 2 := rfl
  have hL_range : -537 ≤ L ∧ L ≤ 511 := by
    have hsum_lo : -1074 ≤ (m.log2 : Int) + e := by omega
    have hsum_hi : (m.log2 : Int) + e ≤ 1023 := by omega
    omega
  have hq_eq : quantum = L - 52 := by omega
  have hq_gt : quantum > -1074 := by omega
  have hq_lt_ediv : quantum ≤ e.ediv 2 := by
    have hediv_eq : e.ediv 2 = e / 2 := rfl
    rw [hediv_eq]
    by_cases he : e = -1074
    · subst he; omega
    · have hlog : m.log2 = 52 := log2_eq_of_bounds (hnorm (by omega)) hm_hi
      have hL26 : L = 26 + e / 2 := by rw [hL_def, hlog]; omega
      omega
  have hdiff_ge : e - 2 * quantum ≥ 0 := by
    have : e.ediv 2 = e / 2 := rfl
    omega
  have htgt_core : min (e.ediv 2)
      (Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2)) = quantum := by
    unfold Format.targetExponent totalExponent
    have h1 := format_binary64_constants.2.2.2.1
    have h2 := format_binary64_constants.2.2.2.2.2
    have hed : ((m.log2 : Int) + 1 + e + 1).ediv 2 = L + 1 := by
      have : ((m.log2 : Int) + 1 + e + 1).ediv 2 = ((m.log2 : Int) + 1 + e + 1) / 2 := rfl
      omega
    rw [hed]
    have hmax : max (L + 1 - (Format.binary64.mantissaBits : Int)) Format.binary64.minExponent = quantum := by
      omega
    rw [hmax]
    exact min_eq_right hq_lt_ediv
  set sh := (e - 2 * quantum).toNat
  set M := m * 2 ^ sh
  have hsc : IEEE754.scaleRatio m 1 (e - 2 * quantum) = (M, 1) := by
    unfold IEEE754.scaleRatio
    rw [ite_eq_left hdiff_ge]
  have hsh_eq : (m <<< sh) = M := Nat.shiftLeft_eq m sh
  -- Bounds on `M`: `2^104 ≤ M < 2^106`, hence `2^52 ≤ M.sqrt < 2^53`!
  have hM_exp : 104 ≤ m.log2 + sh ∧ m.log2 + sh ≤ 105 := by
    have h2L : 2 * L ≤ (m.log2 : Int) + e ∧ (m.log2 : Int) + e ≤ 2 * L + 1 := by omega
    omega
  have hM_lo : 2 ^ 104 ≤ M := by
    calc 2 ^ 104 ≤ 2 ^ (m.log2 + sh) := Nat.pow_le_pow_right (by decide) hM_exp.1
      _ = 2 ^ m.log2 * 2 ^ sh := Nat.pow_add 2 m.log2 sh
      _ ≤ m * 2 ^ sh := Nat.mul_le_mul_right _ (pow2_log2_le hm)
  have hM_hi : M < 2 ^ 106 := by
    calc m * 2 ^ sh < 2 ^ (m.log2 + 1) * 2 ^ sh :=
          Nat.mul_lt_mul_of_pos_right (lt_pow2_log2_succ m) (Nat.two_pow_pos sh)
      _ = 2 ^ (m.log2 + 1 + sh) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ 106 := Nat.pow_le_pow_right (by decide) (by omega)
  set root := M.sqrt
  have hroot_sq_le : root * root ≤ M := Nat.sqrt_le M
  have hroot_sq_gt : M < (root + 1) * (root + 1) := Nat.lt_succ_sqrt M
  have hroot_lo : 2 ^ 52 ≤ root := by
    rw [Nat.le_sqrt]
    simpa [show (2 ^ 52 : Nat) * 2 ^ 52 = 2 ^ 104 by decide] using hM_lo
  have hroot_hi : root < 2 ^ 53 := by
    rw [Nat.sqrt_lt']
    simpa [show (2 ^ 53 : Nat) * 2 ^ 53 = 2 ^ 106 by decide] using hM_hi
  have hroot_log : root.log2 = 52 := log2_eq_of_bounds hroot_lo hroot_hi
  -- Compare Talos's rounded value with Lean's `roundWithAccuracy`
  set rem := M - root * root
  have hrem_add : root * root + rem = M := Nat.add_sub_of_le hroot_sq_le
  have hodd : ¬ (4 * M = 1 * (2 * root + 1) ^ 2) := by
    intro heq
    have h2 : (1 * (2 * root + 1) ^ 2) % 2 = 1 := by
      rw [Nat.one_mul, Nat.pow_two, Nat.mul_mod]
      have : (2 * root + 1) % 2 = 1 := by omega
      rw [this]
    omega
  have hgt_iff : (4 * M > 1 * (2 * root + 1) ^ 2) ↔ ¬ (rem ≤ root) := by
    rw [Nat.one_mul, Nat.pow_two]
    have hexp : (2 * root + 1) * (2 * root + 1) = 4 * (root * root) + 4 * root + 1 := by
      calc (2 * root + 1) * (2 * root + 1)
          = 2 * root * (2 * root) + 2 * root * 1 + (1 * (2 * root) + 1 * 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = 4 * (root * root) + 4 * root + 1 := by
            have : 2 * root * (2 * root) = 4 * (root * root) := by ac_rfl
            omega
    rw [hexp, ← hrem_add]
    omega
  set rounded := if rem = 0 then root else if rem ≤ root then root else root + 1
  have htalos_rounded :
      (if 4 * (IEEE754.scaleRatio m 1 (e - 2 * quantum)).1 >
          (IEEE754.scaleRatio m 1 (e - 2 * quantum)).2 *
            (2 * ((IEEE754.scaleRatio m 1 (e - 2 * quantum)).1 /
              (IEEE754.scaleRatio m 1 (e - 2 * quantum)).2).sqrt + 1) ^ 2 ||
        (4 * (IEEE754.scaleRatio m 1 (e - 2 * quantum)).1 ==
          (IEEE754.scaleRatio m 1 (e - 2 * quantum)).2 *
            (2 * ((IEEE754.scaleRatio m 1 (e - 2 * quantum)).1 /
              (IEEE754.scaleRatio m 1 (e - 2 * quantum)).2).sqrt + 1) ^ 2 &&
          ((IEEE754.scaleRatio m 1 (e - 2 * quantum)).1 /
            (IEEE754.scaleRatio m 1 (e - 2 * quantum)).2).sqrt % 2 == 1)
      then ((IEEE754.scaleRatio m 1 (e - 2 * quantum)).1 /
            (IEEE754.scaleRatio m 1 (e - 2 * quantum)).2).sqrt + 1
      else ((IEEE754.scaleRatio m 1 (e - 2 * quantum)).1 /
            (IEEE754.scaleRatio m 1 (e - 2 * quantum)).2).sqrt) = rounded := by
    rw [hsc]
    dsimp only
    rw [Nat.div_one]
    change (if 4 * M > 1 * (2 * root + 1) ^ 2 ||
        (4 * M == 1 * (2 * root + 1) ^ 2 && root % 2 == 1)
      then root + 1 else root) = rounded
    have hodd_b : (4 * M == 1 * (2 * root + 1) ^ 2) = false := beq_false_of_ne hodd
    simp only [hodd_b, Bool.false_and, Bool.or_false]
    by_cases hr0 : rem = 0
    · have hle : rem ≤ root := by omega
      have hng : ¬ (4 * M > 1 * (2 * root + 1) ^ 2) := fun h => hgt_iff.mp h hle
      simp only [rounded, hr0, hng, decide_false, Bool.false_eq_true, ↓reduceIte]
    · by_cases hle : rem ≤ root
      · have hng : ¬ (4 * M > 1 * (2 * root + 1) ^ 2) := fun h => hgt_iff.mp h hle
        simp only [rounded, hr0, hle, hng, decide_false, Bool.false_eq_true, ↓reduceIte]
      · have hg : 4 * M > 1 * (2 * root + 1) ^ 2 := hgt_iff.mpr hle
        simp only [rounded, hr0, hle, hg, decide_true, ↓reduceIte]
  rw [htalos_rounded]
  have hrounded_hi : rounded ≤ 2 ^ 53 := by
    dsimp only [rounded]; split <;> try split
    all_goals omega
  have hrounded_lo : 2 ^ 52 ≤ rounded := by
    dsimp only [rounded]; split <;> try split
    all_goals omega
  rw [canonicalResult_packRounded false rounded quantum hrounded_hi (le_max_right _ _)]
  -- Evaluate Lean's `sqrtCore` + `roundWithAccuracy`
  have htgt_root : Format.binary64.targetExponent (totalExponent root quantum) = quantum := by
    unfold Format.targetExponent totalExponent
    have h1 := format_binary64_constants.2.2.2.1
    have h2 := format_binary64_constants.2.2.2.2.2
    rw [hroot_log]; omega
  have hrm :
      ((ExtendedMantissa.ofMantissaAndAccuracy root
        (if rem = 0 then .exact else .inexact (if rem ≤ root then .lt else .gt))) >>> 0).roundedMantissa =
      rounded := by
    dsimp only [rounded]
    split
    · rfl
    · split <;> rfl
  have hstep1 :
      shiftToTargetExponent .binary64 root quantum
        (if rem = 0 then .exact else .inexact (if rem ≤ root then .lt else .gt)) =
      (ExtendedMantissa.ofMantissaAndAccuracy root
        (if rem = 0 then .exact else .inexact (if rem ≤ root then .lt else .gt)) >>> 0, quantum) := by
    unfold shiftToTargetExponent shiftToExponent
    rw [htgt_root]
    simp only [Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]
  have hpost := pack_postRound_eq_packRounded .positive rounded quantum (le_max_right _ _)
    hrounded_hi (fun _ => hrounded_lo)
  unfold sqrtCore roundWithAccuracy
  dsimp only
  rw [htgt_core, hsh_eq, hstep1, hrm]
  exact hpost.symm

private theorem f64Sqrt_agrees (a : UInt64) :
    canonicalResult (Wasm.f64Sqrt a) =
      (Float.Model.sqrt (.ofBits a)).toBits := by
  unfold Wasm.f64Sqrt IEEE754.sqrt Float.Model.sqrt
  rw [unpack_ofBits]
  rcases decode64 a with ⟨hu, hd, _⟩ | ⟨s, hu, hd, _⟩ | ⟨s, hu, hd, _⟩ |
    ⟨s, m, hm, hlt, hu, hd, _⟩ | ⟨s, m, e, hm, hlo, hhi, helo, hehi, hu, hd, _⟩
  · rw [hu, hd]; simp [UnpackedFloat.sqrt, Float.Model.pack, UnpackedFloat.pack, packedNaN_eq, canonicalResult_canonicalNaN]
  · rw [hu, hd]; cases s <;>
      simp [UnpackedFloat.sqrt, signNeg, Float.Model.pack, UnpackedFloat.pack,
        packedInfinity_eq, packedNaN_eq, canonicalResult_infinity, canonicalResult_canonicalNaN]
  · rw [hu, hd]; cases s <;>
      simp [UnpackedFloat.sqrt, signNeg, Float.Model.pack, UnpackedFloat.pack,
        packedZero_eq, canonicalResult_zero]
  · rw [hu, hd]
    cases s
    · simp [UnpackedFloat.sqrt, signNeg, Nat.ne_of_gt hm, Float.Model.pack, UnpackedFloat.pack,
        packedNaN_eq, canonicalResult_canonicalNaN]
    · simp only [UnpackedFloat.sqrt, signNeg, beq_false_of_ne (Nat.ne_of_gt hm), Bool.false_eq_true, ↓reduceIte]
      exact sqrt_finite_agrees hm (by omega) (le_refl _) (by omega) (by omega)
  · rw [hu, hd]
    cases s
    · simp [UnpackedFloat.sqrt, signNeg, Nat.ne_of_gt hm, Float.Model.pack, UnpackedFloat.pack,
        packedNaN_eq, canonicalResult_canonicalNaN]
    · simp only [UnpackedFloat.sqrt, signNeg, beq_false_of_ne (Nat.ne_of_gt hm), Bool.false_eq_true, ↓reduceIte]
      exact sqrt_finite_agrees hm hhi helo hehi (fun _ => hlo)

/-- `Float.sqrt`: `canonicalResult (Wasm.f64Sqrt a)` agrees with `Float.Model.sqrt`. -/
theorem agrees_sqrt : Agrees .sqrt := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.f64 (canonicalResult (Wasm.f64Sqrt x))) =
    some (Wasm.Value.f64 (Float.Model.sqrt (.ofBits x)).toBits)
  congr 2
  exact f64Sqrt_agrees x

private theorem neg_int_lt_zero {n : Nat} (hn : 0 < n) : -(n : Int) < 0 := by omega

private theorem lt_two_pow_of_le {k a b : Nat} (hk : k < 2 ^ a) (hab : a ≤ b) : k < 2 ^ b :=
  Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right Nat.zero_lt_two hab)

private theorem lt_two_pow_1074 {k : Nat} (hk : k < 2 ^ 53) : k < 2 ^ 1074 :=
  lt_two_pow_of_le hk (by decide)

private theorem one_mul_two_pow_pos (n : Nat) : 0 < 1 * 2 ^ n :=
  Nat.mul_pos Nat.zero_lt_one (Nat.two_pow_pos n)

private theorem ceil_div_eq (m d : Nat) (hd : 0 < d) :
    (m + d - 1) / d = m / d + (if m % d ≠ 0 then 1 else 0) := by
  have hdm : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
  have hlt : m % d < d := Nat.mod_lt m hd
  by_cases hr : m % d = 0
  · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
    have hm0 : m = d * (m / d) := by rw [hr, Nat.add_zero] at hdm; exact hdm
    have h1 : m + d - 1 = d * (m / d) + (d - 1) := by
      calc m + d - 1 = d * (m / d) + d - 1 := by rw [← hm0]
        _ = d * (m / d) + (d - 1) := Nat.add_sub_assoc hd _
    have hlt1 : d - 1 < d := Nat.sub_lt hd (by decide)
    rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt1, Nat.add_zero]
  · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
    have hpos : 1 ≤ m % d := Nat.pos_of_ne_zero hr
    have h1 : m + d - 1 = d * (m / d + 1) + (m % d - 1) := by
      rw [Nat.mul_succ]
      calc m + d - 1 = d * (m / d) + m % d + d - 1 := by rw [← hdm]
        _ = d * (m / d) + d + m % d - 1 := by omega
        _ = d * (m / d) + d + (m % d - 1) := Nat.add_sub_assoc hpos _
    have hlt1 : m % d - 1 < d := by omega
    rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt1, Nat.add_zero]

private theorem f64Floor_agrees (a : UInt64) :
    canonicalResult (Wasm.f64Floor a) =
      (FloatPrimitives.integral false ⟨a⟩).val := by
  unfold Wasm.f64Floor IEEE754.roundIntegral FloatPrimitives.integral
  dsimp only
  rw [unpack_ofBits, ofBits_toBits_eq_canonical]
  rcases decode64 a with ⟨hu, hd, hnan⟩ | ⟨s, hu, hd, ha⟩ | ⟨s, hu, hd, ha⟩ |
    ⟨s, m, hm, hlt, hu, hd, ha⟩ | ⟨s, m, e, hm, hlo, hhi, helo, hehi, hu, hd, ha⟩
  · rw [hu, hd, canonicalResult_canonicalNaN, canonicalNaN_u64]
    exact (canonicalResult_of_nan hnan).symm
  · rw [hu, hd, ha, canonicalResult_infinity]
  · rw [hu, hd, ha]
    have hneg : ¬ ((-1074 : Int) ≥ 0) := by decide
    simp only [hneg, ↓reduceIte]
    have hpow_pos : 0 < 2 ^ (-(-1074 : Int)).toNat := Nat.two_pow_pos _
    have hmag : (if signNeg s then (0 + 2 ^ (-(-1074 : Int)).toNat - 1) / 2 ^ (-(-1074 : Int)).toNat
        else 0 / 2 ^ (-(-1074 : Int)).toNat) = 0 := by
      cases s
      · simp only [signNeg, ↓reduceIte, Nat.zero_add]
        exact Nat.div_eq_of_lt (Nat.sub_lt hpow_pos (by decide))
      · simp only [signNeg, Bool.false_eq_true, ↓reduceIte, Nat.zero_div]
    rw [hmag]
    simp [IEEE754.encodeRatio, canonicalResult_zero]
  · rw [hu, hd]
    have hneg : ¬ ((-1074 : Int) ≥ 0) := by decide
    simp only [hneg, ↓reduceIte, Bool.false_eq_true]
    rw [canonicalResult_encodeRatio _ _ _ _ (by decide)]
    have hcd := ceil_div_eq m (2 ^ (-(-1074 : Int)).toNat) (Nat.two_pow_pos _)
    have hmag : (if signNeg s then (m + 2 ^ (-(-1074 : Int)).toNat - 1) / 2 ^ (-(-1074 : Int)).toNat
        else m / 2 ^ (-(-1074 : Int)).toNat) =
        m / 2 ^ (-(-1074 : Int)).toNat +
          if (decide (s = .negative) && (m % 2 ^ (-(-1074 : Int)).toNat != 0)) = true then 1 else 0 := by
      cases s
      · simp only [signNeg, ↓reduceIte, decide_true, Bool.true_and, bne_iff_ne, ne_eq]
        exact hcd
      · have hpn : decide (Sign.positive = Sign.negative) = false := rfl
        simp only [signNeg, Bool.false_eq_true, ↓reduceIte, hpn, Bool.false_and, Nat.add_zero]
    rw [hmag]
    set n := m / 2 ^ (-(-1074 : Int)).toNat +
      if (decide (s = .negative) && (m % 2 ^ (-(-1074 : Int)).toNat != 0)) = true then 1 else 0
    by_cases hn0 : n = 0
    · simp [hn0, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq]
    · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
      unfold Float.Model.ofInt UnpackedFloat.ofInt
      rw [pack_normalize_eq_encodeRatio]
      have hne : (s.apply n == 0) = false := by
        cases s <;> simp only [Sign.apply, beq_eq_false_iff_ne]
        · exact Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn0)
        · exact Int.natCast_ne_zero.mpr hn0
      have hlt_s : decide (s.apply n < 0) = signNeg s := by
        cases s <;> simp only [Sign.apply, signNeg]
        · exact decide_eq_true (neg_int_lt_zero (Nat.pos_of_ne_zero hn0))
        · exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg n))
      have habs : (s.apply n).natAbs = n := by cases s <;> simp [Sign.apply]
      rw [hne, hlt_s, habs]
      rfl
  · rw [hu, hd]
    by_cases he0 : e ≥ 0
    · simp only [he0, ↓reduceIte]
      have ha_id : a.toNat.toUInt64 = a := by
        apply UInt64.toNat_inj.mp
        rw [toUInt64_toNat_eq]
        exact Nat.mod_eq_of_lt a.toBitVec.isLt
      rw [ha_id, ha, canonicalResult_pack (by omega) (by omega) (.inl (by omega)), ← ha]
    · simp only [he0, ↓reduceIte, Bool.false_eq_true]
      rw [canonicalResult_encodeRatio _ _ _ _ (by decide)]
      have hcd := ceil_div_eq m (2 ^ (-e).toNat) (Nat.two_pow_pos _)
      have hmag : (if signNeg s then (m + 2 ^ (-e).toNat - 1) / 2 ^ (-e).toNat
          else m / 2 ^ (-e).toNat) =
          m / 2 ^ (-e).toNat +
            if (decide (s = .negative) && (m % 2 ^ (-e).toNat != 0)) = true then 1 else 0 := by
        cases s
        · simp only [signNeg, ↓reduceIte, decide_true, Bool.true_and, bne_iff_ne, ne_eq]
          exact hcd
        · simp [signNeg]
      rw [hmag]
      set n := m / 2 ^ (-e).toNat +
        if (decide (s = .negative) && (m % 2 ^ (-e).toNat != 0)) = true then 1 else 0
      by_cases hn0 : n = 0
      · simp [hn0, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq]
      · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
        unfold Float.Model.ofInt UnpackedFloat.ofInt
        rw [pack_normalize_eq_encodeRatio]
        have hne : (s.apply n == 0) = false := by
          cases s <;> simp only [Sign.apply, beq_eq_false_iff_ne]
          · exact Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn0)
          · exact Int.natCast_ne_zero.mpr hn0
        have hlt_s : decide (s.apply n < 0) = signNeg s := by
          cases s <;> simp only [Sign.apply, signNeg]
          · exact decide_eq_true (neg_int_lt_zero (Nat.pos_of_ne_zero hn0))
          · exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg n))
        have habs : (s.apply n).natAbs = n := by cases s <;> simp [Sign.apply]
        rw [hne, hlt_s, habs]
        rfl

/-- `Float.floor`: `canonicalResult (Wasm.f64Floor a)` agrees with `FloatPrimitives.integral false`. -/
theorem agrees_floor : Agrees .floor := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.f64 (canonicalResult (Wasm.f64Floor x))) =
    some (Wasm.Value.f64 (FloatPrimitives.integral false ⟨x⟩).val)
  congr 2
  exact f64Floor_agrees x

private theorem roundToInt_eq_signed (s : Sign) (m : Nat) (e : Int) :
    roundToInt s m e =
      IEEE754.signed (signNeg s) (if e ≥ 0 then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat) := by
  unfold roundToInt decreaseExponent shiftToExponent
  dsimp only
  rw [shiftRight_mantissa]
  simp only [ExtendedMantissa.ofMantissaAndAccuracy, sign_apply_eq_signed]
  by_cases he : e ≥ 0
  · have h1 : (0 - (e - (e.toNat : Int))).toNat = 0 := by omega
    simp only [he, ↓reduceIte, Int.sub_zero, Nat.shiftLeft_eq]
    rw [h1, Nat.pow_zero, Nat.div_one]
  · have h1 : e.toNat = 0 := by omega
    simp only [he, ↓reduceIte, Int.sub_zero, h1, Int.ofNat_zero, Nat.shiftLeft_zero, Int.zero_sub]

private theorem clamp_u64_eq (v : Int) :
    (max (0 : Int) (min (18446744073709551615 : Int) v)).toNat.toUInt64 =
      UInt64.ofNatClamp v.toNat := by
  apply UInt64.toNat_inj.mp
  unfold UInt64.ofNatClamp
  by_cases hneg : v < 0
  · have h1 : v.toNat = 0 := by omega
    have h2 : (max (0 : Int) (min 18446744073709551615 v)).toNat = 0 := by omega
    rw [h1, h2]
    change (Nat.toUInt64 0).toNat = (BitVec.ofNatClamp 64 0).toNat
    rw [Fir.LeanIR.CoreBodies.bitVec_ofNatClamp]
    rfl
  · by_cases hbig : v ≥ 18446744073709551616
    · have h1 : ¬ (v.toNat < 2 ^ 64) := by omega
      have h2 : (max (0 : Int) (min 18446744073709551615 v)).toNat = 18446744073709551615 := by omega
      rw [h2, toUInt64_toNat_eq]
      change 18446744073709551615 % 2 ^ 64 = (BitVec.ofNatClamp 64 v.toNat).toNat
      simp only [Fir.LeanIR.CoreBodies.bitVec_ofNatClamp, h1, ↓reduceDIte]
      decide
    · have h1 : v.toNat < 2 ^ 64 := by omega
      have h2 : (max (0 : Int) (min 18446744073709551615 v)).toNat = v.toNat := by omega
      rw [h2, toUInt64_toNat_eq]
      change v.toNat % 2 ^ 64 = (BitVec.ofNatClamp 64 v.toNat).toNat
      simp only [Fir.LeanIR.CoreBodies.bitVec_ofNatClamp, h1, ↓reduceDIte]
      exact Nat.mod_eq_of_lt h1

private theorem i64TruncSatF64U_agrees (a : UInt64) :
    Wasm.i64TruncSatF64U a = (Float.Model.ofBits a).toUInt64 := by
  unfold Wasm.i64TruncSatF64U IEEE754.saturate IEEE754.truncInt
    Float.Model.toUInt64 UnpackedFloat.toUInt64 UnpackedFloat.toInt
  rw [unpack_ofBits]
  rcases decode64 a with ⟨hu, hd, _⟩ | ⟨s, hu, hd, _⟩ | ⟨s, hu, hd, _⟩ |
    ⟨s, m, hm, hlt, hu, hd, _⟩ | ⟨s, m, e, hm, hlo, hhi, helo, hehi, hu, hd, _⟩
  · rw [hu, hd]; exact clamp_u64_eq 0
  · rw [hu, hd]
    cases s
    all_goals first
      | exact clamp_u64_eq 0
      | exact clamp_u64_eq 18446744073709551615
  · rw [hu, hd]
    have hneg : ¬ ((-1074 : Int) ≥ 0) := by decide
    simp only [hneg, ↓reduceIte, Nat.zero_div, IEEE754.signed, Int.ofNat_zero, Int.neg_zero,
      ite_self, Option.getD_some]
    exact clamp_u64_eq 0
  · rw [hu, hd]; simp only [Option.getD_some, roundToInt_eq_signed]; exact clamp_u64_eq _
  · rw [hu, hd]; simp only [Option.getD_some, roundToInt_eq_signed]; exact clamp_u64_eq _

/-- `Float.toUInt64`: `Wasm.i64TruncSatF64U` agrees with `Float.Model.toUInt64`. -/
theorem agrees_toUInt64 : Agrees .toUInt64 := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.i64 (Wasm.i64TruncSatF64U x)) =
    some (Wasm.Value.i64 (Float.Model.ofBits x).toUInt64)
  congr 2
  exact i64TruncSatF64U_agrees x

/-! ### Exact Helpers for `Float.round` (half-away-from-zero) -/

/-- Exact decoding of `encodeRatio .binary64 neg n 1 e` whenever `0 < n < 2 ^ 53` and
`-1074 ≤ e ≤ 0` (exact normal or subnormal binary64 value, zero rounding error). -/
private theorem decode_encodeRatio_exact (neg : Bool) {n : Nat} {e : Int}
    (hn : 0 < n) (hn_hi : n < 2 ^ 53) (he_lo : -1074 ≤ e) (he_hi : e ≤ 0) :
    let bits := IEEE754.encodeRatio IEEE754.binary64 neg n 1 e
    bits < 2 ^ 64 ∧
    (bits / 2 ^ 63 % 2 == 1) = neg ∧
    IEEE754.isNaN IEEE754.binary64 bits = false ∧
    (∃ (m' : Nat) (e' : Int),
      IEEE754.decode IEEE754.binary64 bits = .finite neg m' e' ∧
      e' ≤ e ∧
      m' = n * 2 ^ (e - e').toNat) := by
  have hL : ratioLeadingExp n 1 e = (n.log2 : Int) + e := ratioLeadingExp_one hn e
  have hnlog : n.log2 ≤ 52 := by
    have := (Nat.log2_lt (Nat.ne_of_gt hn)).mpr hn_hi; omega
  set L := (n.log2 : Int) + e
  have hL_lo : -1074 ≤ L := by omega
  have hL_hi : L ≤ 52 := by omega
  set q := max (L - 52) (-1074)
  have hq_le_e : q ≤ e := by omega
  have hq_lo : -1074 ≤ q := le_max_right _ _
  have hq_hi : q ≤ 0 := by omega
  set sh := (e - q).toNat
  set sig := n * 2 ^ sh
  have hbits_eq : IEEE754.encodeRatio IEEE754.binary64 neg n 1 e =
      IEEE754.packRounded IEEE754.binary64 neg sig q := by
    unfold IEEE754.encodeRatio
    have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    change (if ratioLeadingExp n 1 e > IEEE754.binary64.maxExponent then
        IEEE754.infinity IEEE754.binary64 neg
      else if ratioLeadingExp n 1 e <
          IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1 then
        IEEE754.zero IEEE754.binary64 neg
      else
        let q0 := max (ratioLeadingExp n 1 e - IEEE754.binary64.fractionBits)
          (IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits)
        let p0 := IEEE754.scaleRatio n 1 (e - q0)
        IEEE754.packRounded IEEE754.binary64 neg (IEEE754.roundRatio p0.1 p0.2) q0) = _
    rw [hL]
    have h1 : ¬ (L > IEEE754.binary64.maxExponent) := by
      change ¬ (L > 1023); omega
    have h2 : ¬ (L < IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1) := by
      change ¬ (L < -1022 - 52 - 1); omega
    simp only [h1, h2, ↓reduceIte]
    have hq_eq' : max (L - IEEE754.binary64.fractionBits)
        (IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits) = q := by
      change max (L - 52) (-1022 - 52) = q; omega
    rw [hq_eq']
    have hsc : IEEE754.scaleRatio n 1 (e - q) = (sig, 1) := by
      unfold IEEE754.scaleRatio
      rw [ite_eq_left (by omega : e - q ≥ 0)]
    rw [hsc]
    have hrr : IEEE754.roundRatio sig 1 = sig := by
      unfold IEEE754.roundRatio; simp [Nat.mod_one]
    rw [hrr]
  rw [hbits_eq]
  unfold IEEE754.packRounded
  by_cases hsub : sig < IEEE754.binary64.hiddenBit
  · simp only [hsub, ↓reduceIte]
    have hlt52 : sig < 2 ^ 52 := hsub
    have hq_neg : q = -1074 := by
      by_contra hne
      have hqL : q = L - 52 := by omega
      have hsh : sh = 52 - n.log2 := by omega
      have hge : 2 ^ 52 ≤ sig := by
        calc 2 ^ 52 = 2 ^ n.log2 * 2 ^ sh := by rw [← Nat.pow_add, hsh]; congr 1; omega
          _ ≤ n * 2 ^ sh := Nat.mul_le_mul_right _ (pow2_log2_le hn)
      omega
    have hf := pack_fields neg (by decide : 0 < 2048) hlt52
    dsimp only at hf
    refine ⟨pack_lt_u64 neg (by decide) hlt52, hf.1,
      isNaN_pack_false neg (by decide) hlt52 (.inl (by decide)), sig, -1074, ?_, by omega, ?_⟩
    · rw [decode_pack_eq neg (by decide) hlt52]; rfl
    · rw [← hq_neg]
  · simp only [hsub, ↓reduceIte]
    have hsig_ge : 2 ^ 52 ≤ sig := Nat.le_of_not_lt hsub
    have hsig_lt : sig < 2 ^ 53 := by
      have hsum : n.log2 + sh ≤ 52 := by omega
      calc n * 2 ^ sh < 2 ^ (n.log2 + 1) * 2 ^ sh :=
            Nat.mul_lt_mul_of_pos_right (lt_pow2_log2_succ n) (Nat.two_pow_pos sh)
        _ = 2 ^ (n.log2 + 1 + sh) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (by omega)
    have hncarry : ¬ (sig ≥ 2 * IEEE754.binary64.hiddenBit) := by
      change ¬ (sig ≥ 2 * 2 ^ 52); omega
    have hno_ovf : ¬ (q + IEEE754.binary64.fractionBits > IEEE754.binary64.maxExponent) := by
      change ¬ (q + 52 > 1023); omega
    rw [ite_eq_right hncarry, ite_eq_right hncarry, Int.add_zero, ite_eq_right hno_ovf]
    set expF := (q + IEEE754.binary64.fractionBits + IEEE754.binary64.bias).toNat
    have hexpF_pos : 1 ≤ expF := by
      change 1 ≤ (q + 52 + 1023).toNat; omega
    have hexpF_lt : expF < 2047 := by
      change (q + 52 + 1023).toNat < 2047; omega
    have hexpF_lt2048 : expF < 2048 := Nat.lt_trans hexpF_lt (by decide)
    have hexpF_ne2047 : expF ≠ 2047 := Nat.ne_of_lt hexpF_lt
    have hfrac_lt : sig - 2 ^ 52 < 2 ^ 52 := by omega
    have hhid : IEEE754.binary64.hiddenBit = 2 ^ 52 := binary64_constants.2.2.2.2.1
    rw [hhid]
    have hf := pack_fields neg hexpF_lt2048 hfrac_lt
    dsimp only at hf
    refine ⟨pack_lt_u64 neg hexpF_lt2048 hfrac_lt, hf.1,
      isNaN_pack_false neg hexpF_lt2048 hfrac_lt (.inl hexpF_ne2047), sig, q, ?_, hq_le_e, rfl⟩
    rw [decode_pack_eq neg hexpF_lt2048 hfrac_lt]
    have hne2047 : (expF == 2047) = false := beq_false_of_ne hexpF_ne2047
    have hne0 : (expF == 0) = false := beq_false_of_ne (by omega)
    simp only [hne2047, hne0, Bool.false_eq_true, ↓reduceIte]
    have hm_eq : 2 ^ 52 + (sig - 2 ^ 52) = sig := by omega
    have he_eq : (expF : Int) - 1075 = q := by
      change ((q + 52 + 1023).toNat : Int) - 1075 = q; omega
    rw [hm_eq, he_eq]

private theorem f64Le_half_of_exact_frac {r : Nat} {e : Int}
    (hr : 0 < r) (hr_hi : r < 2 ^ 53) (he_lo : -1074 ≤ e) (he_lt : e < 0) :
    Wasm.f64Le 0x3fe0000000000000
      (Wasm.f64Abs (IEEE754.encodeRatio IEEE754.binary64 false r 1 e).toUInt64) =
      decide (2 * r ≥ 2 ^ (-e).toNat) := by
  have hdec := decode_encodeRatio_exact false hr hr_hi he_lo (by omega)
  dsimp only at hdec
  set bits := IEEE754.encodeRatio IEEE754.binary64 false r 1 e
  have hbits_lt : bits < 2 ^ 63 := by
    have := hdec.1
    have hsign := hdec.2.1
    simp only [beq_eq_false_iff_ne] at hsign
    omega
  have habs : (Wasm.f64Abs bits.toUInt64).toNat = bits := by
    unfold Wasm.f64Abs
    rw [UInt64.toNat_and, toUInt64_toNat_eq, Nat.mod_eq_of_lt hdec.1]
    have hmask : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbits_lt]
  unfold Wasm.f64Le IEEE754.le IEEE754.lt IEEE754.eq
  rw [habs]
  have hhalf_nan : IEEE754.isNaN IEEE754.binary64 (0x3fe0000000000000 : UInt64).toNat = false := by decide
  have hhalf_zero : IEEE754.isZero IEEE754.binary64 (0x3fe0000000000000 : UInt64).toNat = false := by decide
  have hhalf_sign : ¬ ((0x3fe0000000000000 : UInt64).toNat ≥ IEEE754.binary64.signBit) := by decide
  have hbits_sign : ¬ (bits ≥ IEEE754.binary64.signBit) := by
    change ¬ (bits ≥ 2 ^ 63); omega
  simp only [hhalf_nan, hdec.2.2.1, hhalf_zero, hhalf_sign, hbits_sign,
    Bool.or_false, Bool.false_and, Bool.not_false, Bool.true_and,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hcmp : ((decide ((0x3fe0000000000000 : UInt64).toNat < bits) ||
      ((0x3fe0000000000000 : UInt64).toNat == bits)) = decide (0x3fe0000000000000 ≤ bits)) := by
    change (decide (0x3fe0000000000000 < bits) || (0x3fe0000000000000 == bits)) = _
    by_cases h : 0x3fe0000000000000 ≤ bits
    · by_cases hlt : 0x3fe0000000000000 < bits
      · simp [h, hlt]
      · have heq : 0x3fe0000000000000 = bits := by omega
        simp [heq]
    · have hlt : ¬ (0x3fe0000000000000 < bits) := by omega
      have hne : ¬ (0x3fe0000000000000 = bits) := by omega
      simp [h, hlt, hne]
  rw [hcmp]
  -- Compare `bits` directly with `0x3fe0000000000000 = 1022 * 2^52` via `leadingExponent = r.log2 + e`!
  -- `2 * r ≥ 2^(-e) ↔ r.log2 + 1 ≥ (-e) ↔ r.log2 + e ≥ -1 ↔ bits ≥ 1022 * 2^52`!
  obtain ⟨m', e', hdec_eq, he'_le, hm'_eq⟩ := hdec.2.2.2
  have hbits_ge_iff : (0x3fe0000000000000 ≤ bits) ↔ (2 * r ≥ 2 ^ (-e).toNat) := by
    -- Extract exponent field of `bits` from `hdec_eq`
    have hexp_half : (0x3fe0000000000000 : Nat) = 1022 * 2 ^ 52 := by decide
    have hlog_iff : (2 * r ≥ 2 ^ (-e).toNat) ↔ (-1 ≤ (r.log2 : Int) + e) := by
      have hpow : 2 ^ (-e).toNat = 2 * 2 ^ ((-e).toNat - 1) := by
        have hk : (-e).toNat = ((-e).toNat - 1) + 1 := by omega
        conv_lhs => rw [hk, Nat.pow_succ]
        rw [Nat.mul_comm]
      constructor
      · intro hge
        have h1 : (-e).toNat - 1 ≤ r.log2 := by
          apply (Nat.le_log2 (Nat.ne_of_gt hr)).mpr
          omega
        omega
      · intro hge
        have h1 : 2 ^ ((-e).toNat - 1) ≤ r :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (pow2_log2_le hr)
        omega
    rw [hlog_iff]
    -- Relate `bits / 2^52` to `(r.log2 : Int) + e` via `decode`!
    have hsb : IEEE754.binary64.signBit = 2 ^ 63 := binary64_constants.2.2.2.1
    have hhb : IEEE754.binary64.hiddenBit = 2 ^ 52 := binary64_constants.2.2.2.2.1
    have heb : 2 ^ IEEE754.binary64.exponentBits = 2048 := by decide
    have hmax : IEEE754.binary64.maxExponentField = 2047 := binary64_constants.2.2.2.2.2.1
    have hmin : IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits = -1074 := by decide
    have hbias_f : IEEE754.binary64.bias = 1023 := binary64_constants.2.2.1
    have hfrac_b : IEEE754.binary64.fractionBits = 52 := binary64_constants.1
    unfold IEEE754.decode at hdec_eq
    dsimp only at hdec_eq
    rw [hsb, hhb, heb, hmax, hmin, hbias_f, hfrac_b] at hdec_eq
    have hexp_lt : bits / 2 ^ 52 < 2048 := by omega
    have hmod_exp : bits / 2 ^ 52 % 2048 = bits / 2 ^ 52 := Nat.mod_eq_of_lt hexp_lt
    rw [hmod_exp] at hdec_eq
    by_cases he2047 : bits / 2 ^ 52 = 2047
    · simp only [he2047, beq_self_eq_true, ↓reduceIte] at hdec_eq
      split at hdec_eq <;> cases hdec_eq
    · simp only [beq_false_of_ne he2047, Bool.false_eq_true, ↓reduceIte] at hdec_eq
      by_cases he0 : bits / 2 ^ 52 = 0
      · simp only [he0, beq_self_eq_true, ↓reduceIte] at hdec_eq
        rcases IEEE754.Number.finite.inj hdec_eq with ⟨_, hm_eq, he_eq⟩
        subst hm_eq; subst he_eq
        have hlt_half : ¬ (0x3fe0000000000000 ≤ bits) := by omega
        have hm'_lt : r * 2 ^ (e - (-1074 : Int)).toNat < 2 ^ 52 := by
          rw [← hm'_eq]; exact Nat.mod_lt _ (by decide)
        have hlog_lt : (r.log2 : Int) + e < -1 := by
          have : 2 ^ (r.log2 + (e - -1074).toNat) ≤ r * 2 ^ (e - -1074).toNat := by
            rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (pow2_log2_le hr)
          have hlt52 : r.log2 + (e - -1074).toNat < 52 := by
            by_contra hge
            have : 2 ^ 52 ≤ 2 ^ (r.log2 + (e - -1074).toNat) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            omega
          omega
        constructor <;> omega
      · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte] at hdec_eq
        rcases IEEE754.Number.finite.inj hdec_eq with ⟨_, hm_eq, he_eq⟩
        subst hm_eq; subst he_eq
        have hm'_lo : 2 ^ 52 ≤ r * 2 ^ (e - (((bits / 2 ^ 52 : Nat) : Int) - 1023 - (52 : Nat))).toNat := by
          rw [← hm'_eq]; omega
        have hm'_hi : r * 2 ^ (e - (((bits / 2 ^ 52 : Nat) : Int) - 1023 - (52 : Nat))).toNat < 2 ^ 53 := by
          rw [← hm'_eq]
          have : bits % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
          omega
        have hlog52 : (r * 2 ^ (e - (((bits / 2 ^ 52 : Nat) : Int) - 1023 - (52 : Nat))).toNat).log2 = 52 :=
          log2_eq_of_bounds hm'_lo hm'_hi
        rw [log2_mul_pow2 hr] at hlog52
        have hsum : (r.log2 : Int) + e = ((bits / 2 ^ 52 : Nat) : Int) - 1023 := by omega
        rw [hexp_half, hsum]
        constructor <;> omega
  simp [hbits_ge_iff]

private theorem pack_mod_signBit (neg : Bool) (exp frac : Nat) :
    IEEE754.pack IEEE754.binary64 neg exp frac % 2 ^ 63 =
      IEEE754.pack IEEE754.binary64 false exp frac % 2 ^ 63 := by
  unfold IEEE754.pack
  have hsb : IEEE754.binary64.signBit = 2 ^ 63 := binary64_constants.2.2.2.1
  rw [hsb]
  cases neg
  · rfl
  · simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_assoc]
    rw [Nat.add_mod_left]

private theorem packRounded_mod_signBit (neg : Bool) (sig : Nat) (exp : Int) :
    IEEE754.packRounded IEEE754.binary64 neg sig exp % 2 ^ 63 =
      IEEE754.packRounded IEEE754.binary64 false sig exp % 2 ^ 63 := by
  unfold IEEE754.packRounded
  by_cases hsub : sig < IEEE754.binary64.hiddenBit
  · simp only [hsub, ↓reduceIte]; exact pack_mod_signBit neg 0 sig
  · simp only [hsub, ↓reduceIte]
    by_cases hcarry : sig ≥ 2 * IEEE754.binary64.hiddenBit
    · simp only [hcarry, ↓reduceIte]
      by_cases hovf : exp + IEEE754.binary64.fractionBits + 1 > IEEE754.binary64.maxExponent
      · simp only [hovf, ↓reduceIte]; exact pack_mod_signBit neg _ 0
      · simp only [hovf, ↓reduceIte]; exact pack_mod_signBit neg _ _
    · simp only [hcarry, ↓reduceIte, Int.add_zero]
      by_cases hovf : exp + IEEE754.binary64.fractionBits > IEEE754.binary64.maxExponent
      · simp only [hovf, ↓reduceIte]; exact pack_mod_signBit neg _ 0
      · simp only [hovf, ↓reduceIte]; exact pack_mod_signBit neg _ _

private theorem encodeRatio_mod_signBit (neg : Bool) (n d : Nat) (e : Int) :
    IEEE754.encodeRatio IEEE754.binary64 neg n d e % 2 ^ 63 =
      IEEE754.encodeRatio IEEE754.binary64 false n d e % 2 ^ 63 := by
  unfold IEEE754.encodeRatio
  by_cases h0 : n = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact pack_mod_signBit neg 0 0
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    set L := ratioLeadingExp n d e
    set q := max (L - IEEE754.binary64.fractionBits)
      (IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits)
    set p := IEEE754.scaleRatio n d (e - q)
    change (if L > IEEE754.binary64.maxExponent then IEEE754.infinity IEEE754.binary64 neg
      else if L < IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1 then
        IEEE754.zero IEEE754.binary64 neg
      else IEEE754.packRounded IEEE754.binary64 neg (IEEE754.roundRatio p.1 p.2) q) % 2 ^ 63 =
      (if L > IEEE754.binary64.maxExponent then IEEE754.infinity IEEE754.binary64 false
      else if L < IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1 then
        IEEE754.zero IEEE754.binary64 false
      else IEEE754.packRounded IEEE754.binary64 false (IEEE754.roundRatio p.1 p.2) q) % 2 ^ 63
    by_cases hovf : L > IEEE754.binary64.maxExponent
    · simp only [hovf, ↓reduceIte]; exact pack_mod_signBit neg _ 0
    · simp only [hovf, ↓reduceIte]
      by_cases hund : L < IEEE754.binary64.minExponent - IEEE754.binary64.fractionBits - 1
      · simp only [hund, ↓reduceIte]; exact pack_mod_signBit neg 0 0
      · simp only [hund, ↓reduceIte]; exact packRounded_mod_signBit neg _ _

private theorem decode_negate_finite {b : Nat} {neg : Bool} {m : Nat} {e : Int}
    (hlt : b < 2 ^ 64)
    (h : IEEE754.decode IEEE754.binary64 b = .finite neg m e) :
    IEEE754.decode IEEE754.binary64 (IEEE754.negate IEEE754.binary64 b) = .finite (!neg) m e := by
  have hneg_eq : IEEE754.negate IEEE754.binary64 b = (b.toUInt64 ^^^ 0x8000000000000000).toNat := by
    unfold IEEE754.negate
    have hsb : IEEE754.binary64.signBit = 2 ^ 63 := binary64_constants.2.2.2.1
    rw [hsb, UInt64.toNat_xor, toUInt64_toNat_eq, Nat.mod_eq_of_lt hlt]
    rfl
  rw [hneg_eq]
  have hb_toNat : b.toUInt64.toNat = b := by rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt hlt]
  have h_unp : UnpackedFloat.unpack .binary64 (b.toUInt64 ^^^ 0x8000000000000000).toBitVec =
      (UnpackedFloat.unpack .binary64 b.toUInt64.toBitVec).neg := unpack_xor_signBit b.toUInt64
  rcases decode64 b.toUInt64 with ⟨hu, hd, _⟩ | ⟨s, hu, hd, _⟩ | ⟨s, hu, hd, _⟩ |
    ⟨s, m0, hm0, _, hu, hd, _⟩ | ⟨s, m0, e0, hm0, _, _, _, _, hu, hd, _⟩
  · rw [hb_toNat, h] at hd; cases hd
  · rw [hb_toNat, h] at hd; cases hd
  · rw [hb_toNat, h] at hd; cases hd
    rw [hu] at h_unp
    rcases decode64 (b.toUInt64 ^^^ 0x8000000000000000) with ⟨hu', _, _⟩ | ⟨_, hu', _, _⟩ |
      ⟨s', hu', hd', _⟩ | ⟨_, _, _, _, hu', _, _⟩ | ⟨_, _, _, _, _, _, _, _, hu', _, _⟩
    · rw [h_unp] at hu'; cases hu'
    · rw [h_unp] at hu'; cases hu'
    · rw [h_unp] at hu'; cases hu'; simpa [signNeg_neg] using hd'
    · rw [h_unp] at hu'; cases hu'
    · rw [h_unp] at hu'; cases hu'
  · rw [hb_toNat, h] at hd; cases hd
    rw [hu] at h_unp
    rcases decode64 (b.toUInt64 ^^^ 0x8000000000000000) with ⟨hu', _, _⟩ | ⟨_, hu', _, _⟩ |
      ⟨_, hu', _, _⟩ | ⟨s', m', _, _, hu', hd', _⟩ | ⟨s', m', e', _, _, _, _, _, hu', hd', _⟩
    · rw [h_unp] at hu'; cases hu'
    · rw [h_unp] at hu'; cases hu'
    · rw [h_unp] at hu'; cases hu'
    · rw [h_unp] at hu'; cases hu'; simpa [signNeg_neg] using hd'
    · rw [h_unp] at hu'; cases hu'; simpa [signNeg_neg] using hd'
  · rw [hb_toNat, h] at hd; cases hd
    rw [hu] at h_unp
    rcases decode64 (b.toUInt64 ^^^ 0x8000000000000000) with ⟨hu', _, _⟩ | ⟨_, hu', _, _⟩ |
      ⟨_, hu', _, _⟩ | ⟨s', m', _, _, hu', hd', _⟩ | ⟨s', m', e', _, _, _, _, _, hu', hd', _⟩
    · rw [h_unp] at hu'; cases hu'
    · rw [h_unp] at hu'; cases hu'
    · rw [h_unp] at hu'; cases hu'
    · rw [h_unp] at hu'; cases hu'; simpa [signNeg_neg] using hd'
    · rw [h_unp] at hu'; cases hu'; simpa [signNeg_neg] using hd'

private theorem decode_zero_u64 (s : Sign) :
    IEEE754.decode IEEE754.binary64 (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64.toNat =
      .finite (signNeg s) 0 (-1074) := by
  unfold IEEE754.zero
  rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt (pack_lt_u64 _ (by decide) (by decide)),
    decode_pack_eq _ (by decide) (by decide)]
  rfl

private theorem decode_negate_zero_u64 (s : Sign) :
    IEEE754.decode IEEE754.binary64
      (IEEE754.negate IEEE754.binary64 (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64.toNat) =
      .finite (!signNeg s) 0 (-1074) := by
  apply decode_negate_finite (UInt64.toBitVec _).isLt (decode_zero_u64 s)

private theorem unpack_zero_u64 (s : Sign) :
    UnpackedFloat.unpack .binary64 (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64.toBitVec =
      .zero s := by
  rcases decode64 (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64 with
    ⟨_, hd, _⟩ | ⟨_, _, hd, _⟩ | ⟨s', hu, hd, _⟩ | ⟨_, _, hm, _, _, hd, _⟩ | ⟨_, _, _, hm, _, _, _, _, _, hd, _⟩
  · rw [decode_zero_u64] at hd; cases hd
  · rw [decode_zero_u64] at hd; cases hd
  · rw [decode_zero_u64] at hd
    have h1 := (IEEE754.Number.finite.inj hd).1
    have hs : s' = s := by cases s <;> cases s' <;> simp [signNeg] at h1 <;> rfl
    subst hs; exact hu
  · rw [decode_zero_u64] at hd; have := (IEEE754.Number.finite.inj hd).2.1; omega
  · rw [decode_zero_u64] at hd; have := (IEEE754.Number.finite.inj hd).2.1; omega

private theorem decode_one_u64 (s : Sign) :
    IEEE754.decode IEEE754.binary64 (IEEE754.pack IEEE754.binary64 (signNeg s) 1023 0).toUInt64.toNat =
      .finite (signNeg s) (2 ^ 52) (-52) := by
  rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt (pack_lt_u64 _ (by decide) (by decide)),
    decode_pack_eq _ (by decide) (by decide)]
  rfl

private theorem f64Round_agrees (a : UInt64) :
    floatRoundBits a = (FloatPrimitives.integral true ⟨a⟩).val := by
  unfold floatRoundBits FloatPrimitives.integral
  dsimp only
  rw [unpack_ofBits, ofBits_toBits_eq_canonical]
  rcases decode64 a with ⟨hu, hd, hnan⟩ | ⟨s, hu, hd, ha⟩ | ⟨s, hu, hd, ha⟩ |
    ⟨s, m, hm, hlt, hu, hd, ha⟩ | ⟨s, m, e, hm, hlo, hhi, helo, hehi, hu, hd, ha⟩
  · -- NaN
    have ht : Wasm.f64Trunc a = 0x7ff8000000000000 := by
      unfold Wasm.f64Trunc IEEE754.roundIntegral
      rw [hd]; exact canonicalNaN_u64
    have hsub_nan : Wasm.f64Sub a 0x7ff8000000000000 = 0x7ff8000000000000 := by
      unfold Wasm.f64Sub IEEE754.sub IEEE754.add
      rw [hd]; exact canonicalNaN_u64
    have hge_false : Wasm.f64Ge (Wasm.f64Abs 0x7ff8000000000000) 0x3fe0000000000000 = false := by decide
    rw [hu, ht, hsub_nan, hge_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← canonicalNaN_u64, canonicalResult_canonicalNaN, canonicalNaN_u64]
    exact (canonicalResult_of_nan hnan).symm
  · -- ±∞
    have ht : Wasm.f64Trunc a = a := by
      unfold Wasm.f64Trunc IEEE754.roundIntegral
      rw [hd, ← ha]
    have hsub_nan : Wasm.f64Sub a a = 0x7ff8000000000000 := by
      unfold Wasm.f64Sub IEEE754.sub IEEE754.add
      rw [ha]; cases s <;> decide
    have hge_false : Wasm.f64Ge (Wasm.f64Abs 0x7ff8000000000000) 0x3fe0000000000000 = false := by decide
    rw [hu, ht, hsub_nan, hge_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · -- ±0
    have ht : Wasm.f64Trunc a = a := by
      unfold Wasm.f64Trunc IEEE754.roundIntegral
      rw [hd]
      have hneg : ¬ ((-1074 : Int) ≥ 0) := by decide
      simp only [hneg, ↓reduceIte, Nat.zero_div, IEEE754.encodeRatio, beq_self_eq_true, ← ha]
    have hsub0 : Wasm.f64Sub a a = 0 := by
      unfold Wasm.f64Sub IEEE754.sub IEEE754.add
      rw [ha]; cases s <;> decide
    have hge_false : Wasm.f64Ge (Wasm.f64Abs 0) 0x3fe0000000000000 = false := by decide
    rw [hu, ht, hsub0, hge_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · -- subnormal (`e = -1074 < 0`, `m < 2^52`, `m / 2^1074 = 0`, `2 * m < 2^1074`)
    rw [hu]
    have hneg : ¬ ((-1074 : Int) ≥ 0) := by decide
    simp only [hneg, ↓reduceIte]
    have hd_val : 2 ^ (-(-1074 : Int)).toNat = 2 ^ 1074 := by congr 1
    have hm_lt1074 : m < 2 ^ 1074 := lt_two_pow_1074 (by omega)
    have h2m_lt1074 : 2 * m < 2 ^ 1074 := lt_two_pow_1074 (by omega)
    have hdiv0 : m / 2 ^ 1074 = 0 := Nat.div_eq_of_lt hm_lt1074
    have hmod : m % 2 ^ 1074 = m := Nat.mod_eq_of_lt hm_lt1074
    have hlt_half : ¬ (2 * m ≥ 2 ^ 1074) := Nat.not_le.mpr h2m_lt1074
    have ht : Wasm.f64Trunc a = (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64 := by
      unfold Wasm.f64Trunc IEEE754.roundIntegral
      rw [hd]
      simp only [hneg, ↓reduceIte, hd_val, hdiv0, IEEE754.encodeRatio, beq_self_eq_true]
    have hsub : Wasm.f64Sub a (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64 = a := by
      have h1 := f64Sub_agrees a (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64
      have hsub_can : canonicalResult (Wasm.f64Sub a (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64) =
          Wasm.f64Sub a (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64 := by
        unfold Wasm.f64Sub IEEE754.sub IEEE754.add
        rw [hd, decode_negate_zero_u64 s]
        exact canonicalResult_encodeRatio _ _ _ _ (by decide)
      rw [← hsub_can, h1]
      unfold Float.Model.sub
      rw [unpack_ofBits, unpack_ofBits, hu, unpack_zero_u64 s]
      simp only [UnpackedFloat.sub]
      rw [← hu]
      have hcan := ofBits_toBits_eq_canonical a
      unfold Float.Model.ofBits at hcan
      rw [hcan, ha, canonicalResult_pack (by decide) hlt (.inl (by decide)), ← ha]
    have ha_pos_eq : Wasm.f64Abs a = (IEEE754.encodeRatio IEEE754.binary64 false m 1 (-1074)).toUInt64 := by
      have henc : (IEEE754.encodeRatio IEEE754.binary64 false m 1 (-1074)).toUInt64 =
          (IEEE754.pack IEEE754.binary64 false 0 m).toUInt64 := by
        have hpos_a := encodeRatio_eq_of_decoded_finite (a := (IEEE754.pack IEEE754.binary64 false 0 m).toUInt64)
          (s := .positive) (m := m) (e := -1074) hm ?_ (le_refl _) (by omega) (by omega) (by omega)
        · exact hpos_a
        · have hdec_p : IEEE754.decode IEEE754.binary64
              (IEEE754.pack IEEE754.binary64 false 0 m).toUInt64.toNat =
              .finite false m (-1074) := by
            rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt (pack_lt_u64 false (by decide) hlt),
              decode_pack_eq false (by decide) hlt]
            rfl
          rcases decode64 (IEEE754.pack IEEE754.binary64 false 0 m).toUInt64 with
            ⟨_, hd', _⟩ | ⟨_, _, hd', _⟩ | ⟨_, _, hd', _⟩ |
            ⟨s', m', hm', _, hu', hd', _⟩ | ⟨_, _, _, _, _, _, _, _, _, hd', _⟩
          · rw [hdec_p] at hd'; cases hd'
          · rw [hdec_p] at hd'; cases hd'
          · rw [hdec_p] at hd'; have := (IEEE754.Number.finite.inj hd').2.1; omega
          · rw [hdec_p] at hd'
            have h1 := IEEE754.Number.finite.inj hd'
            have hs' : s' = .positive := by
              cases s'
              · simp [signNeg] at h1
              · rfl
            subst hs'
            rcases h1 with ⟨_, hm_eq, _⟩
            subst hm_eq
            exact hu'
          · rw [hdec_p] at hd'
            have h1 := IEEE754.Number.finite.inj hd'
            omega
      rw [henc, ha]
      apply UInt64.toNat_inj.mp
      unfold Wasm.f64Abs
      rw [UInt64.toNat_and, toUInt64_toNat_eq, toUInt64_toNat_eq,
        Nat.mod_eq_of_lt (pack_lt_u64 (signNeg s) (by decide) hlt),
        Nat.mod_eq_of_lt (pack_lt_u64 false (by decide) hlt)]
      have hmask : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := by decide
      rw [hmask, Nat.and_two_pow_sub_one_eq_mod, pack_mod_signBit]
      have hlt63 : IEEE754.pack IEEE754.binary64 false 0 m < 2 ^ 63 := by
        unfold IEEE754.pack IEEE754.Format.signBit IEEE754.Format.hiddenBit IEEE754.binary64
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.zero_mul]; omega
      exact Nat.mod_eq_of_lt hlt63
    have hge_false : Wasm.f64Ge (Wasm.f64Abs a) 0x3fe0000000000000 = false := by
      change Wasm.f64Le 0x3fe0000000000000 (Wasm.f64Abs a) = false
      rw [ha_pos_eq]
      have hle := f64Le_half_of_exact_frac hm (by omega) (le_refl _) (by decide)
      have habs_id : Wasm.f64Abs (IEEE754.encodeRatio IEEE754.binary64 false m 1 (-1074)).toUInt64 =
          (IEEE754.encodeRatio IEEE754.binary64 false m 1 (-1074)).toUInt64 := by
        rw [← ha_pos_eq]
        unfold Wasm.f64Abs
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_and, Nat.and_assoc]
      rw [habs_id, hd_val] at hle
      rw [hle]
      exact decide_eq_false hlt_half
    rw [ht, hsub, hge_false]
    simp only [Bool.false_eq_true, ↓reduceIte, hd_val, hdiv0, hmod, hlt_half, decide_false,
      Nat.add_zero, beq_self_eq_true, canonicalResult_zero, Float.Model.pack,
      UnpackedFloat.pack, packedZero_eq]
  · -- normal
    rw [hu]
    by_cases he0 : e ≥ 0
    · simp only [he0, ↓reduceIte]
      have ht : Wasm.f64Trunc a = a := by
        unfold Wasm.f64Trunc IEEE754.roundIntegral
        rw [hd]; simp [he0]
      have hsub0 : Wasm.f64Sub a a = 0 := by
        have h1 := f64Sub_agrees a a
        have hsub_can : canonicalResult (Wasm.f64Sub a a) = Wasm.f64Sub a a := by
          unfold Wasm.f64Sub IEEE754.sub IEEE754.add
          have hneg : IEEE754.negate IEEE754.binary64 a.toNat = (a ^^^ 0x8000000000000000).toNat := by
            simp [IEEE754.negate, IEEE754.Format.signBit, IEEE754.binary64, UInt64.toNat_xor]
          rw [hneg]
          rcases decode64 (a ^^^ 0x8000000000000000) with ⟨_, hd', _⟩ | ⟨_, _, hd', _⟩ |
            ⟨_, _, hd', _⟩ | ⟨_, _, _, _, _, hd', _⟩ | ⟨_, _, _, _, _, _, _, _, _, hd', _⟩
          · rw [hd, hd']; exact canonicalResult_canonicalNaN
          · rw [hd, hd']; exact canonicalResult_infinity _
          · rw [hd, hd']; exact canonicalResult_encodeRatio _ _ _ _ (by decide)
          · rw [hd, hd']; exact canonicalResult_encodeRatio _ _ _ _ (by decide)
          · rw [hd, hd']; exact canonicalResult_encodeRatio _ _ _ _ (by decide)
        rw [← hsub_can, h1]
        unfold Float.Model.sub
        rw [unpack_ofBits, hu]
        simp only [UnpackedFloat.sub, min_self, Int.sub_self, Int.toNat_zero,
          decreaseExponent, Nat.shiftLeft_zero]
        unfold UnpackedFloat.normalize
        have hcmp0 : compare (0 : Int) 0 = .eq := rfl
        rw [hcmp0]
        rfl
      have hge_false : Wasm.f64Ge (Wasm.f64Abs 0) 0x3fe0000000000000 = false := by decide
      rw [ht, hsub0, hge_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha, canonicalResult_pack (by omega) (by omega) (.inl (by omega)), ← ha]
    · -- normal with `e < 0`
      simp only [he0, ↓reduceIte]
      set d := 2 ^ (-e).toNat
      have hd_pos : 0 < d := Nat.two_pow_pos _
      set q := m / d
      set r := m % d
      have hq_lt52 : q < 2 ^ 52 := by
        have hd_ge2 : 2 ≤ d := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (-e).toNat := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul1 : q * 2 ≤ q * d := Nat.mul_le_mul_left q hd_ge2
        have hmul2 : q * d ≤ m := by rw [Nat.mul_comm]; exact Nat.mul_div_le m d
        omega
      have hr_lt_d : r < d := Nat.mod_lt m hd_pos
      have hr_lt53 : r < 2 ^ 53 := by
        have : r ≤ m := Nat.mod_le m d; omega
      have hmd : q * d + r = m := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod m d
      have ht : Wasm.f64Trunc a = (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) q 1 0).toUInt64 := by
        unfold Wasm.f64Trunc IEEE754.roundIntegral
        rw [hd]; simp [he0, d, q]
      -- Compute `Wasm.f64Sub a t`: equals `+0` if `r = 0`, else `encodeRatio s.isNeg r 1 e`!
      have hsub_val :
          Wasm.f64Sub a (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) q 1 0).toUInt64 =
            if r = 0 then 0 else (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) r 1 e).toUInt64 := by
        unfold Wasm.f64Sub IEEE754.sub IEEE754.add
        rw [hd]
        by_cases hq0 : q = 0
        · have ht0 : (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) q 1 0).toUInt64 =
              (IEEE754.zero IEEE754.binary64 (signNeg s)).toUInt64 := by
            simp [hq0, IEEE754.encodeRatio]
          rw [ht0, decode_negate_zero_u64 s]
          have hr_eq : r = m := by rw [hq0, Nat.zero_mul, Nat.zero_add] at hmd; exact hmd
          have hr_ne : r ≠ 0 := by omega
          rw [ite_eq_right hr_ne, hr_eq]
          simp only [Nat.zero_mul, IEEE754.signed, Int.ofNat_zero, Int.neg_zero, ite_self, Int.add_zero]
          have hmin : min e (-1074 : Int) = -1074 := min_eq_right helo
          rw [hmin]
          set m' := m * 2 ^ (e - -1074).toNat
          have hm' : 0 < m' := Nat.mul_pos hm (Nat.two_pow_pos _)
          have hne : ((if signNeg s then -(m' : Int) else (m' : Int)) == 0) = false := by
            cases s <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, beq_eq_false_iff_ne] <;> omega
          have habs : (if signNeg s then -(m' : Int) else (m' : Int)).natAbs = m' := by
            cases s <;> simp [signNeg]
          simp only [hne, Bool.false_eq_true, ↓reduceIte, habs]
          rw [show decide ((if signNeg s then -(m' : Int) else (m' : Int)) < 0) = signNeg s by
            cases s <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true]
            · exact decide_eq_true (by omega)
            · exact decide_eq_false (by omega)]
          have hsc := encodeRatio_scale_pow2 (signNeg s) hm e (e - -1074).toNat
          have heeq : e - ((e - -1074).toNat : Int) = -1074 := by omega
          rw [heeq] at hsc; exact hsc
        · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
          have hdec_q := decode_encodeRatio_exact (signNeg s) hqpos (by omega) (by decide) (le_refl _)
          dsimp only at hdec_q
          obtain ⟨mq, eq, hdec_eq, heq_le, hmq_eq⟩ := hdec_q.2.2.2
          have hneg_dec : IEEE754.decode IEEE754.binary64
              (IEEE754.negate IEEE754.binary64
                (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) q 1 0).toUInt64.toNat) =
              .finite (!signNeg s) mq eq := by
            rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt hdec_q.1]
            exact decode_negate_finite hdec_q.1 hdec_eq
          rw [hneg_dec]
          set e_min := min e eq
          have hmag_eq : m * 2 ^ (e - e_min).toNat =
              mq * 2 ^ (eq - e_min).toNat + r * 2 ^ (e - e_min).toNat := by
            have hmq_pow : mq * 2 ^ (eq - e_min).toNat = q * 2 ^ (-e_min).toNat := by
              rw [hmq_eq, Nat.mul_assoc, ← Nat.pow_add]
              congr 2; omega
            have hqd_pow : q * d * 2 ^ (e - e_min).toNat = q * 2 ^ (-e_min).toNat := by
              rw [Nat.mul_assoc, ← Nat.pow_add]
              congr 2; omega
            rw [← hmd, Nat.add_mul, hqd_pow, hmq_pow]
          have hval_eq :
              IEEE754.signed (signNeg s) (m * 2 ^ (e - e_min).toNat) +
              IEEE754.signed (!signNeg s) (mq * 2 ^ (eq - e_min).toNat) =
              IEEE754.signed (signNeg s) (r * 2 ^ (e - e_min).toNat) := by
            rw [hmag_eq]
            cases s <;> simp [signNeg, IEEE754.signed]
          dsimp only
          rw [hval_eq]
          by_cases hr0 : r = 0
          · have hband : (signNeg s && !signNeg s) = false := by cases s <;> rfl
            simp [hr0, IEEE754.signed, IEEE754.encodeRatio, hband, IEEE754.zero, IEEE754.pack]
          · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
            set r' := r * 2 ^ (e - e_min).toNat
            have hr'pos : 0 < r' := Nat.mul_pos hrpos (Nat.two_pow_pos _)
            have hne : (IEEE754.signed (signNeg s) r' == 0) = false := by
              cases s <;> simp only [signNeg, IEEE754.signed, ↓reduceIte, Bool.false_eq_true, beq_eq_false_iff_ne] <;> omega
            have habs : (IEEE754.signed (signNeg s) r').natAbs = r' := by
              cases s <;> simp [signNeg, IEEE754.signed]
            have hlt_s : decide (IEEE754.signed (signNeg s) r' < 0) = signNeg s := by
              cases s <;> simp only [signNeg, IEEE754.signed, ↓reduceIte, Bool.false_eq_true]
              · exact decide_eq_true (by omega)
              · exact decide_eq_false (by omega)
            simp only [hr0, ↓reduceIte, hne, Bool.false_eq_true, habs, hlt_s]
            have hsc := encodeRatio_scale_pow2 (signNeg s) hrpos e (e - e_min).toNat
            have heeq : e - ((e - e_min).toNat : Int) = e_min := by omega
            rw [heeq] at hsc; exact hsc
      -- Now evaluate the `if f64Ge (f64Abs (f64Sub a t)) 0.5` branch!
      rw [ht, hsub_val]
      have hcond :
          Wasm.f64Ge (Wasm.f64Abs (if r = 0 then 0 else
            (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) r 1 e).toUInt64)) 0x3fe0000000000000 =
          decide (2 * r ≥ d) := by
        by_cases hr0 : r = 0
        · have h1 : ¬ (2 * r ≥ d) := by omega
          rw [ite_eq_left hr0, decide_eq_false h1]; decide
        · simp only [hr0, ↓reduceIte]
          have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have habs_eq : Wasm.f64Abs (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) r 1 e).toUInt64 =
              Wasm.f64Abs (IEEE754.encodeRatio IEEE754.binary64 false r 1 e).toUInt64 := by
            have hdec_s := decode_encodeRatio_exact (signNeg s) hrpos hr_lt53 helo (by omega)
            have hdec_f := decode_encodeRatio_exact false hrpos hr_lt53 helo (by omega)
            dsimp only at hdec_s hdec_f
            apply UInt64.toNat_inj.mp
            unfold Wasm.f64Abs
            rw [UInt64.toNat_and, UInt64.toNat_and, toUInt64_toNat_eq, toUInt64_toNat_eq,
              Nat.mod_eq_of_lt hdec_s.1, Nat.mod_eq_of_lt hdec_f.1]
            have hmask : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := by decide
            rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
              encodeRatio_mod_signBit]
          unfold Wasm.f64Ge
          rw [habs_eq]
          exact f64Le_half_of_exact_frac hrpos hr_lt53 helo (by omega)
      rw [hcond]
      by_cases hup : 2 * r ≥ d
      · simp only [hup, decide_true, ↓reduceIte]
        have hcs : Wasm.f64Copysign 0x3ff0000000000000 a =
            (IEEE754.pack IEEE754.binary64 (signNeg s) 1023 0).toUInt64 := by
          unfold Wasm.f64Copysign
          apply UInt64.toNat_inj.mp
          rw [ha, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and,
            toUInt64_toNat_eq, toUInt64_toNat_eq,
            Nat.mod_eq_of_lt (pack_lt_u64 (signNeg s) (by omega) (by omega)),
            Nat.mod_eq_of_lt (pack_lt_u64 (signNeg s) (by decide) (by decide))]
          have h1 : (0x3ff0000000000000 &&& 0x7fffffffffffffff : UInt64).toNat = 1023 * 2 ^ 52 := by decide
          have hmask : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
          have hand : IEEE754.pack IEEE754.binary64 (signNeg s) (e + 1075).toNat (m - 2 ^ 52) &&& 2 ^ 63 =
              if signNeg s then 2 ^ 63 else 0 := by
            have hf := pack_fields (signNeg s) (by omega : (e + 1075).toNat < 2048) (by omega : m - 2 ^ 52 < 2 ^ 52)
            dsimp only at hf
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_and, Nat.testBit_two_pow]
            by_cases hi : i = 63
            · subst hi
              simp only [decide_true, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
              have hsign_eq : (IEEE754.pack IEEE754.binary64 (signNeg s) (e + 1075).toNat (m - 2 ^ 52) / 2 ^ 63 % 2 == 1) = signNeg s := hf.1
              cases s
              · simp only [signNeg, ↓reduceIte]
                exact beq_iff_eq.mp hsign_eq |> decide_eq_true
              · simp only [signNeg, Bool.false_eq_true, ↓reduceIte]
                exact decide_eq_false (beq_eq_false_iff_ne.mp hsign_eq)
            · have hne : decide (63 = i) = false := decide_eq_false (by omega)
              rw [hne, Bool.and_false]
              cases s
              · simp only [signNeg, ↓reduceIte, Nat.testBit_two_pow, hne]
              · simp only [signNeg, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
          change (0x3ff0000000000000 &&& 0x7fffffffffffffff : UInt64).toNat |||
              (IEEE754.pack IEEE754.binary64 (signNeg s) (e + 1075).toNat (m - 2 ^ 52) &&&
                (0x8000000000000000 : UInt64).toNat) = _
          rw [h1, hmask, hand]
          unfold IEEE754.pack IEEE754.Format.signBit IEEE754.Format.hiddenBit IEEE754.binary64
          cases s <;> decide
        rw [hcs]
        -- Add `t = ±q` and `±1.0` to get `encodeRatio (signNeg s) (q + 1) 1 0`
        have hadd_eq :
            canonicalResult (Wasm.f64Add
              (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) q 1 0).toUInt64
              (IEEE754.pack IEEE754.binary64 (signNeg s) 1023 0).toUInt64) =
            (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) (q + 1) 1 0).toUInt64 := by
          unfold Wasm.f64Add IEEE754.add
          rw [decode_one_u64 s]
          by_cases hq0 : q = 0
          · have ht0 : IEEE754.decode IEEE754.binary64
                (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) q 1 0).toUInt64.toNat =
                .finite (signNeg s) 0 (-1074) := by
              rw [hq0]; simpa [IEEE754.encodeRatio] using decode_zero_u64 s
            rw [ht0, hq0, Nat.zero_add]
            rw [canonicalResult_encodeRatio _ _ _ _ (by decide)]
            have hmin : min (-1074 : Int) (-52 : Int) = -1074 := by decide
            rw [hmin]
            simp only [Nat.zero_mul, IEEE754.signed, Int.ofNat_zero, Int.neg_zero, ite_self, Int.zero_add]
            have hpow_eq : (2 ^ 52 : Nat) * 2 ^ ((-52 : Int) - -1074).toNat = 1 * 2 ^ (1074 : Nat) := by
              rw [Nat.one_mul, ← Nat.pow_add]; congr 1
            rw [hpow_eq]
            have hpos1074 : 0 < 1 * 2 ^ (1074 : Nat) := one_mul_two_pow_pos 1074
            have hne : ((if signNeg s then -((1 * 2 ^ (1074 : Nat) : Nat) : Int) else ((1 * 2 ^ (1074 : Nat) : Nat) : Int)) == 0) = false := by
              cases s <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, beq_eq_false_iff_ne]
              · exact Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos1074))
              · exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos1074)
            have habs : (if signNeg s then -((1 * 2 ^ (1074 : Nat) : Nat) : Int) else ((1 * 2 ^ (1074 : Nat) : Nat) : Int)).natAbs = 1 * 2 ^ (1074 : Nat) := by
              cases s <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, Int.natAbs_neg, Int.natAbs_natCast]
            have hlt_s : decide ((if signNeg s then -((1 * 2 ^ (1074 : Nat) : Nat) : Int) else ((1 * 2 ^ (1074 : Nat) : Nat) : Int)) < 0) = signNeg s := by
              cases s <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true]
              · exact decide_eq_true (neg_int_lt_zero hpos1074)
              · exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
            rw [hne, ite_eq_right Bool.false_ne_true, habs, hlt_s]
            exact encodeRatio_scale_pow2 (signNeg s) (by decide : 0 < 1) 0 1074
          · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
            have hdec_q := decode_encodeRatio_exact (signNeg s) hqpos (by omega) (by decide) (le_refl _)
            dsimp only at hdec_q
            obtain ⟨mq, eq, hdec_eq, heq_le, hmq_eq⟩ := hdec_q.2.2.2
            have hmod_bq : (IEEE754.encodeRatio IEEE754.binary64 (signNeg s) q 1 0).toUInt64.toNat =
                IEEE754.encodeRatio IEEE754.binary64 (signNeg s) q 1 0 := by
              rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt hdec_q.1]
            rw [hmod_bq, hdec_eq, canonicalResult_encodeRatio _ _ _ _ (by decide)]
            set em := min eq (-52 : Int)
            have hsum_mag : mq * 2 ^ (eq - em).toNat + 2 ^ 52 * 2 ^ (-52 - em).toNat =
                (q + 1) * 2 ^ (-em).toNat := by
              have h1 : mq * 2 ^ (eq - em).toNat = q * 2 ^ (-em).toNat := by
                rw [hmq_eq, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
              have h2 : 2 ^ 52 * 2 ^ (-52 - em).toNat = 1 * 2 ^ (-em).toNat := by
                rw [Nat.one_mul, ← Nat.pow_add]; congr 1; omega
              rw [h1, h2, ← Nat.add_mul]
            have hval : IEEE754.signed (signNeg s) (mq * 2 ^ (eq - em).toNat) +
                IEEE754.signed (signNeg s) (2 ^ 52 * 2 ^ (-52 - em).toNat) =
                IEEE754.signed (signNeg s) ((q + 1) * 2 ^ (-em).toNat) := by
              rw [← hsum_mag]
              cases s
              · simp [signNeg, IEEE754.signed]; omega
              · simp [signNeg, IEEE754.signed]
            rw [hval]
            set tot := (q + 1) * 2 ^ (-em).toNat
            have htot : 0 < tot := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
            have hne : (IEEE754.signed (signNeg s) tot == 0) = false := by
              cases s <;> simp only [signNeg, IEEE754.signed, ↓reduceIte, Bool.false_eq_true, beq_eq_false_iff_ne]
              · exact Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.ne_of_gt htot))
              · exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt htot)
            have habs : (IEEE754.signed (signNeg s) tot).natAbs = tot := by
              cases s <;> simp [signNeg, IEEE754.signed]
            have hlt_s : decide (IEEE754.signed (signNeg s) tot < 0) = signNeg s := by
              cases s <;> simp only [signNeg, IEEE754.signed, ↓reduceIte, Bool.false_eq_true]
              · exact decide_eq_true (neg_int_lt_zero htot)
              · exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
            rw [hne, ite_eq_right Bool.false_ne_true, habs, hlt_s]
            have hsc := encodeRatio_scale_pow2 (signNeg s) (by omega : 0 < q + 1) 0 (-em).toNat
            have heeq : (0 : Int) - ((-em).toNat : Int) = em := by omega
            rw [heeq] at hsc; exact hsc
        rw [hadd_eq]
        have hq1_ne : (q + 1 == 0) = false := by simp
        simp only [hq1_ne, Bool.false_eq_true, ↓reduceIte]
        unfold Float.Model.ofInt UnpackedFloat.ofInt
        rw [pack_normalize_eq_encodeRatio]
        have hq1_pos : 0 < q + 1 := Nat.succ_pos q
        have hne : (s.apply ((q + 1 : Nat) : Int) == 0) = false := by
          cases s <;> simp only [Sign.apply, beq_eq_false_iff_ne]
          · exact Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hq1_pos))
          · exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt hq1_pos)
        have hlt_s : decide (s.apply ((q + 1 : Nat) : Int) < 0) = signNeg s := by
          cases s <;> simp only [Sign.apply, signNeg]
          · exact decide_eq_true (by omega)
          · exact decide_eq_false (by omega)
        have habs : (s.apply ((q + 1 : Nat) : Int)).natAbs = q + 1 := by
          cases s <;> simp only [Sign.apply] <;> omega
        rw [hne, ite_eq_right Bool.false_ne_true, hlt_s, habs]
      · simp only [hup, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [canonicalResult_encodeRatio _ _ _ _ (by decide)]
        by_cases hq0 : q = 0
        · simp [hq0, IEEE754.encodeRatio, Float.Model.pack, UnpackedFloat.pack, packedZero_eq]
        · simp only [beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte]
          unfold Float.Model.ofInt UnpackedFloat.ofInt
          rw [pack_normalize_eq_encodeRatio]
          have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
          have hne : (s.apply (q : Int) == 0) = false := by
            cases s <;> simp only [Sign.apply, beq_eq_false_iff_ne]
            · exact Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hq0)
            · exact Int.natCast_ne_zero.mpr hq0
          have hlt_s : decide (s.apply (q : Int) < 0) = signNeg s := by
            cases s <;> simp only [Sign.apply, signNeg]
            · exact decide_eq_true (by omega)
            · exact decide_eq_false (by omega)
          have habs : (s.apply (q : Int)).natAbs = q := by
            cases s <;> simp only [Sign.apply] <;> omega
          rw [hne, ite_eq_right Bool.false_ne_true, hlt_s, habs]

/-- `Float.round`: `floatRoundBits` agrees with `FloatPrimitives.integral true`. -/
theorem agrees_round : Agrees .round := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.f64 (floatRoundBits x)) =
    some (Wasm.Value.f64 (FloatPrimitives.integral true ⟨x⟩).val)
  congr 2
  exact f64Round_agrees x

/-! ## 6. IEEE-754 Comparisons (`Float.beq`, `Float.decLt`, `Float.decLe`) -/

private theorem int_compare_lt {a b : Int} (h : a < b) : compare a b = .lt := by
  change compareOfLessAndEq a b = .lt
  unfold compareOfLessAndEq
  simp [h]

private theorem int_compare_eq {a b : Int} (h : a = b) : compare a b = .eq := by
  change compareOfLessAndEq a b = .eq
  unfold compareOfLessAndEq
  simp [h]

private theorem int_compare_gt {a b : Int} (h : b < a) : compare a b = .gt := by
  change compareOfLessAndEq a b = .gt
  unfold compareOfLessAndEq
  simp [show ¬ (a < b) by omega, show ¬ (a = b) by omega]

private theorem nat_compare_swap (a b : Nat) : (compare a b).swap = compare b a := by
  by_cases hlt : a < b
  · rw [nat_compare_lt hlt, nat_compare_gt hlt]; rfl
  · by_cases heq : a = b
    · rw [nat_compare_eq heq, nat_compare_eq heq.symm]; rfl
    · have hgt : b < a := by omega
      rw [nat_compare_gt hgt, nat_compare_lt hgt]; rfl

private theorem pack_u64_toNat (neg : Bool) {exp frac : Nat}
    (hexp : exp < 2048) (hfrac : frac < 2 ^ 52) :
    (IEEE754.pack IEEE754.binary64 neg exp frac).toUInt64.toNat =
      (if neg then 2 ^ 63 else 0) + exp * 2 ^ 52 + frac := by
  rw [toUInt64_toNat_eq, Nat.mod_eq_of_lt (pack_lt_u64 neg hexp hfrac)]
  unfold IEEE754.pack
  rw [binary64_constants.2.2.2.1, binary64_constants.2.2.2.2.1]

private theorem finite_mag_compare {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (h1 : (0 < m₁ ∧ m₁ < 2 ^ 52 ∧ e₁ = -1074) ∨ (2 ^ 52 ≤ m₁ ∧ m₁ < 2 ^ 53 ∧ -1074 ≤ e₁ ∧ e₁ ≤ 971))
    (h2 : (0 < m₂ ∧ m₂ < 2 ^ 52 ∧ e₂ = -1074) ∨ (2 ^ 52 ≤ m₂ ∧ m₂ < 2 ^ 53 ∧ -1074 ≤ e₂ ∧ e₂ ≤ 971)) :
    let mag := fun (m : Nat) (e : Int) =>
      if m < 2 ^ 52 then m else (e + 1075).toNat * 2 ^ 52 + (m - 2 ^ 52)
    (compare e₁ e₂).then (compare m₁ m₂) = compare (mag m₁ e₁) (mag m₂ e₂) := by
  dsimp only
  rcases h1 with ⟨hm1_pos, hm1_lt, he1⟩ | ⟨hm1_lo, hm1_hi, he1_lo, he1_hi⟩ <;>
  rcases h2 with ⟨hm2_pos, hm2_lt, he2⟩ | ⟨hm2_lo, hm2_hi, he2_lo, he2_hi⟩
  · subst he1; subst he2
    simp only [hm1_lt, hm2_lt, ↓reduceIte, int_compare_eq rfl, Ordering.then]
  · subst he1
    have hns : ¬ (m₂ < 2 ^ 52) := by omega
    simp only [hm1_lt, hns, ↓reduceIte]
    have hlt_mag : m₁ < (e₂ + 1075).toNat * 2 ^ 52 + (m₂ - 2 ^ 52) := by
      have hge1 : 1 ≤ (e₂ + 1075).toNat := by omega
      have hmul : 1 * 2 ^ 52 ≤ (e₂ + 1075).toNat * 2 ^ 52 := Nat.mul_le_mul_right _ hge1
      omega
    rw [nat_compare_lt hlt_mag]
    by_cases he : e₂ = -1074
    · subst he; rw [int_compare_eq rfl, Ordering.then, nat_compare_lt (by omega)]
    · rw [int_compare_lt (by omega)]; rfl
  · subst he2
    have hns : ¬ (m₁ < 2 ^ 52) := by omega
    simp only [hns, hm2_lt, ↓reduceIte]
    have hgt_mag : m₂ < (e₁ + 1075).toNat * 2 ^ 52 + (m₁ - 2 ^ 52) := by
      have hge1 : 1 ≤ (e₁ + 1075).toNat := by omega
      have hmul : 1 * 2 ^ 52 ≤ (e₁ + 1075).toNat * 2 ^ 52 := Nat.mul_le_mul_right _ hge1
      omega
    rw [nat_compare_gt hgt_mag]
    by_cases he : e₁ = -1074
    · subst he; rw [int_compare_eq rfl, Ordering.then, nat_compare_gt (by omega)]
    · rw [int_compare_gt (by omega)]; rfl
  · have hns1 : ¬ (m₁ < 2 ^ 52) := by omega
    have hns2 : ¬ (m₂ < 2 ^ 52) := by omega
    simp only [hns1, hns2, ↓reduceIte]
    by_cases he_lt : e₁ < e₂
    · rw [int_compare_lt he_lt]
      have hle : (e₁ + 1075).toNat + 1 ≤ (e₂ + 1075).toNat := by omega
      have hmul : ((e₁ + 1075).toNat + 1) * 2 ^ 52 ≤ (e₂ + 1075).toNat * 2 ^ 52 :=
        Nat.mul_le_mul_right _ hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact (nat_compare_lt (by omega)).symm
    · by_cases he_eq : e₁ = e₂
      · subst he_eq
        rw [int_compare_eq rfl, Ordering.then]
        by_cases hm_lt : m₁ < m₂
        · rw [nat_compare_lt hm_lt, nat_compare_lt (by omega)]
        · by_cases hm_eq : m₁ = m₂
          · subst hm_eq; rw [nat_compare_eq rfl, nat_compare_eq rfl]
          · rw [nat_compare_gt (by omega), nat_compare_gt (by omega)]
      · have he_gt : e₂ < e₁ := by omega
        rw [int_compare_gt he_gt]
        have hle : (e₂ + 1075).toNat + 1 ≤ (e₁ + 1075).toNat := by omega
        have hmul : ((e₂ + 1075).toNat + 1) * 2 ^ 52 ≤ (e₁ + 1075).toNat * 2 ^ 52 :=
          Nat.mul_le_mul_right _ hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        exact (nat_compare_gt (by omega)).symm

private def bitsCompare (sa sb : Sign) (ma mb : Nat) : Ordering :=
  if ma = 0 ∧ mb = 0 then .eq
  else if sa ≠ sb then if signNeg sa then .lt else .gt
  else if signNeg sa then compare mb ma
  else compare ma mb

private theorem nonNaN_view (a : UInt64)
    (hnotnan : IEEE754.isNaN IEEE754.binary64 a.toNat = false) :
    ∃ (s : Sign) (mag : Nat),
      mag ≤ 2047 * 2 ^ 52 ∧
      a.toNat = (if signNeg s then 2 ^ 63 else 0) + mag ∧
      IEEE754.isZero IEEE754.binary64 a.toNat = decide (mag = 0) ∧
      ((mag = 2047 * 2 ^ 52 ∧ UnpackedFloat.unpack .binary64 a.toBitVec = .infinity s) ∨
       (mag = 0 ∧ UnpackedFloat.unpack .binary64 a.toBitVec = .zero s) ∨
       (0 < mag ∧ mag < 2047 * 2 ^ 52 ∧
         ∃ (m : Nat) (e : Int) (hm : 0 < m),
           UnpackedFloat.unpack .binary64 a.toBitVec = .finite s m e hm ∧
           ((0 < m ∧ m < 2 ^ 52 ∧ e = -1074) ∨
            (2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971)) ∧
           mag = if m < 2 ^ 52 then m else (e + 1075).toNat * 2 ^ 52 + (m - 2 ^ 52))) := by
  rcases decode64 a with ⟨_, _, hnan⟩ | ⟨s, hu, _, ha⟩ | ⟨s, hu, _, ha⟩ |
    ⟨s, m, hm, hlt, hu, _, ha⟩ | ⟨s, m, e, hm, hlo, hhi, helo, hehi, hu, _, ha⟩
  · rw [hnan] at hnotnan; cases hnotnan
  · refine ⟨s, 2047 * 2 ^ 52, le_refl _, ?_, ?_, .inl ⟨rfl, hu⟩⟩
    · rw [ha]; unfold IEEE754.infinity; rw [binary64_constants.2.2.2.2.2.1,
        pack_u64_toNat _ (by decide) (by decide), Nat.add_zero]
    · rw [ha]; unfold IEEE754.isZero IEEE754.infinity
      rw [binary64_constants.2.2.2.2.2.1, pack_u64_toNat _ (by decide) (by decide),
        binary64_constants.2.2.2.1]
      cases s <;> decide
  · refine ⟨s, 0, by decide, ?_, ?_, .inr (.inl ⟨rfl, hu⟩)⟩
    · rw [ha]; unfold IEEE754.zero; rw [pack_u64_toNat _ (by decide) (by decide),
        Nat.zero_mul, Nat.add_zero]
    · rw [ha]; unfold IEEE754.isZero IEEE754.zero
      rw [pack_u64_toNat _ (by decide) (by decide), binary64_constants.2.2.2.1]
      cases s <;> decide
  · refine ⟨s, m, by omega, ?_, ?_, .inr (.inr ⟨hm, by omega, m, -1074, hm, hu,
        .inl ⟨hm, hlt, rfl⟩, by simp only [hlt, ↓reduceIte]⟩)⟩
    · rw [ha, pack_u64_toNat _ (by decide) hlt, Nat.zero_mul, Nat.add_zero]
    · rw [ha, pack_u64_toNat _ (by decide) hlt]
      unfold IEEE754.isZero
      rw [binary64_constants.2.2.2.1]
      have hne : m ≠ 0 := Nat.ne_of_gt hm
      rw [decide_eq_false hne]
      cases s <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, Nat.zero_mul, Nat.zero_add,
        Nat.add_zero, beq_eq_false_iff_ne]
      · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact hne
      · rw [Nat.mod_eq_of_lt (by omega)]; exact hne
  · set mag := (e + 1075).toNat * 2 ^ 52 + (m - 2 ^ 52)
    have hmag_pos : 0 < mag := by
      have hge1 : 1 ≤ (e + 1075).toNat := by omega
      have hmul : 1 * 2 ^ 52 ≤ (e + 1075).toNat * 2 ^ 52 := Nat.mul_le_mul_right _ hge1
      omega
    have hmag_lt : mag < 2047 * 2 ^ 52 := by
      have hle : (e + 1075).toNat ≤ 2046 := by omega
      have hmul : (e + 1075).toNat * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ hle
      omega
    have hns : ¬ (m < 2 ^ 52) := by omega
    refine ⟨s, mag, by omega, ?_, ?_, .inr (.inr ⟨hmag_pos, hmag_lt, m, e, hm, hu,
        .inr ⟨hlo, hhi, helo, hehi⟩, by simp only [hns, ↓reduceIte, mag]⟩)⟩
    · rw [ha, pack_u64_toNat _ (by omega) (by omega), Nat.add_assoc]
    · rw [ha, pack_u64_toNat _ (by omega) (by omega), Nat.add_assoc]
      unfold IEEE754.isZero
      rw [binary64_constants.2.2.2.1]
      have hne : mag ≠ 0 := Nat.ne_of_gt hmag_pos
      rw [decide_eq_false hne]
      cases s <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, beq_eq_false_iff_ne]
      · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact hne
      · rw [Nat.mod_eq_of_lt (by omega)]; exact hne

private theorem unpacked_compare_eq_bitsCompare {a b : UInt64}
    (ha_nn : IEEE754.isNaN IEEE754.binary64 a.toNat = false)
    (hb_nn : IEEE754.isNaN IEEE754.binary64 b.toNat = false) :
    ∃ (sa sb : Sign) (ma mb : Nat),
      ma ≤ 2047 * 2 ^ 52 ∧ mb ≤ 2047 * 2 ^ 52 ∧
      a.toNat = (if signNeg sa then 2 ^ 63 else 0) + ma ∧
      b.toNat = (if signNeg sb then 2 ^ 63 else 0) + mb ∧
      IEEE754.isZero IEEE754.binary64 a.toNat = decide (ma = 0) ∧
      IEEE754.isZero IEEE754.binary64 b.toNat = decide (mb = 0) ∧
      (UnpackedFloat.unpack .binary64 a.toBitVec).compare
        (UnpackedFloat.unpack .binary64 b.toBitVec) = some (bitsCompare sa sb ma mb) := by
  obtain ⟨sa, ma, hma_le, ha_eq, ha_z, ha_cls⟩ := nonNaN_view a ha_nn
  obtain ⟨sb, mb, hmb_le, hb_eq, hb_z, hb_cls⟩ := nonNaN_view b hb_nn
  refine ⟨sa, sb, ma, mb, hma_le, hmb_le, ha_eq, hb_eq, ha_z, hb_z, ?_⟩
  rcases ha_cls with ⟨hma_inf, hua⟩ | ⟨hma_0, hua⟩ | ⟨hma_pos, hma_lt, m₁, e₁, hm₁, hua, h1, hmag1⟩ <;>
  rcases hb_cls with ⟨hmb_inf, hub⟩ | ⟨hmb_0, hub⟩ | ⟨hmb_pos, hmb_lt, m₂, e₂, hm₂, hub, h2, hmag2⟩
  · -- inf vs inf
    rw [hua, hub, hma_inf, hmb_inf]
    unfold UnpackedFloat.compare bitsCompare
    cases sa <;> cases sb <;> decide
  · -- inf vs zero
    rw [hua, hub, hma_inf, hmb_0]
    unfold UnpackedFloat.compare bitsCompare
    cases sa <;> cases sb <;> decide
  · -- inf vs finite
    rw [hua, hub, hma_inf]
    unfold UnpackedFloat.compare bitsCompare
    rw [ite_eq_right (show ¬ (2047 * 2 ^ 52 = 0 ∧ mb = 0) by omega)]
    cases sa <;> cases sb <;> simp only [signNeg, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, Bool.false_eq_true]
    · rw [nat_compare_lt hmb_lt]
    · rw [nat_compare_gt hmb_lt]
  · -- zero vs inf
    rw [hua, hub, hma_0, hmb_inf]
    unfold UnpackedFloat.compare bitsCompare
    cases sa <;> cases sb <;> decide
  · -- zero vs zero
    rw [hua, hub, hma_0, hmb_0]
    rfl
  · -- zero vs finite
    rw [hua, hub, hma_0]
    unfold UnpackedFloat.compare bitsCompare
    rw [ite_eq_right (show ¬ (0 = 0 ∧ mb = 0) by omega)]
    cases sa <;> cases sb <;> simp only [signNeg, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, Bool.false_eq_true]
    · rw [nat_compare_gt hmb_pos]
    · rw [nat_compare_lt hmb_pos]
  · -- finite vs inf
    rw [hua, hub, hmb_inf]
    unfold UnpackedFloat.compare bitsCompare
    rw [ite_eq_right (show ¬ (ma = 0 ∧ 2047 * 2 ^ 52 = 0) by omega)]
    cases sa <;> cases sb <;> simp only [signNeg, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, Bool.false_eq_true]
    · rw [nat_compare_gt hma_lt]
    · rw [nat_compare_lt hma_lt]
  · -- finite vs zero
    rw [hua, hub, hmb_0]
    unfold UnpackedFloat.compare bitsCompare
    rw [ite_eq_right (show ¬ (ma = 0 ∧ 0 = 0) by omega)]
    cases sa <;> cases sb <;> simp only [signNeg, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, Bool.false_eq_true]
    · rw [nat_compare_lt hma_pos]
    · rw [nat_compare_gt hma_pos]
  · -- finite vs finite
    rw [hua, hub]
    unfold UnpackedFloat.compare bitsCompare
    have hnz : ¬ (ma = 0 ∧ mb = 0) := by omega
    have hfc := finite_mag_compare h1 h2
    dsimp only at hfc
    rw [← hmag1, ← hmag2] at hfc
    cases sa <;> cases sb <;> simp only [signNeg, hnz, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, Bool.false_eq_true]
    · rw [hfc, nat_compare_swap]
    · rw [hfc]

private theorem f64Eq_agrees (a b : UInt64) :
    Wasm.f64Eq a b = Float.Model.beq (.ofBits a) (.ofBits b) := by
  unfold Wasm.f64Eq IEEE754.eq Float.Model.beq UnpackedFloat.beq
  rw [unpack_ofBits, unpack_ofBits]
  by_cases hna : IEEE754.isNaN IEEE754.binary64 a.toNat = true
  · rcases decode64 a with ⟨hua, _, _⟩ | ⟨_, _, hd, _⟩ | ⟨_, _, hd, _⟩ |
      ⟨_, _, _, _, _, hd, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hd, _⟩
    · rw [hna, hua]; rfl
    all_goals simp [IEEE754.isNaN, hd] at hna
  · have ha_nn : IEEE754.isNaN IEEE754.binary64 a.toNat = false := Bool.eq_false_iff.mpr hna
    by_cases hnb : IEEE754.isNaN IEEE754.binary64 b.toNat = true
    · rcases decode64 b with ⟨hub, _, _⟩ | ⟨_, _, hd, _⟩ | ⟨_, _, hd, _⟩ |
        ⟨_, _, _, _, _, hd, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hd, _⟩
      · rw [ha_nn, hnb, hub]; cases UnpackedFloat.unpack .binary64 a.toBitVec <;> rfl
      all_goals simp [IEEE754.isNaN, hd] at hnb
    · have hb_nn : IEEE754.isNaN IEEE754.binary64 b.toNat = false := Bool.eq_false_iff.mpr hnb
      obtain ⟨sa, sb, ma, mb, hma_le, hmb_le, ha_eq, hb_eq, ha_z, hb_z, hcmp⟩ :=
        unpacked_compare_eq_bitsCompare ha_nn hb_nn
      rw [ha_nn, hb_nn, ha_z, hb_z, hcmp, ha_eq, hb_eq]
      simp only [Bool.not_false, Bool.true_and]
      unfold bitsCompare
      by_cases hz : ma = 0 ∧ mb = 0
      · simp [hz.1, hz.2]
      · simp only [hz, ↓reduceIte]
        have hbz : (decide (ma = 0) && decide (mb = 0)) = false := by
          by_cases h1 : ma = 0
          · have h2 : mb ≠ 0 := fun h => hz ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        rw [hbz, Bool.or_false]
        cases sa <;> cases sb <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, Nat.zero_add,
          ne_eq, not_true_eq_false]
        · by_cases heq : ma = mb
          · subst heq; rw [nat_compare_eq rfl]; simp
          · rw [show (2 ^ 63 + ma == 2 ^ 63 + mb) = false from beq_false_of_ne (by omega)]
            by_cases hlt : mb < ma
            · rw [nat_compare_lt hlt]; rfl
            · rw [nat_compare_gt (by omega)]; rfl
        · rw [show (2 ^ 63 + ma == mb) = false from beq_false_of_ne (by omega)]; rfl
        · rw [show (ma == 2 ^ 63 + mb) = false from beq_false_of_ne (by omega)]; rfl
        · by_cases heq : ma = mb
          · subst heq; rw [nat_compare_eq rfl]; simp
          · rw [show (ma == mb) = false from beq_false_of_ne heq]
            by_cases hlt : ma < mb
            · rw [nat_compare_lt hlt]; rfl
            · rw [nat_compare_gt (by omega)]; rfl

private theorem f64Lt_agrees (a b : UInt64) :
    Wasm.f64Lt a b = Float.Model.lt (.ofBits a) (.ofBits b) := by
  unfold Wasm.f64Lt IEEE754.lt Float.Model.lt UnpackedFloat.lt
  rw [unpack_ofBits, unpack_ofBits]
  by_cases hna : IEEE754.isNaN IEEE754.binary64 a.toNat = true
  · rcases decode64 a with ⟨hua, _, _⟩ | ⟨_, _, hd, _⟩ | ⟨_, _, hd, _⟩ |
      ⟨_, _, _, _, _, hd, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hd, _⟩
    · rw [hna, hua]; rfl
    all_goals simp [IEEE754.isNaN, hd] at hna
  · have ha_nn : IEEE754.isNaN IEEE754.binary64 a.toNat = false := Bool.eq_false_iff.mpr hna
    by_cases hnb : IEEE754.isNaN IEEE754.binary64 b.toNat = true
    · rcases decode64 b with ⟨hub, _, _⟩ | ⟨_, _, hd, _⟩ | ⟨_, _, hd, _⟩ |
        ⟨_, _, _, _, _, hd, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hd, _⟩
      · rw [ha_nn, hnb, hub]; cases UnpackedFloat.unpack .binary64 a.toBitVec <;> rfl
      all_goals simp [IEEE754.isNaN, hd] at hnb
    · have hb_nn : IEEE754.isNaN IEEE754.binary64 b.toNat = false := Bool.eq_false_iff.mpr hnb
      obtain ⟨sa, sb, ma, mb, hma_le, hmb_le, ha_eq, hb_eq, ha_z, hb_z, hcmp⟩ :=
        unpacked_compare_eq_bitsCompare ha_nn hb_nn
      rw [ha_nn, hb_nn, ha_z, hb_z, hcmp]
      dsimp only
      rw [binary64_constants.2.2.2.1, ha_eq, hb_eq]
      unfold bitsCompare
      by_cases hz : ma = 0 ∧ mb = 0
      · simp [hz.1, hz.2]
      · simp only [hz, ↓reduceIte]
        have hbz : (decide (ma = 0) && decide (mb = 0)) = false := by
          by_cases h1 : ma = 0
          · have h2 : mb ≠ 0 := fun h => hz ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        simp only [hbz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        cases sa <;> cases sb <;> simp only [signNeg, ↓reduceIte, Bool.false_eq_true, Nat.zero_add,
          ne_eq, not_true_eq_false]
        · have hge1 : 2 ^ 63 + ma ≥ 2 ^ 63 := by omega
          have hge2 : 2 ^ 63 + mb ≥ 2 ^ 63 := by omega
          simp only [hge1, hge2, decide_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : mb < ma
          · rw [nat_compare_lt hlt, decide_eq_true (by omega)]; rfl
          · rw [decide_eq_false (by omega)]
            by_cases heq : mb = ma
            · rw [nat_compare_eq heq]; rfl
            · rw [nat_compare_gt (by omega)]; rfl
        · have hge1 : 2 ^ 63 + ma ≥ 2 ^ 63 := by omega
          have hge2 : ¬ (mb ≥ 2 ^ 63) := by omega
          simp only [hge1, hge2, decide_true, decide_false, Bool.true_bne, Bool.not_false, ↓reduceIte]
          rfl
        · have hge1 : ¬ (ma ≥ 2 ^ 63) := by omega
          have hge2 : 2 ^ 63 + mb ≥ 2 ^ 63 := by omega
          simp only [hge1, hge2, decide_true, decide_false, Bool.false_bne, ↓reduceIte]
          rfl
        · have hge1 : ¬ (ma ≥ 2 ^ 63) := by omega
          have hge2 : ¬ (mb ≥ 2 ^ 63) := by omega
          simp only [hge1, hge2, decide_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : ma < mb
          · rw [nat_compare_lt hlt, decide_eq_true hlt]; rfl
          · rw [decide_eq_false hlt]
            by_cases heq : ma = mb
            · rw [nat_compare_eq heq]; rfl
            · rw [nat_compare_gt (by omega)]; rfl

private theorem f64Le_agrees (a b : UInt64) :
    Wasm.f64Le a b = Float.Model.le (.ofBits a) (.ofBits b) := by
  have hle : Wasm.f64Le a b = (Wasm.f64Lt a b || Wasm.f64Eq a b) := rfl
  rw [hle, f64Lt_agrees, f64Eq_agrees]
  unfold Float.Model.lt Float.Model.beq Float.Model.le UnpackedFloat.lt UnpackedFloat.beq UnpackedFloat.le
  cases (Float.Model.ofBits a).unpack.compare (Float.Model.ofBits b).unpack with
  | none => rfl
  | some o => cases o <;> rfl

/-- `Float.beq`: `Wasm.f64Eq` agrees with `Float.Model.beq`. -/
theorem agrees_beq : Agrees .beq := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.i32 (if Wasm.f64Eq x y then 1 else 0)) =
    some (Wasm.Value.i32 (UInt32.ofNat (if Float.Model.beq (.ofBits x) (.ofBits y) then (1 : UInt8) else 0).toNat))
  rw [f64Eq_agrees]
  cases Float.Model.beq (.ofBits x) (.ofBits y) <;> rfl

/-- `Float.decLt`: `Wasm.f64Lt` agrees with `Float.Model.lt`. -/
theorem agrees_decLt : Agrees .decLt := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.i32 (if Wasm.f64Lt x y then 1 else 0)) =
    some (Wasm.Value.i32 (UInt32.ofNat (if Float.Model.lt (.ofBits x) (.ofBits y) then (1 : UInt8) else 0).toNat))
  rw [f64Lt_agrees]
  cases Float.Model.lt (.ofBits x) (.ofBits y) <;> rfl

/-- `Float.decLe`: `Wasm.f64Le` agrees with `Float.Model.le`. -/
theorem agrees_decLe : Agrees .decLe := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [Fir.LeanIR.FloatPrimitives.find_entry]
  change some (Wasm.Value.i32 (if Wasm.f64Le x y then 1 else 0)) =
    some (Wasm.Value.i32 (UInt32.ofNat (if Float.Model.le (.ofBits x) (.ofBits y) then (1 : UInt8) else 0).toNat))
  rw [f64Le_agrees]
  cases Float.Model.le (.ofBits x) (.ofBits y) <;> rfl

/-! ## 7. Complete Agreement Across All 16 Registered Float Primitives -/

/-- All nine mathematical IEEE-754 binary64 arithmetic, rounding, and conversion
operations proved in this module. -/
def NumericArith (op : FloatPrimitives.Op) : Prop :=
  op = .fromUInt64 ∨ op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨
    op = .sqrt ∨ op = .floor ∨ op = .round ∨ op = .toUInt64

theorem agrees_numericArith {op : FloatPrimitives.Op} (h : NumericArith op) : Agrees op := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agrees_fromUInt64
  · exact agrees_add
  · exact agrees_sub
  · exact agrees_mul
  · exact agrees_div
  · exact agrees_sqrt
  · exact agrees_floor
  · exact agrees_round
  · exact agrees_toUInt64

/-- All three IEEE-754 binary64 comparison operations (`Float.beq`, `Float.decLt`,
`Float.decLe`). -/
def Comparison (op : FloatPrimitives.Op) : Prop :=
  op = .beq ∨ op = .decLt ∨ op = .decLe

theorem agrees_comparison {op : FloatPrimitives.Op} (h : Comparison op) : Agrees op := by
  rcases h with rfl | rfl | rfl
  · exact agrees_beq
  · exact agrees_decLt
  · exact agrees_decLe

/-- Every single registered `FloatPrimitives.Op` (all 16 operations: 4 raw casts/signs,
9 mathematical arithmetic/rounding/conversion ops, and 3 IEEE-754 comparisons) satisfies
`FloatBridge.Agrees` unconditionally across all 64-bit IEEE-754 encodings. -/
theorem agrees_all (op : FloatPrimitives.Op) : Agrees op := by
  cases op
  · exact agrees_fromUInt64
  · exact agrees_raw .ofModel (.inr (.inl rfl))
  · exact agrees_raw .ofBits (.inl rfl)
  · exact agrees_add
  · exact agrees_sub
  · exact agrees_mul
  · exact agrees_div
  · exact agrees_raw .neg (.inr (.inr (.inl rfl)))
  · exact agrees_beq
  · exact agrees_decLt
  · exact agrees_decLe
  · exact agrees_raw .abs (.inr (.inr (.inr rfl)))
  · exact agrees_sqrt
  · exact agrees_floor
  · exact agrees_round
  · exact agrees_toUInt64

end FirTalos.Binary.FloatNumericAgreement
