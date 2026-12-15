import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.InputFresh

/-! Exact byte-cost accounting for independent argument embedding (`rowBytes`),
its zero-cost equivalence with `FreshEncodable` on portable inputs, linear upper
bound, and append additivity. -/

open Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

open ObjectBoundary.Shape

/-- Whether an input value is a tagged scalar whose payload exceeds the
wasm32 immediate range and therefore allocates a 40-byte promoted-tag cell. -/
def isLargeTag : Value → Bool
  | .object (.tagged n) => decide (maxImmediatePayload < n.toNat)
  | _ => false

private theorem promotedTagCellBytes_eq : align8 (headerBytes + 8) = 40 := by
  decide

private theorem argumentBytes_eq_ite_isLargeTag (v : Value) :
    argumentBytes v = if isLargeTag v then 40 else 0 := by
  cases v with
  | object ref =>
    cases ref with
    | heap _ => rfl
    | tagged n =>
      simp only [argumentBytes, tagBytes, isLargeTag, promotedTagCellBytes_eq]
      by_cases h : n.toNat ≤ maxImmediatePayload
      · have hlt : ¬ (maxImmediatePayload < n.toNat) := Nat.not_lt.mpr h
        simp only [h, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      · have hlt : maxImmediatePayload < n.toNat := Nat.lt_of_not_ge h
        simp only [h, hlt, decide_true, ↓reduceIte]
  | _ => rfl

private theorem argumentBytes_eq_zero_and_portable_iff (v : Value) :
    (argumentBytes v = 0 ∧ Portable v) ↔ FreshEncodable v := by
  cases v with
  | object ref =>
    cases ref with
    | heap _ => simp [Portable, FreshEncodable]
    | tagged n =>
      simp only [argumentBytes, tagBytes, Portable, FreshEncodable,
        promotedTagCellBytes_eq, and_true]
      by_cases h : n.toNat ≤ maxImmediatePayload
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, OfNat.ofNat_ne_zero]
  | reuseToken tok =>
    cases tok with
    | none => simp [argumentBytes, Portable, FreshEncodable]
    | some _ => simp [Portable, FreshEncodable]
  | erased => simp [argumentBytes, Portable, FreshEncodable]
  | usize _ => simp [argumentBytes, Portable, FreshEncodable]
  | scalar _ => simp [argumentBytes, Portable, FreshEncodable]

private theorem rowBytes_eq_zero_iff_forall_argumentBytes_eq_zero (vs : List Value) :
    rowBytes vs = 0 ↔ ∀ v ∈ vs, argumentBytes v = 0 := by
  induction vs with
  | nil => simp [rowBytes]
  | cons v vs ih =>
    simp [rowBytes_cons, ih]

/-- Independent argument embedding allocates exactly one 40-byte promoted-tag
cell per large tagged payload in the input row. -/
theorem rowBytes_eq_mul_countP (vs : List Value) :
    rowBytes vs = 40 * vs.countP isLargeTag := by
  induction vs with
  | nil => simp [rowBytes]
  | cons v vs ih =>
    rw [rowBytes_cons, argumentBytes_eq_ite_isLargeTag, ih, List.countP_cons]
    cases isLargeTag v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      omega

/-- A portable argument row costs zero embedding bytes precisely when every
argument is directly fresh-encodable without promoted-tag allocation. -/
theorem rowBytes_eq_zero_and_portable_iff_freshEncodable (vs : List Value) :
    (rowBytes vs = 0 ∧ ∀ v ∈ vs, Portable v) ↔ ∀ v ∈ vs, FreshEncodable v := by
  rw [rowBytes_eq_zero_iff_forall_argumentBytes_eq_zero]
  constructor
  · rintro ⟨hzero, hport⟩ v hv
    exact (argumentBytes_eq_zero_and_portable_iff v).mp ⟨hzero v hv, hport v hv⟩
  · intro hfresh
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · exact ((argumentBytes_eq_zero_and_portable_iff v).mpr (hfresh v hv)).1
    · exact ((argumentBytes_eq_zero_and_portable_iff v).mpr (hfresh v hv)).2

/-- Independent argument embedding consumes at most 40 bytes per argument. -/
theorem rowBytes_le_mul_length (vs : List Value) :
    rowBytes vs ≤ 40 * vs.length := by
  rw [rowBytes_eq_mul_countP]
  exact Nat.mul_le_mul_left 40 List.countP_le_length

/-- Independent argument embedding cost is additive across row concatenation. -/
theorem rowBytes_append (vs₁ vs₂ : List Value) :
    rowBytes (vs₁ ++ vs₂) = rowBytes vs₁ + rowBytes vs₂ := by
  simp [rowBytes, List.map_append, List.sum_append]


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
