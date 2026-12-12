import FirBlueprint.Targets.UnifiedFactorial

/-! Exact Wasm32 address limit for the recursive factorial export.
Keep lower and upper bounds on the leading two limbs. The bounds
expand outwards whenever a low limb is discarded. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.Examples

namespace FactorialBounds

private def base : Nat := UInt64.size

private structure Window where
  index : Nat
  low : Nat
  high : Nat
  offset : Nat
  total : Nat
  previous : Nat
  deriving DecidableEq

-- Stop if the interval straddles a limb boundary. The certificate
-- checks the index as well as both costs, so stalling before 70202
-- cannot produce a proof of the claimed endpoint.
private def step (s : Window) : Window :=
  if s.index ≥ 70202 then s else
  let index := s.index + 1
  let l := s.low * index
  let h := s.high * index
  let more := base * base ≤ l
  let low := if more then l / base else l
  let high := if more then (h + (base - 1)) / base else h
  let offset := if more then s.offset + 1 else s.offset
  if high < base * base then
    ⟨index, low, high, offset, s.total + (48 + 8 * offset), s.total⟩
  else s

private def block : Nat → Window → Window
  | 0, s => step s
  | n + 1, s =>
    match block n s with
    | ⟨i, l, h, k, v, p⟩ => block n ⟨i, l, h, k, v, p⟩

-- 21! is the first factorial with two limbs.
private def initial : Window := ⟨21, 51090942171709440000, 51090942171709440000, 0, 368, 320⟩

private structure Valid (s : Window) : Prop where
  positive : 0 < s.index
  low : base ≤ s.low
  lower : s.low * base ^ s.offset ≤ s.index.factorial
  upper : s.index.factorial ≤ s.high * base ^ s.offset
  total : factorialAllocationBytes s.index = s.total
  previous : factorialAllocationBytes (s.index - 1) = s.previous

private theorem productCost {low high offset value : Nat}
    (wide : base ≤ low) (fits : high < base * base)
    (lower : low * base ^ offset ≤ value)
    (upper : value ≤ high * base ^ offset) :
    naturalAllocationBytes value = 48 + 8 * offset := by
  have pos : 0 < base := by decide
  have lowerBound : base ^ (offset + 1) ≤ value := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ wide).trans lower
  have upperBound : value < base ^ (offset + 2) := by
    rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm]
    exact Nat.lt_of_le_of_lt upper (Nat.mul_lt_mul_of_pos_right fits (Nat.pow_pos pos))
  have large : maxTaggedPayload < value :=
    Nat.lt_of_lt_of_le (by decide : maxTaggedPayload < base)
      ((Nat.le_self_pow (by omega : offset + 1 ≠ 0) _).trans lowerBound)
  have size := naturalLimbs_length_eq_of_pow_bounds (width := offset + 2)
    (value := value) (by omega) lowerBound upperBound
  rw [naturalAllocationBytes, ite_eq_right (Nat.not_le.mpr large), size]
  change ((32 + 8 * (offset + 2) + 7) / 8) * 8 = _
  omega

private theorem Valid.advance {s : Window} (ok : Valid s) : Valid (step s) := by
  have moveLower : s.low * (s.index + 1) * base ^ s.offset ≤ (s.index + 1).factorial := by
    rw [Nat.factorial_succ, Nat.mul_comm s.low, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ok.lower
  have moveUpper : (s.index + 1).factorial ≤ s.high * (s.index + 1) * base ^ s.offset := by
    rw [Nat.factorial_succ, Nat.mul_comm s.high, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ok.upper
  unfold step
  split
  · exact ok
  rename_i before
  have free : naturalAllocationBytes s.index = 0 :=
    (CapturedRealAlgorithms.naturalBytes_zero_iff _).mpr (by unfold maxImmediatePayload; omega)
  dsimp only
  let l := s.low * (s.index + 1)
  let h := s.high * (s.index + 1)
  have build {a b k : Nat} (high : b < base * base) (wide : base ≤ a)
      (lower : a * base ^ k ≤ (s.index + 1).factorial)
      (upper : (s.index + 1).factorial ≤ b * base ^ k) :
      Valid ⟨s.index + 1, a, b, k, s.total + (48 + 8 * k), s.total⟩ := by
    refine ⟨Nat.succ_pos _, wide, lower, upper, ?_, ok.total⟩
    change factorialAllocationBytes (s.index + 1) = _
    rw [factorialAllocationBytes, free, Nat.zero_add, ok.total, productCost wide high lower upper]
  by_cases large : base * base ≤ l
  · simp only [show base * base ≤ s.low * (s.index + 1) from large, ↓reduceIte]
    split
    case isFalse => exact ok
    rename_i fits
    refine build fits ?_ ?_ ?_
    · exact (Nat.le_div_iff_mul_le (by decide : 0 < base)).mpr large
    · rw [Nat.pow_succ, Nat.mul_comm (base ^ _), ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self l base)).trans moveLower
    · rw [Nat.pow_succ, Nat.mul_comm (base ^ _), ← Nat.mul_assoc]
      refine moveUpper.trans (Nat.mul_le_mul_right _ ?_)
      change h ≤ ((h + (base - 1)) / base) * base
      unfold base UInt64.size
      omega
  · simp only [show ¬base * base ≤ s.low * (s.index + 1) from large, ↓reduceIte]
    split
    case isFalse => exact ok
    rename_i fits
    exact build fits (ok.low.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) moveLower moveUpper

private theorem Valid.block {s : Window} (ok : Valid s) (n : Nat) :
    Valid (FactorialBounds.block n s) := by
  induction n generalizing s with
  | zero => exact ok.advance
  | succ n ih =>
    rw [FactorialBounds.block]
    have first := ih ok
    cases eq : FactorialBounds.block n s with
    | mk =>
      rw [eq] at first
      exact ih first

private theorem initialValid : Valid initial := by
  constructor <;> decide +kernel

private theorem Valid.checked {s t : Window} (ok : Valid s) (eq : FactorialBounds.block 12 s = t) :
    Valid t := eq ▸ ok.block 12

-- Intermediate endpoints keep each reduction small enough for the
-- kernel. All six fields, including both bounds, are checked at each
-- boundary. No numerical estimate enters as a premise.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem costs :
    factorialAllocationBytes 70201 = 4294853840 ∧
    factorialAllocationBytes 70202 = 4294982488 := by
  have h := initialValid
  have h : Valid ⟨4117, 1418615627847518098219736554801860, 1418615627847518104830028890059520,
      678, 10581408, 10575936⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨8213, 1607709300743085445006853803107168, 1607709300743085460621024203058788,
      1482, 46006472, 45994568⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨12309, 4063412388297392111021832393786915192, 4063412388297392171297141108087874240,
      2334, 108636640, 108617920⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨16405, 726220095139490154399510115, 726220095139490168863683780,
      3218, 199733376, 199707584⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨20501, 73309627205061251052309, 73309627205061252868524,
      4125, 320178288, 320145240⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨24597, 770172356413667808987476264460, 770172356413667831877190131480,
      5050, 470651656, 470611208⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨28693, 180686141099890255687796400, 180686141099890261875987017,
      5991, 651707496, 651659520⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨32789, 941322813231024216678849995, 941322813231024253855116562,
      6945, 863813888, 863758280⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨36885, 19681080960620931502, 19681080960620932370,
      7911, 1107375536, 1107312200⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨40981, 1465934118753503208223397748863559720, 1465934118753503280246065581837124400,
      8886, 1382749552, 1382678416⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨45077, 295038946737214230064071402647195832600, 295038946737214246073285606659009823400,
      9871, 1690255120, 1690176104⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨49173, 174532348036861593292872449616, 174532348036861603634379401028,
      10865, 2030180872, 2030093904⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨53269, 3152309737857508569789871169376960, 3152309737857508773233565204142104,
      11866, 2402790240, 2402695264⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨57365, 350000196945646500808, 350000196945646525231,
      12875, 2808325584, 2808222536⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨61461, 241318037258076873311315414922250043280, 241318037258076891382777615835814638040,
      13889, 3247011224, 3246900064⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨65557, 538920672928720583596, 538920672928720626167,
      14911, 3719056016, 3718936680⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨69653, 17065961432615021957599489315323631956, 17065961432615023380242618184722913768,
      15937, 4224655280, 4224527736⟩ := h.checked (by decide +kernel)
  have h : Valid ⟨70202, 177033147011833744193321194472535498000, 177033147011833759072287518470310125200,
      16075, 4294982488, 4294853840⟩ := h.checked (by decide +kernel)
  exact ⟨h.previous, h.total⟩

end FactorialBounds

end FirBlueprint.Targets.UnifiedFragment.Examples
