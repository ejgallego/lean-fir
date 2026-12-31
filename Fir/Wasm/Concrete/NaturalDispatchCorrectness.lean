module

public import Fir.Wasm.Concrete.NaturalAllocationCorrectness
public import Fir.Wasm.Concrete.ImmediateTagCorrectness

@[expose] public section

namespace Fir.Wasm.Concrete

open Fir.LeanIR.Impure

/-- The information recovered after the shared dispatcher selects its
two-immediate branch. The semantic references must be tagged naturals, and
both physical words are their canonical wasm32 encodings. -/
structure ImmediateNaturalPairRel (leftWord rightWord : Word32)
    (leftReference rightReference : ObjectRef)
    (leftPayload rightPayload : UInt64) : Prop where
  leftReferenceEq : leftReference = .tagged leftPayload
  rightReferenceEq : rightReference = .tagged rightPayload
  leftFits : leftPayload.toNat ≤ maxImmediatePayload
  rightFits : rightPayload.toNat ≤ maxImmediatePayload
  leftWordEq : leftWord = Word32.encodeImmediate leftPayload.toNat leftFits
  rightWordEq : rightWord = Word32.encodeImmediate rightPayload.toNat rightFits

/-- The low-bit operation emitted by resident helpers recognizes every
canonical immediate word. Keeping this UInt32 fact beside the representation
theorem avoids reproving bitvector arithmetic in each generated helper. -/
theorem Word32.encodeImmediate_and_one
    (payload : Nat) (fits : payload ≤ maxImmediatePayload) :
    UInt32.ofNat (Word32.encodeImmediate payload fits).value &&& 1 = 1 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (Word32.encodeImmediate payload fits).isLt]
  simp [Word32.encodeImmediate]

/-- Logical shift-right by one is the exact resident decode of a canonical
immediate payload. -/
theorem Word32.encodeImmediate_shr_one
    (payload : Nat) (fits : payload ≤ maxImmediatePayload) :
    UInt32.ofNat (Word32.encodeImmediate payload fits).value >>> 1 =
      UInt32.ofNat payload := by
  simp [Word32.encodeImmediate]
  apply UInt32.toNat_inj.mp
  have payloadLt : payload < 4294967296 := by
    unfold maxImmediatePayload at fits
    omega
  have encodedLt : payload * 2 + 1 < 4294967296 := by
    unfold maxImmediatePayload at fits
    omega
  simp [Nat.mod_eq_of_lt payloadLt, Nat.mod_eq_of_lt encodedLt,
    Nat.shiftRight_eq_div_pow]
  omega

theorem ImmediateNaturalPairRel.wasmPairTest_eq_one
    {leftWord rightWord : Word32} {leftReference rightReference : ObjectRef}
    {leftPayload rightPayload : UInt64}
    (pair : ImmediateNaturalPairRel leftWord rightWord leftReference
      rightReference leftPayload rightPayload) :
    (UInt32.ofNat leftWord.value &&& 1) &&&
        (UInt32.ofNat rightWord.value &&& 1) = 1 := by
  have leftBit : UInt32.ofNat leftWord.value &&& 1 = 1 := by
    rw [congrArg Word32.value pair.leftWordEq]
    exact Word32.encodeImmediate_and_one leftPayload.toNat pair.leftFits
  have rightBit : UInt32.ofNat rightWord.value &&& 1 = 1 := by
    rw [congrArg Word32.value pair.rightWordEq]
    exact Word32.encodeImmediate_and_one rightPayload.toNat pair.rightFits
  rw [leftBit, rightBit]
  decide

theorem ImmediateNaturalPairRel.wasmLeftPayload
    {leftWord rightWord : Word32} {leftReference rightReference : ObjectRef}
    {leftPayload rightPayload : UInt64}
    (pair : ImmediateNaturalPairRel leftWord rightWord leftReference
      rightReference leftPayload rightPayload) :
    UInt32.ofNat leftWord.value >>> 1 = UInt32.ofNat leftPayload.toNat := by
  rw [pair.leftWordEq]
  exact Word32.encodeImmediate_shr_one leftPayload.toNat pair.leftFits

theorem ImmediateNaturalPairRel.wasmRightPayload
    {leftWord rightWord : Word32} {leftReference rightReference : ObjectRef}
    {leftPayload rightPayload : UInt64}
    (pair : ImmediateNaturalPairRel leftWord rightWord leftReference
      rightReference leftPayload rightPayload) :
    UInt32.ofNat rightWord.value >>> 1 = UInt32.ofNat rightPayload.toNat := by
  rw [pair.rightWordEq]
  exact Word32.encodeImmediate_shr_one rightPayload.toNat pair.rightFits

/-- A semantically nonzero immediate right operand remains nonzero after the
resident wasm32 payload conversion. -/
theorem ImmediateNaturalPairRel.wasmRightPayload_ne_zero
    {leftWord rightWord : Word32} {leftReference rightReference : ObjectRef}
    {leftPayload rightPayload : UInt64}
    (pair : ImmediateNaturalPairRel leftWord rightWord leftReference
      rightReference leftPayload rightPayload)
    (rightNonzero : rightPayload.toNat ≠ 0) :
    UInt32.ofNat rightPayload.toNat ≠ 0 := by
  intro zero
  have rightLt : rightPayload.toNat < UInt32.size := by
    have rightFits := pair.rightFits
    unfold maxImmediatePayload at rightFits
    simp [UInt32.size]
    omega
  have := congrArg UInt32.toNat zero
  simp at this
  have rightLt' : rightPayload.toNat < 4294967296 := by
    simpa [UInt32.size] using rightLt
  rw [Nat.mod_eq_of_lt rightLt'] at this
  exact rightNonzero this

/-- The unsigned Wasm remainder on decoded immediate payloads agrees with the
mathematical Nat remainder used by the concrete runtime contract. -/
theorem ImmediateNaturalPairRel.wasmRemainder
    {leftWord rightWord : Word32} {leftReference rightReference : ObjectRef}
    {leftPayload rightPayload : UInt64}
    (pair : ImmediateNaturalPairRel leftWord rightWord leftReference
      rightReference leftPayload rightPayload) :
    UInt32.ofNat leftPayload.toNat % UInt32.ofNat rightPayload.toNat =
      UInt32.ofNat (leftPayload.toNat % rightPayload.toNat) := by
  apply UInt32.toNat_inj.mp
  have leftLt : leftPayload.toNat < 4294967296 := by
    have leftFits := pair.leftFits
    unfold maxImmediatePayload at leftFits
    omega
  have rightLt : rightPayload.toNat < 4294967296 := by
    have rightFits := pair.rightFits
    unfold maxImmediatePayload at rightFits
    omega
  have remainderLt : leftPayload.toNat % rightPayload.toNat < 4294967296 := by
    by_cases zero : rightPayload.toNat = 0
    · simp [zero, leftLt]
    · exact Nat.lt_trans
        (Nat.mod_lt leftPayload.toNat (Nat.pos_of_ne_zero zero)) rightLt
  simp
  rw [Nat.mod_eq_of_lt leftLt, Nat.mod_eq_of_lt rightLt,
    Nat.mod_eq_of_lt remainderLt]

/-- A heap-classified word has a zero low bit. -/
theorem Word32.lowBit_zero_of_classify_heap (word : Word32)
    (heap : word.classify = .heap) :
    word.value % 2 = 0 := by
  unfold Word32.classify at heap
  split at heap <;> try contradiction
  split at heap <;> try contradiction
  split at heap <;> try contradiction
  omega

/-- A canonical immediate word crosses the Talos `i32` boundary without
wraparound.  Decision helpers compare the encoded words directly, so this is
the common bridge from their unsigned machine comparisons back to Nat. -/
@[simp] theorem Word32.encodeImmediate_uint32_toNat
    (payload : Nat) (fits : payload ≤ maxImmediatePayload) :
    (UInt32.ofNat (Word32.encodeImmediate payload fits).value).toNat =
      payload * 2 + 1 := by
  have encodedLt : payload * 2 + 1 < 4294967296 := by
    unfold maxImmediatePayload at fits
    omega
  simp [Word32.encodeImmediate, Nat.mod_eq_of_lt encodedLt]

/-- Canonical immediate words are equal exactly when their Nat payloads are
equal. -/
theorem ImmediateNaturalPairRel.wasmWords_eq_iff
    {leftWord rightWord : Word32} {leftReference rightReference : ObjectRef}
    {leftPayload rightPayload : UInt64}
    (pair : ImmediateNaturalPairRel leftWord rightWord leftReference
      rightReference leftPayload rightPayload) :
    UInt32.ofNat leftWord.value = UInt32.ofNat rightWord.value ↔
      leftPayload.toNat = rightPayload.toNat := by
  rw [congrArg Word32.value pair.leftWordEq,
    congrArg Word32.value pair.rightWordEq]
  constructor
  · intro equal
    have values := congrArg UInt32.toNat equal
    rw [Word32.encodeImmediate_uint32_toNat,
      Word32.encodeImmediate_uint32_toNat] at values
    omega
  · intro equal
    apply UInt32.toNat_inj.mp
    rw [Word32.encodeImmediate_uint32_toNat,
      Word32.encodeImmediate_uint32_toNat]
    omega

/-- Unsigned order on canonical immediate words is exactly strict Nat order.
The affine encoding `2 * payload + 1` is monotone and does not wrap. -/
theorem ImmediateNaturalPairRel.wasmWords_lt_iff
    {leftWord rightWord : Word32} {leftReference rightReference : ObjectRef}
    {leftPayload rightPayload : UInt64}
    (pair : ImmediateNaturalPairRel leftWord rightWord leftReference
      rightReference leftPayload rightPayload) :
    UInt32.ofNat leftWord.value < UInt32.ofNat rightWord.value ↔
      leftPayload.toNat < rightPayload.toNat := by
  rw [congrArg Word32.value pair.leftWordEq,
    congrArg Word32.value pair.rightWordEq, UInt32.lt_iff_toNat_lt]
  simp only [Word32.encodeImmediate_uint32_toNat]
  omega

/-- Unsigned non-strict order on canonical immediate words is exactly Nat
non-strict order. -/
theorem ImmediateNaturalPairRel.wasmWords_le_iff
    {leftWord rightWord : Word32} {leftReference rightReference : ObjectRef}
    {leftPayload rightPayload : UInt64}
    (pair : ImmediateNaturalPairRel leftWord rightWord leftReference
      rightReference leftPayload rightPayload) :
    UInt32.ofNat leftWord.value ≤ UInt32.ofNat rightWord.value ↔
      leftPayload.toNat ≤ rightPayload.toNat := by
  rw [congrArg Word32.value pair.leftWordEq,
    congrArg Word32.value pair.rightWordEq, UInt32.le_iff_toNat_le]
  simp only [Word32.encodeImmediate_uint32_toNat]
  omega

/-- The remainder of two immediate natural payloads always fits the wasm32
immediate range. This includes Lean's `n % 0 = n` case. -/
theorem ImmediateNaturalPairRel.mod_fits
    {leftWord rightWord : Word32} {leftReference rightReference : ObjectRef}
    {left right : UInt64}
    (pair : ImmediateNaturalPairRel leftWord rightWord leftReference
      rightReference left right) :
    left.toNat % right.toNat ≤ maxImmediatePayload := by
  by_cases rightZero : right.toNat = 0
  · simpa [rightZero] using pair.leftFits
  · exact Nat.le_trans
      (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero rightZero)))
      pair.rightFits

end Fir.Wasm.Concrete
