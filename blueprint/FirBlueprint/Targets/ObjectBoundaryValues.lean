import FirBlueprint.Targets.ObjectBoundary

/-! Physical value refinement and ABI transport across the `.tobject` / `.tagged`
boundary (`kind flag`) for semantic tagged values `.object (.tagged b)`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem ui32_ofNat_word_toNat (word : Word32) :
    (UInt32.ofNat word.value).toNat = word.value := by
  have isLt : word.value < UInt32.size := by
    simpa [wordModulus] using word.isLt
  simp [Nat.mod_eq_of_lt isLt]

/-- Any 31-bit immediate payload `b` is related to `.object (.tagged b)` at
`kind flag` (both `.tobject` and `.tagged`, hence `kind s.taggedParam` and
`kind s.taggedBinder`) under every witness `w`, via the exact `i32` encoding of
`Word32.encodeImmediate b.toNat fits` (`UInt32.ofNat (b.toNat * 2 + 1)`). -/
theorem physicalValueRel_tagged_immediate
    (w : RefinementWitness) (flag : Bool) (b : UInt64)
    (fits : b.toNat ≤ maxImmediatePayload) :
    PhysicalValueRel w (kind flag)
      (.i32 (UInt32.ofNat (b.toNat * 2 + 1))) (.object (.tagged b)) := by
  cases flag
  · exact .word32 (.tobject (.tagged (.immediate b fits)))
  · exact .word32 (.tagged (.immediate b fits))

/-- Word-level characterization of `PhysicalValueRel w (kind flag) v (.object (.tagged b))`:
the physical value is an `i32` carrying some `word : Word32` related to `b` by
`TaggedReferenceRel w word b`, independent of `flag`. -/
theorem physicalValueRel_tagged_iff_word32
    (w : RefinementWitness) (flag : Bool) (b : UInt64) (v : Wasm.Value) :
    PhysicalValueRel w (kind flag) v (.object (.tagged b)) ↔
      ∃ word : Word32,
        v = .i32 (UInt32.ofNat word.value) ∧ TaggedReferenceRel w word b := by
  constructor
  · intro related
    cases flag
    · cases related with
      | word32 valueRel =>
          cases valueRel with
          | tobject objectRel =>
              cases objectRel with
              | tagged taggedRel => exact ⟨_, rfl, taggedRel⟩
      | word64 valueRel => cases valueRel
      | float32Bits valueRel => cases valueRel
      | float64Bits valueRel => cases valueRel
    · cases related with
      | word32 valueRel =>
          cases valueRel with
          | tagged taggedRel => exact ⟨_, rfl, taggedRel⟩
      | word64 valueRel => cases valueRel
      | float32Bits valueRel => cases valueRel
      | float64Bits valueRel => cases valueRel
  · rintro ⟨word, rfl, taggedRel⟩
    cases flag
    · exact .word32 (.tobject (.tagged taggedRel))
    · exact .word32 (.tagged taggedRel)

/-- Exact receiving representation for `PhysicalValueRel w (kind flag) v (.object (.tagged b))`
(for both `.tobject` and `.tagged`): either `v` is the unique 31-bit immediate
encoding `UInt32.ofNat (b.toNat * 2 + 1)` with `b.toNat ≤ maxImmediatePayload`,
or `v` is a promoted-tag heap address recorded in `w.promotedTags`. -/
theorem physicalValueRel_tagged_iff
    (w : RefinementWitness) (flag : Bool) (b : UInt64) (v : Wasm.Value) :
    PhysicalValueRel w (kind flag) v (.object (.tagged b)) ↔
      (v = .i32 (UInt32.ofNat (b.toNat * 2 + 1)) ∧ b.toNat ≤ maxImmediatePayload) ∨
        ∃ address : Word32,
          w.promotedTags.Contains b address ∧ v = .i32 (UInt32.ofNat address.value) := by
  rw [physicalValueRel_tagged_iff_word32]
  constructor
  · rintro ⟨word, rfl, taggedRel⟩
    cases taggedRel with
    | immediate _ fits => exact .inl ⟨rfl, fits⟩
    | promoted found => exact .inr ⟨_, found, rfl⟩
  · rintro (⟨rfl, fits⟩ | ⟨address, found, rfl⟩)
    · exact ⟨Word32.encodeImmediate b.toNat fits, rfl, .immediate b fits⟩
    · exact ⟨address, rfl, .promoted found⟩

/-- Unconditional ABI transport across `kind flag₁` and `kind flag₂` (in
particular between `kind s.taggedParam`, `kind s.taggedBinder`, `.tobject`, and
`.tagged`) for any semantic tagged value `.object (.tagged b)`. -/
theorem physicalValueRel_kind_iff
    (w : RefinementWitness) (flag₁ flag₂ : Bool) (b : UInt64) (v : Wasm.Value) :
    PhysicalValueRel w (kind flag₁) v (.object (.tagged b)) ↔
      PhysicalValueRel w (kind flag₂) v (.object (.tagged b)) := by
  rw [physicalValueRel_tagged_iff_word32, physicalValueRel_tagged_iff_word32]

/-- Exact equivalence between `.tobject` and `.tagged` `PhysicalValueRel` for a
semantic tagged value `.object (.tagged b)`. No extra condition is required
because both ABI kinds reduce to `TaggedReferenceRel w word b`. -/
theorem physicalValueRel_tobject_iff_tagged
    (w : RefinementWitness) (b : UInt64) (v : Wasm.Value) :
    PhysicalValueRel w .tobject v (.object (.tagged b)) ↔
      PhysicalValueRel w .tagged v (.object (.tagged b)) :=
  physicalValueRel_kind_iff w false true b v

/-- When `w` carries no promoted-tag entry for `b`, `PhysicalValueRel` at
`kind flag` (`.tobject` or `.tagged`) uniquely fixes the physical value to the
31-bit immediate encoding and bounds `b.toNat ≤ maxImmediatePayload`. -/
theorem physicalValueRel_tagged_eq_immediate_of_not_promoted
    {w : RefinementWitness} {flag : Bool} {b : UInt64} {v : Wasm.Value}
    (related : PhysicalValueRel w (kind flag) v (.object (.tagged b)))
    (notPromoted : ∀ address, ¬ w.promotedTags.Contains b address) :
    v = .i32 (UInt32.ofNat (b.toNat * 2 + 1)) ∧ b.toNat ≤ maxImmediatePayload := by
  rcases (physicalValueRel_tagged_iff w flag b v).mp related with immediate | ⟨address, found, _⟩
  · exact immediate
  · exact (notPromoted address found).elim

/-- Under a well-formed witness `w`, an odd `i32` word (`raw.toNat % 2 = 1`)
related to `.object (.tagged b)` at `kind flag` (`.tobject` or `.tagged`) cannot
be a promoted heap address, so it uniquely equals `UInt32.ofNat (b.toNat * 2 + 1)`
with `b.toNat ≤ maxImmediatePayload`. -/
theorem physicalValueRel_tagged_eq_immediate_of_odd
    {w : RefinementWitness} {flag : Bool} {b : UInt64} {raw : UInt32}
    (valid : w.WellFormed)
    (related : PhysicalValueRel w (kind flag) (.i32 raw) (.object (.tagged b)))
    (odd : raw.toNat % 2 = 1) :
    raw = UInt32.ofNat (b.toNat * 2 + 1) ∧ b.toNat ≤ maxImmediatePayload := by
  rcases (physicalValueRel_tagged_iff w flag b (.i32 raw)).mp related with
    ⟨vEq, fits⟩ | ⟨address, found, vEq⟩
  · exact ⟨Wasm.Value.i32.inj vEq, fits⟩
  · have rawEq : raw = UInt32.ofNat address.value := Wasm.Value.i32.inj vEq
    have isHeap : address.classify = .heap := valid.promotedHeap b address found
    have wordOdd : address.value % 2 = 1 := by
      rw [rawEq, ui32_ofNat_word_toNat] at odd
      exact odd
    have neZero : address.value ≠ 0 := by omega
    have isImm : address.classify = .immediate := by
      simp [Word32.classify, neZero, wordOdd]
    rw [isImm] at isHeap
    cases isHeap

/-- Every semantic tagged value `.object (.tagged b)` is semantically admissible
at `kind flag` (both `.tobject` and `.tagged`). -/
theorem semanticValueAtAbi_tagged (flag : Bool) (b : UInt64) :
    SemanticValueAtAbi (kind flag) (.object (.tagged b)) := by
  cases flag
  · exact .tobject (.tagged b)
  · exact .tagged

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
