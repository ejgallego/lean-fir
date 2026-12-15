import FirTalos.ConcreteCompilerCorrectness

/-! Exact representation characterization and uniqueness for fresh module entry
at `initialWitness dispatch desc` (empty heap locations, no promoted tags, and
no pre-populated input metadata). -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Source values representable at fresh module entry
(`initialWitness dispatch desc`) without pre-populated heap locations or
promoted-tag metadata:
- no heap references (`.object (.heap _)`),
- no nonempty reuse tokens (`.reuseToken (some _)`),
- every tagged payload fits in wasm32's 31-bit immediate range
  (`payload.toNat ≤ maxImmediatePayload`).

Every scalar value (`.uint8`, `.uint16`, `.uint32`, `.uint64`, `.float32Bits`,
`.float64Bits`), every `.usize` (exact `i64` lane under `wasm32-lean64`, with no
bound in `ValueRel`), `.erased`, and `.reuseToken none` are unconditionally
fresh-encodable. -/
def FreshEncodable : Value → Prop
  | .object (.heap _) => False
  | .object (.tagged payload) => payload.toNat ≤ maxImmediatePayload
  | .reuseToken (some _) => False
  | .reuseToken none => True
  | .erased => True
  | .usize _ => True
  | .scalar _ => True

private theorem initialWitness_no_heapRef
    {dispatch : ClosureDispatchTable} {desc : ClosureDescriptorTable}
    {word : Word32} {loc : Location}
    (h : HeapReferenceRel (initialWitness dispatch desc) word loc) : False := by
  cases h with
  | mapped found =>
      simp [initialWitness, RefinementWitness.withClosureTables,
        LocationMap.lookup?] at found

private theorem initialWitness_taggedRef_eq
    {dispatch : ClosureDispatchTable} {desc : ClosureDescriptorTable}
    {word : Word32} {payload : UInt64}
    (h : TaggedReferenceRel (initialWitness dispatch desc) word payload) :
    ∃ fits : payload.toNat ≤ maxImmediatePayload,
      word = Word32.encodeImmediate payload.toNat fits := by
  cases h with
  | immediate _ fits => exact ⟨fits, rfl⟩
  | promoted found =>
      simp [initialWitness, RefinementWitness.withClosureTables,
        PromotedTags.Contains] at found

private theorem word32_eq_of_value_eq {a b : Word32} (h : a.value = b.value) : a = b := by
  cases a
  cases b
  simp only at h
  subst h
  rfl

private theorem physicalValueRel_to_lane
    {w : RefinementWitness} {k : AbiKind} {raw : Wasm.Value} {v : Value}
    (h : PhysicalValueRel w k raw v) :
    ∃ lane, raw = physicalOfLane lane ∧ ValueRel w k lane v := by
  cases h with
  | word32 rel => exact ⟨_, rfl, rel⟩
  | word64 rel => exact ⟨_, rfl, rel⟩
  | float32Bits rel => exact ⟨_, rfl, rel⟩
  | float64Bits rel => exact ⟨_, rfl, rel⟩

private theorem valueRel_initialWitness_freshEncodable
    {dispatch : ClosureDispatchTable} {desc : ClosureDescriptorTable}
    {k : AbiKind} {lane : LaneValue} {v : Value}
    (h : ValueRel (initialWitness dispatch desc) k lane v) :
    FreshEncodable v := by
  cases h with
  | object heapRel => exact (initialWitness_no_heapRef heapRel).elim
  | tagged tagRel =>
      obtain ⟨fits, _⟩ := initialWitness_taggedRef_eq tagRel
      exact fits
  | tobject objRel =>
      cases objRel with
      | heap heapRel => exact (initialWitness_no_heapRef heapRel).elim
      | tagged tagRel =>
          obtain ⟨fits, _⟩ := initialWitness_taggedRef_eq tagRel
          exact fits
  | erased => trivial
  | reuseNone => trivial
  | reuseSome heapRel => exact (initialWitness_no_heapRef heapRel).elim
  | uint8 _ => trivial
  | uint16 _ => trivial
  | uint32 _ => trivial
  | uint64 => trivial
  | float32Bits => trivial
  | float64Bits => trivial
  | usize => trivial

private theorem valueRel_initialWitness_unique
    {dispatch : ClosureDispatchTable} {desc : ClosureDescriptorTable}
    {k : AbiKind} {lane₁ lane₂ : LaneValue} {v : Value}
    (h₁ : ValueRel (initialWitness dispatch desc) k lane₁ v)
    (h₂ : ValueRel (initialWitness dispatch desc) k lane₂ v) :
    lane₁ = lane₂ := by
  cases h₁ with
  | object heapRel => exact (initialWitness_no_heapRef heapRel).elim
  | tagged tagRel₁ =>
      cases h₂ with
      | tagged tagRel₂ =>
          obtain ⟨fits₁, rfl⟩ := initialWitness_taggedRef_eq tagRel₁
          obtain ⟨fits₂, rfl⟩ := initialWitness_taggedRef_eq tagRel₂
          rfl
  | tobject objRel₁ =>
      cases h₂ with
      | tobject objRel₂ =>
          cases objRel₁ with
          | heap heapRel => exact (initialWitness_no_heapRef heapRel).elim
          | tagged tagRel₁ =>
              cases objRel₂ with
              | tagged tagRel₂ =>
                  obtain ⟨fits₁, rfl⟩ := initialWitness_taggedRef_eq tagRel₁
                  obtain ⟨fits₂, rfl⟩ := initialWitness_taggedRef_eq tagRel₂
                  rfl
  | erased =>
      cases h₂
      rfl
  | reuseNone =>
      cases h₂
      rfl
  | reuseSome heapRel => exact (initialWitness_no_heapRef heapRel).elim
  | uint8 enc₁ =>
      cases h₂ with
      | uint8 enc₂ =>
          exact congrArg LaneValue.word32 (word32_eq_of_value_eq (enc₁.trans enc₂.symm))
  | uint16 enc₁ =>
      cases h₂ with
      | uint16 enc₂ =>
          exact congrArg LaneValue.word32 (word32_eq_of_value_eq (enc₁.trans enc₂.symm))
  | uint32 enc₁ =>
      cases h₂ with
      | uint32 enc₂ =>
          exact congrArg LaneValue.word32 (word32_eq_of_value_eq (enc₁.trans enc₂.symm))
  | uint64 =>
      cases h₂
      rfl
  | float32Bits =>
      cases h₂
      rfl
  | float64Bits =>
      cases h₂
      rfl
  | usize =>
      cases h₂
      rfl

/-- Exact existence characterization for a single physical Wasm operand at fresh
module entry (`initialWitness dispatch desc`). -/
theorem physicalValueRel_initialWitness_exists_iff
    (dispatch : ClosureDispatchTable) (desc : ClosureDescriptorTable)
    {k : AbiKind} {v : Value} :
    (∃ raw : Wasm.Value, PhysicalValueRel (initialWitness dispatch desc) k raw v) ↔
    SemanticValueAtAbi k v ∧ FreshEncodable v := by
  constructor
  · rintro ⟨raw, h⟩
    refine ⟨h.semanticValueAtAbi, ?_⟩
    obtain ⟨_, _, rel⟩ := physicalValueRel_to_lane h
    exact valueRel_initialWitness_freshEncodable rel
  · rintro ⟨typed, fresh⟩
    cases typed with
    | object => exact fresh.elim
    | tagged =>
        exact ⟨_, .word32 (.tagged (.immediate _ fresh))⟩
    | tobject ref =>
        cases ref with
        | heap _ => exact fresh.elim
        | tagged _ => exact ⟨_, .word32 (.tobject (.tagged (.immediate _ fresh)))⟩
    | erased =>
        exact ⟨_, .word32 .erased⟩
    | reuseNone =>
        exact ⟨_, .word32 .reuseNone⟩
    | reuseSome => exact fresh.elim
    | uint8 =>
        exact ⟨_, .word32 (.uint8 (Word32.ofUInt8_value _))⟩
    | uint16 =>
        exact ⟨_, .word32 (.uint16 (Word32.ofUInt16_value _))⟩
    | uint32 =>
        exact ⟨_, .word32 (.uint32 (Word32.ofUInt32_value _))⟩
    | uint64 =>
        exact ⟨_, .word64 .uint64⟩
    | float32Bits =>
        exact ⟨_, .float32Bits .float32Bits⟩
    | float64Bits =>
        exact ⟨_, .float64Bits .float64Bits⟩
    | usize =>
        exact ⟨_, .word64 .usize⟩

/-- At fresh module entry (`initialWitness dispatch desc`), the physical Wasm
value representing `v` at ABI kind `k` is unique across all object, sentinel,
integer, `USize`, and raw IEEE floating-point bit-pattern lanes. -/
theorem physicalValueRel_initialWitness_unique
    {dispatch : ClosureDispatchTable} {desc : ClosureDescriptorTable}
    {k : AbiKind} {raw₁ raw₂ : Wasm.Value} {v : Value}
    (h₁ : PhysicalValueRel (initialWitness dispatch desc) k raw₁ v)
    (h₂ : PhysicalValueRel (initialWitness dispatch desc) k raw₂ v) :
    raw₁ = raw₂ := by
  obtain ⟨lane₁, rfl, rel₁⟩ := physicalValueRel_to_lane h₁
  obtain ⟨lane₂, rfl, rel₂⟩ := physicalValueRel_to_lane h₂
  rw [valueRel_initialWitness_unique rel₁ rel₂]

/-- Exact existence characterization for a physical argument row at fresh module
entry (`initialWitness dispatch desc`). -/
theorem constructorArgumentsRelated_initialWitness_exists_iff
    (dispatch : ClosureDispatchTable) (desc : ClosureDescriptorTable)
    {ks : List AbiKind} {vs : List Value} :
    (∃ physicals : List Wasm.Value,
      ConstructorArgumentsRelated (initialWitness dispatch desc) ks physicals vs) ↔
    SemanticValuesAtAbi ks vs ∧ ∀ v ∈ vs, FreshEncodable v := by
  constructor
  · rintro ⟨physicals, h⟩
    induction h with
    | nil =>
        exact ⟨.nil, fun _ hm => nomatch hm⟩
    | cons head _ ih =>
        obtain ⟨typedHead, freshHead⟩ :=
          (physicalValueRel_initialWitness_exists_iff dispatch desc).mp ⟨_, head⟩
        refine ⟨.cons typedHead ih.1, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact freshHead
        · exact ih.2 u hu'
  · rintro ⟨typed, fresh⟩
    induction typed with
    | nil =>
        exact ⟨[], .nil⟩
    | cons head _ ih =>
        obtain ⟨raw, hraw⟩ :=
          (physicalValueRel_initialWitness_exists_iff dispatch desc).mpr
            ⟨head, fresh _ List.mem_cons_self⟩
        obtain ⟨raws, hraws⟩ :=
          ih (fun u hu => fresh u (List.mem_cons_of_mem _ hu))
        exact ⟨raw :: raws, .cons hraw hraws⟩

/-- At fresh module entry (`initialWitness dispatch desc`), the physical
argument row representing `vs` at ABI row `ks` is unique. -/
theorem constructorArgumentsRelated_initialWitness_unique
    {dispatch : ClosureDispatchTable} {desc : ClosureDescriptorTable}
    {ks : List AbiKind} {physicals₁ physicals₂ : List Wasm.Value}
    {vs : List Value}
    (h₁ : ConstructorArgumentsRelated (initialWitness dispatch desc) ks physicals₁ vs)
    (h₂ : ConstructorArgumentsRelated (initialWitness dispatch desc) ks physicals₂ vs) :
    physicals₁ = physicals₂ := by
  induction h₁ generalizing physicals₂ with
  | nil =>
      cases h₂
      rfl
  | cons head₁ _ ih =>
      cases h₂ with
      | cons head₂ rest₂ =>
          rw [physicalValueRel_initialWitness_unique head₁ head₂, ih rest₂]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
