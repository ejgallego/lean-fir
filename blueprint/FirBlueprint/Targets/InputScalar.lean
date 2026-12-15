import FirTalos.ConcreteRuntime

/-! Executable concrete-lane encoder for witness-independent ABI shapes (all
scalars with exact IEEE-754 bit patterns for floats, 64-bit `usize`, `erased`,
and empty reuse tokens), together with exact `ValueRel` soundness/converse and
existence from `SemanticValueAtAbi`. -/

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem word32_eq_of_value {a b : Word32} (h : a.value = b.value) : a = b := by
  cases a
  cases b
  simp only at h
  subst h
  rfl

/-- Executable concrete-lane encoder for witness-independent ABI shapes:
all scalar kinds (retaining exact IEEE-754 raw bit patterns for `float32` and
`float`), 64-bit `usize`, `erased`, and empty reuse tokens (`reuseToken none`).
Object references (heap or tagged) and nonempty reuse tokens depend on concrete
heap/witness state and return `none`. -/
def basicLane? : AbiKind → Value → Option LaneValue
  | .erased, .erased => some (.word32 Word32.zero)
  | .reuseToken, .reuseToken none => some (.word32 Word32.zero)
  | .uint8, .scalar (.uint8 value) => some (.word32 (Word32.ofUInt8 value))
  | .uint16, .scalar (.uint16 value) => some (.word32 (Word32.ofUInt16 value))
  | .uint32, .scalar (.uint32 value) => some (.word32 (Word32.ofUInt32 value))
  | .uint64, .scalar (.uint64 value) => some (.word64 value)
  | .float32, .scalar (.float32Bits bits) => some (.float32Bits bits)
  | .float, .scalar (.float64Bits bits) => some (.float64Bits bits)
  | .usize, .usize value => some (.word64 value)
  | _, _ => none

/-- Object references (heap or tagged) are never encoded by `basicLane?`. -/
theorem basicLane?_object (k : AbiKind) (ref : ObjectRef) :
    basicLane? k (.object ref) = none := by
  cases k <;> rfl

/-- Nonempty reuse tokens are never encoded by `basicLane?`. -/
theorem basicLane?_reuseSome (k : AbiKind) (loc : Location) :
    basicLane? k (.reuseToken (some loc)) = none := by
  cases k <;> rfl

/-- Every lane produced by `basicLane?` refines the semantic value at the
requested ABI kind under every refinement witness. -/
theorem basicLane?_sound
    {w : RefinementWitness} {k : AbiKind} {v : Value} {lane : LaneValue}
    (h : basicLane? k v = some lane) :
    ValueRel w k lane v := by
  cases k <;> cases v <;> simp only [basicLane?] at h
  case erased.erased =>
    cases h
    exact .erased
  case reuseToken.reuseToken loc? =>
    cases loc? with
    | none =>
        cases h
        exact .reuseNone
    | some _ =>
        cases h
  case uint8.scalar sv =>
    cases sv with
    | uint8 _ => cases h; exact .uint8 rfl
    | _ => cases h
  case uint16.scalar sv =>
    cases sv with
    | uint16 _ => cases h; exact .uint16 rfl
    | _ => cases h
  case uint32.scalar sv =>
    cases sv with
    | uint32 _ => cases h; exact .uint32 rfl
    | _ => cases h
  case uint64.scalar sv =>
    cases sv with
    | uint64 _ => cases h; exact .uint64
    | _ => cases h
  case usize.usize _ =>
    cases h
    exact .usize
  case float32.scalar sv =>
    cases sv with
    | float32Bits _ => cases h; exact .float32Bits
    | _ => cases h
  case float.scalar sv =>
    cases sv with
    | float64Bits _ => cases h; exact .float64Bits
    | _ => cases h
  all_goals cases h

/-- Converse exactness: on every non-object, non-`reuseToken (some _)` semantic
value, `ValueRel` uniquely determines the concrete lane as `basicLane? k v`
(with exact bitwise equality on IEEE-754 float bit patterns). -/
theorem basicLane?_of_valueRel
    {w : RefinementWitness} {k : AbiKind} {lane : LaneValue} {v : Value}
    (hrel : ValueRel w k lane v)
    (hnotObj : ∀ ref, v ≠ .object ref)
    (hnotReuse : ∀ loc, v ≠ .reuseToken (some loc)) :
    basicLane? k v = some lane := by
  cases hrel with
  | object _ => exact False.elim (hnotObj _ rfl)
  | tagged _ => exact False.elim (hnotObj _ rfl)
  | tobject _ => exact False.elim (hnotObj _ rfl)
  | erased => rfl
  | reuseNone => rfl
  | reuseSome _ => exact False.elim (hnotReuse _ rfl)
  | uint8 encoded =>
      have hword : Word32.ofUInt8 _ = _ := word32_eq_of_value encoded.symm
      exact congrArg (fun x => some (LaneValue.word32 x)) hword
  | uint16 encoded =>
      have hword : Word32.ofUInt16 _ = _ := word32_eq_of_value encoded.symm
      exact congrArg (fun x => some (LaneValue.word32 x)) hword
  | uint32 encoded =>
      have hword : Word32.ofUInt32 _ = _ := word32_eq_of_value encoded.symm
      exact congrArg (fun x => some (LaneValue.word32 x)) hword
  | uint64 => rfl
  | float32Bits => rfl
  | float64Bits => rfl
  | usize => rfl

/-- Exact equivalence between `basicLane?` and `ValueRel` on basic shapes
(neither `.object _` nor `.reuseToken (some _)`). -/
theorem basicLane?_eq_some_iff
    {w : RefinementWitness} {k : AbiKind} {lane : LaneValue} {v : Value}
    (hnotObj : ∀ ref, v ≠ .object ref)
    (hnotReuse : ∀ loc, v ≠ .reuseToken (some loc)) :
    basicLane? k v = some lane ↔ ValueRel w k lane v :=
  ⟨basicLane?_sound, fun hrel => basicLane?_of_valueRel hrel hnotObj hnotReuse⟩

/-- Whenever `basicLane? k v` is defined, any concrete lane related to `(k, v)`
by `ValueRel` equals the lane returned by `basicLane? k v`. -/
theorem basicLane?_unique_of_valueRel
    {w : RefinementWitness} {k : AbiKind} {lane lane' : LaneValue} {v : Value}
    (hdef : basicLane? k v = some lane')
    (hrel : ValueRel w k lane v) :
    lane = lane' := by
  have hnotObj : ∀ ref, v ≠ .object ref := by
    intro ref heq
    subst heq
    rw [basicLane?_object] at hdef
    cases hdef
  have hnotReuse : ∀ loc, v ≠ .reuseToken (some loc) := by
    intro loc heq
    subst heq
    rw [basicLane?_reuseSome] at hdef
    cases hdef
  exact Option.some.inj ((basicLane?_of_valueRel hrel hnotObj hnotReuse).symm.trans hdef)

/-- Existence from source-semantic ABI typing: every `SemanticValueAtAbi k v`
excluding `.object _` and `.reuseToken (some _)` has an executable concrete
lane produced by `basicLane? k v` that refines `v` under every witness.
No range side-condition on `usize` is needed because `wasm32-lean64` models
`usize` as a full 64-bit `word64` lane. -/
theorem exists_basicLane?_of_semanticValueAtAbi
    {k : AbiKind} {v : Value}
    (hsem : SemanticValueAtAbi k v)
    (hnotObj : ∀ ref, v ≠ .object ref)
    (hnotReuse : ∀ loc, v ≠ .reuseToken (some loc)) :
    ∃ lane, basicLane? k v = some lane ∧ ∀ w, ValueRel w k lane v := by
  cases hsem with
  | object => exact False.elim (hnotObj _ rfl)
  | tagged => exact False.elim (hnotObj _ rfl)
  | tobject _ => exact False.elim (hnotObj _ rfl)
  | reuseSome => exact False.elim (hnotReuse _ rfl)
  | erased => exact ⟨.word32 Word32.zero, rfl, fun _ => .erased⟩
  | reuseNone => exact ⟨.word32 Word32.zero, rfl, fun _ => .reuseNone⟩
  | uint8 => exact ⟨.word32 (Word32.ofUInt8 _), rfl, fun _ => .uint8 rfl⟩
  | uint16 => exact ⟨.word32 (Word32.ofUInt16 _), rfl, fun _ => .uint16 rfl⟩
  | uint32 => exact ⟨.word32 (Word32.ofUInt32 _), rfl, fun _ => .uint32 rfl⟩
  | uint64 => exact ⟨.word64 _, rfl, fun _ => .uint64⟩
  | float32Bits => exact ⟨.float32Bits _, rfl, fun _ => .float32Bits⟩
  | float64Bits => exact ⟨.float64Bits _, rfl, fun _ => .float64Bits⟩
  | usize => exact ⟨.word64 _, rfl, fun _ => .usize⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
