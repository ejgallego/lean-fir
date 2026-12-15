import FirBlueprint.Targets.InputPromotion
import FirBlueprint.Targets.InputReadback
import FirBlueprint.Targets.ObjectBoundary

/-! Four-way physical aliasing at the object-boundary pair entry for any
promoted tagged payload.

Two successive production `encodeTagged` calls from `MemoryState.initial`
allocate two distinct promoted heap addresses for the same out-of-range
payload. Under the single resulting concrete heap and well-formed refinement
witness, all four physical argument pairs from `{v₁, v₂} × {v₁, v₂}` refine
`(pair payload payload).args` at `[.tobject, .tobject]`, each physical pair
uniquely determines that semantic argument array, and both addresses decode
back to `payload` via `readTag`. -/

open Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem word32_eq_of_wasm_i32_eq
    {w₁ w₂ : Word32}
    (eq : Wasm.Value.i32 (UInt32.ofNat w₁.value) =
      Wasm.Value.i32 (UInt32.ofNat w₂.value)) :
    w₁ = w₂ := by
  have uintEq : UInt32.ofNat w₁.value = UInt32.ofNat w₂.value :=
    Wasm.Value.i32.inj eq
  simpa [Word32.ofUInt32_ofNat_value] using congrArg Word32.ofUInt32 uintEq

private theorem readTag_of_promoted_physical
    {heap : MemoryState} {w : RefinementWitness} {rt : RuntimeState}
    {word : Word32} {payload : UInt64}
    (tooLarge : maxImmediatePayload < payload.toNat)
    (live : LiveHeapRel heap w rt)
    (rel : PhysicalValueRel w .tagged (.i32 (UInt32.ofNat word.value))
      (.object (.tagged payload))) :
    readTag heap word = .ok payload := by
  generalize hv : Wasm.Value.i32 (UInt32.ofNat word.value) = v at rel
  cases rel with
  | word32 valueRel =>
      have hw : _ = word := word32_eq_of_wasm_i32_eq hv.symm
      subst hw
      cases valueRel with
      | tagged taggedRel =>
          cases taggedRel with
          | immediate _ fits =>
              exact False.elim (Nat.not_le.mpr tooLarge fits)
          | promoted contains =>
              exact (live.promoted payload _ contains).decoded
  | word64 _ | float32Bits _ | float64Bits _ => cases hv

private theorem four_pairs_nodup {α : Type} {v₁ v₂ : α} (ne : v₁ ≠ v₂) :
    ([[v₁, v₁], [v₁, v₂], [v₂, v₁], [v₂, v₂]] : List (List α)).Nodup := by
  simp [List.nodup_cons, ne, ne.symm]

/-- Starting from `MemoryState.initial`, two successive production
`encodeTagged` calls for any out-of-range tagged `payload` yield two distinct
promoted heap words `word₁ ≠ word₂` (and distinct Wasm `i32` values `v₁ ≠ v₂`)
under one well-formed witness `w₂` and concrete heap `heap₂` such that:

1. Both distinct addresses decode back to `payload` via `readTag heap₂`.
2. All four pairwise-distinct physical argument pairs `[ax, bx]` in
   `{v₁, v₂} × {v₁, v₂}` satisfy `ConstructorArgumentsRelated` at
   `[.tobject, .tobject]` for `(pair payload payload).args.toList`.
3. Each of the four physical pairs uniquely determines the semantic argument
   array `(pair payload payload).args`. -/
theorem promoted_pair_four_physical_aliases
    (dispatch : ClosureDispatchTable) (descriptors : ClosureDescriptorTable)
    (payload : UInt64)
    (tooLarge : maxImmediatePayload < payload.toNat) :
    ∃ heap₁ heap₂ word₁ word₂ w₂,
      encodeTagged MemoryState.initial payload = .ok (heap₁, word₁) ∧
      encodeTagged heap₁ payload = .ok (heap₂, word₂) ∧
      word₁ ≠ word₂ ∧
      let v₁ : Wasm.Value := .i32 (UInt32.ofNat word₁.value)
      let v₂ : Wasm.Value := .i32 (UInt32.ofNat word₂.value)
      v₁ ≠ v₂ ∧
      (initialWitness dispatch descriptors).Extends w₂ ∧
      ClosureAllocationsPersistent (initialWitness dispatch descriptors) w₂ ∧
      w₂.WellFormed ∧
      LiveHeapRel heap₂ w₂ ({} : RuntimeState) ∧
      readTag heap₂ word₁ = .ok payload ∧
      readTag heap₂ word₂ = .ok payload ∧
      ([[v₁, v₁], [v₁, v₂], [v₂, v₁], [v₂, v₂]] : List (List Wasm.Value)).Nodup ∧
      ∀ ax bx, (ax = v₁ ∨ ax = v₂) → (bx = v₁ ∨ bx = v₂) →
        ConstructorArgumentsRelated w₂ [.tobject, .tobject] [ax, bx]
          (pair payload payload).args.toList ∧
        ∀ args' : Array Value,
          ConstructorArgumentsRelated w₂ [.tobject, .tobject] [ax, bx] args'.toList →
          args' = (pair payload payload).args := by
  obtain ⟨heap₁, heap₂, word₁, word₂, w₂, enc₁, enc₂, wordNe, valNe,
      ext₂, persist₂, wf₂, live₂, tobj₁, tobj₂, tag₁, tag₂⟩ :=
    encodeTagged_nonunique_physical_representations_initial dispatch descriptors payload tooLarge
  refine ⟨heap₁, heap₂, word₁, word₂, w₂, enc₁, enc₂, wordNe, valNe,
    ext₂, persist₂, wf₂, live₂,
    readTag_of_promoted_physical tooLarge live₂ tag₁,
    readTag_of_promoted_physical tooLarge live₂ tag₂,
    four_pairs_nodup valNe, ?_⟩
  intro ax bx hax hbx
  have relAx :
      PhysicalValueRel w₂ .tobject ax (.object (.tagged payload)) := by
    rcases hax with rfl | rfl
    · exact tobj₁
    · exact tobj₂
  have relBx :
      PhysicalValueRel w₂ .tobject bx (.object (.tagged payload)) := by
    rcases hbx with rfl | rfl
    · exact tobj₁
    · exact tobj₂
  have argsRel :
      ConstructorArgumentsRelated w₂ [.tobject, .tobject] [ax, bx]
        (pair payload payload).args.toList :=
    .cons relAx (.cons relBx .nil)
  refine ⟨argsRel, ?_⟩
  intro args' otherRel
  exact constructorArgumentsRelated_array_unique wf₂ otherRel argsRel

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
