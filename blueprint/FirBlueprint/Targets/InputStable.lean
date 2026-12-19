import FirBlueprint.Targets.CallArgumentGap
import FirTalos.ConcreteCompilerCorrectness

/-! Stability of represented entry inputs (`ConstructorArgumentsRelated`) under
arbitrary refinement-witness extension (`RefinementWitness.Extends`) and precise
source-semantic ABI reclassification (`SemanticValuesAtAbi`), including the
exact heap-vs-tagged specialization conditions from `.tobject`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Erase physical lanes and refinement witnesses from a related argument row to
obtain source-semantic typing at the same ABI kinds. This covers every ABI kind
uniformly, including `.erased`, because `PhysicalValueRel` at `.erased` already
witnesses the semantic `.erased` value. -/
theorem semanticValuesAtAbi_of_constructorArgumentsRelated
    {witness : RefinementWitness}
    {kinds : List AbiKind}
    {physicals : List Wasm.Value}
    {semanticValues : List Value}
    (related :
      ConstructorArgumentsRelated witness kinds physicals semanticValues) :
    SemanticValuesAtAbi kinds semanticValues := by
  induction related with
  | nil => exact .nil
  | cons head _ ih => exact .cons head.semanticValueAtAbi ih

namespace NamedEntry

private theorem semanticValueAtAbi_object_iff {v : Value} :
    SemanticValueAtAbi .object v ↔ ∃ location, v = .object (.heap location) := by
  constructor
  · intro typed
    cases typed
    exact ⟨_, rfl⟩
  · rintro ⟨_, rfl⟩
    exact .object

private theorem semanticValueAtAbi_tagged_iff {v : Value} :
    SemanticValueAtAbi .tagged v ↔ ∃ payload, v = .object (.tagged payload) := by
  constructor
  · intro typed
    cases typed
    exact ⟨_, rfl⟩
  · rintro ⟨_, rfl⟩
    exact .tagged

/-- In a compatible slot, only a precise object result needs a check
on the returned value. The scalar and general object cases are automatic. -/
theorem compatible_return_iff
    {actual expected : AbiKind} {value : Value}
    (compatible : actual.leanCompatible expected = true)
    (typed : SemanticValueAtAbi actual value) :
    SemanticValueAtAbi expected value ↔
      (expected = .object → ∃ l, value = .object (.heap l)) ∧
      (expected = .tagged → ∃ n, value = .object (.tagged n)) := by
  constructor
  · intro result
    exact ⟨fun eq => semanticValueAtAbi_object_iff.mp (eq ▸ result),
      fun eq => semanticValueAtAbi_tagged_iff.mp (eq ▸ result)⟩
  · rintro ⟨heap, tag⟩
    by_cases precise : actual.refines expected = true
    · exact typed.ofRefines precise
    obtain ⟨_, obj, specific, _⟩ :=
      (abiKind_leanCompatible_and_not_refines_iff actual expected).mp
        ⟨compatible, Bool.eq_false_iff.mpr precise⟩
    cases expected <;> simp [AbiKind.isObjectLike] at obj specific
    · exact semanticValueAtAbi_object_iff.mpr (heap rfl)
    · exact semanticValueAtAbi_tagged_iff.mpr (tag rfl)

private theorem semanticValuesAtAbi_append_iff
    {ks₁ ks₂ : List AbiKind} {vs₁ vs₂ : List Value}
    (hlen : ks₁.length = vs₁.length) :
    SemanticValuesAtAbi (ks₁ ++ ks₂) (vs₁ ++ vs₂) ↔
      SemanticValuesAtAbi ks₁ vs₁ ∧ SemanticValuesAtAbi ks₂ vs₂ := by
  induction ks₁ generalizing vs₁ with
  | nil =>
      cases vs₁ with
      | nil =>
          simp only [List.nil_append, iff_and_self]
          intro _
          exact .nil
      | cons _ _ => simp at hlen
  | cons k ks₁ ih =>
      cases vs₁ with
      | nil => simp at hlen
      | cons v vs₁ =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          constructor
          · intro typed
            cases typed with
            | cons head rest =>
                obtain ⟨left, right⟩ := (ih hlen).mp rest
                exact ⟨.cons head left, right⟩
          · rintro ⟨left, right⟩
            cases left with
            | cons head rest =>
                exact .cons head ((ih hlen).mpr ⟨rest, right⟩)

private theorem physicalValueRel_reclassify_iff_of_extends
    {w w' : RefinementWitness} {k k' : AbiKind}
    {physical : Wasm.Value} {v : Value}
    (related : PhysicalValueRel w k physical v)
    (ext : w.Extends w') :
    PhysicalValueRel w' k' physical v ↔ SemanticValueAtAbi k' v :=
  ⟨PhysicalValueRel.semanticValueAtAbi,
    fun typed => (related.witnessExtension ext).ofSemanticValueAtAbi typed⟩

/-- Represented inputs survive arbitrary monotone witness extension (`w.Extends w'`)
without changing their ABI kinds, physical Wasm lanes, or semantic values. -/
theorem inputs_witnessExtension
    {w w' : RefinementWitness} {ks : List AbiKind}
    {physicals : List Wasm.Value} {vs : List Value}
    (related : ConstructorArgumentsRelated w ks physicals vs)
    (ext : w.Extends w') :
    ConstructorArgumentsRelated w' ks physicals vs := by
  induction related with
  | nil => exact .nil
  | cons head _ ih => exact .cons (head.witnessExtension ext) ih

/-- Represented inputs survive arbitrary monotone witness extension (`w.Extends w'`)
together with precise source-semantic ABI reclassification (`SemanticValuesAtAbi ks' vs`),
without requiring directional kind refinement between `ks` and `ks'`. -/
theorem inputs_reclassify_of_extends
    {w w' : RefinementWitness} {ks ks' : List AbiKind}
    {physicals : List Wasm.Value} {vs : List Value}
    (related : ConstructorArgumentsRelated w ks physicals vs)
    (ext : w.Extends w')
    (typed : SemanticValuesAtAbi ks' vs) :
    ConstructorArgumentsRelated w' ks' physicals vs :=
  (inputs_witnessExtension related ext).ofSemanticValuesAtAbi typed

/-- Given represented inputs under `w` and a monotone extension `w.Extends w'`,
re-representing the same physical values at any new ABI row `ks'` under `w'` is
equivalent to source-semantic typing of `vs` at `ks'`. -/
theorem inputs_reclassify_iff_of_extends
    {w w' : RefinementWitness} {ks ks' : List AbiKind}
    {physicals : List Wasm.Value} {vs : List Value}
    (related : ConstructorArgumentsRelated w ks physicals vs)
    (ext : w.Extends w') :
    ConstructorArgumentsRelated w' ks' physicals vs ↔
      SemanticValuesAtAbi ks' vs :=
  ⟨semanticValuesAtAbi_of_constructorArgumentsRelated, inputs_reclassify_of_extends related ext⟩

/-- Reclassifying a `.tobject`-represented physical value to exact `.object`
under any witness extension `w.Extends w'` holds if and only if the source value
is a heap reference `.object (.heap _)`. -/
theorem physicalValueRel_tobject_to_object_iff_of_extends
    {w w' : RefinementWitness} {physical : Wasm.Value} {v : Value}
    (related : PhysicalValueRel w .tobject physical v)
    (ext : w.Extends w') :
    PhysicalValueRel w' .object physical v ↔
      ∃ location, v = .object (.heap location) :=
  (physicalValueRel_reclassify_iff_of_extends related ext).trans
    semanticValueAtAbi_object_iff

/-- Reclassifying a `.tobject`-represented physical value to exact `.tagged`
under any witness extension `w.Extends w'` holds if and only if the source value
is a tagged object `.object (.tagged _)`. -/
theorem physicalValueRel_tobject_to_tagged_iff_of_extends
    {w w' : RefinementWitness} {physical : Wasm.Value} {v : Value}
    (related : PhysicalValueRel w .tobject physical v)
    (ext : w.Extends w') :
    PhysicalValueRel w' .tagged physical v ↔
      ∃ payload, v = .object (.tagged payload) :=
  (physicalValueRel_reclassify_iff_of_extends related ext).trans
    semanticValueAtAbi_tagged_iff

/-- In any represented argument row, reclassifying one `.tobject` slot to exact
`.object` under `w.Extends w'` holds if and only if that slot's source value is
a heap reference `.object (.heap _)`. -/
theorem inputs_tobject_to_object_iff_of_extends
    {w w' : RefinementWitness} {ks₁ ks₂ : List AbiKind}
    {physicals : List Wasm.Value} {vs₁ vs₂ : List Value} {v : Value}
    (hlen : ks₁.length = vs₁.length)
    (related : ConstructorArgumentsRelated w (ks₁ ++ .tobject :: ks₂) physicals
      (vs₁ ++ v :: vs₂))
    (ext : w.Extends w') :
    ConstructorArgumentsRelated w' (ks₁ ++ .object :: ks₂) physicals
      (vs₁ ++ v :: vs₂) ↔
      ∃ location, v = .object (.heap location) := by
  rw [inputs_reclassify_iff_of_extends related ext, semanticValuesAtAbi_append_iff hlen]
  have ⟨leftTyped, restTyped⟩ :=
    (semanticValuesAtAbi_append_iff hlen).mp (semanticValuesAtAbi_of_constructorArgumentsRelated related)
  cases restTyped with
  | cons _ rightTyped =>
      constructor
      · rintro ⟨_, tailTyped⟩
        cases tailTyped with
        | cons headTyped _ => exact semanticValueAtAbi_object_iff.mp headTyped
      · intro isHeap
        exact ⟨leftTyped, .cons (semanticValueAtAbi_object_iff.mpr isHeap) rightTyped⟩

/-- In any represented argument row, reclassifying one `.tobject` slot to exact
`.tagged` under `w.Extends w'` holds if and only if that slot's source value is
a tagged object `.object (.tagged _)`. -/
theorem inputs_tobject_to_tagged_iff_of_extends
    {w w' : RefinementWitness} {ks₁ ks₂ : List AbiKind}
    {physicals : List Wasm.Value} {vs₁ vs₂ : List Value} {v : Value}
    (hlen : ks₁.length = vs₁.length)
    (related : ConstructorArgumentsRelated w (ks₁ ++ .tobject :: ks₂) physicals
      (vs₁ ++ v :: vs₂))
    (ext : w.Extends w') :
    ConstructorArgumentsRelated w' (ks₁ ++ .tagged :: ks₂) physicals
      (vs₁ ++ v :: vs₂) ↔
      ∃ payload, v = .object (.tagged payload) := by
  rw [inputs_reclassify_iff_of_extends related ext, semanticValuesAtAbi_append_iff hlen]
  have ⟨leftTyped, restTyped⟩ :=
    (semanticValuesAtAbi_append_iff hlen).mp (semanticValuesAtAbi_of_constructorArgumentsRelated related)
  cases restTyped with
  | cons _ rightTyped =>
      constructor
      · rintro ⟨_, tailTyped⟩
        cases tailTyped with
        | cons headTyped _ => exact semanticValueAtAbi_tagged_iff.mp headTyped
      · intro isTagged
        exact ⟨leftTyped, .cons (semanticValueAtAbi_tagged_iff.mpr isTagged) rightTyped⟩

end NamedEntry

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
