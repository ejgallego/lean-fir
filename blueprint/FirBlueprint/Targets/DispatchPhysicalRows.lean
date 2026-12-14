import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem constructorArgumentsRelated_length
    {witness : RefinementWitness}
    {kinds : List AbiKind}
    {physicalArgs : List Wasm.Value}
    {values : List Value}
    (related : ConstructorArgumentsRelated witness kinds physicalArgs values) :
    physicalArgs.length = values.length := by
  induction related with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Split a pointwise argument relation across an append boundary whose
prefix ABI and semantic lists have equal length. -/
theorem constructorArgumentsRelated_split
    {witness : RefinementWitness}
    {kindsPrefix kindsSuffix : List AbiKind}
    {physicalArgs : List Wasm.Value}
    {valuesPrefix valuesSuffix : List Value}
    (related :
      ConstructorArgumentsRelated witness (kindsPrefix ++ kindsSuffix)
        physicalArgs (valuesPrefix ++ valuesSuffix))
    (prefixLength : kindsPrefix.length = valuesPrefix.length) :
    ∃ physicalPrefix physicalSuffix,
      physicalArgs = physicalPrefix ++ physicalSuffix ∧
      physicalPrefix.length = valuesPrefix.length ∧
      physicalSuffix.length = valuesSuffix.length ∧
      ConstructorArgumentsRelated witness kindsPrefix physicalPrefix valuesPrefix ∧
      ConstructorArgumentsRelated witness kindsSuffix physicalSuffix valuesSuffix := by
  induction kindsPrefix generalizing valuesPrefix physicalArgs with
  | nil =>
      cases valuesPrefix with
      | nil =>
          simp only [List.nil_append] at related
          exact ⟨[], physicalArgs, rfl, rfl,
            constructorArgumentsRelated_length related, .nil, related⟩
      | cons _ _ =>
          simp at prefixLength
  | cons _ rest ih =>
      cases valuesPrefix with
      | nil =>
          simp at prefixLength
      | cons _ valuesRest =>
          simp only [List.cons_append] at related
          cases related with
          | cons headRelated tailRelated =>
              rename_i physicalHead _
              obtain ⟨physicalPrefix, physicalSuffix, tailEq, prefixLen, suffixLen,
                  prefixRelated, suffixRelated⟩ :=
                ih tailRelated (Nat.succ.inj prefixLength)
              refine ⟨physicalHead :: physicalPrefix, physicalSuffix, ?_, ?_, suffixLen,
                .cons headRelated prefixRelated, suffixRelated⟩
              · simp [tailEq]
              · simp [prefixLen]

/-- Exact split of the physical argument row for a resolved saturated closure
call into its fixed-capture prefix and ordinary-argument suffix.

Each half is related against the corresponding slice of the resolved
declaration's expected `parameterKinds` without assuming equality between
expected capture kinds and any runtime allocation descriptor. -/
theorem saturatedClosureCall_physicalArgs_split
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite context decl sourceEnv}
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    {witness : RefinementWitness}
    {physicalArgs : List Wasm.Value}
    (related :
      ConstructorArgumentsRelated witness r.parameterKinds.toList
        physicalArgs (r.captures ++ site.semanticArgs).toList) :
    ∃ physicalCaptures physicalSuffix,
      physicalArgs = physicalCaptures ++ physicalSuffix ∧
      physicalCaptures.length = r.captures.size ∧
      physicalSuffix.length = site.semanticArgs.size ∧
      ConstructorArgumentsRelated witness
        (r.parameterKinds.extract 0 r.captures.size).toList
        physicalCaptures r.captures.toList ∧
      ConstructorArgumentsRelated witness
        (r.parameterKinds.extract r.captures.size r.parameterKinds.size).toList
        physicalSuffix site.semanticArgs.toList := by
  rw [← r.parameterKinds_partition, Array.toList_append] at related
  have prefixLen :
      (r.parameterKinds.extract 0 r.captures.size).toList.length =
        r.captures.toList.length := by
    have capturesLe : r.captures.size ≤ r.parameterKinds.size :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq r.saturated)
    simp [Nat.min_eq_left capturesLe]
  obtain ⟨physicalCaptures, physicalSuffix, splitEq, capturesLen, suffixLen,
      capturesRelated, suffixRelated⟩ :=
    constructorArgumentsRelated_split related prefixLen
  exact ⟨physicalCaptures, physicalSuffix, splitEq,
    capturesLen.trans r.captures.length_toList,
    suffixLen.trans site.semanticArgs.length_toList,
    capturesRelated, suffixRelated⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
