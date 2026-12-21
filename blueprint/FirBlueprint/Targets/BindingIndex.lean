import FirTalos.Adapter
import FirTalos.ConcreteResidualLocalAlignment
import Batteries.Tactic.OpenPrivate

open Lean Fir.Wasm FirTalos

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The compiler and adapter select the same first binding, including in
a row that shadows an older local. No name uniqueness premise is needed. -/
theorem bindingIndex {row : LocalKinds} {id : FVarId} {kind : AbiKind}
    (hit : findLocalKind? row id = some kind) :
    ∃ i, findFVar? row id = some i ∧ row[i]? = some (id, kind) := by
  induction row with
  | nil => contradiction
  | cons pair row ih =>
    obtain ⟨x, k⟩ := pair
    by_cases same : x.name = id.name
    · have eq : x = id := congrArg FVarId.mk same
      subst x
      simp [findLocalKind?] at hit
      exact ⟨0, by simp [findFVar?], by simp [hit]⟩
    · simp [findLocalKind?, same] at hit
      obtain ⟨i, slot, entry⟩ := ih hit
      exact ⟨i+1, by simp [findFVar?, same, slot], entry⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean.Compiler
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment

open FirTalos.Concrete Fir.LeanIR.ImpureHygiene
open private FirTalos.Concrete.declarationParamStep FirTalos.Concrete.declarationParamFold_name_mem
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

/-- Lookups in the complete parameter-and-local table produced by lowering.
A named-call refinement takes precedence over its raw annotation. Join
parameters retain their raw kind when they have no refinement row. -/
theorem collectedBinderKinds {program : ImpureProgram}
    {decl : LCNF.Decl .impure} {body : LCNF.Code .impure} {params slots locals : LocalKinds}
    (code : decl.value = .code body) (hygiene : declHygienic decl = true)
    (hp : addDeclarationParams program decl = .ok params)
    (hs : collectLocals [] body = .ok slots)
    (hl : refineNamedCallLocalKinds program slots body = .ok locals) :
    ∃ raw updates, slots = applyLocalKindInsertions [] raw ∧
      collectLocalKindInsertions body = .ok raw ∧
      collectEffectiveLocalKindUpdates program body = .ok updates ∧
      ∀ id kind, (id, kind) ∈ updates ∨
        ((id, kind) ∈ raw ∧ ∀ u ∈ updates, u.fst.name ≠ id.name) →
        findLocalKind? (params.reverse ++ locals.reverse) id = some kind := by
  unfold collectLocals at hs
  cases hr : collectLocalKindInsertions body with
  | error => simp [hr, Bind.bind, Except.bind] at hs
  | ok raw =>
    change (collectLocalKindInsertions body).bind _ = _ at hs
    simp [hr, Except.bind, pure, Except.pure] at hs
    subst slots
    unfold refineNamedCallLocalKinds at hl
    cases hu : collectEffectiveLocalKindUpdates program body with
    | error => simp [hu, Bind.bind, Except.bind] at hl
    | ok updates =>
      simp [hu, Bind.bind, Except.bind, pure, Except.pure] at hl
      subst locals
      refine ⟨raw, updates, rfl, rfl, rfl, ?_⟩
      intro id kind row
      have hygienic := declHygienic_binderNamesUnique hygiene
      simp only [declBinders, code] at hygienic
      have sub := collectLocalKindInsertions_names_sublist _ _ hr
      have rmem : id ∈ raw.map Prod.fst := by
        rcases row with update | ⟨inserted, _⟩
        · exact (collectEffectiveLocalKindUpdates_names_sublist _ _ _ _ hr hu).subset
            (List.mem_map.mpr ⟨_, update, rfl⟩)
        · exact List.mem_map.mpr ⟨_, inserted, rfl⟩
      apply findLocalKind?_append_eq_some_of_left_avoids
      · intro p present
        have added := hp
        unfold addDeclarationParams at added
        change decl.params.foldlM (FirTalos.Concrete.declarationParamStep program decl) [] = .ok params at added
        rw [← Array.foldlM_toList] at added
        have pmem := FirTalos.Concrete.declarationParamFold_name_mem added (List.mem_reverse.mp present)
        simp only [List.map_nil, List.append_nil] at pmem
        obtain ⟨param, pm, eq⟩ := List.mem_map.mp pmem
        rw [← eq]
        exact (List.pairwise_append.mp hygienic).2.2 _ (List.mem_map.mpr ⟨param, pm, rfl⟩)
          id (sub.subset rmem)
      apply findLocalKind?_reverse_eq_some
      · rw [applyEffectiveLocalKindUpdates_names]
        exact applyLocalKindInsertions_names_nodup [] raw (by simp)
      rcases row with update | ⟨inserted, avoids⟩
      · exact findLocalKind?_of_collected_effective_mem _ _ _ _ _ hr hu hygienic.right_of_append
          _ _ update
      · rw [findLocalKind?_applyEffectiveLocalKindUpdates_of_avoids _ _ id avoids]
        exact findLocalKind?_applyLocalKindInsertions_of_mem _ _ _ _
          (hygienic.right_of_append.sublist sub) inserted

end FirBlueprint.Targets.UnifiedFragment
