import FirTalos.Adapter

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
