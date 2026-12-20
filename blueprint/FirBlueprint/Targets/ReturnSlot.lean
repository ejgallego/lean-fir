import FirBlueprint.Targets.NamedAlias

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A successful binding of distinct parameters fixes both the name and the
value at the same index. This applies to any argument row, including a
capture prefix followed by the arguments supplied at a call. -/
theorem lookup_bindParams_value_iff
    {params : Array (LCNF.Param .impure)} {args : Array Value} {env : Env}
    {id : FVarId} {value : Value}
    (distinct : (params.map (·.fvarId)).toList.Nodup)
    (bound : bindParams params args = .ok env) :
    lookup env id = some value ↔
      ∃ (i : Nat) (p : LCNF.Param .impure),
        params[i]? = some p ∧ p.fvarId = id ∧ args[i]? = some value := by
  constructor
  · intro hit
    obtain ⟨p, mem, same⟩ := (lookup_bindParams_iff bound).mp ⟨value, hit⟩
    have eq : p.fvarId = id := congrArg FVarId.mk same
    subst id
    obtain ⟨i, hp⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at hp
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hp
    rw [NamedEntry.lookup_bindParams_getElem distinct bound i hi] at hit
    have hj : i < args.size := by rwa [NamedEntry.bindParams_size_eq bound]
    exact ⟨i, _, Array.getElem?_eq_getElem hi, rfl, (Array.getElem?_eq_getElem hj).trans hit⟩
  · rintro ⟨i, p, hp, rfl, ha⟩
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hp
    obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp ha
    exact NamedEntry.lookup_bindParams_getElem distinct bound i hi

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
