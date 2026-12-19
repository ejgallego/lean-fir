import FirTalos.Correctness.Semantics

open Lean Lean.Compiler Fir.Wasm FirTalos FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Writing any physical Wasm value to an in-bounds local index is total:
`locals.set?` succeeds with an updated frame whose slot at `resultIndex`
holds `physical` and whose every other slot agrees with `locals`. No
value-type equality assumption is required. -/
theorem resultLocal_set?_total
    {locals : Wasm.Locals} {resultIndex : Nat} (physical : Wasm.Value)
    (inBounds : resultIndex < locals.params.length + locals.locals.length) :
    ∃ updated,
      locals.set? resultIndex physical = some updated ∧
      updated.get resultIndex = some physical ∧
      ∀ i, i ≠ resultIndex → updated.get i = locals.get i := by
  obtain ⟨updated, hSet⟩ := locals_set?_exists (value := physical) inBounds
  obtain ⟨hAt, hOther⟩ := localUpdate_of_set? hSet
  exact ⟨updated, hSet, hAt, fun i hi => hOther hi⟩

/-- A resolved result slot can be written whenever the bindings fit in
the caller frame. The parameter and local counts need no separate equalities. -/
theorem dispatchResultLocal_set?_total
    {α : Type} {bindings : List (FVarId × α)} {id : FVarId}
    {locals : Wasm.Locals} {resultIndex : Nat} (physical : Wasm.Value)
    (found : findFVar? bindings id = some resultIndex)
    (fits : bindings.length ≤ locals.params.length + locals.locals.length) :
    ∃ updated,
      locals.set? resultIndex physical = some updated ∧
      updated.get resultIndex = some physical ∧
      ∀ i, i ≠ resultIndex → updated.get i = locals.get i :=
  resultLocal_set?_total physical (Nat.lt_of_lt_of_le (findFVar?_lt_length found) fits)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
