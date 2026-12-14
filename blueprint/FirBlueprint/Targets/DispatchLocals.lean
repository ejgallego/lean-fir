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

/-- A `let`-declaration binding resolved by `findFVar? (functionBindings sf)`
is strictly below `locals.params.length + locals.locals.length` whenever the
runtime local frame matches the symbolic function's parameter and local
counts. -/
theorem resultIndex_lt_locals_of_findFVar?
    {sf : Fir.Wasm.Function} {decl : LCNF.LetDecl .impure}
    {locals : Wasm.Locals} {resultIndex : Nat}
    (found : findFVar? (functionBindings sf) decl.fvarId = some resultIndex)
    (paramsLen : locals.params.length = sf.params.size)
    (localsLen : locals.locals.length = sf.locals.size) :
    resultIndex < locals.params.length + locals.locals.length := by
  have hlt : resultIndex < (functionBindings sf).length := findFVar?_lt_length found
  simpa [functionBindings, List.length_append, Array.length_toList, paramsLen, localsLen]
    using hlt

/-- End-to-end totality of writing any physical result to the compiled
destination local of `decl` when its slot resolves in `functionBindings sf`
and the runtime local frame matches `sf`'s parameter and local counts. -/
theorem dispatchResultLocal_set?_total
    {sf : Fir.Wasm.Function} {decl : LCNF.LetDecl .impure}
    {locals : Wasm.Locals} {resultIndex : Nat} (physical : Wasm.Value)
    (found : findFVar? (functionBindings sf) decl.fvarId = some resultIndex)
    (paramsLen : locals.params.length = sf.params.size)
    (localsLen : locals.locals.length = sf.locals.size) :
    ∃ updated,
      locals.set? resultIndex physical = some updated ∧
      updated.get resultIndex = some physical ∧
      ∀ i, i ≠ resultIndex → updated.get i = locals.get i :=
  resultLocal_set?_total physical
    (resultIndex_lt_locals_of_findFVar? found paramsLen localsLen)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
