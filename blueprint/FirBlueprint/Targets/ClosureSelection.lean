import Fir.Wasm.Lower

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Characterize membership in a compiler context's effective closure-candidate
table when `closureCandidates?` comes from `lowerWithClosureTargetFilter`. -/
theorem closureSelection_iff
    {context : Fir.Wasm.Context} {names? : Option (Array Name)}
    {target : LCNF.Decl .impure}
    (candidates : context.closureCandidates? =
      names?.map fun names =>
        context.program.decls.filter fun d => names.contains d.name) :
    target ∈ (context.closureCandidates?.getD context.program.decls).toList ↔
      target ∈ context.program.decls.toList ∧
        names?.elim True (fun names => names.contains target.name = true) := by
  rw [candidates]
  cases names? with
  | none =>
    simp
  | some names =>
    simp

/-- From a declaration lookup in `context.program` and membership of its name
in the optional closure-target filter, derive both target membership in the
effective closure-candidate table (`selectedTarget`) and the universal
program-membership invariant (`selectedTargetsFromProgram`) for
`SaturatedClosureCallSite`. -/
theorem closureSelection_of_lookup
    {context : Fir.Wasm.Context} {names? : Option (Array Name)}
    {fn : Name} {target : LCNF.Decl .impure}
    (candidates : context.closureCandidates? =
      names?.map fun names =>
        context.program.decls.filter fun d => names.contains d.name)
    (found : context.program.findDecl? fn = some target)
    (allowed : names?.elim True (fun names => names.contains fn = true)) :
    target ∈ (context.closureCandidates?.getD context.program.decls).toList ∧
      ∀ t ∈ (context.closureCandidates?.getD context.program.decls).toList,
        t ∈ context.program.decls.toList := by
  have targetMem : target ∈ context.program.decls.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  have nameEq : target.name = fn :=
    beq_iff_eq.mp
      (Array.find?_some (p := fun d : LCNF.Decl .impure => d.name == fn) found)
  refine ⟨(closureSelection_iff candidates).mpr ⟨targetMem, ?_⟩, ?_⟩
  · rw [nameEq]
    exact allowed
  · intro t ht
    exact ((closureSelection_iff candidates).mp ht).1

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
