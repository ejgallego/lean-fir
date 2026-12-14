import FirBlueprint.Targets.PapVoidFold

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A successful partial-application argument fold agrees with ordinary
`compileArgs` whenever every parameter in the fixed prefix has a non-void ABI
kind. Remaining unfixed parameters may still be void. -/
theorem papArguments_regular
    {context : Context} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)}
    {code : List Instruction} {fields : Array AbiKind}
    {expected : Array AbiKind}
    (partialOk : compilePartialArguments context target args = .ok (code, fields))
    (checked : checkedDeclarationParameterKinds context.program target = .ok expected)
    (fits : args.size ≤ target.params.size)
    (sizes : expected.size = target.params.size)
    (regular : ∀ p ∈ target.params.extract 0 args.size, ∃ k, checkedAbiKind? p.type = .ok (some k)) :
    compileArgs context args = .ok (code, fields) := by
  apply papArguments_erasedSafe partialOk checked fits sizes
  intro pair mem isVoid
  obtain ⟨k, hk⟩ := regular pair.1 (Array.mem_def.mpr (List.of_mem_zip mem).1)
  simp [hk] at isVoid

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
