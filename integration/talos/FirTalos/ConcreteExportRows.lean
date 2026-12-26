import FirTalos.ConcreteReuseCapacityCacheCorrectness

namespace FirTalos.Concrete

open Lean
open Lean.Compiler
open Fir.Wasm

section Generated

variable
    {program : Fir.LeanIR.ImpureProgram} {declaration : LCNF.Decl .impure}
    {context : Fir.Wasm.Context} {code : LCNF.Code .impure}
    {source : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    (row : ConcreteGeneratedInternalDeclaration program declaration context
      code source sourceFunction target)

include row in
/-- Every production-generated internal declaration is a symbolic export. -/
theorem ConcreteGeneratedInternalDeclaration.sourceExport_mem
    (lowered : Fir.Wasm.lower program = .ok source) :
    declaration.name ∈ source.exports := by
  have member : declaration ∈ program.decls := Array.mem_of_find?_eq_some row.declarationFound
  obtain ⟨other, otherMember, _, selected⟩ := Fir.Compiler.Coverage.lower_success_function_of_name
    lowered (Array.mem_of_getElem? row.sourceFunctionFound) member row.sourceFunctionName
  rw [← row.sourceFunctionName]
  exact Fir.Compiler.Coverage.lower_success_exported_member lowered otherMember selected

/-- The adapter's executable function-name lookup recovers the exact generated
row. Name uniqueness excludes an external import with the same declaration
name; the retained call-index equation then determines the numeric row. -/
theorem ConcreteGeneratedInternalDeclaration.sourceFunctionIndex_of_lower
    (namesUnique : program.NamesUnique)
    (lowered : Fir.Wasm.lower program = .ok source) :
    source.functions.findIdx? (·.name == declaration.name) =
      some row.sourceFunctionIndex := by
  have noImport := LoweredInternalDeclaration.findImportTarget?_eq_none
    namesUnique lowered row.declarationFound row.declarationBody
  have called := row.callIndexEq
  simp only [callIndex?, noImport,
    findFunctionTarget?, row.targetFunctionIndex_eq] at called
  cases selected : source.functions.findIdx? (·.name == declaration.name) with
  | none => simp [selected] at called
  | some index =>
      have same : index = row.sourceFunctionIndex := by
        simpa [selected] using called
      simp [same]

end Generated

end FirTalos.Concrete
