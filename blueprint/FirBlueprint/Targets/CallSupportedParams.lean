import FirTalos.ConcreteFinalLcnfTyping

/-! Derive successful declaration parameter classification and arity preservation
from the local declaration check. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean
open Lean.Compiler
open Fir.Wasm
open FirTalos.Concrete

/-- Successful parameter-validation folding implies every parameter admits a
declaration parameter kind. -/
private theorem foldlM_declarationParams_mapM_some
    {p : Fir.LeanIR.ImpureProgram}
    {d : LCNF.Decl .impure}
    {params : List (LCNF.Param .impure)}
    {locals result : LocalKinds}
    (folded :
      params.foldlM (init := locals)
        (fun locals param => do
          if !abiTypeKnown param.type then none
          let kind ← declarationParamKind? p d param
          some (insertLocal locals param.fvarId kind)) =
        some result) :
    ∃ ks, params.mapM (declarationParamKind? p d) = some ks := by
  induction params generalizing locals with
  | nil =>
      exact ⟨[], rfl⟩
  | cons param rest ih =>
      rw [List.foldlM_cons] at folded
      cases hKnown : abiTypeKnown param.type with
      | false =>
          simp [hKnown] at folded
      | true =>
          cases hKind : declarationParamKind? p d param with
          | none =>
              simp [hKnown, hKind] at folded
          | some k =>
              have hRest :
                  rest.foldlM (init := insertLocal locals param.fvarId k)
                    (fun locals param => do
                      if !abiTypeKnown param.type then none
                      let kind ← declarationParamKind? p d param
                      some (insertLocal locals param.fvarId kind)) =
                    some result := by
                simpa [hKnown, hKind] using folded
              obtain ⟨ks, hMap⟩ := ih hRest
              refine ⟨k :: ks, ?_⟩
              simp [List.mapM_cons, hKind, hMap]

/-- The local check classifies every parameter and preserves arity. -/
theorem supported_parameterKinds_of_decl
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    (hDecl : supportedDecl p d = true) :
    ∃ ks, declarationParameterKinds? p d = some ks ∧ ks.size = d.params.size := by
  have hAdd : ∃ locals, addSupportedDeclarationParams? p d = some locals := by
    cases hParams : addSupportedDeclarationParams? p d with
    | none =>
        simp [supportedDecl, hParams] at hDecl
    | some locals =>
        exact ⟨locals, rfl⟩
  obtain ⟨locals, hAdd⟩ := hAdd
  unfold addSupportedDeclarationParams? at hAdd
  rw [← Array.foldlM_toList] at hAdd
  obtain ⟨ksList, hMapList⟩ := foldlM_declarationParams_mapM_some hAdd
  have hKinds : declarationParameterKinds? p d = some ksList.toArray := by
    unfold declarationParameterKinds?
    rw [Array.mapM_eq_mapM_toList]
    simp [hMapList]
  exact ⟨ksList.toArray, hKinds, declarationParameterKinds?_size_of_some hKinds⟩

/-- This also covers supported programs for which no lowering is given. -/
theorem supported_parameterKinds
    {p : Fir.LeanIR.ImpureProgram} {fn : Name} {d : LCNF.Decl .impure}
    (supported : WasmSupported p)
    (found : p.findDecl? fn = some d) :
    ∃ ks, declarationParameterKinds? p d = some ks ∧ ks.size = d.params.size := by
  have member : d ∈ p.decls := Array.mem_of_find?_eq_some found
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at supported
  exact supported_parameterKinds_of_decl ((Array.all_eq_true'.mp supported.1.1) d member)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
