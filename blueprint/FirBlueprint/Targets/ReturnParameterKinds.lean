import FirTalos.ConcreteFinalLcnfTyping

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private def validatedDeclarationParamStep
    (p : Fir.LeanIR.ImpureProgram) (d : LCNF.Decl .impure)
    (locals : LocalKinds) (param : LCNF.Param .impure) : Option LocalKinds :=
  if !abiTypeKnown param.type then
    none
  else do
    let kind ← declarationParamKind? p d param
    some (insertLocal locals param.fvarId kind)

private theorem validatedDeclarationParamFold_eq_foldl_zip
    (p : Fir.LeanIR.ImpureProgram) (d : LCNF.Decl .impure)
    (params : List (LCNF.Param .impure)) :
    ∀ {init locals : LocalKinds} {ks : List AbiKind},
      params.foldlM (validatedDeclarationParamStep p d) init = some locals →
      params.mapM (declarationParamKind? p d) = some ks →
      locals = (params.zip ks).foldl (init := init) fun acc pair =>
        insertLocal acc pair.fst.fvarId pair.snd := by
  induction params with
  | nil =>
      intro init locals ks hFold hMap
      have hLocals : init = locals := by simpa using hFold
      have hKs : ks = [] := by simpa using hMap.symm
      subst hLocals hKs
      rfl
  | cons param rest ih =>
      intro init locals ks hFold hMap
      rw [List.foldlM_cons] at hFold
      rw [List.mapM_cons] at hMap
      cases hHead : declarationParamKind? p d param with
      | none =>
          simp [hHead] at hMap
      | some k =>
          cases hTail : rest.mapM (declarationParamKind? p d) with
          | none =>
              simp [hHead, hTail] at hMap
          | some ksRest =>
              have hKs : ks = k :: ksRest := by
                simpa [hHead, hTail] using hMap.symm
              subst hKs
              cases hKnown : abiTypeKnown param.type with
              | false =>
                  simp [validatedDeclarationParamStep, hKnown] at hFold
              | true =>
                  have hStep :
                      validatedDeclarationParamStep p d init param =
                        some (insertLocal init param.fvarId k) := by
                    simp [validatedDeclarationParamStep, hKnown, hHead]
                  rw [hStep] at hFold
                  exact ih hFold hTail

private theorem arrayMapM_toList_eq_some
    {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) :
    xs.toList.mapM f = some ys.toList := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hList : xs.toList.mapM f with
  | none => simp [hList] at h
  | some zs =>
      have hArr : zs.toArray = ys := by simpa [hList] using h
      subst hArr
      simp

/-- Successful declaration-parameter validation computes the exact same
left-to-right local-kind row as `semanticParameterLocalKinds` driven by
`declarationParameterKinds?`, for any declaration (including erased/void lanes
and without assuming parameter uniqueness). -/
theorem validated_semantic_parameters
    {p : Fir.LeanIR.ImpureProgram}
    {d : LCNF.Decl .impure}
    {locals : LocalKinds}
    {ks : Array AbiKind}
    (hParams : addSupportedDeclarationParams? p d = some locals)
    (hKinds : declarationParameterKinds? p d = some ks) :
    locals = semanticParameterLocalKinds d.params.toList ks.toList := by
  unfold addSupportedDeclarationParams? at hParams
  change d.params.foldlM (validatedDeclarationParamStep p d) [] = some locals at hParams
  rw [← Array.foldlM_toList] at hParams
  unfold declarationParameterKinds? at hKinds
  have hMap : d.params.toList.mapM (declarationParamKind? p d) = some ks.toList :=
    arrayMapM_toList_eq_some hKinds
  exact validatedDeclarationParamFold_eq_foldl_zip p d d.params.toList hParams hMap

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
