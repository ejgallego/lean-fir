import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.ReturnProjectionCallee
import FirBlueprint.Targets.ReturnIdentityABI
import FirBlueprint.Targets.ReturnKindAt

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private fvarForwardedToErasedParameterAux from Fir.Wasm.Lower

private theorem list_mapM_option_getElem?
    {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (hMap : xs.mapM f = some ys) {i : Nat} {x : α} {y : β}
    (hx : xs[i]? = some x) (hf : f x = some y) :
    ys[i]? = some y := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons a as ih =>
      simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at hMap
      cases ha : f a with
      | none => simp [ha] at hMap
      | some b =>
          rw [ha] at hMap
          cases has : as.mapM f with
          | none => simp [has] at hMap
          | some bs =>
              rw [has] at hMap
              cases Option.some.inj hMap
              cases i with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
                  subst hx
                  rw [ha] at hf
                  cases Option.some.inj hf
                  rfl
              | succ i =>
                  simp only [List.getElem?_cons_succ] at hx ⊢
                  exact ih has hx

private theorem array_mapM_option_getElem?
    {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (hMap : xs.mapM f = some ys) {i : Nat} {x : α} {y : β}
    (hx : xs[i]? = some x) (hf : f x = some y) :
    ys[i]? = some y := by
  rw [Array.mapM_eq_mapM_toList] at hMap
  cases hList : xs.toList.mapM f with
  | none => simp [hList] at hMap
  | some bs =>
      have hArr : bs.toArray = ys := by simpa [hList] using hMap
      subst hArr
      have hx' : xs.toList[i]? = some x := by simpa using hx
      simpa using list_mapM_option_getElem? hList hx' hf

/-- Only the parameters reached by the call need the general object
kind. Every subinterval of this prefix has the same classification in
the compiler's effective kind row. -/
theorem object_parameter_slice
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {params : Array AbiKind} {n lo hi : Nat}
    (parameters : declarationParameterKinds? program d = some params)
    (objects : ∀ p ∈ d.params.extract 0 n, declarationParamKind? program d p = some .tobject)
    (ends : hi ≤ n) :
    ∀ k ∈ params.extract lo hi, k = .tobject := by
  have count := declarationParameterKinds?_size_of_some parameters
  intro k hk
  obtain ⟨i, h, rfl⟩ := Array.mem_extract_iff_getElem.mp hk
  have index : lo + i < d.params.size := by omega
  have found := objects d.params[lo + i]
    (Array.mem_extract_iff_getElem.mpr ⟨lo + i, by omega, by simp⟩)
  have read := array_mapM_option_getElem? parameters (Array.getElem?_eq_getElem index) found
  exact Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans read)

/-- In a declaration whose body is a direct `.return id`, no parameter is
forwarded to an erased sink, so `erasedOnlyParameter` is `false` for every
parameter. Consequently, any parameter with a direct ABI kind `some kind`
retains that exact kind under `declarationParamKind?`.

In general (for non-return bodies or `void` parameters with `abiKind? = .ok none`),
effective parameter kinds can differ from direct parameter kinds because
`declarationParamKind?` refines erased-only `.tobject`/`.tagged` carriers and
`void` parameters to `.erased`. -/
theorem declarationParamKind?_of_return
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {id : FVarId} {param : LCNF.Param .impure} {kind : AbiKind}
    (value : d.value = .code (.return id))
    (direct : abiKind? param.type = .ok (some kind)) :
    declarationParamKind? program d param = some kind := by
  have hNotForwarded : fvarForwardedToErasedParameter program param.fvarId (.return id) = false := by
    simp [fvarForwardedToErasedParameter, fvarForwardedToErasedParameterAux]
  have hNotErased : erasedOnlyParameter program d param = false := by
    simp [erasedOnlyParameter, value, hNotForwarded]
  simp [declarationParamKind?, direct, hNotErased]

/-- For a resolved call whose callee body is `.return id`, any parameter at
position `i` with direct ABI kind `some kind` has effective parameter kind
`r.parameterKinds[i]? = some kind`. -/
theorem parameterKind_at_index_of_return
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {runtime : RuntimeState}
    {site : SaturatedClosureCallSite context decl env}
    (r : SaturatedClosureCallResolution context runtime site)
    {id : FVarId} {i : Nat} {param : LCNF.Param .impure} {kind : AbiKind}
    (body : r.calleeCode = .return id)
    (paramAt : r.target.params[i]? = some param)
    (direct : abiKind? param.type = .ok (some kind)) :
    r.parameterKinds[i]? = some kind := by
  have hVal : r.target.value = .code (.return id) :=
    r.bodyEq.trans (congrArg LCNF.DeclValue.code body)
  have hParamKind : declarationParamKind? context.program r.target param = some kind :=
    declarationParamKind?_of_return hVal direct
  exact array_mapM_option_getElem? r.parametersKnown paramAt hParamKind

/-- For a two-parameter direct-return resolved call whose parameters both have
direct ABI kinds `k₁` and `k₂`, the effective parameter-kind array
`r.parameterKinds` agrees exactly with `#[k₁, k₂]`. -/
theorem parameterKinds_of_two_param_return
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {runtime : RuntimeState}
    {site : SaturatedClosureCallSite context decl env}
    (r : SaturatedClosureCallResolution context runtime site)
    {p₁ p₂ : LCNF.Param .impure} {id : FVarId} {k₁ k₂ : AbiKind}
    (body : r.calleeCode = .return id)
    (params : r.target.params = #[p₁, p₂])
    (p₁Kind : abiKind? p₁.type = .ok (some k₁))
    (p₂Kind : abiKind? p₂.type = .ok (some k₂)) :
    r.parameterKinds = #[k₁, k₂] := by
  have hVal : r.target.value = .code (.return id) :=
    r.bodyEq.trans (congrArg LCNF.DeclValue.code body)
  have hK₁ : declarationParamKind? context.program r.target p₁ = some k₁ :=
    declarationParamKind?_of_return hVal p₁Kind
  have hK₂ : declarationParamKind? context.program r.target p₂ = some k₂ :=
    declarationParamKind?_of_return hVal p₂Kind
  have hKnown : declarationParameterKinds? context.program r.target = some #[k₁, k₂] := by
    unfold declarationParameterKinds?
    rw [params, Array.mapM_eq_mapM_toList]
    simp [hK₁, hK₂]
  exact Option.some.inj (r.parametersKnown.symm.trans hKnown)

/-- For any resolved call `r` returning parameter `id` at position `i`, distinct
target parameter names and a parameter ABI kind refining `r.targetResultKind`
establish `ProjectionSafe r id`. -/
theorem projectionSafe_of_return_param
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {runtime : RuntimeState}
    {site : SaturatedClosureCallSite context decl env}
    (r : SaturatedClosureCallResolution context runtime site)
    {id : FVarId} {i : Nat} {param : LCNF.Param .impure} {kind : AbiKind}
    (_body : r.calleeCode = .return id)
    (distinct : r.target.params.toList.Pairwise (fun a b => a.fvarId.name ≠ b.fvarId.name))
    (paramAt : r.target.params[i]? = some param)
    (paramId : param.fvarId = id)
    (kindAt : r.parameterKinds[i]? = some kind)
    (refines : kind.refines r.targetResultKind = true) :
    ProjectionSafe r id := by
  intro foundKind found
  have hAt :
      findLocalKind?
          (semanticParameterLocalKinds r.target.params.toList r.parameterKinds.toList) id =
        some kind := by
    rw [← paramId]
    exact parameter_kind_at_index distinct paramAt kindAt
  have hEq : foundKind = kind := Option.some.inj (found.symm.trans hAt)
  exact Or.inl (hEq ▸ refines)

/-- For a two-parameter projection with distinct parameter names and direct
parameter ABI kinds `k₁`, `k₂`, if the returned parameter's kind `kind` refines
the declared result kind `declared`, then `r.targetResultKind = kind` (via
`straight_return_two_param_result`) and `ProjectionSafe r id` holds without
assuming agreement of direct and effective parameter kinds in general. -/
theorem projectionSafe_of_two_param_return
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {runtime : RuntimeState}
    {site : SaturatedClosureCallSite context decl env}
    (r : SaturatedClosureCallResolution context runtime site)
    {p₁ p₂ : LCNF.Param .impure} {id : FVarId}
    {declared k₁ k₂ kind : AbiKind}
    (body : r.calleeCode = .return id)
    (params : r.target.params = #[p₁, p₂])
    (distinct : p₁.fvarId.name ≠ p₂.fvarId.name)
    (declaredKind : abiKind? r.target.type = .ok (some declared))
    (p₁Kind : abiKind? p₁.type = .ok (some k₁))
    (p₂Kind : abiKind? p₂.type = .ok (some k₂))
    (selected : (p₁.fvarId = id ∧ kind = k₁) ∨ (p₂.fvarId = id ∧ kind = k₂))
    (refines : kind.refines declared = true) :
    ProjectionSafe r id ∧ r.targetResultKind = kind := by
  have hVal : r.target.value = .code (.return id) :=
    r.bodyEq.trans (congrArg LCNF.DeclValue.code body)
  have hEff : effectiveDeclarationResultKind? r.target = some kind :=
    straight_return_two_param_result params distinct hVal declaredKind p₁Kind p₂Kind selected refines
  have hResEq : r.targetResultKind = kind :=
    Option.some.inj (r.targetResult.symm.trans hEff)
  have hParamKinds : r.parameterKinds = #[k₁, k₂] :=
    parameterKinds_of_two_param_return r body params p₁Kind p₂Kind
  have hDistinct :
      r.target.params.toList.Pairwise (fun a b => a.fvarId.name ≠ b.fvarId.name) := by
    simp [params, distinct]
  have hRef : kind.refines r.targetResultKind = true := by
    rw [hResEq]
    exact abiKind_refines_refl kind
  have hSafe : ProjectionSafe r id := by
    rcases selected with ⟨hId, rfl⟩ | ⟨hId, rfl⟩
    · exact projectionSafe_of_return_param r body hDistinct
        (i := 0) (param := p₁) (kind := kind)
        (by simp [params]) hId (by simp [hParamKinds]) hRef
    · exact projectionSafe_of_return_param r body hDistinct
        (i := 1) (param := p₂) (kind := kind)
        (by simp [params]) hId (by simp [hParamKinds]) hRef
  exact ⟨hSafe, hResEq⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
