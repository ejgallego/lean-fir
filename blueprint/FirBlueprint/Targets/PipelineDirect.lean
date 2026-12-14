import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.ApplyProjectionABI
import FirBlueprint.Targets.ReturnIdentityABI

/-!
Direct-projection ABI lemmas for arbitrary-arity homogeneous `.tobject`
targets (`d.value = .code (.return id)` with every parameter classified as
`abiKind? p.type = .ok (some .tobject)`).

These establish:
1. `direct_projection_parameters`: effective parameter kinds equal
   `Array.replicate d.params.size .tobject` (via
   `ApplyProjectionABI.declarationParamKind?_of_return`).
2. `direct_projection_effective_result`: `effectiveDeclarationResultKind? d = some .tobject`
   whenever `abiKind? d.type = .ok (some .tobject)` (for arbitrary arity,
   without assuming `effectiveDeclarationResultKind?` or that `id` is a
   parameter).
3. `direct_projection_no_void_param` and `direct_projection_void_erased_vacuous`:
   no parameter of such a target has `checkedAbiKind? p.type = .ok none`, so
   no void-parameter test is possible and the void-erased partial-application
   obligation holds vacuously.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private declaredParameterKinds? straightLineResultKind? from Fir.Wasm.Lower

private theorem list_mapM_option_const
    {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (hAll : ∀ x ∈ xs, f x = some y) :
    xs.mapM f = some (List.replicate xs.length y) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      have hx : f x = some y := hAll x List.mem_cons_self
      have hRest : rest.mapM f = some (List.replicate rest.length y) :=
        ih (fun a ha => hAll a (List.mem_cons_of_mem x ha))
      simp [List.mapM_cons, hx, hRest, List.replicate_succ]

private theorem foldlM_declaredParamKinds_all_tobject
    (ps : List (LCNF.Param .impure)) (acc : LocalKinds)
    (hAcc : ∀ v k, findLocalKind? acc v = some k → k = .tobject)
    (hPs : ∀ p ∈ ps, abiKind? p.type = .ok (some .tobject)) :
    ∃ locals,
      ps.foldlM
        (fun locals param =>
          match abiKind? param.type with
          | .ok none => some locals
          | .ok (some kind) => some (insertLocal locals param.fvarId kind)
          | .error _ => none)
        acc = some locals ∧
      ∀ v k, findLocalKind? locals v = some k → k = .tobject := by
  induction ps generalizing acc with
  | nil => exact ⟨acc, rfl, hAcc⟩
  | cons p rest ih =>
      have hp : abiKind? p.type = .ok (some .tobject) := hPs p List.mem_cons_self
      have hNext : ∀ v k, findLocalKind? (insertLocal acc p.fvarId .tobject) v = some k →
          k = .tobject := by
        intro v k hFind
        rw [Fir.Wasm.findLocalKind?_insertLocal] at hFind
        by_cases hEq : p.fvarId.name = v.name
        · simp only [hEq, ↓reduceIte, Option.some.injEq] at hFind
          exact hFind.symm
        · simp only [hEq, ↓reduceIte] at hFind
          exact hAcc v k hFind
      simp only [List.foldlM_cons, hp, Bind.bind, Option.bind]
      exact ih (insertLocal acc p.fvarId .tobject) hNext
        (fun q hq => hPs q (List.mem_cons_of_mem p hq))

private theorem declaredParameterKinds?_all_tobject
    {d : LCNF.Decl .impure}
    (params : ∀ p ∈ d.params, abiKind? p.type = .ok (some .tobject)) :
    ∃ locals, declaredParameterKinds? d = some locals ∧
      ∀ v k, findLocalKind? locals v = some k → k = .tobject := by
  unfold declaredParameterKinds?
  rw [← Array.foldlM_toList]
  exact foldlM_declaredParamKinds_all_tobject d.params.toList []
    (fun _ _ h => by simp [findLocalKind?] at h)
    (fun p hp => params p (Array.mem_toList_iff.mp hp))

private theorem mem_of_mem_extract_toList
    {α : Type} {xs : Array α} {start stop : Nat} {x : α}
    (hMem : x ∈ (xs.extract start stop).toList) :
    x ∈ xs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
  have hi' : i < (xs.extract start stop).size := by
    rwa [Array.length_toList] at hi
  have hBound : start + i < xs.size := by
    have hSize := hi'
    rw [Array.size_extract] at hSize
    omega
  have hElem : (xs.extract start stop).toList[i]'hi = xs[start + i]'hBound := by
    rw [Array.getElem_toList]
    exact Array.getElem_extract hi'
  rw [hElem]
  exact Array.getElem_mem hBound

/-- For any declaration of arbitrary arity whose body is a direct `.return id`
and whose parameters all have direct ABI kind `.tobject`, no parameter is
refined to `.erased`, so `declarationParameterKinds?` returns
`some (Array.replicate d.params.size .tobject)`. -/
theorem direct_projection_parameters
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure} {id : FVarId}
    (value : d.value = .code (.return id))
    (params : ∀ p ∈ d.params, abiKind? p.type = .ok (some .tobject)) :
    declarationParameterKinds? program d = some (Array.replicate d.params.size .tobject) := by
  unfold declarationParameterKinds?
  rw [Array.mapM_eq_mapM_toList]
  have hList :
      d.params.toList.mapM (declarationParamKind? program d) =
        some (List.replicate d.params.toList.length .tobject) :=
    list_mapM_option_const fun p hp =>
      declarationParamKind?_of_return value (params p (Array.mem_toList_iff.mp hp))
  rw [hList]
  simp

/-- For any declaration of arbitrary arity whose body is a direct `.return id`,
whose declared result type has ABI kind `.tobject`, and whose parameters all
have direct ABI kind `.tobject`, `effectiveDeclarationResultKind?` selects
`some .tobject`. This holds without assuming `id` is a parameter: every entry
in `declaredParameterKinds? d` has kind `.tobject`, so `straightLineResultKind?`
either finds `some .tobject` (which refines `.tobject`) or returns `none` and
falls back to the declared `.tobject`. -/
theorem direct_projection_effective_result
    {d : LCNF.Decl .impure} {id : FVarId}
    (value : d.value = .code (.return id))
    (declaredKind : abiKind? d.type = .ok (some .tobject))
    (params : ∀ p ∈ d.params, abiKind? p.type = .ok (some .tobject)) :
    effectiveDeclarationResultKind? d = some .tobject := by
  obtain ⟨locals, hLocals, hAll⟩ := declaredParameterKinds?_all_tobject params
  cases hFound : findLocalKind? locals id with
  | none =>
      unfold effectiveDeclarationResultKind?
      have hStraight : straightLineResultKind? locals (.return id) = none := hFound
      simp [declaredKind, value, hLocals, hStraight]
  | some k =>
      have hk : k = .tobject := hAll id k hFound
      subst hk
      exact straight_return_result value declaredKind hLocals hFound rfl

/-- When every parameter of `d` has direct ABI kind `.tobject`, no parameter can
be classified as `void` (`checkedAbiKind? p.type = .ok none`), so no
void-parameter test can fire on such a target. -/
theorem direct_projection_no_void_param
    {d : LCNF.Decl .impure}
    (params : ∀ p ∈ d.params, abiKind? p.type = .ok (some .tobject))
    {p : LCNF.Param .impure} (hp : p ∈ d.params) :
    checkedAbiKind? p.type ≠ .ok none := by
  have hDirect : abiKind? p.type = .ok (some .tobject) := params p hp
  simp [checkedAbiKind?, hDirect, pure, Except.pure]

/-- Because no parameter of a homogeneous `.tobject` target is `void`, the
void-parameter erased-argument premise required by partial-application entry
theorems (such as `compiledPap_rc_projection_return`) holds vacuously for any
prefix `fixed` and environment `env`. -/
theorem direct_projection_void_erased_vacuous
    {d : LCNF.Decl .impure}
    (params : ∀ p ∈ d.params, abiKind? p.type = .ok (some .tobject))
    (env : Env) (fixed : Array (LCNF.Arg .impure)) :
    ∀ pair ∈ (d.params.extract 0 fixed.size).toList.zip fixed.toList,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased := by
  intro pair hMem hVoid
  have hParamMem : pair.1 ∈ d.params :=
    mem_of_mem_extract_toList (List.of_mem_zip hMem).1
  exact absurd hVoid (direct_projection_no_void_param params hParamMem)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
