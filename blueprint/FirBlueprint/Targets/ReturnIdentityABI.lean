import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.CallEffectiveResult

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private declaredParameterKinds? straightLineResultKind? from Fir.Wasm.Lower

private theorem eq_of_refines_of_ne_tobject
    {actual expected : AbiKind}
    (notTobject : expected ≠ .tobject)
    (refines : actual.refines expected = true) :
    actual = expected := by
  cases actual <;> cases expected <;>
    first
    | rfl
    | exact absurd rfl notTobject
    | exact absurd refines (by decide)

private theorem bne_tobject_of_ne
    {declared : AbiKind}
    (notTobject : declared ≠ .tobject) :
    (declared != .tobject) = true := by
  cases declared <;> first | exact absurd rfl notTobject | rfl

private theorem declaredParameterKinds?_singleton
    {d : LCNF.Decl .impure} {param : LCNF.Param .impure} {kind : AbiKind}
    (params : d.params = #[param])
    (paramKind : abiKind? param.type = .ok (some kind)) :
    declaredParameterKinds? d = some (insertLocal [] param.fvarId kind) := by
  unfold declaredParameterKinds?
  rw [params, ← Array.foldlM_toList]
  simp [paramKind]

private theorem declaredParameterKinds?_pair
    {d : LCNF.Decl .impure} {p₁ p₂ : LCNF.Param .impure} {k₁ k₂ : AbiKind}
    (params : d.params = #[p₁, p₂])
    (p₁Kind : abiKind? p₁.type = .ok (some k₁))
    (p₂Kind : abiKind? p₂.type = .ok (some k₂)) :
    declaredParameterKinds? d =
      some (insertLocal (insertLocal [] p₁.fvarId k₁) p₂.fvarId k₂) := by
  unfold declaredParameterKinds?
  rw [params, ← Array.foldlM_toList]
  simp [p₁Kind, p₂Kind]

/--
For any declaration whose body is a direct return `return id`, whose declared
result type has direct ABI kind `declared`, and whose declared parameter table
assigns `id` a kind `kind` refining `declared`, the real compiler's
`effectiveDeclarationResultKind?` selects `some kind`.
-/
theorem straight_return_result
    {d : LCNF.Decl .impure} {id : FVarId} {declared kind : AbiKind} {locals : LocalKinds}
    (value : d.value = .code (.return id))
    (declaredKind : abiKind? d.type = .ok (some declared))
    (params : declaredParameterKinds? d = some locals)
    (localKind : findLocalKind? locals id = some kind)
    (refines : kind.refines declared = true) :
    effectiveDeclarationResultKind? d = some kind := by
  unfold effectiveDeclarationResultKind?
  by_cases hTobject : declared = .tobject
  · subst hTobject
    have hSelf : (AbiKind.tobject != AbiKind.tobject) = false := rfl
    have hStraight : straightLineResultKind? locals (.return id) = some kind := by
      simpa [straightLineResultKind?] using localKind
    simp [declaredKind, hSelf, value, params, hStraight, refines]
  · have hEq : kind = declared := eq_of_refines_of_ne_tobject hTobject refines
    have hBne : (declared != .tobject) = true := bne_tobject_of_ne hTobject
    simp [declaredKind, hBne, hEq]

/--
A single-parameter identity declaration returning its own parameter with a direct
ABI kind `kind` refining the declared result kind `declared` has effective
result kind `some kind`, without assuming the private `declaredParameterKinds?`
row.
-/
theorem straight_return_identity_result
    {d : LCNF.Decl .impure} {param : LCNF.Param .impure} {id : FVarId}
    {declared kind : AbiKind}
    (params : d.params = #[param])
    (paramId : param.fvarId = id)
    (value : d.value = .code (.return id))
    (declaredKind : abiKind? d.type = .ok (some declared))
    (paramKind : abiKind? param.type = .ok (some kind))
    (refines : kind.refines declared = true) :
    effectiveDeclarationResultKind? d = some kind := by
  have hParams := declaredParameterKinds?_singleton params paramKind
  have hLocal : findLocalKind? (insertLocal [] param.fvarId kind) id = some kind := by
    simp [findLocalKind?_insertLocal, paramId]
  exact straight_return_result value declaredKind hParams hLocal refines

/--
A two-parameter declaration with distinct parameter names and direct ABI kinds
that directly returns its first parameter has effective result kind `some k₁`
whenever `k₁.refines declared = true`.
-/
theorem straight_return_proj_fst_result
    {d : LCNF.Decl .impure} {p₁ p₂ : LCNF.Param .impure} {id : FVarId}
    {declared k₁ k₂ : AbiKind}
    (params : d.params = #[p₁, p₂])
    (distinct : p₁.fvarId.name ≠ p₂.fvarId.name)
    (paramId : p₁.fvarId = id)
    (value : d.value = .code (.return id))
    (declaredKind : abiKind? d.type = .ok (some declared))
    (p₁Kind : abiKind? p₁.type = .ok (some k₁))
    (p₂Kind : abiKind? p₂.type = .ok (some k₂))
    (refines : k₁.refines declared = true) :
    effectiveDeclarationResultKind? d = some k₁ := by
  have hParams := declaredParameterKinds?_pair params p₁Kind p₂Kind
  have hNotSecond : p₂.fvarId.name ≠ id.name := by
    rw [← paramId]
    exact distinct.symm
  have hLocal :
      findLocalKind? (insertLocal (insertLocal [] p₁.fvarId k₁) p₂.fvarId k₂) id = some k₁ := by
    simp [findLocalKind?_insertLocal, hNotSecond, paramId]
  exact straight_return_result value declaredKind hParams hLocal refines

/--
A two-parameter declaration with direct ABI kinds that directly returns its
second parameter has effective result kind `some k₂` whenever
`k₂.refines declared = true`.
-/
theorem straight_return_proj_snd_result
    {d : LCNF.Decl .impure} {p₁ p₂ : LCNF.Param .impure} {id : FVarId}
    {declared k₁ k₂ : AbiKind}
    (params : d.params = #[p₁, p₂])
    (paramId : p₂.fvarId = id)
    (value : d.value = .code (.return id))
    (declaredKind : abiKind? d.type = .ok (some declared))
    (p₁Kind : abiKind? p₁.type = .ok (some k₁))
    (p₂Kind : abiKind? p₂.type = .ok (some k₂))
    (refines : k₂.refines declared = true) :
    effectiveDeclarationResultKind? d = some k₂ := by
  have hParams := declaredParameterKinds?_pair params p₁Kind p₂Kind
  have hLocal :
      findLocalKind? (insertLocal (insertLocal [] p₁.fvarId k₁) p₂.fvarId k₂) id = some k₂ := by
    simp [findLocalKind?_insertLocal, paramId]
  exact straight_return_result value declaredKind hParams hLocal refines

/--
Combined two-parameter projection: when `d.params = #[p₁, p₂]` have distinct
names and direct ABI kinds, returning either `p₁.fvarId` or `p₂.fvarId` yields
the corresponding parameter's ABI kind as `effectiveDeclarationResultKind? d`
whenever that kind refines `declared`.
-/
theorem straight_return_two_param_result
    {d : LCNF.Decl .impure} {p₁ p₂ : LCNF.Param .impure} {id : FVarId}
    {declared k₁ k₂ kind : AbiKind}
    (params : d.params = #[p₁, p₂])
    (distinct : p₁.fvarId.name ≠ p₂.fvarId.name)
    (value : d.value = .code (.return id))
    (declaredKind : abiKind? d.type = .ok (some declared))
    (p₁Kind : abiKind? p₁.type = .ok (some k₁))
    (p₂Kind : abiKind? p₂.type = .ok (some k₂))
    (selected : (p₁.fvarId = id ∧ kind = k₁) ∨ (p₂.fvarId = id ∧ kind = k₂))
    (refines : kind.refines declared = true) :
    effectiveDeclarationResultKind? d = some kind := by
  rcases selected with ⟨hId, rfl⟩ | ⟨hId, rfl⟩
  · exact straight_return_proj_fst_result params distinct hId value declaredKind p₁Kind p₂Kind refines
  · exact straight_return_proj_snd_result params hId value declaredKind p₁Kind p₂Kind refines

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
