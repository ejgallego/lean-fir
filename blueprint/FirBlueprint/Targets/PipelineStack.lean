import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-!
Two-input `.tobject` entry argument correspondence for arbitrary admissible
immediate tagged `UInt64` naturals, together with reversed caller stack
alignment and source argument evaluation from distinct two-parameter binding.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem tagged_immediate_physical_tobject
    (w : RefinementWitness) (n : UInt64) (fits : n.toNat ≤ maxImmediatePayload) :
    PhysicalValueRel w .tobject (.i32 (UInt32.ofNat (n.toNat * 2 + 1)))
      (.object (.tagged n)) :=
  .word32 (.tobject (.tagged (.immediate n fits)))

private theorem lookup_two_params
    {p₁ p₂ : LCNF.Param .impure} (distinct : p₁.fvarId.name ≠ p₂.fvarId.name)
    (v₁ v₂ : Value) :
    let env : Env := bind (bind [] p₁.fvarId v₁) p₂.fvarId v₂
    lookup env p₁.fvarId = some v₁ ∧ lookup env p₂.fvarId = some v₂ := by
  refine ⟨?_, lookup_bind_self _ _ _⟩
  have hne : (p₂.fvarId.name == p₁.fvarId.name) = false :=
    beq_eq_false_iff_ne.mpr (Ne.symm distinct)
  change (if p₂.fvarId.name == p₁.fvarId.name then some v₂
    else lookup (bind [] p₁.fvarId v₁) p₁.fvarId) = some v₁
  rw [hne]
  exact lookup_bind_self [] p₁.fvarId v₁

/-- For two `.tobject` entry parameter kinds and arbitrary immediate-admissible
tagged `UInt64` naturals `a, b`, the computed physical words
`wa = UInt32.ofNat (a.toNat * 2 + 1)` and `wb = UInt32.ofNat (b.toNat * 2 + 1)`
directly satisfy `ConstructorArgumentsRelated` under the module's initial
refinement witness with no relation hypothesis.

The physical list `[.i32 wa, .i32 wb]` matches the reversed caller operand
stack `[.i32 wb, .i32 wa].reverse`, and binding two distinctly named entry
parameters to `#[.object (.tagged a), .object (.tagged b)]` evaluates each
source parameter argument (individually and as a pair) to the corresponding
tagged value. -/
theorem projection_two_inputs
    (sm : Fir.Wasm.Module)
    {p₁ p₂ : LCNF.Param .impure}
    (distinct : p₁.fvarId.name ≠ p₂.fvarId.name)
    (a b : UInt64)
    (ha : a.toNat ≤ maxImmediatePayload)
    (hb : b.toNat ≤ maxImmediatePayload) :
    let wa : UInt32 := UInt32.ofNat (a.toNat * 2 + 1)
    let wb : UInt32 := UInt32.ofNat (b.toNat * 2 + 1)
    let inputs : List Wasm.Value := [.i32 wb, .i32 wa]
    let actuals : Array Value := #[.object (.tagged a), .object (.tagged b)]
    let env : Env :=
      bind (bind [] p₁.fvarId (.object (.tagged a))) p₂.fvarId (.object (.tagged b))
    inputs.reverse = [.i32 wa, .i32 wb] ∧
    actuals.isEmpty = false ∧
    ConstructorArgumentsRelated
      (initialWitness sm.closureDispatch sm.closureDescriptors)
      [.tobject, .tobject] [.i32 wa, .i32 wb] [.object (.tagged a), .object (.tagged b)] ∧
    ConstructorArgumentsRelated
      (initialWitness sm.closureDispatch sm.closureDescriptors)
      [.tobject, .tobject] inputs.reverse actuals.toList ∧
    bindParams #[p₁, p₂] actuals = .ok env ∧
    evalArgs env #[.fvar p₁.fvarId] = .ok #[.object (.tagged a)] ∧
    evalArgs env #[.fvar p₂.fvarId] = .ok #[.object (.tagged b)] ∧
    evalArgs env #[.fvar p₁.fvarId, .fvar p₂.fvarId] = .ok actuals := by
  dsimp only
  let w := initialWitness sm.closureDispatch sm.closureDescriptors
  have hRel :
      ConstructorArgumentsRelated w [.tobject, .tobject]
        [.i32 (UInt32.ofNat (a.toNat * 2 + 1)), .i32 (UInt32.ofNat (b.toNat * 2 + 1))]
        [.object (.tagged a), .object (.tagged b)] :=
    .cons (tagged_immediate_physical_tobject w a ha)
      (.cons (tagged_immediate_physical_tobject w b hb) .nil)
  obtain ⟨hLook₁, hLook₂⟩ := lookup_two_params distinct (.object (.tagged a)) (.object (.tagged b))
  have hArg₁ :
      evalArg (bind (bind [] p₁.fvarId (.object (.tagged a))) p₂.fvarId (.object (.tagged b)))
        (.fvar p₁.fvarId) = .ok (.object (.tagged a)) := by
    simp [evalArg, hLook₁]
  have hArg₂ :
      evalArg (bind (bind [] p₁.fvarId (.object (.tagged a))) p₂.fvarId (.object (.tagged b)))
        (.fvar p₂.fvarId) = .ok (.object (.tagged b)) := by
    simp [evalArg, hLook₂]
  refine ⟨rfl, rfl, hRel, hRel, rfl, ?_, ?_, ?_⟩
  · unfold evalArgs
    rw [Array.mapM_eq_mapM_toList]
    simp [hArg₁]
  · unfold evalArgs
    rw [Array.mapM_eq_mapM_toList]
    simp [hArg₂]
  · unfold evalArgs
    rw [Array.mapM_eq_mapM_toList]
    simp [hArg₁, hArg₂, Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
