import FirBlueprint.Targets.ObjectPhysicalErasure
import FirBlueprint.Targets.ObjectBoundaryValues

/-! Exact tag-only physical representation, immediate encoding injectivity, and
overflow non-representability for the `project` closure witness in
`ObjectBoundary.Shape`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem boundClosure_not_promoted
    (s : Shape) (addr : Word32) (a : UInt64) (address : Word32) :
    ¬ ((initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors).bindClosure
        0 addr `project 2 #[.tobject]).promotedTags.Contains a address := by
  simp [initialWitness, RefinementWitness.withClosureTables,
    RefinementWitness.bindClosure, PromotedTags.Contains]

private theorem ui32_ofNat_immediate_toNat
    {a : UInt64} (ha : a.toNat ≤ maxImmediatePayload) :
    (UInt32.ofNat (a.toNat * 2 + 1)).toNat = a.toNat * 2 + 1 := by
  have hSize : UInt32.size = 4294967296 := rfl
  have bound : a.toNat * 2 + 1 < UInt32.size := by
    simp only [maxImmediatePayload] at ha
    omega
  simp [Nat.mod_eq_of_lt bound]

/-- For the closure witness obtained by binding the `project` closure onto
`s.symbolic`'s initial witness, `promotedTags` is empty, so `PhysicalValueRel`
at `kind flag` (`.tobject` or `.tagged`) has no promoted-tag ambiguity: `x`
represents `.object (.tagged a)` if and only if `a.toNat ≤ maxImmediatePayload`
and `x = .i32 (UInt32.ofNat (a.toNat * 2 + 1))`. -/
theorem physicalValueRel_boundClosure_tagged_iff
    (s : Shape) (addr : Word32) (flag : Bool) (x : Wasm.Value) (a : UInt64) :
    PhysicalValueRel
      ((initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors).bindClosure
        0 addr `project 2 #[.tobject])
      (kind flag) x (.object (.tagged a)) ↔
      a.toNat ≤ maxImmediatePayload ∧ x = .i32 (UInt32.ofNat (a.toNat * 2 + 1)) := by
  constructor
  · intro related
    obtain ⟨hx, fits⟩ :=
      physicalValueRel_tagged_eq_immediate_of_not_promoted related
        (boundClosure_not_promoted s addr a)
    exact ⟨fits, hx⟩
  · rintro ⟨fits, rfl⟩
    exact physicalValueRel_tagged_immediate _ flag a fits

/-- Immediate tagged encoding is injective on payloads fitting within
`maxImmediatePayload`: two 31-bit payloads produce the same `UInt32` immediate
word if and only if they are equal. -/
theorem immediateEncoding_ui32_eq_iff
    {a₁ a₂ : UInt64}
    (ha₁ : a₁.toNat ≤ maxImmediatePayload)
    (ha₂ : a₂.toNat ≤ maxImmediatePayload) :
    UInt32.ofNat (a₁.toNat * 2 + 1) = UInt32.ofNat (a₂.toNat * 2 + 1) ↔ a₁ = a₂ := by
  constructor
  · intro eq
    have natEq : a₁.toNat * 2 + 1 = a₂.toNat * 2 + 1 := by
      have h := congrArg UInt32.toNat eq
      rw [ui32_ofNat_immediate_toNat ha₁, ui32_ofNat_immediate_toNat ha₂] at h
      exact h
    exact UInt64.toNat_inj.mp (by omega)
  · rintro rfl
    rfl

/-- Immediate tagged encoding is injective at the `Wasm.Value.i32` level on
payloads fitting within `maxImmediatePayload`. -/
theorem immediateEncoding_wasmValue_eq_iff
    {a₁ a₂ : UInt64}
    (ha₁ : a₁.toNat ≤ maxImmediatePayload)
    (ha₂ : a₂.toNat ≤ maxImmediatePayload) :
    (Wasm.Value.i32 (UInt32.ofNat (a₁.toNat * 2 + 1)) =
      Wasm.Value.i32 (UInt32.ofNat (a₂.toNat * 2 + 1))) ↔ a₁ = a₂ := by
  rw [Wasm.Value.i32.injEq]
  exact immediateEncoding_ui32_eq_iff ha₁ ha₂

/-- For the `project` closure witness (which carries no promoted tags), a
single physical value `x` determines at most one semantic tagged payload across
`.tobject` and `.tagged`. -/
theorem boundClosure_tagged_payload_eq_of_physicalValueRel
    (s : Shape) (addr : Word32) (flag₁ flag₂ : Bool) (x : Wasm.Value) {a₁ a₂ : UInt64}
    (rel₁ : PhysicalValueRel
      ((initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors).bindClosure
        0 addr `project 2 #[.tobject])
      (kind flag₁) x (.object (.tagged a₁)))
    (rel₂ : PhysicalValueRel
      ((initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors).bindClosure
        0 addr `project 2 #[.tobject])
      (kind flag₂) x (.object (.tagged a₂))) :
    a₁ = a₂ := by
  obtain ⟨ha₁, hx₁⟩ := (physicalValueRel_boundClosure_tagged_iff s addr flag₁ x a₁).mp rel₁
  obtain ⟨ha₂, hx₂⟩ := (physicalValueRel_boundClosure_tagged_iff s addr flag₂ x a₂).mp rel₂
  exact (immediateEncoding_wasmValue_eq_iff ha₁ ha₂).mp (hx₁.symm.trans hx₂)

/-- Outside `maxImmediatePayload`, no physical Wasm value represents
`.object (.tagged a)` under the `project` closure witness at `kind flag`
(`.tobject` or `.tagged`), because the witness records no promoted tags. -/
theorem not_physicalValueRel_boundClosure_tagged_of_gt_maxImmediatePayload
    (s : Shape) (addr : Word32) (flag : Bool) (a : UInt64)
    (overflow : maxImmediatePayload < a.toNat) :
    ∀ x : Wasm.Value,
      ¬ PhysicalValueRel
          ((initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors).bindClosure
            0 addr `project 2 #[.tobject])
          (kind flag) x (.object (.tagged a)) := by
  intro x rel
  have fits : a.toNat ≤ maxImmediatePayload :=
    ((physicalValueRel_boundClosure_tagged_iff s addr flag x a).mp rel).1
  omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
