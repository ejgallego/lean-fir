import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.ObjectBoundaryValues
import FirBlueprint.Targets.PairPhysicalAnswer

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Unconditional transport of `RefinedReturnPost` across `kind flag₁` and
`kind flag₂` (both `.tobject` and `.tagged`, hence `kind s.taggedParam` and
`kind s.taggedBinder`) for any source runtime, semantic tagged value
`.object (.tagged b)`, caller tail, final store, and result stack. -/
theorem refinedReturnPost_kind_iff
    (runtime : RuntimeState) (b : UInt64) (flag₁ flag₂ : Bool)
    (tail : List Wasm.Value) (final : Wasm.Store Host) (results : List Wasm.Value) :
    RefinedReturnPost runtime (.object (.tagged b)) (kind flag₁) tail final results ↔
      RefinedReturnPost runtime (.object (.tagged b)) (kind flag₂) tail final results := by
  constructor
  · rintro ⟨w, physical, runtimeRelated, failureClear, valueRelated, stackEq⟩
    exact ⟨w, physical, runtimeRelated, failureClear,
      (physicalValueRel_kind_iff w flag₁ flag₂ b physical).mp valueRelated, stackEq⟩
  · rintro ⟨w, physical, runtimeRelated, failureClear, valueRelated, stackEq⟩
    exact ⟨w, physical, runtimeRelated, failureClear,
      (physicalValueRel_kind_iff w flag₁ flag₂ b physical).mpr valueRelated, stackEq⟩

/-- Unconditional consequences of `RefinedReturnPost (pair a b).consumed
(pair a b).answer (kind flag) tail store stack` for either result kind
(`.tobject` or `.tagged`): clear host failure, a single `i32` word pushed onto
`tail` that decodes via `readTag` to `b`, and an exact dichotomy between the
unique 31-bit immediate encoding and a live promoted-tag heap object. -/
theorem refinedReturnPost_pair_answer
    (a b : UInt64) (flag : Bool) {tail : List Wasm.Value}
    {store : Wasm.Store Host} {stack : List Wasm.Value}
    (post : RefinedReturnPost (pair a b).consumed (pair a b).answer (kind flag) tail store stack) :
    store.host.failure? = none ∧
      ∃ word : Word32,
        stack = .i32 (UInt32.ofNat word.value) :: tail ∧
        readTag store.host.runtime.heap word = .ok b ∧
        ((word.value = b.toNat * 2 + 1 ∧ b.toNat ≤ maxImmediatePayload) ∨
          (word.classify = .heap ∧
            ∃ header,
              store.host.runtime.heap.readLiveHeader word = .ok header ∧
              header.isPromotedTag = true)) :=
  (pair a b).refinedReturnPost_answer
    ((refinedReturnPost_kind_iff (pair a b).consumed b flag false tail store stack).mp post)


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
