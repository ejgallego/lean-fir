import FirBlueprint.Targets.ObjectBoundaryMatcher
import FirBlueprint.Targets.ObjectBoundarySource
import FirBlueprint.Targets.ObjectBoundaryLowered
import FirBlueprint.Targets.ObjectBoundaryHeap
import FirBlueprint.Targets.ObjectBoundaryCoverage
import FirBlueprint.Targets.ObjectBoundaryValues
import FirBlueprint.Targets.ObjectBoundaryLayout
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

variable (a b : UInt64)

/-- The actual transfer supplies both parameters at their required kinds
and returns the second value at the binder kind. This uses the value's
provenance, even when the declared local is general. -/
theorem value_transfer (w : RefinementWitness) (va vb : Wasm.Value)
    (left : PhysicalValueRel w .tobject va (pair a b).left)
    (right : PhysicalValueRel w .tobject vb (pair a b).right) :
    ConstructorArgumentsRelated w [.tobject, kind s.taggedParam] [va, vb]
        [(pair a b).left, (pair a b).right] ∧
      PhysicalValueRel w (kind s.taggedBinder) vb (pair a b).answer := by
  have row : ConstructorArgumentsRelated w [.tobject, .tobject] [va, vb]
      [(pair a b).left, (pair a b).right] := .cons left (.cons right .nil)
  exact ⟨row.ofSemanticValuesAtAbi
    (.cons (.tobject _) (.cons (semanticValueAtAbi_tagged s.taggedParam b) .nil)),
    (physicalValueRel_kind_iff w false s.taggedBinder b vb).mp right⟩

/-- At the actual focus the selected target, saturation and emitted
matcher can all be reconstructed without assuming directional refinement. -/
theorem reconstructed :
    ReconstructedCall s.ctx s.call s.callCode (s.atCall a b) (s.inside a b) (.return y) := by
  refine reconstruct_call (names := none) (mid := s.pending a b)
    (id := c) (args := #[.fvar p]) (k := .return r)
    (v := .object (.heap 0)) (vs := #[(pair a b).right])
    s.supported rfl (s.atCall_stateOrigin a b (names? := none) trivial)
    rfl rfl s.compileLetValue_call ?_ (s.stage_step a b) rfl (s.enter_step a b) rfl rfl
  intro k hk
  rw [s.checkedAbiKind_call] at hk
  cases Except.ok.inj hk
  rfl

/-- Failure of the legacy resolution at this reached, finite call is
independent of the external implementation and the reuse facts. There is
no claim of failure of the generated program. -/
theorem reached_boundary (impl : ExternalImpl) (facts : ReuseCapacityFacts)
    (narrow : s.taggedParam = true ∨ s.taggedBinder = true) :
    WasmSupported s.source ∧ lowerSupported s.source = .ok s.symbolic ∧
    ExecSteps impl 2 (s.start a b) (s.atCall a b) ∧
    ConcreteStructuredFiniteRuntimeSafeAt s.ctx (s.atCall a b).runtime (s.atCall a b).env
      (.let s.call (.return r)) ∧
    ReconstructedCall s.ctx s.call s.callCode (s.atCall a b) (s.inside a b) (.return y) ∧
    HasCallMatcher (s.site a b) s.target 2 1 ∧
    (¬ ConcreteStructuredSourceAdmissionSafeAt s.ctx s.symbolic impl (kind s.taggedBinder)
      facts (s.atCall a b).runtime (s.atCall a b).env (s.atCall a b) (.let s.call (.return r))) ∧
    runProgram 8 impl s.source `main (pair a b).args =
      .done (ReturnedObservation (pair a b).consumed (.object (.tagged b))) := by
  refine ⟨s.supported, s.lowered, s.reach_call a b impl, s.atCall_finiteRuntimeSafe a b s.ctx,
    s.reconstructed a b, s.target_hasCallMatcher a b, ?_,
    ((s.source_result a b impl 8).1 _).mpr ⟨le_rfl, rfl⟩⟩
  intro safe
  obtain ⟨hp, hb⟩ := (s.sourceAdmissionSafeAt_iff a b).mp safe
  simp [hp, hb] at narrow

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
