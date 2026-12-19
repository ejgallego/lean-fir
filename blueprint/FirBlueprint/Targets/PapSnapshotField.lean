import FirTalos.ConcreteRuntime

/-!
# Projecting a capture after the successful matcher

The stored kind need only support the emitted projection. Semantic typing
of the captured value justifies use at the callee's formal kind.
-/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Clearing an already empty host failure channel leaves the store unchanged. -/
theorem clearFailure_of_none {st : Wasm.Store Host} (clear : st.host.failure? = none) :
    clearFailure st = st := by
  unfold clearFailure
  rw [← clear]

/-- Reading a known semantic value through its emitted projection is safe
even when the stored carrier is coarser than the formal kind. -/
theorem semantic_projection {actual formal : AbiKind} {v : Value}
    (stored : SemanticValueAtAbi actual v) (typed : SemanticValueAtAbi formal v) :
    actual.refines (closureProjectionKind formal) = true := by
  cases stored <;> cases typed <;> rfl

/-- Project the actual saved lane and transport its relation to the formal
parameter type. No liveness assumption on the consumed header is needed. -/
theorem snapshot_field
    {initial : Wasm.Store Host} {w : RefinementWitness}
    {app : ClosureApplication} {addr : Word32}
    {fn : Lean.Name} {arity i : Nat}
    {caps : Array Value} {kinds : Array AbiKind}
    {formal : AbiKind} {v : Value}
    (found : initial.host.closureApplication? = some app)
    (related : ClosureApplicationRel w app addr fn arity kinds caps)
    (atIndex : caps[i]? = some v)
    (typed : SemanticValueAtAbi formal v) :
    ∃ lane, app.captures[i]? = some lane ∧
      closureProjStep fn arity caps.size i (closureProjectionKind formal) initial
          [.i32 (UInt32.ofNat addr.value)] =
        .Return [physicalOfLane lane] (clearFailure initial) ∧
      PhysicalValueRel w formal (physicalOfLane lane) v := by
  have lt : i < kinds.size := by
    rw [related.captureKindsSize]
    exact (Array.getElem?_eq_some_iff.mp atIndex).choose
  have kindAt := Array.getElem?_eq_getElem lt
  obtain ⟨lane, hit, rel⟩ := related.captures i _ v kindAt atIndex
  have physical := physicalOfLane_related rel
  have refines := semantic_projection physical.semanticValueAtAbi typed
  have same : (addr == addr) = true := by
    change (addr.value == addr.value) = true
    simp
  have projected : app.project addr fn arity caps.size i (closureProjectionKind formal) =
      .ok lane := by
    unfold ClosureApplication.project
    simp only [related.objectEq, related.functionEq, related.arityEq, related.capturesSize,
      related.captureKindsEq, same, beq_self_eq_true, Bool.and_true, ↓reduceIte,
      (Array.getElem?_eq_some_iff.mp atIndex).choose, kindAt, refines, hit, pure, Except.pure]
  refine ⟨lane, hit, ?_, physical.ofSemanticValueAtAbi typed⟩
  simp [closureProjStep, clearFailure, found, Word32.ofUInt32_ofNat_value, projected]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
