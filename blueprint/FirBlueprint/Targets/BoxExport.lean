import FirBlueprint.Targets.BoxSpine
import FirBlueprint.Targets.BoxBudget

/-! Local allocation resources suffice for actual exported execution.
The positive theorem has the same observation and declared ABI as the
successful return contract, without its uniform address-space assumption. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts

namespace FirBlueprint.Targets.AddressSpace

variable {p ctx code sym fn target hosts name impl rt locals st w obs v} {params : List Wasm.Value}

theorem ofSpine {final}
    (spec : ConcreteSupportedExport p ctx code sym fn target hosts name)
    (derived : Spine ctx impl (prices locals) rt locals code final v (total (prices locals) code))
    (ty : SemanticValueAtAbi spec.sourceResultKind v)
    (count : params.length = spec.targetFunction.numParams)
    (related : StateRelated fn rt locals st (spec.targetFunction.toLocals params.reverse) w)
    (aligned : ConcreteLocalFrameAligned fn rt locals st (spec.targetFunction.toLocals params.reverse) w)
    (budget : st.host.runtime.heap.AddressSpaceBudget (total (prices locals) code))
    (tail : List Wasm.Value) :
    ConcreteExportTerminatesWith hosts.env target.wasmModule name st (params ++ tail)
      (RefinedReturnPost final v spec.sourceResultKind tail) := by
  obtain ⟨after, last, kind, physical, wp, rt', ok, repr⟩ :=
    codeWP_of_budgetedSpineEvaluates_exactReturn derived spec.bodyAdapted spec.localsAligned related
      ⟨⟨aligned, budget⟩, covered _⟩ (runtimeLaw spec (prices locals)) (by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ bad
        contradiction)
  obtain ⟨bound, terminates⟩ := spec.terminatesWithExactCore (callerTail := tail) count wp
  refine ⟨spec.targetFunctionIndex, spec.exported, bound, ?_⟩
  intro fuel enough
  obtain ⟨_, _, ran, rfl, rfl⟩ := terminates fuel enough
  exact ⟨_, _, ran, last, physical, rt', ok, repr.ofSemanticValueAtAbi ty, rfl⟩

theorem preservation
    (spec : ConcreteSupportedExport p ctx code sym fn target hosts name)
    (shape : Boxes ctx code) (returns : returnsObject (fun _ => False) code)
    (result : spec.sourceResultKind = .tobject)
    (evaluation : ExecEvaluates impl (sourceCodeState ctx rt locals code) obs)
    (returned : obs.outcome = .returned v)
    (count : params.length = spec.targetFunction.numParams)
    (related : StateRelated fn rt locals st (spec.targetFunction.toLocals params.reverse) w)
    (aligned : ConcreteLocalFrameAligned fn rt locals st (spec.targetFunction.toLocals params.reverse) w)
    (budget : st.host.runtime.heap.AddressSpaceBudget (total (prices locals) code))
    (tail : List Wasm.Value) :
    ∃ final, obs = ReturnedObservation final v ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule name st (params ++ tail)
        (RefinedReturnPost final v spec.sourceResultKind tail) := by
  obtain ⟨final, eq, derived⟩ := recover shape (prices locals) evaluation returned
  have ty := resultType derived returns (by intros; contradiction)
  rw [← result] at ty
  exact ⟨final, eq, ofSpine spec derived ty count related aligned budget tail⟩

theorem atEntry {facts remaining}
    (spec : ConcreteSupportedExport p ctx code sym fn target hosts name)
    (shape : Boxes ctx code) (returns : returnsObject (fun _ => False) code)
    (result : spec.sourceResultKind = .tobject)
    (entry : LCNFEntryCondition spec impl facts remaining rt locals st w params)
    (fits : total (prices locals) code ≤ remaining)
    (evaluation : ExecEvaluates impl (sourceCodeState ctx rt locals code) obs)
    (returned : obs.outcome = .returned v) :
    ∃ final, obs = ReturnedObservation final v ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule name st params
        (RefinedReturnPost final v spec.sourceResultKind []) := by
  simpa only [List.append_nil] using
    preservation spec shape returns result evaluation returned entry.1
      entry.2.cacheFrame.stateRelated.stateRelated entry.2.cacheFrame.1.1.1.2.2.1
      (entry.2.cacheFrame.budget.weaken fits) []

end FirBlueprint.Targets.AddressSpace
