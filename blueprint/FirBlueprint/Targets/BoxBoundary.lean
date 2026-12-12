import FirBlueprint.Targets.BoxTrap
import FirBlueprint.Targets.BoxExport

/-! Exact success and trap thresholds for generated box sequences. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace

variable {p ctx src sym fn target hosts name labels rt locals ls w bound impl body final v cost tape}
  {st : Wasm.Store Host}

theorem paidWP
    (spec : ConcreteSupportedExport p ctx src sym fn target hosts name)
    (derived : Spine ctx impl bound rt locals body final v cost)
    (ad : CodeAdapted ctx sym fn labels body tape)
    (prices : Tight bound locals)
    (related : StateRelated fn rt locals st ls w)
    (aligned : ConcreteLocalFrameAligned fn rt locals st ls w)
    (budget : st.host.runtime.heap.AddressSpaceBudget cost) :
    ∃ after witness kind physical,
      CodeWP ctx sym fn labels target.wasmModule hosts.env rt locals body tape st ls w []
        (ExactReturnControlPost after physical) ∧
      ConcreteRuntimeRel after.host.runtime witness final ∧ after.host.failure? = none ∧
      PhysicalValueRel witness kind physical v ∧
      after.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost := by
  induction derived generalizing tape st ls w with
  | ret found =>
    obtain ⟨_, _, compiled, indexed, kind, rfl⟩ := CodeAdapted.return_eq spec.localsAligned ad
    obtain ⟨physical, loaded, repr⟩ := related.resolve found indexed kind
    exact ⟨st, w, _, physical, codeWP_return_to_exactControlPost compiled indexed kind found related
      loaded, related.1, related.2.1, repr, rfl⟩
  | externalLet impossible => contradiction
  | @letValue decl start env middle value tail final result cost support step rest ih =>
    obtain ⟨raw, restCode, head, suffix, dest, compiled, restCompiled, adapted, restAdapted,
      written, rfl⟩ := CodeAdapted.let_eq ad
    have covered : Covers bound env := fun found => Nat.le_of_eq (prices found).symm
    obtain ⟨after, updated, witness, simulation, _, _, _, frame, x, id, word,
        found, price, allocated⟩ :=
      simulate spec bound support (Nat.le_add_right _ _) ⟨⟨aligned, budget⟩, covered⟩ step related
        compiled adapted written
    have cursor := Writer.cursor related.1.heap.frontier allocated
    have obj : SemanticValueAtAbi .tobject value := by
      obtain ⟨_, _, _, eq, _⟩ := support
      obtain ⟨_, _, made⟩ := sourceLetResult_box_eq eq step
      exact objectOfBox made
    obtain ⟨last, next, kind, physical, wp, rt', ok, repr, lastCursor⟩ :=
      ih ⟨restCode, restCompiled, restAdapted⟩ (Tight.bindObject prices _ obj)
        simulation.2.2.1 frame.1.1 (by simpa using frame.1.2)
    exact ⟨last, next, kind, physical, codeWP_letValue compiled adapted written simulation wp,
      rt', ok, repr, by rw [lastCursor, cursor, price, prices found, Nat.add_assoc]⟩

def OutcomeAt (hosts : ResolvedHosts) (target : FirTalos.AdaptedModule)
    (name : String) (st : Wasm.Store Host) (params tail : List Wasm.Value)
    (final : RuntimeState) (value : Value) (kind : AbiKind) (cost : Nat) : Prop :=
  (st.host.runtime.heap.AddressSpaceBudget cost ↔
    ConcreteExportTerminatesWith hosts.env target.wasmModule name st (params ++ tail)
      (fun last results => RefinedReturnPost final value kind tail last results ∧
        last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost)) ∧
  (¬ st.host.runtime.heap.AddressSpaceBudget cost ↔
    ConcreteExportTrapsWith hosts.env target.wasmModule name st (params ++ tail)
      (exhaustedPost (limit st.host.runtime.heap.heapCursor)))

theorem exactOutcome {params : List Wasm.Value}
    (spec : ConcreteSupportedExport p ctx src sym fn target hosts name)
    (derived : Spine ctx impl (prices locals) rt locals src final v cost)
    (ty : SemanticValueAtAbi spec.sourceResultKind v)
    (count : params.length = spec.targetFunction.numParams)
    (related : StateRelated fn rt locals st (spec.targetFunction.toLocals params.reverse) w)
    (aligned : ConcreteLocalFrameAligned fn rt locals st (spec.targetFunction.toLocals params.reverse) w)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (tail : List Wasm.Value) :
    OutcomeAt hosts target name st params tail final v spec.sourceResultKind cost := by
  have tight : Tight (prices locals) locals := fun found => prices_exact found
  have good : st.host.runtime.heap.AddressSpaceBudget cost →
      ConcreteExportTerminatesWith hosts.env target.wasmModule name st (params ++ tail)
        (fun last results => RefinedReturnPost final v spec.sourceResultKind tail last results ∧
          last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost) := by
    intro budget
    obtain ⟨after, last, kind, physical, wp, rt', ok, repr, cursor⟩ :=
      paidWP spec derived spec.bodyAdapted tight related aligned budget
    obtain ⟨bound, terminates⟩ := spec.terminatesWithExactCore (callerTail := tail) count wp
    refine ⟨spec.targetFunctionIndex, spec.exported, bound, ?_⟩
    intro fuel enough
    obtain ⟨_, _, ran, rfl, rfl⟩ := terminates fuel enough
    exact ⟨_, _, ran, ⟨last, physical, rt', ok, repr.ofSemanticValueAtAbi ty, rfl⟩, cursor⟩
  have bad : ¬st.host.runtime.heap.AddressSpaceBudget cost →
      ConcreteExportTrapsWith hosts.env target.wasmModule name st (params ++ tail)
        (exhaustedPost (limit st.host.runtime.heap.heapCursor)) := by
    intro short
    refine ⟨spec.targetFunctionIndex, spec.exported, ?_⟩
    apply concreteTrapsWith_of_wp_body_at spec.notImport spec.targetFunctionFound
    have front : (params ++ tail).take spec.targetFunction.numParams = params := by
      rw [← count]; simp
    rw [front]
    exact trapWP spec derived ⟨_, _, spec.bodyAdapted, spec.targetBodyEq⟩ tight related aligned valid short
  exact ⟨⟨good, fun ok => Classical.byContradiction fun short => ok.not_trapsWith (bad short)⟩,
    ⟨bad, fun fail budget => (good budget).not_trapsWith fail⟩⟩

theorem boundary {obs : Observation} {params : List Wasm.Value}
    (spec : ConcreteSupportedExport p ctx src sym fn target hosts name)
    (shape : Boxes ctx src) (returns : returnsObject (fun _ => False) src)
    (result : spec.sourceResultKind = .tobject)
    (evaluation : ExecEvaluates impl (sourceCodeState ctx rt locals src) obs)
    (returned : obs.outcome = .returned v)
    (count : params.length = spec.targetFunction.numParams)
    (related : StateRelated fn rt locals st (spec.targetFunction.toLocals params.reverse) w)
    (aligned : ConcreteLocalFrameAligned fn rt locals st (spec.targetFunction.toLocals params.reverse) w)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0) :
    ∃ final, obs = ReturnedObservation final v ∧
      ∀ tail, OutcomeAt hosts target name st params tail final v spec.sourceResultKind
        (total (prices locals) src) := by
  obtain ⟨final, eq, derived⟩ := recover shape (prices locals) evaluation returned
  have ty := resultType derived returns (by intros; contradiction)
  rw [← result] at ty
  exact ⟨final, eq, exactOutcome spec derived ty count related aligned valid⟩

end FirBlueprint.Targets.AddressSpace
