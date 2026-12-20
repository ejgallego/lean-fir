import FirBlueprint.Targets.BinaryNaturalRequest
import FirBlueprint.Targets.NatAddCapture
import FirBlueprint.Targets.NatAddProvider
import FirBlueprint.Targets.NatAddTargetCall
import FirBlueprint.Targets.NatAddSpace
import FirTalos.ConcreteObservationSensitivity

/-! The installed provider exposes either the exact result cursor
or a target address-space failure without modifying memory or trace. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets

/-- Two represented current natural inputs determine the real primitive call
and its complete successful-return postcondition. The provider identity is a
deployment premise; neither its response nor allocation success is assumed.
Metadata alignment and the exact source event are retained. -/
theorem natAddPrimitiveReturnOfRelatedInputs
    (operation : FirTalos.ExternalOperation)
    (named : operation.name = ``Nat.add)
    (parameterCount : operation.paramTypes.size = 2)
    (parameterKinds : operation.signature.params = #[.tobject, .tobject])
    (runtime : RuntimeState) (initial : Wasm.Store Host)
    (witness : RefinementWitness) (leftValue rightValue : Value)
    (leftWord rightWord : Word32) (left right remainingBytes : Nat)
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (installed : initial.host.externals = natAddProvider)
    (leftRelated : ValueRel witness .tobject (.word32 leftWord) leftValue)
    (rightRelated : ValueRel witness .tobject (.word32 rightWord) rightValue)
    (leftArgument : NatArgument runtime leftValue left)
    (rightArgument : NatArgument runtime rightValue right)
    (budget : initial.host.runtime.heap.AddressSpaceBudget remainingBytes)
    (fits : naturalAllocationBytes (left + right) ≤ remainingBytes) :
    ∃ final physical,
      (externalFn operation .tobject).invoke initial
          [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
        .Return [physical] final ∧
      RefinedReturnPost
        (natAddCapturedFinalRuntime runtime leftValue rightValue left right)
        (natAddCapturedFinalValue runtime left right) .tobject [] final [physical] ∧
      final.host.runtime.heap.AddressSpaceBudget
        (remainingBytes - naturalAllocationBytes (left + right)) := by
  have requestRelated := binaryNaturalRequestRelated operation witness
    leftWord rightWord leftValue rightValue parameterCount parameterKinds leftRelated rightRelated
  have inputs : NatAddInputs (operation.request #[leftValue, rightValue]) runtime left right :=
    ⟨named, leftValue, rightValue, rfl, leftArgument, rightArgument⟩
  have semanticCalled := (validation_natAdd inputs).1
  have handler : Contracts.NaturalImport.HandlerAt natAddProvider
      (concreteExternalRequest operation .tobject #[.word32 leftWord, .word32 rightWord])
      initial.host.runtime (left + right) :=
    natAddProvider_handlerAt related requestRelated
      (by simpa [concreteExternalRequest] using parameterKinds) rfl inputs
  rw [← installed] at handler
  have decoded : decodePhysicalLanes 0 operation.signature.params.toList
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
      .ok [.word32 leftWord, .word32 rightWord] := by
    simp [parameterKinds, decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      AbiKind.valueType, Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  obtain ⟨result, word, afterWitness, _, _, _, post, operationStep, failureClear,
      residualBudget, _⟩ :=
    Contracts.NaturalImport.externalStep_of_budget operation initial
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)]
      [.word32 leftWord, .word32 rightWord] #[leftValue, rightValue] witness
      runtime validationExternals (left + right) remainingBytes decoded related
      requestRelated handler semanticCalled budget fits
  refine ⟨_, _, operationStep, ?_, residualBudget⟩
  refine ⟨afterWitness, _, ?_, failureClear, ?_, rfl⟩
  · simpa [replaceRuntime, clearFailure, semanticExternalRuntimeAfter,
      natAddCapturedFinalRuntime, semanticExternalEvent, FirTalos.ExternalOperation.request,
      named] using post.runtime
  · exact physicalOfLane_related post.value

end FirBlueprint.Targets

namespace FirBlueprint.Targets.NatAddRun

variable {rt : RuntimeState} {u v : Value} {a b : Nat} {l r : Word32}
  {st : Wasm.Store Host} {w : RefinementWitness}

def request (l r : Word32) :=
  concreteExternalRequest natAddExternalOperation .tobject #[.word32 l, .word32 r]

theorem primitive (related : ConcreteRuntimeRel st.host.runtime w rt)
    (installed : st.host.externals = natAddProvider)
    (left : ValueRel w .tobject (.word32 l) u) (right : ValueRel w .tobject (.word32 r) v)
    (ua : NatArgument rt u a) (vb : NatArgument rt v b) :
    (externalFn natAddExternalOperation .tobject).invoke st
      [physicalOfLane (.word32 l), physicalOfLane (.word32 r)] =
      match allocateNatural st.host.runtime.heap (a + b) with
      | .error e => trap (clearFailure st) (.runtime e.toTrap)
      | .ok (heap, word) =>
        .Return [physicalOfLane (.word32 word)]
          (replaceRuntime st (st.host.runtime.applyExternalResponse (request l r)
            (concreteNaturalExternalResponse st.host.runtime heap word))) := by
  have decoded : decodePhysicalLanes 0 natAddExternalOperation.signature.params.toList
      [physicalOfLane (.word32 l), physicalOfLane (.word32 r)] =
      .ok [.word32 l, .word32 r] := by
    simp [natAddExternalOperation, decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      AbiKind.valueType, Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have first := decodeNaturalLane_refines related.heap left ua
  have second := decodeNaturalLane_refines related.heap right vb
  have provider : natAddProvider.call (request l r) st.host.runtime =
      (do
        let (heap, word) ← allocateNatural st.host.runtime.heap (a + b)
        pure (concreteNaturalExternalResponse st.host.runtime heap word)) := by
    have accepted : ((request l r).name == ``Nat.add &&
        (request l r).paramKinds == #[.tobject, .tobject] &&
        (request l r).resultKind == .tobject) = true := by rfl
    simp only [natAddProvider, binaryNaturalProvider, accepted,
      ↓reduceIte, show (request l r).args.toList = [.word32 l, .word32 r] by rfl, first, second,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [externalFn, externalStep, decoded, installed, ConcreteExternalImpl.invoke,
    show concreteExternalRequest natAddExternalOperation .tobject [.word32 l, .word32 r].toArray =
      request l r by rfl, provider]
  cases allocated : allocateNatural st.host.runtime.heap (a + b) with
  | error err => rfl
  | ok pair => cases pair; rfl


theorem trapExport {source : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {env : Wasm.HostEnv Host} {primitive : Wasm.HostFn Host}
    {left right : Wasm.Value} {failure : HostFailure}
    (lowered : lowerSupported natAddProgram = .ok source)
    (adapted : FirTalos.adapt source = .ok target)
    (installed : env.funcs[0]? = some primitive)
    (called : primitive.invoke st [left, right] = trap (clearFailure st) failure)
    (tail : List Wasm.Value) :
    ConcreteExportTrapsWith env target.wasmModule natAddDeclaration.name.toString
      st (right :: left :: tail) (fun final _ => final.host.runtime = st.host.runtime ∧
        final.host.failure? = some failure) := by
  rw [natAddAdaptedModuleShape lowered abiKind?_tobject adapted]
  refine ⟨1, by simp [Wasm.Module.findExport], ?_⟩
  apply concreteTrapsWith_of_wp_body_at (function := {
      params := [.i32, .i32], locals := [.i32], results := [.i32]
      body := [.localGet 0, .localGet 1, .call 0, .localSet 2, .localGet 2, .ret] })
    (by rfl) (by rfl)
  simp [Wasm.wp_localGet_cons, Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.Locals.get]
  apply Wasm.wp_call_host_cons (imp := {
    module := "lean.extern", name := (``Nat.add).toString,
    params := [.i32, .i32], results := [.i32] }) (by rfl) installed
  · intro results final run
    simp [called, trap] at run
  · intro final msg run
    simp [called, trap] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨rfl, rfl⟩
  · intro final tag args run
    simp [called, trap] at run

theorem paidStep (related : ConcreteRuntimeRel st.host.runtime w rt)
    (installed : st.host.externals = natAddProvider)
    (left : ValueRel w .tobject (.word32 l) u) (right : ValueRel w .tobject (.word32 r) v)
    (ua : NatArgument rt u a) (vb : NatArgument rt v b)
    (budget : st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b))) :
    ∃ final physical,
      (externalFn natAddExternalOperation .tobject).invoke st
        [physicalOfLane (.word32 l), physicalOfLane (.word32 r)] = .Return [physical] final ∧
      RefinedReturnPost (natAddCapturedFinalRuntime rt u v a b)
        (natAddCapturedFinalValue rt a b) .tobject [] final [physical] ∧
      final.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + naturalAllocationBytes (a + b) ∧
      final.host.externals = natAddProvider := by
  obtain ⟨final, physical, called, post, _⟩ := natAddPrimitiveReturnOfRelatedInputs
    natAddExternalOperation rfl rfl rfl rt st w u v l r a b _ related installed left right ua vb budget
    (Nat.le_refl _)
  have exactCall := primitive related installed left right ua vb
  obtain ⟨heap, word, allocated, _⟩ := related.heap.frontier.allocateNatural_eq_ok_of_budget
    (a + b) budget (Nat.le_refl _)
  rw [allocated, called] at exactCall
  cases exactCall
  exact ⟨_, _, called, post, cursor related.heap.frontier allocated, installed⟩

end FirBlueprint.Targets.NatAddRun
