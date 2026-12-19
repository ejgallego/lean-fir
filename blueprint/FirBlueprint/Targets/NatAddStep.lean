import FirBlueprint.Targets.NatAddPreservation
import FirBlueprint.Targets.NatAddSpace
import FirTalos.ConcreteObservationSensitivity

/-! The installed provider exposes either the exact result cursor
or a target address-space failure without modifying memory or trace. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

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
