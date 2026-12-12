import FirBlueprint.Targets.NatAddReturn
import FirBlueprint.Targets.NatAddPackage
import FirBlueprint.Targets.NatAddStep

/-! Exact resource boundary for a named source return, including
the target-side failure when the sum cannot be allocated. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatAddRun

def exhaustedPost (st : Wasm.Store Host) (sum : Nat)
    (last : Wasm.Store Host) (_msg : String) : Prop :=
  last.host.runtime = st.host.runtime ∧
  last.host.failure? = some (.runtime (.target (.memory
    (.addressSpaceExhausted (st.host.runtime.heap.heapCursor + naturalAllocationBytes sum)))))

def sumPost (st : Wasm.Store Host) (rt : RuntimeState) (u v : Value) (a b : Nat)
    (last : Wasm.Store Host) (values : List Wasm.Value) : Prop :=
  RefinedReturnPost (natAddCapturedFinalRuntime rt u v a b)
    (natAddCapturedFinalValue rt a b) .tobject [] last values ∧
  last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + naturalAllocationBytes (a + b) ∧
  last.host.externals = natAddProvider

variable {rt : RuntimeState} {u v : Value} {a b : Nat} {l r : Word32}
  {st : Wasm.Store Host} {w : RefinementWitness} {sym target hosts}

theorem boundary
    (lower : lowerSupported natAddProgram = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (related : ConcreteRuntimeRel st.host.runtime w rt)
    (installed : st.host.externals = natAddProvider)
    (left : ValueRel w .tobject (.word32 l) u) (right : ValueRel w .tobject (.word32 r) v)
    (ua : NatArgument rt u a) (vb : NatArgument rt v b)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0) :
    let args := [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
    (st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b)) ↔
      ConcreteExportTerminatesWith hosts.env target.wasmModule natAddDeclaration.name.toString
        st args (sumPost st rt u v a b)) ∧
    (¬ st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b)) ↔
      ConcreteExportTrapsWith hosts.env target.wasmModule natAddDeclaration.name.toString
        st args (exhaustedPost st (a + b))) := by
  let args := [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
  have host := natAddResolvedHostOfCanonicalAbi lower abiKind?_tobject resolve
  have good : st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b)) →
      ConcreteExportTerminatesWith hosts.env target.wasmModule natAddDeclaration.name.toString
        st args (sumPost st rt u v a b) := by
    intro fits
    obtain ⟨after, physical, called, post, cursor, provider⟩ :=
      paidStep related installed left right ua vb fits
    obtain ⟨index, exported, threshold, successes⟩ :=
      natAddTargetExportOfPrimitiveCall lower abiKind?_tobject adapt host called
    refine ⟨index, exported, threshold, ?_⟩
    intro fuel enough
    obtain ⟨_, _, ran, rfl, rfl⟩ := successes fuel enough
    exact ⟨_, _, ran, post, cursor, provider⟩
  have bad : ¬st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b)) →
      ConcreteExportTrapsWith hosts.env target.wasmModule natAddDeclaration.name.toString
        st args (exhaustedPost st (a + b)) := by
    intro short
    have failed := primitive related installed left right ua vb
    rw [overflow related.heap left right ua vb valid short] at failed
    exact trapExport lower adapt host failed []
  exact ⟨⟨good, fun ok => Classical.byContradiction fun short => ok.not_trapsWith (bad short)⟩,
    ⟨bad, fun fail budget => (good budget).not_trapsWith fail⟩⟩


/-- Any successful target fuel suffices to rule out the trap branch. -/
theorem raw {fuel : Nat} {obs : Observation} {value : Value}
    (lower : lowerSupported natAddProgram = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (related : ConcreteRuntimeRel st.host.runtime w rt)
    (installed : st.host.externals = natAddProvider)
    (left : ValueRel w .tobject (.word32 l) u) (right : ValueRel w .tobject (.word32 r) v)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (run : runProgram fuel validationExternals natAddProgram natAddDeclaration.name #[u, v] rt =
      .done obs)
    (returned : obs.outcome = .returned value) :
    6 ≤ fuel ∧ ∃ a b, NatArgument rt u a ∧ NatArgument rt v b ∧
      obs = ReturnedObservation (natAddCapturedFinalRuntime rt u v a b)
        (natAddCapturedFinalValue rt a b) ∧
      let args := [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
      (st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b)) ↔
        ∃ idx gas results last,
          target.wasmModule.findExport natAddDeclaration.name.toString = some idx ∧
          Wasm.run gas target.wasmModule idx st args hosts.env = .Success results last) ∧
      ∀ idx gas results last,
        target.wasmModule.findExport natAddDeclaration.name.toString = some idx →
        Wasm.run gas target.wasmModule idx st args hosts.env = .Success results last →
        sumPost st rt u v a b last results := by
  obtain ⟨enough, a, b, ua, vb, observed⟩ := (named_iff returned).mp run
  obtain ⟨good, bad⟩ := boundary lower adapt resolve related installed left right ua vb valid
  refine ⟨enough, a, b, ua, vb, observed, ?_⟩
  let args := [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
  have check : ∀ idx gas results last,
      target.wasmModule.findExport natAddDeclaration.name.toString = some idx →
      Wasm.run gas target.wasmModule idx st args hosts.env = .Success results last →
      st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b)) ∧
        sumPost st rt u v a b last results := by
    intro idx gas results last found ran
    have stable := fun more (le : gas ≤ more) =>
      (Wasm.run_fuel_mono le (fun exhausted => by rw [ran] at exhausted; contradiction)).trans ran
    by_cases fits : st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b))
    · obtain ⟨_, exp, threshold, successes⟩ := good.mp fits
      cases Option.some.inj (found.symm.trans exp)
      obtain ⟨_, _, out, post⟩ := successes (max gas threshold) (Nat.le_max_right _ _)
      cases (stable _ (Nat.le_max_left gas threshold)).symm.trans out
      exact ⟨fits, post⟩
    · obtain ⟨_, exp, threshold, traps⟩ := bad.mp fits
      cases Option.some.inj (found.symm.trans exp)
      obtain ⟨_, _, out, _⟩ := traps (max gas threshold) (Nat.le_max_right _ _)
      cases (stable _ (Nat.le_max_left gas threshold)).symm.trans out
  refine ⟨⟨?_, ?_⟩, fun i g vs s exp ran => (check i g vs s exp ran).2⟩
  · intro paid
    obtain ⟨i, exp, threshold, successes⟩ := good.mp paid
    obtain ⟨vs, last, ran, _⟩ := successes threshold (Nat.le_refl _)
    exact ⟨_, _, _, _, exp, ran⟩
  · rintro ⟨i, g, vs, s, exp, ran⟩
    exact (check i g vs s exp ran).1

end FirBlueprint.Targets.NatAddRun
