import FirBlueprint.Targets.NatAddBoundary
import FirBlueprint.Targets.NatFragmentExecution

/-! A total addition service on represented inputs with enough space,
with a decoder for the returned word and no caller-supplied source run. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatAddRun

variable {rt : RuntimeState} {u v : Value} {a b : Nat} {l r : Word32}
  {st : Wasm.Store Host} {w : RefinementWitness} {sym target hosts}

def decoded (sum : Nat) (last : Wasm.Store Host) (values : List Wasm.Value) : Prop :=
  ∃ word, values = [physicalOfLane (.word32 word)] ∧
    decodeNaturalOperand last.host.runtime.heap word = .ok sum

theorem readSum {last values}
    (ua : NatArgument rt u a) (vb : NatArgument rt v b)
    (post : sumPost st rt u v a b last values) : decoded (a + b) last values := by
  obtain ⟨_, _, arg⟩ := natAddCapturedExecution rt u v a b ua vb
  obtain ⟨⟨w, physical, related, _, repr, rfl⟩, _⟩ := post
  cases repr with
  | word32 value => exact ⟨_, rfl, decodeNaturalLane_refines related.heap value arg⟩
  | word64 value | float32Bits value | float64Bits value => cases value

theorem add
    (lower : lowerSupported natAddProgram = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (related : ConcreteRuntimeRel st.host.runtime w rt)
    (installed : st.host.externals = natAddProvider)
    (left : ValueRel w .tobject (.word32 l) u) (right : ValueRel w .tobject (.word32 r) v)
    (ua : NatArgument rt u a) (vb : NatArgument rt v b)
    (budget : st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b))) :
    runProgram 6 validationExternals natAddProgram natAddDeclaration.name #[u, v] rt =
      .done (ReturnedObservation (natAddCapturedFinalRuntime rt u v a b)
        (natAddCapturedFinalValue rt a b)) ∧
    ConcreteExportTerminatesWith hosts.env target.wasmModule natAddDeclaration.name.toString
      st [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
      (fun last results => sumPost st rt u v a b last results ∧ decoded (a + b) last results) := by
  obtain ⟨steps, terminal, _⟩ := natAddCapturedExecution rt u v a b ua vb
  have outcome := boundary lower adapt resolve related installed left right ua vb
    (budget.weaken (Nat.zero_le _))
  obtain ⟨index, exported, threshold, successes⟩ := outcome.1.mp budget
  refine ⟨(SourceFuel.result_iff steps terminal).mpr ⟨Nat.le_refl _, rfl⟩,
    index, exported, threshold, ?_⟩
  intro fuel enough
  obtain ⟨values, last, ran, post⟩ := successes fuel enough
  exact ⟨_, _, ran, post, readSum ua vb post⟩

theorem prepare (sym : Fir.Wasm.Module) (target : Wasm.Module)
    (a b : Nat) (budget : heapBase + naturalAllocationBytes a + naturalAllocationBytes b ≤ wordModulus) :
    let start := initialStore sym target natAddProvider
    let fst := literal {} (.nat a)
    let snd := literal fst.1 (.nat b)
    ∃ middle last l r w,
      allocateNatural start.host.runtime.heap a = .ok (middle, l) ∧
      allocateNatural middle b = .ok (last, r) ∧
      last.heapCursor = heapBase + naturalAllocationBytes a + naturalAllocationBytes b ∧
      ConcreteRuntimeRel (replaceHeap start last).host.runtime w snd.1 ∧
      ValueRel w .tobject (.word32 l) fst.2 ∧ ValueRel w .tobject (.word32 r) snd.2 ∧
      NatArgument snd.1 fst.2 a ∧ NatArgument snd.1 snd.2 b := by
  let start := initialStore sym target natAddProvider
  have empty : ConcreteRuntimeRel start.host.runtime
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) {} :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  have reserve : start.host.runtime.heap.AddressSpaceBudget
      (naturalAllocationBytes a + naturalAllocationBytes b) :=
    ⟨show 0 < heapBase by decide, by rw [← Nat.add_assoc]; exact budget⟩
  obtain ⟨middle, l, made, rest⟩ := empty.heap.frontier.allocateNatural_eq_ok_of_budget
    a reserve (Nat.le_add_right _ _)
  obtain ⟨w, _, _, related, left⟩ := FirTalos.Concrete.ConcreteRuntimeRel.allocateNatural empty made
  have reserve' : middle.AddressSpaceBudget (naturalAllocationBytes b) := by simpa using rest
  obtain ⟨last, r, made', _⟩ := related.heap.frontier.allocateNatural_eq_ok_of_budget
    b reserve' (Nat.le_refl _)
  obtain ⟨next, grows, _, final, right⟩ := FirTalos.Concrete.ConcreteRuntimeRel.allocateNatural related made'
  have eq := cursor empty.heap.frontier made
  have eq' := cursor related.heap.frontier made'
  exact ⟨middle, last, l, r, next, made, made', by rw [eq', eq]; rfl, final,
    left.witnessExtension grows, right, NatFragment.NatArgument.afterLiteral
      related.heap.locationsBeforeNext (NatFragment.literalNatArgument {} a) b,
    NatFragment.literalNatArgument _ _⟩


/-- One compiled package handles all represented natural pairs. The
second clause constructs the inputs from the two mathematical numbers
alone whenever their literal representations and the sum fit. -/
theorem exportInstance :
    ∃ sym target hosts ctx fn,
      lowerSupported natAddProgram = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∃ spec : ConcreteSupportedExport natAddProgram ctx body sym fn target hosts natAddDeclaration.name.toString,
        spec.sourceResultKind = .tobject ∧
        (∀ (rt : RuntimeState) (st : Wasm.Store Host) w (u v : Value) l r (a b : Nat),
          ConcreteRuntimeRel st.host.runtime w rt → st.host.externals = natAddProvider →
          ValueRel w .tobject (.word32 l) u → ValueRel w .tobject (.word32 r) v →
          NatArgument rt u a → NatArgument rt v b →
          st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (a + b)) →
          runProgram 6 validationExternals natAddProgram natAddDeclaration.name #[u, v] rt =
            .done (ReturnedObservation (natAddCapturedFinalRuntime rt u v a b)
              (natAddCapturedFinalValue rt a b)) ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule natAddDeclaration.name.toString
            st [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
            (fun last results => sumPost st rt u v a b last results ∧ decoded (a + b) last results)) ∧
        ∀ a b : Nat,
          heapBase + naturalAllocationBytes a + naturalAllocationBytes b +
            naturalAllocationBytes (a + b) ≤ wordModulus →
          let start := initialStore sym target.wasmModule natAddProvider
          let first := literal {} (.nat a)
          let second := literal first.1 (.nat b)
          ∃ middle heap l r,
            allocateNatural start.host.runtime.heap a = .ok (middle, l) ∧
            allocateNatural middle b = .ok (heap, r) ∧
            runProgram 6 validationExternals natAddProgram natAddDeclaration.name
              #[first.2, second.2] second.1 =
              .done (ReturnedObservation (natAddCapturedFinalRuntime second.1 first.2 second.2 a b)
                (natAddCapturedFinalValue second.1 a b)) ∧
            ConcreteExportTerminatesWith hosts.env target.wasmModule natAddDeclaration.name.toString
              (replaceHeap start heap) [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
              (fun last results => sumPost (replaceHeap start heap) second.1 first.2 second.2 a b last results ∧
                decoded (a + b) last results) := by
  obtain ⟨_, sym, target, hosts, _, _, lower, valid, adapt, resolve, _, spec, _, _, kind, _⟩ :=
    packageExists
  refine ⟨_, _, _, _, _, lower, valid, adapt, resolve, spec, kind, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _
    exact add lower adapt resolve
  · intro a b fits
    obtain ⟨middle, heap, l, r, w, first, second, eq, related, left, right, ua, vb⟩ :=
      prepare sym target.wasmModule a b (by omega)
    have pos : 0 < heapBase := by decide
    have budget : heap.AddressSpaceBudget (naturalAllocationBytes (a + b)) :=
      ⟨by omega, by rw [eq]; exact fits⟩
    exact ⟨_, _, _, _, first, second,
      add (st := replaceHeap (initialStore sym target.wasmModule natAddProvider) heap)
        lower adapt resolve related rfl left right ua vb budget⟩

end FirBlueprint.Targets.NatAddRun
