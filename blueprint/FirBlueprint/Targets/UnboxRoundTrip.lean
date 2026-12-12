import FirBlueprint.Targets.UnboxExport

/-! Every scalar has a represented input for the corresponding generated export.
The host box operation prepares it using the ordinary representation policy. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)
open private FirBlueprint.Targets.ScalarFragment.scalarBoxWithinBudget
  from FirBlueprint.Targets.ScalarFragmentUniversalPreservation

namespace FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry

def boxed (runtime : RuntimeState) (x : BoxedScalar) : RuntimeState × Value :=
  if x.kind.allowsTaggedRepresentation = true ∧ x.payload.toNat ≤ maxTaggedPayload then
    (runtime, .object (.tagged x.payload))
  else
    (semanticBoxResult runtime x, .object (.heap runtime.nextLocation))

theorem prepare (runtime : RuntimeState) (x : BoxedScalar) :
    box runtime x.kind.semanticType x.semanticValue = .ok (boxed runtime x) ∧
    unbox (boxed runtime x).1 x.kind.semanticType (boxed runtime x).2 = .ok x.semanticValue := by
  rw [semanticBox_split, boxed]
  split
  · rename_i h
    refine ⟨rfl, ?_⟩
    have allowed := h.1
    have typed : unbox runtime x.kind.semanticType (.object (.tagged x.payload)) =
        .ok (BoxedScalar.ofPayload x.kind x.payload).semanticValue := by
      cases type : x.kind <;> rw [type] at allowed <;> try contradiction
      all_goals rfl
    simpa only [BoxedScalar.ofPayload_kind_payload] using typed
  · refine ⟨rfl, ?_⟩
    simp [unbox, getLiveCell, semanticBoxResult, semanticBoxCell, findCell?,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

def bytes (x : BoxedScalar) : Nat := scalarBoxAllocationBytes (boxed {} x).2

theorem host {st : Wasm.Store Host} {w : RefinementWitness} {runtime : RuntimeState}
    {reserve : Nat} {x : BoxedScalar}
    (related : ConcreteRuntimeRel st.host.runtime w runtime)
    (budget : st.host.runtime.heap.AddressSpaceBudget (bytes x + reserve)) :
    ∃ next word w',
      boxStep x.kind .tobject st [physicalOfLane x.lane] =
        .Return [physicalOfLane (.word32 word)] next ∧
      ConcreteRuntimeRel next.host.runtime w' (boxed runtime x).1 ∧ next.host.failure? = none ∧
      PhysicalValueRel w' .tobject (physicalOfLane (.word32 word)) (boxed runtime x).2 ∧
      next.host.runtime.heap.AddressSpaceBudget reserve := by
  have eq : bytes x = scalarBoxAllocationBytes (boxed runtime x).2 := by
    unfold bytes boxed
    split <;> rfl
  rw [eq] at budget
  have semantic := (prepare runtime x).1
  obtain ⟨heap, word, allocated, rest⟩ := FirBlueprint.Targets.ScalarFragment.scalarBoxWithinBudget (scalar := x)
    (middle := (boxed runtime x).1) (value := (boxed runtime x).2)
    related.heap.frontier semantic budget
  obtain ⟨_, _, w', _, _, rt, repr, source⟩ := FirTalos.Concrete.ConcreteRuntimeRel.boxScalar related allocated
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (semantic.symm.trans source))
  obtain ⟨ran, after, value⟩ := boxStep_of_refines (initial := st) rfl allocated semantic rt repr
  exact ⟨_, _, w', ran, after, rfl, physicalOfLane_related value, rest⟩


theorem bytes_eq (x : BoxedScalar) :
    bytes x = if x.kind.allowsTaggedRepresentation = true ∧
        x.payload.toNat ≤ maxImmediatePayload then 0 else 40 := by
  have le : maxImmediatePayload ≤ maxTaggedPayload := by decide
  unfold bytes boxed
  split
  · rename_i h
    simp only [scalarBoxAllocationBytes, naturalAllocationBytes, h.1, h.2, ite_true, true_and]
    split <;> rfl
  · rename_i h
    rw [ite_eq_right (fun ok => h ⟨ok.1, ok.2.trans le⟩)]
    rfl


/-- The box host function and generated unbox export round-trip every
bit pattern. The source named run consumes four inspections. -/
theorem roundTrip (kind : BoxedScalarKind) :
    ∃ sym target hosts,
      lowerSupported (program kind) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ x : BoxedScalar, x.kind = kind →
        ∃ next word,
          boxStep kind .tobject (initialStore sym target.wasmModule) [physicalOfLane x.lane] =
            .Return [physicalOfLane (.word32 word)] next ∧
          (∀ impl, runProgram 4 impl (program kind) name #[(boxed {} x).2] (boxed {} x).1 =
            .done (ReturnedObservation (boxed {} x).1 x.semanticValue)) ∧
          ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString next
            (physicalOfLane (.word32 word) :: tail) (fun final results =>
              RefinedReturnPost (boxed {} x).1 x.semanticValue kind.abiKind tail final results ∧
              results = physicalOfLane x.lane :: tail) := by
  obtain ⟨sym, target, hosts, lower, valid, adapt, resolve, runs⟩ := compiled kind
  refine ⟨_, _, _, lower, valid, adapt, resolve, ?_⟩
  rintro x rfl
  let st := initialStore sym target.wasmModule
  have related : ConcreteRuntimeRel st.host.runtime
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) {} :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  have budget : st.host.runtime.heap.AddressSpaceBudget (bytes x + 0) := by
    rw [bytes_eq]
    split <;> constructor
    all_goals first | change 0 < heapBase; decide
                    | change heapBase + _ ≤ wordModulus; decide
  obtain ⟨next, word, w, step, rt, clear, repr, _⟩ := host related budget
  have read := (prepare {} x).2
  have compatible := (unboxCompatible_iff read).mpr ⟨x, rfl, rfl⟩
  refine ⟨next, word, step, named read, ?_⟩
  intro tail
  obtain ⟨y, eq, _, post⟩ := (runs (named read rejectExternals)
    (value := x.semanticValue) rfl rt clear repr tail).2.2 compatible
  have same : x = y := by cases x <;> cases y <;> cases eq <;> rfl
  subst y
  exact post

end FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry
