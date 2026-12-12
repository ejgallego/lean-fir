import FirBlueprint.Targets.NatAddSpace
import FirBlueprint.Targets.RootedSpine
import FirTalos.ConcreteExternalCallRequest

/-! The three existing refinement laws select a response at its
actual shape. Refined arguments can be decoded at the parameter row. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.Rooted

variable {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {impl : ExternalImpl} {rt after : RuntimeState}
  {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure} {val : Value}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {locals : Wasm.Locals}
  {s t : MachineState} {physical : StructuredWasmState Host} {reserve : Nat}
  {op : FirTalos.ExternalOperation} {kind : AbiKind} {args : List Wasm.Value}
  {shape : PureExternalResultShape}

open private NatAddRun.cursorAt from FirBlueprint.Targets.NatAddSpace

theorem pureEvidence {lanes : List LaneValue} {vs : Array Value}
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (frame : ConcreteBudgetedPureExternalFrame fn impl reserve rt env st locals w)
    (decoded : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (request : ConcreteExternalRequestRel w (concreteExternalRequest op kind lanes.toArray)
      (op.request vs))
    (result : kind = shape.resultKind)
    (called : impl.call (op.request vs) rt = .ok (shape.response rt))
    (fits : shape.cost ≤ reserve) :
    ∃ store next word, ConcreteExternalCallEvidence op kind st args rt
      (semanticExternalRuntimeAfter (op.request vs) rt (shape.response rt)) (shape.response rt).value
      w store next word ∧ store.host.runtime.heap.AddressSpaceBudget (reserve - shape.cost) ∧
      store.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + shape.cost := by
  cases shape with
  | integer i =>
    obtain ⟨heap, word, made, step, _, ext, runtime, value, budget, keep⟩ :=
      integerExternalStep_of_budget op kind st args lanes vs w rt impl i reserve decoded rel request
        frame.2.1 result called frame.1.2 fits
    refine ⟨_, _, _, ⟨step, ext, runtime, rfl, value, rfl,
      ⟨rfl, ext.closureDispatch, rfl, ext.closureDescriptors⟩, WitnessTransport.ofExtension ext, keep,
      ?_, ?_, rfl, rfl, rfl⟩, budget, ?_⟩
    · exact HeaderCapacityTransport.allocateInteger _ _ w _ _ rel.heap.frontier made
    · exact semanticIntegerExternalResponse_ordinaryPersistenceTransport _ rt i
    · obtain ⟨_, _, _, allocated, _, eq⟩ := allocateInteger_decompose _ _ _ _ made
      change heap.heapCursor = _ + integerAllocationBytes i
      rw [eq]
      exact NatAddRun.cursorAt rel.heap.frontier allocated
  | natural n =>
    obtain ⟨heap, word, next, made, step, _, ext, runtime, value, budget, keep⟩ :=
      naturalExternalStep_of_budget op kind st args lanes vs w rt impl n reserve decoded rel request
        frame.2.2.1 result called frame.1.2 fits
    refine ⟨_, _, _, ⟨step, ext, runtime, rfl, value, rfl,
      ⟨rfl, ext.closureDispatch, rfl, ext.closureDescriptors⟩, WitnessTransport.ofExtension ext, keep,
      ?_, ?_, rfl, rfl, rfl⟩, budget, ?_⟩
    · exact HeaderCapacityTransport.allocateNatural _ _ w _ _ rel.heap.frontier made
    · exact semanticNaturalExternalResponse_ordinaryPersistenceTransport _ rt n
    · exact NatAddRun.cursor rel.heap.frontier made
  | scalar b =>
    obtain ⟨step, _, runtime, value⟩ :=
      scalarExternalStep op kind st args lanes vs w rt impl b decoded rel request frame.2.2.2
        result called
    exact ⟨_, w, _, ⟨step, .refl w, runtime, rfl, value, rfl, ⟨rfl,rfl,rfl,rfl⟩,
      WitnessTransport.refl w, ClosureAllocationsPersistent.refl w,
      HeaderCapacityTransport.refl _ w, semanticScalarExternalResponse_ordinaryPersistenceTransport _ rt b,
      rfl, rfl, rfl⟩, frame.1.2, rfl⟩

end FirBlueprint.Targets.Rooted
