import FirBlueprint.Targets.RootedPureEvidence

/-! No equality between the actual argument kinds and the declaration
parameter kinds is needed after staging. -/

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

theorem callEvidence {site : ExternalCallShape ctx impl rt env decl after val}
    {imp labels joins frames remainder rest targetFrames callIndex resultIndex}
    (ready : ConcreteStructuredExternalCallControl program ctx sym fn target hosts impl
      site op kind imp labels tail joins frames st locals remainder rest targetFrames w args
      callIndex resultIndex s physical)
    (frame : ConcreteBudgetedPureExternalFrame fn impl reserve rt env st locals w)
    (result : site.resultKind = shape.resultKind)
    (response : site.response = shape.response rt)
    (fits : shape.cost ≤ reserve) :
    ∃ store next word, ConcreteExternalCallEvidence op kind st args rt after val w store next word ∧
      ConcreteBudgetedPureExternalFrame fn impl (reserve - shape.cost) after env store locals next ∧
      store.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + shape.cost := by
  obtain ⟨lanes, decoded, request⟩ := ready.decodeRequest
  have output : kind = shape.resultKind := by
    have eq := congrArg (fun results : Array AbiKind => results[0]?) ready.resultSignature
    simpa [ready.parameterSignature, result] using eq.symm
  have name := ready.operationName.symm.trans ready.operationMatches.name
  have same : op.request site.semanticArgs =
      declarationExternalRequest site.declaration site.semanticArgs := by
    simp [FirTalos.ExternalOperation.request, declarationExternalRequest, ready.operationName,
      name, ready.operationMatches.paramTypes, ready.operationMatches.resultType]
  have ok : impl.call (op.request site.semanticArgs) rt = .ok (shape.response rt) := by
    rw [same, ← response]
    exact site.semanticCalled
  obtain ⟨store, next, word, evidence, budget, cursor⟩ :=
    pureEvidence ready.callerStateRelated.1 frame decoded request output ok fits
  have call : ConcreteExternalCallEvidence op kind st args rt after val w store next word := by
    simpa only [site.nextRuntimeEq, site.sourceValueEq, response, ← same] using evidence
  refine ⟨_, _, _, call, ⟨⟨frame.1.1, budget⟩, ?_⟩, cursor⟩
  rw [call.externalsPreserved]
  exact frame.2

end FirBlueprint.Targets.Rooted
