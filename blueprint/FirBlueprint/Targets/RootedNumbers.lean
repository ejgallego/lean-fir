import FirBlueprint.Targets.RootedPureRows

/-! Recover representation and price from the implementation law
and the actual response at the site, even when the argument ABI
strictly refines the parameter row. -/

open FirBlueprint.Contracts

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


def signedShape (z : Int) : PureExternalResultShape :=
  match Signed.tag? z with
  | none => .integer z
  | some n => .natural n

theorem signedShape_eq (z : Int) (rt : RuntimeState) :
    (signedShape z).resultKind = .tobject ∧
    (signedShape z).response rt = Signed.response rt z ∧
    (signedShape z).cost = Signed.bytes z := by
  unfold signedShape Signed.response Signed.bytes
  cases Signed.tag? z <;> exact ⟨rfl,rfl,rfl⟩

theorem object {shape : PureExternalResultShape} (rt : RuntimeState)
    (kind : shape.resultKind = .tobject) :
    SemanticValueAtAbi .tobject (shape.response rt).value := by
  cases shape with
  | integer i => exact .tobject _
  | natural n =>
    simp only [PureExternalResultShape.response, semanticNaturalExternalResponse, literal]
    split <;> exact .tobject _
  | scalar b => cases b <;> cases kind

theorem addStep {final : RuntimeState} {out : Value} {root : AbiKind} {steps cost : Nat}
    (law : impl.Implements NatAddResponse)
    (site : ExternalCallShape ctx impl rt env decl after val)
    (kind : site.resultKind = .tobject)
    (later : PaidBody ctx impl root after (bind env decl.fvarId val) tail final out steps cost) :
    ∃ a b, NatAddInputs (declarationExternalRequest site.declaration site.semanticArgs) rt a b ∧
      PaidBody ctx impl root rt env (.let decl tail) final out (steps+3)
        (naturalAllocationBytes (a+b) + cost) := by
  obtain ⟨a,b,inputs,eq⟩ := law _ _ _ site.semanticCalled
  exact ⟨a,b,inputs,.call site (.natural (a+b)) kind eq later⟩

theorem signedStep {final : RuntimeState} {out : Value} {root : AbiKind} {steps cost : Nat}
    (law : impl.Implements Signed.contract)
    (site : ExternalCallShape ctx impl rt env decl after val)
    (kind : site.resultKind = .tobject)
    (later : PaidBody ctx impl root after (bind env decl.fvarId val) tail final out steps cost) :
    ∃ operation z, Signed.Inputs rt operation site.semanticArgs.toList z ∧
      PaidBody ctx impl root rt env (.let decl tail) final out (steps+3)
        (Signed.bytes z + cost) := by
  obtain ⟨operation,_,z,input,eq⟩ := law _ _ _ site.semanticCalled
  obtain ⟨result, repr, charge⟩ := signedShape_eq z rt
  refine ⟨operation,z,input,?_⟩
  rw [← charge]
  exact .call site _ (kind.trans result.symm) (eq.symm.trans repr.symm) later

theorem signedExport {name : String}
    (spec : ConcreteSupportedExport program ctx (.let decl (.return decl.fvarId)) sym fn target hosts name)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject)
    {facts params} (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (law : impl.Implements Signed.contract)
    (site : ExternalCallShape ctx impl rt env decl after val)
    (kind : site.resultKind = .tobject) :
    ∃ operation z, Signed.Inputs rt operation site.semanticArgs.toList z ∧
      site.response = Signed.response rt z ∧
      (Signed.bytes z ≤ reserve →
        (∀ fuel obs, run fuel impl (sourceCodeState ctx rt env (.let decl (.return decl.fvarId)))
          = .done obs ↔ 5 ≤ fuel ∧ obs = ReturnedObservation after val) ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule name st params
          (RefinedReturnPost after val spec.sourceResultKind [])) := by
  obtain ⟨operation,_,z,input,eq⟩ := law _ _ _ site.semanticCalled
  obtain ⟨result, repr, charge⟩ := signedShape_eq z rt
  have ty : SemanticValueAtAbi spec.sourceResultKind val := by
    have same := site.sourceValueEq.trans (congrArg ExternalResponse.value (eq.symm.trans repr.symm))
    rw [root, same]
    exact object rt result
  have path : PaidBody ctx impl spec.sourceResultKind rt env (.let decl (.return decl.fvarId))
      after val 4 (Signed.bytes z) := by
    rw [← charge]
    exact .call site (signedShape z) (kind.trans result.symm) (eq.symm.trans repr.symm)
      (.ret (by simp [lookup, Fir.LeanIR.Impure.bind]) site.resultCompiled (by rw [root, kind]; rfl) ty)
  exact ⟨operation,z,input,eq.symm,path.exports spec caches entry⟩

end FirBlueprint.Targets.Rooted
