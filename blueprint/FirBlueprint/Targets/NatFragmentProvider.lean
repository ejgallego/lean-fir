import FirBlueprint.Targets.NatFragmentEntryLaw

/-! A matching pair of handlers for the entry frame's universal
refinement laws. The source restricts the validation dispatcher to
addition. The concrete wrapper uses the declared binary object ABI
even for requests whose kind fields were not fixed by the relation. -/

open private uniqueNat from FirBlueprint.Targets.NatFragmentCompute

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Provider

def addOnly : ExternalImpl where
  call request runtime :=
    if request.name = ``Nat.add then validationExternals.call request runtime
    else rejectExternals.call request runtime

def normalize (req : ConcreteExternalRequest) : ConcreteExternalRequest :=
  { req with paramKinds := #[.tobject, .tobject], resultKind := .tobject }

def handler : ConcreteExternalImpl where
  call req state := natAddProvider.call (normalize req) state

theorem canonical {req : ConcreteExternalRequest}
    (params : req.paramKinds = #[.tobject, .tobject]) (result : req.resultKind = .tobject)
    (state : ConcreteRuntimeState) :
    handler.call req state = natAddProvider.call req state := by
  have eq : normalize req = req := by
    unfold normalize
    rw [← params, ← result]
  exact congrArg (fun q => natAddProvider.call q state) eq

theorem addition : Source.ProvidesAdd addOnly := by
  intro req rt a b inputs
  simp only [addOnly, inputs.1, ↓reduceIte]
  exact (validation_natAdd inputs).1

theorem implements : addOnly.Implements NatAddResponse := by
  intro req rt response called
  by_cases name : req.name = ``Nat.add
  · exact (validation_natAdd_iff name).mp (by simpa [addOnly, name] using called)
  · simp [addOnly, name, rejectExternals] at called

theorem responseInj {a b : Nat}
    (eq : semanticNaturalExternalResponse rt a = semanticNaturalExternalResponse rt b) :
    a = b := by
  have value : (literal rt (.nat a)).2 = (literal rt (.nat b)).2 := congrArg ExternalResponse.value eq
  have heap : (literal rt (.nat a)).1.heap = (literal rt (.nat b)).1.heap :=
    congrArg ExternalResponse.heap eq
  have first := literalNatArgument rt a
  rw [value] at first
  exact uniqueNat first (NatArgument.transportHeap (literalNatArgument rt b) heap)

theorem integer : handler.IntegerResultRefines addOnly := by
  intro before w rt req source z heap word rel matchReq called paid
  obtain ⟨a, b, _, eq⟩ := implements _ _ _ called
  by_cases small : a + b ≤ maxTaggedPayload
  · have values := congrArg ExternalResponse.value eq
    simp [semanticNaturalExternalResponse, semanticIntegerExternalResponse, literal, small] at values
  · have heaps := congrArg ExternalResponse.heap eq
    simp [semanticNaturalExternalResponse, semanticIntegerExternalResponse, semanticIntegerResult,
      literal, small, alloc] at heaps
    cases heaps

theorem scalar : FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines handler addOnly := by
  intro before w rt req source scalar rel matchReq called
  obtain ⟨a, b, _, eq⟩ := implements _ _ _ called
  have values := congrArg ExternalResponse.value eq
  cases scalar <;> simp [semanticNaturalExternalResponse, semanticScalarExternalResponse,
    BoxedScalar.semanticValue, literal] at values <;> split at values <;> cases values

end Provider

end FirBlueprint.Targets.NatFragment
