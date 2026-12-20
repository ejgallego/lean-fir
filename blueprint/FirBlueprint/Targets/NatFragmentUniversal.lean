import FirBlueprint.Targets.NatFragmentProvider

/-! The entry relation can choose precise object lanes independently
for the two inputs. The checked decoder accepts all three object kinds. -/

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

variable {w : RefinementWitness} {kind : AbiKind} {lane : LaneValue} {v : Value}
  {a b : Nat} {req : ConcreteExternalRequest} {src : ExternalRequest}

theorem widen (arg : NatArgument rt v a) (repr : ValueRel w kind lane v) :
    ValueRel w .tobject lane v := by
  cases arg with
  | tagged =>
    cases repr with
    | tagged h => exact .tobject (.tagged h)
    | tobject h => exact .tobject h
  | heap =>
    cases repr with
    | object h => exact .tobject (.heap h)
    | tobject h => exact .tobject h

theorem normalized (matchReq : ConcreteExternalRequestRel w req src)
    (inputs : NatAddInputs src rt a b) :
    ConcreteExternalRequestRel w (normalize req) src := by
  obtain ⟨_, l, r, args, left, right⟩ := inputs
  have kinds : req.paramKinds.size = 2 := by rw [matchReq.paramKindsSize, args]; rfl
  refine ⟨matchReq.name, matchReq.paramTypes, matchReq.resultType,
    matchReq.paramTypesSize.trans kinds, by rw [args]; rfl, matchReq.argsSize, ?_⟩
  intro i kind lane value k read arg
  have inBounds : i < req.paramKinds.size := by
    rw [kinds]
    exact Array.getElem?_eq_some_iff.mp k |>.choose
  have typed := matchReq.arguments i _ lane value (Array.getElem?_eq_getElem inBounds) read arg
  match i with
  | 0 =>
    simp [args] at arg
    simp [normalize] at k
    subst value kind
    exact widen left typed
  | 1 =>
    simp [args] at arg
    simp [normalize] at k
    subst value kind
    exact widen right typed
  | i + 2 => omega

theorem natural : FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines handler addOnly := by
  intro before w rt req src n heap word rel matchReq called paid
  obtain ⟨a, b, inputs, eq⟩ := implements _ _ _ called
  cases responseInj eq
  exact natAddProvider_handlerAt rel (normalized matchReq inputs) rfl rfl inputs paid

def Refines (table : ConcreteExternalImpl) (impl : ExternalImpl) : Prop :=
  table.IntegerResultRefines impl ∧
  FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines table impl ∧
  FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines table impl

theorem handler_refines : Refines handler addOnly := ⟨integer, natural, scalar⟩

end Provider

end FirBlueprint.Targets.NatFragment
