import FirBlueprint.Targets.NatFragmentProvider

/-! Compare installed tables only at the actual concrete requests
issued by the resolved import. Success and failure must both agree. -/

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


namespace Table

variable {table : ConcreteExternalImpl} {m : Wasm.Module} {host : Wasm.HostEnv Host}
  {gas index : Nat} {tape : Wasm.Program} {imp : Fir.Wasm.Import}
  {st : Wasm.Store Host} {args : List Wasm.Value}

def Compatible (table : ConcreteExternalImpl) : Prop :=
  ∀ (args : Array LaneValue) runtime,
    let request := concreteExternalRequest natAddExternalOperation .tobject args
    table.call request runtime = natAddProvider.call request runtime

theorem normalized : Compatible Provider.handler :=
  fun _ _ => Provider.canonical rfl rfl _

def put (st : Wasm.Store Host) (table : ConcreteExternalImpl) : Wasm.Store Host :=
  { st with host := {st.host with externals := table} }

inductive HostPair (table : ConcreteExternalImpl) : Wasm.HostResult Host → Wasm.HostResult Host → Prop
  | ret (values : List Wasm.Value) (st : Wasm.Store Host) :
      HostPair table (.Return values (put st natAddProvider)) (.Return values (put st table))
  | trap (st : Wasm.Store Host) (msg : String) :
      HostPair table (.Trap (put st natAddProvider) msg) (.Trap (put st table) msg)

def Matches (table : ConcreteExternalImpl) (hf : Wasm.HostFn Host) : Prop :=
  ∀ st args, HostPair table (hf.invoke (put st natAddProvider) args) (hf.invoke (put st table) args)

theorem failure (table : ConcreteExternalImpl) (st : Wasm.Store Host) (err : HostFailure) :
    HostPair table (trap (clearFailure (put st natAddProvider)) err)
      (trap (clearFailure (put st table)) err) :=
  .trap { st with host := {st.host with failure? := some err} } _

theorem literalMatches (table : ConcreteExternalImpl) (n : Nat) :
    Matches table (naturalLiteralFn n) := by
  intro st args
  simp only [naturalLiteralFn, naturalLiteralStep]
  cases args with
  | cons v rest => exact failure table st _
  | nil =>
    simp only [show ∀ t, (clearFailure (put st t)).host.runtime = st.host.runtime from fun _ => rfl]
    cases result : allocateNatural st.host.runtime.heap n with
    | error err => exact failure table st _
    | ok pair =>
      obtain ⟨heap, word⟩ := pair
      exact .ret _ (replaceHeap st heap)

theorem addMatches (agrees : Compatible table) :
    Matches table (externalFn natAddExternalOperation .tobject) := by
  intro st args
  simp only [externalFn, externalStep]
  cases decoded : decodePhysicalLanes 0 natAddExternalOperation.signature.params.toList args with
  | error err => exact failure table st _
  | ok lanes =>
    let req := concreteExternalRequest natAddExternalOperation .tobject lanes.toArray
    have eq : table.invoke req st.host.runtime = natAddProvider.invoke req st.host.runtime := by
      unfold Fir.Wasm.Concrete.ConcreteExternalImpl.invoke
      rw [agrees lanes.toArray st.host.runtime]
    simp only [show ∀ t, (put st t).host.externals = t from fun _ => rfl,
      show ∀ t, (put st t).host.runtime = st.host.runtime from fun _ => rfl]
    rw [eq]
    cases result : natAddProvider.invoke req st.host.runtime with
    | error err => exact failure table st _
    | ok pair =>
      obtain ⟨runtime, value⟩ := pair
      dsimp only
      split
      · exact .ret _ (replaceRuntime st runtime)
      · exact failure table st _

end Table

end FirBlueprint.Targets.NatFragment
