import FirBlueprint.Targets.UnifiedClosureConsumption
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A matching saturated closure-dispatch candidate transitions directly to the
post-consumption store produced by `closureMatchesStep`: it records the typed
capture snapshot, frames non-heap store state and header capacities, and
preserves `ExecutionState` at the consumed source runtime with the same witness
and allocation reserve. -/
theorem saturated_hit_state
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    {provider : ConcreteExternalImpl} {runtime consumed : RuntimeState}
    {initial : Wasm.Store Host} {witness : RefinementWitness} {reserve : Nat}
    {site : SaturatedClosureCallSite context decl sourceEnv}
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {module : Wasm.Module} {spec : Wasm.HostSpec Host}
    {closureId : FVarId} {closureIndex : Nat} {address : Word32}
    (state : ExecutionState provider runtime initial witness reserve)
    (r : SaturatedClosureCallResolution context runtime site)
    (mapped : witness.locations.lookup? r.location = some address)
    (sharedCapacity : ∀ parentRuntime,
      setCell runtime r.location { r.cell with rc := r.cell.rc - 1 } = .ok parentRuntime →
        ClosureRetainCapacity parentRuntime r.captures.toList)
    (take :
      Fir.LeanIR.Impure.takeClosureApplication runtime r.location =
        .ok (consumed, r.function, r.arity, r.captures))
    (selected :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address)
    (selectedMatched : selected.matched = (1 : UInt32))
    (identity :
      (r.function == selected.function &&
        r.arity == selected.arity &&
        r.captures.size == selected.fixed) = true) :
    ∃ (application : ClosureApplication) (captureKinds : Array AbiKind),
      selected.nextStore.host.closureApplication? = some application ∧
      ClosureApplicationRel witness application address r.function r.arity
        captureKinds r.captures ∧
      ClosureMatchStoreFrame initial selected.nextStore ∧
      HeaderCapacityTransport initial.host.runtime.heap
        selected.nextStore.host.runtime.heap witness ∧
      ExecutionState provider consumed selected.nextStore witness reserve := by
  obtain ⟨next, application, captureKinds, invoked, snapshot, appRel, frame, transport, nextState⟩ :=
    closureMatch_preservesExecutionState state mapped r.cellFound r.cellLive r.cellObjectEq
      sharedCapacity take
  simp only [Bool.and_eq_true, beq_iff_eq] at identity
  obtain ⟨⟨fnEq, arityEq⟩, fixedEq⟩ := identity
  have op := selected.operation
  rw [← fnEq, ← arityEq, ← fixedEq, selectedMatched] at op
  have storeEq : selected.nextStore = next :=
    (Wasm.HostResult.Return.inj (op.symm.trans invoked)).2
  rw [storeEq]
  exact ⟨application, captureKinds, snapshot, appRel, frame, transport, nextState⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
