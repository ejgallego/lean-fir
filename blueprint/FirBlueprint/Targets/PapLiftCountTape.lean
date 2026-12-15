import FirBlueprint.Targets.PapPhysicalCapture
import FirBlueprint.Targets.PapRunFrame
import FirBlueprint.Targets.PapCheckRelocation

/-! Lifting `CountRuns` for a filtered count tape along an arbitrary
closure-dispatch and function-id table update. -/

set_option autoImplicit false

open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem countRuns_filteredPhysical_lift_redispatch_aux
    (q : Invocation) (b : Wasm.Program) {hosts : ResolvedHosts}
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {addr : Wasm.Value} {f : Nat} {d : ClosureDispatchTable} {funcs : List Nat}
    (hLift : ∀ (st next : Wasm.Store Host) (step : Bool × Nat) (id : Nat),
      FirTalos.callIndex? (pairModule q)
        (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id →
      (if step.1 then incrementStep step.2 true st [addr]
       else decrementStep step.2 true none st [addr]) = .Return [] next →
      Wasm.run f m id { st with functionIds := funcs, host := { st.host with closureDispatch := d } } [addr] env =
        .Success [] { next with functionIds := funcs, host := { next.host with closureDispatch := d } })
    {steps : List (Bool × Nat)} {ids : List Nat}
    {start last : Wasm.Store Host}
    (hRetained : List.Forall₂
      (fun step id => FirTalos.callIndex? (pairModule q)
        (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
      steps ids)
    (hRuns : CountRuns (filteredPhysical q b) hosts.env addr f ids start last) :
    CountRuns m env addr f ids
      { start with functionIds := funcs, host := { start.host with closureDispatch := d } }
      { last with functionIds := funcs, host := { last.host with closureDispatch := d } } := by
  induction hRuns generalizing steps with
  | nil s =>
      exact .nil { s with functionIds := funcs, host := { s.host with closureDispatch := d } }
  | cons hStep _ ih =>
      cases hRetained with
      | cons hPairCall hRetainedRest =>
          have hConcrete := filteredPhysical_count_run_inv q b hResolve hPairCall hStep
          exact .cons (hLift _ _ _ _ hPairCall hConcrete) (ih hRetainedRest)

/-- Lift a `CountRuns` derivation for the filtered count tape `i.counts` in
`filteredPhysical q b` to an arbitrary target module `m` and host environment
`env` along an arbitrary closure-dispatch table `d`, given single-step lifting
from concrete `incrementStep`/`decrementStep` transitions. -/
theorem countRuns_filteredPhysical_lift_redispatch
    (q : Invocation) (i : ScheduleIndices q) (b : Wasm.Program)
    {hosts : ResolvedHosts}
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {addr : Wasm.Value} {f : Nat} {start last : Wasm.Store Host}
    {d : ClosureDispatchTable} {funcs : List Nat}
    (hRuns : CountRuns (filteredPhysical q b) hosts.env addr f i.counts start last)
    (hLift : ∀ (st next : Wasm.Store Host) (step : Bool × Nat) (id : Nat),
      FirTalos.callIndex? (pairModule q)
        (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id →
      (if step.1 then incrementStep step.2 true st [addr]
       else decrementStep step.2 true none st [addr]) = .Return [] next →
      Wasm.run f m id { st with functionIds := funcs, host := { st.host with closureDispatch := d } } [addr] env =
        .Success [] { next with functionIds := funcs, host := { next.host with closureDispatch := d } }) :
    CountRuns m env addr f i.counts
      { start with functionIds := funcs, host := { start.host with closureDispatch := d } }
      { last with functionIds := funcs, host := { last.host with closureDispatch := d } } :=
  countRuns_filteredPhysical_lift_redispatch_aux q b hResolve hLift
    (retained_counts q i) hRuns

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
