import FirBlueprint.Targets.PapPhysicalHost
import FirBlueprint.Targets.PapPhysicalLayout

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Combined count-update execution law in the filtered physical module
`filteredPhysical q b`: a successful increment or decrement host step executes at
its resolved symbolic import slot for arbitrary `fuel` and operand-stack suffix
`tail`. -/
theorem filtered_count_step
    (q : Invocation) (b : Wasm.Program)
    {hosts : ResolvedHosts} {step : Bool × Nat} {id : Nat}
    {st next : Wasm.Store Host} {addr : Wasm.Value}
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    (hCall : FirTalos.callIndex? (pairModule q)
      (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
    (hStep : (if step.1 then incrementStep step.2 true st [addr]
      else decrementStep step.2 true none st [addr]) = .Return [] next)
    (fuel : Nat) (tail : List Wasm.Value) :
    Wasm.run fuel (filteredPhysical q b) id st (addr :: tail) hosts.env =
      .Success tail next := by
  rcases step with ⟨inc, amt⟩
  cases inc with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hCall hStep
      exact run_unary_runtime_host_tail fuel tail (m := filteredPhysical q b)
        (fn := decrementFn amt true none) (results := [])
        rfl hResolve hCall rfl hStep rfl rfl
  | true =>
      simp only [↓reduceIte] at hCall hStep
      exact run_unary_runtime_host_tail fuel tail (m := filteredPhysical q b)
        (fn := incrementFn amt true) (results := [])
        rfl hResolve hCall rfl hStep rfl rfl


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
