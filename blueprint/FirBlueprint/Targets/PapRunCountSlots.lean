import FirBlueprint.Targets.PapPhysicalHost

/-! Concrete host-call `Wasm.run` laws for scheduled reference-count increment
and decrement slots in `filteredPhysical q b`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem run_unary_void_slot_tail
    (q : Invocation) (b : Wasm.Program)
    {hosts : ResolvedHosts} {op : RuntimeOp} {idx : Nat} {fn : Wasm.HostFn Host}
    {st next : Wasm.Store Host} {word : Wasm.Value}
    (tail : List Wasm.Value)
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime op) = some idx)
    (hHost : FirTalos.Concrete.hostFn? op = some fn)
    (hInvoke : fn.invoke st [word] = .Return [] next)
    (hParams : op.signature.params.size = 1)
    (hResults : op.signature.results.size = 0) :
    ∀ fuel,
      Wasm.run fuel (filteredPhysical q b) idx st (word :: tail) hosts.env =
        .Success tail next := fun fuel =>
  run_unary_runtime_host_tail fuel tail (m := filteredPhysical q b) (results := [])
    rfl hResolve hCall hHost hInvoke hParams hResults

/-- A successful `incrementStep amt true st [word] = .Return [] next` executes at
its resolved import slot in `filteredPhysical q b` for every fuel and arbitrary
operand-stack suffix `tail`. -/
theorem filteredPhysical_run_inc_slot_tail
    (q : Invocation) (b : Wasm.Program)
    {hosts : ResolvedHosts} {amt idx : Nat}
    {st next : Wasm.Store Host} {word : Wasm.Value}
    (tail : List Wasm.Value)
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime (.inc amt true)) = some idx)
    (hStep : incrementStep amt true st [word] = .Return [] next) :
    ∀ fuel,
      Wasm.run fuel (filteredPhysical q b) idx st (word :: tail) hosts.env =
        .Success tail next :=
  run_unary_void_slot_tail q b tail hResolve hCall
    (fn := incrementFn amt true) rfl hStep rfl rfl

/-- A successful `decrementStep amt true none st [word] = .Return [] next`
executes at its resolved import slot in `filteredPhysical q b` for every fuel
and arbitrary operand-stack suffix `tail`. -/
theorem filteredPhysical_run_dec_slot_tail
    (q : Invocation) (b : Wasm.Program)
    {hosts : ResolvedHosts} {amt idx : Nat}
    {st next : Wasm.Store Host} {word : Wasm.Value}
    (tail : List Wasm.Value)
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime (.dec amt true none)) = some idx)
    (hStep : decrementStep amt true none st [word] = .Return [] next) :
    ∀ fuel,
      Wasm.run fuel (filteredPhysical q b) idx st (word :: tail) hosts.env =
        .Success tail next :=
  run_unary_void_slot_tail q b tail hResolve hCall
    (fn := decrementFn amt true none) rfl hStep rfl rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
