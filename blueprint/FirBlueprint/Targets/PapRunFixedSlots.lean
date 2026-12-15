import FirBlueprint.Targets.PapPhysicalHost
import FirBlueprint.Targets.PapCheckRelocation

/-! Fixed-slot concrete host execution laws for the four retained `project`
closure-dispatch runtime imports (`projPartial`, `projMatch0`, `projMatch1`,
`projField`) in `filteredPhysical q b`. Each law takes an independent starting
store, result store, argument, and return value so arbitrary intervening count
updates do not affect applicability. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Unary single-result runtime host-import `Wasm.run` law for
`filteredPhysical q b` with an arbitrary operand-stack suffix `tail` and
arbitrary `fuel`. -/
private theorem filteredPhysical_run_unary_value_host_tail
    (q : Invocation) (b : Wasm.Program)
    {hosts : ResolvedHosts} {op : RuntimeOp} {idx : Nat} {fn : Wasm.HostFn Host}
    {st next : Wasm.Store Host} {arg res : Wasm.Value}
    (tail : List Wasm.Value)
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime op) = some idx)
    (hHost : FirTalos.Concrete.hostFn? op = some fn)
    (hInvoke : fn.invoke st [arg] = .Return [res] next)
    (hParams : op.signature.params.size = 1)
    (hResults : op.signature.results.size = 1) :
    ∀ fuel,
      Wasm.run fuel (filteredPhysical q b) idx st (arg :: tail) hosts.env =
        .Success (res :: tail) next :=
  fun fuel =>
    run_unary_runtime_host_tail fuel tail rfl hResolve hCall hHost hInvoke hParams hResults

private theorem pairModule_callIndex_of_fixed
    (q : Invocation) {op : RuntimeOp} {idx : Nat}
    (hMem : op ∈ [partialOp `project, .closureMatches `project 2 0,
      .closureMatches `project 2 1, fieldOp `project])
    (hOrig : FirTalos.callIndex? q.symbolicModule (.runtime op) = some idx) :
    FirTalos.callIndex? (pairModule q) (.runtime op) = some idx :=
  (retained_callIndex q ((mem_pairModule_runtimeOperations_iff q op).mpr (.inl hMem))).trans hOrig

private theorem hostFn?_partialOp_project :
    FirTalos.Concrete.hostFn? (partialOp `project) =
      some (partialApplyFn `project 2 1 #[.tobject] .tobject) := by
  simp only [FirTalos.Concrete.hostFn?, partialOp]
  have hAll : (#[AbiKind.tobject].all fun _ => true) = true := by simp
  change (if (#[AbiKind.tobject].all fun _ => true) && true then
    some (partialApplyFn `project 2 1 #[.tobject] .tobject) else none) = _
  simp only [hAll, Bool.and_self, ↓reduceIte]

/-- Calling the retained `partialApply` slot `i.projPartial` in
`filteredPhysical q b` with any operand-stack suffix `tail` and any `fuel`
executes `partialApplyStep `project 2 1 #[.tobject] .tobject`. -/
theorem filteredPhysical_run_projPartial_tail
    (q : Invocation) (i : ScheduleIndices q) (b : Wasm.Program)
    {hosts : ResolvedHosts} {st next : Wasm.Store Host} {arg res : Wasm.Value}
    (tail : List Wasm.Value)
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    (hStep : partialApplyStep `project 2 1 #[.tobject] .tobject st [arg] = .Return [res] next) :
    ∀ fuel,
      Wasm.run fuel (filteredPhysical q b) i.projPartial st (arg :: tail) hosts.env =
        .Success (res :: tail) next :=
  filteredPhysical_run_unary_value_host_tail q b tail
    hResolve
    (pairModule_callIndex_of_fixed q (by simp) i.hProjPartial)
    hostFn?_partialOp_project hStep rfl rfl

/-- Calling the retained zero-capture matcher slot `i.projMatch0` in
`filteredPhysical q b` with any operand-stack suffix `tail` and any `fuel`
executes `closureMatchesStep `project 2 0`. -/
theorem filteredPhysical_run_projMatch0_tail
    (q : Invocation) (i : ScheduleIndices q) (b : Wasm.Program)
    {hosts : ResolvedHosts} {st next : Wasm.Store Host} {arg res : Wasm.Value}
    (tail : List Wasm.Value)
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    (hStep : closureMatchesStep `project 2 0 st [arg] = .Return [res] next) :
    ∀ fuel,
      Wasm.run fuel (filteredPhysical q b) i.projMatch0 st (arg :: tail) hosts.env =
        .Success (res :: tail) next :=
  filteredPhysical_run_unary_value_host_tail q b tail hResolve
    (pairModule_callIndex_of_fixed q (by simp) i.hProjMatch0)
    rfl hStep rfl rfl

/-- Calling the retained one-capture matcher slot `i.projMatch1` in
`filteredPhysical q b` with any operand-stack suffix `tail` and any `fuel`
executes `closureMatchesStep `project 2 1`. -/
theorem filteredPhysical_run_projMatch1_tail
    (q : Invocation) (i : ScheduleIndices q) (b : Wasm.Program)
    {hosts : ResolvedHosts} {st next : Wasm.Store Host} {arg res : Wasm.Value}
    (tail : List Wasm.Value)
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    (hStep : closureMatchesStep `project 2 1 st [arg] = .Return [res] next) :
    ∀ fuel,
      Wasm.run fuel (filteredPhysical q b) i.projMatch1 st (arg :: tail) hosts.env =
        .Success (res :: tail) next :=
  filteredPhysical_run_unary_value_host_tail q b tail hResolve
    (pairModule_callIndex_of_fixed q (by simp) i.hProjMatch1)
    rfl hStep rfl rfl

/-- Calling the retained closure-field projection slot `i.projField` in
`filteredPhysical q b` with any operand-stack suffix `tail` and any `fuel`
executes `closureProjStep `project 2 1 0 .tobject`. -/
theorem filteredPhysical_run_projField_tail
    (q : Invocation) (i : ScheduleIndices q) (b : Wasm.Program)
    {hosts : ResolvedHosts} {st next : Wasm.Store Host} {arg res : Wasm.Value}
    (tail : List Wasm.Value)
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    (hStep : closureProjStep `project 2 1 0 .tobject st [arg] = .Return [res] next) :
    ∀ fuel,
      Wasm.run fuel (filteredPhysical q b) i.projField st (arg :: tail) hosts.env =
        .Success (res :: tail) next :=
  filteredPhysical_run_unary_value_host_tail q b tail hResolve
    (pairModule_callIndex_of_fixed q (by simp) i.hProjField)
    rfl hStep rfl rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
