import FirBlueprint.Targets.PapTargetPair
import FirTalos.ConcreteResolver
import FirTalos.ConcreteRuntimeAlignment

/-! Static host-environment alignment for resolved concrete runtime imports.

Without assuming `ConcreteSupportedFunction` or adaptation, any successful
`resolveHosts sm = .ok hosts` guarantees that every runtime call slot
`callIndex? sm (.runtime op) = some idx` resolves in `hosts.env.funcs` to the
exact concrete host function selected by `hostFn? op` (and in `hosts.spec` to
`resolvedContract? op`). -/

open Fir.Wasm FirTalos.Concrete FirTalos.Correctness
open FirTalos (callIndex?)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- For any symbolic module whose concrete hosts resolve successfully, every
runtime call index in `sm` selects in `hosts.env.funcs` the exact host function
returned by `hostFn? op`, agrees with `resolvedContract? op` in `hosts.spec`,
and lies within `hosts.env.funcs.length`. -/
theorem resolveHosts_runtime_at_callIndex
    {sm : Fir.Wasm.Module} {hosts : ResolvedHosts}
    (hres : resolveHosts sm = .ok hosts)
    {op : RuntimeOp} {idx : Nat}
    (hcall : callIndex? sm (.runtime op) = some idx) :
    ∃ fn,
      hostFn? op = some fn ∧
      hosts.env.funcs[idx]? = some fn ∧
      hosts.spec.contracts[idx]? = resolvedContract? op ∧
      idx < hosts.env.funcs.length := by
  obtain ⟨imp, found, runtime⟩ := runtimeImport_at_of_callIndex hcall
  obtain ⟨host, hostFound, hostSelected, _sig⟩ :=
    resolveHosts_runtime_at hres found runtime
  have hEnv : hosts.env.funcs[idx]? = some host.function := by
    simp only [ResolvedHosts.env, List.getElem?_map, hostFound, Option.map_some]
  refine ⟨host.function, hostSelected, hEnv, ?_, (List.getElem?_eq_some_iff.mp hEnv).1⟩
  simp only [ResolvedHosts.spec, List.getElem?_map, hostFound,
    resolvedContract?, hostSelected, Option.map_some, Option.some.injEq]
  rfl

/-- Equation form of `resolveHosts_runtime_at_callIndex`: at any runtime call
slot `idx`, the resolved host-environment lookup `hosts.env.funcs[idx]?` equals
`hostFn? op`. -/
theorem resolveHosts_env_funcs_at_callIndex
    {sm : Fir.Wasm.Module} {hosts : ResolvedHosts}
    (hres : resolveHosts sm = .ok hosts)
    {op : RuntimeOp} {idx : Nat}
    (hcall : callIndex? sm (.runtime op) = some idx) :
    hosts.env.funcs[idx]? = hostFn? op := by
  obtain ⟨fn, hfn, henv, _, _⟩ := resolveHosts_runtime_at_callIndex hres hcall
  rw [henv, hfn]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
