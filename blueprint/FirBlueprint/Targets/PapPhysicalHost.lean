import FirBlueprint.Targets.PapPhysicalLayout

/-! Unary runtime calls with arbitrary return arity in the adapted module. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Generic unary runtime host-import `Wasm.run` law for any physical module `m`
whose import table is `sym.imports.toList.map FirTalos.importDecl`, with an
arbitrary operand-stack suffix `tail`, arbitrary `fuel`, and arbitrary return
arity matching `op.signature.results.size`. -/
theorem run_unary_runtime_host_tail
    {sym : Fir.Wasm.Module} {m : Wasm.Module} {hosts : ResolvedHosts}
    {op : RuntimeOp} {idx : Nat} {fn : Wasm.HostFn Host}
    {st next : Wasm.Store Host} {val : Wasm.Value} {results : List Wasm.Value}
    (fuel : Nat) (tail : List Wasm.Value)
    (hImports : m.imports = sym.imports.toList.map FirTalos.importDecl)
    (hResolve : FirTalos.Concrete.resolveHosts sym = .ok hosts)
    (hCall : FirTalos.callIndex? sym (.runtime op) = some idx)
    (hHost : FirTalos.Concrete.hostFn? op = some fn)
    (hInvoke : fn.invoke st [val] = .Return results next)
    (hParams : op.signature.params.size = 1)
    (hResults : op.signature.results.size = results.length) :
    Wasm.run fuel m idx st (val :: tail) hosts.env =
      .Success (results ++ tail) next := by
  obtain ⟨imp, hImpAt, hKey⟩ := runtimeImport_at_of_callIndex hCall
  obtain ⟨host, hHostAt, hHostFn, hSig⟩ :=
    resolveHosts_runtime_at hResolve hImpAt hKey
  have hFn : host.function = fn :=
    Option.some.inj (hHostFn.symm.trans hHost)
  have hEnv : hosts.env.funcs[idx]? = some fn := by
    simp only [ResolvedHosts.env, List.getElem?_map, hHostAt, Option.map_some, hFn]
  have hPhysImp : m.imports[idx]? = some (FirTalos.importDecl imp) := by
    simp only [hImports, List.getElem?_map, Array.getElem?_toList, hImpAt, Option.map_some]
  have hParamLen : (FirTalos.importDecl imp).params.length = 1 := by
    simp only [FirTalos.importDecl, List.length_map, Array.length_toList, hSig, hParams]
  have hResultLen : (FirTalos.importDecl imp).results.length = results.length := by
    simp only [FirTalos.importDecl, List.length_map, Array.length_toList, hSig, hResults]
  rw [Wasm.run]
  simp only [hPhysImp, hEnv, hParamLen, hResultLen,
    List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.reverse_singleton,
    hInvoke, List.take_length]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
