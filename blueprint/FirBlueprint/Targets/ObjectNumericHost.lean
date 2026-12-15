import FirBlueprint.Targets.ObjectPhysicalErasure

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

private theorem symbolic_import_at {i : Nat} {op : RuntimeOp}
    (hOp : s.operations[i]? = some op) :
    s.symbolic.imports[i]? = some (runtimeImport i op) := by
  simp only [symbolic, Array.getElem?_mapIdx, hOp, Option.map_some]

/-- Generic unary host-import `Wasm.run` law for `s.physical s.symbolic` with an
arbitrary caller operand-stack suffix `tail` and arbitrary fuel `fuel`. -/
theorem run_unary_host_tail {hosts : ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts s.symbolic = .ok hosts)
    {i : Nat} {op : RuntimeOp} {fn : Wasm.HostFn Host}
    {st next : Wasm.Store Host} {v r : Wasm.Value}
    (fuel : Nat) (tail : List Wasm.Value)
    (hOp : s.operations[i]? = some op)
    (hHost : hostFn? op = some fn)
    (hParams : op.signature.params.size = 1)
    (hResults : op.signature.results.size = 1)
    (hInvoke : fn.invoke st [v] = .Return [r] next) :
    Wasm.run fuel (s.physical s.symbolic) i st (v :: tail) hosts.env =
      .Success (r :: tail) next := by
  have hImpAt : s.symbolic.imports[i]? = some (runtimeImport i op) :=
    s.symbolic_import_at hOp
  have hKey : (runtimeImport i op).key = .runtime op := rfl
  obtain ⟨host, hHostAt, hHostFn, hSig⟩ :=
    resolveHosts_runtime_at resolved hImpAt hKey
  have hFn : host.function = fn :=
    Option.some.inj (hHostFn.symm.trans hHost)
  have hEnv : hosts.env.funcs[i]? = some fn := by
    simp only [ResolvedHosts.env, List.getElem?_map, hHostAt, Option.map_some, hFn]
  have hPhysImp :
      (s.physical s.symbolic).imports[i]? =
        some (FirTalos.importDecl (runtimeImport i op)) := by
    simp only [physical, List.getElem?_map, Array.getElem?_toList, hImpAt, Option.map_some]
  have hParamLen : (FirTalos.importDecl (runtimeImport i op)).params.length = 1 := by
    simp only [FirTalos.importDecl, List.length_map, Array.length_toList, hSig, hParams]
  have hResultLen : (FirTalos.importDecl (runtimeImport i op)).results.length = 1 := by
    simp only [FirTalos.importDecl, List.length_map, Array.length_toList, hSig, hResults]
  rw [Wasm.run]
  simp only [hPhysImp, hEnv, hParamLen, hResultLen,
    List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.reverse_singleton,
    hInvoke, List.singleton_append]

/-- Direct empty-suffix specialization of `run_unary_host_tail`: running a
resolved unary runtime host import of `s.physical s.symbolic` on `[v]` succeeds
with `[r]` and store `next` for all `fuel`. -/
theorem run_unary_host {hosts : ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts s.symbolic = .ok hosts)
    {i : Nat} {op : RuntimeOp} {fn : Wasm.HostFn Host}
    {st next : Wasm.Store Host} {v r : Wasm.Value}
    (fuel : Nat)
    (hOp : s.operations[i]? = some op)
    (hHost : hostFn? op = some fn)
    (hParams : op.signature.params.size = 1)
    (hResults : op.signature.results.size = 1)
    (hInvoke : fn.invoke st [v] = .Return [r] next) :
    Wasm.run fuel (s.physical s.symbolic) i st [v] hosts.env =
      .Success [r] next :=
  s.run_unary_host_tail resolved fuel [] hOp hHost hParams hResults hInvoke

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
