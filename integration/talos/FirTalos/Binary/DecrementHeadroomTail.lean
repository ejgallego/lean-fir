module

public import FirTalos.Binary.RuntimeHeadroomTail
public import FirTalos.Binary.RuntimeDecrementBridge

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.TailCall
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedSteps FirTalos.DecrementPass
open FirTalos.Binary.Endless FirTalos.Binary.BinaryModel
open FirTalos.TailCallRefinement

/-- A cursor bound for every reachable state of a regular entry on the
pre-elimination adapted module transfers through direct self-tail-call
elimination to its post-elimination row. -/
theorem tailCall_bounded_strict
    {m : Fir.Wasm.Module} {spell : Name → String} {pre post : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {tgt : TargetOracle}
    {fnIdx : Nat} {f : Fir.Wasm.Function} {fPre fPost : Wasm.Function}
    {store : Wasm.Store Host} {init : TargetInit}
    (adapted : FirTalos.adapt m spell = .ok pre)
    (adapted' : FirTalos.adapt
      { m with functions := m.functions.map fun fn =>
        (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 }
      spell = .ok post)
    (resolved : resolveHostsIn (.lists CallGuard.strict) m = .ok hosts)
    (hFnAt : m.functions[fnIdx]? = some f)
    (hPreAt : pre.wasmModule.funcs[fnIdx]? = some fPre)
    (hPostAt : post.wasmModule.funcs[fnIdx]? = some fPost)
    (hArgsLen : init.args.size = f.params.size)
    (preBound : ∀ i, Bounded (atTime
      (returnMachine cache (hostedServices.trap tgt) pre.wasmModule hosts.env)
      (entryFrame store fPre init) i)) :
    ∀ i, Bounded (atTime
      (returnMachine cache (hostedServices.trap tgt) post.wasmModule hosts.env)
      (entryFrame store fPost init) i) := by
  have hValid := DecrementPass.valid_of_adapt adapted
  obtain ⟨res, hElim, hModuleEq, _⟩ :=
    FirTalos.Binary.RuntimeDecrementBridge.eliminateDirectSelfCalls_of_valid hValid
  have adaptedRes : FirTalos.adapt res.module spell = .ok post := by
    rw [hModuleEq]
    exact adapted'
  have hPreLayout : AdaptedLayout m spell pre := layout_of_adapt adapted
  have hPostLayout : AdaptedLayout res.module spell post := layout_of_adapt adaptedRes
  have hPreImports : pre.wasmModule.imports = m.imports.toList.map importDecl := by
    obtain ⟨_, _, hLayout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
    rw [hLayout]
  have hHostArity : HostAritySound pre.wasmModule hosts.env :=
    resolvedHosts_aritySound_of_imports hPreImports resolved
  have hArgListLen :
      (init.args.toList.map fun c => physicalOfLane c.toLaneValue).length = f.params.size := by
    simp [hArgsLen]
  exact tail_bounded (hElim := hElim) (hPre := hPreLayout) (hPost := hPostLayout)
    hFnAt hPreAt hPostAt hosts.env hHostArity cache tgt store init hArgListLen preBound

end FirTalos.Linking.Headroom
