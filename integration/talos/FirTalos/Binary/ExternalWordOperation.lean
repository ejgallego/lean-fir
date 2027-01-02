module

public import FirTalos.Binary.ExternalWordPhysical
public import FirTalos.Binary.ExternalWordFault

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.LinkerFixedWidth
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.ExternalOracleBridge FirTalos.Linking FirTalos.Binary.HelperStays

theorem guarded_fixedWidth_operation
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    {mod : Spec.Module} {decl : Name} {l : Nat} {helper : Fir.Wasm.Function}
    (hPure : PureFixedWidthExt decl)
    (hf : emittedHelper decl = some helper)
    (hPriv : (mod.metaOf decl).publicIO = false)
    (hImp : FixedWidthImportMatches art.source decl helper) :
    ScalarHelperOperation art hosted (guardedTarget (boundedArgs narrowLimit) (scalarExternalTarget mod)) decl l helper := by
  intro rows decoded hosts d same resolved imp srcImp orig impAt key i actual adapted
    sameFn adapt func g heap R ends store V view full z
  have hSrcMem : srcImp ∈ art.source.imports := same ▸ Array.mem_of_getElem? orig
  obtain ⟨hParams, hResults, hNotPanicOf⟩ := hImp srcImp hSrcMem key
  obtain ⟨types, rKind?, host, hExtTypes, hResEq, _, hHostAt, hHostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at resolved orig key
  have hResSize : helper.results.size = 1 := emittedHelper_results_size hPure hf
  cases rKind? with
  | none =>
    rw [hResults] at hResEq
    have hSz := congrArg Array.size hResEq
    simp [hResSize] at hSz
  | some rKind =>
    have hNP : types.isPanicCore = false := hNotPanicOf types hExtTypes
    have hEnvAt : hosts.env.funcs[l]? = some (externalFn {
        name := decl
        paramTypes := types.params
        resultType := types.result
        signature := srcImp.signature
        isPanicCore := types.isPanicCore } rKind) := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hHostAt, hHostFn]
    have hImpDecl : imp = FirTalos.importDecl srcImp := by
      have hRowsImp := (Linker.rows hosted.adaptedFromSource).imports
      rw [hRowsImp, List.getElem?_map, Array.getElem?_toList, orig] at impAt
      exact (Option.some.inj impAt).symm
    have hImpResLen : imp.results.length = 1 := by
      rw [hImpDecl]
      simp [FirTalos.importDecl, hResults, hResSize]
    obtain ⟨run, hTab⟩ := Option.isSome_iff_exists.mp (pureFixedWidthExt_leafTable_isSome hPure)
    exact operation_fixedWidth
      (op := { name := decl, paramTypes := types.params, resultType := types.result,
               signature := srcImp.signature, isPanicCore := types.isPanicCore })
      (kind := rKind) hPure hNP hf sameFn hTab hParams
      (fun {_ _ q _} hName hNP' hHeap hWorld rel =>
        store.response rel hHeap hWorld
          (guarded_observe_none (boundedArgs narrowLimit) (tgt := scalarExternalTarget mod)
            (hostedServices_pureFixedWidth_observe_none mod (fun _ _ _ _ => .refuse "no public host") (by
            change PureFixedWidthExt q.name
            rw [hName]
            exact hPure) hNP' (by
            change (mod.metaOf q.name).publicIO = false
            rw [hName]
            exact hPriv))))
      (fun rel =>
        store.pinned rel ▸ hostedServices_guarded_pureFixedWidth_pureFollows mod (boundedArgs narrowLimit) hPure hPriv hTab)
      (fun rel ran => guarded_external_return_canonical mod rel (store.pinned rel) hNP ran)
      (hostedServices_guarded_pureFixedWidth_readFault_of_scalarStore mod (boundedArgs narrowLimit) store hPure hNP hPriv)
      (by simp [FirTalos.Binary.CompiledTransport.translated, d.closed])
      (FirTalos.ExecSteps.functions_fit d.translated)
      adapt func impAt hImpResLen hEnvAt

end FirTalos.Binary.LinkerFixedWidth
