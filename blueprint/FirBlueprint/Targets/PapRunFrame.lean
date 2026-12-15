import FirBlueprint.Targets.PapPhysicalCapture
import FirBlueprint.Targets.PapCheckRelocation
import FirBlueprint.Targets.PapCheckHosts
import FirBlueprint.Targets.PairCountGlobals

/-! One-step `Wasm.run` inversion for scheduled reference-count calls in
`filteredPhysical q b` and whole-sequence frame preservation across `CountRuns`. -/

set_option autoImplicit false

open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem countStep_return_eq_replaceHeap
    {isInc : Bool} {n : Nat} {s s' : Wasm.Store Host}
    {addr : Wasm.Value} {results : List Wasm.Value}
    (hCall :
      (if isInc then incrementStep n true s [addr]
       else decrementStep n true none s [addr]) = .Return results s') :
    results = [] ∧ ∃ heap : MemoryState, s' = replaceHeap s heap := by
  cases isInc with
  | true =>
      simp only [↓reduceIte] at hCall
      unfold incrementStep at hCall
      cases addr with
      | i32 bits =>
          dsimp only at hCall
          cases hInc : incrementReference (clearFailure s).host.runtime.heap
              (Word32.ofUInt32 bits) n true with
          | error err =>
              simp only [hInc, trap, reduceCtorEq] at hCall
          | ok heap =>
              simp only [hInc, Wasm.HostResult.Return.injEq] at hCall
              rcases hCall with ⟨hRes, hStore⟩
              exact ⟨hRes.symm, heap, hStore.symm⟩
      | _ =>
          simp only [trap, reduceCtorEq] at hCall
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hCall
      unfold decrementStep at hCall
      cases addr with
      | i32 bits =>
          dsimp only at hCall
          cases hDec : decrementReference (clearFailure s).host.runtime.heap
              (Word32.ofUInt32 bits) n true (clearFailure s).host.closureDescriptors with
          | error err =>
              simp only [hDec, trap, reduceCtorEq] at hCall
          | ok heap =>
              simp only [hDec, Wasm.HostResult.Return.injEq] at hCall
              rcases hCall with ⟨hRes, hStore⟩
              exact ⟨hRes.symm, heap, hStore.symm⟩
      | _ =>
          simp only [trap, reduceCtorEq] at hCall

/-- One-step `Wasm.run` inversion for a scheduled reference-count call in
`filteredPhysical q b`: a successful void-returning `Wasm.run` at a count-step
import slot recovers the exact concrete `incrementStep` or `decrementStep`
return transition. -/
theorem filteredPhysical_count_run_inv
    (q : Invocation) (b : Wasm.Program) {hosts : ResolvedHosts}
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    {step : Bool × Nat} {id f : Nat} {addr : Wasm.Value}
    {s s' : Wasm.Store Host}
    (hCall : FirTalos.callIndex? (pairModule q)
      (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
    (hRun : Wasm.run f (filteredPhysical q b) id s [addr] hosts.env = .Success [] s') :
    (if step.1 then incrementStep step.2 true s [addr]
     else decrementStep step.2 true none s [addr]) = .Return [] s' := by
  rcases step with ⟨isInc, n⟩
  obtain ⟨imp, hImpAt, hKey⟩ := runtimeImport_at_of_callIndex hCall
  obtain ⟨host, hHostAt, hHostFn, hSig⟩ :=
    resolveHosts_runtime_at hResolve hImpAt hKey
  let fn : Wasm.HostFn Host :=
    if isInc then incrementFn n true else decrementFn n true none
  have hSelected :
      hostFn? (if isInc then .inc n true else .dec n true none) = some fn := by
    cases isInc <;> rfl
  have hFnEq : host.function = fn :=
    Option.some.inj (hHostFn.symm.trans hSelected)
  have hEnv : hosts.env.funcs[id]? = some fn := by
    simp only [ResolvedHosts.env, List.getElem?_map, hHostAt, Option.map_some, hFnEq]
  have hPhysImp :
      (filteredPhysical q b).imports[id]? = some (FirTalos.importDecl imp) := by
    simp only [filteredPhysical, List.getElem?_map, Array.getElem?_toList,
      hImpAt, Option.map_some]
  have hParamLen : (FirTalos.importDecl imp).params.length = 1 := by
    simp only [FirTalos.importDecl, List.length_map, Array.length_toList, hSig]
    cases isInc <;> rfl
  have hResultLen : (FirTalos.importDecl imp).results.length = 0 := by
    simp only [FirTalos.importDecl, List.length_map, Array.length_toList, hSig]
    cases isInc <;> rfl
  rw [Wasm.run] at hRun
  simp only [hPhysImp, hEnv, hParamLen, hResultLen,
    List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.reverse_singleton] at hRun
  cases hInvoke : fn.invoke s [addr] with
  | Return results next =>
      simp only [hInvoke, List.nil_append] at hRun
      cases hRun
      have hStep :
          (if isInc then incrementStep n true s [addr]
           else decrementStep n true none s [addr]) = .Return results s' := by
        cases isInc with
        | true => simpa [fn, incrementFn] using hInvoke
        | false => simpa [fn, decrementFn] using hInvoke
      obtain ⟨hResNil, _⟩ := countStep_return_eq_replaceHeap hStep
      simpa [hResNil] using hStep
  | _ =>
      simp only [hInvoke, reduceCtorEq] at hRun

/-- Host-function form of `filteredPhysical_count_run_inv`: recovers the
resolved concrete host function `fn` at `hosts.env.funcs[id]?` matching
`hostFn?` and its exact successful invocation `fn.invoke s [addr] = .Return [] s'`. -/
theorem filteredPhysical_count_run_host_inv
    (q : Invocation) (b : Wasm.Program) {hosts : ResolvedHosts}
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    {step : Bool × Nat} {id f : Nat} {addr : Wasm.Value}
    {s s' : Wasm.Store Host}
    (hCall : FirTalos.callIndex? (pairModule q)
      (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
    (hRun : Wasm.run f (filteredPhysical q b) id s [addr] hosts.env = .Success [] s') :
    ∃ fn,
      hostFn? (if step.1 then .inc step.2 true else .dec step.2 true none) = some fn ∧
      hosts.env.funcs[id]? = some fn ∧
      fn.invoke s [addr] = .Return [] s' := by
  have hStep := filteredPhysical_count_run_inv q b hResolve hCall hRun
  obtain ⟨fn, hHostFn, hEnv, _, _⟩ :=
    resolveHosts_runtime_at_callIndex hResolve hCall
  refine ⟨fn, hHostFn, hEnv, ?_⟩
  rcases step with ⟨isInc, n⟩
  cases isInc with
  | true =>
      have hEq : incrementFn n true = fn := Option.some.inj hHostFn
      subst fn
      simpa [incrementFn] using hStep
  | false =>
      have hEq : decrementFn n true none = fn := Option.some.inj hHostFn
      subst fn
      simpa [decrementFn] using hStep

/-- One-step frame preservation across a single successful scheduled
reference-count call in `filteredPhysical q b`. -/
theorem filteredPhysical_count_run_preserves_frame
    (q : Invocation) (b : Wasm.Program) {hosts : ResolvedHosts}
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    {step : Bool × Nat} {id f : Nat} {addr : Wasm.Value}
    {s s' : Wasm.Store Host}
    (hCall : FirTalos.callIndex? (pairModule q)
      (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
    (hRun : Wasm.run f (filteredPhysical q b) id s [addr] hosts.env = .Success [] s') :
    s'.host.runtime.globals = s.host.runtime.globals ∧
    s'.globals = s.globals ∧
    s'.host.externals = s.host.externals ∧
    s'.host.runtime.heap.heapCursor = s.host.runtime.heap.heapCursor ∧
    s'.host.closureDispatch = s.host.closureDispatch ∧
    s'.host.closureDescriptors = s.host.closureDescriptors ∧
    s'.host.closureApplication? = s.host.closureApplication? := by
  obtain ⟨fn, hHostFn, _, hInvoke⟩ :=
    filteredPhysical_count_run_host_inv q b hResolve hCall hRun
  obtain ⟨hHostGlobals, hWasmGlobals, hExternals, hCursor⟩ :=
    countRuntimeHost_preserves_globals_externals_cursor hHostFn hInvoke
  have hStep := filteredPhysical_count_run_inv q b hResolve hCall hRun
  obtain ⟨_, heap, hStoreEq⟩ := countStep_return_eq_replaceHeap hStep
  subst s'
  exact ⟨hHostGlobals, hWasmGlobals, hExternals, hCursor, rfl, rfl, rfl⟩

/-- Whole-sequence frame preservation across an arbitrary successful `CountRuns`
execution of paired scheduled reference-count imports in `filteredPhysical q b`. -/
theorem countRuns_filteredPhysical_preserves_frame
    (q : Invocation) (b : Wasm.Program) {hosts : ResolvedHosts}
    (hResolve : FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts)
    {steps : List (Bool × Nat)} {ids : List Nat}
    {addr : Wasm.Value} {f : Nat} {start last : Wasm.Store Host}
    (hPaired : List.Forall₂
      (fun step id => FirTalos.callIndex? (pairModule q)
        (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
      steps ids)
    (hRuns : CountRuns (filteredPhysical q b) hosts.env addr f ids start last) :
    last.host.runtime.globals = start.host.runtime.globals ∧
    last.globals = start.globals ∧
    last.host.externals = start.host.externals ∧
    last.host.runtime.heap.heapCursor = start.host.runtime.heap.heapCursor ∧
    last.host.closureDispatch = start.host.closureDispatch ∧
    last.host.closureDescriptors = start.host.closureDescriptors ∧
    last.host.closureApplication? = start.host.closureApplication? := by
  induction hRuns generalizing steps with
  | nil s =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons hStep _ ih =>
      cases hPaired with
      | cons hCall hPairedRest =>
          obtain ⟨hHG1, hWG1, hExt1, hCur1, hDisp1, hDesc1, hApp1⟩ :=
            filteredPhysical_count_run_preserves_frame q b hResolve hCall hStep
          obtain ⟨hHG2, hWG2, hExt2, hCur2, hDisp2, hDesc2, hApp2⟩ :=
            ih hPairedRest
          exact ⟨hHG2.trans hHG1, hWG2.trans hWG1, hExt2.trans hExt1,
            hCur2.trans hCur1, hDisp2.trans hDisp1, hDesc2.trans hDesc1,
            hApp2.trans hApp1⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
